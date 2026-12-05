"""Turn the extractor's raw declarations into atlas/data.json: sources, dependencies, and their closures."""
import json
import pathlib
import re
import subprocess
import sys

root = pathlib.Path(sys.argv[1])
raw = json.load(open(sys.argv[2]))
out = sys.argv[3]

AUXILIARY = {
    "casesOn", "rec", "recOn", "below", "brecOn", "binductionOn", "ibelow", "ind", "noConfusion", "noConfusionType",
    "ctorIdx", "ctorElim", "elim", "injEq", "inj", "sizeOf_spec", "ext_iff", "ext",
}
TYPES = ("structure", "class")


def read_review(path):
    """Chapters, file notes, headlines and the map, all from docs/review.md, so the atlas follows the guide."""
    text = path.read_text()
    chapters, notes, current = [], {}, None
    for line in text.split("\n"):
        if m := re.match(r"^## (\d+) · (.+)$", line):
            current = {"n": int(m[1]), "title": m[2], "files": []}
            chapters.append(current)
        elif line.startswith("## "):
            current = None
        elif current is not None:
            for link, note in re.findall(r"\]\(\.\./(Mccfr/[^)]+\.lean)\)(?::\s*(.*))?", line):
                current["files"].append(link)
                notes[link] = (note or "").strip()
    headlines = re.findall(r"^#print axioms (\S+)$", text, re.M)
    block = re.search(r"```mermaid\n(.*?)```", text, re.S)
    graph = {"parts": [], "edges": []}
    part = None
    for line in (block[1] if block else "").split("\n"):
        line = line.strip()
        if m := re.match(r'^subgraph (\w+)\["(.+)"\]$', line):
            part = {"id": m[1], "title": m[2], "nodes": {}, "edges": []}
            graph["parts"].append(part)
        elif line == "end":
            part = None
        elif "-->" in line:
            stages = []
            for stage in line.split("-->"):
                ids = []
                for item in stage.split(" & "):
                    m = re.match(r"^\s*(\w+)(?:\[(.+)\])?\s*$", item)
                    if not m:
                        continue
                    ids.append(m[1])
                    if part is not None:
                        part["nodes"].setdefault(m[1], m[2] or m[1])
                stages.append(ids)
            pairs = [(a, b) for left, right in zip(stages, stages[1:]) for a in left for b in right]
            (part["edges"] if part is not None else graph["edges"]).extend(pairs)
    return chapters, notes, headlines, graph


chapters, notes, headlines, graph = read_review(root / "docs/review.md")
chapter_of = {f: c["n"] for c in chapters for f in c["files"]}

decls = [d for d in raw if d["kind"] != "recursor" and d["name"].split(".")[-1] not in AUXILIARY]
by = {d["name"]: d for d in decls}

# Members of a type: fields and constructors sit inside its source range; a structure's `mk` is dropped.
for d in decls:
    parent = by.get(d["name"].rsplit(".", 1)[0]) if "." in d["name"] else None
    if not parent or parent["module"] != d["module"] or not parent["line"] <= d["line"] <= parent["end"]:
        continue
    d["parent"] = parent["name"]
    if d["kind"] == "constructor" and d["name"].endswith(".mk") and parent["kind"] in TYPES:
        d["drop"] = True
    elif parent["kind"] in TYPES:
        d["kind"] = "field"
decls = [d for d in decls if not d.get("drop")]
by = {d["name"]: d for d in decls}

sources = {}
for d in decls:
    path = d["module"].replace(".", "/") + ".lean"
    lines = sources.setdefault(path, (root / path).read_text().split("\n"))
    d["file"] = path
    d["source"] = "\n".join(lines[d["line"] - 1 : d["end"]]).rstrip()
    d["states"] = sorted(n for n in set(d["states"]) if n in by and n != d["name"])
    d["proof"] = sorted(n for n in set(d["proof"]) if n in by and n != d["name"] and n not in d["states"])
    if d["file"] in chapter_of:
        d["chapter"] = chapter_of[d["file"]]
    if d["name"] in headlines:
        d["headline"] = True

users = {d["name"]: set() for d in decls}
for d in decls:
    for n in d["states"] + d["proof"]:
        users[n].add(d["name"])


def closure(name, step):
    seen, stack = set(), [name]
    while stack:
        for n in step(stack.pop()):
            if n not in seen:
                seen.add(n)
                stack.append(n)
    return seen


for d in decls:
    d["usedBy"] = sorted(users[d["name"]])
    d["depth"] = len(closure(d["name"], lambda n: by[n]["states"] + by[n]["proof"]))
    d["reach"] = len(closure(d["name"], lambda n: users[n]))


def git(*args):
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True).stdout.strip()


def resolve(label, numbers):
    """Declarations a map label names: `Seat.cumRegret_le`, `mean_pure, mean_map`, or `Game: keep, flip`."""
    names = [label.split(":")[0]] if ":" in label else [n.strip() for n in label.split(",")]
    found = []
    for name in names:
        hits = [d for d in decls if d["name"] == name or d["name"].endswith("." + name)]
        hits = hits or [d for d in decls if d["name"].lower().endswith("." + name.lower())]
        hits.sort(key=lambda d: (d.get("chapter") not in numbers, d["kind"] == "field", len(d["name"])))
        found.append(hits[0]["name"] if hits else None)
    return [{"label": n, "decl": f} for n, f in zip(names, found)]


for part in graph["parts"]:
    numbers = {int(x) for x in re.findall(r"\d+", part["title"].split("·")[0])}
    if "–" in part["title"].split("·")[0]:
        low, high = sorted(numbers)
        numbers = set(range(low, high + 1))
    part["chapters"] = sorted(numbers)
    part["nodes"] = [{"id": k, "refs": resolve(v, numbers)} for k, v in part["nodes"].items()]

commit = git("log", "-1", "--format=%h")
dirty = bool(git("status", "--porcelain", "--", "Mccfr"))
decls.sort(key=lambda d: (d["file"], d["line"]))
json.dump(
    {"commit": commit + ("+" if dirty else ""), "chapters": chapters, "notes": notes, "graph": graph, "decls": decls},
    open(out, "w"),
    ensure_ascii=False,
    separators=(",", ":"),
)
print(f"{len(decls)} declarations -> {out}")
