"""Turn the extractor's raw declarations into atlas/data.json: sources, dependencies, and their closures."""
import json
import pathlib
import subprocess
import sys

root = pathlib.Path(sys.argv[1])
raw = json.load(open(sys.argv[2]))
out = sys.argv[3]

AUXILIARY = {
    "casesOn", "rec", "recOn", "below", "brecOn", "binductionOn", "ibelow", "ind", "noConfusion", "noConfusionType",
    "ctorIdx", "ctorElim", "elim", "injEq", "inj", "sizeOf_spec", "ext_iff", "ext",
}
HEADLINES = {
    "Regret.cumRegret_le":       "Regret matching bound (Blackwell)",
    "Normal.Game.isNash_solve":  "Folk theorem + self-play, matrix games",
    "Form.decomposes":           "Regret decomposition",
    "Extensive.isNash_average":  "Vanilla CFR → Nash",
    "Extensive.mean_exploit_le": "MCCFR → Nash",
}
TYPES = ("structure", "class")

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
    if d["name"] in HEADLINES:
        d["headline"] = HEADLINES[d["name"]]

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


commit = git("log", "-1", "--format=%h")
dirty = bool(git("status", "--porcelain", "--", "Mccfr"))
decls.sort(key=lambda d: (d["file"], d["line"]))
json.dump(
    {"commit": commit + ("+" if dirty else ""), "decls": decls},
    open(out, "w"),
    ensure_ascii=False,
    separators=(",", ":"),
)
print(f"{len(decls)} declarations -> {out}")
