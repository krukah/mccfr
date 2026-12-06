#!/usr/bin/env bash
# The roadmap's "Done when" checks, one section per phase of docs/roadmap.md.
#
#   scripts/roadmap.sh            run the sections of every finished phase (what CI runs)
#   scripts/roadmap.sh 3 4        run the named sections
#   scripts/roadmap.sh all        run every section
#
# A phase is finished when its number is in FINISHED below; add it in the commit that makes its section pass.
# Phase 6 needs a Mathlib checkout at the pinned tag: MATHLIB_DIR=/path/to/mathlib4 scripts/roadmap.sh 6

FINISHED="1 2 3 4 5 7"

cd "$(dirname "$0")/.." || exit 2
ROOT=$(pwd)
AXIOMS=src/Check/Axioms.lean
EXAMPLES=src/Check/Examples.lean
STATEMENT=src/Mccfr/Statement.lean
REFERENCES=docs/references.md
ROADMAP=docs/roadmap.md
BRIDGE=bridge
UPSTREAM=upstream
failures=0
# Snippets are scripts, not library code: the house linters do not apply to them.
QUIET="-D weak.linter.allowlist=false -D weak.linter.shape=false -D weak.linter.pattern=false -D weak.linter.casing=false
  -D weak.linter.header=false -D weak.linter.layout=false -D weak.linter.hashCommand=false"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

pass() { printf '  ok    %s\n' "$1"; }
fail() { printf '  FAIL  %s\n' "$1"; [ -n "${2:-}" ] && printf '%s\n' "$2" | sed 's/^/          /' | head -20; failures=$((failures + 1)); }
# check "what" command…: passes when the command succeeds.
# A machine running several Lean builds can exhaust its file table; that is load, not a failure, so wait and retry.
check() {
  local what=$1 out try; shift
  for try in 1 2 3 4 5 6; do
    if out=$("$@" 2>&1); then pass "$what"; return; fi
    case $out in *"Too many open files"*) sleep 30 ;; *) break ;; esac
  done
  fail "$what" "$out"
}
# empty "what" command…: passes when the command prints nothing.
empty() { local what=$1; shift; local out; out=$("$@" 2>/dev/null); if [ -z "$out" ]; then pass "$what"; else fail "$what" "$out"; fi; }

# The headlines are whatever the axiom check pins.
headlines() { sed -n 's/^#print axioms \(.*\)$/\1/p' "$1"; }
# Run a Lean snippet against a package (default: this one); stdin is the snippet.
lean_in() { local dir=${1:-.}; cat > "$TMP/snippet.lean"; (cd "$dir" && lake env lean $QUIET "$TMP/snippet.lean"); }
# A Lean list literal of names from stdin, one per line.
names() { awk 'BEGIN { printf "[" } NR > 1 { printf ", " } { printf "`%s", $0 } END { printf "]" }'; }
# Backticked cells of the roadmap table that starts at the header line matching $1, column $2.
table_names() { awk -v head="$1" -v col="$2" -F'|' '
  $0 ~ head { on = 1; next } on && !/^[|]/ { on = 0 } on && !/^[|][-| ]*$/ { print $(col + 1) }' "$ROADMAP" |
  grep -oE '`[^`]+`' | tr -d '`'; }

build() { lake build --wfail; }

# Every relative link in the given Markdown files resolves to a file or folder.
links() {
  local file link target bad=0
  for file in "$@"; do
    [ -f "$file" ] || { echo "missing $file"; bad=1; continue; }
    grep -oE '\]\([^)]+\)' "$file" | sed 's/^](//; s/)$//' | while read -r link; do
      case $link in http://*|https://*|mailto:*|'#'*) continue ;; esac
      target=$(dirname "$file")/${link%%#*}
      [ -e "$target" ] || echo "$file: broken link $link"
    done
  done > "$TMP/links"
  [ "$bad" = 0 ] && [ ! -s "$TMP/links" ] || { cat "$TMP/links"; return 1; }
}

# Each headline's docstring cites a key `[Author Year]` that heads an entry of the references.
cited() {
  { echo 'import Mccfr'; echo 'open Lean in'; echo 'run_cmd do'
    echo "  for name in ($(headlines $AXIOMS | names) : List Name) do"
    echo '    let doc := ((← findDocString? (← getEnv) name).getD "").replace "\n" " "'
    echo '    IO.println s!"{name}\t{doc}"'; } | lean_in > "$TMP/docs" || { cat "$TMP/docs"; return 1; }
  local bad=0 name doc keys key
  while IFS=$'\t' read -r name doc; do
    keys=$(printf '%s' "$doc" | grep -oE '\[[A-Z][^]]* [0-9]{4}[a-z]?\]')
    [ -n "$keys" ] || { echo "$name: no citation key in its docstring"; bad=1; continue; }
    printf '%s\n' "$keys" | while read -r key; do
      grep -qF "### $key" $REFERENCES || echo "$name: $key is not an entry of $REFERENCES"
    done
  done < "$TMP/docs" > "$TMP/cited"
  [ "$bad" = 0 ] && [ ! -s "$TMP/cited" ] || { cat "$TMP/cited"; return 1; }
}

# The pinned headlines are the milestone table's plus Phase 7's finished items.
pinned() {
  { table_names '^[|] Milestone [|] Headline' 2; table_names '^[|] Item [|] Headline' 2; } | sort -u > "$TMP/want"
  headlines $AXIOMS | sort -u > "$TMP/have"
  diff "$TMP/want" "$TMP/have"
}

# Every `#print axioms` in a check file sits under a `#guard_msgs` that allows the three standard axioms at most.
guarded() {
  awk '
    /^\/-- info:/ { doc = $0 }
    /^#print axioms/ {
      name = $3
      ok = (prev == "#guard_msgs in") && index(doc, "\x27" name "\x27") &&
           (doc ~ /does not depend on any axioms/ || doc ~ /depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\] -\/$/)
      if (!ok) { print "unguarded or extra axioms: " name; bad = 1 }
    }
    { prev = $0 }
    END { exit bad }' "$1"
}

# Each name is pinned in the given check file.
pins() { local file=$1 name bad=0; shift
  for name in "$@"; do grep -qxF "#print axioms $name" "$file" || { echo "$file does not pin $name"; bad=1; }; done
  return $bad; }

phase1() {
  echo "Phase 1 — Stand on its own"
  empty "no Rust in src, AGENTS.md, CLAUDE.md" grep -rn 'Rust' src AGENTS.md CLAUDE.md
  empty "README mentions Rust only in the acknowledgement" \
    awk '/^## /{ack = /Acknowledg/} /Rust/ && !ack {print FILENAME": "$0}' README.md
  empty "no trace of the former host workspace" grep -rniE 'n[o]ether' --exclude-dir=.lake --exclude-dir=.git .
  check "lake build" lake build
  check "every headline's docstring cites an entry of $REFERENCES" cited
}

phase2() {
  echo "Phase 2 — Ready to publish"
  check "lake build --wfail (linters, their tests, the axiom check)" build
  check "$AXIOMS guards every headline's axioms" guarded $AXIOMS
  check "pinned headlines = milestone table + Phase 7's finished items" pinned
  empty "lean-toolchain is a stable release" grep -e '-rc' lean-toolchain
  check "Lean version equals the Mathlib tag" \
    test "$(sed 's/.*://' lean-toolchain)" = "$(awk '/name = "mathlib"/{on=1} on && /^rev/{gsub(/[" ]/,""); sub(/rev=/,""); print; exit}' lakefile.toml)"
  for name in $(headlines $AXIOMS); do
    check "README names $name" grep -qF "$name" README.md
  done
  check "relative links resolve in README, CONTRIBUTING and docs/" links README.md CONTRIBUTING.md docs/*.md
  check "CI runs scripts/roadmap.sh" grep -qE '^\s*(-\s*)?run:.*scripts/roadmap\.sh' .github/workflows/lean_action_ci.yml
  check "CI builds docgen and the atlas for Pages" \
    sh -c 'grep -q docgen-action .github/workflows/lean_action_ci.yml && grep -q atlas/build.sh .github/workflows/lean_action_ci.yml'
  check "the scheduled Mathlib update is enabled" grep -qE '^\s+schedule:' .github/workflows/update.yml
}

# Each headline is restated in the statement file, under the same name in `Statement`, with the identical type;
# the file imports only Mathlib and the modules that declare a headline.
restated() {
  { echo 'import Mccfr'; echo 'open Lean in'; echo 'run_cmd do'
    echo '  let env ← getEnv'
    echo "  for name in ($(headlines $AXIOMS | names) : List Name) do"
    echo '    let some proved := env.find? name | throwError "missing {name}"'
    echo '    match env.find? (`Statement ++ name) with'
    echo '    | none => IO.println s!"not restated: {name}"'
    echo '    | some stated =>'
    echo '      let type := stated.type.instantiateLevelParams stated.levelParams (proved.levelParams.map Level.param)'
    echo '      unless stated.levelParams.length == proved.levelParams.length && type == proved.type do'
    echo '        IO.println s!"restated with a different type: {name}"'
    echo '      match stated.value? (allowOpaque := true) with'
    echo '      | some value => unless value.getAppFn.constName? == some name || value.constName? == some name do'
    echo '          unless (value.find? fun e => e.isConstOf name).isSome do IO.println s!"not proved by the headline: {name}"'
    echo '      | none => IO.println s!"no value: {name}"'
    echo '    let some index := env.getModuleIdxFor? name | throwError "no module for {name}"'
    echo '    IO.println s!"module {env.header.moduleNames[index.toNat]!}"'; } | lean_in > "$TMP/restated" ||
    { cat "$TMP/restated"; return 1; }
  grep -v '^module ' "$TMP/restated" > "$TMP/drift"
  sed -n 's/^module //p' "$TMP/restated" | sort -u > "$TMP/modules"
  sed -n 's/^import //p' $STATEMENT | grep -v '^Mathlib' | sort -u > "$TMP/imports"
  comm -23 "$TMP/imports" "$TMP/modules" | sed 's/^/imports a file with no headline: /' >> "$TMP/drift"
  [ ! -s "$TMP/drift" ] || { cat "$TMP/drift"; return 1; }
}

# Every entry of the references has a locator and a `checked:` line, and none is still from memory.
referenced() {
  awk '
    function close_entry() { if (key != "" && !(loc && chk)) { print key ": needs a DOI, arXiv id or URL, and a checked: line"; bad = 1 } }
    /^### / { close_entry(); key = $0; loc = 0; chk = 0 }
    /doi\.org|arxiv\.org|https?:\/\/|DOI 10\.|arXiv:[0-9]/ { loc = 1 }
    /^- checked: ./ { chk = 1 }
    /from memory|NOT VERIFIED|unverified/ { print "still unverified: " $0; bad = 1 }
    END { close_entry(); if (key == "") { print "no entries"; bad = 1 } exit bad }' $REFERENCES
}

PHASE3="Example.Kuhn.recalls Example.Kuhn.bounded Example.Kuhn.value_nash Example.Kuhn.exploit_pos \
Example.RockPaperScissors.isNash_iff Normal.Reward.isNash_extensive_iff"

phase3() {
  echo "Phase 3 — Earn trust"
  check "$STATEMENT builds" lake build --wfail Mccfr.Statement
  check "it restates each headline with the identical type, importing only headline files and Mathlib" restated
  check "the non-vacuity theorems are pinned in $EXAMPLES" pins $EXAMPLES $PHASE3
  check "$EXAMPLES guards their axioms" guarded $EXAMPLES
  check "$EXAMPLES is built by the axiom check" grep -qx 'import Check.Examples' src/Check.lean
  check "every reference has a locator and a checked: line" referenced
}

PHASE4="Bridge.eu_compile Bridge.isNash_compile_iff Bridge.exploit_compile Bridge.counterfactualRegret_compile \
Bridge.decomposes_compile Bridge.isNash_cfr Bridge.mean_exploit_mccfr Bridge.Kuhn.isNash_iff"
PHASE4_TRANSFERRED="Bridge.isNash_cfr Bridge.mean_exploit_mccfr"

# A transferred theorem's statement mentions only GameTheory, Mathlib and core, the bridge's own translation, and
# our `Game` with the `Info` it is indexed by.
foreign() {
  { echo 'import Bridge'; echo 'open Lean in'; echo 'run_cmd do'
    echo '  let env ← getEnv'
    echo "  for name in ($(printf '%s\n' $PHASE4_TRANSFERRED | names) : List Name) do"
    echo '    let some info := env.find? name | throwError "missing {name}"'
    echo '    for used in info.type.getUsedConstants do'
    echo '      let some index := env.getModuleIdxFor? used | continue'
    echo '      let root := env.header.moduleNames[index.toNat]!.getRoot'
    echo '      unless root ∈ [`GameTheory, `Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Bridge] ||'
    echo '          used.getRoot ∈ [`Game, `Info] do'
    echo '        IO.println s!"{name} mentions {used}"'; } | lean_in $BRIDGE > "$TMP/foreign" ||
    { cat "$TMP/foreign"; return 1; }
  [ ! -s "$TMP/foreign" ] || { cat "$TMP/foreign"; return 1; }
}

# GameTheory is pinned to one commit, the same in the lakefile and the manifest.
pinned_gametheory() {
  local rev
  rev=$(awk '/"name": "GameTheory"/{found=1} END{exit !found}' $BRIDGE/lake-manifest.json &&
    python3 -c 'import json,sys; print([p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"]=="GameTheory"][0])' $BRIDGE/lake-manifest.json) || { echo "GameTheory is not in the manifest"; return 1; }
  printf '%s' "$rev" | grep -qE '^[0-9a-f]{40}$' || { echo "not a commit: $rev"; return 1; }
  grep -qF "$rev" $BRIDGE/lakefile.toml || { echo "lakefile.toml does not pin $rev"; return 1; }
}

phase4() {
  echo "Phase 4 — Bridge to GameTheory"
  check "GameTheory is pinned to one commit" pinned_gametheory
  check "the bridge builds with no warnings" sh -c "cd $BRIDGE && lake build --wfail"
  empty "no sorry in the bridge" grep -rnw sorry $BRIDGE --include='*.lean' --exclude-dir=.lake
  check "the agreement and transferred theorems are pinned" pins $BRIDGE/Check/Axioms.lean $PHASE4
  check "their axioms are guarded" guarded $BRIDGE/Check/Axioms.lean
  check "transferred statements mention only GameTheory's types and our Game" foreign
}

# Every Lean name a draft mentions resolves: `Bridge.` names in the bridge, the rest here.
resolves() {
  local file; : > "$TMP/ours"; : > "$TMP/theirs"
  for file in "$@"; do
    [ -f "$file" ] || { echo "missing $file"; return 1; }
    grep -oE '`[A-Z][A-Za-z0-9]*(\.[A-Za-z_][A-Za-z0-9_'"'"']*)+`' "$file" | tr -d '`' |
      grep -vE '\.(lean|md|sh|toml|json|yml|py|html)$' | sort -u |
      awk -v ours="$TMP/ours" -v theirs="$TMP/theirs" '/^Bridge\./ { print > theirs; next } { print > ours }'
  done
  { echo 'import Mccfr'; sed 's/^/#check @/' "$TMP/ours"; } | lean_in > "$TMP/check" || { cat "$TMP/check"; return 1; }
  if [ -s "$TMP/theirs" ]; then
    { echo 'import Bridge'; sed 's/^/#check @/' "$TMP/theirs"; } | lean_in $BRIDGE > "$TMP/check" || { cat "$TMP/check"; return 1; }
  fi
}

phase5() {
  echo "Phase 5 — Announce and get reviewed (groundwork)"
  check "the prior-work search is dated after 2026-12-05 or re-run, with Zulip and AFP rows" sh -c "
    grep -qE '^## Prior work \(searched .*Zulip.*AFP|^## Prior work \(searched [0-9-]+; Zulip' $ROADMAP &&
    grep -qE '^\| .*Zulip' $ROADMAP && grep -qE '^\| .*(AFP|Archive of Formal Proofs)' $ROADMAP"
  check "docs/announce.md and docs/paper.md exist" test -s docs/announce.md -a -s docs/paper.md
  check "every Lean name they mention resolves" resolves docs/announce.md docs/paper.md
}

# One prepared branch: its patch applies at the pinned tag, builds, and passes Mathlib's linters.
prepared() {
  local dir=$1 tag work files modules
  tag=$(sed 's/.*://' lean-toolchain)
  [ -n "${MATHLIB_DIR:-}" ] && [ -d "$MATHLIB_DIR/.git" ] || { echo "set MATHLIB_DIR to a Mathlib checkout"; return 1; }
  work=$MATHLIB_DIR
  (cd "$work" && git checkout --quiet --detach "$tag" && git reset --quiet --hard && git clean -fdq Mathlib &&
    git apply --index "$ROOT/$dir"/*.patch) || return 1
  files=$(cd "$work" && git diff --cached --name-only --diff-filter=AM | grep '\.lean$' | grep -v '^Mathlib\.lean$')
  modules=$(printf '%s\n' "$files" | sed 's/\.lean$//; s|/|.|g')
  (cd "$work" && lake build $modules && lake exe lint-style $files &&
    for module in $modules; do lake exe runLinter "$module" || exit 1; done) || return 1
}

phase6() {
  echo "Phase 6 — Upstream to Mathlib (preparation)"
  local dir found=0
  for dir in $UPSTREAM/*/; do
    [ -d "$dir" ] || continue
    dir=${dir%/}; found=1
    check "$dir has a patch and a PR description" sh -c "ls $dir/*.patch >/dev/null && test -s $dir/PR.md"
    empty "$dir/PR.md does not mention this repository's house style" grep -niE 'house style|mccfr|allowlist' "$dir/PR.md"
    check "$dir builds and lints in Mathlib at the pinned tag" prepared "$dir"
  done
  [ $found = 1 ] || fail "no prepared branch under $UPSTREAM/"
  for tier in A B C; do
    check "tier $tier has a prepared branch" sh -c "ls -d $UPSTREAM/$tier-* >/dev/null"
  done
}

phase7() {
  echo "Phase 7 — Drive toward perfection"
  local rows row item name key
  # Rows of the Phase 7 table: item, headline, source.
  awk -F'|' '/^[|] Item [|] Headline/ { on = 1; next } on && !/^[|]/ { on = 0 } on && !/^[|][-| ]*$/ { print $2 "|" $3 "|" $4 }' \
    $ROADMAP > "$TMP/items"
  while IFS='|' read -r item name key; do
    item=$(printf '%s' "$item" | sed 's/^ *//; s/ *$//')
    name=$(printf '%s' "$name" | grep -oE '`[^`]+`' | tr -d '`' | head -1)
    if [ -z "$name" ]; then fail "$item: no headline yet"; continue; fi
    check "$item: $name is pinned" pins $AXIOMS "$name"
    printf '%s' "$key" | grep -oE '\[[A-Z][^]]* [0-9]{4}[a-z]?\]' | while read -r key; do
      grep -qF "### $key" $REFERENCES || echo "$key"
    done > "$TMP/unsourced"
    empty "$item: its source is in $REFERENCES" cat "$TMP/unsourced"
  done < "$TMP/items"
  check "every pinned headline is restated in $STATEMENT" restated
  check "every reference has a locator and a checked: line" referenced
  check "lake exe kuhn: exploitability after fixed epochs is within the proved bound" lake exe kuhn
}

case "${1:-}" in
  "")  set -- $FINISHED ;;
  all) set -- 1 2 3 4 5 6 7 ;;
esac
for phase in "$@"; do
  case $phase in
    [1-7]) "phase$phase" ;;
    *)     echo "unknown phase: $phase"; exit 2 ;;
  esac
done
if [ $failures -gt 0 ]; then
  echo "$failures check(s) failed"
  exit 1
fi
echo "all checks passed"
