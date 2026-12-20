#!/usr/bin/env python3
"""split.py SRC DEST:A-B[:IMPORT,IMPORT] ...  (1-based inclusive line ranges of SRC)

Moves each range to DEST, wrapped in the namespaces/sections, variables and opens open at A. Each DEST imports
the SRC module plus the extra imports given (or SRC's own imports with `=`). SRC keeps the rest. Importers of SRC
that mention a name a DEST defines deviationGain an import of DEST; the library root lists DEST beside SRC."""
import sys, os, re, glob

def mod(path): return os.path.relpath(path, 'src')[:-5].replace('/', '.')

def context(lines, a):
    """The stack of open scopes before line a (1-based): [(header_line, [ctx blocks])], plus top-level ctx."""
    top, stack = [], []
    i = 0
    n = a - 1
    while i < n:
        l = lines[i]
        s = l.strip()
        cur = stack[-1][1] if stack else top
        if re.match(r'^(namespace|section)\b', l) or re.match(r'^noncomputable section\b', l):
            stack.append((l, []))
        elif re.match(r'^end\b', l):
            if stack: stack.pop()
        elif re.match(r'^(open|universe|set_option|local notation|notation)\b', l) and not l.startswith('set_option linter'):
            cur.append(l)
        elif re.match(r'^variable\b', l):
            blk = [l]
            j = i + 1
            while j < n and lines[j].startswith('  '):
                blk.append(lines[j]); j += 1
            cur.append('\n'.join(blk))
            i = j
            continue
        i += 1
    return top, stack

def defined(block):
    names = set()
    ls = block.split('\n')
    for k, l in enumerate(ls):
        if re.match(r'^(private |protected |noncomputable |partial |@\[.*\] )*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s*$', l) and k + 1 < len(ls):
            w = ls[k+1].split()
            if w and not l.strip().startswith('private') and w[0] not in (':', '{', '(', '['):
                names.add(w[0].split('.')[-1].strip('«»'))
    return names

src = sys.argv[1]
lines = open(src).read().split('\n')
srcimports = [l for l in lines if l.startswith('import ')]
specs = []
for arg in sys.argv[2:]:
    parts = arg.split(':')
    dest, rng = parts[0], parts[1]
    rngs = [tuple(map(int, r.split('-'))) for r in rng.split('+')]
    extra = parts[2] if len(parts) > 2 else ''
    specs.append((dest, rngs, extra))
drop = set()
made = []
for dest, rngs, extra in specs:
    a = rngs[0][0]
    top, stack = context(lines, a)
    block = []
    for (x, y) in rngs:
        block += lines[x-1:y] + ['']
    while block and not block[0].strip(): block.pop(0)
    while block and not block[-1].strip(): block.pop()
    imps = ['import ' + mod(src)]
    if extra == '=':
        imps = srcimports
    elif extra:
        imps += ['import ' + m for m in extra.split(',')]
    out = imps + ['']
    for t in top: out += [t, '']
    for h, ctx in stack:
        out += [h, '']
        for c in ctx: out += [c, '']
    out += block + ['']
    for h, _ in reversed(stack):
        w = h.split()
        name = w[1] if w[0] in ('namespace',) else (w[1] if len(w) > 1 and w[0] == 'section' else (w[2] if len(w) > 2 else ''))
        out.append(('end ' + name).rstrip())
    assert not os.path.exists(dest), dest
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    open(dest, 'w').write('\n'.join(out) + '\n')
    for (x, y) in rngs: drop.update(range(x-1, y))
    made.append((dest, defined('\n'.join(block))))
rest = [l for k, l in enumerate(lines) if k not in drop]
clean = []
for l in rest:
    if not l.strip() and clean and not clean[-1].strip(): continue
    clean.append(l)
open(src, 'w').write('\n'.join(clean))
# importers
m = mod(src)
for f in glob.glob('src/**/*.lean', recursive=True):
    if f in [d for d, _ in made]: continue
    t = open(f).read()
    ls = t.split('\n')
    if 'import ' + m not in ls: continue
    root = f == 'src/' + m.split('.')[0] + '.lean'
    for dest, names in made:
        dm = 'import ' + mod(dest)
        if dm in ls: continue
        if root or any(re.search(r'(?<![\w.])(\w+\.)*' + re.escape(n) + r'(?![\w\'])', t) for n in names):
            ls.insert(ls.index('import ' + m) + 1, dm)
    open(f, 'w').write('\n'.join(ls))
for dest, names in made: print(dest, sorted(names))
