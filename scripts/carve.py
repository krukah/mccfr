#!/usr/bin/env python3
"""carve.py SRC DEST:A-B[+C-D] ...  Carve a file into a base (what is left in SRC) and parts.
Each part imports the base and the earlier parts whose names it mentions; a private declaration mentioned
outside its own part loses `private`; importers of SRC deviationGain the parts whose names they mention."""
import sys, os, re, glob
sys.path.insert(0, os.path.dirname(__file__))
from importlib.machinery import SourceFileLoader
sp = SourceFileLoader('sp', os.path.join(os.path.dirname(__file__), 'split.py'))
def mod(path): return os.path.relpath(path, 'src')[:-5].replace('/', '.')
DECL = re.compile(r'^(private |protected |noncomputable |partial |@\[.*\] )*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s*$')
def names_of(lines):
    out = {}
    for k, l in enumerate(lines):
        if DECL.match(l) and k + 1 < len(lines):
            w = lines[k+1].split()
            if w and w[0] not in (':', '{', '(', '['):
                out[w[0].split('.')[-1].strip('«»')] = l.startswith('private')
    return out
def code(text):
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--.*', '', text)
def mentions(text, name):
    text = code(text)
    return re.search(r'(?<![\w\'])' + re.escape(name) + r'(?![\w\'?!])', text) is not None

src = sys.argv[1]
lines = open(src).read().split('\n')
specs = []
for arg in sys.argv[2:]:
    dest, rng = arg.split(':')[:2]
    specs.append((dest, [tuple(map(int, r.split('-'))) for r in rng.split('+')]))
def docstart(k):
    # 0-based index k is a line ending a doc comment; return the index of its '/--' line
    j = k
    while j >= 0 and not lines[j].lstrip().startswith('/--'): j -= 1
    return j
def attached(k):
    # index of the first line of the attributes and docstring attached above line k
    while k > 0:
        if lines[k-1].startswith('@['): k -= 1
        elif lines[k-1].rstrip().endswith('-/') and lines[docstart(k-1)].startswith('/--'): k = docstart(k-1)
        else: break
    return k
def norm(a, b):
    a0, b0 = a - 1, b - 1
    a0 = attached(a0)
    e = b0
    while e > a0 and not lines[e].strip(): e -= 1
    if e + 1 < len(lines) and lines[e+1].strip():
        b0 = attached(e + 1) - 1
    return a0 + 1, b0 + 1
specs = [(d, [norm(a, b) for a, b in rs]) for d, rs in specs]
own = {}
for k in range(len(lines)): own[k] = None
for i, (d, rs) in enumerate(specs):
    for a, b in rs:
        for k in range(a-1, b): own[k] = i
parts = [None] + list(range(len(specs)))   # None = base
text = {p: '\n'.join(l for k, l in enumerate(lines) if own[k] == p) for p in parts}
defs = {p: names_of([l for k, l in enumerate(lines) if own[k] == p]) for p in parts}
# de-privatize names used across parts
expose = set()
for p in parts:
    for n, priv in defs[p].items():
        if priv and any(mentions(text[q], n) for q in parts if q != p): expose.add(n)
for k, l in enumerate(lines):
    if DECL.match(l) and l.startswith('private ') and k + 1 < len(lines):
        w = lines[k+1].split()
        if w and w[0].split('.')[-1].strip('«»') in expose:
            lines[k] = l[len('private '):]
# structure fields / constructor marked private: expose when any other part mentions them
for k, l in enumerate(lines):
    m = re.match(r'^(\s+)private (\w+)(\s*(::|:))', l)
    if m and own[k] is None and any(re.search(r'\.' + m.group(2) + r'\b|\b' + m.group(2) + r' :=', code(text[q])) for q in parts if q is not None):
        lines[k] = m.group(1) + l.strip()[len('private '):]
        expose.add(m.group(2))
if expose:
    for k, l in enumerate(lines):
        if own[k] is None and re.match(r'^\s+private \w+ ::\s*$', l):
            lines[k] = l.replace('private ', '', 1)
# order of parts by first line
first = {p: min((k for k in range(len(lines)) if own[k] == p), default=0) for p in parts}
deps = {}
for i in range(len(specs)):
    deps[i] = [j for j in range(len(specs)) if j != i and first[j] < first[i] and any(mentions(text[i], n) for n in defs[j])]
# write via split.py machinery: build argv
open(src, 'w').write('\n'.join(lines))
args = [src] + [f"{d}:{'+'.join(f'{a}-{b}' for a, b in rs)}" for d, rs in specs]
sys.argv = ['split.py'] + args
sp.load_module()
srcimports = [l for l in open(src).read().split('\n') if l.startswith('import ')]
needs = [i for i in range(len(specs)) if any(re.search(r'(?<![\w\'.])' + re.escape(n) + r'(?![\w\'?!])', code(text[None])) for n in defs[i]) and not any(mentions(text[i], n) for n in defs[None])]
for i, (d, rs) in enumerate(specs):
    t = open(d).read().split('\n')
    if i in needs:
        t = [l for l in t if l != 'import ' + mod(src)]
        t = [l for l in srcimports if l not in ['import ' + mod(x[0]) for x in specs]] + t
    extra = ['import ' + mod(specs[j][0]) for j in deps[i]]
    k = max(j for j, l in enumerate(t) if l.startswith('import '))
    t[k+1:k+1] = extra
    open(d, 'w').write('\n'.join(t))
if needs:
    b = open(src).read().split('\n')
    b = [l for l in b if l not in ['import ' + mod(specs[i][0]) for i in range(len(specs))]]
    k = max(j for j, l in enumerate(b) if l.startswith('import '))
    b[k+1:k+1] = ['import ' + mod(specs[i][0]) for i in needs]
    open(src, 'w').write('\n'.join(b))
    print('base needs', [specs[i][0] for i in needs])
print('exposed:', sorted(expose))
for i in deps: print(specs[i][0], '<-', [specs[j][0] for j in deps[i]])

s = open(src).read()
s = re.sub(r'\nnamespace (\S+)\n\s*\nend \1\n', '\n', s)
s = re.sub(r'\n{3,}', '\n\n', s)
open(src, 'w').write(s)
