#!/usr/bin/env python3
"""Build TARGETS; for each unknown-name error, import the module that declares the name; repeat."""
import sys, re, subprocess, glob, os
targets = sys.argv[1:] or ['Nlhe', 'Mccfr', 'Compute', 'Check']
DECL = re.compile(r'^(private |protected |noncomputable |partial |@\[.*\] )*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s*$')
def mod(path): return os.path.relpath(path, 'src')[:-5].replace('/', '.')
def index():
    ix = {}
    for f in glob.glob('src/**/*.lean', recursive=True):
        ls = open(f).read().split('\n')
        for k, l in enumerate(ls):
            if DECL.match(l) and k + 1 < len(ls):
                w = ls[k+1].split()
                if w: ix.setdefault(w[0].split('.')[-1].strip('«»'), set()).add(f)
            m = re.match(r'^\s+(\w+)\s*:', l)
    return ix
PAT = re.compile(r"^error: (\S+\.lean):\d+:\d+: .*?(?:Unknown (?:constant|identifier)|does not contain) `([^`]+)`")
for rnd in range(12):
    out = subprocess.run(['lake', 'build'] + targets, capture_output=True, text=True).stdout
    errs = [m.groups() for m in map(PAT.match, out.split('\n')) if m]
    other = [l for l in out.split('\n') if l.startswith('error:') and not PAT.match(l) and 'build failed' not in l]
    if not errs:
        print('\n'.join(other[:30]) or 'clean'); break
    ix = index()
    added = 0
    for f, name in set(errs):
        parts = name.split('.')
        short = parts[-1]
        cands = ix.get(short, set()) - {f}
        if len(cands) > 1 and len(parts) > 1:
            pref = [c for c in cands if parts[-2] in c]
            if pref: cands = set(pref)
        if len(cands) != 1:
            print('ambiguous', f, name, sorted(cands)); continue
        m = 'import ' + mod(cands.pop())
        ls = open(f).read().split('\n')
        if m in ls: continue
        k = max(j for j, l in enumerate(ls) if l.startswith('import '))
        ls.insert(k + 1, m); open(f, 'w').write('\n'.join(ls)); added += 1
        print('+', f, m)
    if not added:
        print('stuck'); print('\n'.join(l for l in out.split('\n') if l.startswith('error'))[:3000]); break
