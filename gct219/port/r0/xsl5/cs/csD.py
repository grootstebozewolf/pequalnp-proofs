import pickle, sympy as sp, subprocess, re
eqA, tag = pickle.load(open('csC_eqs.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
def run(eqs, label):
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
    ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    polys = ['w^2+w+1'] + [str(sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0])).replace('**', '^') for e in eqs]
    src = f"ring R=0,(w{''.join(f',v{i+1}' for i in range(len(vs0)))}),dp; ideal I={','.join(polys)}; ideal G=slimgb(I); print(size(G)==1 && G[1]==1); print(dim(G)); quit;"
    pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'FAIL rc={pr.returncode}')
    if not label.startswith('  '): print(label, len(eqs), 'eqs', r, flush=True)
    return r
run(tag['pQ'], 'pQ only (gap param, no U, no other level form)')
run(tag['pQ'] + tag['cW'], 'pQ + cW')
for nm in tag: print(nm, len(tag[nm]), 'coeff eqs; vars', sorted({str(s) for e in tag[nm] for s in e.free_symbols}))
core = list(tag['pQ']); i = 0
while i < len(core):
    trial = core[:i] + core[i+1:]
    if run(trial, '  d') == 'UNIT': core = trial
    else: i += 1
print('CORE', len(core))
for e in core: print('  ', e)
pickle.dump(core, open('csD_core.pkl', 'wb'))
