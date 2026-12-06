"""Lift certificate for 'level only' on chart www (1,3),(2,3),(0,3), verified in sympy; plus controls."""
import pickle, sympy as sp, subprocess, re, sys, time
eqA, tag = pickle.load(open('csC_eqs.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w')
def prep(eqs):
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
    ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    P = [w**2+w+1] + [sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0]) for e in eqs]
    return vs0, P
def ring(n): return f"ring R=0,(w{''.join(f',v{i+1}' for i in range(n))}),dp;"
def gb(eqs, label, to=300):
    vs0, P = prep(eqs)
    src = ring(len(vs0)) + f" ideal I={','.join(str(p).replace('**','^') for p in P)}; ideal G=slimgb(I); print(size(G)==1 && G[1]==1); print(dim(G)); quit;"
    t0 = time.time(); pr = subprocess.run(['timeout', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    print(label, len(eqs), 'eqs,', len(vs0), 'unknowns:', 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'TIMEOUT/FAIL rc={pr.returncode}'), f'{time.time()-t0:.0f}s', flush=True)
mode = sys.argv[1]
if mode == 'ctrl':
    lev = lambda drop: [e for nm in tag if nm not in drop for e in tag[nm]]
    gb(lev({'pQ'}), 'CTRL level only without pQ')
    gb(lev({'cW'}), 'CTRL level only without cW')
    gb(eqA + tag['pQ'], 'CTRL layer A + pQ only')
    gb(eqA + tag['pQ'] + tag['cW'], 'CTRL layer A + pQ + cW')
else:
    eqs = [e for nm in tag for e in tag[nm]]
    vs0, P = prep(eqs)
    src = ring(len(vs0)) + f" ideal I={','.join(str(p).replace('**','^') for p in P)}; option(redSB); matrix T=lift(I,ideal(1)); int i; for(i=1;i<=ncols(I);i++){{print(\"@\"+string(i)); print(T[i,1]);}} quit;"
    t0 = time.time(); pr = subprocess.run(['timeout', '-k', '5', '600', SING, '-q'], input=src, capture_output=True, text=True)
    print('lift rc', pr.returncode, f'{time.time()-t0:.0f}s', 'output chars', len(pr.stdout), flush=True)
    blocks = re.split(r'@(\d+)\n', pr.stdout)[1:]
    syms = {f'v{i+1}': sp.Symbol(f'v{i+1}') for i in range(len(vs0))}; syms['w'] = w
    coef = {int(blocks[k]): sp.sympify(blocks[k+1].strip().replace('^', '**'), locals=syms) for k in range(0, len(blocks), 2)}
    tot = sp.expand(sum(coef[i+1]*P[i] for i in range(len(P))))
    nz = sum(1 for i in coef if coef[i] != 0)
    print('certificate: sum T_i * f_i expands to', tot, '| nonzero multipliers', nz, 'of', len(P), '| max mult. degree', max(sp.Poly(c, *syms.values()).total_degree() for c in coef.values() if c != 0))
    used = {nm: sum(1 for e in tag[nm] if coef[1 + eqs.index(e) + 1] != 0) for nm in tag}
    print('nonzero multipliers by level form:', used, '| uses w^2+w+1:', coef[1] != 0)
    pickle.dump((vs0, [str(p) for p in P], {k: str(v) for k, v in coef.items()}), open('csE_cert.pkl', 'wb'))
