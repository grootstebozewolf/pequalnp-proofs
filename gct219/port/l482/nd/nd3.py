"""t488u A, numerical point search: complex Gauss-Newton (lstsq) from random starts on the Lean-model system
(cached LN coefficient polys, hp substituted). Converged residual ~1e-12 with quadratic tail, then mpmath refine at 60 digits
=> numerical witness that the system is NOT unit (E-grade; exact certificate would need alpha-theory or an exact point).
usage: nd3.py cachefile nstarts seed"""
import sys, pickle, time, numpy as np, sympy as sp, mpmath as mp
G = pickle.load(open(sys.argv[1], 'rb')); ns, seed = int(sys.argv[2]), int(sys.argv[3])
vs = sorted({s for e in G for s in e.free_symbols}, key=str)
F = sp.lambdify(vs, G, 'numpy'); J = sp.lambdify(vs, sp.Matrix(G).jacobian(vs).tolist(), 'numpy')
rng = np.random.default_rng(seed); best = (1e99, None); t0 = time.time()
for s in range(ns):
    x = rng.normal(size=len(vs)) + 1j*rng.normal(size=len(vs))
    for it in range(300):
        f = np.array(F(*x), dtype=complex); r = np.linalg.norm(f)
        if r < 1e-13 or not np.isfinite(r): break
        Jm = np.array(J(*x), dtype=complex)
        dx = np.linalg.lstsq(Jm, -f, rcond=None)[0]
        x = x + dx
    sc = r/(1+np.linalg.norm(x))
    if sc < best[0]: best = (sc, x.copy(), r, it)
    if r < 1e-12: break
    if time.time()-t0 > 200: break
sc, x, r, it = best
print(f'vars {len(vs)} eqs {len(G)} starts {s+1} best residual {r:.3e} |x| {np.linalg.norm(x):.3e} iters {it}', flush=True)
if r < 1e-8:
    mp.mp.dps = 60; xm = mp.matrix([mp.mpc(c.real, c.imag) for c in x])
    Fm = sp.lambdify(vs, G, 'mpmath'); Jmf = sp.lambdify(vs, sp.Matrix(G).jacobian(vs).tolist(), 'mpmath')
    for k in range(8):
        f = mp.matrix(Fm(*xm)); Jm = mp.matrix(Jmf(*xm))
        dx = mp.lu_solve(Jm.H*Jm, -(Jm.H*f)) if Jm.rows != Jm.cols else mp.lu_solve(Jm, -f)
        xm = xm + dx
        print(f'  mp refine {k}: residual {mp.nstr(mp.norm(mp.matrix(Fm(*xm))), 5)}', flush=True)
    pickle.dump({str(v): complex(xm[i]) for i, v in enumerate(vs)}, open(sys.argv[1].replace('LN_', 'pt_'), 'wb'))
    print('point', {str(v): complex(round(x[i].real, 6), round(x[i].imag, 6)) for i, v in enumerate(vs)})
