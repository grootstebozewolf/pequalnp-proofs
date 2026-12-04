"""Exact check (sympy over QQ(eta)): the indicator-vector lemma.
Statement. Let S be a set of 3 columns, S^c = {k1,k2} the other two.  Let v = 1_{S^c} in C^5.
 If v in span(1, eta)  (eta : Fin 5 -> C), then eta is constant on S and constant on S^c,
 hence eta takes at most 2 values.
Proof checked by linear algebra: v = a*1 + b*eta  <=>  the 3x3 minors of the matrix [1 | eta | v] vanish.
We solve those for the pattern of eta symbolically, for every S of size 3 (up to the symmetry it is the same)."""
import sympy as sp, itertools
eta = sp.symbols('e0:5')
cols = list(range(5))
allok = True
for S in itertools.combinations(cols, 3):
    Sc = [k for k in cols if k not in S]
    v = [1 if j in Sc else 0 for j in cols]
    a, b = sp.symbols('a b')
    eqs = [v[j] - a - b * eta[j] for j in cols]
    # eliminate a,b: use two columns with different v to express?  solve for a,b in terms of eta and impose consistency via minors
    M = sp.Matrix([[1, eta[j], v[j]] for j in cols])
    minors = [M[list(t), :].det() for t in itertools.combinations(cols, 3)]
    # solutions for eta: variety defined by minors=0 (exists a,b)  -- compute Groebner
    G = sp.groebner([sp.expand(m) for m in minors], *eta, order='lex')
    # expected: eta_j equal for j in S, and eta equal for j in S^c.
    expected = [eta[i] - eta[j] for i, j in itertools.combinations(S, 2)] + [eta[Sc[0]] - eta[Sc[1]]]
    Ge = sp.groebner(expected, *eta, order='lex')
    # check both ideals equal: reduce expected mod G and minors mod Ge
    ok1 = all(G.reduce(e)[1] == 0 for e in expected)
    ok2 = all(Ge.reduce(sp.expand(m))[1] == 0 for m in minors)
    allok &= ok1 and ok2
    print(S, "ideal(minors) == ideal(eta const on S, const on S^c):", ok1 and ok2)
print("ALL:", allok)
