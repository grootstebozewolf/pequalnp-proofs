"""Exact check of the linear_combination certificate in DegenCase.lean over QQ: sum c_i*(lhs_i - rhs_i) - (1 - 0) == 0.
Parses c_i and h-instances from the Lean text (no retyping)."""
import re, sympy as sp, sys, os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'DegenCase.lean')).read()
a, XP, XQ, s = sp.symbols('a XP XQ s')
loc = {'a': a, 'XP': XP, 'XQ': XQ}
lhs = (3 + s*XP) * (12*(1+s*a)*(1+s*(a+1))*((1+s*a)+(1+s*(a+1)))) + (2 + s*XQ) * (6*(1+s*a)**2*((1+s*a)+3*(1+s*(a+1))))
# the hypothesis text from the Lean source, to make sure the model above is what the file says
hy = re.search(r'\(h : ∀ s : ℂ, (.*?) = 120\)', src, re.S).group(1)
hy_py = hy.replace('^', '**'); hy_py = re.sub(r'\s+', ' ', hy_py)
assert sp.expand(sp.sympify(hy_py, locals={**loc, 's': s}) - lhs) == 0, 'model != Lean text'
blk = src[src.index('linear_combination'):src.index('exact one_ne_zero')]
terms = re.findall(r'\((.*?)\) \* h(\d)', blk, re.S)
assert [t[1] for t in terms] == ['1', '2', '3', '4'], terms
tot = 0
for c, k in terms:
    cc = sp.sympify(re.sub(r'\s+', ' ', c).replace('^', '**'), locals=loc)
    assert all(isinstance(x, sp.Rational) for x in sp.Poly(cc, a, XP, XQ).coeffs())
    tot += cc * (lhs.subs(s, int(k)) - 120)
res = sp.expand(tot - (1 - 0))
print('terms', len(terms), 'residual', res, 'EXACT' if res == 0 else 'WRONG')
