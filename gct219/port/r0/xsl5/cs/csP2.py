import sympy as sp, subprocess
from csL import mats, system, reps, SING
from csL2 import nondeg
ch = reps[6]; eA = system(ch); NA, NB = nondeg(ch); _, (A1, A2, B1, B2) = mats(*ch)
aV0 = [sum(A1[(r, 0)] for r in range(3)), sum(A2[(r, 0)] for r in range(3))]
vs0 = sorted({str(s) for e in eA + NA + NB + aV0 for s in sp.sympify(e).free_symbols}); ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
ser = lambda L: ','.join(str(sp.Poly(sp.expand(sp.sympify(e).xreplace(ren))).clear_denoms()[1].as_expr()).replace('**', '^') for e in L)
src = (f'LIB "elim.lib"; LIB "primdec.lib"; ring R=0,({",".join(f"v{i+1}" for i in range(len(vs0)))}),dp; ideal I={ser(eA + aV0)}; ideal NA={ser(NA)}; ideal NB={ser(NB)}; '
       f'I=slimgb(I); def s1=sat(I,NA); ideal J; if(typeof(s1)=="list"){{J=s1[1];}}else{{J=s1;}} def s2=sat(J,NB); if(typeof(s2)=="list"){{J=s2[1];}}else{{J=s2;}} J=slimgb(J); '
       f'list P=minAssGTZ(J); int k; for(k=1;k<=size(P);k++){{print("COMP "+string(k)+" dim "+string(dim(std(P[k])))); print(std(P[k]));}} quit;')
print('vars', {f'v{i+1}': n for i, n in enumerate(vs0)})
print(subprocess.run(['timeout', '--foreground', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True).stdout)
