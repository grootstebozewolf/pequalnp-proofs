import cs, sympy as sp, subprocess, sys, ast
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
key = ast.literal_eval(sys.argv[1]); p, k, ca, cb, cc = key
eqs = cs.system(p, k, ca, cb, cc)
vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
polys = ['w^2+w+1'] + [str(sp.expand(sp.fraction(sp.together(e))[0])).replace('**', '^') for e in eqs]
src = f"LIB \"primdec.lib\"; ring R=0,(w,{','.join(vs0)}),dp; ideal I={','.join(polys)}; ideal G=slimgb(I); vdim(G); list P=facstd(G); size(P); int i; for(i=1;i<=size(P);i++){{print(\"--\"); print(std(P[i]));}} quit;"
print(subprocess.run(['timeout', '-k', '5', '600', SING, '-q'], input=src, capture_output=True, text=True).stdout)
