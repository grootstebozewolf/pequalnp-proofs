import pickle, sympy as sp
src = open('csM.py').read()
exec(src[:src.index("ND = [z1*NAr[0]")])
exec(src[src.index('def cert('):src.index('gens = base if')])
ND = [z1*NAr[0] - 1, z2*NBr[0] - 1]
keep = pickle.load(open('csMmin2_keep.pkl', 'rb'))
cert([e for _, e in keep] + ND, 'min2_ND', 900)
