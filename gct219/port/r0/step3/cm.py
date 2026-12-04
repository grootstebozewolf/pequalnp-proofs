import pickle, itertools
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
cm = {S: (len(S) + 1 if S else 0) for S in subs}
for name in ("(3,1,1)", "(2,2,1)"):
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    found = [s for s in sols if all(s[S] == cm[S] for S in subs)]
    print(name, "countermodel present:", len(found), "of", len(sols))
    # check constraints manually for countermodel
    viol = []
    for A in subs:
        for B in subs:
            if cm[A | B] + cm[A & B] > cm[A] + cm[B]: viol.append(("sub", A, B))
    for A in subs:
        if len(A) == 2 and cm[A] + cm[frozenset(cols) - A] < 6: viol.append(("iYvZ", A))
    for A in sup:
        if 2*cm[A] > 3*len(A): viol.append(("dO", A))
    print("   countermodel violations:", viol[:5])
