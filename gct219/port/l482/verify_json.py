"""Exactness check of the JSON eqs against the old pickles (kept outside git in ../pkl_old): parsed polynomials must be identical."""
import sys, os, pickle, sympy as sp
PORT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, PORT + '/r0/xsl5/cs'); import csLBc
bad = tot = 0
for ci in range(18):
    d = pickle.load(open(f'{PORT}/pkl_old/csLBc_eqs{ci}.pkl', 'rb')); e = csLBc.load_json(f'{PORT}/l482/csLBc_eqs{ci}.json')
    assert sorted(d) == sorted(e)
    for k in d:
        assert len(d[k]) == len(e[k]), (ci, k)
        for a, b in zip(d[k], e[k]):
            tot += 1
            if a != b: bad += 1
    print(ci, 'ok', flush=True)
print('polynomials', tot, 'mismatches', bad)
