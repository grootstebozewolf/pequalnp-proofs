"""Deterministic split of m7/Port7m_k1.lean into olean modules P7mS1..S3 + a thin main file m7/Port7m_s.lean."""
import sys, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))  # repo-relative: run from anywhere
SRC = 'Port7m_k1.lean'
L = open(SRC).read().split('\n')
find = lambda pred, start=0: next(i for i in range(start, len(L)) if pred(L[i]))
i_br_end = 897            # 0-based index of line 898 'end PEqualNP.Outside.L_gct_215' closing the last Br block
assert L[i_br_end] == 'end PEqualNP.Outside.L_gct_215' and L[i_br_end + 1].startswith('namespace PEqualNP')
i_ak = find(lambda l: l.startswith('lemma P7aAk ')) - 1     # its set_option line
assert L[i_ak].startswith('set_option maxHeartbeats')
i_kj = find(lambda l: l.startswith('lemma K1kJ '))
i_el = find(lambda l: l.startswith('lemma P7aEl '))
i_end = find(lambda l: l == 'end Ac.Af', i_el)
OPEN = 'open PEqualNP.Outside.L_gct_215\nnoncomputable section\nnamespace PEqualNP.Outside.L_gct_215\nnamespace Ac.Af\nopen Aa Finset Av\n'
CLOSE = 'end Ac.Af\nend PEqualNP.Outside.L_gct_215\n'
s1 = '\n'.join(L[:i_br_end + 1]) + '\n'
hdr_imports = [l for l in L[:10] if l.startswith('import ')]
assert L[i_br_end + 1:i_br_end + 4] == ['namespace PEqualNP.Outside.L_gct_215', 'namespace Ac.Af', 'open Aa Finset Av']
s2 = 'import P7mS1\n' + OPEN + '\n'.join(L[i_br_end + 4:i_ak]) + '\n' + CLOSE
s3 = 'import P7mS2\n' + OPEN + '\n'.join(L[i_ak:i_el]) + '\n' + CLOSE
main = 'import P7mS3\n' + OPEN + '\n'.join(L[i_el:]) + '\n'
open('olean/P7mS1.lean', 'w').write(s1); open('olean/P7mS2.lean', 'w').write(s2); open('olean/P7mS3.lean', 'w').write(s3)
open('Port7m_s.lean', 'w').write(main)
# sanity: every non-header line of the source appears exactly once, in order
body = s1.split('\n')[:-1] + L[i_br_end + 4:i_ak] + L[i_ak:i_el] + L[i_el:]
assert body == L[:i_br_end + 1] + L[i_br_end + 4:], 'split lost lines'
print('S1', i_br_end + 1, 'S2', i_ak - i_br_end - 4, 'S3', i_el - i_ak, 'main', len(L) - i_el)
