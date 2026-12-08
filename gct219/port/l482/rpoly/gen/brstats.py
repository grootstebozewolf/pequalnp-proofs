#!/usr/bin/env python3
"""t557u: per-generator bridge time from GLB*.out (B g start/end; T n.jk chunk timings) and module RssAnon."""
import re, sys
rows = []
for i in range(int(sys.argv[1]) if len(sys.argv) > 1 else 18):
    t = open(f'GLB{i}.out').read()
    rss = int(re.search(r'peak RssAnon (\d+)', open(f'peak_GLB{i}.txt').read()).group(1)) / 1048576
    st, per = {}, {}
    for m in re.finditer(r'T (\S+?)\.(\w+) (start|end) (\d+)', t):
        n, c, se, ms = m.group(1), m.group(2), m.group(3), int(m.group(4))
        if se == 'start': st[(n, c)] = ms
        elif (n, c) in st: per.setdefault(n, []).append(ms - st[(n, c)])
    ends = dict(re.findall(r'B (\d+) end (\d+)', t))
    for g, n, s in re.findall(r'B (\d+) (\S+) start (\d+)', t):
        ch = per.get(n)
        rows.append((int(g), n, (int(ends[g]) - int(s)) / 1000, max(ch) / 1000 if ch else None, f'GLB{i}', rss))
for r in rows: print('%3d %-14s total %6.1f s  max chunk decl %s  module %s RssAnon %.2f GB' % (r[0], r[1], r[2], '%.1f s' % r[3] if r[3] else '-', r[4], r[5]))
tt = sorted(r[2] for r in rows)
print('generators', len(rows), 'time min/median/max %.1f/%.1f/%.1f s' % (tt[0], tt[len(tt) // 2], tt[-1]), 'max chunk decl %.1f s' % max(r[3] or 0 for r in rows),
      'module RssAnon max %.2f GB' % max(r[5] for r in rows))
