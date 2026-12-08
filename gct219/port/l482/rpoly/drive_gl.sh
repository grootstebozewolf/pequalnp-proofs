#!/bin/bash
# t557u: drive run_gl.sh over gl_rest*.txt; on "STOP slow decl in M" rerun M ALONE once (contention check);
# LIST = file of groups "A+B" or of plain module names (paired in order); RUN_T0 = epoch of the 160-min budget start (default now).
# if the solo rerun passes (decl <= 60 s), recompute remaining groups and continue; otherwise stop. rc/budget STOPs stop.
cd "$(dirname "${BASH_SOURCE[0]}")" || exit 2   # rpoly/, repo-relative
LIST=$1
RUN_T0=${RUN_T0:-$(cat gl_facts_t0 2>/dev/null || date +%s)}; export RUN_T0
while true; do
  python3 - "$LIST" > gl_rest_cur.txt <<'PY'
import re,sys
ok=set(re.findall(r'^\S+ (\S+) rc=0 ', open('run_gl.log').read(), re.M))
bad=set(re.findall(r'^STOP slow decl in (\S+)', open('run_gl.log').read(), re.M))
# a module whose LAST status line is a slow STOP is not ok
txt=open('run_gl.log').read().splitlines()
last={}
for i,l in enumerate(txt):
    m=re.match(r'^\S+ (\S+) rc=0 ',l)
    if m: last[m.group(1)]=('ok',i)
    m=re.match(r'^STOP slow decl in (\S+)',l)
    if m: last[m.group(1)]=('slow',i)
done={k for k,v in last.items() if v[0]=='ok'}
rest=[]
toks=open(sys.argv[1]).read().split()
if not any('+' in g for g in toks): toks=['+'.join(toks[i:i+2]) for i in range(0,len(toks),2)]   # plain module list (gl_facts_seq.txt): 2 parallel jobs
for g in toks:
    ms=[m for m in g.split('+') if m not in done]
    if ms: rest.append('+'.join(ms))
print(' '.join(rest))
PY
  [ -s gl_rest_cur.txt ] && [ -n "$(tr -d ' \n' < gl_rest_cur.txt)" ] || { echo "ALLDONE $(date +%T)" >> run_gl.log; exit 0; }
  ./run_gl.sh $(cat gl_rest_cur.txt); rc=$?
  [ $rc -eq 0 ] && continue
  [ $rc -eq 2 ] || exit $rc
  m=$(grep -o '^STOP slow decl in \S*' run_gl.log | tail -1 | awk '{print $5}')
  echo "SOLO rerun $m $(date +%T)" >> run_gl.log
  ./run_gl.sh $m || { echo "STOP solo rerun failed $m" >> run_gl.log; exit 4; }
done
