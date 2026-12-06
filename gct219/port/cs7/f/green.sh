#!/bin/bash
# GREEN build: SubE modules (pairs), SubC modules (pairs), SubCores
cd /workspace/pequalnp/gct219/port/cs7/f
E_MODS=$(python3 -c "import json;m=json.load(open('olean/mods.json'));print(' '.join(x for t in sorted(m) for x in m[t]))")
C_MODS=$(python3 -c "import json;m=json.load(open('olean/mods.json'));print(' '.join('SubC_'+t for t in sorted(m)))")
pairs() { local a=($@); local out=(); for ((i=0;i<${#a[@]};i+=2)); do if [ -n "${a[i+1]}" ]; then out+=("${a[i]}+${a[i+1]}"); else out+=("${a[i]}"); fi; done; echo "${out[@]}"; }
./build.sh $(pairs $E_MODS) $(pairs $C_MODS) SubCores
