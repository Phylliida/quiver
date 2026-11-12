#!/bin/bash
cd /home/bepis/math/quiver-mutation/docs/moonshots/classes/code
for S in disc r4b2 r4b3; do timeout 3000 python3 compare.py $S 120 > ../out/cmp_$S.out 2>&1; done
timeout 4000 python3 compare.py r5 300 > ../out/cmp_r5.out 2>&1
timeout 4000 python3 compare.py tails 300 > ../out/cmp_tails.out 2>&1
timeout 4000 python3 compare.py rand5 300 > ../out/cmp_rand5.out 2>&1
timeout 4000 python3 compare.py rand6 300 > ../out/cmp_rand6.out 2>&1
echo ALLDONE > ../out/run_cmp.done
