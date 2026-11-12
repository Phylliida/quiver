cd /home/bepis/math/quiver-mutation/docs/moonshots/classes/code
for S in selftest r4b2 r4b3 r5 tails rand5 rand6 rand7 bigtails; do timeout 5000 python3 compare3.py $S 300 > ../out/cmp3_$S.out 2>&1; done
timeout 5000 python3 selectF.py 6 > ../out/selectF.out 2>&1
echo ALLDONE > ../out/run_cmp3.done
