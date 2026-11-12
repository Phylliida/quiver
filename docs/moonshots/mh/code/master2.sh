#!/bin/sh
cd "$(dirname "$0")"
# wait for master1 to reach its last stage, then stop it and run the SK tests instead
while [ ! -e ../out/bg2_n5_R2_r3.part.00.out ]; do sleep 20; done
sleep 5
for p in $(ps -eo pid,args | grep -E "[m]aster1.sh|[r]un_ballg.sh 5 3|[c]pp/ballg2 5 3" | awk '{print $1}'); do kill $p 2>/dev/null; done
sleep 3
BIN=ballg3 ./run_ballg.sh 4 5 3000000 ../out/seeds_n4_R3.txt ../out/bg3_n4_R3_r5 8 5400
BIN=ballg3 ./run_ballg.sh 5 4 4000000 ../out/seeds_n5_R1.txt ../out/bg3_n5_R1_r4 8 7200
BIN=ballg3 ./run_ballg.sh 5 3 3000000 ../out/seeds_n5_R2.txt ../out/bg3_n5_R2_r3 8 14400
