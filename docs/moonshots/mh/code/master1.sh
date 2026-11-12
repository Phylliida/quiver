#!/bin/sh
cd "$(dirname "$0")"
BIN=ballg2 ./run_ballg.sh 4 5 3000000 ../out/seeds_n4_R3.txt ../out/bg2_n4_R3_r5 8 5400
BIN=ballg2 ./run_ballg.sh 5 4 4000000 ../out/seeds_n5_R1.txt ../out/bg2_n5_R1_r4 8 7200
for s in 1 2 3 4 5 6 7 8; do
  case $s in
   1) a="5 1 0.0 6 18";; 2) a="5 2 0.3 6 16";; 3) a="5 2 0.0 6 14";; 4) a="6 1 0.0 6 14";;
   5) a="6 1 0.3 6 14";; 6) a="6 2 0.4 6 12";; 7) a="4 3 0.2 8 22";; 8) a="7 1 0.3 5 12";;
  esac
  timeout 5400 ./cpp/geog $a 3000 $s 1500000 > ../out/geog_$s.out 2>&1 &
done
wait
BIN=ballg2 ./run_ballg.sh 5 3 3000000 ../out/seeds_n5_R2.txt ../out/bg2_n5_R2_r3 8 10800
