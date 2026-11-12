#!/bin/sh
cd "$(dirname "$0")"
for s in 11 12 13 14 15 16 17 18; do
  timeout 2400 ./cpp/geog_f 6 0 0 6 16 400 $s 800000 ../out/seeds_n6_sparse.txt > ../out/geogf_$s.out 2>&1 &
done
wait
BIN=ballg3 ./run_ballg.sh 5 3 3000000 ../out/seeds_n5_R2.txt ../out/bg3_n5_R2_r3 8 7200
