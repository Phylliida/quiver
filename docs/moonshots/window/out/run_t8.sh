cd /home/bepis/math/quiver-mutation/docs/moonshots/window
timeout 3600 python3 code/t8_hard.py out/t8_n5W3.jsonl 1 1500 5 3
timeout 3600 python3 code/t8_hard.py out/t8_n6W2.jsonl 2 800 6 2
timeout 3600 python3 code/t8_hard.py out/t8_n5W4.jsonl 3 800 5 4
echo done > out/run_t8.done
