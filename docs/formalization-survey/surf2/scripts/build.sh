#!/bin/sh
# usage: build.sh File [lines]  (builds QuiverMutation.Surfaces2.File, prints only errors)
cd /home/bepis/math/quiver-mutation/lean
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
timeout 3000 lake build QuiverMutation.Surfaces2.$1 > /tmp/surf2_build_$1.log 2>&1
echo "exit: $?"
grep -A14 "^error" /tmp/surf2_build_$1.log | grep -v "^warning" | head -${2:-60}
grep -c "^error" /tmp/surf2_build_$1.log
