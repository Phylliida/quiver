#!/bin/sh
# usage: build.sh File   (builds QuiverMutation.Surfaces.File, prints only errors in Surfaces files)
cd /home/bepis/math/quiver-mutation/lean
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
timeout 1800 lake build QuiverMutation.Surfaces.$1 > /tmp/surf_build_$1.log 2>&1
echo "exit: $?"
grep -A14 "^error" /tmp/surf_build_$1.log | grep -v "^warning" | head -${2:-60}
grep -c "^error" /tmp/surf_build_$1.log
