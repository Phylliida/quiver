#!/usr/bin/env bash
# usage: build.sh Module  -> prints errors only (and success line)
cd /home/bepis/math/quiver-mutation/lean
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
timeout 3000 lake build QuiverMutation.COQ2.$1 > /tmp/coq2/build_$1.log 2>&1
echo "exit $?"
command grep -n "error" /tmp/coq2/build_$1.log | head -40
command grep -A12 "error:" /tmp/coq2/build_$1.log | head -${2:-80}
tail -2 /tmp/coq2/build_$1.log
