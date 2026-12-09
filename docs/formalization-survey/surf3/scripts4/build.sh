#!/bin/sh
# usage: build.sh Module.Path [lines]  (builds QuiverMutation.FeST.<Module.Path>, prints only errors)
cd /home/bepis/math/quiver-mutation/lean
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
LOG=/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts4/logs/build_$(echo $1 | tr . _).log
mkdir -p $(dirname $LOG)
timeout ${TMO:-3000} lake build QuiverMutation.FeST.$1 > $LOG 2>&1
echo "exit: $?"
grep -A14 "error" $LOG | grep -v "^warning" | head -${2:-60}
grep -c "error:" $LOG; true
