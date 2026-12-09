#!/usr/bin/env bash
# usage: pos3_build.sh Module
cd /home/bepis/math/quiver-mutation/lean
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
timeout 1500 lake build QuiverMutation.Positivity.$1 2>&1 | awk '/^error|^warning: .*declaration uses|^✖|Build completed/{p=1; n=0} /^warning|^⚠|^✔|^info|^trace/{if(!/declaration uses/)p=0} p{print; n++}' | command grep -v "^trace" | head -${2:-60}
