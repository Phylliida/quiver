#!/usr/bin/env bash
# usage: build.sh Module   (e.g. CEFam.Group); prints only errors in CEFam files
cd /home/bepis/math/quiver-mutation/lean
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
lake build QuiverMutation.$1 2>&1 | awk '/^(error|warning): QuiverMutation\/CEFam/{p=1} /^(error|warning): QuiverMutation\/[^C]/{p=0} /^⚠|^✔|^✖|^trace/{p=0} p' | command grep -v "linter\|^$" | head -${2:-60}
lake build QuiverMutation.$1 2>&1 | tail -1
