#!/usr/bin/env bash
# usage: build.sh Module  (e.g. GIUp.Canon); prints only GIUp diagnostics and the final status
cd /home/bepis/math/quiver-mutation/lean
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
lake build QuiverMutation.$1 2>&1 | command grep -v "^trace:" | awk '/GIUp\//{p=1} /^(✔|⚠|✖|Build|Some required|error: build)/{if(!/GIUp/)p=0} p||/Build completed|build failed/' | head -${2:-120}
