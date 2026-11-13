#!/usr/bin/env bash
# Firefox caps BigInts at 2^20 bits ("RangeError: BigInt is too large to allocate"; Chrome allows ~2^30).
# t.html: raw limit + uniformCaps sizes; new.html: decide() on n = 16..24 quivers (comb skipped) with the current JS.
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); FF=${FF:-$(command ls -d /nix/store/*-firefox-1*/bin | head -1)/firefox}
cp ~/math/phylliida.github.io/js/mutationAcyclic.js "$T/new.js"; cp "$H"/run.js "$H"/t.html "$T"/; cp "$T/new.js" "$T/mutationAcyclic.js"
printf '<!doctype html><html><head><title>current mutationAcyclic.js</title></head><body style="font:18px monospace;background:#fff"><pre id="o"></pre><script src="new.js"></script><script src="run.js"></script></body></html>' > "$T/new.html"
mkdir -p "$T/prof"
for p in t new; do MOZ_HEADLESS=1 HOME=$T timeout 400 "$FF" --headless --profile "$T/prof" --no-remote --window-size=1300,300 --screenshot "$H/shot_$p.png" "file://$T/$p.html" > /dev/null 2>&1; done
echo "screenshots: $H/shot_t.png $H/shot_new.png"; rm -rf "$T"
