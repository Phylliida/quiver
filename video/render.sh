#!/usr/bin/env bash
# usage: render.sh QUALITY file.py Scene [Scene...]   (QUALITY: ql | qm | final)
q=$1; f=$2; shift 2
cd /home/bepis/math/quiver-mutation/video/scenes
for s in "$@"; do
  (
    if [ "$q" = final ]; then flags="-r 1920,1080 --frame_rate 30 --disable_caching"; tag=final; else flags="-$q --disable_caching"; tag=$q; fi
    timeout 7000 nix shell nixpkgs#manim nixpkgs#texliveMedium -c env -u LD_LIBRARY_PATH manim $flags --media_dir ../mediadirs/$s $f $s > ../logs/${tag}_$s.log 2>&1
    echo EXIT $? >> ../logs/${tag}_$s.log
  ) &
done
wait
