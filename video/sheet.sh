#!/usr/bin/env bash
# usage: sheet.sh video.mp4 out.png [nframes]
v=$1; out=$2; n=${3:-12}
d=$(ffprobe -v error -show_entries format=duration -of csv=p=0 "$v")
tmp=$(mktemp -d /tmp/claude-1000/sheetXXXX 2>/dev/null || mktemp -d)
for k in $(seq 1 $n); do t=$(python3 -c "print($d*($k-0.5)/$n)"); ffmpeg -v error -y -ss $t -i "$v" -frames:v 1 $tmp/f_$(printf %02d $k).png; done
nix shell nixpkgs#imagemagick -c magick montage $tmp/f_*.png -tile 3x -geometry 560x315+3+3 -background '#222' "$out"
rm -rf $tmp; echo "$out ($d s)"
