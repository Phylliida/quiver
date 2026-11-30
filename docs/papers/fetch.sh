#!/bin/sh
# Re-download the arXiv sources and PDFs listed in README.md (each into its own directory).
set -e
cd "$(dirname "$0")"
for pair in fu-keller-0710.3152:0710.3152 dehy-keller-0709.0882:0709.0882 \
    palu-math0703540:math/0703540 fomin-zelevinsky-IV-math0602259:math/0602259 \
    bmrrt-math0402054:math/0402054 keller-1202.4161:1202.4161 plamondon-1004.0830:1004.0830 \
    speyer-thomas-1203.0277:1203.0277 reading-speyer-frameworks-1111.2652:1111.2652 \
    igusa-schiffler-0901.2590:0901.2590 buan-reiten-thomas-mnc-1007.0928:1007.0928 \
    buan-reiten-thomas-three-mutations-1005.0276:1005.0276 \
    hubery-cluster-complex-0812.1475:0812.1475 hubery-krause-1310.1907:1310.1907 \
    ingalls-thomas-math0612219:math/0612219; do
  dir=${pair%%:*}; id=${pair#*:}
  mkdir -p "$dir"
  curl -sL -A "Mozilla/5.0" -o "$dir/source.gz" "https://arxiv.org/e-print/$id"
  curl -sL -A "Mozilla/5.0" -o "$dir/paper.pdf" "https://arxiv.org/pdf/$id"
done
# The arXiv e-prints above are gzip'd tarballs or single gzip'd .tex files; unpack with
#   tar xzf source.gz   (or)   gunzip -c source.gz > main.tex
# Crawley-Boevey, Exceptional sequences of representations of quivers (1992), scanned:
mkdir -p crawley-boevey-exceptional-1992
curl -sL -A "Mozilla/5.0" -o crawley-boevey-exceptional-1992/paper.pdf \
  "https://www.math.uni-bielefeld.de/~wcrawley/exceptionalsequencesofrepresentationsofquivers.pdf"
# Added by the FK blueprint (2026-11-20): Nakanishi–Zelevinsky and DWZ II (arXiv sources are single gzip'd .tex files).
for pair in nakanishi-zelevinsky-1101.3736:1101.3736 dwz-0904.0676:0904.0676; do
  dir=${pair%%:*}; id=${pair#*:}
  mkdir -p "$dir"
  curl -sL -A "Mozilla/5.0" -o "$dir/source.gz" "https://arxiv.org/e-print/$id"
  curl -sL -A "Mozilla/5.0" -o "$dir/paper.pdf" "https://arxiv.org/pdf/$id"
done
# Added 2026-11-29 (Tang undecidability): Tang source (zip with Quiver_Mutation.tex) and Simpson's notes.
mkdir -p tang-2611.00158v2 simpson-2005-slick-word-problem
curl -sL -A "Mozilla/5.0" -o tang-2611.00158v2/src.zip "https://hexagonmath.org/src/2611.00158v2"
curl -sL -A "Mozilla/5.0" -o tang-2611.00158v2/paper.pdf "https://hexagonmath.org/pdf/2611.00158v2"
curl -sL -A "Mozilla/5.0" -o simpson-2005-slick-word-problem/paper.pdf "https://sgslogic.net/t20/logic/seminar/050517.pdf"
