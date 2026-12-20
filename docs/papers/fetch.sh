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
# Added 2026-11-30 (size reduction): Ren, three-relator universal group (hexagon 2611.00112v1) and its Lean repo.
mkdir -p ren-3rel
curl -sL -A "Mozilla/5.0" -o ren-3rel/ren-3rel.pdf "https://hexagonmath.org/pdf/2611.00112v1"
curl -sL -A "Mozilla/5.0" -o ren-3rel/src.bin "https://hexagonmath.org/src/2611.00112v1"
git clone -q https://github.com/32805433/Small-Groups.git ren-3rel/Small-Groups && git -C ren-3rel/Small-Groups checkout -q 4a302a9
# Added 2026-11-30 (sign coherence): Burcroff-Neville "Eventual sign coherence" and Gekhtman-Nakanishi.
for pair in burcroff-neville-2605.12865:2605.12865 gekhtman-nakanishi-1904.00971:1904.00971v2; do
  dir=${pair%%:*}; id=${pair#*:}
  mkdir -p "$dir"
  curl -sL -A "Mozilla/5.0" -o "$dir/source.gz" "https://arxiv.org/e-print/$id"
  curl -sL -A "Mozilla/5.0" -o "$dir/paper.pdf" "https://arxiv.org/pdf/$id"
done
# Added 2026-12-07 (formalization survey, FPST items):
for pair in fpst-morsifications-1711.10598:1711.10598 monodromy-plane-curves-2608.12484:2608.12484; do
  dir=${pair%%:*}; id=${pair#*:}
  mkdir -p "$dir"
  curl -sL -A "Mozilla/5.0" -o "$dir/source.gz" "https://arxiv.org/e-print/$id"
  curl -sL -A "Mozilla/5.0" -o "$dir/paper.pdf" "https://arxiv.org/pdf/$id"
done
for pair in fomin-zelevinsky-I-math0104151:math/0104151 fwz-ch6-2008.09189:2008.09189 fwz-ch45-1707.07190:1707.07190 fomin-neville-2406.03604:2406.03604 neville-2409.17832:2409.17832 barot-marsh-1112.2300:1112.2300; do
  dir=${pair%%:*}; id=${pair#*:}
  mkdir -p "$dir"
  curl -sL -A "Mozilla/5.0" -o "$dir/source.gz" "https://arxiv.org/e-print/$id"
  curl -sL -A "Mozilla/5.0" -o "$dir/paper.pdf" "https://arxiv.org/pdf/$id"
done
