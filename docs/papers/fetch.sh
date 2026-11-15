#!/bin/sh
# Re-download the arXiv sources and PDFs listed in README.md (each into its own directory).
set -e
cd "$(dirname "$0")"
for pair in fu-keller-0710.3152:0710.3152 dehy-keller-0709.0882:0709.0882 \
    palu-math0703540:math/0703540 fomin-zelevinsky-IV-math0602259:math/0602259 \
    bmrrt-math0402054:math/0402054 keller-1202.4161:1202.4161 plamondon-1004.0830:1004.0830; do
  dir=${pair%%:*}; id=${pair#*:}
  mkdir -p "$dir"
  curl -sL -A "Mozilla/5.0" -o "$dir/source.gz" "https://arxiv.org/e-print/$id"
  curl -sL -A "Mozilla/5.0" -o "$dir/paper.pdf" "https://arxiv.org/pdf/$id"
done
