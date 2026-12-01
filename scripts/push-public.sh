#!/usr/bin/env bash
# Publish master to github.com/Phylliida/quiver (branch main) as a filtered copy.
# The local repo is never rewritten: a fresh clone is filtered with git-filter-repo
# (deterministic, so already-published commits keep their hashes), the remote main
# is merged in, and the result is pushed as a fast-forward.
# Stripped from the public history: Piper TTS voice models and rendered video
# (video/voices, video/audio, video/mediadirs; two files exceed GitHub's 100 MB limit),
# Rust build output (rust/target*), and third-party paper sources (docs/moonshots/forks/lit).
# Usage: scripts/push-public.sh [--dry-run]
set -euo pipefail
REPO="${PUBLIC_SRC:-$(cd "$(dirname "$0")/.." && pwd)}"
REMOTE="${PUBLIC_REMOTE:-https://github.com/Phylliida/quiver.git}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
git clone -q --no-local --single-branch --branch master "$REPO" "$WORK/x"
cd "$WORK/x"
"$(command -v git-filter-repo || echo "$HOME/.venv/bin/git-filter-repo")" --force --quiet --invert-paths \
  --path video/voices/ --path video/audio/ --path video/mediadirs/ \
  --path-glob 'rust/target*' --path docs/moonshots/forks/lit/
git fetch -q "$REMOTE" main:refs/remotes/pub/main
if ! git merge -q --allow-unrelated-histories --no-edit pub/main; then
  git checkout --ours .gitignore && git add .gitignore
  git -c core.editor=true commit -q --no-edit
fi
git merge-base --is-ancestor pub/main HEAD
if git rev-list --objects pub/main..HEAD | git cat-file --batch-check='%(objecttype) %(objectsize) %(rest)' \
     | awk '$1=="blob" && $2>100000000 {print; bad=1} END {exit !bad}'; then
  echo "refusing: blob over 100 MB" >&2; exit 1
fi
echo "new commits: $(git rev-list --count pub/main..HEAD)"
if [[ "${1:-}" == "--dry-run" ]]; then echo "dry run: not pushing"; exit 0; fi
git push "$REMOTE" HEAD:main
