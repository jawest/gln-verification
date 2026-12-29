#!/usr/bin/env bash
# Reproducible Lean 4.34.1 kernel & axiom verification script for
# Results.galois_to_automorphic on commit 9924a353b78b2920c20fdf585ae0e302d6206451.
# Does not modify any upstream source files.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$REPO_ROOT"

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH. Install elan / $(cat lean-toolchain) first." >&2
  exit 1
fi

echo "=== Toolchain ==="
cat lean-toolchain
lean --version

echo "=== Building Results.Main (and dependencies) ==="
lake build Results.Main

echo "=== Checking axioms of Results.galois_to_automorphic and Results.words ==="
TMP_LEAN="$(mktemp --suffix=.lean)"
trap 'rm -f "$TMP_LEAN"' EXIT
cat > "$TMP_LEAN" <<'EOF'
import Results.Main

#check @Results.galois_to_automorphic
#print axioms Results.galois_to_automorphic
#print axioms Results.words
EOF

lake env lean "$TMP_LEAN"
