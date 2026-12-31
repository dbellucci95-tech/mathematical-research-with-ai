#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
cmp lean-toolchain Analysis/lean-toolchain
cmp lean-toolchain Proofs/lean-toolchain
python3 -B scripts/plan.py
(cd Extension && python3 -B ../extend.py --plan | tail -1)
echo 'Integrity and source plan passed. Run make to check the proofs.'
