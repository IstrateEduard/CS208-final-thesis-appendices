#!/bin/sh
# One-time setup for the Lean proofs in this folder.
# Installs the Lean version manager (elan) into ~/.elan without changing your shell settings,
# then downloads Mathlib and its prebuilt files (about 5 GB) into lean/.lake.
set -e
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --no-modify-path --default-toolchain none
cd "$(dirname "$0")"
~/.elan/bin/lake update
~/.elan/bin/lake exe cache get
echo
echo "Setup finished. Build the proofs with:  ~/.elan/bin/lake build"
