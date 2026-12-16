#!/usr/bin/env bash
# Build everything and print the axioms of the two final theorems.
# Needs elan; `lake exe cache get` downloads the prebuilt Mathlib for the pinned revision.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean SP08Proof/Final.lean
