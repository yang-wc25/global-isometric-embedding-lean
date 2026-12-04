#!/usr/bin/env bash
set -euo pipefail

# Run from the repository root with its pinned toolchain and dependencies.
# An optional existing, locally verified package override file may be supplied.
export LEAN_NUM_THREADS=1
installation_lake_args=()
if [[ -n "${INSTALLATION_PACKAGE_OVERRIDES:-}" ]]; then
  installation_lake_args+=("--packages=${INSTALLATION_PACKAGE_OVERRIDES}")
fi

lake "${installation_lake_args[@]}" --no-cache build --fail-fast
lake "${installation_lake_args[@]}" --no-cache build --fail-fast CriticalEmbedding.Installation.ContinuationChecks
lake "${installation_lake_args[@]}" --no-cache env lean -j1 -DwarningAsError=true CriticalEmbedding/Installation/ContinuationChecks.lean
