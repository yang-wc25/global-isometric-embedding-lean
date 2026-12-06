#!/bin/bash
set -euo pipefail
taskroot=/workspace/scratch/6c2fc578a50e
proofroot=$taskroot/critical-lean
outroot=$taskroot/reuse-notes/local-olean
export PATH="$taskroot/toolchain/lean-4.35.0-linux/bin:$PATH"
libpath=$(cd "$proofroot/.lake/packages/mathlib" && lake env printenv LEAN_PATH)
export LEAN_PATH="$outroot:$libpath"
exec 9>/workspace/shared/critical-lean-build.lock
flock -x 9
cd "$proofroot"
for source in CriticalEmbedding/Coefficients/Checks/GramDifferential CriticalEmbedding/ThirdBatch04/GramRegularity/Algebra; do
    mkdir -p "$(dirname "$outroot/$source.olean")"
    date -u '+%FT%TZ'
    sha256sum "$source.lean"
    echo "lean -j1 -DwarningAsError=true -o $outroot/$source.olean $source.lean"
    status=0
    lean -j1 -DwarningAsError=true -o "$outroot/$source.olean" "$source.lean" || status=$?
    echo "Lean exit $status"
    [ "$status" = 0 ] || exit "$status"
done
printf '%s\n' 'import CriticalEmbedding.ThirdBatch04.GramRegularity.Algebra' \
    '#print axioms CriticalEmbedding.ThirdBatch04.GramRegularity.gramRightInverse' \
    '#print axioms CriticalEmbedding.ThirdBatch04.GramRegularity.gramTangentLift' \
    '#print axioms CriticalEmbedding.ThirdBatch04.GramRegularity.gramRankObstruction' | lean -j1 --stdin
echo "Audit exit $?"
date -u '+%FT%TZ'
