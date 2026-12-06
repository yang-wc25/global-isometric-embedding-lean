#!/bin/bash
set -euo pipefail
root=/workspace/scratch/6c2fc578a50e
p=CriticalEmbedding/ThirdBatch04/GramRegularity/Incidence
build="$root/reuse-notes/strict-g9-02"
export PATH="$root/toolchain/lean-4.35.0-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
cd "$root/critical-lean"
mkdir -p "$(dirname "$build/$p.olean")"
projectpath=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$projectpath"
exec 9>/workspace/shared/critical-lean-build.lock
flock -x 9
date -u '+%FT%TZ'
sha256sum "$p.lean"
echo "lean -j1 -DwarningAsError=true -o $build/$p.olean $p.lean"
lean -j1 -DwarningAsError=true -o "$build/$p.olean" "$p.lean"
echo "Strict exit $?"
echo 'Fresh frozen-header example and #print axioms via lean -j1 -DwarningAsError=true --stdin'
{
 echo 'import CriticalEmbedding.ThirdBatch04.GramRegularity.Incidence'
 awk '/^namespace /{on=1} /end CriticalEmbedding/{exit} on {print}' CriticalEmbedding/ThirdBatch04/GramRegularity/incidence-declaration.txt | sed 's/^theorem gramAffineBadProjectionNull/example/'
 echo '  := gramAffineBadProjectionNull U hU anc Y ha hY hlift hfee'
 echo '#check @gramAffineBadProjectionNull'
 echo '#print axioms gramAffineBadProjectionNull'
 echo 'end CriticalEmbedding.ThirdBatch04.GramRegularity'
} | lean -j1 -DwarningAsError=true --stdin
echo "Fresh query exit $?"
date -u '+%FT%TZ'
sha256sum "$p.lean"
