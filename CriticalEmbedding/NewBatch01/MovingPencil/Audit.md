# The mixed-stress pencil in a fixed central kernel

`exists_smooth_central_kernel_mixedStress_family` starts with a smooth
material-dependent row B on an open set and surjectivity at its central
mark p₀. A single kernel chart identifies the central kernel K with the
actual kernel of B(p) on an open neighborhood of p₀. Its inclusion A(p)
maps K forward into the ambient stress space. Orthogonal projection
onto K reads a vector of the moving kernel back in central coordinates.
At the center, projection fixes K, so A(p₀) is exactly the subtype
inclusion.

For each p, the map A(p) gives a continuous linear pencil in the angular
covector ξ, with values in operators from the same cotangent model into K.
The construction uses the original symmetric contraction and the fixed
inverse Riesz isomorphism of K. For fixed ξ the existing coordinate
operator is continuous linear in A(p). Mathlib's finite-dimensional
operator criterion `contDiffOn_clm_apply` then proves smoothness in the
norm of the entire angular pencil. Finite dimension of the angular
covector space supplies the hypothesis for that criterion.

The central value agrees with the original Riesz pencil as an equality
of full operators. On the selected neighborhood the coordinate chart
and injective inverse Riesz map preserve, for every ξ, its actual right
kernel as a subspace of the original cotangent model. The central
kernel may be zero. The construction requires neither a new choice of
angular frame nor a normal-block surjectivity assumption. A residual
with an elected reference center, an ordinary transverse chart, or the
paper's physical sampling construction has further obligations.

## Dependency settings

The two original sources `KernelReadings.lean` and `CoordinatePencil.lean`
were rebuilt byte for byte with the original compiler settings. The first
attempt applied warnings-as-errors to the older `KernelReadings` input and
exited 1 on unused section variables. The second attempt compiled both
original inputs with warnings enabled at their default severity. The
independent verifier matched their source Git blobs, compiler calls, raw
log hashes and produced objects. Other original dependency objects were
checked against published source and available producer records. The
added public theorem uses its own warnings-as-errors source and query
checks.

## Independent verification

The independent graph checked 48 project and pinned package source
files and 47 prerequisite objects. The verifier used a new output
directory with the target object excluded. Lean 4.35.0 compiled the
exact source `c6fa73a711fdbe87490980fe07f9895a1d7cbe9f557a84d2454ef039e669dedc`
and ran the deep-term exact-name query. Both commands exited 0 in
9.842 seconds. The source log is empty and the query gives the
entire public type, with only `Classical.choice`, `Quot.sound` and
`propext`. The public type matches the preimplementation graph
character for character. The verified target object has SHA-256
`a4504545395234981cae00df62b35aa9542d59839759d418777ebc8ea1e7a6b4`, identical to author attempt 03. The
first source attempt failed during instance synthesis. The second was
stopped by the author controller's shared-lock time budget. The final
implementation packages the fixed-frame pencil in two private helpers
and uses a local elaborator depth setting.

The five original verification files are archived in `Logs/independent/`.
The independent query has SHA-256
`033ae9bcf76d4b9ad552382e30ef4826b4ba28493d521eed291f5dcd9fbd0168` and the receipt has SHA-256
`f8f5ede33726111012cc06fda99c3383fb97a2f984fda47191d39f7efc11d227`.



## Aggregate verification

The explicit Lake build completed 2,680 jobs in 44.268 seconds,
and the default build completed 2,608 jobs in 5.189 seconds.
The standalone strict query completed in 3.322 seconds and its raw
output has SHA-256 `debddb9d4c9fb60e0bcf19f82aaac75fc8d20f069a4a7f3e167e9beb2c8cea34`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 34 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
