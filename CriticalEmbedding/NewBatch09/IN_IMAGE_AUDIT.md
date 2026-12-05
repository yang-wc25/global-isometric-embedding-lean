# Independent audit of the normal coefficient on the actual shape image

The pinned manuscript uses a smooth metric on symmetric tensors, introduces
the onto normal reading and its kernel at lines 2514–2526, states the
normal image solution at lines 2586–2595 and chooses a positive half
coefficient for the forcing with negative strain at lines 3055–3058.
The IL graph concerns a chart window and an already specified family of
actual normal rows. The following checks refer to that same family
throughout.

## Full tensor and the coefficient that produces the displacement

At one point, let `S_i` be the absolute normalized shape row evaluated
on the two actual material vectors. The synthesis is
`L a = ∑ᵢ aᵢ S_i`. The reading `R T` evaluates every ordered pair of
Euclidean basis vectors. Bilinear basis extensionality makes `R`
injective. The target of `R` has its existing Euclidean inner product.
For example, on the two-dimensional identity form the Euclidean norm
of the array is √2 while the bilinear operator norm is 1.

With `A = R ∘ L` and `w = R W`, the coefficient is
`c = (1/2) (A†A)⁻¹ A†w`. Injectivity of `A` yields a left inverse.
If `w = A u`, this coefficient equals `u/2`. Hence `2 A c = R W`
and faithfulness gives `2 L c = W` as a full bilinear operator.
Uniqueness concerns the coefficient for this fixed family. The same
formula defines a coefficient also outside the image. Its regularity on
the window follows from the existing smooth Gram inverse, actual row
regularity, forcing regularity and pointwise injectivity.

For the strain step, the window is open, the comparison map is C², and
each actual normal field is differentiable and normal to that comparison
map throughout the window. C¹ of the rows and the forcing provides C¹ of
the generated coefficient. The actual displacement is
`N(x) = ∑ᵢ cᵢ(x) Uᵢ(x)`. The previous finite normal-strain identity yields
`μ⁻¹ mixed(F,N) = −2 L c = −W`. The geometric displacement, coefficient
in the synthesis, scale and sign agree. A desired strain +W uses the
coefficient generated for −W.

## Dimension, image and metric dependence

* With zero coefficient dimensions, the true row image consists of zero.
  Faithfulness forces the whole forcing tensor to vanish. With zero
  material dimensions there are no ordered slots, and injectivity of
  the entry operator then forces its coefficient space to be trivial.
  Two explicit consumer regressions test empty slots and empty rows.
  The local conclusions on an empty open window hold vacuously.
* At μ = 0 the totalized scalar inverse gives zero actual rows. The same
  injectivity and image hypotheses force the trivial pointwise case.
  Geometric applications in the manuscript use positive μ.
* Take `L(t)=(t,0)` and `w=(0,1)`. With the Euclidean metric the
  least-squares coefficient is zero. With positive matrix
  `[[1,1/2],[1/2,1]]` the unhalved coefficient is 1/2, so the actual
  half-coefficient is 1/4. For the on-image vector `(b,0)`, both
  metrics give the same half-coefficient `b/2`. On-image uniqueness
  allows this coordinate construction; comparisons of off-image
  projections must use the paper's chosen stress metric.
* Take two independent symmetric rows `diag(1,0)` and `diag(1,ε)` with
  ε positive. For `W=diag(0,1)` the unique normalized half-coefficients
  are `(−1/(2ε),1/(2ε))`. Thus smoothness and pointwise injectivity
  alone allow arbitrarily large coefficients for forcing of norm one.
  A prescribed uniform budget needs actual quantitative inverse data.
* Coefficient uniqueness for each of two local families does not by
  itself identify their ambient displacements on an overlap. Take
  `F(t)=(t,t²/2,0)`, `μ=1`, `U₁=(-t,1,0)` and `U₂=(-t,1,1)`.
  Each field is normal throughout the same real line. Each one-column
  family has the constant unit shape row and an injective synthesis.
  For unit forcing both half-coefficients are 1/2. The resulting normal
  displacements differ by the constant vector `(0,0,1/2)` while both
  normalized strains equal −1. The paper appeals to injectivity on the
  whole physical normal space at lines 2592–2595 to establish its
  cross-chart identification.

In the manuscript the identity for the projected sum on line 3055 is
used to obtain membership of the particular forcing
`w₀ = ℋ₀(t₀) − T` in the shape image. The corresponding Lean membership
is an input to this local result. Gluing the normal displacements across
charts, producing the requisite geometric rows and giving their uniform
inverse jet bounds belong to subsequent uses of the construction.

## Kernel evidence

The consumer requests fully explicit types for all sixteen public
producers and axiom reports for those sixteen, the two reused Gram
results and the two zero-dimensional regressions. The first Lake run
finished 3,773 jobs in 26.38 seconds. A separate strict check of
`BilinearEntries` passed in 3.22 seconds. The next strict process
exited one after 11.80 seconds because the row synthesis used a
deprecated spelling of `sum_apply`. The Lake log also reports two
tactic-sequencing warnings on the following line. This first run
therefore supplies partial kernel evidence. Its raw Lake and failing
strict logs have SHA-256
`2b317aa7d188b04c8422cd62d4b8b569e3adacb34fe936d179306af531fc0158`
and `5bd1592f1ee1e0b168189cbfe523714f1f40e7ea9c7a13c2170c17c02c01c288`.
[First receipt](Logs/inimage-first/receipts.json) ·
[First Lake log](Logs/inimage-first/lake.log) ·
[Strict row synthesis](Logs/inimage-first/strict-ShapeRowSynthesis.log).

The second Lake process used the supported sum evaluation lemma and
exited one after 17.48 seconds. The remaining goal equated the finite sum
of rank-one operators evaluated at `e` with the sum of their scalar
coordinate evaluations. The simplified expressions are definitionally
equal, but this proof still needed its final reflexivity step. The raw
Lake log has SHA-256
`47cdc6973a37159a14b480e6c20c7d3bb8c22596abf8d8a19ba6f379e739d7c5`.
[Second receipt](Logs/inimage-second/receipts.json) ·
[Second Lake log](Logs/inimage-second/lake.log).

The third Lake process completed 3,773 jobs in 27.31 seconds. Every
one of the five modules then passed its own fresh strict Lean process,
in 3.82, 12.03, 3.13, 4.82 and 3.67 seconds. All six raw hashes and
exit codes were checked against the completed IL receipt. The hashes
of the five IL sources matched. At audit time all 51 previously frozen
inputs in the working package also matched their recorded digests.
The following numerical-budget group has its own receipt and status.
[Third receipt](Logs/inimage-third/receipts.json) ·
[Third Lake log](Logs/inimage-third/lake.log).

The twenty axiom reports match the original consumer lines and the
fresh strict output one by one. Each reports exactly `propext`,
`Classical.choice` and `Quot.sound`. All sixteen public producers and
both independent regression declarations are covered. The two remaining
reports check the pinned Gram reconstruction and smoothness theorems.
Both preceding failures retain all five original source snapshots and
their original runner. The final receipt, raw Lake log and raw strict
consumer log have SHA-256
`8a777db34687909c4b2d1b71169d835f52f7bd1d496243fb12a9208927a244ad`,
`93cd9239e9cd6696426acecdd76edca47c9acfa76f9a3250148d6fb5e1f285fb`
and `76720f5987cd5d9b2d7b703341f0053d125b2be0faff95375a9411f5845f0227`.
[Strict consumer log](Logs/inimage-third/strict-InImageChecks.log).

The independent validator also checked the sixteen explicit producer
types. Replaying the source scan in a temporary checkout containing
only the five IL sources, the three IL evidence directories and the
validation scripts reproduced the same scan byte for byte. A separate
historical audit records the 51 frozen inputs at the time of the joint
runner, including the archived initial version of the subsequent
budget source that was later corrected.
[Independent validator](Verification/validate_inimage.py) ·
[Per-declaration source scan](Logs/inimage-source-scan.json) ·
[Historical audit](Logs/inimage-audit.json).
