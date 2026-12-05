# Independent audit of the full tensor entry norm and numerical floor

The source of the existing reading `R=bilinearEntries n` is the
curried real bilinear form space with its original continuous-linear-map
operator norm. Its target is the existing Euclidean space indexed by
all ordered pairs in `Fin n × Fin n`. Both these precise norms enter
the class and the coefficient estimate.

## Comparison and sharpness

Writing `eᵢ` for the Euclidean basis, the strong-dual Parseval identity
gives `‖T(eᵢ)‖²=∑ⱼ T(eᵢ,eⱼ)²`. Summing the row squares gives the
actual entry norm squared. Since each basis row has norm at most
`‖T‖`, the upper estimate is `‖R T‖ ≤ √n ‖T‖`. The lower estimate
follows by expanding an arbitrary input in the orthonormal basis.
The triangle and Cauchy–Schwarz inequalities bound `‖T(v)‖` by
`‖v‖ (∑ᵢ ‖T(eᵢ)‖²)^(1/2)`. Taking the operator norm yields
`‖T‖ ≤ ‖R T‖`.

The real inner-product form has entries equal to the identity matrix
and entry norm `√n`. Its form norm is at most one at every dimension,
so the reading operator has exactly norm `√n`, including when `n=0`.
The lower constant one is attained for a rank-one coordinate form in
every positive dimension. Symmetry is unnecessary. In dimension two
take `T(v,w)=v₀ w₁`; the entries on `(0,1)` and `(1,0)` are one
and zero respectively. The independent consumer instantiates this
actual form and verifies both values.

## Transport to the actual coefficient

For `S : D →L[ℝ] Form n`, a supplied `firstJets B a` gives the
whole operator upper bound and `a ‖e‖ ≤ ‖S e‖` in each coefficient
direction. The composition bound gives `‖R ∘ S‖ ≤ √n B`. The
pointwise lower comparison gives `a ‖e‖ ≤ ‖R(S e)‖` with the same
floor. This implication permits all real `a,B` for which its actual
premise holds. The anonymous synthesis consumer takes exactly
`S=normalRowSynthesis μ F U x` and obtains the original class for
`normalRowEntryMap μ F U x`.

The coefficient consumer needs only a supplied positive lower floor
for this full-form synthesis. The actual grade-`J` row tables yield
the entry operator's upper budget through the published row-to-entry
estimate. Taking its order-zero term gives the upper bound on the
same operator at every point, also when `J=0`. Together with the
lower comparison this produces its numerical class. The actual
published coefficient budget then uses `√n ∑ᵢ Rᵢ` for the row
operator and `√n T` for the forcing. The assumed window, width,
grade, row family, comparison map and forcing are the ones used
in the actual half-coefficient throughout.

Empty windows and zero dimensions remain valid. In particular at
`n=0` the reading norm and the two entry budgets are zero. With a
positive floor on a nonempty window, the coefficient space must then
also be trivial. This follows from the genuine premise, without a
separate dimension restriction.

The manuscript uses a chosen stress-fiber metric for projections.
Already on a one-dimensional fiber the inner product can be multiplied
by `λ²` for any `λ>0`, multiplying that metric's norm by `λ`.
Thus the displayed `√n` comparison concerns these two native norms.
It supplies neither a cross-chart stress-metric constant nor a lower
floor for an actual geometric frame. The forcing's image membership
is a separate input to exact normal strain. None of these norm
calculations provides the full Q04 correction or the embedding theorem.

## Kernel evidence

The independent consumer requests all six explicit producer types
and ten axiom reports, including the four reused declarations. Three
anonymous regressions check the zero-dimensional operator norm,
the two ordered entries of a nonsymmetric form and the actual
normal-row synthesis class. In the first official Lake attempt the
upper estimate and squared row identity compiled. The sharpness proof
in the next module supplied `norm_innerSL_le` without its explicit
scalar-field argument. Lake exited one after 12.04 seconds before the
consumer compiled. The raw log has SHA-256
`511244e0ea0b7534148a34831a4c5da19b86d77c04865e6743cb6c9e6e482f3c`.
[First receipt](Logs/entry-norm-first/receipts.json) ·
[First Lake log](Logs/entry-norm-first/lake.log).

The retry supplied the explicit real scalar field in the sharpness proof.
The second Lake process exited one after 5.77 seconds and produced an empty
combined stdout/stderr log. The log establishes no internal failure cause.
Its later snapshot records a separate filesystem error while attempting
to archive that attempt. Under the shared lock, the coordinator subsequently
relocated only this workspace's regenerable Lake IR. The recorded inventory
contains 421 files totaling 312,975,775 bytes. I independently rehashed all
421 through the relocated destination and verified the original directory
link. The historical inventory has SHA-256
`edc86266412fc18ef2fc1b158f7150f87ab05212a691a86699c2e4d7708e74af`.
[Second receipt](Logs/entry-norm-second/receipts.json) ·
[Second snapshot](Logs/entry-norm-second/source-snapshots.json) ·
[IR inventory](Logs/entry-norm-cache-relocation.json).

The third attempt used exactly the same five sources as the second. Lake
completed 3,780 jobs in 20.77 seconds. The subsequent fresh strict source
processes took 3.08, 4.46, 3.55, 4.02 and 4.02 seconds. All six exited zero.
The per-source scans accounted for six public producers, three anonymous
regressions, six complete explicit types and ten distinct kernel axiom
reports, each with exactly `propext`, `Classical.choice` and `Quot.sound`.
Five archived source hashes matched the live source, every historical
source snapshot and raw process log matched its corresponding receipt, and
all three archived copies of the official runner had the same hash. The
fresh consumer raw has SHA-256
`2a82c256c70407ab9561eec2a876c5a4c44c27d3bfb6165abed11509f9944387`.
[Successful receipt](Logs/entry-norm-third/receipts.json) ·
[Strict consumer](Logs/entry-norm-third/strict-EntryNormChecks.log) ·
[Reproducible validator](Verification/validate_entry_norm.py) ·
[Independent audit](Logs/entry-norm-audit.json) ·
[Line-by-line axiom scan](Logs/entry-norm-source-scan.json).
