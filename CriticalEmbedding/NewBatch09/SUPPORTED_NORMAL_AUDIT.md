# Independent audit of the supported normal displacement

The displacement is the globally defined formula
`N(x) = ∑ᵢ (inImageNormalCoefficient μ F U W x)ᵢ Uᵢ(x)`. At a point
where `W(x)=0`, the ordered entries, adjoint application, Gram inverse
application and half-coefficient are zero by linearity. Consequently
`N(x)=0` even at a singular entry map or an irregular column. Taking
closures gives `tsupport N ⊆ tsupport W`. Compactness of the latter
gives compactness of the former since it is closed. This step is valid
at every value of μ, for an empty family and in zero material dimension.

## Regularity, normality and global jets

On a material window the original coefficient has class `k : ℕ∞ω` when
the actual shape rows and forcing have that regularity and the actual
entry operator is pointwise injective. Class `k` of the columns then
gives class `k` of the finite displacement by multiplication and
addition. Regularity itself needs no image condition. When the closed
support of the forcing lies in the open window, every point of
`tsupport N` already lies in that window. At every other point the
same formula is identically zero on a neighborhood. This gives the
claimed order of regularity on the full material Euclidean space.

Inside the window, normality follows by closure of a normal subspace
under finite linear combinations. The exact strain additionally uses
the actual image hypothesis and the previously proved normalized
two-slot identity. At an exterior point `DN=0` by the zero
neighborhood. Both mixed slots therefore vanish even if the comparison
map is irregular there. The forcing also vanishes, so the full equality
`μ⁻¹ mixed(F,N) = −W` holds there.

The transfer of the position table uses the identical field, grade,
positive width and real price. Every ambient derivative outside
`tsupport N` is zero, including order zero. Thus a table on the
window extends to all space with the same nonnegative price. This
transfer requires the original local position table. A bound for a
coefficient alone still needs true column bounds to give such a
position table. These assertions concern a single Euclidean material
chart. Compatibility of independently constructed displacements on
manifold chart overlaps remains a geometric condition.

## Why the closure is used

Take `F(t)=(t,t²/2)`, `U(t)=(-t,1)`, and `μ=1`. The true normalized
row is one. Let `O=(0,1)` and take forcing `W(t)=t ψ(t)` on `O` and
zero elsewhere. Choose a smooth cutoff `ψ` which is one near zero
and zero for `t≥1/2`. The nonzero set of `W` lies in `O`; its
closure contains zero. The entry operator has the uniform lower bound
one. On `O` all the local data are smooth and admit finite bounds at
each prescribed grade. Near zero the generated coefficient is
`t/2` on the right and zero on the left. The resulting normal
displacement has unequal one-sided derivatives. Thus containment of
the nonzero set alone cannot yield the full-space regularity.

Even forcing smooth on the entire line can exhibit a boundary failure
if the local inverse degenerates. On `O=(0,∞)` choose a smooth
`F(t)=(t,f(t))` with `f″(t)=exp(−2/t²)` for `t>0` and
`f″(t)=0` otherwise, and let `U=(-f′,1)`. The true row is `f″`.
With forcing `exp(−1/t²)` for positive `t` and zero otherwise, the
generated coefficient is `exp(1/t²)/2` on the right. It diverges
toward the boundary even though the forcing extends smoothly. These
examples test weakened auxiliary hypotheses and do not disprove the
paper's global theorem.

## Cutoff derivatives in the metric

Multiplying a normal position by an independently chosen cutoff gives
`D(χN)=χ DN + dχ ⊗ N`. Pairing the second summand with `DF` vanishes
by genuine normality. The quadratic Gram of the full derivative
contains both ordered mixed terms and the pure cutoff term.

For the preceding parabola, take `W(t)=2(1+t)` so the actual
half-coefficient is `1+t` and `N=(1+t)U`. Near zero use
`χ=(1+sin t)/2`, multiplied away from zero by a smooth compact
cutoff equal to one near zero. This gives a legitimate cutoff between
zero and one. At zero, `N=(0,1)`, `DN=(-1,1)` and `χ=χ′=1/2`.
The quadratic Gram of `D(χN)=(-1/2,1)` has value 5/4. The term
`χ² Gram(DN)` alone has value 1/2, the two mixed terms sum to 1/2
and the pure cutoff term is 1/4. The actual metric difference of
`F+χN` is therefore `−1+5/4=1/4`. The supported construction
introduces no such new multiplication.

## Kernel evidence

The consumer requests ten explicit public types, their ten axiom
reports, four reused declarations and two independent regressions. The
regressions use identically zero forcing with arbitrary comparison and
columns, and an empty supporting window with price zero at every grade.
The first Lake process exited one after 21.25 seconds. It built the
field, regularity and strain modules. In the position-jet transfer,
the scalar field of Mathlib's derivative-support theorem was passed
as the first positional argument, which denotes the natural derivative
grade. The failed run stopped before the independent consumer. Its raw
log has SHA-256
`d3cdfb74c6a84183e3788bb9941b4d905dbba3df9e42abdaafcab864606f2800`.
[First receipt](Logs/supported-first/receipts.json) ·
[First Lake log](Logs/supported-first/lake.log).

The second Lake process finished all 3,777 jobs in 9.21 seconds. Each
of the five frozen modules then passed a fresh strict Lean invocation,
in 3.91, 3.69, 7.73, 3.06 and 2.93 seconds. Independent recomputation
matched all five source hashes and the six successful raw process
hashes. The ten explicit producer types and sixteen exact axiom results
appeared in their expected order. Each axiom report matched the actual
source line in the Lake log and the fresh strict declaration. All
sixteen listed exactly `propext`, `Classical.choice` and `Quot.sound`.
The final receipt, raw Lake log and strict consumer log have SHA-256
`811c19a2206fc445dfc5c8d548a23185748b67a4d1d872d315225f45280d4206`,
`db398df9162034f8c5ba4c83348379409e1fce86b12e8c6b8c61fc34cee190df`
and `8ba583b7958ba07fb32a488ba5d0cb441e0ad708bc5c2eea3b3ed0e46ec95bca`.
[Second receipt](Logs/supported-second/receipts.json) ·
[Second Lake log](Logs/supported-second/lake.log) ·
[Fresh strict consumer log](Logs/supported-second/strict-SupportedNormalChecks.log).

The independent validator also reproduced both archived runner hashes
and all ten source snapshots. Only the `SupportedNormalJets` source
changed between attempts.
[Independent validator](Verification/validate_supported_normal.py) ·
[Historical audit](Logs/supported-audit.json) ·
[Per-declaration scan](Logs/supported-source-scan.json).
