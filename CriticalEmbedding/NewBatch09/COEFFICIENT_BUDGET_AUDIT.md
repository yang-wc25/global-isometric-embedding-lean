# Independent audit of the actual half-coefficient budget

The manuscript chooses a controlled right inverse for a particular
strengthened normal reading at lines 2521–2526, and uses its half
coefficient for the forcing at lines 3055–3058. The coefficient here
uses the actual rows and ordered-slot coordinates of the preceding IL
construction. All weighted tables use the original definition
`Installation.WeightedJetBound J δ O`. It requires a nonnegative
budget and bounds the full Fréchet derivatives of every order through
`J` at every point of the same open set.

## Derivation of the price

Let `ρ = ‖bilinearEntries n‖`. If the row budgets are `Rᵢ` and the
full forcing budget is `T`, fixed linear postcomposition gives the
forcing-entry budget `V = ρ T`. The map sending a form to the operator
`e ↦ eᵢ • form` has norm at most one since `|eᵢ| ≤ ‖e‖`. The finite
sum and the same postcomposition therefore give the actual synthesis
entry operator `A` budget `M = ρ ∑ᵢ Rᵢ`. Both halves of this
calculation preserve every ordered tensor slot.

The class `A(x) ∈ firstJets B a` supplies `a ‖v‖ ≤ ‖A(x)v‖` on all
directions. Squaring for `a>0` supplies the Gram's required coercivity
`a²`. The `B` bound is part of the specified class. The ensuing
estimate uses the row table for the upper jets, so its price can omit
`B`. The complete sequence of magnitudes is

| Actual field | Grade-`J` bound |
|---|---|
| Gram `A†A` | `2^J M²` |
| Gram inverse | `H = slowInverseMajorant ((a²)⁻¹) (2^J M²) J` |
| `G = A (A†A)⁻¹` | `L = 2^J M H` |
| Adjoint `G†` | `L` |
| Half coefficient `(1/2) G†(entries W)` | `(1/2) 2^J L V` |

The adjoint is an isometry of the actual operator spaces. Its
identification with the IL coefficient uses the true Gram identities
on the injective open set, sufficient for all ambient derivatives at
its points. The final application uses the published scaled Leibniz
bound with shift zero and arbitrary positive `δ`. Multiplication by
one half occurs once after that application.

At grade zero the price is `(1/2) M (1 + (a²)⁻¹) V`. A zero row
budget gives zero at every grade. In particular, with no columns the
empty sum is zero. In zero material dimension the entry operator also
has zero norm. On the empty window the numerical budget remains
nonnegative by the input tables and the nonnegative inverse majorant.
The two arithmetic identities are separate Lean consumer regressions.

## A physical family testing uniformity

Let `F(x,y,z)=(x,y,z,x²/2,y²/2,z²/2)` and `μ=1`. Write
`E₁=(-x,0,0,1,0,0)`, `E₂=(0,-y,0,0,1,0)` and
`E₃=(0,0,-z,0,0,1)`. All three fields are normal throughout the same
chart for this actual immersion. Choose columns
`U₁=E₁`, `U₂=E₁+εE₂` and `U₃=E₃`, with `0<ε≤1`. Their absolute
normalized shape rows are the constant diagonal forms with diagonals
`(1,0,0)`, `(1,ε,0)` and `(0,0,1)` respectively. Forcing
`W=diag(0,1,0)` belongs to their exact image. Every original row and
the forcing has bilinear operator norm one, and their positive-order
jets vanish. Their whole-window tables consequently have the common
budget one at all grades and every positive width.

Each true entry map is injective, but the generated half-coefficients
are `(−1/(2ε),1/(2ε),0)`. Applying the entry operator to the unit
coefficient vector `(−1,1,0)/√2` gives norm `ε/√2`, so its numerical
lower reserve tends to zero in precisely the norms used in the bound.
The physical displacement stays `E₂/2` and has normalized strain
`−W`. Thus a uniform coefficient price across this family requires
the quantitative class premise even when the prescribed strain and
the physical displacement stay fixed. This example tests dropping a
premise of the budget theorem.

On a fixed compact patch a fixed continuous injective operator field
can have its own positive lower bound. Preselecting a common reserve
over a family of scales and frames is a different quantifier. Relating
the reserve in the ordered-entry Euclidean norm to the paper's
stress-fiber metric also requires the corresponding quantitative norm
comparison. The compactness theorem, the frame/strength construction
and the actual image condition belong to their respective producers.

## Regularity and the displacement

The original quantitative inverse export uses C∞ of the actual
operator and forcing fields, even for a finite output table. Smooth
actual shapes and forcing yield those inputs here. The coefficient
table applies to the auxiliary Gram coefficient for any forcing.
Membership in the actual synthesis image, C² of the comparison map
and genuinely differentiable normal columns on the open window
give the concluding full strain of the same displacement
`N=∑ᵢ cᵢ Uᵢ`. The normal strain is `−W`. Estimates for `N`, its
velocity, the historical mixed term and its quadratic Gram require
their respective actual field data. These local estimates alone
do not establish the global embedding theorem.

## Kernel evidence

The independent consumer requests the eight public producer types,
all eight axiom reports, the six original dependencies in the table
calculation and the two arithmetic regressions. Its first Lake process
exited one after 14.89 seconds. The generic half-coefficient module
built. In the row-to-operator estimate Lean required the actual
coordinate projection to be unfolded when applying
`PiLp.norm_apply_le`. The error stopped this scope before any fresh
strict process ran. The raw Lake hash is
`34cccd58ed77f1680e9a2a6ee94d79b9eb6a84a98224195c222fb402b9be255c`.
[First coefficient receipt](Logs/coefficient-first/receipts.json) ·
[First coefficient Lake log](Logs/coefficient-first/lake.log).

The second Lake process finished all 3,776 jobs in 17.19 seconds. All
four sources then passed separate strict Lean invocations with warnings
treated as errors, in 8.01, 3.85, 5.09 and 2.37 seconds. The independent
review reproduced the four frozen source digests and all five raw process
hashes. All eight full type queries and sixteen axiom queries matched
the fresh strict output. Each axiom report also matched the actual
declaration and source line in the Lake log. Every result listed
`propext`, `Classical.choice` and `Quot.sound`.

The receipt, raw Lake log and strict consumer log have SHA-256
`1df7f669373649958d83f208a6ad2068480875d730340ce1959a6f43e6c36691`,
`643dff9931c2e50130a66ca708189c0eed7f45c9a15b63c2c78359a52923d3d2`
and `8a041b7b60103baf8ac5d293366f0c94e570c18d074b89dc45a44ba40ecd2ac2`.
[Second receipt](Logs/coefficient-second/receipts.json) ·
[Second Lake log](Logs/coefficient-second/lake.log) ·
[Fresh strict consumer log](Logs/coefficient-second/strict-CoefficientBudgetChecks.log).

The archived first and second runners and all eight source snapshots
match their original digests. Only the row-to-entry budget source
changed between attempts. The standalone verification script checks
both archives, all final source digests and the exact order, names
and source locations of the sixteen reports.
[Independent validator](Verification/validate_coefficient_budgets.py) ·
[Historical audit](Logs/coefficient-audit.json) ·
[Per-declaration scan](Logs/coefficient-source-scan.json).
