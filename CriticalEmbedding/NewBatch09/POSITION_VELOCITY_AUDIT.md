# Independent audit of the position, velocity and self-Gram budgets

For each material point set `L=frame ∘ strength`. The actual columns
are `L(eᵢ)`; the coefficient `c` is the CB half-coefficient of exactly
these columns and the specified forcing. Expanding `c` in its actual
Euclidean basis gives `∑ᵢ cᵢ L(eᵢ) = L(c)`. Thus the nested operator
evaluation gives the same finite displacement `N` that appears in the
published strain formula. The identities hold for a general strength
operator and in zero coefficient dimension.

## Prices and derivative orders

The original `JetBudget J δ O S` requires class `J` on `O` and the
original weighted table on `S`. The observation set may be empty or
nonopen. The composition of the actual operators costs
`2^J KE KA`. Applying the resulting operator to the actual coefficient
costs another `2^J`, giving position price
`P(J) = 2^J (2^J KE KA) C(J)`. The existing composition and evaluation
maps have bilinear norm at most one, including degenerate spaces.

In the geometric consumer, write `ρ=‖bilinearEntries n‖`. The prior
coefficient theorem supplies
`C(J)=halfCoefficientJetBudget J a (ρ ∑ᵢ Rᵢ) (ρ T)`. Its lower
reserve, its original weighted shape and forcing tables and its local
smoothness hypotheses remain actual inputs. The position estimate
also requires the actual frame and strength tables. No normality or
image hypothesis is needed merely to estimate the displayed field.
Those play their separate roles in obtaining strain equal to negative
forcing.

The differential's full order-`j` operator norm is the order-`j+1`
position derivative norm under the isometric currying identity.
Consequently a position budget through `J+1` gives velocity price
`P(J+1)/δ` through `J`. Applying the existing ordered bilinear Gram
to this same full velocity gives self-Gram price
`2^J (P(J+1)/δ)²`. Its target is the true curried scalar bilinear
operator space with the operator norm. The construction uses no
Hilbert structure on that tensor target. Every label cross term of
the finite displacement is retained.

The global conclusion has both the regularity and observation sets
equal to the whole Euclidean space. Closed support of the forcing
inside the open material window first gives the global position
regularity and the global table at the same price. The same velocity
and self-Gram argument then applies on all space. This uses no
regularity of the comparison, frame or strength outside the window.
The physical multiplier μ and comparisons with other chart positions
or metric corrections are separate operations.

## Checks on the necessity of the inputs

* For width `δ>0`, take `N(t)=t` on `O=S=(−δ,δ)`. Its grade-one
  position price is `δ`; its velocity has norm one. Hence the
  inverse-width factor attains equality already at grade zero.
* Take `F(t)=(t,t²/2,0)`, `μ=1`, and
  `Uₘ=(-t,1,sin(mt))`. This family can be written as a one-column
  frame and identity strength. Every column is normal on `O=(-1,1)`
  and has constant divided row one. Let `W=2ψ` for a fixed smooth
  compactly supported cutoff equal to one near zero with closed support
  inside `O`. The actual entry map has the fixed lower reserve one
  and all the shape, forcing and coefficient budgets can be chosen
  independently of `m`. In particular `c=ψ`. The position `ψUₘ`
  has a common zeroth-order bound. Its velocity at zero is
  `(−1,0,m)` and the quadratic Gram on the unit tangent is
  `1+m²`. This is an explicit failure of inferring a velocity budget
  from the zeroth-order actual position or the coefficient data alone.
* Two identical unit velocities give four upon evaluating the full
  self-Gram on the unit tangent. The two diagonal terms alone give
  two. An anonymous Lean regression tests this tensor value; another
  specializes the derivative price at grade zero on a zero-dimensional
  source. The tests introduce no new public declarations.

## Kernel evidence

The independent consumer requests all five explicit producer types
and nine axiom reports. Four reports concern the reused bilinear,
currying, coefficient-budget and ordered-Gram estimates. The first
Lake process exited one after 85.78 seconds. At the final application
of the finite bilinear budget to the coefficient, Lean inferred the
bare frame field in place of the composed frame and strength returned
by the preceding step. This stopped the run before the independent
consumer. The raw Lake log has SHA-256
`769baeb11aae50365b17e4e84cc08032c920f506c1d0db602815164ed09c4f36`.
[First receipt](Logs/position-first/receipts.json) ·
[First Lake log](Logs/position-first/lake.log).

The second Lake process completed 3,805 jobs in 19.20 seconds. All
five separate strict Lean processes exited zero in 3.88, 3.63, 3.50,
6.78 and 2.96 seconds. The independent audit reproduced the five
source hashes and six raw process hashes. All five explicit producer
types appeared in the fresh output. Each of the nine axiom results
matched the corresponding source line in the Lake log and the fresh
strict declaration. Every result lists precisely `propext`,
`Classical.choice` and `Quot.sound`. The consumer's two anonymous
regressions compiled in the same successful strict invocation.

The final receipt, raw Lake log and fresh consumer output have SHA-256
`5fc1904f7e0c9bd6284da71783fc5ae249ccc3bf071f936a91b97e78e294081a`,
`a7653c3ba78697204d5228de36c5afa8ec125e34bd56800a9dac6a54ab90b466`
and `a1e6009f7036166ec1c610f5c66c6a982093c331f17e9bedbccbd726917b448c`.
[Second receipt](Logs/position-second/receipts.json) ·
[Second Lake log](Logs/position-second/lake.log) ·
[Fresh strict consumer log](Logs/position-second/strict-PositionVelocityChecks.log).

The independent validator also verified the two original runner
digests and ten source snapshots. Only the frame-position module
changed, specifying the arguments of the final evaluation explicitly.
[Independent validator](Verification/validate_position_velocity.py) ·
[Historical audit](Logs/position-audit.json) ·
[Per-declaration scan](Logs/position-source-scan.json).
