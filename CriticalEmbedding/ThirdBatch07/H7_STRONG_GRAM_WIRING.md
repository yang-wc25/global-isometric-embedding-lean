# H7 strong Gram wiring on a common terminal scale

This source-level handoff refines the existing I02c/H7 graph. Q2, R11 and R12 are pending native verification, and the calculations below do not increase the accepted theorem count. Original Installation, signed allocation and physical uniformity obligations retain their owners. The two role analyses are preserved in full below. The R12 phase-one consumer checks a small uniform consequence of the existing Q2 endpoint; it does not create another scalar-budget API.

## Proof-role analysis: the split price and common scale

# From finite signed coefficient budgets to the strong Gram on one scale

Work on the same native chart, with μ>0 and C≥1. Let A denote the finite set of actual donor rows and Iₐ the finite set of signed real Fourier terms in row a. The rows may have different mode lists, phases, offsets, prior widths and budgets. Put g=J+1, h=2^J, h₁=2^g. Write bₐ(y)=∑ℓ qₐℓ(Φ(y))cos(angleₐℓ+nativePhase(φₐℓ,c,s)(y)) for the actual coefficient. The μ/(2C) normalization is applied to the sum of the bₐ times their actual donor columns, exactly once.

## Joint order of choices

1. Fix J, the finite sets, the compact-in-open physical phase windows, fixed smooth lifted phases φₐℓ, and nonnegative raw value ceilings Vₐℓ. They must apply to the elected physical tables for every later permitted C, center and scale. R11 applied row by row yields positive Bₐ independent of Qₐℓ, C and s. Choose B₀=∑ₐBₐ before C. Finiteness permits these choices even for different mode counts. The proof of R11 uses a cosine jet ceiling Pₐℓ chosen before Q from `exists_native_periodic_profile_jet_bound` at grade g. R11's existential Bₐ does not expose its witness numerically.
2. Choose C using h³B₀²/C² and the separate multiplier and strict-window requirements of the physical construction. For this fixed C, select nonnegative Qₐℓ controlling all positive physical derivatives of the actual qₐℓ up through g in their own widths rₐℓ. These bounds must be uniform before the subsequently free center, terminal ratio, radii and offset choices to which they are applied. Independently obtain post-C nonnegative column prices Gₐ for the corresponding actual donor units. A bound obtained after fixing the very ratio to be shrunk does not justify this order.
3. R11 gives δₐ=(1+∑ℓQₐℓ)⁻¹. Without using a minimum of a nonempty set, choose δ*=(1+∑ₐ∑ℓQₐℓ)⁻¹. Positivity and nonnegative finite sums give 0<δ*≤δₐ≤1. When rₐℓ≥rprev, imposing t_last=s/rprev≤δ* covers every ratio. If only rₐℓ≥cₐℓ rprev with cₐℓ>0, require t_last≤min(1,cₐℓ)δ* for every active term. In the absence of width comparability, one must prove s/rₐℓ≤δₐ directly on the chosen simultaneous scales. Reducing r₀ after freezing all ratios does not reduce s/rprev. The empty A and empty Iₐ cases are immediate.
4. In every permitted chart, the raw assumptions include C^g of the true qₐℓ on Ω, their values on Φ(S), their positive derivative bounds there, and Φ(O)⊆Ω, Φ(S)⊆K, s≤1. Then at this one s all actual bₐ have `JetBudget g nativeScale O S (b a) (B a)`. An equality of their prescribed Fourier expressions with the physical coefficient on O transfers these budgets. The columns separately require C^g on O, norm ≤1 on S, and actual `positiveJets J S (Vd a) (t*G a)` with 0≤t≤1. R11 does not provide the column inputs.

## Direct uniform result and a sharper allocation

For direct use of Q2 put U=∑ₐBₐGₐ. The normalized full operator Gram of the actual strong packet has the frozen Q2 price

    h³ B₀²/C² + t h³(2 B₀ U + U²).

Every coefficient appearing in the first summand was chosen before C. The post-C scalar derivative prices only restrict the admissible δ*. The only post-C prices still visible in the displayed expression are in the t term. This proves uniformity of the pure coefficient under the joint scale constraints. It does not itemize the positive scalar derivative contributions by separate algebraic summands because R11 absorbed them in the chosen amplitude ceiling.

To display each such price with an explicit factor t, retain the same-old arithmetic one step earlier in the original R11 proof. Assume that the actual same t used for the column budget also bounds every s/rₐℓ; this is a separate implication to check if the physical widths differ. For each a,ℓ, `NativeCircleJets.previous_width_positiveJets` bounds the positive orders of qₐℓ∘Φ by tQₐℓ. The value is bounded by Vₐℓ. The *whole* grade-g budget of qₐℓ∘Φ is therefore at most Vₐℓ+tQₐℓ. The price Pₐℓ still pays the full terminal cosine through g. Apply `JetBudget.smul` and finite addition to get the actual row price Dₐ+tEₐ, where

    Dₐ = h₁ ∑ℓ Vₐℓ Pₐℓ,       Eₐ = h₁ ∑ℓ Qₐℓ Pₐℓ.

The Dₐ are fixed before C. This derivation uses the original physical hypotheses and source APIs; it cannot be read from the single existential output Bₐ of R11. Put D=∑Dₐ, E=∑Eₐ, U₀=∑DₐGₐ, U₁=∑EₐGₐ. Q2 with the actual row prices Bₐ(t)=Dₐ+tEₐ yields B₀(t)=D+tE and B₁(t)=U₀+tU₁. Since all are nonnegative and t≤1, the full Q2 price is bounded above by

    h³ D²/C²
      + t h³[(2DE+E²)/C² + 2(D+E)(U₀+U₁) + (U₀+U₁)²].

Indeed (D+tE)²=D²+2tDE+t²E², and both factors inside the already t-priced second Q2 term are bounded by their values at t=1. Every occurrence of a post-C scalar derivative price Qₐℓ and every occurrence of a post-C positive-column price Gₐ now has an explicit external t. The bound is on the actual normalized Gram operator, including coincident angular terms and all ordered cross-donor pairs. Its pre-C coefficient h³D² can even vanish when the actual value bounds do. This second calculation can be used with any t≤1 that dominates all the ratios, independently of the smaller threshold required for direct R11 consumption.

## What the calling code can use

The existing public call chain for the explicit allocation is `exists_native_periodic_profile_jet_bound` for the signed cosine rows, `NativeCircleJets.previous_width_positiveJets` on the genuine pulled-back amplitudes, `JetBudget.smul` and finite addition, then `StrongDonorGram.strong_gramOperator_divided_slow_column_jets` on the actual packet and columns, and `JetBudget.le` with the numerical inequality. R11's private proof can be called only inside its own checks source. Its argument may be reused in another file from the original public APIs. No change to the frozen checks source or a new public endpoint is required to state this wiring. Native acceptance of the pending sources is tracked separately.

R9 uses the same Q2 price inside the full quadratic estimate. Its separately μ-priced tangent interaction uses Dₚ=B₀+B₁. Its existing bound therefore allows a post-C column price in a μ term, even after the pure C⁻² coefficient has been isolated. R9's head has 0<μ≤1 and 0≤t≤1 as independent hypotheses; by themselves these do not imply μ≤t. For a physical specialization with the actual inequality μ≤t_last (TeX 2253–2256) one may charge that portion to t_last. Otherwise one must retain the μ allowance or reprice the actual tangent interaction using 1+tGₐ in the original TangentGramJets estimate. This distinction does not affect the strong self-Gram conclusion of Q2. Identification of the genuine signed bₐ, its pre-C values, and actual old-frame uniformity remain the election and original Installation obligations.

## Reuse-role analysis: one actual strong position

# R11 scalar budgets inside the complete Q2 strong Gram

The following is a direct instantiation of existing analyses. No new theorem statement or claim is proposed. It gives both the usual split H7 estimate and, by exploiting Q2's amplitude parameter, the pure C⁻² price for the actual full strong self-Gram. All equalities are for the actual packet, including arbitrary donor overlaps and repeated axes.

## One threshold for all scalar fields and old columns

Fix J and a finite donor set L. For each j∈L fix its actual finite list Iⱼ of real signed Fourier rows, the physical phases φⱼᵢ and common compact/open phase window K⊆Ω, and pre-C coefficient value bounds Wⱼᵢ≥0. Apply the R11 proposition with n,J,Iⱼ,φⱼ,K,Ω,Wⱼ to obtain a number Bⱼ>0 and its remaining implication. Select Bⱼ on the finite eligible subtype before C, any raw positive-derivative prices or fields. Extend the table outside L by zero if an ordinary function on the entire donor index type is required. Let B₀=∑ⱼ Bⱼ.

After C, receive nonnegative scalar positive-derivative prices Qⱼᵢ and column positive-derivative prices Uⱼ, uniformly over the centers and admissible scales that remain. Choose

    δ = (1 + ∑ⱼ∈L ∑ᵢ∈Iⱼ Qⱼᵢ + ∑ⱼ∈L Uⱼ)⁻¹.

For each j, this is ≤ δⱼ=(1+∑ᵢ Qⱼᵢ)⁻¹, the exact threshold supplied by R11. It also obeys δUⱼ≤1. These inequalities follow from nonnegativity inside the finite sums and inversion of positive reals. Empty donor or character lists do not require a minimum of an empty set. If only the ordinary split Q2 result is sought, the column sum is unnecessary in δ and the original physical width t remains in Q2.

On the physical chart Φ(y)=c+s y require 0<s≤1, Φ(O)⊆Ω, Φ(S)⊆K, and S⊆O with O open. The scalar widths satisfy s/rⱼᵢ≤δ. Let fⱼ be the actual R11 row sum of qⱼᵢ(Φy) cos(angleⱼᵢ+nativePhase φⱼᵢ c s y); R11 uses the C^(J+1) physical q, their zeroth-order Wⱼᵢ and positive weighted Qⱼᵢ on Φ(S). It delivers JetBudget (J+1) nativeScale O S fⱼ Bⱼ for each donor. If the strong map's unscaled scalar is separately named bⱼ, the actual elected allocation must give Set.EqOn bⱼ fⱼ O, or regularity on O plus equal germs around S. The full jet budget then transfers by ContDiffOn.congr, openness and EventuallyEq.iteratedFDeriv. In particular no assumption of a Gram bound, nor of the desired bⱼ budget itself, is used. A pointwise match only on S gives scalar values and does not transfer positive jets.

For the pure price require also s/rcolⱼ≤δ for the actual previous column widths. If Vdⱼ(y)=Vphysⱼ(Φy) with the true scaled positive physical table through J+1 at rcolⱼ bounded by Uⱼ, use NativeCircleJets.previous_width_positiveJets J S (Vphysⱼ) c s rcolⱼ ... to get positiveJets J S Vdⱼ ((s/rcolⱼ)Uⱼ), hence positiveJets J S Vdⱼ 1. The same inference applies if the physical owner supplies the corresponding ratio bound on the actual native columns. We still need their true native C^(J+1) regularity on O and ‖Vdⱼ(y)‖≤1 for y∈S. Those are the existing Q2 hypotheses on the actual columns. The two finite price tables price separate objects; Qⱼᵢ is not the column allowance Uⱼ.

## Exact Q2 calls

For the split H7 result use StrongDonorGram.strong_gramOperator_divided_slow_column_jets with the actual J,O,S,L,b,Vd, scalar table B, column table U, and μ,C,t. Supply the R11-derived bⱼ budgets, old column regularity/unit bounds, and positiveJets J S Vdⱼ (t Uⱼ). This directly returns the normalized Riesz Gram operator budget H³B₀²/C² + tH³(2B₀B₁+B₁²) with H=2^J and B₁=∑ⱼBⱼUⱼ. The conditional geometric original may pay U only after C.

For a pure C⁻² result one need not derive a smaller conclusion from that already coarse split inequality. Apply the **same public Q2 theorem a second way**:

    J,O,S,L,b,Vd unchanged; scalar prices B unchanged;
    column price function = fun _ => 1;
    amplitude μ′ = μ/C; theorem strength C′ = 1; theorem parameter t′ = 1.

Here C≥1 and μ>0 give μ′>0. The last Q2 premise is positiveJets J S Vdⱼ (1·1), obtained above by the later physical smallness. The actual native position in this Q2 application is

    (μ′/(2*C′)) • packetPosition L b Vd = (μ/(2*C)) • packetPosition L b Vd.

It is the original strong physical position in native coordinates, not a different donor field. Q2's internal B₁′=∑ⱼBⱼ·1=B₀, so its price equals **4 H³ B₀²**, independent of C and all late derivative tables. Q2's output normalization here is ((μ/C)²)⁻¹. Apply NativeAccelerationJets.JetBudget.const_smul with the nonnegative scalar (C²)⁻¹; use (C²)⁻¹·((μ/C)²)⁻¹ = (μ²)⁻¹ and the position identity. This gives the exact desired JetBudget J nativeScale O S of x ↦ (μ²)⁻¹ • gramOperator ((μ/(2*C)) • packetPosition L b Vd) x at price **4 H³ B₀²/C²**. Its numerator was fixed before C. This uses no factor from a polarization estimate and no choice of half of the donor pairs.

The module StrongCoefficientBudgetChecks intentionally keeps strong_coefficient_budget_consumer private. It has no public scalar theorem that an unrelated Installation module could ordinarily import. The row application above is literal in its own checks module; any future cross-module kernel check must respect this visibility. The original owner may directly use the public primitives previous_width_positiveJets, exists_native_periodic_profile_jet_bound, JetBudget.smul/add and Q2. This handoff does not depend on a generated private Lean name or a change to frozen source. The actual finite Fourier allocation, support/phase identification, bounds Wⱼᵢ and late but noncircular old-price availability remain the original #3/#4/#7 geometric inputs.

## Sources and ownership

* CriticalEmbedding/ThirdBatch07/StrongCoefficientBudgetChecks.lean, current combined candidate c2c6a2fd68d42ecbb35cfc5b59c263a1a9661361, unchanged. R11 blueprint commit 2a79cf326d94da1899429c601d95594a5548657d froze the explicit δⱼ. The true scalar source and Q2 candidate are pending their separate verification gates.
* CriticalEmbedding/ThirdBatch07/StrongDonorGram.lean:38, public Q2, blob 284c2afdef30604e1b60a8dde0d9fda19c5e5bd5. CriticalEmbedding/Installation/NativeAccelerationJets.lean:86, weighted constant-scalar price, blob ee71b7160c7c263dea1551c6d3897382b15b3701. CriticalEmbedding/Installation/NativeCircleJets.lean:101, positive-width gain, blob a5f6a0d3ab6f72431a6dad76c1d236e79f57a836. CriticalEmbedding/Installation/NativePhaseJets.lean:107, actual fixed terminal profiles, blob f9d7c0c2965e8ea583ce806c849d056e0f6725d0.
* Fresh full Issue #1 read contained 831 comments through 7464428601. Original Incidence #3 (7415612333), Coefficients #4 (7415616057), and Installation #7 (7415640545) retain their scopes. The third-batch I02c/H7 claim and its R11 check (7464039870) concern conditional local estimates; the latest other groups' comments cover their own H8/H10/Riesz/immersion/scale and publication work. No separate duplicate claim is needed for this calculation. The proposed internal dimension adjustment (7463278557) is orthogonal to this dimension-generic, finite-set calculation.

## Independently checked R9 tangent boundary

The frozen R9 tangent price is

`μ H [2 H₁ (Am + (B₀+B₁)/2) Lt + Lt²]`,

with `B₁=Σ Bⱼ Qcolⱼ`. Its expansion has the additional term `μ H H₁ B₁ Lt`. R9 currently assumes `0<μ≤1` and `0≤t≤1` independently. These do not imply a uniform bound of that additional term by a multiple of `t`. The fixed paper H7 allows an `O_C(μ)` price, so keeping this allowance is consistent with the stated interface. If the geometric application wants to place it under `t`, it must prove the actual common-scale relation `μ≤t_last≤t`; TeX 2251–2256 supplies the construction of `μ_i=A∏_{j≤i}t_j≤t_i` after `0<A≤1` and all ratios are bounded by one. Shrinking `r₀` with the ratios fixed does not provide a missing ratio inequality.

An alternative calculation can use the original `TangentGramJets.dividedChange_native_jets` on the same data, with actual donor-column grade price `1+tQcolⱼ`, and native base price `H₁[Am+(B₀+tB₁)/(2C)]`. Its additional post-C contribution is then `μ H H₁ t B₁ Lt/C≤t H H₁ B₁ Lt/C`, while the remaining tangent contribution stays explicitly μ-priced. This requires a new application of the original bound to the actual fields; the existing R9 upper bound cannot simply be made smaller by algebra. No frozen candidate has been changed to implement this optional refinement.

The original independent reviewer checked both complete role notes and these two alternatives against the fixed Q2, R9, TangentGramJets source and the actual paper scale order. This is a static mathematical review, not a new Lean result or a paper counterexample.
