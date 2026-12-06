# C07.H7Cross.R9 — actual masked terminal update and its fast Gram comparator

This is a refinement of I02c/H7 in the existing dependency graph and Issue 1, within the original ThirdBatch07 ownership. It assembles the actual masked physical main with the original donor and tangent update. It does not claim the remaining geometric dictionary, old/Fourier linear cancellation, second fundamental array, Installation, or global Theorem 1. Accepted inventory is still ten theorems and five definitions.

## Scope, order and verification gate

Only `CriticalEmbedding/ThirdBatch07/MaskedTerminalQuadratic.lean` and `CriticalEmbedding/ThirdBatch07/MaskedTerminalQuadraticIndependentChecks.lean` are reserved for this leaf. The sole new public theorem will be `CriticalEmbedding.ThirdBatch07.MaskedTerminalQuadratic.exists_masked_terminal_quadratic_fast_gram_budget`; all helper declarations are private. Original proof writes the producer, original audit writes and independently checks a complete full-type consumer and actual axiom query, original reuse reviews physical-to-native and donor-support wiring. Root remains sole remote writer. No new team, descendant, branch, scheduler or native queue is created by this plan.

Before any producer or consumer body, root must publish this complete head and micro-DAG against latest main using expected_sha and force=false, then root and the original audit must each fetch and compare every published file in full at the immutable commit. Q3/R7/R8 and all of their required native gates remain pending; a downstream source that typechecks only after assuming their unverified local bodies cannot count as accepted. Future acceptance requires real producer Lake build and strict Lean exit0, independent full consumer/type/actual #print axioms, only standard Lean axioms, and the explicit integration gate. All actual failures and exact frozen inputs are retained.

The complete public head including its final newline is 3473 UTF-8 bytes, Git 7945674ac7e664757b780f2015f876a14431f369, SHA-256 b18c7aac799c3ee636494a6cc9c6a9a96ae2fe25eb560ebf78f51b91be2a7ed8. Root, proof, reuse and audit have independently reviewed the candidate. The fixed source paper is commit 60a95780c6dbbfca98a43b67b6837965cf17ff1d, papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex. This note uses its actual native position/terminal Gram formulas, not a new theorem statement for the manifold.

The initial live ownership refresh was main 964e9ec0db76ee11332c1dc9b532e38446f15847, tree 7b6bacdc68d6e029215f6dd1730c3da997ddd3ed. Relative to the already double-read R8 phase commit 7c85327330576c8e638509d8cee4cec5bcf3f434, the four commits touch only ThirdBatch01/04/05/08. No root control, dependency pin, original Installation, own source, AGENTS or claims-path addition appears in that complete delta. Original issue inventory and continuous full-body increments were read through 7463217162. The live refresh immediately before publication and the independent immutable readbacks will be recorded in the publication receipt; this is not a competing ledger.

At 2026-12-06T19:19:38.483630+00:00 the four actual receipts (Q1-attempt02, R4-attempt02, Q2-attempt02 and R6-attempt01) still say WAITING_FOR_LOCK with commands=[]. The preceding four actual session polls returned no new output. They use the same critical lock, device 65040/inode 934756. No waiting record, static review or cached dependency is reported as a native pass. R8 producer 10518B/Git56b25307ca19ce868640ee24cfccedccfed64c07 and consumer 2498B/Git9839056edce298b4a67364fdce4086592f79d2a7 have static reviews only.

## Local-germ requirement for the implementation

Every postcomposition with a fixed weak-coordinate functional or fixed CLM evaluation must use the genuine local ContDiffAt consequence of ContDiffOn on the open O at points of S. In blocks C and D below, a convenient norm formula with a global ContDiff prerequisite may not be applied from merely ContDiffOn. The local `(ContinuousLinearMap.apply ℝ V v).iteratedFDeriv_comp_left` route already fixed for R8 applies here as well. Function equality on O is transported to higher jets by eventual equality at each point of S. No extra global regularity premise may be added. At the fixed Mathlib pin, Bounds.lean:549 `ContinuousLinearMap.norm_iteratedFDeriv_comp_left` and :567 `norm_iteratedFDeriv_clm_apply_const` take a local ContDiffAt assumption and are suitable. The different equality `iteratedFDeriv_clm_apply_const_apply` in Comp.lean:563 asks for global ContDiff and is not used.

# A same-position consumer for the transported weak main and the full quadratic discrepancy

The following originally read-only proposal is frozen as this staged interface. It joins the already specified local actual positions of Q3 and R7 on the one native chart of TeX 2067–2069, 2122–2141 and 2188–2206. It consumes the original physical budgets and the true supported range/column orthogonality. It describes a masked-main subfamily and the original strong/tangent quadratic update. At this stage there is no source implementation or native result; ownership and remote publication follow the scope and gate above.

## Candidate public head

```lean
import CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor
import CriticalEmbedding.ThirdBatch07.FourModeResidualPacketGram
import CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition
import CriticalEmbedding.ThirdBatch07.TransportedResidualGram

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
namespace CriticalEmbedding.ThirdBatch07.MaskedTerminalQuadratic
variable {n d N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
```

```lean
theorem exists_masked_terminal_quadratic_fast_gram_budget
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ Λ ≥ (1 : ℝ), ∀ (M P R : ι → ℝ) (c : D) (s : {w : ℝ // 0 < w})
      (rm rT ru : ι → {w : ℝ // 0 < w}) (t : ℝ), (s : ℝ) ≤ 1 →
      0 ≤ t → t ≤ 1 →
      (∀ i ∈ I, (s : ℝ)/(rm i : ℝ) ≤ t ∧
        (s : ℝ)/(rT i : ℝ) ≤ t ∧ (s : ℝ)/(ru i : ℝ) ≤ t) →
      ∀ (O S : Set D) (m : ι → D → ℝ) (T : ι → D → F →L[ℝ] V)
        (u : ι → D → (Fin 2 → F) × (Fin 2 → F)) (angle : ι → ℝ)
        (L : Finset κ) (b : κ → D → ℝ) (Vd : κ → D → V) (B Q : κ → ℝ)
        (old tangent : D → V) (μ C Lt : ℝ),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      (∀ i ∈ I, JetBudget (J+1) (rm i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (m i) (M i)) →
      (∀ i ∈ I, JetBudget (J+1) (rT i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (T i) (P i)) →
      (∀ i ∈ I, JetBudget (J+1) (ru i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (u i) (R i)) →
      0 < μ → μ ≤ 1 → 1 ≤ C → DifferentiableOn ℝ old O →
      JetBudget (J+1) nativeScale O S tangent Lt →
      (∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j)) →
      (∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O) →
      (∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1) → (∀ j ∈ L, 0 ≤ Q j) →
      (∀ j ∈ L, positiveJets J S (Vd j) (t * Q j)) →
      (∀ y ∈ O, ∀ i ∈ I, ∀ j ∈ L,
        y ∈ tsupport (fun z => m i (c + (s : ℝ) • z)) → y ∈ tsupport (b j) →
        ∀ z : F, inner ℝ (T i (c + (s : ℝ) • y) z) (Vd j y) = 0) →
      let freq := fun k : Fin 2 => (k.val : ℤ) + 1
      let modes : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun (i : ι) (y : D) => angle i + nativePhase (φ i) c s y
      let pos := fun (y : D) => ∑ i ∈ I, m i (point y) • T i (point y)
        (harmonicPrimitive modes freq (u i (point y)).1 (u i (point y)).2 (θ i y))
      let fast := fun (y : D) => ∑ i ∈ I, (fderiv ℝ (φ i) (point y)).smulRight
        (m i (point y) • T i (point y)
          (harmonicPrimitiveVelocity modes freq (u i (point y)).1 (u i (point y)).2 (θ i y)))
      let main := μ • pos
      let strong := (μ/(2*C)) • packetPosition L b Vd
      let Z := main + strong + μ^2 • tangent
      let G := fun (Y : D → V) (y : D) => nativeChartGramForm (fderiv ℝ Y y)
      let oldMixed := fun (y : D) =>
        (ContinuousLinearMap.toSesqForm (fderiv ℝ Z y)).comp (fderiv ℝ old y) +
        (ContinuousLinearMap.toSesqForm (fderiv ℝ old y)).comp (fderiv ℝ Z y)
      let H := (2:ℝ)^J
      let H₁ := (2:ℝ)^(J+1)
      let W := ∑ i ∈ I, M i * P i * R i
      let Am := (d:ℝ) * Λ * W
      let B₀ := ∑ j ∈ L, B j
      let B₁ := ∑ j ∈ L, B j * Q j
      let Dp := B₀+B₁
      JetBudget J nativeScale O S
        (fun y => (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y) -
          nativeChartGramForm (fast y))
        (H^3*B₀^2/C^2 + t*H^3*(3*Am*Dp + 2*B₀*B₁ + B₁^2) +
          μ*H*(2*(H₁*(Am+Dp/2))*Lt + Lt^2) + Λ*t*W^2)
```

## Genuine assembly

1. Obtain R7's constant C₇ for this very finite phase family, and each R8 constant C₈ᵢ at grade J and output fibre **F**, not V. These constants precede all physical prices. Set Λ=1+C₇+ΣᵢC₈ᵢ, so Λ≥1 and it majorizes both kinds of constants, even for I empty. This choice also precedes the donor index set, its budgets, every scale, μ,C,t and the old/tangent fields. It may depend on the fixed dimensions, as do the original quantified maps.
2. Let e=EuclideanSpace.basisFun (Fin d) ℝ in the actual local weak model F (Mathlib/PiL2.lean 782). Put Rnodeᵢ(y)=harmonicPrimitive … uᵢ(Φy) θᵢ(y), aᵢₖ=(mᵢ∘Φ)·⟨eₖ,Rnodeᵢ⟩ and Uᵢₖ(y)=Tᵢ(Φy)eₖ. Apply R1 `masked_transport_packet_eq` to {i} using this actual row-specific Tᵢ∘Φ, then sum over i∈I, simplify the singleton products and reindex via Finset.sum_product. This gives equality of the Q3 unscaled product-indexed packet to pos for all y. In particular the same main and Z enter every derivative and oldMixed. No bridge equality is assumed.
3. Apply R8 to the actual mᵢ,uᵢ with transport constantly the identity on F, its raw physical price 1, and any admissible width such as s. The identity CLM norm is ≤1, and all its positive derivatives vanish. Thus the native J+1 price of y↦mᵢ(Φy)Rnodeᵢ(y) is ≤Λ Mᵢ Rᵢ. Contract with `innerSL ℝ (e k)`, of norm one for each actual k, and move the real scalar through the inner product. This yields Q3's exact aᵢₖ at the same price, with one mask factor. It uses only the R8 finite-order raw hypotheses; no C∞ assumption on uᵢ or raw amplitude estimate on aᵢₖ appears.
4. Pull Tᵢ back along the same Φ. Its physical J+1 price Pᵢ at rTᵢ gives full native grade J at Pᵢ and positive derivatives through J+1 at (s/rTᵢ)Pᵢ≤tPᵢ by `previous_width_positiveJets`. Its native C^(J+1) regularity follows by affine composition. Evaluate at fixed eₖ to supply all three Q3 column inputs, with no dimension constant for evaluation. Since tsupport(aᵢₖ) is contained in the true native mask support by `tsupport_mul_subset_left`, the actual overlap/range hypothesis supplies Q3 orthogonality at every common-support point by substituting eₖ. The ambient fixed coordinate basis would not give those orthogonality inputs.
5. The expanded Q3 amplitude/column price is exactly
   ΣᵢΣₖ(Λ Mᵢ Rᵢ)Pᵢ = (d:ℝ)ΛΣᵢMᵢPᵢRᵢ = Am.
   This remains valid with d=0, with empty families, and with nonnegative zero prices. Instantiate Q3 with its original strong/tangent/old inputs, this explicit product index, the derived aᵢₖ/Uᵢₖ inputs, and the same C,μ,t. Transport its output along step 2. It supplies the first three displayed costs with G(main) still subtracted inside the divided field.
6. Instantiate R7 independently on exactly the same Φ, m,T,u,θ and pos,fast as in steps 2–5. Enlarge C₇ t W² to ΛtW²; R7 controls G(pos)−nativeChartGramForm(fast), including all inter-row terms. R8 supplies finite-grade position smoothness if needed, or one proves C^(J+1) from the explicit finite expressions. On O, `fderiv_const_smul` gives d(main)=μd(pos). In two real slots this implies (μ²)⁻¹G(main)=G(pos), using μ>0, scalar quadratic homogeneity, and extensionality of the continuous bilinear form. The proof only needs equality on O and may transfer jets to S by local eventual equality.
7. Add the Q3 and R7 JetBudgets at the displayed sign. The normalization from step 6 makes the resulting **field** equal to μ⁻²[G(old+Z)−G(old)−oldMixed]−nativeChartGramForm(fast). The two ordered old pairings retain exactly d(old) and dZ for the updated position. At no point is a final Gram, fast/self mismatch, integral of the fast field, or previous normalized shape bound used as an input. Λ does not occur in the C⁻² coefficient. For that coefficient to be uniform in C, the donor family and B₀ must still be bought before C in the actual geometry.
8. This is only the quadratic statement for exactly the specified masked main. Three master characters of a master row can be represented as three separate one-cosine four-mode rows with properly linked physical character lifts, signs, true master transport and mask, as detailed in the previous handoff. The range hypothesis requires those newly encoded active rows to use suitable rank-one transports and supported donor buffers; a single global range assertion for every master axis is unwarranted. For H7 still identify the genuine common weak transport and elected material table on the actual manifold, certify the old/background/Fourier linear payment and remaining means, construct the physical budgets from that one old global graph, and independently treat the second fundamental array. There is no global target conclusion attached to this local result.

**Reuse and need for a public consumer.** The direct dependencies are Q3 frozen head 077e9e40, R7 frozen head 6443a2ad, R8 frozen head 41a85af8, and the native-validated R1 `masked_transport_packet_eq` in TransportedResidualGram.lean at 0be96edcf206c9f756c7c27d76aae0f8705c8fea. R2 itself bounds only the mixed main–strong cross. Existing R3 requires smooth-to-infinite-order u, and the existing full donor/tangent estimates have neither the physical four-mode main nor its fast comparator. No direct public endpoint in the locally retained Installation/ThirdBatch07 sources or claim cache has these original physical inputs, same-map identification and separated normalized full-form conclusion. This is more than a head-only check of one already matching theorem: singleton R1 reindexing, coordinate budgets, real overlap transfer and the open-set normalized cancellation all have to be proved. If only the downstream anonymous consumption is wanted, the very same full type and proof could be an `example`; the nontrivial bridge obligations do not disappear. One public instance is justified if the actual owner will consume the result for the terminal Fourier comparison. Dependency native gates and live ownership recheck remain with root.


## Fine proof dependency table

# R9 proof blocks under the frozen candidate head 7945674a

Read-only proof architecture. All named endpoints below are actual declared interfaces from the existing local sources. Q3, R7 and R8 still require their independent native gates before a new consumer could be accepted. No production declaration is added by this plan.

| Block | Existing inputs | New local obligation / output |
| --- | --- | --- |
| A. Uniform prices | `FourModeResidualPacketGram.exists_residual_packet_fast_gram_comparison` for the true V-valued family; `MaskedFourModeFinitePosition.exists_masked_fourModePrimitive_finite_position_budget` for each φᵢ with output F | Choose C₇ and C₈ᵢ on the subtype of I first; Λ=1+C₇+ΣC₈ᵢ. Obtain C₇≤Λ and C₈ᵢ≤Λ; no material, width, donor set, or μ appears in this choice. |
| B. Weak-space readings | `EuclideanSpace.basisFun (Fin d) ℝ`, `ContinuousLinearMap.norm_id_le`, `norm_iteratedFDeriv_zero`, `iteratedFDeriv_succ_const` | Use a single native mask and primitive per row. At physical width s the constant identity on F has J+1 JetBudget of price 1 on the actual image and Ω, including d=0. Set the R8 transport width to s, which only requires s≤s. |
| C. Scalar amplitude | R8 at the physical (mᵢ,constant id,uᵢ), same c,s,rmᵢ,ruᵢ,angleᵢ; `innerSL ℝ (e k)`, `innerSL_apply_norm`, `ContinuousLinearMap.norm_iteratedFDeriv_comp_left` | The purchased object is mᵢ(Φy)·Rnodeᵢ(y). Read eₖ in the weak fibre. Real inner linearity identifies the result literally with aᵢₖ=mᵢ(Φy)⟨eₖ,Rnodeᵢ(y)⟩. Use JetBudget.le and Mᵢ,Rᵢ≥0 to price it by ΛMᵢRᵢ. |
| D. Moving columns | `NativeCircleJets.previous_width_positiveJets` on the physical operator Tᵢ, its physical J+1 budget, affine chain rule, `norm_iteratedFDeriv_clm_apply_const` | Tᵢ∘Φ is C^(J+1) on O. Its positive orders through J+1 cost (s/rTᵢ)Pᵢ≤tPᵢ. Zeroth order comes from physical j=0 and positive orders are ≤Pᵢ since t≤1. Fixed evaluation at weak eₖ gives all three Q3 column assumptions without a dimensional factor or ambient-column orthogonality. The private PhysicalMixedGram.physical_frame_jets and TransportedResidualGram.transported_column cannot be imported as public helpers. |
| E. Packet identity and support | Public R1 `TransportedResidualGram.masked_transport_packet_eq`, `Finset.sum_product`, `tsupport_mul_subset_left` | Apply R1 to each singleton using Tᵢ∘Φ, then evaluate at y. Simplify singleton products to identify one masked transported primitive with the k-sum of its own rowPosition terms. Sum over i and rewrite the double sum as I×Fin d. Conclude packetPosition=pos as **functions**. On each aᵢₖ/donor overlap, mask support follows from the tsupport inclusion and the given actual range condition can be applied to eₖ. |
| F. Index cost and Q3 | `TerminalQuadraticTensor.terminal_quadratic_divided_tensor_jets`, `Finset.sum_product`, `Fintype.card_fin` | With amplitude price ΛMᵢRᵢ and column Pᵢ, factor the k sum into d and the i sum into W. Q3's aggregate is exactly dΛW. Normalize its typed function by block E before transporting the Q3 estimate; this changes main, Z and both occurrences of dZ simultaneously, including the dependent oldMixed expression. No separate equality of target fields is assumed. |
| G. R7 and normalization | R7 on the original raw family, `fderiv_const_smul`, real inner scalar multiplication, `nativeChartGramForm` | R7 directly controls G(pos)−G(fast). Derive C^(J+1) of pos from E and the C^(J+1) scalar/column factors already proved in C/D by the original row sums (`ContDiffOn.sum`, `.smul`). This avoids inferring position smoothness from the R7 output. On O, d(μ pos)=μd(pos); evaluating two arbitrary slots gives μ² scaling of G by real bilinearity and μ>0. |
| H. One output field | `JetBudget.add`, `JetBudget.le`, open equality and `Filter.EventuallyEq.iteratedFDeriv` | Rewrite the sum of Q3 and R7 as the exact displayed output on O. Regularity transfers via `ContDiffOn.congr`, and spatial jets via eventual equality at each x∈S. The price is Q3's three terms plus ΛtW². The oldMixed remains the two ordered actual terms. |

**Equality checks most likely to affect a consumer.** The singleton-R1 result must use the very Tᵢ of that row. Introducing a single unconstrained family-independent T would be wrong. The support input is on `tsupport(mᵢ∘Φ)` and the true native donor amplitude, not on a norm-small set and not on an ambient basis. The normalization equality only has to hold on O, where genuine differentiability is proved, and the signed terms are Q3 **plus** R7. Cancellation in the functional identity is between μ⁻²G(μ pos) and +G(pos); the old-background terms never cancel against R7. The fast CLM remains the rank-one velocity sum from R7 with its original real phase readings.

For an implementation, B/C/D may each be a small private lemma. The core statement should then choose the constants, instantiate R1/Q3/R7, and transport the exact form using F–H. This plan requires neither a generic jet API expansion nor another public intermediate result.

