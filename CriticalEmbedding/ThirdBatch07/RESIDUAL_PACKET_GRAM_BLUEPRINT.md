# C07.H7Cross.R7 — complete finite residual packet Gram comparison

This is an additive refinement of I02c/H7 in the existing master dependency graph and Issue 1, within ThirdBatch07. This publication contains the phase-one interface and proof plan. No R7 producer or consumer body exists at publication time, and no R7 native command has run. The accepted count remains ten theorems and five definitions; Theorem 1 is OPEN.

Reserved paths after registration: `CriticalEmbedding/ThirdBatch07/FourModeResidualPacketGram.lean` with the single public theorem `CriticalEmbedding.ThirdBatch07.FourModeResidualPacketGram.exists_residual_packet_fast_gram_comparison`; and `CriticalEmbedding/ThirdBatch07/FourModeResidualPacketGramIndependentChecks.lean` with a full anonymous consumer, `#check @` and `#print axioms`. All helpers are private. Original Installation paths, shared definitions, Lake pins and other owners' scopes remain outside this claim.

The full public statement below, including its terminal newline, is 1948 UTF-8 bytes, Git blob `6443a2add54ec6ca0306e861e97553c2d15618dc`, SHA-256 `3a4b259ff4c7ceb2dad0089c247e0998164859ff8e81822ab1f0c8a529d4d7f3`. The original reuse, proof and audit roles separately checked the entire statement and estimate. The root also read the fixed manuscript and existing tensor-promotion and Gram definitions. These are source reviews, not native acceptance.

| Dependency | Contract and actual status before R7 |
|---|---|
| R5 | `MaskedFourModeSlowVelocity.exists_masked_fourModePrimitive_slow_velocity_budget`; public head 2032 bytes / c4a350c2ff74bdc348f6a60dd7a07dba263e6c4e; phase one 4cf05a90b5303225678aab59af1731264893980e; body 290ed4a61ae08468727ae8c1a85a2ee583e0019c is static only, waiting on R4 and its own gates. |
| R6 | `MaskedFourModeFastVelocity.exists_masked_fourModePrimitive_fast_velocity_budget`; public head 1382 bytes / 9f3380072e33a01706f9abd2042eab4ba309b026; phase one e1af118636d31c460dc513a4e1f30730b15814c9; first producer attempt is queued, not accepted. |
| Original tensor promotion | `Installation.NativeCircleTensor.norm_jet_of_unit_slots`; source 03ca5344b957f4e5020dc15469576db74f39078f. Its full-form regularity premise must be derived from the actual position and fast fields. |
| Original Gram definition | `Installation.nativeChartGramForm`, SlowRadius source 494d779ee883bc285db9ae3d899c67bb51f74345. This is the actual two-slot Gram of a CLM. |
| Existing libraries | Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. No new dependency or configuration change. |

Implementation is released only after this plan and its claim are published and independently read back. Actual R7 acceptance requires every pending imported producer's real gates. The accompanying native-progress-02 archive preserves the exact Q1/R4/Q2 failed sources, raw logs and timestamps before their minimal repairs. Its later-attempt snapshot is historical and does not predict later outcomes.

# Comparing the complete finite residual Gram with its actual fast-velocity Gram

Registered R7 phase-one specification. The original paper at 60a95780, TeX 2067–2069, 2087–2095 and 2188–2195, uses the sum of all masked terminal residual positions. This node concerns that sum on one native chart, at its unscaled native amplitude. A subsequent identification of its fast Gram with the elected global Fourier table requires the actual chart, phase, mask and transport data.

## Candidate module and full public type

```lean
import CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
import CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity
import CriticalEmbedding.Installation.SlowRadius
import CriticalEmbedding.Installation.NativeCircleTensor

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets
namespace CriticalEmbedding.ThirdBatch07.FourModeResidualPacketGram
variable {n d N : ℕ} {ι : Type*}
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
theorem exists_residual_packet_fast_gram_comparison
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ H > (0 : ℝ), ∀ (M P R : ι → ℝ) (c : D) (s : {w : ℝ // 0 < w})
      (rm rT ru : ι → {w : ℝ // 0 < w}) (t : ℝ), (s : ℝ) ≤ 1 →
      0 ≤ t → t ≤ 1 →
      (∀ i ∈ I, (s : ℝ) / (rm i : ℝ) ≤ t ∧
        (s : ℝ) / (rT i : ℝ) ≤ t ∧ (s : ℝ) / (ru i : ℝ) ≤ t) →
      ∀ (O S : Set D) (m : ι → D → ℝ) (T : ι → D → F →L[ℝ] V)
        (u : ι → D → (Fin 2 → F) × (Fin 2 → F)) (angle : ι → ℝ),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      (∀ i ∈ I, JetBudget (J+1) (rm i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (m i) (M i)) →
      (∀ i ∈ I, JetBudget (J+1) (rT i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (T i) (P i)) →
      (∀ i ∈ I, JetBudget (J+1) (ru i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (u i) (R i)) →
      let k := fun a : Fin 2 => (a.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun (i : ι) (y : D) => angle i + nativePhase (φ i) c s y
      let pos := fun (y : D) => ∑ i ∈ I, m i (point y) • T i (point y)
        (harmonicPrimitive L k (u i (point y)).1 (u i (point y)).2 (θ i y))
      let fast := fun (y : D) => ∑ i ∈ I, (fderiv ℝ (φ i) (point y)).smulRight
        (m i (point y) • T i (point y)
          (harmonicPrimitiveVelocity L k (u i (point y)).1 (u i (point y)).2 (θ i y)))
      JetBudget J nativeScale O S
        (fun y => nativeChartGramForm (fderiv ℝ pos y) - nativeChartGramForm (fast y))
        (H * t * (∑ i ∈ I, M i * P i * R i)^2)
```

## Exact dependency and price checks

1. Freeze only J, the finite family I with its actual lifted phases φᵢ, and the compact K inside the common open Ω. For i∈I choose Aᵢ>0 from R5 v2 on φᵢ (header c4a350c2) and Bᵢ>0 from R6 (header 9f338007). Their positive constants precede their three raw prices: this quantifier order is essential here. Let A=1+ΣAᵢ, B=1+ΣBᵢ. An explicit uniform witness is H=2^J(6AB+9A²)>0. Neither the budgets nor the center, three radius families, scale, t, material fields or angles have been selected when H is chosen. Adding one handles the empty packet using the same formula.
2. For the actual data put pᵢ=MᵢPᵢRᵢ≥0 and W=Σpᵢ. From each radius ratio ≤t≤1 and its positive denominator derive s≤rmᵢ, s≤rTᵢ and s≤ruᵢ for R5 and R6. Dropping the final derivative order of each physical JetBudget gives R6's grade-J assumptions. No absolute scale, chart point or offset changes.
3. Fix an arbitrary unit-ball direction v. Write Fᵢ(v) for the displayed rank-one fast CLM applied to v. Pinned `ContinuousLinearMap.smulRight_apply` identifies it with dφᵢ(point)v times the actual masked transported angular velocity. By linearity of Tᵢ and commutation of real scalar multiplication this is exactly R5's transported fast vector and R6's fast vector, not a derivative of a new position. R5 gives JetBudget for Eᵢ(v)=dYᵢ(v)−Fᵢ(v) at ≤3Aᵢ t pᵢ and R6 gives Fᵢ(v) at ≤Bᵢpᵢ.
4. Finite-sum JetBudget addition in the common chart, together with positive price enlargement, gives E(v)=ΣEᵢ(v) at 3AtW and F(v)=ΣFᵢ(v) at BW. This works uniformly for all unit directions since neither A nor B depends on v. The equality Dpos(v)=F(v)+E(v) holds for every v on O from `fderiv_fun_sum` applied to the actual C^(J+1) rows. S⊆O permits transfer of derivatives by eventual equality.
5. For all pairs of fixed unit slots v,w the difference between the displayed true Gram and the Gram of the actual rapid CLM sum equals
   ⟨F(v),E(w)⟩ + ⟨E(v),F(w)⟩ + ⟨E(v),E(w)⟩.
   Both sums of velocities are taken before pairing: each term therefore includes all ordered i,j, including i≠j, coinciding phases and coinciding supports. This comparison needs neither orthogonality nor support separation. Apply the actual original `JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ)` and addition. With 0≤t≤1 the sum of the three costs is ≤2^J(6AB+9A²)tW².
6. The full bilinear form needs C^J in its own operator norm. Each position row is C^(J+1) on O by affine pullback of the three physical fields, the finite trigonometric primitive, CLM evaluation and scalar multiplication. The finite sum yields `ContDiffOn ℝ J (fderiv ℝ pos) O`. The physical covector field x↦dφᵢ(x) is C^J on Ω from φᵢ∈C∞, so its composition with point is C^J on O. The other factor of the rank-one CLM is C^J by exactly the smooth finite sine/cosine expression and raw fields. Pinned `ContDiffOn.smulRight` (Mathlib/Analysis/Calculus/ContDiff/Comp.lean 522–525) supplies C^J for the rank-one CLM; finite addition gives it for fast. For either CLM field L, smoothness of `nativeChartGramForm (L y)` follows from `toSesqForm.contDiff` and `clm_comp` as in the validated T4 proof. This establishes smoothness without assuming the desired Gram difference is smooth or each fast CLM field integrates to a position.
7. Apply `NativeCircleTensor.norm_jet_of_unit_slots` to this same actual form, its C^J field from step 6, the uniform bounds for both independent unit slots from step 5, and nonnegativity of HtW². It returns the operator-norm jets of the complete bilinear difference without a dimension factor, including n=0, d=0, N=0, J=0, empty S or empty I. When I is nonempty its positive widths force t>0 automatically; no extra positivity of t is imposed.
8. The finite family of lifted phases must be fixed before H. For one subsequent geometric application the material owner has to realize the genuine elected phases, masks and old transports on the same chart, and realize the actual raw prices with their allowed parameter dependence. Relating the resulting fast Gram to `TerminalFourierData.physical_residual_gram` needs the same elected table and the pointwise common isometric transport; the present bound allows Tᵢ to differ and does not assume any cross label vanishes. Master-axis terms, any main–strong mixed Gram, linear interactions with the old map and Fourier strain payments, and normalized shape remain outside this node.

## Existing interfaces and ownership

`TerminalFourierData.residualVelocity_eq_primitive_sum` and `physical_residual_gram` (FourPartMean.lean 260, 283, Git 14b4fc735c03d6ac3cafd7620d9a7babedc42eea) read the frozen ordered angular velocities at a material point. They do not price the spatial derivative of the complete four-mode positional sum compared with the actual rank-one fast CLM sum. `NativeCircleTensor.norm_jet_of_unit_slots` already performs the full spatial tensor promotion; T4/Q3 concern different packets and increments. R3 prices one position before taking its derivative; R4 and R5 price a single excess; R6 prices a single fast velocity. Local exact-name and semantic searches of existing Installation and ThirdBatch07 sources/blueprints (including the previously retained Issue corpus) found no existing equivalent full finite-residual Gram endpoint. Root must recheck the complete fresh external claims before any new registration or source. No Lean proof body, external action or public declaration is created here.

