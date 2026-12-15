import CriticalEmbedding.Feedback.FreshBandTerminal

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)



open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch08 CriticalEmbedding.NewBatch06

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ ord : ℕ}


variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY₀" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

/-- Price the physical end of the signed path. The lift is known to
belong to the central kernel on the active ball only; the fixed
orthogonal projection extends the test smoothly without a hidden
bound on derivatives of the kernel frame. -/
theorem broad_terminal_lift {J : ℕ} (K : Submodule ℝ S) {O : Set X₀} (op : IsOpen O)
    (c : X₀) (d₀ : Pos₀) (small : (d₀:ℝ) ≤ 1)
    (ξ : StrongDual ℝ X₀) (freq : ℝ) (hf : ‖ξ‖ ≤ freq)
    (t : S) (L : X₀ → S →L[ℝ] S) {fee cost mass : ℝ}
    (inj : ∀ x ∈ O, L x t ∈ K) (jetL : ForcingJet J d₀ O O L fee)
    (dst : SchwartzMap X₀ (K →L[ℝ] ℂ))
    (paidDst : ForcingJet J d₀ univ univ (fun x => dst ((d₀:ℝ)⁻¹ • (x-c))) cost)
    (F : X₀ → ℝ) :
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    let δ₀ : Pos₀ := ⟨(d₀:ℝ)^2,sq_pos_of_pos d₀.property⟩
    let power := (max 1 (2*freq))^J
    let carrierFee := ‖Complex.ofRealCLM‖*power+(2:ℝ)^J*power*‖Complex.I‖
    (∀ x,∀ hx : x ∈ O,
      F x = Real.sqrt mass * (2 * -(carrier x *
        dst ((d₀:ℝ)⁻¹ • (x-c)) ⟨L x t,inj x hx⟩).re)) →
    ForcingJet J δ₀ O O F (Real.sqrt mass * (2*(‖Complex.reCLM‖ *
      ((2:ℝ)^J*carrierFee*((2:ℝ)^J*cost*(‖t‖*fee)))))) := by
  intro φ wave carrier δ₀ power carrierFee value
  have dp := d₀.property
  have fine : (δ₀:ℝ) ≤ d₀ := by
    change (d₀:ℝ)^2 ≤ (d₀:ℝ)
    nlinarith
  have clk : ((2:ℤ):ℝ)*(δ₀:ℝ) = 2*wave () := by norm_num [δ₀,wave]
  have smooth : ContDiffOn ℝ ∞ (φ ()) O :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have jet := ForcingJet.harmonic_affine_carrier () 2 (by norm_num) φ wave J δ₀ clk ξ c
    (Z:=O) smooth (fun _ _ => Filter.EventuallyEq.rfl)
  let b := (max 1 (2*freq))^J
  let H := ‖Complex.ofRealCLM‖*b + (2:ℝ)^J*b*‖Complex.I‖
  have paid : ForcingJet J δ₀ O O carrier H := by
    apply jet.increase
    have p : (max 1 ‖(2:ℝ) • ξ‖)^J ≤ b := by
      unfold b
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact pow_le_pow_left₀ (by positivity)
        (max_le_max le_rfl (mul_le_mul_of_nonneg_left hf (by norm_num))) J
    exact add_le_add (mul_le_mul_of_nonneg_left p (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by positivity)) (norm_nonneg _))
  let evalK : (S →L[ℝ] S) →L[ℝ] K :=
    K.orthogonalProjectionOnto.comp (ContinuousLinearMap.apply ℝ S t)
  have size : ‖evalK‖ ≤ ‖t‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro R
    exact (K.norm_orthogonalProjectionOnto_apply_le (R t)).trans
      ((R.le_opNorm t).trans_eq (mul_comm _ _))
  have test : ForcingJet J d₀ O O (fun x => evalK (L x)) (‖t‖*fee) :=
    (ForcingJet.linear op Subset.rfl evalK jetL).increase
      (mul_le_mul_of_nonneg_right size jetL.budget.2.1)
  have central : ForcingJet J d₀ O O (fun x => dst ((d₀:ℝ)⁻¹ • (x-c))) cost :=
    ⟨paidDst.smooth.mono (subset_univ _), paidDst.budget.1.mono (subset_univ _),
      paidDst.budget.2.1,fun i hi x _ => paidDst.budget.2.2 i hi x (mem_univ _)⟩
  let item := fun x : X₀ => dst ((d₀:ℝ)⁻¹ • (x-c)) (evalK (L x))
  have scalar : ForcingJet J d₀ O O item ((2:ℝ)^J*cost*(‖t‖*fee)) := by
    exact ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (K →L[ℝ] ℂ))
      (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simp) central test
  have short : ForcingJet J δ₀ O O item ((2:ℝ)^J*cost*(‖t‖*fee)) := by
    simpa only [max_eq_left ((div_le_one d₀.property).2 fine),one_pow,one_mul] using
      scalar.change_width (v:=δ₀) (le_refl J) (Subset.refl O) (Subset.refl O)
  have raw := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) paid short
  have fee₀ := ForcingJet.scale op Subset.rfl (Real.sqrt mass)
    (ForcingJet.scale op Subset.rfl (2:ℝ) (ForcingJet.neg op Subset.rfl
      (ForcingJet.linear op Subset.rfl Complex.reCLM raw)))
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by norm_num : (0:ℝ)<2)] at fee₀
  apply ForcingJet.congr op Subset.rfl fee₀
  intro x hx
  have live : evalK (L x) = (⟨L x t,inj x hx⟩ : K) :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (⟨L x t,inj x hx⟩ : K)
  rw [value x hx,←live]
  rfl

#print axioms broad_terminal_lift
end CriticalEmbedding.Feedback.PhysicalBand
end
