import CriticalEmbedding.Feedback.Neon2MainRoomSheetPack
import CriticalEmbedding.Feedback.Neon2MainRoomSubBallData

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace Pointwise
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainRoomTransportPack

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainRoomMarkPath
open CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomSubBallData

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private lemma normalMeanStressReader_contDiffOn {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)) {O : Set (E n)} {f : E n → StrongDual ℝ S}
    (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (fun x => normalMeanStressReader j₀ (f x)) O := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  change ContDiffOn ℝ ∞ (fun x => f x (j₀.symm (symmetricSquareProduct (E n) u v))) O
  exact hf.clm_apply contDiffOn_const

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

abbrev rtpOut (n : ℕ) : Type := E (criticalDim n - n)

abbrev rtpStem (n : ℕ) : Type :=
  (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (rtpOut n →L[ℝ] rtpOut n)

abbrev rtpRaw (n : ℕ) : Type :=
  rtpStem n × ((StressCoordinateModel n →L[ℝ] rtpOut n) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] rtpOut n))

abbrev rtpKShift (r : ℝ) (d : ℕ) : Set (NativeMarkSource 96 d) :=
  (fun p : ℝ × NativeMarkSource 96 d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall d)

abbrev rtpAng {cnt : ℕ} (arity : Fin cnt → ℕ) : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))

abbrev rtpKAng {cnt : ℕ} (arity : Fin cnt → ℕ) (t₀ : radialMomentAmbient arity) (ρ_sub : ℝ) :
    Set (rtpAng arity) :=
  contractedAngularBody (radialMomentCoordinate arity) ((radialMomentCoordEquiv arity).symm t₀) ρ_sub

abbrev rtpOmegaAng {cnt : ℕ} (arity : Fin cnt → ℕ) (t₀ : radialMomentAmbient arity) (c_sub_min : ℝ) :
    Set (rtpAng arity) :=
  radialMomentCoordEquiv arity ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))

abbrev rtpOmegaU {n cnt : ℕ} (arity : Fin cnt → ℕ) (t₀ : radialMomentAmbient arity)
    (c_sub_min : ℝ) (b : Pos) (O_big : Set (E n)) (c₀ : E n) : Set (E n × rtpAng arity) :=
  {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ rtpOmegaAng arity t₀ c_sub_min}

/-! ## Section 2: Full-Room Sub-Ball Transport Pack from `OriginalRadialRoomTrace` -/

section TraceRoomTransportPack

universe uM uL

private lemma norm_hessVec_le_of_entrywise {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {M_mat : ℝ}
    (hM : 0 ≤ M_mat) (hEnt : ∀ r c : Fin n, ‖H r c‖ ≤ M_mat) :
    ‖(WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2) : HessVec n)‖ ≤ (n : ℝ) * M_mat := by
  have hSq : ‖(WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2) : HessVec n)‖ ^ 2 ≤ ((n : ℝ) * M_mat) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ rc : Fin n × Fin n, ‖H rc.1 rc.2‖ ^ 2
          ≤ ∑ _rc : Fin n × Fin n, M_mat ^ 2 := Finset.sum_le_sum fun rc _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hEnt rc.1 rc.2) 2
      _ = ((n * n : ℕ) : ℝ) * M_mat ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      _ = ((n : ℝ) * M_mat) ^ 2 := by push_cast; ring
  nlinarith only [hSq, norm_nonneg (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2) : HessVec n),
    mul_nonneg (Nat.cast_nonneg n) hM]

private lemma congrArg₂_fn {α β γ : Type*} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  subst ha; subst hb; rfl

private lemma congrArg_nativePhysicalPair {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {s₁ s₂ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {m₁ m₂ : S ≃L[ℝ] StrongDual ℝ S}
    (hs : s₁ = s₂) (hm : m₁ = m₂)
    (eb : Module.Basis (Fin n) ℝ (E n))
    (row : S →L[ℝ] E (criticalDim n - n)) (drow : E n →L[ℝ] S →L[ℝ] E (criticalDim n - n))
    (ξ : StrongDual ℝ (E n)) (bR : Fin 2 → StrongDual ℝ (E n)) (lL : Fin 2 → S) :
    nativePhysicalPair s₁ m₁ eb row drow ξ bR lL = nativePhysicalPair s₂ m₂ eb row drow ξ bR lL := by
  subst hs; subst hm; rfl

private lemma phaseRowGram_smul_right {n : ℕ} (A B : Matrix (Fin n) (Fin 2) ℂ) (α : ℝ) :
    phaseRowGram A (α • B) = α • phaseRowGram A B := by
  ext a' r'
  simp only [phaseRowGram, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.real_smul, star_mul', Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring

private lemma gram_re_le_of_eq {G₁ G₂ : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} {v : EuclideanSpace ℂ (Fin 2)}
    (hG : G₁ = G₂) (h : c ≤ (star (fun l => v l) ⬝ᵥ G₂ *ᵥ (fun l => v l)).re) :
    c ≤ (star (fun l => v l) ⬝ᵥ G₁ *ᵥ (fun l => v l)).re := by
  subst hG; exact h

private lemma spectral_gap_of_eq {c₁ c₂ d₁ d₂ gap u v : ℝ}
    (hc : c₁ = c₂) (hd : d₁ = d₂)
    (h : gap ≤ |(u + 1) * spectralPlus c₂ d₂ + (v + 1) * spectralMinus c₂ d₂|) :
    gap ≤ |(u + 1) * spectralPlus c₁ d₁ + (v + 1) * spectralMinus c₁ d₁| := by
  subst hc; subst hd; exact h

private lemma norm_sub_le_of_eq {V : Type*} [NormedAddCommGroup V] {x y z : V} {B : ℝ}
    (h : x = y) (hB : ‖y - z‖ ≤ B) : ‖x - z‖ ≤ B := by
  subst h; exact hB

private lemma sample_of_stress_metric_eq {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {s₁ s₂ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {m₁ m₂ : S ≃L[ℝ] StrongDual ℝ S}
    (hs : s₁ = s₂) (hm : m₁ = m₂)
    (eb : Module.Basis (Fin n) ℝ (E n))
    (row : S →L[ℝ] E (criticalDim n - n)) (drow : E n →L[ℝ] S →L[ℝ] E (criticalDim n - n))
    (ξ : StrongDual ℝ (E n)) (bR : Fin 2 → StrongDual ℝ (E n)) (lL : Fin 2 → S)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (h : NativePhysicalSampleAt s₂ m₂ eb row drow ξ bR lL H) :
    NativePhysicalSampleAt s₁ m₁ eb row drow ξ bR lL H := by
  subst hs; subst hm; exact h

private lemma pencil_ker_finrank_of_eq {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {s₁ s₂ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {ξ₁ ξ₂ : StrongDual ℝ (E n)}
    (hs : s₁ = s₂) (hξ : ξ₁ = ξ₂) (row : S →L[ℝ] E (criticalDim n - n))
    (h : Module.finrank ℝ (mixedStressPencil s₂ row ξ₂).ker = 2) :
    Module.finrank ℝ (mixedStressPencil s₁ row ξ₁).ker = 2 := by
  subst hs; subst hξ; exact h

private lemma intrCokernelQuad_of_eq {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {s₁ s₂ : S ≃ₗ[ℝ] SymmetricSquare (E n)} (hs : s₁ = s₂)
    (row : S →L[ℝ] E (criticalDim n - n)) (ξ : StrongDual ℝ (E n)) (lL : Fin 2 → S)
    (w : S) {c : ℝ}
    (h : c ≤ intrCokernelQuad s₂ row ξ lL w) :
    c ≤ intrCokernelQuad s₁ row ξ lL w := by
  subst hs; exact h

private lemma zero_add_mem_smul_image {d : ℕ} {r s : ℝ} {v t : NativeMarkSource 96 d}
    (hv : v = s • t) (hs : s ∈ Icc (0 : ℝ) (r / 2)) (ht : t ∈ nativeSamplingUnitBall d) :
    (0 : NativeMarkSource 96 d) + v ∈
      (fun p : ℝ × NativeMarkSource 96 d => p.1 • p.2) ''
        (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall d) := by
  rw [zero_add, hv]; exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

private lemma cast_eq_castMarkSource {a b : ℕ} (h : a = b) (x : NativeMarkSource 96 a) :
    cast (congrArg (NativeMarkSource 96) h) x = castMarkSource h x := by
  cases h; rfl

private lemma dist_smul_unitBall_le {d : ℕ} {s a : ℝ} {t₁ t₂ v : NativeMarkSource 96 d}
    (hs : 0 ≤ s) (hsa : s = a) (hv : v = s • t₂)
    (ht1 : t₁ ∈ nativeSamplingUnitBall d) (ht2 : t₂ ∈ nativeSamplingUnitBall d) :
    dist (s • t₁) v ≤ 2 * a := by
  subst hsa; subst hv
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs]
  have h1 : ‖t₁‖ ≤ 1 := by simpa only [nativeSamplingUnitBall, mem_closedBall, dist_zero_right] using ht1
  have h2 : ‖t₂‖ ≤ 1 := by simpa only [nativeSamplingUnitBall, mem_closedBall, dist_zero_right] using ht2
  have hSub : ‖t₁ - t₂‖ ≤ 2 := (norm_sub_le t₁ t₂).trans (by linarith only [h1, h2])
  exact (mul_le_mul_of_nonneg_left hSub hs).trans_eq (by ring)

private lemma slow_pack_of_eq {E_in T₁ T₂ T₃ : Type*}
    [NormedAddCommGroup E_in] [NormedSpace ℝ E_in]
    [NormedAddCommGroup T₁] [NormedSpace ℝ T₁]
    [NormedAddCommGroup T₂] [NormedSpace ℝ T₂]
    [NormedAddCommGroup T₃] [NormedSpace ℝ T₃]
    {Ω : Set E_in} {Q : ℕ} {L_hx L_s : ℝ}
    {f₁ g₁ : E_in → T₁} {f₂ g₂ : E_in → Fin 2 → T₂} {f₃ g₃ : E_in → Fin 2 → T₃}
    (h₁ : f₁ = g₁) (h₂ : f₂ = g₂) (h₃ : f₃ = g₃)
    (h : (ContDiffOn ℝ ∞ f₁ Ω ∧ JetBudget Q ⟨1, one_pos⟩ Ω Ω f₁ L_hx ∧
          ∀ r', 1 ≤ r' → r' ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r' f₁ q‖ ≤ L_s) ∧
         (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => f₂ q a) Ω ∧
           JetBudget Q ⟨1, one_pos⟩ Ω Ω (fun q => f₂ q a) L_hx ∧
           ∀ r', 1 ≤ r' → r' ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r' (fun q' => f₂ q' a) q‖ ≤ L_s) ∧
         (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => f₃ q a) Ω ∧
           JetBudget Q ⟨1, one_pos⟩ Ω Ω (fun q => f₃ q a) L_hx ∧
           ∀ r', 1 ≤ r' → r' ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r' (fun q' => f₃ q' a) q‖ ≤ L_s)) :
    (ContDiffOn ℝ ∞ g₁ Ω ∧ JetBudget Q ⟨1, one_pos⟩ Ω Ω g₁ L_hx ∧
      ∀ r', 1 ≤ r' → r' ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r' g₁ q‖ ≤ L_s) ∧
    (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => g₂ q a) Ω ∧
      JetBudget Q ⟨1, one_pos⟩ Ω Ω (fun q => g₂ q a) L_hx ∧
      ∀ r', 1 ≤ r' → r' ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r' (fun q' => g₂ q' a) q‖ ≤ L_s) ∧
    (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => g₃ q a) Ω ∧
      JetBudget Q ⟨1, one_pos⟩ Ω Ω (fun q => g₃ q a) L_hx ∧
      ∀ r', 1 ≤ r' → r' ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r' (fun q' => g₃ q' a) q‖ ≤ L_s) := by
  subst h₁; subst h₂; subst h₃; exact h

/-- **Complete Per-Room Sub-Ball Transport Pack (`room_subBall_transport_pack_of_trace`)**:
Combines `room_subBall_ang_open_nbhd`, `room_sheet_trace_cell_data`, `room_subBall_raw_and_cone`,
`room_sheet_homotopy_and_projection`, and `room_continuum_transport_spec` for ALL sheets of one
room `R` with `trace : OriginalRadialRoomTrace bank R true`! -/
theorem room_subBall_transport_pack_of_trace
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw_i : inv.Inputs → M → ℝ} {z_i : NativeInteger n pos Nmin} {m_i : MasterChoices n}
    {ρ_i sf_i : OldLine n → M → ℝ} {θ_i : Fin 2 → M → ℝ}
    {d_i ds_i : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε_i δ_i : ℝ}
    {C_i : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code_i : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f_i : M → ReferenceAmbient n} {weight_i : Fin 4 → M → ℝ}
    {weak_i : Fin 4 → M → ReferenceAmbient n} {fields_i : ReferencePulseFields (f := f_i) weight_i weak_i}
    {g_i : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B_i : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray_i : NativePhysicalSprayAt inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i (f := f_i)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B_i}
    {parameter_i : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g_i)
      (spray := spray_i) (fields := fields_i) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a_scale : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) a_scale xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (arity : Fin R.packet.count → ℕ) (hShape : R.packet.arity = fun j => arity j + 1)
    {t₀ : radialMomentAmbient arity} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity)
    {c_sub_min ρ_sub : ℝ} (hcSubPos : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2)
    (hρPos : 0 < ρ_sub) (hρLe : ρ_sub ≤ c_sub_min / 2)
    -- Fixed Stage-A/B parameters and pre-computed prices
    {S_ord Q_ord Q_quad Q_data J_max k_tail m_proj N_cut N_raw : ℕ}
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    (M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
      M₀_raw γ slowFee₂ K_reader R_row₂ C_ratio cG G₀ H₀ E₀ B_η B_g B_σ
      M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room C_tr R_pad : ℝ)
    (C_env : ℕ → ℕ → ℝ) (E_str : ℝ≥0)
    (hMang : ‖(radialMomentCoordEquiv arity).toContinuousLinearMap‖ ≤ M_ang)
    (hMassBd : ∀ j : Fin R.packet.count,
      m_mass ≤ (R.packet.sheetLaw j).real Set.univ ∧ (R.packet.sheetLaw j).real Set.univ ≤ M_mass ∧
      IsFiniteMeasure (R.packet.sheetLaw j) ∧ R.packet.sheetLaw j Set.univ ≠ 0)
    (hmMassPos : 0 < m_mass) (hMmass1 : 1 ≤ M_mass) (hM0nn : 0 ≤ M₀_raw) (hγ : 0 < γ)
    (hMHmat : 0 < M_H_mat) (hc : 0 < c_pd) (hcIntr : 0 < c_intr) (hMll : 0 ≤ M_ll)
    (hBrawnn : 0 ≤ B_raw_col) (hCoscNN : 0 ≤ C_osc) (hSlow2nn : 0 ≤ slowFee₂) (hKreader : 0 ≤ K_reader) (hRrow : 0 ≤ R_row₂)
    (hMP0 : 0 ≤ M_P) (hMincl0 : 0 ≤ M_incl) (hChist1 : 1 ≤ C_hist) (hCtr0 : 0 ≤ C_tr)
    (hOsc1 : 3 * C_osc * a_scale ≤ 1)
    (hOscCone : M₀_raw * (3 * C_osc * a_scale) ≤ γ / (4 * M_mass))
    -- Room geometry, windows, scales, and pre-computed `cbk` + Stage-A/B certificates
    (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    (b d w_big w_raw : Pos) (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ (b : ℝ))
    (hbw : (b : ℝ) ≤ (w_big : ℝ)) (hwraw : (w_raw : ℝ) ≤ (w_big : ℝ))
    (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (hScaleGap : a_scale * M_ang ≤ C_ratio * gap)
    (hPair : ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1)
    (O O_eta O_big : Set (E n)) (opO : IsOpen O) (opOeta : IsOpen O_eta) (opObig : IsOpen O_big)
    (hOOeta : O ⊆ O_eta) (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
    (hObigWin : O_big ⊆ R.packet.window) (hObigTarget : O_big ⊆ (site.chart i).target)
    (hObigSiteWin : (site.chart i).symm '' O_big ⊆ site.window i) (hObigConv : Convex ℝ O_big)
    (x₀ : E n) (hx₀ : x₀ ∈ O_eta) (c_room c₀ : E n)
    (hRowJet : WeightedJetBound (max Q_data N_raw) w_big O_big R.normal.row R_row₂)
    (hRowDerivJet : WeightedJetBound (max Q_data N_raw) w_big O_big (fderiv ℝ R.normal.row) R_row₂)
    (hFrameJet : WeightedJetBound N_raw w_big O_big R.normal.frame 2)
    (hInvBd : ∀ x ∈ O_big, ‖metricRowRightInverse (registeredStressCoordinateMetric n) (R.normal.row x)‖ ≤ K_reader)
    (ε_cok : ℝ) (hε0 : 0 ≤ ε_cok) (hε1 : ε_cok ≤ 1 / 8)
    (hε2 : 288 * (M_ll ^ 2 + 1) * ε_cok ^ 2 ≤ c_intr)
    (hCloseCok : ∀ z ∈ O_big,
      ‖R.normal.row z - R.normal.row x₀‖ * ‖metricRowRightInverse (R.normal.metric x₀) (R.normal.row x₀)‖ ≤ ε_cok)
    (hPFJ : ForcingJet (max (S_ord + 2 + Q_data) (S_ord + m_proj)) w_big O_big O_big
      (fun x => metricKernelProjection (registeredStressCoordinateMetric n) (R.normal.row x)) M_P)
    (hDFJ : ForcingJet (max (S_ord + 2 + Q_data) (S_ord + m_proj)) w_big O_big O_big
      (fderiv ℝ (fun x => metricKernelProjection (registeredStressCoordinateMetric n) (R.normal.row x))) M_dP)
    (hInclFJ :
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      ForcingJet Q_data w_big O_big O_big
        (purchasedGlobalKernelGraph D_Obig x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) Subset.rfl
          (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))).inclusion M_incl)
    (hDualSpec :
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      ∀ (z₀ : E n) (hz₀ : z₀ ∈ O_big) (basisZ : Module.Basis (Fin n) ℝ (R.normal.row z₀).ker),
      (∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + K_reader * R_row₂) →
      ∃ dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n),
        (∀ a, ContDiffOn ℝ ∞ (dual a) O_big) ∧
        (∀ y ∈ O_big, ∀ t : StressCoordinateModel n,
          t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
            (R.normal.row y) (R.normal.row y t) =
            ∑ a, dual a y t • materialKernelRows D_Obig z₀ basisZ y a) ∧
        ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : StressCoordinateModel n,
          ForcingJet m_proj obs O_big {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
    (hSegSpec :
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      ∀ (z : E n) (hz : z ∈ O_big) (basisZ : Module.Basis (Fin n) ℝ (R.normal.row z).ker),
      (∀ a : Fin n, ‖(basisZ a : StressCoordinateModel n)‖ ≤ M_incl) →
      ∀ (H₀ : Matrix (Fin n) (Fin n) ℂ) (hSymm : H₀.transpose = H₀) (hPos : (phaseImaginaryWeight H₀).PosDef)
        (ξ₀ : StrongDual ℝ (E n)),
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ →
        let W := physicalCoframe H₀ hSymm hPos
        let Tw := (physicalStressArrays R.normal.stress (site.G ∘ ((site.chart i).symm : E n → M))
          (materialKernelRows D_Obig z basisZ) ξ₀).inCoframe W (nativeRoot H₀)
        ∀ x ∈ O_big, Tw.Segment m_proj S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d b C₀_seg)
    (α_src : ℝ)
    (hShapeSrc : PhysicalShapeRowSource site.slope α_src (site.G ∘ ((site.chart i).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O_big)
    (hImm : ∀ x ∈ O_big, Function.Injective (fderiv ℝ (site.G ∘ ((site.chart i).symm : E n → M)) x))
    (R₀ R_B F₀ E₁ : ℝ)
    (hGeoHist : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O_big O_big b b (S_ord + 2 + Q_data) cG G₀ R₀ R_B F₀ E₁)
    (hHessHist : ForcingJet (S_ord + 2 + Q_data) b O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart i).symm : E n → M))) H₀)
    (hGeoHom : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O_big O_big b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁)
    (hHessHom : ForcingJet (Q_ord + Q_data) b O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart i).symm : E n → M))) H₀)
    (hSynHom : ForcingJet (Q_ord + Q_data) b O_big O_big
      (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M)) R.normal.frame
        (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E₀)
    (h ν : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) (hν : 0 ≤ ν)
    (η : E n → ℝ) (hηSm : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηOne : ∀ x ∈ O, η x = 1) (hηSupp : tsupport η ⊆ O_eta) (hηJet : WeightedJetBound (J_max + 1) b univ η B_η)
    (guard : E n → ℝ) (R_g R_pad_g : ℝ) (hRg : 0 ≤ R_g) (hRpadg : 0 ≤ R_pad_g)
    (hgSm : ContDiff ℝ ∞ guard) (hgSuppO : tsupport guard ⊆ O)
    (hgSuppBall : tsupport guard ⊆ closedBall c_room (R_g * (b : ℝ)))
    (hBg : 0 ≤ B_g) (hgJet : WeightedJetBound (J_max + 1) b O guard B_g)
    (hPad : R_χ * ((d : ℝ) / h ^ ν) ≤ R_pad_g * (b : ℝ))
    (m₂ : ℕ) (slots₂ : Fin m₂ ≃ Fin R.packet.count)
    (hRawNorm : ∀ z ∈ R.packet.window, ‖R.packet.templateRaw slots₂ z‖ ≤ M₀_raw)
    (hRawMargin : ∀ z ∈ R.packet.window, ∀ a : Fin m₂, ∀ u : E n, ‖u‖ = 1 →
      ∃ qIdx, γ / 2 ≤ inner ℝ ((R.packet.templateRaw slots₂ z a).2.1 ((R.packet.templateRaw slots₂ z a).1 qIdx)) u)
    (hRawJet : WeightedJetBound N_raw w_raw R.packet.window (R.packet.templateRaw slots₂) slowFee₂)
    -- Sub-ball resonance floor on `t₀ + c_sub_min • radialMomentBody arity` for every sheet `j_r`
    (hSubBallRes : ∀ (j_r : Fin R.packet.count), ∀ z ∈ O_big,
      ∀ (u : radialMomentAmbient arity) (hu : u ∈ radialMomentBody arity),
      let hj : arity j_r + 1 = R.packet.arity j_r := (congrFun hShape j_r).symm
      let θ_u : nativeRadialBodies
          (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
              (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
          (R.packet.sheet j_r) (R.packet.arity j_r) :=
        ⟨castMarkSource hj ((t₀ + c_sub_min • u) j_r),
          castMarkSource_mem_nativeRadialBodies' hj
            ((convex_half_subBall_mapsTo (radialMomentBody_and_haar_spec arity).2.1
              (interior_subset (radialMomentBody_and_haar_spec arity).2.2.1) ht₀ hcSubPos hcSubHalf).1
              hu j_r (mem_univ j_r))⟩
      let field := R.packet.original j_r
      let p_r := (z, field.offset z + a_scale • θ_u.val)
      let pair_r := nativePhysicalPair R.normal.stress (R.normal.metric z) R.packet.basis
        (R.normal.row z) (fderiv ℝ R.normal.row z)
        (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
      let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
      ∀ u₁ ≤ 3 * S_ord + n, ∀ v₁ ≤ 3 * S_ord + n,
        gap ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross U_r) (gramDet U_r) +
          ((v₁ : ℝ) + 1) * spectralMinus (gramCross U_r) (gramDet U_r)|)
    -- Pre-computed `cbk` cell bounds (from `cbk_halfRadius_*`)
    (hCbkCok :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : rtpStem n =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (rtpOut n), z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := α • ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let H := α • ((cbk.template i true room).cell k).hessian pt
              (∀ v : EuclideanSpace ℂ (Fin n),
                c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
              ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖((cbk.template i true room).cell k).left pt a‖ ≤ M_ll) ∧
              Module.finrank ℝ (mixedStressPencil j₀ w.2.1 ξ).ker = 2 ∧
              NativePhysicalSampleAt j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w.2.1 w.2.2 ξ (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt) H) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (rtpOut n), z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : rtpOut n →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (rtpOut n) ∧ ‖R_inv‖ ≤ K_reader) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := α • ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              ∀ q : StressCoordinateModel n, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j₀ w.2.1 ξ (((cbk.template i true room).cell k).left pt) q))
    (hCbkRat :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : rtpStem n =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (rtpOut n), z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)
              ∀ r' c' : Fin n, ‖(α • ((cbk.template i true room).cell k).hessian pt) r' c'‖ ≤ M_H_mat) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (rtpOut n), z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : rtpOut n →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (rtpOut n) ∧ ‖R_inv‖ ≤ K_reader) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w.2.1 w.2.2 ξ (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              let G := α • phaseRowGram pair.1 pair.2
              ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re))
    (hCbkSlow :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal : rtpStem n → rtpRaw n := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (rtpOut n), z_anc ∈ (cbk.template i true room).window k →
        ∀ (stem : rtpStem n),
          (∀ x ∈ O_big, dist (stem, (R.normal.row x, fderiv ℝ R.normal.row x)) (nominal z_anc.val) ≤ r / 2) →
          ∀ (L_s : rtpAng arity →L[ℝ] NativeMarkSource 96 ((cbk.template i true room).cell k).d) (α₀ : ℝ) (L_α : rtpAng arity →L[ℝ] ℝ),
            ‖L_s‖ ≤ C_ratio * gap → ‖L_α‖ ≤ C_ratio * gap →
            (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀,
              (0 : NativeMarkSource 96 ((cbk.template i true room).cell k).d) + L_s q.2 ∈ rtpKShift r ((cbk.template i true room).cell k).d) →
            (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)) →
            let pt (q : E n × rtpAng arity) :=
              let wq : rtpRaw n := (stem, (R.normal.row (c₀ + (b : ℝ) • q.1), fderiv ℝ R.normal.row (c₀ + (b : ℝ) • q.1)))
              (wq, ((cbk.template i true room).cell k).sectionPoint wq + ((0 : NativeMarkSource 96 ((cbk.template i true room).cell k).d) + L_s q.2))
            let H_q (q : E n × rtpAng arity) := (α₀ + L_α q.2) • ((cbk.template i true room).cell k).hessian (pt q)
            let ξ_q (q : E n × rtpAng arity) := (α₀ + L_α q.2) • ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle (pt q))
            let hx_q (q : E n × rtpAng arity) : HessVec n × StrongDual ℝ (E n) :=
              (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
            (ContDiffOn ℝ ∞ hx_q (rtpOmegaU arity t₀ c_sub_min b O_big c₀) ∧
              JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) hx_q L_hx ∧
              ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
            (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => ((cbk.template i true room).cell k).right (pt q) a) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) ∧
              JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀)
                (fun q => ((cbk.template i true room).cell k).right (pt q) a) L_hx ∧
              ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀,
                ‖iteratedFDeriv ℝ r' (fun q' => ((cbk.template i true room).cell k).right (pt q') a) q‖ ≤ L_slow * gap) ∧
            (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => ((cbk.template i true room).cell k).left (pt q) a) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) ∧
              JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀)
                (fun q => ((cbk.template i true room).cell k).left (pt q) a) L_hx ∧
              ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀,
                ‖iteratedFDeriv ℝ r' (fun q' => ((cbk.template i true room).cell k).left (pt q') a) q‖ ≤ L_slow * gap))
    (hCbkCol :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal : rtpStem n → rtpRaw n := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (rtpOut n), z_anc ∈ (cbk.template i true room).window k →
          ∀ w : rtpRaw n, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : rtpOut n →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (rtpOut n) ∧ ‖R_inv‖ ≤ K_reader) →
            ∀ F_fr : rtpOut n →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
            ∀ sh₁ ∈ rtpKShift r ((cbk.template i true room).cell k).d,
            ∀ sh₂ ∈ rtpKShift r ((cbk.template i true room).cell k).d,
            ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
              let p₁ := (w, ((cbk.template i true room).cell k).sectionPoint w + sh₁)
              let p₂ := (w, ((cbk.template i true room).cell k).sectionPoint w + sh₂)
              ‖rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w.2.1
                  (α₁ • ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₁))
                  (((cbk.template i true room).cell k).right p₁) (α₁ • ((cbk.template i true room).cell k).hessian p₁) -
               rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w.2.1
                  (α₂ • ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₂))
                  (((cbk.template i true room).cell k).right p₂) (α₂ • ((cbk.template i true room).cell k).hessian p₂)‖ ≤
                C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (rtpOut n), z_anc ∈ (cbk.template i true room).window k →
          ∀ (stem : rtpStem n),
            (∀ x ∈ O, dist (stem, (R.normal.row x, fderiv ℝ R.normal.row x)) (nominal z_anc.val) ≤ r / 2) →
            let colAt (sh : NativeMarkSource 96 ((cbk.template i true room).cell k).d) (α : ℝ) (x : E n) : StrongDual ℝ (StressCoordinateModel n) :=
              let wx : rtpRaw n := (stem, (R.normal.row x, fderiv ℝ R.normal.row x))
              let px := (wx, ((cbk.template i true room).cell k).sectionPoint wx + sh)
              rawGroundColumn j₀ (registeredStressCoordinateMetric n) (R.normal.frame x) (R.normal.row x)
                (α • ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle px))
                (((cbk.template i true room).cell k).right px) (α • ((cbk.template i true room).cell k).hessian px)
            (∃ W_j : Set ((NativeMarkSource 96 ((cbk.template i true room).cell k).d × ℝ) × E n),
              IsOpen W_j ∧ (rtpKShift r ((cbk.template i true room).cell k).d ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
              ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 ((cbk.template i true room).cell k).d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
            ∀ sh ∈ rtpKShift r ((cbk.template i true room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_raw w_big O (colAt sh α) B_raw_col))
    -- Pre-computed Stage-A/B sheet-independent specs (history, homotopy, projection, continuum transport)
    (hHistPrice : ∀ (H : E n × rtpAng arity → Matrix (Fin n) (Fin n) ℂ)
        (ξ : E n × rtpAng arity → StrongDual ℝ (E n))
        (bRight : E n × rtpAng arity → Fin 2 → StrongDual ℝ (E n))
        (lLeft : E n × rtpAng arity → Fin 2 → StressCoordinateModel n),
      (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
        (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
      (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
        ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
      ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
        ξ (c₀ + (b : ℝ) • q.1, q.2))) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) →
      JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (fun q : E n × rtpAng arity =>
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
      (∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀,
        ‖iteratedFDeriv ℝ r' (fun q' : E n × rtpAng arity =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap) →
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity => bRight (c₀ + (b : ℝ) • q.1, q.2) a) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) ∧
        JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀)
          (fun q : E n × rtpAng arity => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × rtpAng arity => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) ∧
        JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀)
          (fun q : E n × rtpAng arity => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × rtpAng arity => lLeft (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      let graph := purchasedGlobalKernelGraph D_Obig x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) Subset.rfl
        (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))
      ∀ (basis : Module.Basis (Fin n) ℝ (R.normal.row x₀).ker),
        (∀ a : Fin n, ‖(basis a : StressCoordinateModel n)‖ = 1) →
        (∀ a : Fin n, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 1) →
        ‖graph.coordinates‖ ≤ M_P →
        let rows := fun p : E n × rtpAng arity => nativeGraphRows D_Obig graph basis p.1
        let car := fun p : E n × rtpAng arity => physicalKernelSymbol R.normal.stress (rows p) (ξ p)
        let con := fun p : E n × rtpAng arity => physicalConnectionMatrix R.normal.stress (site.G ∘ ((site.chart i).symm : E n → M)) (rows p)
        let dir := fun (p : E n × rtpAng arity) l => physicalKernelSymbol R.normal.stress (rows p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ l))
        let L : E n × rtpAng arity → Matrix (Fin 2) (Fin n) ℂ := fun p r a => (nativeGraphLeft D_Obig graph basis (lLeft p) r a : ℂ)
        let B := fun p : E n × rtpAng arity => nativeRightColumn (bRight p)
        let U := fun p : E n × rtpAng arity => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
        let R_inv := fun p : E n × rtpAng arity => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
        let Qop := fun p : E n × rtpAng arity => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, ∀ v : EuclideanSpace ℂ (Fin n),
          (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
            carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
              (L (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, (twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2))).PosDef ∧
          ∀ v : EuclideanSpace ℂ (Fin 2),
            c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
              twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2)))|) →
        let fs := materialCoefficients Qop R_inv L B 1 U (fun _ => (b : ℂ)) S_ord
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) ∧
        ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀)
            (fun q : E n × rtpAng arity =>
              polyCutVec (3 * S_ord) ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                (c₀ + (b : ℝ) • q.1, q.2) l))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val)))
    (hHomPrice :
      ∀ (H : E n × rtpAng arity → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × rtpAng arity → StrongDual ℝ (E n))
        (fs : List (E n × rtpAng arity → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (T : NativeMaterialBuffer (closure O_eta ×ˢ rtpKAng arity t₀ ρ_sub) (O_big ×ˢ rtpOmegaAng arity t₀ c_sub_min)),
        let rows := fun (u : roomSourceUidx S_ord) a =>
          markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site.slope
            (site.G ∘ ((site.chart i).symm : E n → M)) R.normal.frame
            (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ
            (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) (3 * S_ord) a u.2
        let grade := fun u : roomSourceUidx S_ord => S_ord - u.1.val
        let shift := fun u : roomSourceUidx S_ord => u.2.val
        PolynomialMarkSmooth
          (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
          (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
          ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
        ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) →
        JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (fun q : E n × rtpAng arity =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min b O_big c₀, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) →
        (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min b O_big c₀) (rtpOmegaU arity t₀ c_sub_min b O_big c₀)
            (fun q : E n × rtpAng arity =>
              polyCutVec (3 * S_ord) ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) →
        let markOf (r : ℝ) (p : rtpAng arity) (z : E n) : MarkParam (roomSourceSlot n S_ord Q_ord) n :=
          polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord shift)
            (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r, (z, p))))
        let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
        ∃ q_path : ℝ → rtpAng arity → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n,
          ContDiff ℝ ∞ (fun p : (ℝ × rtpAng arity) × E n => q_path p.1.1 p.1.2 p.2) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : rtpAng arity, ∀ z : E n,
            q_path s p z ∈ (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters ∧
            (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
            (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
          (∀ s : ℝ, ∀ p ∈ rtpKAng arity t₀ ρ_sub, ∀ z ∈ O, q_path s p z = markOf (s * ((d : ℝ) / (b : ℝ))) p z) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ rtpKAng arity t₀ ρ_sub,
            WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
            WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
          (∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
            WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
            ∀ p ∈ rtpKAng arity t₀ ρ_sub, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
              let F_unit : ((rtpAng arity × E n) × E n) → ChartForm (E n) := fun trip =>
                guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
                  cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                    χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h ^ ν) trip.2
              ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))
    (hProjPrice :
      ∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
        (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ (H : E n × rtpAng arity → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × rtpAng arity → StrongDual ℝ (E n))
          (bRight : E n × rtpAng arity → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × rtpAng arity → Fin 2 → StressCoordinateModel n)
          (T : NativeMaterialBuffer (closure O_eta ×ˢ rtpKAng arity t₀ ρ_sub) (O_big ×ˢ rtpOmegaAng arity t₀ c_sub_min))
          (fs : List (E n × rtpAng arity → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (p : E n × rtpAng arity) (hp : p ∈ closure O_eta ×ˢ rtpKAng arity t₀ ρ_sub),
          closedBall p.1 ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
          (hSymm : (H p).transpose = H p) →
          (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ 3 * S_ord ∧
            polyCutNorm (3 * S_ord) ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
          let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
            (closure O_eta) hCompClEta hClEtaBig
          ∀ (basisZ : Module.Basis (Fin n) ℝ (R.normal.row p.1).ker)
            (hDim : Module.finrank ℝ (R.normal.row p.1).ker = n)
            (dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n))
            (hDualExp : ∀ y ∈ O_big, ∀ t : StressCoordinateModel n,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
                (R.normal.row y) (R.normal.row y t) =
                ∑ a, dual a y t • materialKernelRows D_Obig p.1 basisZ y a)
            (hDualJet : ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : StressCoordinateModel n,
              ForcingJet m_proj obs O_big {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
            (sample : NativePhysicalSampleAt R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξ p) (bRight p) (lLeft p) (H p))
            (ordinary : Module.finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row p.1) (ξ p)).ker = 2)
            (hRes :
              let pair := nativePhysicalPair R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξ p) (bRight p) (lLeft p)
              let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
              ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
                  ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0),
          fs.map (fun f => f p) = normalizeHistory (b : ℂ)
            (roomSourceVs hc site i D_Obig S_ord (H p) (ξ p) p.1 hSymm hHX basisZ (bRight p) (lLeft p) sample) →
          (∀ x ∈ O_big,
            (roomSourceTw hc site i D_Obig (H p) (ξ p) p.1 hSymm hHX basisZ).Segment m_proj S_ord 1
              (compactHessCoframe hc (H p) (ξ p) hSymm hHX p.1)
              (primaryNormalized 1 (compactHessCoframe hc (H p) (ξ p) hSymm hHX p.1) d
                (compactHessCoframe hc (H p) (ξ p) hSymm hHX x)) d b C₀_seg) →
          ∀ A : GrowingPrimaryMenu (roomSourceFsSlot n fs.length S_ord Q_ord) (ℝ × (E n × rtpAng arity)) n,
            A.mark = globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T
              (fun (u : Fin fs.length × Fin 3) a =>
                markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site.slope (roomSourceG site i) D_Obig.frame
                  (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ (fs.get u.1) (3 * S_ord) a u.2)
              Prod.fst (fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1) (fun _ => (b : ℝ)) (fun _ => 1) ξ H →
            A.cutoff = χ → A.coordinate = frozenCoordinate →
            A.grade = nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord (fun u : Fin fs.length × Fin 3 => u.2.val) →
            A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (roomSourceCap n S_ord) Q_ord →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ site.window i,
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = p.1 ∧ B_outer.width = d ∧
            B_outer.frequency =
              ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site i D_Obig
                  T H ξ fs hLen Prod.fst (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                p.1 d cut target window).frequency ∧
            B_outer.cutoff =
              ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site i D_Obig
                  T H ξ fs hLen Prod.fst (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                p.1 d cut target window).cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 *
                    ((B_outer.width : ℝ) / ((b : ℝ) / (1 + gap⁻¹))) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w •
                  ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                    (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site i D_Obig
                      T H ξ fs hLen Prod.fst (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                    p.1 d cut target window).realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w •
                  ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                    (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site i D_Obig
                      T H ξ fs hLen Prod.fst (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                    p.1 d cut target window).imagShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)))
    (hContTr :
      let μ := samplingProbability (radialMomentHaar arity)
      let key : radialMomentBody arity → rtpAng arity := fun θ =>
        (radialMomentCoordEquiv arity).symm t₀ + ρ_sub • angularVector (radialMomentCoordinate arity) θ
      let eb := EuclideanSpace.basisFun (Fin n) ℝ
      let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
      ∀ (q_path : Fin R.packet.count → ℝ → rtpAng arity → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n),
        (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × rtpAng arity) × E n => q_path a p.1.1 p.1.2 p.2)) →
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : rtpAng arity, ∀ x : E n,
          q_path a s p x ∈ (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters) →
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : radialMomentBody arity, ∀ k', 1 ≤ k' → k' ≤ J_max + 1 → ∀ x : E n,
          (b : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : radialMomentBody arity,
          WeightedJetBound J_max b univ (fun x => deriv (fun r => q_path a r (key θ) x) s) (L_q * θ_tr)) →
        ∀ (Φ₀_col : Fin R.packet.count → E n → ChartForm (E n)),
        (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O) →
        (∀ a, ∀ x ∈ O, ∀ r_i c_j,
          Φ₀_col a x (eb r_i) (eb c_j) =
            ∫ θ : radialMomentBody arity,
              (∫ y : E n, (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).fullSlot
                (eb r_i) (eb c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
        let F_sheet : Fin R.packet.count → ((rtpAng arity × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path a 1 trip.1.1 trip.1.2))
            χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h ^ ν) trip.2
        let Φ_cut_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          ∑ a : Fin R.packet.count, angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x
        let Φ₀_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          (guard x ^ 2) • ∑ a : Fin R.packet.count, s_i a x • Φ₀_col a x
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c_room ((R_g + R_pad_g) * (b : ℝ))) ∧
        (∀ j ≤ J_max, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) b O (s_i a) B_s) →
          WeightedJetBound j b univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((R.packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
              C_tr * ((d : ℝ) / (b : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s))) :
    let μ := samplingProbability (radialMomentHaar arity)
    let key : radialMomentBody arity → rtpAng arity := fun θ =>
      (radialMomentCoordEquiv arity).symm t₀ + ρ_sub • angularVector (radialMomentCoordinate arity) θ
    let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
    ∃ (raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n)
      (q_path : Fin R.packet.count → ℝ → rtpAng arity → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n),
      -- 1. Sub-ball `raw_sub` regularity, norm, cone margin, slow jets, and kernel annihilation
      ContDiffOn ℝ ∞ raw_sub O ∧
      (∀ z ∈ O, ‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) ∧
      (∀ z ∈ O, ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin R.packet.count, γ / (4 * M_mass) ≤ inner ℝ (roomVec (raw_sub z) j) u) ∧
      (∀ k' : ℕ, 1 ≤ k' → k' ≤ N_raw → ∀ z ∈ O, (w_raw : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' raw_sub z‖ ≤ max B_raw_col slowFee₂) ∧
      (∀ z ∈ O, ∀ w : StrongDual ℝ (StressCoordinateModel n), (raw_sub z).2 w = 0 →
        ∀ q ∈ (R.normal.row z).ker, w q = 0) ∧
      -- 2. Homotopy `q_path` properties (for `room_hermitian_quadrature_error` & `hProj`)
      (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × rtpAng arity) × E n => q_path a p.1.1 p.1.2 p.2)) ∧
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : rtpAng arity, ∀ z : E n,
        q_path a s p z ∈ (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters ∧
        (markParamToPolynomialMark (q_path a s p z)).width = s * (d : ℝ) ∧
        (markParamToPolynomialMark (q_path a s p z)).weight = 1) ∧
      (∀ a, ∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
        WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
        ∀ p ∈ rtpKAng arity t₀ ρ_sub, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
          let F_unit : ((rtpAng arity × E n) × E n) → ChartForm (E n) := fun trip =>
            guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
              cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path a 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h ^ ν) trip.2
          ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
      -- 3. `s = 1` exact forward outer wave `B_outer` (`sourceProjection` + slow-envelope difference)
      (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
        (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ a : Fin R.packet.count, ∀ p ∈ rtpKAng arity t₀ ρ_sub, ∀ z ∈ O, closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
        ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart i).target,
        ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window i,
        let B := (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i (q_path a 1 p z) z d cut target window
        let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩
        ∃ B_outer : FixedGaussianMaterial site,
          B_outer.source = i ∧ B_outer.center = z ∧ B_outer.width = d ∧
          B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
          (∀ x ∈ B_outer.body, ∀ u v : E n,
            ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
              ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
          (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
      -- 4. Room continuum transport operator `Φ_cut_chart` directly matching `manifold_transport_neumann_closure`
      (let F_sheet : Fin R.packet.count → ((rtpAng arity × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path a 1 trip.1.1 trip.1.2))
            χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h ^ ν) trip.2
        let Φ_cut_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          ∑ a : Fin R.packet.count, angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x
        let Φ₀_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          (guard x ^ 2) • ∑ a : Fin R.packet.count, s_i a x • normalMeanStressReader R.normal.stress ((raw_sub x).1 a)
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c_room ((R_g + R_pad_g) * (b : ℝ))) ∧
        (∀ j ≤ J_max, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) b O (s_i a) B_s) →
          WeightedJetBound j b univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((R.packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
              C_tr * ((d : ℝ) / (b : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s))) ∧
      -- 5. Exact `s = 1` frequency match with `R.packet.original` along `radialMomentCommonRead`
      (∀ (a : Fin R.packet.count) (θ t_sub : radialMomentBody arity),
        t_sub.val = t₀ + ρ_sub • θ.val →
        ∀ z ∈ O,
          ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path a 1 (key θ) z)).frequency =
            (R.packet.original a).frequency
              (z, (R.packet.original a).offset z +
                R.packet.samplingRadius •
                  (R.packet.key a (radialMomentCommonRead R.packet.sheet R.packet.arity arity hShape t_sub)).val)) := by
  intro μ key θ_tr
  let Ang := rtpAng arity
  let e_ang := radialMomentCoordEquiv arity
  let a_ang := e_ang.symm t₀
  let K_ang := rtpKAng arity t₀ ρ_sub
  let D₀ := 3 * S_ord
  let cap := roomSourceCap n S_ord
  let Uidx := roomSourceUidx S_ord
  let Slot := roomSourceSlot n S_ord Q_ord
  let U := roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ
  let eb := EuclideanSpace.basisFun (Fin n) ℝ
  let Ω_ang := rtpOmegaAng arity t₀ c_sub_min
  have hAngSpec := room_subBall_ang_open_nbhd arity ht₀ hcSubPos hcSubHalf hρPos hρLe
  have opAng := hAngSpec.1
  have ckAng := hAngSpec.2.1
  have hKang := hAngSpec.2.2.1
  have haMem := hAngSpec.2.2.2.1
  have hΩsubBall := hAngSpec.2.2.2.2.1
  have hΩinBody := hAngSpec.2.2.2.2.2.1
  have hKeyEq := hAngSpec.2.2.2.2.2.2
  have hOinBig : O ⊆ O_big := hOOeta.trans (subset_closure.trans hClEtaBig)
  have hOinWin : O ⊆ R.packet.window := hOinBig.trans hObigWin
  have hObigDom : O_big ⊆ R.normal.domain := hObigWin.trans R.packet.inDomain
  have hDimS : Module.finrank ℝ (StressCoordinateModel n) = n + (criticalDim n - n) := by
    have h1 : Module.finrank ℝ (StressCoordinateModel n) = (n + 1).choose 2 := finrank_euclideanSpace_fin
    have h2 : (n + 1).choose 2 = criticalDim n := by
      rw [Nat.choose_two_right, CriticalEmbedding.criticalDim, Nat.add_sub_cancel, mul_comm]
    have h3 : n ≤ criticalDim n := by
      rw [CriticalEmbedding.criticalDim]
      have : 2 * n ≤ n * (n + 1) := by nlinarith only [pos]
      omega
    omega
  have hInvEx (x : E n) (hx : x ∈ O_big) :
      ∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
        (R.normal.row x).comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ K_reader := by
    refine ⟨metricRowRightInverse (registeredStressCoordinateMetric n) (R.normal.row x),
      ContinuousLinearMap.ext fun y => ?_, hInvBd x hx⟩
    exact metricRowRightInverse_rightInverse (registeredStressCoordinateMetric n)
      (registeredStressCoordinateMetric_positive n) (R.normal.row x) (R.normal.onto x (hObigDom hx)) y
  have hRowJet0 : WeightedJetBound 0 w_big O_big R.normal.row R_row₂ :=
    ⟨hRowJet.1, fun k hk x hx => hRowJet.2 k (hk.trans (Nat.zero_le _)) x hx⟩
  -- Unpack per-sheet trace data for every `j_r : Fin R.packet.count`
  choose roomOf kOf zAncOf hzAncOf stemOf LsOf α0Of LαOf hRadPos hRadLe hLsNorm hLαNorm hTube hMatch hPrim
    using fun j_r : Fin R.packet.count =>
      room_sheet_trace_cell_data cbk hr bank R trace arity hShape hMang j_r
  have hRadEq : R.packet.samplingRadius = a_scale := R.sample_eq
  -- Per-sheet cell-evaluated `(H_j, ξ_j, bRight_j, lLeft_j)` and `q_path_j`
  let cellOf (j_r : Fin R.packet.count) := (cbk.template i true (roomOf j_r)).cell (kOf j_r)
  let srcOf (j_r : Fin R.packet.count) := (cbk.template i true (roomOf j_r)).source (kOf j_r).val
  let ptOf (j_r : Fin R.packet.count) (p : E n × Ang) :=
    let wx := (stemOf j_r, (R.normal.row p.1, fderiv ℝ R.normal.row p.1))
    (wx, (cellOf j_r).sectionPoint wx + LsOf j_r p.2)
  let HOf (j_r : Fin R.packet.count) (p : E n × Ang) := (α0Of j_r + LαOf j_r p.2) • (cellOf j_r).hessian (ptOf j_r p)
  let ξOf (j_r : Fin R.packet.count) (p : E n × Ang) := (α0Of j_r + LαOf j_r p.2) • (srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p))
  let bRightOf (j_r : Fin R.packet.count) (p : E n × Ang) := (cellOf j_r).right (ptOf j_r p)
  let lLeftOf (j_r : Fin R.packet.count) (p : E n × Ang) := (cellOf j_r).left (ptOf j_r p)
  have hSheetPack (j_r : Fin R.packet.count) :
      ∃ q_j : ℝ → Ang → E n → MarkParam Slot n,
        ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_j p.1.1 p.1.2 p.2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
          q_j s p z ∈ U.parameters ∧
          (markParamToPolynomialMark (q_j s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_j s p z)).weight = 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
          WeightedJetBound (J_max + 1) b univ (fun z => q_j s p z) L_q ∧
          WeightedJetBound J_max b univ (fun z => deriv (fun r => q_j r p z) s) (L_q * θ_tr)) ∧
        (∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
          WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
          ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
            let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
              guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
                cutSlotChartForm (U.mark (q_j 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                  χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
            ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
        (∀ z ∈ O, ∀ p ∈ K_ang, ∀ r_i c_j : Fin n,
          (∫ y : E n, U.fullSlot (eb r_i) (eb c_j) (q_j 0 p z, y)) =
            normalMeanStressReader R.normal.stress
              (rawGroundColumn j₀ (registeredStressCoordinateMetric n) (R.normal.frame z) (R.normal.row z)
                (ξOf j_r (z, p)) (bRightOf j_r (z, p)) (HOf j_r (z, p)))
              (eb r_i) (eb c_j)) ∧
        (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
          (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
          ∀ p ∈ K_ang, ∀ z ∈ O, closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window i,
          let B := U.material site i (q_j 1 p z) z d cut target window
          let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = z ∧ B_outer.width = d ∧
            B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
        (∀ z ∈ O, ∀ p ∈ K_ang, (U.mark (q_j 1 p z)).frequency = ξOf j_r (z, p)) := by
    let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
    have hPtMem (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) := hMatch j_r p.2 (hΩinBody p.2 hp.2)
    have hSample_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        NativePhysicalSampleAt R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξOf j_r p) (bRightOf j_r p) (lLeftOf j_r p) (HOf j_r p) := by
      refine Exists.elim (hPtMem p hp) fun t_c htc_all => ?_
      have htc := htc_all.1
      have hLs := htc_all.2.1
      have hα := htc_all.2.2.1
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc (α0Of j_r + LαOf j_r p.2)
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      exact sample_of_stress_metric_eq R.tensor_eq (congrFun R.metric_eq p.1) _ _ _ _ _ _ _
        (by simpa only [ptOf, HOf, ξOf, bRightOf, lLeftOf, cellOf, srcOf, hLs] using h1.2.2.2.2)
    have hOrd_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        Module.finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row p.1) (ξOf j_r p)).ker = 2 := by
      refine Exists.elim (hPtMem p hp) fun t_c htc_all => ?_
      have htc := htc_all.1
      have hLs := htc_all.2.1
      have hα := htc_all.2.2.1
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc (α0Of j_r + LαOf j_r p.2)
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      have hξ : ξOf j_r p = (α0Of j_r + LαOf j_r p.2) • (srcOf j_r).chart
          (1, (cellOf j_r).angle ((stemOf j_r, R.normal.row p.1, fderiv ℝ R.normal.row p.1),
            (cellOf j_r).sectionPoint (stemOf j_r, R.normal.row p.1, fderiv ℝ R.normal.row p.1) +
              R.packet.samplingRadius • t_c)) :=
        congrArg (fun u => (α0Of j_r + LαOf j_r p.2) • (srcOf j_r).chart
          (1, (cellOf j_r).angle ((stemOf j_r, R.normal.row p.1, fderiv ℝ R.normal.row p.1),
            (cellOf j_r).sectionPoint (stemOf j_r, R.normal.row p.1, fderiv ℝ R.normal.row p.1) + u))) hLs
      exact pencil_ker_finrank_of_eq R.tensor_eq hξ (R.normal.row p.1) h1.2.2.2.1
    have hHXMem_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => HOf j_r p rc.1 rc.2), ξOf j_r p) ∈
          compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ := by
      refine Exists.elim (hPtMem p hp) fun t_c htc_all => ?_
      have htc := htc_all.1
      have hLs := htc_all.2.1
      have hα := htc_all.2.2.1
      have hαIcc : α0Of j_r + LαOf j_r p.2 ∈ Icc (1 : ℝ) (1 + r / 2) :=
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ hαIcc
      have hEnt := (hCbkRat (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ hαIcc
      have hSymm : (HOf j_r p).transpose = HOf j_r p := (hSample_j p hp).2.2.1
      refine ⟨norm_hessVec_le_of_entrywise hMHmat.le (fun r' c' => by simpa only [ptOf, HOf, cellOf, hLs] using hEnt r' c'),
        by simpa only [ptOf, ξOf, cellOf, srcOf, hLs] using h1.2.1, fun v => ?_⟩
      rw [hessVecToSymMatrix_of_symm (HOf j_r p) hSymm]
      simpa only [ptOf, HOf, cellOf, hLs] using h1.1 v
    have hLlNorm_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) (a : Fin 2) : ‖lLeftOf j_r p a‖ ≤ M_ll := by
      refine Exists.elim (hPtMem p hp) fun t_c htc_all => ?_
      have htc := htc_all.1
      have hLs := htc_all.2.1
      have hα := htc_all.2.2.1
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      simpa only [ptOf, lLeftOf, cellOf, hLs] using h1.2.2.1 a
    have hIntr_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) (w : StressCoordinateModel n) :
        c_intr * ‖w‖ ^ 2 ≤ intrCokernelQuad R.normal.stress (R.normal.row p.1) (ξOf j_r p) (lLeftOf j_r p) w := by
      refine Exists.elim (hPtMem p hp) fun t_c htc_all => ?_
      have htc := htc_all.1
      have hLs := htc_all.2.1
      have hα := htc_all.2.2.1
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).2 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        (hInvEx p.1 hp.1) R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩ w
      exact intrCokernelQuad_of_eq R.tensor_eq _ _ _ _
        (by simpa only [ptOf, ξOf, lLeftOf, cellOf, srcOf, hLs] using h1)
    have hUfloor_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        let pair := nativePhysicalPair R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξOf j_r p) (bRightOf j_r p) (lLeftOf j_r p)
        let Z := sqrtWeightedColumns (phaseImaginaryWeight (HOf j_r p)) pair.1
        (∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ twoColumnGram Z *ᵥ (fun l => v l)).re) ∧
        ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
            ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z)| := by
      intro pair Z
      refine Exists.elim (hPtMem p hp) fun t_c htc_all => ?_
      have htc := htc_all.1
      have hLs := htc_all.2.1
      have hα := htc_all.2.2.1
      have hPairMatch := htc_all.2.2.2
      have hSamp := hSample_j p hp
      have hαIcc : α0Of j_r + LαOf j_r p.2 ∈ Icc (1 : ℝ) (1 + r / 2) :=
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      constructor
      · intro v
        have hG := (hCbkRat (roomOf j_r) (kOf j_r)).2 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
          (hInvEx p.1 hp.1) R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ hαIcc v
        let basePair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
          ((srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p))) (bRightOf j_r p) (lLeftOf j_r p)
        have hPsmul : pair = (basePair.1, (α0Of j_r + LαOf j_r p.2) • basePair.2) :=
          (congrArg_nativePhysicalPair R.tensor_eq (congrFun R.metric_eq p.1)
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
            (ξOf j_r p) (bRightOf j_r p) (lLeftOf j_r p)).trans
          (nativePhysicalPair_smul_freq j₀ (registeredStressCoordinateMetric n)
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
            (α := α0Of j_r + LαOf j_r p.2) ((srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p)))
            (bRightOf j_r p) (lLeftOf j_r p))
        have hGramId : twoColumnGram Z = (α0Of j_r + LαOf j_r p.2) • phaseRowGram basePair.1 basePair.2 :=
          (sqrtWeightedColumns_gram_eq_phaseRowGram (HOf j_r p) pair.1 pair.2
            hSamp.2.2.1 hSamp.2.2.2.1 hSamp.2.2.2.2.1.posSemidef).trans
          ((congrArg₂ phaseRowGram (congrArg Prod.fst hPsmul) (congrArg Prod.snd hPsmul)).trans
            (phaseRowGram_smul_right basePair.1 basePair.2 (α0Of j_r + LαOf j_r p.2)))
        exact gram_re_le_of_eq hGramId
          (by simpa only [basePair, ptOf, bRightOf, lLeftOf, cellOf, srcOf, hLs] using hG)
      · intro u₁ hu₁ v₁ hv₁
        refine Exists.elim (hΩsubBall p.2 hp.2) fun u hu_all => ?_
        have hu := hu_all.1
        have heq := hu_all.2
        have hM := hPairMatch p.1 (hObigWin hp.1)
        have hZsm : Z = sqrtWeightedColumns (phaseImaginaryWeight (HOf j_r p))
            (nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξOf j_r p) (bRightOf j_r p) (lLeftOf j_r p)).1 :=
          congrArg₂_fn (fun s m => sqrtWeightedColumns (phaseImaginaryWeight (HOf j_r p))
            (nativePhysicalPair s m (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξOf j_r p) (bRightOf j_r p) (lLeftOf j_r p)).1)
            R.tensor_eq (congrFun R.metric_eq p.1)
        have hCrossEq := (congrArg gramCross hZsm).trans hM.2.1
        have hDetEq := (congrArg gramDet hZsm).trans hM.2.2.1
        have hSub := hSubBallRes j_r p.1 hp.1 u hu u₁ hu₁ v₁ hv₁
        exact spectral_gap_of_eq hCrossEq hDetEq (by simpa only [heq, hRadEq] using hSub)
    have hLsBd_j : ‖LsOf j_r‖ ≤ C_ratio * gap := (hLsNorm j_r).trans (by rw [hRadEq]; exact hScaleGap)
    have hLαBd_j : ‖LαOf j_r‖ ≤ C_ratio * gap := (hLαNorm j_r).trans (by rw [hRadEq]; exact hScaleGap)
    have hMemK_j : ∀ q ∈ Ω_u, (0 : NativeMarkSource 96 (cellOf j_r).d) + LsOf j_r q.2 ∈
        (fun p : ℝ × NativeMarkSource 96 (cellOf j_r).d => p.1 • p.2) ''
          (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall (cellOf j_r).d) := fun q hq => by
      have hEx := hMatch j_r q.2 (hΩinBody q.2 hq.2)
      exact zero_add_mem_smul_image hEx.choose_spec.2.1 ⟨(hRadPos j_r).le, hRadLe j_r⟩ hEx.choose_spec.1
    have hMemα_j : ∀ q ∈ Ω_u, α0Of j_r + LαOf j_r q.2 ∈ Icc (1 : ℝ) (1 + r / 2) := fun q hq => by
      have hα := (hMatch j_r q.2 (hΩinBody q.2 hq.2)).choose_spec.2.2.1
      exact ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
    let pt0 (q : E n × Ang) :=
      let wq := (stemOf j_r, (R.normal.row (c₀ + (b : ℝ) • q.1), fderiv ℝ R.normal.row (c₀ + (b : ℝ) • q.1)))
      (wq, (cellOf j_r).sectionPoint wq + ((0 : NativeMarkSource 96 (cellOf j_r).d) + LsOf j_r q.2))
    have hpt0 (q : E n × Ang) : pt0 q = ptOf j_r (c₀ + (b : ℝ) • q.1, q.2) :=
      congrArg (fun u =>
        let wq := (stemOf j_r, (R.normal.row (c₀ + (b : ℝ) • q.1), fderiv ℝ R.normal.row (c₀ + (b : ℝ) • q.1)))
        (wq, (cellOf j_r).sectionPoint wq + u)) (zero_add (LsOf j_r q.2))
    let hx_j : E n × Ang → HessVec n × StrongDual ℝ (E n) := fun q =>
      (WithLp.toLp 2 (fun rc : Fin n × Fin n => HOf j_r (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
       ξOf j_r (c₀ + (b : ℝ) • q.1, q.2))
    have hSlowEq1 :
        (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => ((α0Of j_r + LαOf j_r q.2) • (cellOf j_r).hessian (pt0 q)) rc.1 rc.2),
           (α0Of j_r + LαOf j_r q.2) • (srcOf j_r).chart (1, (cellOf j_r).angle (pt0 q)))) = hx_j :=
      funext fun q => congrArg (fun p =>
        ((WithLp.toLp 2 (fun rc : Fin n × Fin n => ((α0Of j_r + LαOf j_r q.2) • (cellOf j_r).hessian p) rc.1 rc.2) : HessVec n),
         (α0Of j_r + LαOf j_r q.2) • (srcOf j_r).chart (1, (cellOf j_r).angle p))) (hpt0 q)
    have hSlowEq2 :
        (fun q : E n × Ang => (cellOf j_r).right (pt0 q)) =
        fun q : E n × Ang => bRightOf j_r (c₀ + (b : ℝ) • q.1, q.2) :=
      funext fun q => congrArg (cellOf j_r).right (hpt0 q)
    have hSlowEq3 :
        (fun q : E n × Ang => (cellOf j_r).left (pt0 q)) =
        fun q : E n × Ang => lLeftOf j_r (c₀ + (b : ℝ) • q.1, q.2) :=
      funext fun q => congrArg (cellOf j_r).left (hpt0 q)
    have hHX_u_j := slow_pack_of_eq hSlowEq1 hSlowEq2 hSlowEq3
      (hCbkSlow (roomOf j_r) (kOf j_r) (zAncOf j_r) (hzAncOf j_r) (stemOf j_r)
        (fun x hx => hTube j_r x (hObigWin hx)) (LsOf j_r) (α0Of j_r) (LαOf j_r)
        hLsBd_j hLαBd_j hMemK_j hMemα_j)
    let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig hObigDom (closure O_eta) hCompClEta hClEtaBig
    exact room_sheet_homotopy_and_projection (Module.finBasis ℝ (StressCoordinateModel n)) j₀
      (registeredStressCoordinateMetric n) hDimS S_ord Q_ord Q_quad Q_data J_max m_proj N_cut
      χ compactχ smoothχ plateauχ ((n : ℝ) * M_H_mat) c_pd M_ξ M_ll L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ E₀
      c_intr c_U B_η B_g B_σ C_hist M_c_box L_q M_room R_pad C_env E_str hc hcIntr hMll hMP0 hMincl0 hChist1
      K_reader R_row₂ hKreader hRrow P₁_dual C₀_seg site i hm hm1 D_Obig R.tensor_eq b d w_big hb1 hdb hbw
      gap hgap hgap1 hRatioGap hPair O O_eta O_big opO opOeta opObig hOOeta hClEtaBig hCompClEta
      Subset.rfl hObigTarget hObigSiteWin hObigConv (fun x _ => congrFun R.metric_eq x) x₀ hx₀ c₀
      hRowJet0 hInvBd ε_cok hε0 hε1 hε2 hCloseCok hPFJ hDFJ hInclFJ hDualSpec hSegSpec α_src hShapeSrc hImm
      R₀ R_B F₀ E₁ hGeoHist hHessHist hGeoHom hHessHom hSynHom Ω_ang K_ang opAng ckAng hKang a_ang haMem
      h ν hh hν η hηSm hη0 hη1 hηOne hηSupp hηJet (HOf j_r) (ξOf j_r) (bRightOf j_r) (lLeftOf j_r)
      hSample_j hOrd_j hHXMem_j hLlNorm_j hIntr_j hUfloor_j
      hHX_u_j
      (hHistPrice (HOf j_r) (ξOf j_r) (bRightOf j_r) (lLeftOf j_r)
        (fun q hq => ⟨(hSample_j (c₀ + (b : ℝ) • q.1, q.2) ⟨hq.1, hq.2⟩).2.2.1,
          (hSample_j (c₀ + (b : ℝ) • q.1, q.2) ⟨hq.1, hq.2⟩).2.2.2.2.1⟩)
        (fun q hq => hHXMem_j (c₀ + (b : ℝ) • q.1, q.2) ⟨hq.1, hq.2⟩)
        hHX_u_j.1.1 hHX_u_j.1.2.1 hHX_u_j.1.2.2 hHX_u_j.2.1 hHX_u_j.2.2)
      (fun fs hLen T hSm hDeg hJet => hHomPrice (HOf j_r) (ξOf j_r) fs hLen T hSm
        (fun q hq => ⟨(hSample_j (c₀ + (b : ℝ) • q.1, q.2) ⟨hq.1, hq.2⟩).2.2.1,
          (hSample_j (c₀ + (b : ℝ) • q.1, q.2) ⟨hq.1, hq.2⟩).2.2.2.2.1⟩)
        (fun q hq => hHXMem_j (c₀ + (b : ℝ) • q.1, q.2) ⟨hq.1, hq.2⟩)
        hHX_u_j.1.1 hHX_u_j.1.2.1
        hDeg hJet)
      (fun obs cut hobs hcut1 hCutAnn T fs hLen p hp hBallO hDegNorm basisZ hDimZ dual hDualExp hDualJet =>
        hProjPrice obs cut hobs hcut1 hCutAnn (HOf j_r) (ξOf j_r) (bRightOf j_r) (lLeftOf j_r)
          T fs hLen p hp hBallO (hSample_j p ⟨hClEtaBig hp.1, hKang hp.2⟩).2.2.1 (hHXMem_j p ⟨hClEtaBig hp.1, hKang hp.2⟩) hDegNorm
          basisZ hDimZ dual hDualExp hDualJet (hSample_j p ⟨hClEtaBig hp.1, hKang hp.2⟩) (hOrd_j p ⟨hClEtaBig hp.1, hKang hp.2⟩)
          (fun u₁ hu₁ v₁ hv₁ => abs_pos.mp (lt_of_lt_of_le hgap ((hUfloor_j p ⟨hClEtaBig hp.1, hKang hp.2⟩).2 u₁ hu₁ v₁ hv₁))))
  choose q_path hqSm hqBox hqSpaceDeriv hqFunit hqZero hqProj hqFreq using hSheetPack
  -- Build `raw_sub` via `room_subBall_raw_and_cone`
  let P_param (j_r : Fin R.packet.count) := NativeMarkSource 96 (cellOf j_r).d × ℝ
  let keyParam (j_r : Fin R.packet.count) (θ : radialMomentBody arity) : P_param j_r :=
    (LsOf j_r (key θ), α0Of j_r + LαOf j_r (key θ))
  have hKeyCont (j_r : Fin R.packet.count) : Continuous (keyParam j_r) := by
    have hkC : Continuous key :=
      continuous_const.add ((angularVector_continuous _ (radialMomentCoordinate_continuous arity)).const_smul ρ_sub)
    exact ((LsOf j_r).continuous.comp hkC).prodMk (continuous_const.add ((LαOf j_r).continuous.comp hkC))
  let colFn (j_r : Fin R.packet.count) (q : P_param j_r × E n) : StrongDual ℝ (StressCoordinateModel n) :=
    let wx := (stemOf j_r, (R.normal.row q.2, fderiv ℝ R.normal.row q.2))
    let px := (wx, (cellOf j_r).sectionPoint wx + q.1.1)
    rawGroundColumn j₀ (registeredStressCoordinateMetric n) (R.normal.frame q.2) (R.normal.row q.2)
      (q.1.2 • (srcOf j_r).chart (1, (cellOf j_r).angle px)) ((cellOf j_r).right px) (q.1.2 • (cellOf j_r).hessian px)
  have hColPack (j_r : Fin R.packet.count) :=
    (hCbkCol (roomOf j_r) (kOf j_r)).2 (zAncOf j_r) (hzAncOf j_r) (stemOf j_r)
      (fun x hx => hTube j_r x (hOinWin hx))
  choose W_j hOpenWj hSubWj hColSm using fun j_r => (hColPack j_r).1
  have hKeyInK (j_r : Fin R.packet.count) (θ : radialMomentBody arity) :
      LsOf j_r (key θ) ∈ (fun p : ℝ × NativeMarkSource 96 (cellOf j_r).d => p.1 • p.2) ''
        (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall (cellOf j_r).d) ∧
      α0Of j_r + LαOf j_r (key θ) ∈ Icc (1 : ℝ) (1 + r / 2) := by
    have hkMem : key θ ∈ K_ang :=
      ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩
    have hEx := hMatch j_r (key θ) (hΩinBody (key θ) (hKang hkMem))
    exact ⟨⟨(R.packet.samplingRadius, hEx.choose), ⟨⟨(hRadPos j_r).le, hRadLe j_r⟩, hEx.choose_spec.1⟩,
        hEx.choose_spec.2.1.symm⟩,
      ⟨hEx.choose_spec.2.2.1.1, hEx.choose_spec.2.2.1.2.trans (add_le_add le_rfl (hRadLe j_r))⟩⟩
  have hColJetRaw (j_r : Fin R.packet.count) (θ : radialMomentBody arity) :
      WeightedJetBound N_raw w_raw O (fun z => colFn j_r (keyParam j_r θ, z)) B_raw_col := by
    have hBig := ((hColPack j_r).2 _ (hKeyInK j_r θ).1 _ (hKeyInK j_r θ).2).2
    refine ⟨hBig.1, fun k' hk' z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w_raw.property.le hwraw k') (norm_nonneg _)).trans
      (hBig.2 k' hk' z hz)
  have hColClose (j_r : Fin R.packet.count) (z : E n) (hz : z ∈ O) (θ₁) (θ₂ : radialMomentBody arity) :
      ‖R.normal.primaryIntegrand z (R.packet.mark j_r z θ₁) - colFn j_r (keyParam j_r θ₂, z)‖ ≤
        3 * C_osc * a_scale := by
    have hPrimEx := hPrim j_r z (hOinWin hz) θ₁
    let t₁ := hPrimEx.choose
    have ht1 := hPrimEx.choose_spec.1
    have hPrimEq := hPrimEx.choose_spec.2
    have hkMem : key θ₂ ∈ K_ang := ⟨(ρ_sub, θ₂), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ₂⟩, rfl⟩
    have hM2Ex := hMatch j_r (key θ₂) (hΩinBody (key θ₂) (hKang hkMem))
    let t₂ := hM2Ex.choose
    have ht2 := hM2Ex.choose_spec.1
    have hLs2 := hM2Ex.choose_spec.2.1
    have hα2 := hM2Ex.choose_spec.2.2.1
    have hFr2 : ‖R.normal.frame z‖ ≤ 2 := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hFrameJet.2 0 (Nat.zero_le N_raw) z (hOinBig hz)
    have hLip := (hCbkCol (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r z (hOinWin hz))
      (hInvEx z (hOinBig hz)) (R.normal.frame z) hFr2
      (R.packet.samplingRadius • t₁) ⟨(R.packet.samplingRadius, t₁), ⟨⟨(hRadPos j_r).le, hRadLe j_r⟩, ht1⟩, rfl⟩
      (LsOf j_r (key θ₂)) (hKeyInK j_r θ₂).1 1 ⟨le_rfl, by linarith only [hr]⟩
      (α0Of j_r + LαOf j_r (key θ₂)) (hKeyInK j_r θ₂).2
    have hDist1 : dist (R.packet.samplingRadius • t₁) (LsOf j_r (key θ₂)) ≤ 2 * a_scale :=
      dist_smul_unitBall_le (hRadPos j_r).le hRadEq hLs2 ht1 ht2
    have hDist2 : |(1 : ℝ) - (α0Of j_r + LαOf j_r (key θ₂))| ≤ a_scale := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα2.1)]
      linarith only [hα2.2, hRadEq]
    exact norm_sub_le_of_eq hPrimEq
      (hLip.trans ((mul_le_mul_of_nonneg_left (add_le_add hDist1 hDist2) hCoscNN).trans_eq (by ring)))
  have hRawSpec :=
    room_subBall_raw_and_cone R arity O opO hOinWin N_raw w_raw m₂ slots₂ M₀_raw γ slowFee₂
      m_mass M_mass C_osc B_raw_col hM0nn hγ hmMassPos hMmass1 hRawNorm hRawMargin hRawJet
      hMassBd hOsc1 hOscCone P_param keyParam hKeyCont W_j hOpenWj colFn hColSm
      (fun j_r z hz θ => hSubWj j_r ⟨hKeyInK j_r θ, hz⟩) hColJetRaw hColClose hBrawnn hSlow2nn
  have hRawSm := hRawSpec.1
  have hRawNormSub := hRawSpec.2.1
  have hRawMargSub := hRawSpec.2.2.1
  have hRawJetSub := hRawSpec.2.2.2.1
  have hRawAnnSub := hRawSpec.2.2.2.2
  let raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n := fun z =>
    (fun j => ∫ θ : radialMomentBody arity, colFn j (keyParam j θ, z) ∂μ,
     nativeMeanGraphRead R.normal R.packet.graph R.packet.coordinates z)
  -- Connect `normalMeanStressReader R.normal.stress ((raw_sub x).1 j_r)` to `∫ θ, ∫ y, U.fullSlot ... ∂μ`
  let Φ₀_col : Fin R.packet.count → E n → ChartForm (E n) :=
    fun a x => normalMeanStressReader R.normal.stress ((raw_sub x).1 a)
  have hΦ₀Sm (a : Fin R.packet.count) : ContDiffOn ℝ ∞ (Φ₀_col a) O :=
    normalMeanStressReader_contDiffOn R.normal.stress
      ((contDiff_pi.mp contDiff_fst a).contDiffOn.comp hRawSm (mapsTo_univ _ _))
  have hΦ₀Eq (a : Fin R.packet.count) (x : E n) (hx : x ∈ O) (r_i c_j : Fin n) :
      Φ₀_col a x (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j) =
        ∫ θ : radialMomentBody arity,
          (∫ y : E n, U.fullSlot (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j)
            (q_path a 0 (key θ) x, y)) ∂μ := by
    let Ev : StrongDual ℝ (StressCoordinateModel n) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (R.normal.stress.symm
        (symmetricSquareProduct (E n) (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j)))
    have hIntCol : Integrable (fun θ : radialMomentBody arity => colFn a (keyParam a θ, x)) μ := by
      have hBodySpec := radialMomentBody_and_haar_spec arity
      haveI : CompactSpace (radialMomentBody arity) := isCompact_iff_compactSpace.mp hBodySpec.1
      haveI : IsFiniteMeasure (radialMomentHaar arity) := hBodySpec.2.2.2.1
      haveI : IsProbabilityMeasure μ := samplingProbability_univ (radialMomentHaar arity) hBodySpec.2.2.2.2.1
      have hCont : Continuous (fun θ : radialMomentBody arity => colFn a (keyParam a θ, x)) :=
        continuous_iff_continuousAt.mpr fun θ => by
          have hMemW : (keyParam a θ, x) ∈ W_j a := hSubWj a ⟨hKeyInK a θ, hx⟩
          exact ContinuousAt.comp (g := colFn a)
            (f := fun θ' : radialMomentBody arity => (keyParam a θ', x))
            ((hColSm a).contDiffAt ((hOpenWj a).mem_nhds hMemW)).continuousAt
            (((hKeyCont a).continuousAt).prodMk continuousAt_const)
      exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change Ev (∫ θ : radialMomentBody arity, colFn a (keyParam a θ, x) ∂μ) = _
    rw [← Ev.integral_comp_comm hIntCol]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have hkMem : key θ ∈ K_ang := ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩
    exact (hqZero a x hx (key θ) hkMem r_i c_j).symm
  have hContSpec := hContTr q_path hqSm (fun a s hs p x => (hqBox a s hs p x).1)
    (fun a s hs θ k' _ hk2 x => (hqSpaceDeriv a s hs (key θ) ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩).1.2 k' hk2 x (mem_univ x))
    (fun a s hs θ => (hqSpaceDeriv a s hs (key θ) ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩).2)
    Φ₀_col hΦ₀Sm hΦ₀Eq
  have hFreqMatch (a : Fin R.packet.count) (θ t_sub : radialMomentBody arity)
      (htSub : t_sub.val = t₀ + ρ_sub • θ.val) (z : E n) (hz : z ∈ O) :
      (U.mark (q_path a 1 (key θ) z)).frequency =
        (R.packet.original a).frequency
          (z, (R.packet.original a).offset z +
            R.packet.samplingRadius •
              (R.packet.key a (radialMomentCommonRead R.packet.sheet R.packet.arity arity hShape t_sub)).val) := by
    have hkMem : key θ ∈ K_ang := ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩
    have h1 := hqFreq a z hz (key θ) hkMem
    have hMatchZ := (hMatch a (key θ) (hΩinBody (key θ) (hKang hkMem))).choose_spec.2.2.2
    have h2 := (hMatchZ z (hOinWin hz)).2.2.2
    have hθEq : (R.packet.key a (radialMomentCommonRead R.packet.sheet R.packet.arity arity hShape t_sub)).val =
        castMarkSource (congrFun hShape a).symm ((e_ang (key θ)) a) := by
      rw [hKeyEq θ, ← htSub]
      exact (radialMomentCommonRead_coordinate R.packet.sheet R.packet.arity arity hShape t_sub a).trans
        (cast_eq_castMarkSource (congrFun hShape a).symm (t_sub.val a))
    exact h1.trans (h2.trans (congrArg (fun u => (R.packet.original a).frequency
      (z, (R.packet.original a).offset z + R.packet.samplingRadius • u)) hθEq.symm))
  exact ⟨raw_sub, q_path, hRawSm, hRawNormSub, hRawMargSub, hRawJetSub, hRawAnnSub,
    hqSm, hqBox, hqFunit,
    fun obs cut hobs hcut1 hCutAnn a p hp z hz hBallO target window =>
      hqProj a obs cut hobs hcut1 hCutAnn p hp z hz hBallO target window,
    hContSpec, hFreqMatch⟩

end TraceRoomTransportPack


end CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
