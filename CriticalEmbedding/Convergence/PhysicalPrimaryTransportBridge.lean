import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Endpoint.PrimaryGaussianTransport
import CriticalEmbedding.Endpoint.PhysicalPrimaryMetricSum
import CriticalEmbedding.Endpoint.ReconstructedGaussianPlacement
import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily
import CriticalEmbedding.Endpoint.UniformWaveform
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Installation.NativeTangentialLeakageJets
import CriticalEmbedding.Installation.PulseStageMetricBudget
import GlobalEmbedding.Paper.IncrementsComplexLinearizedMetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import GlobalEmbedding.Offline.TaylorAlongLine

/-! Source projection of the two original finite Gaussian position envelopes.
The cutoff and quadratic chirp stay inside the real and imaginary amplitudes.
The tangent, normal and phase readings retain their signs when their
finite coefficients are combined before estimating the remaining jets. -/
noncomputable section
open Set Filter Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Pos" => {t : ℝ // 0 < t}
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxErrors 300
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open scoped ComplexOrder

private abbrev transportMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev transportMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev transportMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] transportMapNorm transportMapSeminorm transportMapSpace

private abbrev transportMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev transportMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := transportMapNorm A B
  infer_instance

attribute [local instance 2300] transportMapOpNorm transportMapTopology

private abbrev transportDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] transportDualSeminorm

private abbrev transportFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev transportFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] transportFormNorm transportFormSeminorm

private abbrev transportFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] transportFormSpace

private abbrev transportStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] transportStressReaderNorm

private abbrev transportGramTargetTopology (n : ℕ) :
    TopologicalSpace ((E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n)) :=
  transportMapTopology (E n →L[ℝ] E (criticalDim n)) (ChartForm (E n))

attribute [local instance 2400] transportGramTargetTopology

private theorem transport_contract {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (T : A →L[ℝ] B →L[ℝ] C)
    (hT : ‖T‖ ≤ 1) {a : A} {b : B} {p q : ℝ}
    (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ q) : ‖T a b‖ ≤ p*q := by
  have hp := (norm_nonneg a).trans ha
  exact (T.le_opNorm₂ a b).trans (mul_le_mul
    ((mul_le_mul hT ha (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) hb (norm_nonneg _) hp)

private def transportCost {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : A →L[ℝ] B) := ‖T‖

private theorem transportCost_nn {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : A →L[ℝ] B) : 0 ≤ transportCost T :=
  norm_nonneg T

private abbrev transportHessGroup (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E (criticalDim n)) :=
  transportMapNorm (E n) (E n →L[ℝ] E (criticalDim n))

private abbrev transportHessSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E (criticalDim n)) :=
  transportMapSpace (E n) (E n →L[ℝ] E (criticalDim n))

attribute [local instance 2500] transportHessGroup transportHessSpace

private theorem transport_real_norm_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : ℝ) (v : W) : ‖a • v‖ = ‖a‖ * ‖v‖ := norm_smul a v

private theorem transport_apply_jet {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {d : Pos} {O Z : Set X}
    (ho : IsOpen O) (hz : Z ⊆ O) {F : X → V →L[ℝ] W} {g : X → V} {C D₀ : ℝ}
    (hF : ForcingJet J d O Z F C) (hg : ForcingJet J d O Z g D₀) :
    ForcingJet J d O Z (fun x ↦ F x (g x)) ((2:ℝ)^J*C*D₀) :=
  ForcingJet.bilinear ho hz (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    ContinuousLinearMap.norm_id_le hF hg

private theorem funded_clm_comp_jet
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {b : Pos} {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {f : X → (V →L[ℝ] W)} {g : X → (U →L[ℝ] V)} {c d : ℝ}
    (hf : ForcingJet N b Ω Z f c) (hg : ForcingJet N b Ω Z g d) :
    ForcingJet N b Ω Z (fun x => (f x).comp (g x)) ((2 : ℝ)^N * c * d) :=
  ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ U V W)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hf hg

private theorem transport_postcompose_jet (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {d : Pos} {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O)
    {f : X → V →L[ℝ] W} {c : ℝ} (hf : ForcingJet N d O Z f c) :
    ForcingJet N d O Z (fun x => ContinuousLinearMap.compL ℝ U V W (f x)) c := by
  have h := ForcingJet.linear op inside (ContinuousLinearMap.compL ℝ U V W) hf
  exact h.increase (mul_le_of_le_one_left hf.budget.2.1 (ContinuousLinearMap.norm_compL_le _ _ _ _))

private theorem transport_linear_price {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : U →L[ℝ] V) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {m : ℕ} {d : Pos} {O Z : Set X}, IsOpen O → Z ⊆ O →
      ∀ {f : X → U} {p : ℝ}, ForcingJet m d O Z f p → ForcingJet m d O Z (fun x => T (f x)) (c*p) := by
  refine ⟨‖T‖, norm_nonneg T, ?_⟩
  intro m d O Z op inside f p h
  exact ForcingJet.linear op inside T h

section Euclidean

/-- Lower the original ambient envelope with the derivative of the actual
reference. All fields in the identity below are determined before any
Taylor coefficients are chosen. -/
def primaryLowered («G» P : X → Y) (x : X) : X := (fderiv ℝ «G» x).adjoint (P x)

def primaryNormal («G» P : X → Y) (x : X) : Y :=
  P x - freeGramRightInverse (fderiv ℝ «G» x) (primaryLowered «G» P x)

theorem primaryNormal_orthogonal («G» P : X → Y) (x : X) (imm : Injective (fderiv ℝ «G» x)) :
    primaryNormal «G» P x ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ := by
  let A := fderiv ℝ «G» x
  rw [ContinuousLinearMap.orthogonal_range]
  change A.adjoint (P x - A ((A.adjoint.comp A).inverse (A.adjoint (P x)))) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr ((frame_gram_positive_invertible A imm).2.2.self_apply_inverse _).symm

def primaryChristoffel («G» : X → Y) (x u v : X) : X :=
  let A := fderiv ℝ «G» x
  (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ «G») x u v))

def primaryNormalHessian («G» : X → Y) (x u v : X) : Y :=
  let A := fderiv ℝ «G» x
  (LinearMap.range A.toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ «G») x u v)

def primaryLCPair («G» P : X → Y) (u v x : X) : ℝ :=
  fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ «G» y v) (P y)) x u +
  fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ «G» y u) (P y)) x v -
  2*inner ℝ (primaryChristoffel «G» x u v) (primaryLowered «G» P x)

def primaryIIPair («G» P : X → Y) (u v x : X) : ℝ :=
  -2*inner ℝ (primaryNormalHessian «G» x u v) (primaryNormal «G» P x)

def primaryPhasePair («G» P : X → Y) (ξ : StrongDual ℝ X) (w : ℝ) (u v x : X) : ℝ :=
  (ξ u/w)*inner ℝ (fderiv ℝ «G» x v) (P x)+(ξ v/w)*inner ℝ (fderiv ℝ «G» x u) (P x)

/-- The exact two real metric terms of any actual envelope, including
the cutoff derivative in both differentiated lowerings. -/
theorem primary_metric_lc_normal («G» P : X → Y) (x u v : X) (smooth : ContDiffAt ℝ 2 «G» x)
    (imm : Injective (fderiv ℝ «G» x)) (diff : DifferentiableAt ℝ P x) :
    incrementsCoordinateMetricVariation «G» P x u v = primaryLCPair «G» P u v x + primaryIIPair «G» P u v x := by
  have h := increments_hessian_pairing_gram_normal «G» x u v (primaryLowered «G» P x) (primaryNormal «G» P x)
    imm (primaryNormal_orthogonal «G» P x imm)
  have same : freeGramRightInverse (fderiv ℝ «G» x) (primaryLowered «G» P x)+primaryNormal «G» P x = P x := by
    unfold primaryNormal
    abel
  change inner ℝ (fderiv ℝ (fderiv ℝ «G») x u v)
      (freeGramRightInverse (fderiv ℝ «G» x) (primaryLowered «G» P x)+primaryNormal «G» P x) =
    inner ℝ (primaryChristoffel «G» x u v) (primaryLowered «G» P x) +
      inner ℝ (primaryNormalHessian «G» x u v) (primaryNormal «G» P x) at h
  rw [same] at h
  rw [show incrementsCoordinateMetricVariation «G» P x u v = _ from
    increments_metric_variation_lowered_pairings «G» P x u v smooth diff,h]
  unfold primaryLCPair primaryIIPair
  ring

/-- In familiar covector coordinates the two ordinary directional readings
are those of the original lowered covector. -/
theorem primaryLCPair_eq_covariant («G» P : X → Y) (u v x : X)
    (diff : DifferentiableAt ℝ (primaryLowered «G» P) x) :
    primaryLCPair «G» P u v x = inner ℝ (fderiv ℝ (primaryLowered «G» P) x u) v +
      inner ℝ (fderiv ℝ (primaryLowered «G» P) x v) u -
      2*inner ℝ (primaryChristoffel «G» x u v) (primaryLowered «G» P x) := by
  have row (s : X) : (fun y ↦ inner ℝ (fderiv ℝ «G» y s) (P y)) =
      (fun y ↦ inner ℝ (primaryLowered «G» P y) s) := by
    funext y
    exact (real_inner_comm _ _).trans ((fderiv ℝ «G» y).adjoint_inner_left s (P y)).symm
  unfold primaryLCPair
  rw [row v,row u,fderiv_inner_apply ℝ diff (differentiableAt_const v),
    fderiv_inner_apply ℝ diff (differentiableAt_const u)]
  simp

end Euclidean

section Physical
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]

def primaryGaussianEnvelope (S : FixedGaussianSite n M) (im : Bool) : X → Y :=
  GaussianPrimary.positionAmplitude (if im then S.imagProfile else S.realProfile) S.center S.width

theorem primaryGaussianEnvelope_smooth (S : FixedGaussianSite n M) (im : Bool) :
    ContDiff ℝ ∞ (primaryGaussianEnvelope S im) := by
  have offset : ContDiff ℝ ∞ (GaussianPrimary.offset S.center (S.width:ℝ)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have shape : ContDiff ℝ ∞ (if im then S.imagProfile else S.realProfile) := by
    cases im
    · exact S.smoothCutoff.smul S.smoothReal
    · exact S.smoothCutoff.smul S.smoothImag
  exact ((GaussianPrimary.envelope_smooth.smul shape).comp offset).const_smul _

theorem primaryGaussianProjection_metric (S : FixedGaussianSite n M) (F : M → Y)
    (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) (x u v : X) (hx : x ∈ S.chart.target) :
    S.sourceProjection F σ u v x = σ⁻¹ *
      incrementsCoordinateMetricVariation (F ∘ (S.chart.symm : X → M)) S.localReal x u v := by
  let «G» := F ∘ (S.chart.symm : X → M)
  have g : DifferentiableAt ℝ «G» x :=
    (((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn x hx).contDiffAt
      (S.chart.open_target.mem_nhds hx)).differentiableAt (by simp)
  have h := (increments_inducedMetric_hasDerivAt «G» S.localReal x u v g (S.local_smooth.1.differentiable (by simp) x)).deriv
  change incrementsCoordinateMetricVariation «G» S.localReal x u v = _ at h
  rw [h,← (S.sourceProjection_eqOn F σ u v hx)]
  change σ⁻¹*(inner ℝ (weightChartVelocity S.chart F x u) (weightChartVelocity S.chart S.realPosition x v) +
    inner ℝ (weightChartVelocity S.chart S.realPosition x u) (weightChartVelocity S.chart F x v)) = _
  have vr (a : X) : weightChartVelocity S.chart S.realPosition x a = fderiv ℝ S.localReal x a := by
    exact (fderiv_chart_repr_apply _ S.chart S.maximal hx
      (S.real_placement.1.contMDiffAt.mdifferentiableAt (by simp)) a).symm.trans
      (DFunLike.congr_fun (S.real_placement.2.2 x hx).fderiv_eq a)
  have vf (a : X) : weightChartVelocity S.chart F x a = fderiv ℝ «G» x a :=
    (fderiv_chart_repr_apply _ S.chart S.maximal hx (smooth.contMDiffAt.mdifferentiableAt (by simp)) a).symm
  rw [vr u,vr v,vf u,vf v]

/-- Transfer the jet of the combined metric variation on the placed
position. The physical linear strain is divided by the original slope. -/
theorem primaryGaussianProjection_jet_of_variation (S : FixedGaussianSite n M) (F : M → Y)
    (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) (V : X → Y) (u v : X) {m : ℕ} {δ : Pos}
    {Ω Z : Set X} (op : IsOpen Ω) (seen : Z ⊆ Ω) (target : Ω ⊆ S.chart.target)
    (placed : EqOn S.localReal V Ω) {C : ℝ}
    (jet : ForcingJet m δ Ω Z (fun x ↦ incrementsCoordinateMetricVariation
      (F ∘ (S.chart.symm : X → M)) V x u v) C) :
    ForcingJet m δ Ω Z (S.sourceProjection F σ u v) (|σ⁻¹| * C) := by
  apply ForcingJet.congr op seen (ForcingJet.scale op seen σ⁻¹ jet)
  intro x hx
  let «G» := F ∘ (S.chart.symm : X → M)
  have hG : DifferentiableAt ℝ «G» x :=
    (((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn x
      (target hx)).contDiffAt (S.chart.open_target.mem_nhds (target hx))).differentiableAt (by simp)
  have same := placed.eventuallyEq_of_mem (op.mem_nhds hx)
  have hS := S.local_smooth.1.differentiable (by simp) x
  have hV := hS.congr_of_eventuallyEq same.symm
  have h := (increments_inducedMetric_hasDerivAt «G» S.localReal x u v hG hS).deriv
  have h' := (increments_inducedMetric_hasDerivAt «G» V x u v hG hV).deriv
  change incrementsCoordinateMetricVariation «G» S.localReal x u v = _ at h
  change incrementsCoordinateMetricVariation «G» V x u v = _ at h'
  rw [primaryGaussianProjection_metric S F smooth σ x u v (target hx)]
  change σ⁻¹ * incrementsCoordinateMetricVariation «G» S.localReal x u v =
    σ⁻¹ * incrementsCoordinateMetricVariation «G» V x u v
  rw [h, h', same.fderiv_eq]

/-- Normalize the combined source on the observed set. A singleton
observation uses the section and price belonging to that point. -/
theorem normalized_primary_projection_of_variation (S : FixedGaussianSite n M) (F : M → Y)
    (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) (nz : σ ≠ 0) (V : X → Y) (u v : X)
    (steps : ℕ) (buffer : Pos) {m : ℕ} {δ : Pos} {Ω Z : Set X} (op : IsOpen Ω)
    (seen : Z ⊆ Ω) (target : Ω ⊆ S.chart.target) (placed : EqOn S.localReal V Ω)
    {C E₀ : ℝ} (jet : ForcingJet m δ Ω Z (fun x ↦ incrementsCoordinateMetricVariation
      (F ∘ (S.chart.symm : X → M)) V x u v) C) :
    let gain := (S.width : ℝ)^2 * ((S.width : ℝ)/buffer)^steps
    C ≤ |σ| * gain*E₀ →
    let row := gain⁻¹ • S.sourceProjection F σ u v
    S.sourceProjection F σ u v = gain • row ∧ ForcingJet m δ Ω Z row E₀ := by
  intro gain paid row
  have pos : 0 < gain := mul_pos (pow_pos S.width.property _) (pow_pos (div_pos S.width.property buffer.property) _)
  have sourced := primaryGaussianProjection_jet_of_variation S F smooth σ V u v op seen target placed jet
  refine ⟨?_, (ForcingJet.scale op seen gain⁻¹ sourced).increase ?_⟩
  · simp [row, smul_smul, pos.ne']
  · simp only [abs_inv, abs_of_pos pos]
    calc
      gain⁻¹ * (|σ|⁻¹ * C) ≤ gain⁻¹ * (|σ|⁻¹ * (|σ| * gain*E₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by positivity)) (inv_nonneg.mpr pos.le)
      _ = E₀ := by field_simp [pos.ne', (abs_pos.mpr nz).ne'] <;> ring

/-- Glue native singleton prices when the kernel section, the position
representative and its open domain were chosen at the observer. All
sections normalize to the same row of the original placed position. -/
theorem normalized_primary_projection_of_local_variations (S : FixedGaussianSite n M)
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) (nz : σ ≠ 0)
    (u v : X) (steps : ℕ) (buffer δ : Pos) (m : ℕ) (Z : Set X) (E₀ : ℝ)
    (nonneg : 0 ≤ E₀) :
    let gain := (S.width : ℝ)^2 * ((S.width : ℝ)/buffer)^steps
    (∀ x ∈ Z, ∃ O : Set X, ∃ V : X → Y, ∃ C : ℝ,
      IsOpen O ∧ x ∈ O ∧ O ⊆ S.chart.target ∧ EqOn S.localReal V O ∧
      ForcingJet m δ O {x} (fun y ↦ incrementsCoordinateMetricVariation
        (F ∘ (S.chart.symm : X → M)) V y u v) C ∧ C ≤ |σ| * gain*E₀) →
    let row := gain⁻¹ • S.sourceProjection F σ u v
    ∃ Ω : Set X, IsOpen Ω ∧ Z ⊆ Ω ∧ Ω ⊆ S.chart.target ∧
      S.sourceProjection F σ u v = gain • row ∧ ForcingJet m δ Ω Z row E₀ := by
  classical
  intro gain native row
  choose O V C opened here target placed jets paid using fun x : Z ↦ native x x.property
  have localPrice (x : Z) := normalized_primary_projection_of_variation S F smooth σ nz (V x) u v
    steps buffer (opened x) (singleton_subset_iff.mpr (here x)) (target x) (placed x) (jets x) (paid x)
  let Ω := ⋃ x : Z, O x
  have regular : ContDiffOn ℝ ∞ row Ω := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp hy
    exact ((localPrice x).2.smooth.contDiffAt ((opened x).mem_nhds hx)).contDiffWithinAt
  have pos : 0 < gain := mul_pos (pow_pos S.width.property _) (pow_pos (div_pos S.width.property buffer.property) _)
  refine ⟨Ω, isOpen_iUnion opened, fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,here ⟨x,hx⟩⟩,
    iUnion_subset target, by simp [row, smul_smul, pos.ne'], regular, regular.of_le (by simp), nonneg, ?_⟩
  intro i hi x hx
  exact (localPrice ⟨x,hx⟩).2.budget.2.2 i hi x (mem_singleton x)

section CutNode
open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix ComplexOrder
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [FiniteDimensional ℝ H₀]

private theorem fixedMaterial_eq_of_data {«ι» : Type*} [Fintype «ι»]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} (B «D» : FixedGaussianMaterial site)
    (source : B.source = «D».source) (center : B.center = «D».center) (width : B.width = «D».width)
    (frequency : B.frequency = «D».frequency) (cut : B.cutoff = «D».cutoff)
    (cosine : B.cosine = «D».cosine) (sine : B.sine = «D».sine) : B = «D» := by
  cases B
  cases «D»
  dsimp only at source center width frequency cut cosine sine
  subst_vars <;> rfl

/-- Identify the originally supplied node with the forward constructor from
its two actual profiles. Both reconstructed channels then belong to that
same material, with its original chart, width, covector and outer cutoff. -/
theorem fixedMaterial_cut_positions_of_forward_profiles {«ι» : Type*} [Fintype «ι»] {k : ℕ}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} (B : FixedGaussianMaterial site)
    (j : H₀ ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nz : σ ≠ 0) («G» : X → Y)
    (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k)
    (O : Set X) (op : IsOpen O) (shape : PhysicalShapeRowSource σ α «G» frame str O)
    (imm : ∀ x ∈ O, Injective (fderiv ℝ «G» x)) (hf : ContDiffOn ℝ ∞ frame O)
    (hs : ContDiffOn ℝ ∞ str O)
    (normal : ∀ x ∈ O, ∀ v : E k, frame x (str x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ)
    (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H) (positive : (CriticalEmbedding.NewBatch06.phaseImaginaryWeight H).PosDef)
    (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) (χ η : X → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hη : ContDiff ℝ ∞ η) (compactη : HasCompactSupport η) (plateau : ∀ y ∈ tsupport χ, η y = 1)
    (ρ : ℝ) (hρ : ρ ≠ 0) (guard : primaryCutoffBody (fun y ↦ χ (ρ • y)) B.center B.width ⊆ O)
    (outer : B.cutoff = fun y ↦ η (ρ • y)) :
    let AB := finitePrimaryCovectorAmplitudes H symm positive (fun _ ↦ 1) ρ B.width vs
    let v := primaryReconstructedAmplitudes j σ «G» frame str B.frequency
      (fun y ↦ χ (ρ • y) • AB.1 y) (fun y ↦ χ (ρ • y) • AB.2 y) B.center B.width
    B.cosine = (fun y ↦ (v y).1) → B.sine = (fun y ↦ (v y).2) →
    B.spatialSite.localReal = reconstructedPosition j σ «G»
      (physicalCutChannel χ H symm positive B.frequency B.center B.width ρ vs false) frame str ∧
    B.spatialSite.localImag = reconstructedPosition j σ «G»
      (physicalCutChannel χ H symm positive B.frequency B.center B.width ρ vs true) frame str := by
  intro AB v cosine sine
  obtain ⟨«D»,src,ctr,width,freq,cut,re,im,realField,imagField⟩ := exists_finitePrimary_reconstructed_material
    site B.source j σ α nz «G» frame str O op shape imm hf hs normal H symm positive B.frequency vs χ η
    hχ hη compactη plateau ρ hρ B.center B.width guard (outer ▸ B.target) (outer ▸ B.window)
  have same := fixedMaterial_eq_of_data «D» B src ctr width freq (cut.trans outer.symm)
    (re.trans cosine.symm) (im.trans sine.symm)
  rw [same] at realField imagField
  exact ⟨realField,imagField⟩

/-- Both occurrences of the slope in the actual cut price have the same
absolute linear factor. The shape constants can therefore be bought at unit slope. -/
theorem cutSiteMetricFee_slope (J s L «D» len : ℕ) (j : H₀ ≃ₗ[ℝ] SymmetricSquare X)
    (σ : ℝ) (W : X ≃L[ℝ] X) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (z x : X) (v d b : Pos) (ρ C B c cut C₀ P Q A : ℝ) (im : Bool) (u w : X) (number : ℕ) :
    cutSiteMetricFee J s L «D» len j σ W H ξ z x v d b ρ C B c cut C₀ P Q A im u w number =
      |σ| * cutSiteMetricFee J s L «D» len j 1 W H ξ z x v d b ρ C B c cut C₀ P Q A im u w number := by
  unfold cutSiteMetricFee
  simp only [abs_mul,abs_one,mul_one]
  ring

/-- Read the singleton cut-metric theorem on an already specified material
node. The active branch spends its own transported columns and section.
Outside the actual cutoff the same position has zero linear strain. -/
theorem exists_placed_cut_projection_prices {k : ℕ} {κ P : Type*} [Fintype κ] [TopologicalSpace P]
    (S : FixedGaussianSite n M) (F : M → Y) (smoothF : ContMDiff IM IY ∞ F) (σ α : ℝ)
    (nz : σ ≠ 0) (D₀ : NormalMeanChart H₀ k F S.chart σ) (J s L : ℕ)
    (K : Set P) (compactK : IsCompact K) (H : P → Matrix (Fin n) (Fin n) ℂ)
    (ξ : P → StrongDual ℝ X) (hH : ∀ i j, ContinuousOn (fun p ↦ H p i j) K)
    (hξ : ContinuousOn ξ K) (symm : ∀ p ∈ K, (H p).transpose = H p)
    (positive : ∀ p ∈ K, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateau : ∀ y : X, ‖y‖ < 1 → χ y = 1) :
    let «G» := F ∘ (S.chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (E k)
    PhysicalShapeRowSource σ α «G» D₀.frame str D₀.domain →
    (∀ y ∈ D₀.domain, Injective (fderiv ℝ «G» y)) →
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ cut ≥ (0:ℝ),
    ∀ p (hp : p ∈ K), S.center ∈ D₀.domain → ∀ basis : Module.Basis κ ℝ (D₀.row S.center).ker,
    let W := physicalCoframe (H p) (symm p hp) (positive p hp)
    let H' := whitenedHessian (H p)
    let ξ' := (ξ p).comp W.symm.toContinuousLinearMap
    let T := (physicalStressArrays D₀.stress «G» (materialKernelRows D₀ S.center basis) (ξ p)).inCoframe W (nativeRoot (H p))
    ∃ O : Set X, IsOpen O ∧ S.center ∈ O ∧ O ⊆ D₀.domain ∧
    ∀ A ⊆ O, IsCompact A → ∃ C₀ P₀ Q : ℝ, 0 ≤ C₀ ∧ 0 ≤ P₀ ∧ 0 ≤ Q ∧
    ∀ (v b : Pos), (b:ℝ) ≤ 1 → (S.width:ℝ) ≤ b → (v:ℝ) ≤ (S.width:ℝ)^2 →
    ∀ x ∈ D₀.domain, ∀ ρ ∈ Icc (0:ℝ) 1, ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
    ∀ amp : ℝ, 0 ≤ amp →
    let live := ρ • primaryOffset S.center S.width x ∈ tsupport χ
    let Y₀ := primaryNormalized 1 (W S.center) S.width (W x)
    (live → (∀ τ ∈ Icc (0:ℝ) 1, S.center + τ • (x-S.center) ∈ A) ∧ vs.length = s+1 ∧
      CoefficientsVanish (T.operators 1 H' (W S.center)) vs ∧
      PrimaryColumnJets J 1 H' Y₀ b vs (amp*(1+‖Y₀‖)^(3*s+1))) →
    let V := reconstructedPosition D₀.stress σ «G»
      (physicalCutChannel χ (H p) (symm p hp) (positive p hp) (ξ p) S.center S.width ρ vs false) D₀.frame str
    EqOn S.localReal V D₀.domain → ∀ u w : X,
    let fee := cutSiteMetricFee J s L (3*s+1) (s+1) D₀.stress 1 W H' ξ' S.center x v S.width b ρ
      C B c cut C₀ P₀ Q amp false u w (Fintype.card κ)
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ S.chart.target ∧
      ForcingJet J v U {x} (S.sourceProjection F σ u w) (if live then fee else 0) := by
  classical
  intro «G» str shape imm
  obtain ⟨C,hC,c,hc,B,hB,cut,hcut,buy⟩ := exists_material_cut_metric_native_price
    (κ := κ) D₀ J s L (3*s+1) K compactK H ξ hH hξ symm positive χ compactχ smoothχ plateau α nz shape imm
  refine ⟨C,hC,c,hc,B,hB,cut,hcut,?_⟩
  intro p hp hz basis W H' ξ' T
  obtain ⟨O,op,here,inside,room⟩ := buy p hp S.center hz basis
  refine ⟨O,op,here,inside,?_⟩
  intro A sub compactA
  obtain ⟨C₀,P₀,Q,h₀,hP,hQ,read⟩ := room A sub compactA
  refine ⟨C₀,P₀,Q,h₀,hP,hQ,?_⟩
  intro v b b1 db fast x hx ρ hr vs amp hAmp live Y₀ source V placed u w fee
  by_cases hl : live
  · obtain ⟨track,length,cancel,jets⟩ := source hl
    have hxA : x ∈ A := by
      have endpoint := track 1 (by simp)
      rwa [one_smul,show S.center+(x-S.center) = x by abel] at endpoint
    have raw := (read x v S.width b b1 db fast track ρ hr vs length cancel amp hAmp jets false).2 u w
    have metric : ForcingJet J v O {x} (primaryMetricVariation «G» V u w)
        (cutSiteMetricFee J s L (3*s+1) (s+1) D₀.stress σ W H' ξ' S.center x v S.width b ρ
          C B c cut C₀ P₀ Q amp false u w (Fintype.card κ)) := by
      simpa only [V, «G», str, W, H', ξ', physicalCutChannel,cutSiteMetricFee,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,length,mul_assoc] using! raw
    have out := primaryGaussianProjection_jet_of_variation S F smoothF σ V u w op
      (singleton_subset_iff.mpr (sub hxA)) (inside.trans D₀.inside) (placed.mono inside) metric
    refine ⟨O,op,sub hxA,inside.trans D₀.inside,?_⟩
    rw [if_pos hl]
    rw [cutSiteMetricFee_slope J s L (3*s+1) (s+1) D₀.stress σ W H' ξ' S.center x v S.width b ρ
      C B c cut C₀ P₀ Q amp false u w (Fintype.card κ)] at out
    simpa only [abs_inv,← mul_assoc,inv_mul_cancel₀ (abs_pos.mpr nz).ne',one_mul] using out
  · have zero := inactive_cut_metric_jet D₀.stress σ α nz «G» D₀.frame str D₀.domain D₀.openDomain
      shape imm D₀.frameSmooth contDiffOn_const (fun y hy a ↦ D₀.normal y hy a) χ smoothχ
      (H p) (symm p hp) (positive p hp) (ξ p) S.center x hx v S.width ρ vs false u w J hl
    have out := primaryGaussianProjection_jet_of_variation S F smoothF σ V u w D₀.openDomain
      (singleton_subset_iff.mpr hx) D₀.inside placed zero
    exact ⟨D₀.domain,D₀.openDomain,hx,D₀.inside,by simpa only [if_neg hl,mul_zero] using out⟩

/-- Buy one normalized projection price before the coframes and widths
are selected. The tail must be paid at the actual cutoff scale. -/
theorem exists_uniform_divided_cut_price (J s L : ℕ) (j : H₀ ≃ₗ[ℝ] SymmetricSquare X)
    (g C B c cut C₀ P Q A V wCap : ℝ) (hg : 0 < g) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : 0 < c) (hcut : 0 ≤ cut) (h₀ : 0 ≤ C₀) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hV : 1 ≤ V) (number : ℕ) (pair : ℝ≥0)
    (slots : ∀ u w : X, ‖j.symm (symmetricSquareProduct X u w)‖ ≤ (pair:ℝ)*‖u‖*‖w‖) :
    ∃ E₀ : ℝ≥0, ∀ (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
      (positive : (CriticalEmbedding.NewBatch06.phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X),
      (∀ y : X, g*‖y‖^2 ≤ primaryDamping H y) →
      let W := physicalCoframe H symm positive
      let H' := whitenedHessian H
      let ξ' := ξ.comp W.symm.toContinuousLinearMap
      1+‖ξ'‖+2*‖primaryHessian H'‖ ≤ V → ‖W.toContinuousLinearMap‖ ≤ wCap →
      ∀ C₁ ∈ Icc (0:ℝ) C₀, ∀ P₁ ∈ Icc (0:ℝ) P, ∀ Q₁ ∈ Icc (0:ℝ) Q, ∀ A₁ ∈ Icc (0:ℝ) A,
      ∀ z x : X, ∀ v d b : Pos, (d:ℝ) ≤ 1 → (v:ℝ) ≤ (d:ℝ)^2 → ∀ ρ ∈ Icc (0:ℝ) 1,
      ρ^(L+1) ≤ ((d:ℝ)/(b:ℝ))^s → ∀ u w : X,
      cutSiteMetricFee J s L (3*s+1) (s+1) j 1 W H' ξ' z x v d b ρ C B c cut C₁ P₁ Q₁ A₁
        false u w number ≤ ((d:ℝ)^2*((d:ℝ)/(b:ℝ))^s)*((E₀:ℝ)*‖u‖*‖w‖) := by
  obtain ⟨U,hU,buy⟩ := exists_uniform_cutSiteMetricFee_gaussian J s L j 1 g C B c cut C₀ P Q A V wCap
    hg hC hB hc hcut h₀ hP hQ hA hV number
  refine ⟨⟨2*U*(pair:ℝ),by positivity⟩,?_⟩
  intro H symm positive ξ damp W H' ξ' freq coframe C₁ c1 P₁ p1 Q₁ q1 A₁ a1 z x v d b d1 fast ρ hr tail u w
  have fixed := cutSiteMetricFee_mono J s L (3*s+1) (s+1) j 1 W H' ξ' z x v d b ρ C B c cut
    hr.1 hC hB hcut c1.1 p1.1 q1.1 a1.1 c1.2 p1.2 q1.2 a1.2 false u w number
  have gauss := buy H symm positive ξ damp freq coframe z x v d b d1 fast ρ hr false u w
  let p := ((d:ℝ)/(b:ℝ))^s
  have hp : 0 ≤ p := pow_nonneg (div_nonneg d.property.le b.property.le) _
  have decay : Real.exp (-(min (g/2) c)*‖siteOffset d x z‖^2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_min (by positivity) hc.le)) (sq_nonneg _))
  have cube : (d:ℝ)^3 ≤ (d:ℝ)^2 := by
    rw [pow_succ (d:ℝ) 2]
    exact mul_le_of_le_one_right (sq_nonneg _) d1
  have radius : 0 ≤ ρ^(L+1) := pow_nonneg hr.1 _
  have gain : (d:ℝ)^3*(p+ρ^(L+1)) ≤ (d:ℝ)^2*(p+p) :=
    mul_le_mul cube (add_le_add le_rfl tail) (add_nonneg hp radius) (sq_nonneg _)
  apply (fixed.trans gauss).trans
  calc
    _ ≤ U*‖j.symm (symmetricSquareProduct X u w)‖*((d:ℝ)^3*(p+ρ^(L+1))) :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg hU.le (norm_nonneg _))
        (mul_nonneg (pow_nonneg d.property.le _) (add_nonneg hp radius))) decay
    _ ≤ (U*((pair:ℝ)*‖u‖*‖w‖))*((d:ℝ)^2*(p+p)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (slots u w) hU.le) gain
        (mul_nonneg (pow_nonneg d.property.le _) (add_nonneg hp radius)) (by positivity)
    _ = _ := by change _ = (d:ℝ)^2*p*((2*U*(pair:ℝ))*‖u‖*‖w‖); ring

/-- The mixed strain of the outer-cut position minus the reconstruction
of the cut covector. The differentiated cutoff is read on the complementary
Riesz projection of the original tensor at every point of the domain. -/
theorem reconstructed_cutoff_outer_strain {k : ℕ}
    (j : H₀ ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nz : σ ≠ 0) («G» : X → Y)
    (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k) (O : Set X) (op : IsOpen O)
    (phys : PhysicalShapeRowSource σ α «G» frame str O) (imm : ∀ y ∈ O, Injective (fderiv ℝ «G» y))
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ str O)
    (normal : ∀ y ∈ O, ∀ v : E k, frame y (str y v) ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ)
    (θ : X → ℝ) (C : X → X) (hθ : ContDiffOn ℝ ∞ θ O) (hC : ContDiffOn ℝ ∞ C O)
    (x : X) (hx : x ∈ O) (u w : X) :
    let V := reconstructedPosition j σ «G» C frame str
    let T := reconstructedPosition j σ «G» (fun y ↦ θ y • C y) frame str
    let B := physicalMaterialShapeRow j σ «G» frame str x
    let R := metricRowRightInverse (InnerProductSpace.toDual ℝ H₀).toContinuousLinearEquiv B
    let t := j.symm (symmetricSquareProduct X u w)
    incrementsCoordinateMetricVariation «G» (fun y ↦ θ y • V y - T y) x u w =
      (2*σ)*cutoffStress j θ C x (R (B t)) := by
  intro V T B R t
  let A := fderiv ℝ «G» x
  let v := (InnerProductSpace.toDual ℝ (E k)).symm (reconstructedCoefficient j σ «G» C frame str x)
  have ortho := normal x hx v
  rw [ContinuousLinearMap.orthogonal_range] at ortho
  change A.adjoint (frame x (str x v)) = 0 at ortho
  have lower : A.adjoint (V x) = σ • C x := by
    change A.adjoint (freeGramRightInverse A (σ • C x) + frame x (str x v)) = _
    rw [map_add, ortho, add_zero]
    exact (frame_gram_positive_invertible A (imm x hx)).2.2.self_apply_inverse _
  have pair (a : X) : inner ℝ (fderiv ℝ «G» x a) (V x) = σ * inner ℝ (C x) a := by
    calc
      _ = inner ℝ (A.adjoint (V x)) a :=
        (real_inner_comm _ _).trans (A.adjoint_inner_left a (V x)).symm
      _ = _ := by rw [lower, real_inner_smul_left]
  have rev : inner ℝ (V x) (fderiv ℝ «G» x w) = σ * inner ℝ (C x) w :=
    (real_inner_comm _ _).trans (pair w)
  have stress : 2*cutoffStress j θ C x t =
      fderiv ℝ θ x u * inner ℝ (C x) w + inner ℝ (C x) u * fderiv ℝ θ x w := by
    simp only [t, cutoffStress, integerFeedbackStressRead_product, cutoffSymmetricProduct_apply]
    ring
  have hd := (hθ.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have g := (phys.regular x hx).differentiableAt (by simp)
  have vreg := (original_primary_metric_projection j σ α nz «G» C frame str op phys imm hC hf hs normal).1
  have treg := (original_primary_metric_projection j σ α nz «G» (fun y ↦ θ y • C y) frame str
    op phys imm (hθ.smul hC) hf hs normal).1
  have dv : DifferentiableAt ℝ V x := (vreg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have dt : DifferentiableAt ℝ T x := (treg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have cut := cut_primary_metric_variation j σ α nz «G» frame str θ C O op phys imm hθ hC hf hs normal x hx u w
  change incrementsCoordinateMetricVariation «G» T x u w = θ x * incrementsCoordinateMetricVariation «G» V x u w +
    (2*σ)*cutoffStress j θ C x (t - R (B t)) at cut
  have uncut := (increments_inducedMetric_hasDerivAt «G» V x u w g dv).deriv
  have innerCut := (increments_inducedMetric_hasDerivAt «G» T x u w g dt).deriv
  change incrementsCoordinateMetricVariation «G» V x u w = _ at uncut
  change incrementsCoordinateMetricVariation «G» T x u w = _ at innerCut
  rw [innerCut, uncut, map_sub] at cut
  have delta := (increments_inducedMetric_hasDerivAt «G» (fun y ↦ θ y • V y - T y) x u w
    g ((hd.smul dv).sub dt)).deriv
  change incrementsCoordinateMetricVariation «G» (fun y ↦ θ y • V y - T y) x u w = _ at delta
  have dvCut := ((hd.hasFDerivAt.smul dv.hasFDerivAt).sub dt.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ θ y • V y - T y) x = _ at dvCut
  rw [delta, dvCut]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, pair u, rev]
  linear_combination -cut - σ*stress

/-- The annular stress and the kernel projector are bought at the
requested order on the same material buffer. Their mixed-strain price
uses the native width of the original jet. -/
theorem reconstructed_cutoff_outer_strain_jet {k : ℕ} {P : Type*} [TopologicalSpace P]
    (j : H₀ ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nz : σ ≠ 0) («G» : X → Y)
    (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k) (O K : Set X)
    (op : IsOpen O) (ck : IsCompact K) (inside : K ⊆ O) (phys : PhysicalShapeRowSource σ α «G» frame str O)
    (imm : ∀ y ∈ O, Injective (fderiv ℝ «G» y)) (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ str O)
    (normal : ∀ y ∈ O, ∀ v : E k, frame y (str y v) ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ)
    (menu : Set P) (compact : IsCompact menu) (H : P → Matrix (Fin n) (Fin n) ℂ)
    (ξ : P → StrongDual ℝ X) (regH : ∀ i l, ContinuousOn (fun p ↦ H p i l) menu)
    (regξ : ContinuousOn ξ menu) (symm : ∀ p ∈ menu, (H p).transpose = H p)
    (positive : ∀ p ∈ menu, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (bounded : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ)
    (plateau : ∀ y : X, ‖y‖ < 1 → χ y = 1) (J N «D» : ℕ) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ cut ≥ (0:ℝ), ∃ projector ≥ (0:ℝ),
    ∀ p (hp : p ∈ menu) (z x : X), x ∈ K → ∀ (v d b : Pos), (d:ℝ) ≤ 1 → (d:ℝ) ≤ b →
    (v:ℝ) ≤ (d:ℝ)^2 → ∀ ρ ∈ Icc (0:ℝ) 1, ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
    ∀ amp ≥ (0:ℝ), let W := physicalCoframe (H p) (symm p hp) (positive p hp)
    let y₀ := primaryNormalized 1 (W z) d (W x)
    (∀ f ∈ normalizeHistory ((b:ℝ):ℂ) vs, ∀ a, SpatialObserverJet J y₀
      (fun y ↦ MvPolynomial.eval (fun i ↦ (y i:ℂ)) (f a)) (amp*(1+‖y₀‖)^«D»)) →
    ∀ (im : Bool) (u w : X),
    let θ := observationCut χ z d ρ
    let C := covectorChannel im (pulledPrimary (H p) (symm p hp) (positive p hp) (ξ p) z d vs)
    let base := reconstructedPosition j σ «G» C frame str
    let forward := reconstructedPosition j σ «G» (fun y ↦ θ y • C y) frame str
    let t := j.symm (symmetricSquareProduct X u w)
    let tail := whitenedCutStressPrice j W J N «D» vs.length im d ρ B c amp cut (primaryOffset z d x)
    ForcingJet J v O {x} (fun y ↦ incrementsCoordinateMetricVariation «G»
      (fun a ↦ θ a • base a - forward a) y u w)
      (|2*σ| * (‖t‖*tail + (2:ℝ)^J*tail*(‖t‖*projector))) := by
  obtain ⟨c,hc,B,hB,cut,hcut,annulus⟩ :=
    exists_whitened_cut_stress menu compact H ξ regH regξ symm positive j χ bounded smooth plateau J N «D»
  obtain ⟨projector,hP,projected⟩ :=
    compact_primary_projection_price j σ α «G» frame str O K op ck inside phys hf hs normal J
  refine ⟨c,hc,B,hB,cut,hcut,projector,hP,?_⟩
  intro p hp z x hx v d b d1 db fast ρ hr vs amp ha W y₀ columns im u w θ C base forward t tail
  have raw₀ := (annulus p hp z x v d b d1 db fast ρ hr vs amp ha columns).2 im
  have raw : ForcingJet J v O {x} (cutoffStress j θ C) tail :=
    ⟨raw₀.smooth.mono (subset_univ _), raw₀.budget.1.mono (subset_univ _), raw₀.budget.2⟩
  have small : (v:ℝ) ≤ 1 := fast.trans (pow_le_one₀ d.property.le d1)
  have seen := singleton_subset_iff.mpr (inside hx)
  let ev : StrongDual ℝ H₀ →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ t
  have evBound : ‖ev‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun L ↦ (L.le_opNorm t).trans_eq (mul_comm _ _))
  have direct := (ForcingJet.linear op seen ev raw).increase
    (mul_le_mul_of_nonneg_right evBound raw.budget.2.1)
  have kernel := ForcingJet.bilinear op seen (ContinuousLinearMap.id ℝ (StrongDual ℝ H₀))
    ContinuousLinearMap.norm_id_le raw (projected x hx v small t)
  apply ForcingJet.congr op seen (ForcingJet.scale op seen (2*σ) (ForcingJet.sub op seen direct kernel))
  intro y hy
  have hθ : ContDiffOn ℝ ∞ θ O := (observationCut_smooth χ smooth z d ρ).contDiffOn
  have hC : ContDiffOn ℝ ∞ C O := (covectorChannel_smooth im _ (pulledPrimary_smooth (H p) (symm p hp)
    (positive p hp) (ξ p) z d vs)).contDiffOn
  change incrementsCoordinateMetricVariation «G» (fun a ↦ θ a • reconstructedPosition j σ «G» C frame str a -
    reconstructedPosition j σ «G» (fun a ↦ θ a • C a) frame str a) y u w = _
  rw [reconstructed_cutoff_outer_strain j σ α nz «G» frame str O op phys imm hf hs normal θ C hθ hC y hy u w]
  let row := physicalMaterialShapeRow j σ «G» frame str y
  let inv := metricRowRightInverse (InnerProductSpace.toDual ℝ H₀).toContinuousLinearEquiv row
  change (2*σ)*cutoffStress j θ C y (inv (row t)) =
    (2*σ)*(cutoffStress j θ C y t - cutoffStress j θ C y (t - inv (row t)))
  rw [map_sub]
  ring

/-- The cutoff on the frozen position is applied after reconstruction.
Separate the remaining uncut profile error from the explicit normal
correction throughout the observing set, including the outer annulus. -/
theorem frozen_position_remainder_of_cutoff {k : ℕ} (S T : FixedGaussianSite n M)
    (j : H₀ ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ) («G» : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k) (r : ℕ) (ell : Pos)
    (O Z : Set X) (op : IsOpen O) (seen : Z ⊆ O) (hχ : DifferentiableOn ℝ χ O)
    (hC : DifferentiableOn ℝ C O)
    (forward : EqOn T.localReal (reconstructedPosition j σ «G» (fun x ↦ χ x • C x) frame str) O)
    (p t b : ℝ) :
    ForcingJet r ell O Z (fun x ↦ S.localReal x - χ x • reconstructedPosition j σ «G» C frame str x) p →
    ForcingJet r ell O Z (normalSynthesisMap j σ «G» frame str) t →
    ForcingJet r ell O Z (cutoffStress j χ C) b →
    ForcingJet r ell O Z (S.localReal-T.localReal) (p+(2:ℝ)^r*t*b) := by
  intro frozen synthesis annulus
  have correction := transport_apply_jet op seen synthesis annulus
  apply ForcingJet.congr op seen (ForcingJet.sub op seen frozen correction)
  intro x hx
  change S.localReal x-T.localReal x = (S.localReal x-χ x • reconstructedPosition j σ «G» C frame str x)-
    normalSynthesisMap j σ «G» frame str x (cutoffStress j χ C x)
  rw [forward hx,reconstructedPosition_cutoff j σ «G» χ C frame str
    ((hχ x hx).differentiableAt (op.mem_nhds hx)) ((hC x hx).differentiableAt (op.mem_nhds hx)),
    normalSynthesisMap_cutoff]
  abel

end CutNode

section FrozenTaylor

universe uTaylor

/-- In a diagonal derivative, the distinguished direction can be placed last.
The swap uses the real second derivative on the original open coefficient tube. -/
private theorem primaryTaylor_insert (k : ℕ) :
    ∀ {F : Type uTaylor} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {O : Set X},
      IsOpen O → ContDiffOn ℝ ∞ f O → ∀ z ∈ O, ∀ v w : X, ∀ i : Fin (k+1),
      iteratedFDeriv ℝ (k+1) f z (Function.update (fun _ ↦ v) i w) =
        iteratedFDeriv ℝ k (fderiv ℝ f) z (fun _ ↦ v) w := by
  induction k with
  | zero =>
    intro F _ _ f O op reg z hz v w i
    fin_cases i
    simp
  | succ k ih =>
    intro F _ _ f O op reg z hz v w i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [iteratedFDeriv_succ_apply_right]
      simp [Fin.init, Function.update, Fin.castSucc_ne_last] <;> rfl
    · let a : Fin (k+1) → X := Function.update (fun _ ↦ v) i w
      have init : Fin.init (Function.update (fun _ ↦ v) i.castSucc w) = a := by
        funext l
        by_cases h : l = i
        · subst l
          simp [Fin.init,a]
        · simp [Fin.init,a,Function.update,h]
      have last : Function.update (fun _ ↦ v) i.castSucc w (Fin.last (k+1)) = v :=
        by simp [Function.update, (Fin.castSucc_ne_last i).symm]
      have df : ContDiffOn ℝ ∞ (fderiv ℝ f) O := reg.fderiv_of_isOpen op (by simp)
      let J := fderiv ℝ (fderiv ℝ f)
      have ddf : ContDiffOn ℝ ∞ J O := df.fderiv_of_isOpen op (by simp)
      let read (a b : X) : (X →L[ℝ] X →L[ℝ] F) →L[ℝ] F :=
        (ContinuousLinearMap.apply ℝ F b).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] F) a)
      have sym : (read w v ∘ J) =ᶠ[𝓝 z] (read v w ∘ J) := by
        filter_upwards [op.mem_nhds hz] with y hy
        exact ((reg.contDiffAt (op.mem_nhds hy)).isSymmSndFDerivAt (by simp)) w v
      have jets := (sym.iteratedFDeriv ℝ k).eq_of_nhds
      rw [(read w v).iteratedFDeriv_comp_left (ddf.contDiffAt (op.mem_nhds hz)) (by simp),
        (read v w).iteratedFDeriv_comp_left (ddf.contDiffAt (op.mem_nhds hz)) (by simp)] at jets
      rw [iteratedFDeriv_succ_apply_right,init,last,ih op df z hz v w i,
        iteratedFDeriv_succ_apply_right]
      exact DFunLike.congr_fun jets (fun _ ↦ v)

/-- Differentiating the actual frozen polynomial in its increment gives the
lower-order frozen polynomial of the derivative of the same coefficient. -/
theorem primaryTaylor_hasFDerivAt {F : Type uTaylor} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {O : Set X} (op : IsOpen O) (reg : ContDiffOn ℝ ∞ f O)
    {z : X} (hz : z ∈ O) (q : ℕ) (v : X) :
    HasFDerivAt (frechetTaylor f (q+1) z) (frechetTaylor (fderiv ℝ f) q z v) v := by
  classical
  have term (k : ℕ) :
      HasFDerivAt (fun y : X ↦ ((k+1).factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (k+1) f z (fun _ ↦ y))
        ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fderiv ℝ f) z (fun _ ↦ v)) v := by
    let diag : X →L[ℝ] (Fin (k+1) → X) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ X
    let A := iteratedFDeriv ℝ (k+1) f z
    have derivative := ((A.hasFDerivAt (diag v)).comp v diag.hasFDerivAt).const_smul
      ((k+1).factorial : ℝ)⁻¹
    have factor : ((k+1).factorial : ℝ)⁻¹ * ((k+1 : ℕ) : ℝ) = (k.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [show ((k+1 : ℕ) : ℝ) ≠ 0 by positivity,
        show (k.factorial : ℝ) ≠ 0 by positivity]
    have derivEq : (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fderiv ℝ f) z (fun _ ↦ v) =
        ((k+1).factorial : ℝ)⁻¹ • ((A.linearDeriv (diag v)).comp diag) := by
      apply ContinuousLinearMap.ext
      intro w
      change (k.factorial : ℝ)⁻¹ • (iteratedFDeriv ℝ k (fderiv ℝ f) z (fun _ ↦ v)) w =
        ((k+1).factorial : ℝ)⁻¹ • (A.linearDeriv (fun _ ↦ v) (fun _ ↦ w))
      rw [ContinuousMultilinearMap.linearDeriv_apply]
      simp only [A, primaryTaylor_insert k op reg z hz v w, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, factor]
    rw [derivEq]
    exact derivative
  have split (y : X) : frechetTaylor f (q+1) z y =
      (∑ k ∈ Finset.range (q+1), ((k+1).factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (k+1) f z (fun _ ↦ y)) + f z := by
    unfold frechetTaylor
    rw [Finset.sum_range_succ']
    simp
  rw [show frechetTaylor f (q+1) z = _ from funext split]
  exact (HasFDerivAt.fun_sum (u:=Finset.range (q+1)) (fun k _ ↦ term k)).add_const (f z)

/-- The spatial jet of the actual frozen coefficient error on its segment.
After taking j derivatives, q further Taylor orders remain. -/
theorem primaryTaylor_remainder_jet (j : ℕ) :
    ∀ {F : Type uTaylor} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : X → F} {O : Set X}, IsOpen O → ContDiffOn ℝ ∞ f O → ∀ (q : ℕ) (z v : X) (C : ℝ),
      (∀ t ∈ Icc (0:ℝ) 1, z+t • v ∈ O) →
      (∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (q+j+1) f (z+t • v)‖ ≤ C) →
      ‖iteratedFDeriv ℝ j (fun y ↦ f (z+y)-frechetTaylor f (q+j) z y) v‖ ≤
        C*‖v‖^(q+1)/(q.factorial:ℝ) := by
  induction j with
  | zero =>
    intro F _ _ _ f O op reg q z v C track paid
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using
      norm_sub_frechetTaylor_le_of_contDiffAt (u:=f) (n:=q) z v C
        (fun t ht ↦ (reg.contDiffAt (op.mem_nhds (track t ht))).of_le (by simp))
        (fun t ht ↦ by simpa only [Nat.add_zero] using paid t ht)
  | succ j ih =>
    intro F _ _ _ f O op reg q z v C track paid
    have hz : z ∈ O := by simpa using track 0 (by simp)
    have hv : z+v ∈ O := by simpa using track 1 (by simp)
    have hnear : ∀ᶠ y in 𝓝 v, z+y ∈ O :=
      (continuous_const.add continuous_id).continuousAt.eventually (op.mem_nhds hv)
    have gradient : fderiv ℝ (fun y ↦ f (z+y)-frechetTaylor f (q+(j+1)) z y) =ᶠ[𝓝 v]
        (fun y ↦ fderiv ℝ f (z+y)-frechetTaylor (fderiv ℝ f) (q+j) z y) := by
      filter_upwards [hnear] with y hy
      have translate : HasFDerivAt (fun w ↦ f (z+w)) (fderiv ℝ f (z+y)) y := by
        exact (hasFDerivAt_comp_add_left z).2
          ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      exact (translate.sub (primaryTaylor_hasFDerivAt op reg hz (q+j) y)).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (gradient.iteratedFDeriv ℝ j).eq_of_nhds]
    apply ih op (reg.fderiv_of_isOpen op (by simp)) q z v C track
    intro t ht
    rw [norm_iteratedFDeriv_fderiv]
    exact paid t ht

/-- A single preselected (Q+1)-st coefficient price pays every normalized
spatial derivative through Q on the same physical center-to-observer segment. -/
theorem primaryTaylor_scaled_coefficient {F : Type uTaylor} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {O : Set X}
    (op : IsOpen O) (reg : ContDiffOn ℝ ∞ f O) (Q j : ℕ) (hj : j ≤ Q)
    (z Y₀ : X) (d C : ℝ) (hd : 0 ≤ d)
    (track : ∀ t ∈ Icc (0:ℝ) 1, z+t • (d • Y₀) ∈ O)
    (paid : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (Q+1) f (z+t • (d • Y₀))‖ ≤ C) :
    d^j*‖iteratedFDeriv ℝ j (fun y ↦ f (z+y)-frechetTaylor f Q z y) (d • Y₀)‖ ≤
      C*d^(Q+1)*‖Y₀‖^(Q-j+1)/((Q-j).factorial:ℝ) := by
  have sum : Q-j+j = Q := Nat.sub_add_cancel hj
  have jet := primaryTaylor_remainder_jet j op reg (Q-j) z (d • Y₀) C track
    (fun t ht ↦ by rw [sum]; exact paid t ht)
  rw [sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,mul_pow] at jet
  apply (mul_le_mul_of_nonneg_left jet (pow_nonneg hd j)).trans_eq
  have powers : d^j*d^(Q-j+1) = d^(Q+1) := by rw [← pow_add]; congr 1; omega
  rw [← powers]
  ring

open Endpoint.PrimaryGaussianTransport Endpoint.GaussianPrimary SignedPencils.P04 NewBatch06
  Matrix MvPolynomial in
/-- The marked receiver itself pays all of its normalized coefficient jets from one
early price on the original material and receiver compact sets. The monomial index
and the two readings refer to the same normalized physical column. -/
theorem exists_markedReceiverRow_taylor_jet_price
    {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
    (basis : Module.Basis τ ℝ S) (σ : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ)
    («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (K Ω : Set Z) (L O : Set X) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K ⊆ Ω) (lo : L ⊆ O)
    (phys : PhysicalShapeRowSource μ α «G» frame strength O)
    (imm : ∀ x ∈ O, Injective (fderiv ℝ «G» x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x ∈ O, ∀ v : E k, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» Q : ℕ)
    (sf : ∀ f ∈ fs, SmoothColumnOn Ω f) (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p ↦ H p a l) Ω)
    (sξ : ContDiffOn ℝ ∞ ξ Ω) (symm : ∀ p ∈ Ω, (H p).transpose = H p)
    (pos : ∀ p ∈ Ω, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) :
    let rows := fun (u : Fin fs.length × Fin 3) a ↦
      markedReceiverRow basis σ μ «G» frame strength H ξ (fs.get u.1) «D» a u.2
    let cap := n*(«D»+1)
    ∃ C ≥ 0, ∀ p ∈ K, ∀ u a (b : Fin n → Fin (cap+1)) (j : ℕ), j ≤ Q →
      ∀ (z Y₀ : X) (d : ℝ), 0 ≤ d → (∀ t ∈ Icc (0:ℝ) 1, z+t • (d • Y₀) ∈ L) →
      let f := fun x ↦ (rows u a (p,x)).coeff (boundedMomentExponent cap b)
      d^j*‖iteratedFDeriv ℝ j (fun y ↦ f (z+y)-frechetTaylor f Q z y) (d • Y₀)‖ ≤
        C*d^(Q+1)*‖Y₀‖^(Q-j+1)/((Q-j).factorial:ℝ) := by
  classical
  intro rows cap
  let I := (Fin fs.length × Fin 3) × Fin (criticalDim n) × (Fin n → Fin (cap+1))
  let read (i : I) (w : Z × X) := (rows i.1 i.2.1 w).coeff (boundedMomentExponent cap i.2.2)
  have regular (i : I) : ContDiffOn ℝ ∞ (read i) (Ω ×ˢ O) :=
    markedReceiverRow_regular basis σ μ α «G» frame strength H ξ _ «D» Ω O op phys imm hf ht normal
      sH symm pos sξ (sf _ (fs.get_mem i.1.1)) i.2.1 i.1.2 _
  let jet (i : I) (w : Z × X) := iteratedFDeriv ℝ (Q+1) (fun x ↦ read i (w.1,x)) w.2
  have regJet (i : I) : ContDiffOn ℝ ∞ (jet i) (Ω ×ˢ O) :=
    spatial_slice_jet_smoothOn (read i) _ (opΩ.prod op) (regular i) (Q+1)
  obtain ⟨C,nn,paid⟩ := exists_compact_coefficient_jet_price (fun _ : I ↦ K ×ˢ L)
    (fun _ ↦ ck.prod cl) jet
    (fun i w hw ↦ (regJet i).contDiffAt ((opΩ.prod op).mem_nhds ⟨ko hw.1,lo hw.2⟩)) 0 0
  refine ⟨C,nn,?_⟩
  intro p hp u a b j hj z Y₀ d hd track
  let i : I := (u,a,b)
  have sl : ContDiffOn ℝ ∞ (fun x ↦ read i (p,x)) O :=
    (regular i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ko hp,hx⟩)
  apply primaryTaylor_scaled_coefficient op sl Q j hj z Y₀ d C hd (fun t ht ↦ lo (track t ht))
  intro t ht
  simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using
    paid i 0 le_rfl (p,z+t • (d • Y₀)) ⟨hp,track t ht⟩

end FrozenTaylor

section FrozenCarrier

open Endpoint.PrimaryGaussianTransport SignedPencils.P04
open scoped Matrix ComplexOrder

private theorem primaryTaylor_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (v : Pos) (O : Set X) (x : X) (f : X → V) (A : ℝ)
    (reg : ContDiffOn ℝ ∞ f O) (nn : 0 ≤ A)
    (paid : ∀ k ≤ J, (v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖ ≤ A) :
    ForcingJet J v O {x} f A := by
  refine ⟨reg,reg.of_le (by simp),nn,?_⟩
  rintro k hk y (rfl : y = x)
  exact paid k hk

def primaryTaylor_cutMonomial (χ : X → ℝ) (b : Fin n → ℕ) (s : ℝ × X) : ℂ :=
  (χ (s.1 • s.2) : ℂ) * ∏ i, (s.2 i : ℂ)^(b i)

private theorem primaryTaylor_cutMonomial_growth (χ : X → ℝ) (bounded : HasCompactSupport χ)
    (reg : ContDiff ℝ ∞ χ) (b : Fin n → ℕ) :
    Function.HasTemperateGrowth (primaryTaylor_cutMonomial χ b) := by
  classical
  let τ := ContinuousLinearMap.fst ℝ ℝ X
  let y := ContinuousLinearMap.snd ℝ ℝ X
  have cut := Complex.ofRealCLM.hasTemperateGrowth.comp
    ((bounded.hasTemperateGrowth reg).comp (τ.hasTemperateGrowth.smul y.hasTemperateGrowth))
  have coord (i : Fin n) := ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).comp y).hasTemperateGrowth
  have prod (s : Finset (Fin n)) : Function.HasTemperateGrowth
      (fun w : ℝ × X ↦ ∏ i ∈ s, (w.2 i : ℂ)^(b i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (Function.HasTemperateGrowth.const (E := ℝ × X) (1:ℂ))
    | insert i s hi ih => simpa only [Finset.prod_insert hi, Pi.mul_apply, Pi.pow_apply, ContinuousLinearMap.comp_apply, y] using! ((coord i).pow (b i)).mul ih
  exact cut.mul (prod Finset.univ)

/-- On the whole physical chart, the cutoff monomial times the original oscillating
carrier pays any prescribed moment of the offset. The purchase precedes the center,
width, wavelength, cutoff dilation and point of observation. -/
theorem exists_primaryTaylor_cut_carrier_moment {P : Type*} [TopologicalSpace P]
    (K : Set P) (ck : IsCompact K) (H : P → Matrix (Fin n) (Fin n) ℂ)
    (ξ : P → StrongDual ℝ X) (hH : ∀ a l, ContinuousOn (fun p ↦ H p a l) K)
    (hξ : ContinuousOn ξ K) (symm : ∀ p ∈ K, (H p).transpose = H p)
    (positive : ∀ p ∈ K, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (bounded : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (b : Fin n → ℕ) (J N : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ p ∈ K, ∀ (z x : X) (d v : Pos), (d:ℝ) ≤ 1 → (v:ℝ) ≤ (d:ℝ)^2 →
      ∀ ρ ∈ Icc (0:ℝ) 1, ForcingJet J v univ {x}
        (fun u ↦ primaryCarrier (H p) (ξ p) z d u *
          primaryTaylor_cutMonomial χ b (ρ,primaryOffset z d u))
        (A/(1+‖primaryOffset z d x‖)^N) := by
  let T := primaryTaylor_cutMonomial χ b
  have growth := primaryTaylor_cutMonomial_growth χ bounded reg b
  obtain ⟨k,C,hC,pc⟩ := growth.norm_iteratedFDeriv_le_uniform J
  obtain ⟨c,hc,B,hB,carrier⟩ := exists_compact_primaryCarrier_moments K ck H ξ hH hξ symm positive J (k+N)
  refine ⟨(2:ℝ)^J*B*(C*2^k),by positivity,?_⟩
  intro p hp z x d v small fast ρ hρ
  let Y₀ := primaryOffset z d x
  let W := 1+‖Y₀‖
  have one : 1 ≤ W := by dsimp [W]; linarith [norm_nonneg Y₀]
  have wpos : 0 < W := zero_lt_one.trans_le one
  have phase := primaryTaylor_point J v univ x (primaryCarrier (H p) (ξ p) z d) (B/W^(k+N))
    (primaryCarrier_smooth ..).contDiffOn (by positivity) (fun a ha ↦ by
      apply (le_div_iff₀ (pow_pos wpos _)).mpr
      rw [mul_comm]
      exact (carrier p hp z x d v d.property small v.property fast a ha).trans
        (mul_le_of_le_one_right hB.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))))
  let L : X →L[ℝ] X := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  let offset := -(L z)
  have affine (u : X) : offset + L u = primaryOffset z d u := by
    change -((d:ℝ)⁻¹ • z)+(d:ℝ)⁻¹ • u = (d:ℝ)⁻¹ • (u-z)
    rw [smul_sub]; abel
  have slope : (v:ℝ)*‖L‖ ≤ 1 := by
    have vd : (v:ℝ) ≤ d := fast.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr small)])
    calc
      _ ≤ (v:ℝ)*((d:ℝ)⁻¹*1) := mul_le_mul_of_nonneg_left (by
        rw [show ‖L‖ = |(d:ℝ)⁻¹| * ‖ContinuousLinearMap.id ℝ X‖ from norm_smul _ _,
          abs_of_pos (inv_pos.mpr d.property)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_pos.mpr d.property).le) v.property.le
      _ ≤ 1 := by simpa [div_eq_mul_inv] using (div_le_one d.property).2 vd
  have normProd : 1+‖(ρ,Y₀)‖ ≤ 2*W := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hρ.1]
    dsimp [W]
    have h : max ρ ‖Y₀‖ ≤ 1+‖Y₀‖ :=
      max_le (by linarith [hρ.2,norm_nonneg Y₀]) (by linarith)
    linarith [norm_nonneg Y₀]
  let M₀ := C*2^k*W^k
  have mnn : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have regY : ContDiff ℝ ∞ (fun y ↦ T (ρ,y)) := growth.1.comp (contDiff_const.prodMk contDiff_id)
  have native : SpatialObserverJet J (offset+L x) (fun y ↦ T (ρ,y)) M₀ := by
    rw [affine]
    apply primaryTaylor_point J rayUnit univ Y₀ _ _ regY.contDiffOn mnn
    intro a ha
    change 1^a*‖iteratedFDeriv ℝ a (fun y ↦ T (ρ,y)) Y₀‖ ≤ M₀
    rw [one_pow,one_mul]
    calc
      _ ≤ ‖iteratedFDeriv ℝ a T (ρ,Y₀)‖ := primary_section_norm_le T growth.1 ρ Y₀ a
      _ ≤ C*(1+‖(ρ,Y₀)‖)^k := pc a ha _
      _ ≤ C*(2*W)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) normProd _) hC
      _ = M₀ := by rw [mul_pow]; dsimp [M₀]; ring
  have phys := spatial_jet_in_physical_coordinates offset x L v _ _ native
  simp only [affine,max_eq_left slope,one_pow,one_mul] at phys
  have smooth : ContDiff ℝ ∞ (fun u ↦ T (ρ,primaryOffset z d u)) :=
    regY.comp (by unfold primaryOffset; fun_prop)
  have cut := primaryTaylor_point J v univ x _ M₀ smooth.contDiffOn mnn phys
  apply (ForcingJet.bilinear isOpen_univ (subset_univ _) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) phase cut).increase
  change (2:ℝ)^J*(B/W^(k+N))*M₀ ≤ (2:ℝ)^J*B*(C*2^k)/W^N
  apply le_of_eq
  dsimp only [M₀]
  rw [pow_add]
  field_simp [wpos.ne'] <;> ring

private theorem primaryTaylor_cut_term (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (χ : X → ℝ) (bounded : HasCompactSupport χ) (sc : ContDiff ℝ ∞ χ) (b : Fin n → ℕ)
    (J Q : ℕ) (order : J ≤ Q) (z : X) (d v : Pos) (vd : (v:ℝ) ≤ d) (ρ mass : ℝ)
    (hmass : 0 ≤ mass) (massWidth : mass ≤ (d:ℝ)^2) (O Z : Set X) (op : IsOpen O)
    (inside : Z ⊆ O) (f : X → ℂ) (sf : ContDiffOn ℝ ∞ f O) (A C : ℝ)
    (nnA : 0 ≤ A) (nnC : 0 ≤ C)
    (carrier : ∀ x ∈ Z, ForcingJet J v univ {x}
      (fun u ↦ primaryCarrier H ξ z d u * primaryTaylor_cutMonomial χ b (ρ,primaryOffset z d u))
      (A/(1+‖primaryOffset z d x‖)^(Q+1)))
    (coeff : ∀ x ∈ Z, ρ • primaryOffset z d x ∈ tsupport χ → ∀ j ≤ J,
      let Y₀ := primaryOffset z d x
      (d:ℝ)^j*‖iteratedFDeriv ℝ j (fun y ↦ f (z+y)-frechetTaylor f Q z y) ((d:ℝ) • Y₀)‖ ≤
        C*(d:ℝ)^(Q+1)*‖Y₀‖^(Q-j+1)/((Q-j).factorial:ℝ)) :
    ForcingJet J v O Z
      (fun y ↦ mass • ((primaryCarrier H ξ z d y * primaryTaylor_cutMonomial χ b (ρ,primaryOffset z d y)) *
        (f y-frechetTaylor f Q z (y-z)))) ((2:ℝ)^J*A*C*(d:ℝ)^(Q+3)) := by
  let kernel := fun y ↦ primaryCarrier H ξ z d y * primaryTaylor_cutMonomial χ b (ρ,primaryOffset z d y)
  let err := fun y ↦ f y-frechetTaylor f Q z (y-z)
  have poly : ContDiff ℝ ∞ (frechetTaylor f Q z) := by
    unfold frechetTaylor
    apply ContDiff.sum
    intro k _
    exact ((iteratedFDeriv ℝ k f z).contDiff.comp (contDiff_pi.mpr (fun _ ↦ contDiff_id))).const_smul _
  have se : ContDiffOn ℝ ∞ err O := sf.sub (poly.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have sk : ContDiff ℝ ∞ kernel := (primaryCarrier_smooth ..).mul
    ((primaryTaylor_cutMonomial_growth χ bounded sc b).1.comp
      (contDiff_const.prodMk (by unfold primaryOffset; fun_prop)))
  have sm := (sk.contDiffOn.mul se).const_smul mass
  have hd0 : 0 ≤ (d:ℝ) := d.property.le
  refine ⟨sm,sm.of_le (by simp),by positivity,?_⟩
  intro j hj x hx
  let Y₀ := primaryOffset z d x
  by_cases live : ρ • Y₀ ∈ tsupport χ
  · let W := 1+‖Y₀‖
    have one : 1 ≤ W := by dsimp [W]; linarith [norm_nonneg Y₀]
    have pos : 0 < W := zero_lt_one.trans_le one
    have travel : (d:ℝ) • Y₀ = x-z := by simp [Y₀,primaryOffset,smul_smul,d.property.ne']
    have tr : err = fun u ↦ (fun y ↦ f (z+y)-frechetTaylor f Q z y) (-z+u) := by
      funext u
      change f u - frechetTaylor f Q z (u-z) = f (z+(-z+u)) - frechetTaylor f Q z (-z+u)
      rw [show z+(-z+u)=u by abel,show -z+u=u-z by abel]
    have ej := primaryTaylor_point J v O x err (C*(d:ℝ)^(Q+1)*W^(Q+1)) se (by positivity)
      (fun a ha ↦ by
        rw [tr,iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun y : X ↦ f (z+y)-frechetTaylor f Q z y) a (-z) x,show -z+x=x-z by abel,← travel]
        apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le vd a) (norm_nonneg _)).trans
        apply (coeff x hx live a ha).trans
        apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (Q-a))).trans
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg Y₀) (by dsimp [W]; linarith : ‖Y₀‖ ≤ W) _).trans
            (pow_le_pow_right₀ one (by omega))) (by positivity))
    have insideX : ({x}:Set X) ⊆ O := singleton_subset_iff.mpr (inside hx)
    have ker₀ := carrier x hx
    have ker : ForcingJet J v O {x} kernel (A/W^(Q+1)) :=
      ⟨sk.contDiffOn,sk.contDiffOn.of_le (by simp),ker₀.budget.2⟩
    have product := ForcingJet.bilinear op insideX (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) ker ej
    have scaled := ForcingJet.scale op insideX mass product
    apply (scaled.budget.2.2 j hj x (mem_singleton x)).trans
    rw [abs_of_nonneg hmass]
    have cancel : (2:ℝ)^J*(A/W^(Q+1))*(C*(d:ℝ)^(Q+1)*W^(Q+1)) = 2^J*A*C*(d:ℝ)^(Q+1) := by
      field_simp [pos.ne'] <;> ring
    rw [cancel]
    calc
      _ ≤ (d:ℝ)^2*(2^J*A*C*(d:ℝ)^(Q+1)) := mul_le_mul_of_nonneg_right massWidth (by positivity)
      _ = _ := by rw [show Q+3=(Q+1)+2 by omega,pow_add]; ring
  · have dil : Continuous (fun y ↦ ρ • primaryOffset z (d:ℝ) y) := by unfold primaryOffset; fun_prop
    have off : ∀ᶠ y in 𝓝 x, ρ • primaryOffset z (d:ℝ) y ∉ tsupport χ :=
      dil.continuousAt.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds live)
    have zero : (fun y ↦ mass • (kernel y*err y)) =ᶠ[𝓝 x] (0 : X → ℂ) := by
      filter_upwards [off] with y hy
      simp [kernel,primaryTaylor_cutMonomial,image_eq_zero_of_notMem_tsupport hy]
    change (v:ℝ)^j*‖iteratedFDeriv ℝ j (fun y ↦ mass • (kernel y*err y)) x‖ ≤ _
    rw [(zero.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity

open Endpoint.GaussianPrimary NewBatch06 Matrix MvPolynomial in
/-- Compare the installed Taylor mark with the original untruncated receiver in the
physical carrier. The estimate holds on the full footprint, including the cutoff
annulus. Only segments of live observations have to lie in the early compact tube. -/
theorem exists_markedReceiver_cut_position_jet
    {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
    (basis : Module.Basis τ ℝ S) (σ : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ)
    («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (K Ω : Set Z) (L O : Set X) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K ⊆ Ω) (lo : L ⊆ O) (T : NativeMaterialBuffer K Ω)
    (phys : PhysicalShapeRowSource μ α «G» frame strength O) (imm : ∀ x ∈ O, Injective (fderiv ℝ «G» x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x ∈ O, ∀ v : E k, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» Q J steps : ℕ)
    (order : J ≤ Q) (depth : steps+1 ≤ Q)
    (sf : ∀ f ∈ fs, SmoothColumnOn Ω f) (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p ↦ H p a l) Ω)
    (sξ : ContDiffOn ℝ ∞ ξ Ω) (symm : ∀ p ∈ Ω, (H p).transpose = H p)
    (pos : ∀ p ∈ Ω, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (bounded : HasCompactSupport χ) (sc : ContDiff ℝ ∞ χ)
    (z : Z → X) (buf weight : Z → ℝ) :
    let rows := fun (u : Fin fs.length × Fin 3) a ↦
      markedReceiverRow basis σ μ «G» frame strength H ξ (fs.get u.1) «D» a u.2
    let cap := n*(«D»+1)
    let grade := fun u : Fin fs.length × Fin 3 ↦ positiveGrade fs u.1
    let shift := fun u : Fin fs.length × Fin 3 ↦ u.2.val
    ∃ A ≥ (0:ℝ), ∀ p ∈ K, ∀ (d v : Pos), (d:ℝ) ≤ buf p → buf p ≤ 1 → (v:ℝ) ≤ (d:ℝ)^2 →
      ∀ ρ ∈ Icc (0:ℝ) 1, ∀ Z₀ ⊆ O,
      (∀ x ∈ Z₀, ρ • primaryOffset (z p) d x ∈ tsupport χ → ∀ t ∈ Icc (0:ℝ) 1, z p+t • (x-z p) ∈ L) →
      ∀ a : Fin (criticalDim n),
      let h := (d:ℝ)/buf p
      let offset := primaryOffset (z p) d
      let mark := globalNativeTaylorMark Q cap T rows z grade buf weight ξ H (h,p)
      let amp := receiverAmplitude grade shift d h (fun u a x ↦ rows u a (p,x)) a
      let frozen := complexMarkReading mark (nativeSlotGrade (n:=n) cap Q shift)
        (nativeSlotPowers (J:=Fin fs.length × Fin 3) cap Q)
      ForcingJet J v O Z₀ (fun x ↦ (d:ℝ)^2 • (primaryCarrier (H p) (ξ p) (z p) d x *
        (χ (ρ • offset x):ℂ) * (amp (x,offset x)-frozen (offset x) a)))
        (A*((d:ℝ)^4*h^steps)) := by
  classical
  intro rows cap grade shift
  let U := Fin fs.length × Fin 3
  let Bx := Fin n → Fin (cap+1)
  obtain ⟨C,hC,coeff⟩ := exists_markedReceiverRow_taylor_jet_price basis σ μ α «G» frame strength K Ω L O
    ck cl opΩ op ko lo phys imm hf ht normal H ξ fs «D» Q sf sH sξ symm pos
  choose A nnA kernel using fun b : Bx ↦ exists_primaryTaylor_cut_carrier_moment K ck H ξ
    (fun i l ↦ (sH i l).continuousOn.mono ko) (sξ.continuousOn.mono ko)
    (fun p hp ↦ symm p (ko hp)) (fun p hp ↦ pos p (ko hp)) χ bounded sc (fun i ↦ (b i).val) J (Q+1)
  let fee (b : Bx) := (2:ℝ)^J*A b*C
  have fee_nn (b : Bx) : 0 ≤ fee b :=
    mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) J) (nnA b)) hC
  refine ⟨∑ _u : U, ∑ b : Bx, fee b,Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg
    (fun b _ ↦ fee_nn b)),?_⟩
  intro p hp d v db bufOne fast ρ hρ Z₀ inside track a h offset mark amp frozen
  have small := db.trans bufOne
  have bp := d.property.trans_le db
  have ratio : h ∈ Icc (0:ℝ) 1 := ⟨div_nonneg d.property.le bp.le,(div_le_one bp).2 db⟩
  have vd : (v:ℝ) ≤ d := fast.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr small)])
  let f (u : U) (b : Bx) (x : X) := (rows u a (p,x)).coeff (boundedMomentExponent cap b)
  let mass (u : U) := (d:ℝ)^2*(h^grade u*(d:ℝ)^shift u)
  let term (u : U) (b : Bx) (y : X) := mass u •
    ((primaryCarrier (H p) (ξ p) (z p) d y * primaryTaylor_cutMonomial χ (fun i ↦ (b i).val) (ρ,offset y)) *
      (f u b y-frechetTaylor (f u b) Q (z p) (y-z p)))
  have parts (u : U) (b : Bx) : ForcingJet J v O Z₀ (term u b) (fee b*(d:ℝ)^(Q+3)) := by
    have reg := markedReceiverRow_regular basis σ μ α «G» frame strength H ξ (fs.get u.1) «D» Ω O op
      phys imm hf ht normal sH symm pos sξ (sf _ (fs.get_mem u.1)) a u.2 (boundedMomentExponent cap b)
    have sl : ContDiffOn ℝ ∞ (f u b) O :=
      reg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ko hp,hx⟩)
    apply primaryTaylor_cut_term (H p) (ξ p) χ bounded sc _ J Q order (z p) d v vd ρ (mass u)
      (by dsimp [mass]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg ratio.1 _) (pow_nonneg d.property.le _)))
      (mul_le_of_le_one_right (sq_nonneg _) (mul_le_one₀ (pow_le_one₀ ratio.1 ratio.2)
        (pow_nonneg d.property.le _) (pow_le_one₀ d.property.le small))) O Z₀ op inside (f u b) sl
      (A b) C (nnA b) hC (fun x _ ↦ kernel b p hp (z p) x d v small fast ρ hρ)
    intro x hx live j hj
    apply coeff p hp u a b j (hj.trans order) (z p) (offset x) d d.property.le
    intro t ht'
    simpa only [offset,primaryOffset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul] using track x hx live t ht'
  have total := ForcingJet.sum op inside (Finset.univ : Finset U)
    (fun u x ↦ ∑ b : Bx, term u b x) (fun _ ↦ ∑ b : Bx, fee b*(d:ℝ)^(Q+3))
    (fun u _ ↦ ForcingJet.sum op inside Finset.univ (term u) _ (fun b _ ↦ parts u b))
  simp only [← Finset.sum_mul] at total
  have gain : (d:ℝ)^(Q+3) ≤ (d:ℝ)^4*h^steps := by
    have dv : (d:ℝ) ≤ h := (le_div_iff₀ bp).2 (mul_le_of_le_one_right d.property.le bufOne)
    calc
      _ = (d:ℝ)^4*(d:ℝ)^steps*(d:ℝ)^(Q-(steps+1)) := by
        rw [show Q+3=4+steps+(Q-(steps+1)) by omega,pow_add,pow_add]
      _ ≤ (d:ℝ)^4*(d:ℝ)^steps := mul_le_of_le_one_right (mul_nonneg (pow_nonneg d.property.le 4) (pow_nonneg d.property.le steps)) (pow_le_one₀ d.property.le small)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.property.le dv _) (pow_nonneg d.property.le 4)
  apply ForcingJet.congr op inside (total.increase (mul_le_mul_of_nonneg_left gain
    (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun b _ ↦ fee_nn b)))))
  intro x _
  let Y₀ := offset x
  have sizeEq : h*buf p = d := div_mul_cancel₀ _ bp.ne'
  have travel : (d:ℝ) • Y₀ = x-z p := by simp [Y₀,offset,primaryOffset,smul_smul,d.property.ne']
  have forward := (nativeTaylorMark_forward Q cap T rows z grade shift buf weight ξ H p (T.includes hp) h Y₀ a).2.2.2.2.2
  change frozen Y₀ a = _ at forward
  rw [sizeEq] at forward
  change (d:ℝ)^2 • (primaryCarrier (H p) (ξ p) (z p) d x * (χ (ρ • Y₀):ℂ) *
    (amp (x,Y₀) - frozen Y₀ a)) = _
  rw [forward]
  simp only [amp,receiverAmplitude,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have deg : (rows u a (p,x)).totalDegree ≤ cap := rebasePolynomial_degree ..
  rw [eval_physical_box cap _ deg,frozenRead_eq_taylor,travel]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [term,primaryTaylor_cutMonomial,f,mass,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

private theorem primaryTaylor_exp_split (t : ℝ) (w : ℂ) :
    Complex.exp (Complex.I*((t:ℂ)+w)) =
      Complex.exp ((t:ℂ)*Complex.I)*(Real.exp (-w.im):ℂ)*Complex.exp ((w.re:ℂ)*Complex.I) := by
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

private theorem primaryTaylor_rotate (θ r s : ℝ) :
    ((Real.cos θ*r-Real.sin θ*s:ℝ):ℂ)+Complex.I*((Real.sin θ*r+Real.cos θ*s:ℝ):ℂ) =
      Complex.exp ((θ:ℂ)*Complex.I)*((r:ℂ)+Complex.I*(s:ℂ)) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] <;> ring
  all_goals simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re] <;> ring

open Endpoint.GaussianPrimary in
/-- The two positions of a material installed from the actual Taylor menu are the
real and imaginary parts of a single physical carrier with that very mark. Both
the quadratic chirp and the linear phase at wavelength d² occur in the identity. -/
theorem growingPrimary_material_native_pair {«ι» P : Type*} [Fintype «ι»] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {s : ℕ} (A : GrowingPrimaryMenu (Fin s) P n)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (p : P) (z : X) (d ρ : Pos)
    (target : primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) z d ⊆ (site.chart i).target)
    (window : (site.chart i).symm '' primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) z d ⊆ site.window i)
    (coord : A.coordinate = frozenCoordinate) (H : Matrix (Fin n) (Fin n) ℂ)
    (damp : ∀ y, (A.mark p).damping y y = (primaryHessian H y y).im)
    (chirp : ∀ y, (A.mark p).chirp y y = (primaryHessian H y y).re) (x : X) (a : Fin (criticalDim n)) :
    let B := A.material site i p z d ρ target window
    let y := primaryOffset z d x
    (B.nativeReal x a:ℂ)+Complex.I*(B.nativeImag x a:ℂ) =
      (d:ℂ)^2*primaryCarrier H (A.mark p).frequency z d x*(A.cutoff ((ρ:ℝ) • y):ℂ)*
        complexMarkReading (A.mark p) A.grade A.powers y a := by
  intro B y
  let m := A.mark p
  let t := GaussianPrimary.phase m.frequency z x/(d:ℝ)^2
  let w := primaryHessian H y y/2
  let U := m.polynomial frozenCoordinate A.grade A.powers m.realCoeff y
  let V := m.polynomial frozenCoordinate A.grade A.powers m.imagCoeff y
  have phaseEq : primaryCarrier H m.frequency z d x =
      Complex.exp ((t:ℂ)*Complex.I)*(Real.exp (-w.im):ℂ)*Complex.exp ((w.re:ℂ)*Complex.I) := by
    rw [primaryCarrier,primaryPhase_bilinear]
    calc
      _ = Complex.exp (Complex.I*((t:ℂ)+w)) := by dsimp [t,w,GaussianPrimary.phase,y]; push_cast <;> rfl
      _ = _ := primaryTaylor_exp_split t w
  have fields := growingPrimary_material_fields m A.cutoff A.compactCutoff A.smoothCutoff A.coordinate A.grade
    A.powers site i z d ρ target window
  have re (im : Bool) :
      GaussianPrimary.positionAmplitude (if im then B.imagShape else B.realShape) z d x =
        (d:ℝ)^2 • (Real.exp (-w.im) • (A.cutoff ((ρ:ℝ) • y) •
          m.chirped frozenCoordinate A.grade A.powers im y)) := by
    have e := growingPrimaryProfile_eq m A.cutoff A.coordinate A.grade A.powers true im (ρ:ℝ) y
    have wim : w.im = m.damping y y/2 := by rw [damp]; simp [w,div_eq_mul_inv]
    rw [wim,← coord]
    cases im
    · change (d:ℝ)^2 • (GaussianPrimary.envelope y • B.realShape y) = _
      rw [show B.realShape = _ from fields.1]
      exact congrArg (fun u : Y ↦ (d:ℝ)^2 • u) e
    · change (d:ℝ)^2 • (GaussianPrimary.envelope y • B.imagShape y) = _
      rw [show B.imagShape = _ from fields.2]
      exact congrArg (fun u : Y ↦ (d:ℝ)^2 • u) e
  let pack := (GaussianPrimary.positionAmplitude B.realShape z d x a:ℂ)+Complex.I*
    (GaussianPrimary.positionAmplitude B.imagShape z d x a:ℂ)
  have wre : w.re = m.chirp y y/2 := by rw [chirp]; simp [w,div_eq_mul_inv]
  have packed : pack = (d:ℂ)^2*(Real.exp (-w.im):ℂ)*(A.cutoff ((ρ:ℝ) • y):ℂ)*
      (Complex.exp ((w.re:ℂ)*Complex.I)*((U a:ℂ)+Complex.I*(V a:ℂ))) := by
    change (GaussianPrimary.positionAmplitude B.realShape z d x a:ℂ)+Complex.I*
      (GaussianPrimary.positionAmplitude B.imagShape z d x a:ℂ) = _
    rw [show GaussianPrimary.positionAmplitude B.realShape z d x = _ from re false,
      show GaussianPrimary.positionAmplitude B.imagShape z d x = _ from re true,wre,
      ← primaryTaylor_rotate _ (U a) (V a)]
    simp only [PolynomialMark.chirped,Bool.false_eq_true,if_false,if_true,PiLp.smul_apply,
      PiLp.sub_apply,PiLp.add_apply,smul_eq_mul,U,V]
    push_cast
    ring
  change (((Complex.exp ((t:ℂ)*Complex.I)*pack).re):ℂ)+Complex.I*
    (((Complex.exp ((t:ℂ)*Complex.I)*pack).im):ℂ) = _
  rw [mul_comm Complex.I,Complex.re_add_im,packed,phaseEq]
  change _ = _ * ((U a:ℂ)+Complex.I*(V a:ℂ))
  ring

private theorem primaryTaylor_vector_pair (J : ℕ) (v : Pos) (O Z : Set X) (op : IsOpen O)
    (inside : Z ⊆ O) (f g : X → Y) (C : ℝ)
    (slots : ∀ a : Fin (criticalDim n), ForcingJet J v O Z
      (fun x ↦ (f x a:ℂ)+Complex.I*(g x a:ℂ)) C) :
    ∀ im : Bool, ForcingJet J v O Z (if im then g else f) ((criticalDim n:ℝ)*C) := by
  classical
  intro im
  let read : ℂ →L[ℝ] ℝ := if im then Complex.imCLM else Complex.reCLM
  let basis := EuclideanSpace.basisFun (Fin (criticalDim n)) ℝ
  let axis (a : Fin (criticalDim n)) := read.smulRight (basis a)
  have bound (a : Fin (criticalDim n)) : ‖axis a‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖(read w) • basis a‖ ≤ 1*‖w‖
    rw [norm_smul,basis.norm_eq_one,Real.norm_eq_abs,mul_one,one_mul]
    cases im
    · exact Complex.abs_re_le_norm w
    · exact Complex.abs_im_le_norm w
  let field (a : Fin (criticalDim n)) (x : X) := axis a ((f x a:ℂ)+Complex.I*(g x a:ℂ))
  have atAxis (a : Fin (criticalDim n)) : ForcingJet J v O Z (field a) C :=
    (ForcingJet.linear op inside (axis a) (slots a)).increase
      (mul_le_of_le_one_left (slots a).budget.2.1 (bound a))
  have sum := ForcingJet.sum op inside Finset.univ field (fun _ ↦ C) (fun a _ ↦ atAxis a)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  apply ForcingJet.congr op inside sum
  intro x _
  have atSlot (a : Fin (criticalDim n)) : field a x = ((if im then g else f) x a) • basis a := by
    change read ((f x a:ℂ)+Complex.I*(g x a:ℂ)) • basis a = _
    cases im <;> simp [read,Complex.mul_re,Complex.mul_im]
  simp_rw [atSlot]
  exact (basis.sum_repr ((if im then g else f) x)).symm

open NewBatch06 Endpoint.GaussianPrimary Matrix MvPolynomial in
/-- Read the actual native Taylor menu at its original material key. The finite
coefficient table is used at both ends of the comparison. The result is the signed
vector difference needed before adding the cutoff commutator of the forward node. -/
theorem nativeTaylor_material_position_jets
    {Z S τ «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] [Fintype «ι»] {k : ℕ}
    (basis : Module.Basis τ ℝ S) (σ : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» Q : ℕ) {K Ω : Set Z}
    (T : NativeMaterialBuffer K Ω) (z : Z → X) (buf weight : Z → ℝ)
    (p : Z) (hp : p ∈ K) (hs : (H p).transpose = H p) (pd : (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (bp : 0 < buf p) (d ρ : Pos) (vs : List (Fin n → MvPolynomial (Fin n) ℂ))
    (same : fs.map (fun f ↦ f p) = normalizeHistory (buf p:ℂ) vs)
    (degree : ∀ u : Fin vs.length, ∀ i, (vs.get u i).totalDegree ≤ «D»)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (J : ℕ) (v : Pos)
    (O Z₀ : Set X) (op : IsOpen O) (inside : Z₀ ⊆ O) (C : ℝ) :
    let rows := fun (u : Fin fs.length × Fin 3) a ↦
      markedReceiverRow basis σ μ «G» frame strength H ξ (fs.get u.1) «D» a u.2
    let cap := n*(«D»+1)
    let grade := fun u : Fin fs.length × Fin 3 ↦ positiveGrade fs u.1
    let shift := fun u : Fin fs.length × Fin 3 ↦ u.2.val
    let h := (d:ℝ)/buf p
    let key := (h,p)
    let mark := globalNativeTaylorMark Q cap T rows z grade buf weight ξ H
    let exponents := nativeSlotGrade (n:=n) cap Q shift
    let powers := nativeSlotPowers (J:=Fin fs.length × Fin 3) cap Q
    let offset := primaryOffset (z p) d
    let amp := receiverAmplitude grade shift d h (fun u a x ↦ rows u a (p,x))
    ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot (Fin fs.length × Fin 3) n cap Q))) (ℝ × Z) n,
      A.mark = mark → A.coordinate = frozenCoordinate → A.grade = exponents → A.powers = powers →
      ∀ target : primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ site.window i,
      let B := A.material site i key (z p) d ρ target window
      let θ := fun x ↦ A.cutoff ((ρ:ℝ) • offset x)
      let V := fun im ↦ reconstructedPosition σ μ «G»
        (covectorChannel im (pulledPrimary (H p) hs pd (ξ p) (z p) d vs)) frame strength
      (∀ a : Fin (criticalDim n), ForcingJet J v O Z₀
        (fun x ↦ (d:ℝ)^2 • (primaryCarrier (H p) (ξ p) (z p) d x*(θ x:ℂ)*
          (amp a (x,offset x)-complexMarkReading (mark key) exponents powers (offset x) a))) C) →
      ∀ im : Bool, ForcingJet J v O Z₀
        ((if im then B.spatialSite.localImag else B.spatialSite.localReal) - fun x ↦ θ x • V im x)
        ((criticalDim n:ℝ)*C) := by
  intro rows cap grade shift h key mark exponents powers offset amp A markEq coord gradeEq powersEq
    target window B θ V bought
  have atP {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Z → F) :
      T.extend f p = f p := (T.extend_germ f (T.includes hp)).eq_of_nhds
  have freq : (A.mark key).frequency = ξ p := by rw [markEq]; exact atP ξ
  have damp (y : X) : (A.mark key).damping y y = (primaryHessian (H p) y y).im := by
    rw [markEq]
    change T.extend (materialHessianPart H Complex.imCLM) p y y = _
    rw [atP]; rfl
  have chirp (y : X) : (A.mark key).chirp y y = (primaryHessian (H p) y y).re := by
    rw [markEq]
    change T.extend (materialHessianPart H Complex.reCLM) p y y = _
    rw [atP]; rfl
  have forward := material_column_physical_read basis σ μ «G» frame strength H ξ fs vs p hs pd «D»
    (buf p) d bp d.property (z p) same degree
  let Δ (im : Bool) := (if im then B.spatialSite.localImag else B.spatialSite.localReal) - fun x ↦ θ x • V im x
  have pair (a : Fin (criticalDim n)) : ForcingJet J v O Z₀
      (fun x ↦ (Δ false x a:ℂ)+Complex.I*(Δ true x a:ℂ)) C := by
    apply ForcingJet.congr op inside (ForcingJet.neg op inside (bought a))
    intro x _
    have actual := growingPrimary_material_native_pair A site i key (z p) d ρ target window
      coord (H p) damp chirp x a
    rw [freq,markEq,gradeEq,powersEq] at actual
    let phase := primaryCarrier (H p) (ξ p) (z p) d x
    let raw := (d:ℂ)^2*phase*amp a (x,offset x)
    have re : V false x a = raw.re := forward false a x
    have im : V true x a = raw.im := forward true a x
    have both : (V false x a:ℂ)+Complex.I*(V true x a:ℂ) = raw := by
      rw [re,im,mul_comm Complex.I,Complex.re_add_im]
    change ((B.nativeReal x a-θ x*V false x a:ℝ):ℂ)+Complex.I*((B.nativeImag x a-θ x*V true x a:ℝ):ℂ) =
      -((d:ℝ)^2 • (phase*(θ x:ℂ)*(amp a (x,offset x)-complexMarkReading (mark key) exponents powers (offset x) a)))
    change (B.nativeReal x a:ℂ)+Complex.I*(B.nativeImag x a:ℂ) =
      (d:ℂ)^2*phase*(θ x:ℂ)*complexMarkReading (mark key) exponents powers (offset x) a at actual
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
    calc
      _ = ((B.nativeReal x a:ℂ)+Complex.I*(B.nativeImag x a:ℂ))-
          (θ x:ℂ)*((V false x a:ℂ)+Complex.I*(V true x a:ℂ)) := by ring
      _ = _ := by rw [actual,both]; dsimp only [raw]; ring
  intro im
  have vector := primaryTaylor_vector_pair J v O Z₀ op inside (Δ false) (Δ true) C pair im
  cases im <;> exact vector

end FrozenCarrier

private theorem primary_position_error_inner_jet («G» Δ : X → Y) (u v : X) (m : ℕ) (ell δ : Pos)
    (within : (δ:ℝ) ≤ ell) (Ω Z : Set X) (op : IsOpen Ω) (seen : Z ⊆ Ω) (A E₀ : ℝ)
    (reference : ForcingJet m δ Ω Z (fderiv ℝ «G») A)
    (remainder : ForcingJet (m+1) ell Ω Z Δ E₀) :
    ForcingJet m δ Ω Z (fun x ↦ inner ℝ (fderiv ℝ «G» x u) (fderiv ℝ Δ x v)+
      inner ℝ (fderiv ℝ Δ x u) (fderiv ℝ «G» x v))
      ((2:ℝ)^(m+1)*A*(E₀/(ell:ℝ))*‖u‖*‖v‖) := by
  have atWidth : ForcingJet m ell Ω Z (fderiv ℝ Δ) (E₀/(ell:ℝ)) := by
    apply ForcingJet.derivative op remainder.smooth (div_nonneg remainder.budget.2.1 ell.property.le)
    intro k hk x hx
    apply (le_div_iff₀ ell.property).mpr
    calc
      _ = (ell:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) Δ x‖ := by rw [pow_succ]; ring
      _ ≤ E₀ := remainder.budget.2.2 (k+1) (Nat.succ_le_succ hk) x hx
  have velocity : ForcingJet m δ Ω Z (fderiv ℝ Δ) (E₀/(ell:ℝ)) := by
    simpa only [max_eq_left ((div_le_one ell.property).2 within),one_pow,one_mul] using
      atWidth.change_width (v := δ) (U' := Ω) (Z' := Z) (le_refl m) Subset.rfl Subset.rfl
  have evaluate {f : X → X →L[ℝ] Y} {K : ℝ} (jet : ForcingJet m δ Ω Z f K) (w : X) :
      ForcingJet m δ Ω Z (fun x ↦ f x w) (K*‖w‖) := by
    let L : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y w
    have ev : ‖L‖ ≤ ‖w‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun f ↦ (f.le_opNorm w).trans_eq (mul_comm _ _))
    exact (ForcingJet.linear op seen L jet).increase
      ((mul_le_mul_of_nonneg_right ev jet.budget.2.1).trans_eq (mul_comm _ _))
  let I : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have contract : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    exact norm_inner_le_norm y z
  have first := ForcingJet.bilinear op seen I contract (evaluate reference u) (evaluate velocity v)
  have second := ForcingJet.bilinear op seen I contract (evaluate velocity u) (evaluate reference v)
  apply (ForcingJet.add op seen first second).increase (le_of_eq ?_)
  rw [pow_succ (2:ℝ) m]
  ring

/-- Transfer a forward-node projection estimate to the actual frozen node
on its source chart. One more derivative of the position difference is
required because the metric differentiates the position. -/
theorem primary_projection_of_position_remainder (S T : FixedGaussianSite n M)
    (chart : T.chart = S.chart) (F : M → Y) (smoothF : ContMDiff IM IY ∞ F)
    (σ : ℝ) (u v : X) (m : ℕ) (ell δ : Pos) (within : (δ:ℝ) ≤ ell) (Ω Z : Set X) (op : IsOpen Ω)
    (seen : Z ⊆ Ω) (inside : Ω ⊆ S.chart.target) (A E₀ C : ℝ) :
    let «G» := F ∘ (S.chart.symm : X → M)
    ForcingJet m δ Ω Z (fderiv ℝ «G») A →
    ForcingJet (m+1) ell Ω Z (S.localReal-T.localReal) E₀ →
    ForcingJet m δ Ω Z (T.sourceProjection F σ u v) C →
    ForcingJet m δ Ω Z (S.sourceProjection F σ u v)
      (C+|σ⁻¹| * ((2:ℝ)^(m+1)*A*(E₀/(ell:ℝ))*‖u‖*‖v‖)) := by
  intro «G» reference remainder forward
  let Δ := S.localReal-T.localReal
  have error := primary_position_error_inner_jet «G» Δ u v m ell δ within Ω Z op seen A E₀ reference remainder
  apply ForcingJet.congr op seen (ForcingJet.add op seen forward (ForcingJet.scale op seen σ⁻¹ error))
  · intro x hx
    have hG : DifferentiableAt ℝ «G» x :=
      (((smoothF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn x
        (inside hx)).contDiffAt (S.chart.open_target.mem_nhds (inside hx))).differentiableAt (by simp)
    have reading (B : FixedGaussianSite n M) (same : B.chart = S.chart) :
        B.sourceProjection F σ u v x = σ⁻¹*(inner ℝ (fderiv ℝ «G» x u) (fderiv ℝ B.localReal x v)+
          inner ℝ (fderiv ℝ B.localReal x u) (fderiv ℝ «G» x v)) := by
      have source := primaryGaussianProjection_metric B F smoothF σ x u v (by simpa only [same] using inside hx)
      rw [same] at source
      have deriv := (increments_inducedMetric_hasDerivAt «G» B.localReal x u v hG
        (B.local_smooth.1.differentiable (by simp) x)).deriv
      change incrementsCoordinateMetricVariation «G» B.localReal x u v = _ at deriv
      exact source.trans (congrArg (fun a : ℝ ↦ σ⁻¹*a) deriv)
    change S.sourceProjection F σ u v x = T.sourceProjection F σ u v x +
      σ⁻¹*(inner ℝ (fderiv ℝ «G» x u) (fderiv ℝ Δ x v)+inner ℝ (fderiv ℝ Δ x u) (fderiv ℝ «G» x v))
    rw [reading S rfl,reading T chart,show fderiv ℝ Δ x = fderiv ℝ S.localReal x - fderiv ℝ T.localReal x
      from fderiv_sub (S.local_smooth.1.differentiable (by simp) x) (T.local_smooth.1.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
    ring

open PrimaryGaussianTransport in
/-- Project the actual frozen material on the source chart of its elected forward
node. The Taylor error loses one wavelength. The annular correction is already a
mixed variation and enters with exactly its own derivative order and price. -/
theorem nativeTaylor_projection_of_cut_strain {«ι» P J S₀ : Type*} [Fintype «ι»] [Fintype J]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {k : ℕ}
    (menu : GrowingPrimaryMenu J P n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (i : «ι») (key : P) (z : X) (d ρ : Pos)
    (target : primaryCutoffBody (fun y ↦ menu.cutoff ((ρ:ℝ) • y)) z d ⊆ (site.chart i).target)
    (window : (site.chart i).symm '' primaryCutoffBody (fun y ↦ menu.cutoff ((ρ:ℝ) • y)) z d ⊆ site.window i)
    (T : FixedGaussianSite n M) (chart : T.chart = site.chart i) (F : M → Y) (sf : ContMDiff IM IY ∞ F)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ) (C : X → X)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (u w : X) (m : ℕ) (δ : Pos) (fast : (δ:ℝ) ≤ (d:ℝ)^2)
    (O Z : Set X) (op : IsOpen O) (inside : Z ⊆ O) (chartIn : O ⊆ (site.chart i).target)
    (refPrice posPrice annPrice forwardPrice : ℝ) :
    let S := (menu.material site i key z d ρ target window).spatialSite
    let «G» := F ∘ ((site.chart i).symm : X → M)
    let θ := observationCut menu.cutoff z d ρ
    let outer := fun y ↦ θ y • reconstructedPosition j σ «G» C frame strength y
    let cutForward := reconstructedPosition j σ «G» (fun y ↦ θ y • C y) frame strength
    let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    EqOn T.localReal cutForward O →
    ForcingJet m δ O Z (fderiv ℝ «G») refPrice →
    ForcingJet (m+1) ell O Z (S.localReal - outer) posPrice →
    ForcingJet m δ O Z (fun y ↦ incrementsCoordinateMetricVariation «G» (fun x ↦ outer x-cutForward x) y u w) annPrice →
    ForcingJet m δ O Z (T.sourceProjection F σ u w) forwardPrice →
    ForcingJet m δ O Z (S.sourceProjection F σ u w)
      (forwardPrice+|σ⁻¹| * ((2:ℝ)^(m+1)*refPrice*(posPrice/(d:ℝ)^2)*‖u‖*‖w‖+annPrice)) := by
  intro S «G» θ outer cutForward ell elected reference frozen annular forward
  let Δ := S.localReal - outer
  let corr := fun x ↦ outer x-cutForward x
  have err := primary_position_error_inner_jet «G» Δ u w m ell δ fast O Z op inside refPrice posPrice reference frozen
  apply ForcingJet.congr op inside
    (ForcingJet.add op inside forward (ForcingJet.scale op inside σ⁻¹ (ForcingJet.add op inside err annular)))
  intro x hx
  have hg : DifferentiableAt ℝ «G» x :=
    (((sf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn x (chartIn hx)).contDiffAt
      (S.chart.open_target.mem_nhds (chartIn hx))).differentiableAt (by simp)
  have ds := S.local_smooth.1.differentiable (by simp) x
  have dt := T.local_smooth.1.differentiable (by simp) x
  have dd : DifferentiableAt ℝ Δ x := (frozen.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have same : corr =ᶠ[𝓝 x] (S.localReal-T.localReal-Δ) := by
    filter_upwards [op.mem_nhds hx] with y hy
    change outer y-cutForward y = S.localReal y-T.localReal y-(S.localReal y-outer y)
    rw [elected hy]
    abel
  have dc : DifferentiableAt ℝ corr x := ((ds.sub dt).sub dd).congr_of_eventuallyEq same
  have dcRead : fderiv ℝ corr x = fderiv ℝ S.localReal x-fderiv ℝ T.localReal x-fderiv ℝ Δ x := by
    rw [same.fderiv_eq,fderiv_sub (ds.sub dt) dd,fderiv_sub ds dt]
  have variation (V : X → Y) (dv : DifferentiableAt ℝ V x) :
      incrementsCoordinateMetricVariation «G» V x u w =
        inner ℝ (fderiv ℝ «G» x u) (fderiv ℝ V x w) + inner ℝ (fderiv ℝ V x u) (fderiv ℝ «G» x w) :=
    (increments_inducedMetric_hasDerivAt «G» V x u w hg dv).deriv
  have sRead := primaryGaussianProjection_metric S F sf σ x u w (chartIn hx)
  have tRead := primaryGaussianProjection_metric T F sf σ x u w (by simpa only [chart] using chartIn hx)
  rw [chart] at tRead
  change S.sourceProjection F σ u w x = T.sourceProjection F σ u w x + σ⁻¹*
    ((inner ℝ (fderiv ℝ «G» x u) (fderiv ℝ Δ x w) + inner ℝ (fderiv ℝ Δ x u) (fderiv ℝ «G» x w)) +
      incrementsCoordinateMetricVariation «G» corr x u w)
  change S.sourceProjection F σ u w x = σ⁻¹ * incrementsCoordinateMetricVariation «G» S.localReal x u w at sRead
  change T.sourceProjection F σ u w x = σ⁻¹ * incrementsCoordinateMetricVariation «G» T.localReal x u w at tRead
  rw [sRead,tRead,variation S.localReal ds,variation T.localReal dt,variation corr dc,dcRead]
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  ring

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 in
/-- Purchase the cutoff contribution on the material family before selecting a
node. At the node the original transport columns, carrier and kernel projector
supply the annular strain in the full frozen projection estimate. -/
theorem exists_nativeTaylor_projection_from_columns {«ι» P J S₀ : Type*} [Fintype «ι»] [Fintype J]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {k : ℕ}
    (menu : GrowingPrimaryMenu J P n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (α : ℝ) (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k)
    (O K : Set X) (op : IsOpen O) (ck : IsCompact K) (inside : K ⊆ O)
    (chartIn : O ⊆ (site.chart i).target)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (regH : ∀ a l, ContinuousOn (fun p ↦ H p a l) menu.parameters)
    (symm : ∀ p ∈ menu.parameters, (H p).transpose = H p)
    (positive : ∀ p ∈ menu.parameters, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (plateau : ∀ y : X, ‖y‖ < 1 → menu.cutoff y = 1) (m N «D» : ℕ) :
    let «G» := site.reference ∘ ((site.chart i).symm : X → M)
    PhysicalShapeRowSource site.σ α «G» frame str O →
    (∀ x ∈ O, Injective (fderiv ℝ «G» x)) → ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ str O →
    (∀ x ∈ O, ∀ v : E k, frame x (str x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ) →
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ cut ≥ (0:ℝ), ∃ projector ≥ (0:ℝ),
    ∀ p (hp : p ∈ menu.parameters) (z x : X), x ∈ K → ∀ (δ d b ρ : Pos),
      (d:ℝ) ≤ 1 → (d:ℝ) ≤ b → (δ:ℝ) ≤ (d:ℝ)^2 → (ρ:ℝ) ≤ 1 →
      ∀ target : primaryCutoffBody (fun y ↦ menu.cutoff ((ρ:ℝ) • y)) z d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y ↦ menu.cutoff ((ρ:ℝ) • y)) z d ⊆ site.window i,
      ∀ (T : FixedGaussianSite n M), T.chart = site.chart i →
      ∀ (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) (amp : ℝ), 0 ≤ amp →
      let W := physicalCoframe (H p) (symm p hp) (positive p hp)
      let Y₀ := primaryNormalized 1 (W z) d (W x)
      (∀ f ∈ normalizeHistory ((b:ℝ):ℂ) vs, ∀ a, SpatialObserverJet m Y₀
        (fun y ↦ MvPolynomial.eval (fun i ↦ (y i:ℂ)) (f a)) (amp*(1+‖Y₀‖)^«D»)) →
      let ξ := (menu.mark p).frequency
      let C := covectorChannel false (pulledPrimary (H p) (symm p hp) (positive p hp) ξ z d vs)
      let S := (menu.material site i p z d ρ target window).spatialSite
      let θ := observationCut menu.cutoff z d ρ
      let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
      EqOn T.localReal (reconstructedPosition j site.σ «G» (fun y ↦ θ y • C y) frame str) O →
      ∀ (A E₀ P₀ : ℝ) (u w : X),
        ForcingJet m δ O {x} (fderiv ℝ «G») A →
        ForcingJet (m+1) ell O {x} (S.localReal - fun y ↦ θ y • reconstructedPosition j site.σ «G» C frame str y) E₀ →
        (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ T.chart.target ∧
          ForcingJet m δ U {x} (T.sourceProjection site.reference site.σ u w) P₀) →
        let t := j.symm (symmetricSquareProduct X u w)
        let tail := whitenedCutStressPrice j W m N «D» vs.length false d ρ B c amp cut (primaryOffset z d x)
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ S.chart.target ∧
          ForcingJet m δ U {x} (S.sourceProjection site.reference site.σ u w)
            (P₀+|site.σ⁻¹| * ((2:ℝ)^(m+1)*A*(E₀/(d:ℝ)^2)*‖u‖*‖w‖+
              |2*site.σ| * (‖t‖*tail + (2:ℝ)^m*tail*(‖t‖*projector)))) := by
  intro «G» phys imm hf hs normal
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨c,hc,B,hB,cut,hcut,projector,hproj,ann⟩ := reconstructed_cutoff_outer_strain_jet j site.σ α nz «G»
    frame str O K op ck inside phys imm hf hs normal menu.parameters menu.compactParameters H
    (fun p ↦ (menu.mark p).frequency) regH menu.smoothMark.frequency.continuous.continuousOn symm positive
    menu.cutoff menu.compactCutoff menu.smoothCutoff plateau m N «D»
  refine ⟨c,hc,B,hB,cut,hcut,projector,hproj,?_⟩
  intro p hp z x hx δ d b ρ d1 db fast small target window T chart vs amp nn W Y₀ columns
    ξ C S θ ell elected A E₀ P₀ u w reference frozen forward t tail
  have stress := ann p hp z x hx δ d b d1 db fast ρ ⟨ρ.property.le,small⟩ vs amp nn columns false u w
  obtain ⟨U,ou,xu,_,forward⟩ := forward
  have hit : x ∈ O ∩ U := ⟨inside hx,xu⟩
  have inChart : O ∩ U ⊆ (site.chart i).target := inter_subset_left.trans chartIn
  have restrict {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {r : ℕ} {w : Pos} {D₁ D₂ : Set X} {f : X → V} {price : ℝ}
      (sub : D₁ ⊆ D₂) (jet : ForcingJet r w D₂ {x} f price) : ForcingJet r w D₁ {x} f price :=
    ⟨jet.smooth.mono sub,jet.budget.1.mono sub,jet.budget.2⟩
  refine ⟨O ∩ U,op.inter ou,hit,inChart,?_⟩
  exact nativeTaylor_projection_of_cut_strain menu site i p z d ρ target window T chart site.reference site.smooth
    j site.σ C frame str u w m δ fast (O ∩ U) {x} (op.inter ou) (singleton_subset_iff.mpr hit) inChart
    A E₀ _ P₀ (elected.mono inter_subset_left) (restrict inter_subset_left reference)
    (restrict inter_subset_left frozen) (restrict inter_subset_left stress) (restrict inter_subset_right forward)

section ProjectedTaylor

private theorem primaryTaylor_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (f : X → E) (Q : ℕ) (z v : X)
    (reg : ContDiffAt ℝ ∞ f z) :
    L (frechetTaylor f Q z v) = frechetTaylor (L ∘ f) Q z v := by
  unfold frechetTaylor
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,L.iteratedFDeriv_comp_left reg (by simp)]
  rfl

private theorem primaryTaylor_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {z : X} (hnear : f =ᶠ[𝓝 z] g) (Q : ℕ) (v : X) :
    frechetTaylor f Q z v = frechetTaylor g Q z v := by
  unfold frechetTaylor
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(hnear.iteratedFDeriv ℝ k).eq_of_nhds]

private theorem primaryTaylor_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : X → E) (Q : ℕ) (z v : X) (sf : ContDiffAt ℝ ∞ f z) (sg : ContDiffAt ℝ ∞ g z) :
    frechetTaylor (f-g) Q z v = frechetTaylor f Q z v-frechetTaylor g Q z v := by
  unfold frechetTaylor
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedFDeriv_sub_apply (sf.of_le (by simp : (k:ℕ∞ω) ≤ ∞)) (sg.of_le (by simp))]
  simp only [ContinuousMultilinearMap.sub_apply,smul_sub]

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial in
/-- The tangent projection of a frozen marked coefficient uses the final plane
at the actual observation. Its normal component contributes the difference of
two projections of the same reference at the running point and the observation. -/
theorem markedReceiverRow_cross_point_projection
    {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
    (basis : Module.Basis τ ℝ S) (σ : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ)
    («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (Ω : Set Z) (O : Set X) (op : IsOpen O) (phys : PhysicalShapeRowSource μ α «G» frame strength O)
    (imm : ∀ x ∈ O, Injective (fderiv ℝ «G» x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x ∈ O, ∀ v : E k, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (col : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» Q : ℕ)
    (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p ↦ H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p ∈ Ω, (H p).transpose = H p) (pos : ∀ p ∈ Ω, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (sc : SmoothColumnOn Ω col) (p : Z) (hp : p ∈ Ω) (s : Fin 3) (b : Fin n →₀ ℕ)
    (im : Bool) (z x : X) (hz : z ∈ O) (hx : x ∈ O) :
    let read : ℂ →L[ℝ] ℝ := if im then Complex.imCLM else Complex.reCLM
    let coeff := fun a y ↦ (markedReceiverRow basis σ μ «G» frame strength H ξ col «D» a s (p,y)).coeff b
    let f := fun y ↦ (WithLp.toLp 2 (fun a ↦ read (coeff a y)) : Y)
    let ν := primaryNormal «G» f
    let tangent := f-ν
    let P := fun y ↦ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ.starProjection
    let obs := ContinuousLinearMap.id ℝ Y-P x
    (∀ a : Fin (criticalDim n), frechetTaylor f Q z (x-z) a = read (frechetTaylor (coeff a) Q z (x-z))) ∧
      obs (frechetTaylor f Q z (x-z)-f x) =
        obs (frechetTaylor tangent Q z (x-z)-tangent x) +
          frechetTaylor (fun y ↦ (P y-P x) (ν y)) Q z (x-z) := by
  intro read coeff f ν tangent P obs
  have cs (a : Fin (criticalDim n)) : ContDiffOn ℝ ∞ (coeff a) O := by
    have row := markedReceiverRow_regular basis σ μ α «G» frame strength H ξ col «D» Ω O op phys imm hf ht normal
      sH symm pos sξ sc a s b
    exact row.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨hp,hy⟩)
  have sf : ContDiffOn ℝ ∞ f O :=
    (EuclideanSpace.equiv (Fin (criticalDim n)) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun a ↦ read.contDiff.comp_contDiffOn (cs a))
  have g : ContDiffOn ℝ ∞ «G» O := fun y hy ↦ (phys.regular y hy).contDiffWithinAt
  have dg := g.fderiv_of_isOpen op (m:=∞) (by simp)
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  have sr := (freeGramRightInverse_contMDiffOn (fderiv ℝ «G») dg.contMDiffOn imm).contDiffOn
  have sn : ContDiffOn ℝ ∞ ν O :=
    sf.sub (sr.clm_apply ((adj.contDiff.comp_contDiffOn dg).clm_apply sf))
  have fz := sf.contDiffAt (op.mem_nhds hz)
  have nz := sn.contDiffAt (op.mem_nhds hz)
  have fixed (y : X) (hy : y ∈ O) : P y (ν y) = ν y :=
    Submodule.starProjection_eq_self_iff.mpr (primaryNormal_orthogonal «G» f y (imm y hy))
  constructor
  · intro a
    let L : Y →L[ℝ] ℝ := EuclideanSpace.proj a
    exact (primaryTaylor_map L f Q z (x-z) fz).trans
      (primaryTaylor_map read (coeff a) Q z (x-z) ((cs a).contDiffAt (op.mem_nhds hz))).symm
  · have same : obs ∘ ν =ᶠ[𝓝 z] (fun y ↦ (P y-P x) (ν y)) := by
      filter_upwards [op.mem_nhds hz] with y hy
      change ν y - P x (ν y) = P y (ν y)-P x (ν y)
      rw [fixed y hy]
    have cross := (primaryTaylor_map obs ν Q z (x-z) nz).trans (primaryTaylor_germ same Q (x-z))
    have atObs : obs (ν x) = 0 := by change ν x-P x (ν x)=0; rw [fixed x hx,sub_self]
    rw [←cross,show frechetTaylor tangent Q z (x-z) = _ from primaryTaylor_sub f ν Q z (x-z) fz nz]
    change obs (frechetTaylor f Q z (x-z)-f x) =
      obs ((frechetTaylor f Q z (x-z)-frechetTaylor ν Q z (x-z))-(f x-ν x)) + obs (frechetTaylor ν Q z (x-z))
    simp only [map_sub,atObs]
    abel

end ProjectedTaylor

section TerminalNormalTensor

open Installation.NativeTangentialLeakageJets
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.PolarGap
  Installation.PulseStageMetricBudget

local notation "NativeHess" => X →L[ℝ] X →L[ℝ] Y

/-- The full native second form of the installed map, before any terminal
row reader. The translation is exactly the centering shift in the
installed position receipt. The old fitted tensor and its error are
evaluated at the same physical point as the tangential leakage. -/
theorem terminal_divided_native_second_form (Fout F inc : X → Y) (c : X) (s : Pos)
    (L : ℝ) (hL : 0 < L) {O Ω : Set X} (opened : IsOpen O) (openedΩ : IsOpen Ω)
    (points : MapsTo (fun y : X => c+(s:ℝ) • y) O Ω)
    (reg : ContDiffOn ℝ 2 F Ω) (shift : Y)
    (same : EqOn (nativePosition Fout c s)
      (fun y => (nativePosition F c s+inc) y-shift) O)
    (smooth : ContDiffOn ℝ 2 ((L*(s:ℝ))⁻¹ • inc) O) (model : X → NativeHess) :
    let μ := L*(s:ℝ)
    let δ := μ⁻¹ • inc
    let «G» := nativePosition Fout c s
    let N := fun y => (firstJetNormal (fderiv ℝ «G» y)).starProjection
    EqOn (fun y => μ⁻¹ • nativeSecondFormArray «G» y)
      (fun y => postTensor (N y)
          (oldError F L model (c+(s:ℝ) • y) + model (c+(s:ℝ) • y) +
            fderiv ℝ (fderiv ℝ δ) y) + leakage F δ c s L y) O := by
  intro μ δ «G» N y hy
  let P := nativePosition F c s
  let Q := P + μ • δ
  let z := c+(s:ℝ) • y
  have nz : μ ≠ 0 := mul_ne_zero hL.ne' s.property.ne'
  have restore : μ • δ = inc := by
    dsimp only [δ]
    rw [smul_smul,mul_inv_cancel₀ nz,one_smul]
  have hnear : «G» =ᶠ[𝓝 y] fun t => Q t+(-shift) := by
    filter_upwards [opened.mem_nhds hy] with t ht
    simpa only [«G»,Q,P,restore,sub_eq_add_neg] using same ht
  have derivShift : fderiv ℝ (fun t => Q t+(-shift)) = fderiv ℝ Q :=
    funext (fun _ => fderiv_add_const _)
  have first : fderiv ℝ «G» =ᶠ[𝓝 y] fderiv ℝ Q := by
    simpa only [derivShift] using hnear.fderiv (𝕜:=ℝ)
  have affine : ContDiff ℝ 2 (fun t : X => c+(s:ℝ) • t) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have pReg : ContDiffOn ℝ 2 P O :=
    ((reg.comp affine.contDiffOn points).sub (contDiffOn_const (c:=F c))).const_smul ((s:ℝ)⁻¹)
  have firstSum : fderiv ℝ Q =ᶠ[𝓝 y] fderiv ℝ P + μ • fderiv ℝ δ := by
    filter_upwards [opened.mem_nhds hy] with t ht
    have hp := (pReg.contDiffAt (opened.mem_nhds ht)).differentiableAt (by norm_num)
    have hd := (smooth.contDiffAt (opened.mem_nhds ht)).differentiableAt (by norm_num)
    change fderiv ℝ (P+μ • δ) t = fderiv ℝ P t+μ • fderiv ℝ δ t
    rw [fderiv_add hp (hd.const_smul μ),fderiv_const_smul hd]
  have d (f : X → Y) (h : ContDiffOn ℝ 2 f O) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((h.fderiv_of_isOpen opened (m:=1) (by norm_num)).contDiffAt
      (opened.mem_nhds hy)).differentiableAt one_ne_zero
  have second : fderiv ℝ (fderiv ℝ «G») y =
      fderiv ℝ (fderiv ℝ P) y + μ • fderiv ℝ (fderiv ℝ δ) y := by
    rw [first.fderiv_eq,firstSum.fderiv_eq,
      fderiv_add (d P pReg) ((d δ smooth).const_smul μ),fderiv_const_smul (d δ smooth)]
  have cancel : μ⁻¹*(s:ℝ) = L⁻¹ := by
    dsimp only [μ]
    field_simp [hL.ne',s.property.ne']
  let T := LinearMap.range (fderiv ℝ F z).toLinearMap
  have fitted : oldError F L model z + model z = L⁻¹ • nativeSecondFormArray F z :=
    sub_add_cancel _ _
  change μ⁻¹ • nativeSecondFormArray «G» y =
    postTensor (N y) (oldError F L model z + model z + fderiv ℝ (fderiv ℝ δ) y) + leakage F δ c s L y
  rw [fitted]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w

  change μ⁻¹ • (N y) (fderiv ℝ (fderiv ℝ «G») y v w) =
    (N y) (L⁻¹ • Tᗮ.starProjection (fderiv ℝ (fderiv ℝ F) z v w) +
      fderiv ℝ (fderiv ℝ δ) y v w) +
    L⁻¹ • (firstJetNormal (fderiv ℝ Q y)).starProjection
      (T.starProjection (fderiv ℝ (fderiv ℝ F) z v w))
  rw [←first.eq_of_nhds,second]
  change μ⁻¹ • (N y) (fderiv ℝ (fderiv ℝ P) y v w+μ • fderiv ℝ (fderiv ℝ δ) y v w) =
    (N y) (L⁻¹ • Tᗮ.starProjection (fderiv ℝ (fderiv ℝ F) z v w) +
      fderiv ℝ (fderiv ℝ δ) y v w) + L⁻¹ • (N y) (T.starProjection (fderiv ℝ (fderiv ℝ F) z v w))
  have split : Tᗮ.starProjection (fderiv ℝ (fderiv ℝ F) z v w) =
      fderiv ℝ (fderiv ℝ F) z v w - T.starProjection (fderiv ℝ (fderiv ℝ F) z v w) := by
    rw [Submodule.starProjection_orthogonal_val]
  rw [native_hessian_apply F c s y v w (reg.contDiffAt (openedΩ.mem_nhds (points hy))), split]
  dsimp only [z]
  simp only [map_add,map_smul,map_sub,smul_add,smul_sub,smul_smul,cancel,inv_mul_cancel₀ nz,one_smul]
  all_goals abel

private theorem terminal_native_budget_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {O : Set X} (op : IsOpen O) {f g : X → V} {B : ℝ} (eqn : EqOn g f O)
    (h : JetBudget J nativeScale O O f B) : JetBudget J nativeScale O O g B := by
  refine ⟨h.1.congr eqn,h.2.1,?_⟩
  intro j hj y hy
  rw [((eqn.eventuallyEq_of_mem (op.mem_nhds hy)).iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.2.2 j hj y hy

private theorem terminal_pull_tensor {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {J : ℕ} {Ω O : Set X} (c : X) (s r : Pos)
    (sr : (s:ℝ) ≤ r) (points : MapsTo (fun y : X => c+(s:ℝ) • y) O Ω)
    (f : X → E₁) {B : ℝ} (h : JetBudget J r Ω Ω f B) :
    JetBudget J nativeScale O O (fun y => f (c+(s:ℝ) • y)) B := by
  have affine : ContDiff ℝ J (fun y : X => c+(s:ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨h.1.comp affine.contDiffOn points,h.2.1,?_⟩
  intro j hj y hy
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at scale
  simp only [nativeScale,one_pow,one_mul]
  rw [scale,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le sr j) (norm_nonneg _)).trans
    (h.2.2 j hj _ (points hy))

open GlobalEmbedding.Continuation Installation.UniformPolar

private theorem terminal_add_tensor_budget
    {J : ℕ} {O : Set X} (op : IsOpen O)
    {p : X → (Y →L[ℝ] Y)} {e m h l : X → NativeHess}
    {P E₀ M₀ H₀ L₀ : ℝ}
    (hp : JetBudget J nativeScale O O p P)
    (he : JetBudget J nativeScale O O e E₀)
    (hm : JetBudget J nativeScale O O m M₀)
    (hh : JetBudget J nativeScale O O h H₀)
    (hl : JetBudget J nativeScale O O l L₀) :
    JetBudget J nativeScale O O
      (fun x => postTensor (p x) (e x + m x + h x) + l x)
      ((2 : ℝ)^J * P * (E₀ + M₀ + H₀) + L₀) :=
  JetBudget.add op Subset.rfl
    (JetBudget.bilinear op Subset.rfl
      (postTensor (n := n) (N := criticalDim n))
      (norm_postTensor_le (n := n) (N := criticalDim n)) hp
      (JetBudget.add op Subset.rfl (JetBudget.add op Subset.rfl he hm) hh)) hl

set_option maxHeartbeats 1400000 in
/-- The two constants are fixed before the terminal width and slope.
The old fitted tensor and the old pulse residual are read at their paid
physical width. The normalized displacement is the same one used to
buy the tangential leakage, the new projection and the new Hessian. -/
theorem exists_terminal_divided_native_second_form_jets (J : ℕ) (a M : ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K > 0, ∃ P > 0, ∀ (L : ℝ), 0 < L → ∀ (c : X) (s r : Pos), (s:ℝ) ≤ r →
    L*(s:ℝ) ≤ 1 → L*(s:ℝ)*M ≤ a/2 → ∀ (O Ω : Set X), IsOpen O → IsOpen Ω →
    ∀ (Fout F inc : X → Y), ContDiffOn ℝ ∞ F Ω →
    (∀ y ∈ O, c+(s:ℝ) • y ∈ Ω) →
    (∀ y ∈ O, ∀ v, a*‖v‖ ≤ ‖fderiv ℝ F (c+(s:ℝ) • y) v‖) →
    (∀ j ≤ J+1, ∀ y ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F (c+(s:ℝ) • y)‖ ≤ M) →
    ∀ shift : Y, EqOn (nativePosition Fout c s)
      (fun y => (nativePosition F c s+inc) y-shift) O →
    let μ := L*(s:ℝ)
    let δ := μ⁻¹ • inc
    ContDiffOn ℝ ∞ δ O → WeightedJetBound (J+2) nativeScale O δ M →
    ∀ (model : X → NativeHess) (cap fitted : ℝ),
      JetBudget J r Ω Ω (oldError F L model) cap → JetBudget J r Ω Ω model fitted →
      JetBudget J nativeScale O O (fun y => μ⁻¹ • nativeSecondFormArray (nativePosition Fout c s) y)
        (2^J*P*(cap+fitted+M)+K*((s:ℝ)/r)) := by
  obtain ⟨K,hK,leakCost⟩ := exists_physical_leakage_jets (n:=n) (N:=criticalDim n) J a M ha hM
  let U := M+M
  let low := (a/2)^2
  let P := 1+2^J*(2^J*U*slowInverseMajorant low⁻¹ (2^J*U^2) J)*U
  have U₀ : 0 ≤ U := add_nonneg hM hM
  have low₀ : 0 < low := sq_pos_of_pos (half_pos ha)
  have P₀ : 0 < P := by
    have nn := slowInverseMajorant_nonneg (inv_nonneg.mpr low₀.le)
      (show 0 ≤ (2:ℝ)^J*U^2 by positivity) J
    dsimp only [P]
    positivity
  refine ⟨K,hK,P,P₀,?_⟩
  intro L hL c s r sr hμ small O Ω op opΩ Fout F inc reg points floor cols shift same
    μ δ smooth priced model cap fitted errorPrice modelPrice
  let «G» := nativePosition Fout c s
  let Pold := nativePosition F c s
  let A := fun y : X => fderiv ℝ F (c+(s:ℝ) • y)
  let W := fderiv ℝ δ
  let B := A+μ • W
  have μ₀ : 0 < μ := mul_pos hL s.property
  have restore : μ • δ = inc := by dsimp only [δ]; rw [smul_smul,mul_inv_cancel₀ μ₀.ne',one_smul]
  have paid (j) (hj : j ≤ J+2) (y) (hy : y∈O) : ‖iteratedFDeriv ℝ j δ y‖ ≤ M := by
    simpa only [nativeScale,one_pow,one_mul] using priced.2 j hj y hy
  have leak := leakCost L hL c s r sr hμ small O Ω op opΩ F δ reg smooth points floor cols
    ⟨hM,fun j hj y hy => priced.2 j (by omega) y hy⟩
  obtain ⟨rA,_,bA,_⟩ := old_physical_budgets J F c s r sr O Ω opΩ M hM reg points cols
  have rW : ContDiffOn ℝ ∞ W O := smooth.fderiv_of_isOpen op (by simp)
  have bW : JetBudget J nativeScale O O W M := by
    refine ⟨rW.of_le (by simp),hM,?_⟩
    intro j hj y hy
    simpa only [nativeScale,one_pow,one_mul,W,norm_iteratedFDeriv_fderiv] using paid (j+1) (by omega) y hy
  have bB : JetBudget J nativeScale O O B U :=
    (JetBudget.add op Subset.rfl
      (show JetBudget J nativeScale O O A M from ⟨rA.of_le (by simp),bA⟩)
      (JetBudget.const_smul op Subset.rfl μ bW)).le (by
        rw [abs_of_pos μ₀]
        exact add_le_add le_rfl (mul_le_of_le_one_left hM hμ))
  have lower (y) (hy : y∈O) (v : X) : low*‖v‖^2 ≤ ‖B y v‖^2 := by
    have Wbd : ‖W y‖ ≤ M := by
      simpa only [nativeScale, one_pow, one_mul, norm_iteratedFDeriv_zero] using (bW.2.2 0 (Nat.zero_le _) y hy)
    have f := perturbed_frame_lower (A y) (W y) a μ μ₀.le (floor y hy)
      ((mul_le_mul_of_nonneg_left Wbd μ₀.le).trans small) v
    change (a/2)^2*‖v‖^2 ≤ _
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (half_pos ha).le (norm_nonneg _)) f _
  obtain ⟨pReg,pBound⟩ := actual_normal_projection_slow_jets B O op
    (rA.add (rW.const_smul μ)) J 1 low U zero_lt_one low₀ U₀ lower bB.2.2
  have first (y) (hy : y∈O) : fderiv ℝ «G» y = B y := by
    have hnear : «G» =ᶠ[𝓝 y] fun t => (Pold+μ • δ) t + (-shift) := by
      filter_upwards [op.mem_nhds hy] with t ht
      simpa only [«G»,Pold,restore,sub_eq_add_neg] using same ht
    have hf := (reg.contDiffAt (opΩ.mem_nhds (points _ hy))).differentiableAt (by simp)
    have hd := (smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have hp : DifferentiableAt ℝ Pold y :=
      ((hf.comp y ((differentiableAt_id.const_smul (s:ℝ)).const_add c)).sub_const (F c)).const_smul ((s:ℝ)⁻¹)
    rw [hnear.fderiv_eq,fderiv_add_const,fderiv_add hp (hd.const_smul μ),fderiv_const_smul hd,
      nativePosition_fderiv F c s y hf] <;> rfl
  have projection : JetBudget J nativeScale O O (fun y => (firstJetNormal (fderiv ℝ «G» y)).starProjection) P :=
    terminal_native_budget_congr op (fun y hy => congrArg
      (fun T : X →L[ℝ] Y => (firstJetNormal T).starProjection) (first y hy))
      (show JetBudget J nativeScale O O (fun y => (firstJetNormal (B y)).starProjection) P from
        ⟨pReg.of_le (by simp),P₀.le,pBound⟩)
  have hess : JetBudget J nativeScale O O (fderiv ℝ (fderiv ℝ δ)) M := by
    refine ⟨(rW.fderiv_of_isOpen op (m:=∞) (by simp)).of_le (by simp),hM,?_⟩
    intro j hj y hy
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using paid (j+1+1) (by omega) y hy
  apply terminal_native_budget_congr op
    (terminal_divided_native_second_form Fout F inc c s L hL op opΩ
      (fun _ h => points _ h) (reg.of_le (by simp)) shift same
      (smooth.of_le (by simp)) model)
  exact terminal_add_tensor_budget (n := n) op projection
    (terminal_pull_tensor c s r sr (fun _ h => points _ h)
      (oldError F L model) errorPrice)
    (terminal_pull_tensor c s r sr (fun _ h => points _ h) model modelPrice)
    hess leak

end TerminalNormalTensor

section TerminalSlopeTaylor

open Installation.NativeAccelerationJets Installation.DonorGramJets

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {«ι» : Type*} [Fintype «ι»]

/-- The installed reference receipt controls the difference of its actual
differential at two points of one observed segment. Its positive jets use
the same terminal slope as the zeroth-order difference. -/
theorem terminal_slope_reference_difference_jets (A : BufferedScalarAtlas «ι» n M)
    (center : «ι» → X) (s : Pos) (F : M → Y) (i : «ι») (μ price : ℝ) (hp : 0 ≤ μ*price)
    (Q : ℕ) (paid : TerminalReferenceSlopeJets A center s F μ (Q+1) price)
    (z x : X) {O : Set X} (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ (nativeReferenceMap A center s F i) O)
    (inside : segment ℝ z x ⊆ O) (seen : segment ℝ z x ⊆ A.observationSet center s i) :
    let «G» := nativeReferenceMap A center s F i
    JetBudget (Q+1) nativeScale O (segment ℝ z x)
      (fun y => fderiv ℝ «G» x-fderiv ℝ «G» y) ((μ*price)*max 1 ‖x-z‖) := by
  intro «G»
  let «D» := fderiv ℝ «G»
  have reg : ContDiffOn ℝ ∞ «D» O := smooth.fderiv_of_isOpen op (by simp)
  have ball : segment ℝ z x ⊆ Metric.closedBall x ‖x-z‖ := by
    apply (convex_closedBall x _).segment_subset
    · rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
    · simp
  have normD (y) (hy : y ∈ segment ℝ z x) : ‖fderiv ℝ «D» y‖ ≤ μ*price := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 «D» y‖ := (norm_iteratedFDeriv_one «D»).symm
      _ = ‖iteratedFDeriv ℝ (1+1) «G» y‖ := norm_iteratedFDeriv_fderiv
      _ ≤ μ*price := paid i y (seen hy) 1 le_rfl (by omega)
  have scale : 0 ≤ max (1:ℝ) ‖x-z‖ := zero_le_one.trans (le_max_left _ _)
  refine ⟨(contDiffOn_const.sub reg).of_le (by simp),mul_nonneg hp scale,?_⟩
  intro j hj y hy
  simp only [nativeScale,one_pow,one_mul]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have bound := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (reg.contDiffAt (op.mem_nhds (inside hw))).differentiableAt (by simp))
      normD hy (right_mem_segment ℝ z x)
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ hp
    have hball := ball hy
    rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev y x] at hball
    exact hball.trans (le_max_right _ _)
  | succ j =>
    have h := (reg.contDiffAt (op.mem_nhds (inside hy))).of_le (by simp : ((j+1:ℕ):ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ (j+1) ((fun _ : X ↦ «D» x) - «D») y‖ ≤ _
    rw [iteratedFDeriv_sub_apply (contDiffAt_const (c := «D» x)) h,
      iteratedFDeriv_const_of_ne (by omega : j+1≠0) («D» x),
      Pi.zero_apply,zero_sub,norm_neg,norm_iteratedFDeriv_fderiv]
    exact (paid i y (seen hy) (j+1) (by omega) hj).trans
      (le_mul_of_one_le_right hp (le_max_left _ _))

/-- At the receiving point, lowering the frozen normal Taylor remainder
by the actual differential leaves the terminal slope in every spatial
derivative of that frozen read. The coefficient and its normal projection
are the original ones along the entire center-to-observer segment. -/
theorem terminal_slope_normal_taylor_read (A : BufferedScalarAtlas «ι» n M)
    (center : «ι» → X) (s : Pos) (F : M → Y) (i : «ι») (μ price : ℝ) (hp : 0 ≤ μ*price)
    (Q : ℕ) (paid : TerminalReferenceSlopeJets A center s F μ (Q+1) price)
    (z V : X) (d : ℝ) (hd : 0 ≤ d) (f : X → Y) {O : Set X} (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ (nativeReferenceMap A center s F i) O) (sf : ContDiffOn ℝ ∞ f O)
    (imm : ∀ y ∈ O, Injective (fderiv ℝ (nativeReferenceMap A center s F i) y))
    (W : ℝ) :
    let «G» := nativeReferenceMap A center s F i
    let ν := primaryNormal «G» f
    let x := z+d • V
    let seg := segment ℝ z x
    seg ⊆ O → seg ⊆ A.observationSet center s i →
    WeightedJetBound (Q+1) nativeScale seg ν W →
    ∀ j ≤ Q, d^j*‖iteratedFDeriv ℝ j
      (fun v => (fderiv ℝ «G» x).adjoint (ν (z+v)-frechetTaylor ν Q z v)) (d • V)‖ ≤
      (2^(Q+1)*((μ*price)*max 1 ‖x-z‖)*W)*d^(Q+1)*‖V‖^(Q-j+1)/((Q-j).factorial:ℝ) := by
  intro «G» ν x seg inside seen norms j hj
  let «D» := fderiv ℝ «G»
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  let L := adj.toContinuousLinearEquiv.toContinuousLinearMap
  have Lnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun T => by change ‖adj T‖ ≤ 1*‖T‖; rw [adj.norm_map,one_mul])
  have dg : ContDiffOn ℝ ∞ «D» O := smooth.fderiv_of_isOpen op (by simp)
  have right := (freeGramRightInverse_contMDiffOn «D» dg.contMDiffOn imm).contDiffOn
  have normalReg : ContDiffOn ℝ ∞ ν O :=
    sf.sub (right.clm_apply ((adj.contDiff.comp_contDiffOn dg).clm_apply sf))
  have diff := terminal_slope_reference_difference_jets A center s F i μ price hp Q paid z x op smooth inside seen
  let test := fun y => («D» x).adjoint (ν y)
  have eqn : EqOn test (fun y => L («D» x-«D» y) (ν y)) O := by
    intro y hy
    have orth := primaryNormal_orthogonal «G» f y (imm y hy)
    rw [ContinuousLinearMap.orthogonal_range] at orth
    have zero : («D» y).adjoint (ν y) = 0 := orth
    change («D» x).adjoint (ν y) = adj («D» x-«D» y) (ν y)
    rw [map_sub,ContinuousLinearMap.sub_apply]
    change («D» x).adjoint (ν y) = («D» x).adjoint (ν y)-(«D» y).adjoint (ν y)
    rw [zero,sub_zero]
  have tReg : ContDiffOn ℝ ∞ test O := («D» x).adjoint.contDiff.comp_contDiffOn normalReg
  have budget := JetBudget.bilinear op inside L Lnorm diff
    (show JetBudget (Q+1) nativeScale O seg ν W from ⟨normalReg.of_le (by simp),norms⟩)
  have track (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z+t • (d • V) ∈ seg := by
    refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel 1 t,?_⟩
    change (1-t) • z+t • (z+d • V) = _
    rw [sub_smul,one_smul,smul_add]
    abel
  have cost := primaryTaylor_scaled_coefficient op tReg Q j hj z V d
    (2^(Q+1)*((μ*price)*max 1 ‖x-z‖)*W) hd (fun t ht => inside (track t ht)) (by
      intro t ht
      rw [((eqn.eventuallyEq_of_mem (op.mem_nhds (inside (track t ht)))).iteratedFDeriv ℝ (Q+1)).eq_of_nhds]
      simpa only [nativeScale,one_pow,one_mul] using budget.2.2 (Q+1) le_rfl _ (track t ht))
  have zIn : z ∈ O := inside (left_mem_segment ℝ z x)
  have term (v : X) := primaryTaylor_map («D» x).adjoint ν Q z v
    (normalReg.contDiffAt (op.mem_nhds zIn))
  have same : (fun v => («D» x).adjoint (ν (z+v)-frechetTaylor ν Q z v)) =
      (fun v => test (z+v)-frechetTaylor test Q z v) := by
    funext v
    rw [map_sub,term v] <;> rfl
  rw [show (fun v => (fderiv ℝ «G» x).adjoint (ν (z+v)-frechetTaylor ν Q z v)) = _ from same]
  exact cost

/-- The lowering differential now moves with the observer. The correction
to the fixed-observer read is a product of the same paid differential
difference and the original normal Taylor remainder. -/
theorem terminal_slope_moving_normal_taylor_jets (A : BufferedScalarAtlas «ι» n M)
    (center : «ι» → X) (s : Pos) (F : M → Y) (i : «ι») (μ price : ℝ) (hp : 0 ≤ μ*price)
    (Q : ℕ) (paid : TerminalReferenceSlopeJets A center s F μ (Q+1) price)
    (z V : X) (d : Pos) (hd : (d:ℝ) ≤ 1) (f : X → Y) {O : Set X} (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ (nativeReferenceMap A center s F i) O) (sf : ContDiffOn ℝ ∞ f O)
    (imm : ∀ y ∈ O, Injective (fderiv ℝ (nativeReferenceMap A center s F i) y)) (W : ℝ) :
    let «G» := nativeReferenceMap A center s F i
    let ν := primaryNormal «G» f
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let U := (fun w : X => z+w) ⁻¹' O
    let C := (μ*price)*max 1 ‖x-z‖
    let R := (d:ℝ)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    seg ⊆ O → seg ⊆ A.observationSet center s i →
    WeightedJetBound (Q+1) nativeScale seg ν W →
    ForcingJet Q d U {(d:ℝ) • V}
      (fun w => (fderiv ℝ «G» (z+w)).adjoint (ν (z+w)-frechetTaylor ν Q z w))
      ((2^(Q+1)*C*W)*R + 2^Q*C*(W*R)) := by
  intro «G» ν x seg U C R inside seen norms
  let «D» := fderiv ℝ «G»
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  let L := adj.toContinuousLinearEquiv.toContinuousLinearMap
  let err := fun w : X => ν (z+w)-frechetTaylor ν Q z w
  let diff := fun w : X => «D» x-«D» (z+w)
  have W₀ := norms.1
  have C₀ : 0 ≤ C := mul_nonneg hp (le_trans zero_le_one (le_max_left _ _))
  have R₀ : 0 ≤ R := mul_nonneg (pow_nonneg d.property.le _) (pow_nonneg (zero_le_one.trans (le_max_left 1 ‖V‖)) _)
  have dg : ContDiffOn ℝ ∞ «D» O := smooth.fderiv_of_isOpen op (by simp)
  have right := (freeGramRightInverse_contMDiffOn «D» dg.contMDiffOn imm).contDiffOn
  have normalReg : ContDiffOn ℝ ∞ ν O :=
    sf.sub (right.clm_apply ((adj.contDiff.comp_contDiffOn dg).clm_apply sf))
  have translate : ContDiff ℝ ∞ (fun w : X => z+w) := contDiff_const.add contDiff_id
  have mapped : MapsTo (fun w : X => z+w) U O := fun _ h => h
  have openU : IsOpen U := op.preimage translate.continuous
  have singleton : ({(d:ℝ) • V} : Set X) ⊆ U := singleton_subset_iff.mpr
    (show x ∈ O from inside (right_mem_segment ℝ z x))
  have poly : ContDiff ℝ ∞ (frechetTaylor ν Q z) := by
    unfold frechetTaylor
    apply ContDiff.sum
    intro k _
    exact ((iteratedFDeriv ℝ k ν z).contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))).const_smul _
  have eReg : ContDiffOn ℝ ∞ err U := (normalReg.comp translate.contDiffOn mapped).sub poly.contDiffOn
  have track (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z+t • ((d:ℝ) • V) ∈ seg := by
    refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel 1 t,?_⟩
    change (1-t) • z+t • (z+(d:ℝ) • V) = _
    rw [sub_smul,one_smul,smul_add]
    abel
  have relax (B : ℝ) (hB : 0 ≤ B) (k : ℕ) (hk : k ≤ Q) :
      B*(d:ℝ)^(Q+1)*‖V‖^(Q-k+1)/((Q-k).factorial:ℝ) ≤ B*R := by
    apply (div_le_self (mul_nonneg (mul_nonneg hB (pow_nonneg d.property.le _)) (pow_nonneg (norm_nonneg V) _)) (by exact_mod_cast Nat.factorial_pos (Q-k))).trans
    change B*(d:ℝ)^(Q+1)*‖V‖^(Q-k+1) ≤ B*((d:ℝ)^(Q+1)*(max 1 ‖V‖)^(Q+1))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖V‖) (by omega))) (mul_nonneg hB (pow_nonneg d.property.le _))
  have er := primaryTaylor_point Q d U ((d:ℝ) • V) err (W*R) eReg (mul_nonneg W₀ R₀) (by
    intro k hk
    have bound := primaryTaylor_scaled_coefficient op normalReg Q k hk z V (d:ℝ) W d.property.le
      (fun t ht => inside (track t ht)) (fun t ht => by
        simpa only [nativeScale,one_pow,one_mul] using norms.2 (Q+1) le_rfl _ (track t ht))
    exact bound.trans (relax W W₀ k hk))
  have anchor := primaryTaylor_point Q d U ((d:ℝ) • V) (fun w => («D» x).adjoint (err w))
    ((2^(Q+1)*C*W)*R) ((«D» x).adjoint.contDiff.comp_contDiffOn eReg) (by positivity) (by
      intro k hk
      have bound := terminal_slope_normal_taylor_read A center s F i μ price hp Q paid z V (d:ℝ)
        d.property.le f op smooth sf imm W inside seen norms k hk
      exact bound.trans (relax _ (by positivity) k hk))
  have diffReg : ContDiffOn ℝ ∞ diff U := contDiffOn_const.sub (dg.comp translate.contDiffOn mapped)
  have delta := terminal_slope_reference_difference_jets A center s F i μ price hp Q paid z x op smooth inside seen
  have variation := primaryTaylor_point Q d U ((d:ℝ) • V) diff C diffReg C₀ (by
    intro k hk
    have shift : diff = fun w => (fun t => «D» x-«D» t) (z+w) := rfl
    rw [shift,iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun t : X ↦ «D» x - «D» t) k z ((d:ℝ) • V)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ d.property.le hd)).trans
    simpa only [nativeScale,one_pow,one_mul] using
      delta.2.2 k (by omega) x (right_mem_segment ℝ z x))
  have Lnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun T => by change ‖adj T‖ ≤ 1*‖T‖; rw [adj.norm_map,one_mul])
  have product := ForcingJet.bilinear openU singleton L Lnorm variation er
  apply ForcingJet.congr openU singleton (ForcingJet.sub openU singleton anchor product)
  intro w _
  change («D» (z+w)).adjoint (err w) = («D» x).adjoint (err w)-adj («D» x-«D» (z+w)) (err w)
  rw [show adj («D» x - «D» (z+w)) = adj («D» x) - adj («D» (z+w)) from adj.map_sub _ _,
    ContinuousLinearMap.sub_apply]
  change («D» (z+w)).adjoint (err w) = («D» x).adjoint (err w)-((«D» x).adjoint (err w)-(«D» (z+w)).adjoint (err w))
  abel

end TerminalSlopeTaylor

section MarkedReceiverSplit

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial

private def marked_rebase_linear («D» : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun := rebasePolynomial «D» H
  map_add' u v := by
    simp only [rebasePolynomial,MvPolynomial.coeff_add,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' r f := rebasePolynomial_scale «D» H r f

private def marked_stress_read {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) («G» : X → Y)
    (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (col : Fin n → MvPolynomial (Fin n) ℂ) (x : X) (s : Fin 3) :
    S →ₗ[ℝ] MvPolynomial (Fin n) ℂ where
  toFun v :=
    let T := physicalStressArrays j «G» (fun _ (_ : Unit) => v) ξ
    let T₀ := physicalStressArrays j (fun _ : X => (0:Y)) (fun _ (_ : Unit) => v) ξ
    ![MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (T₀.carrier 0 () i)*col i,
      ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => T₀.direction t 0) l () i)*
        envelopeRow 1 (whitenedHessian H) l (col i),
      ∑ i, MvPolynomial.C (T.connection x () i)*col i] s
  map_add' u v := by
    fin_cases s <;> simp [receiverPolynomial,physicalStressArrays,physicalKernelSymbol,
      contractionKernelCovectorEval_apply,inner_add_right,map_add,Complex.ofReal_add,physicalConnectionMatrix,directionChange,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' r v := by
    have push (a : ℝ) (w : MvPolynomial (Fin n) ℂ) : a • w = C (a : ℂ)*w := by
      rw [← IsScalarTower.algebraMap_smul ℂ a w,smul_eq_C_mul] <;> rfl
    fin_cases s <;> simp [contractionKernelCovectorEval_apply,real_inner_smul_right,receiverPolynomial,physicalStressArrays,physicalKernelSymbol,
      physicalConnectionMatrix,directionChange,map_smul,smul_eq_mul,Complex.ofReal_mul,
      push,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

/-- A single real or imaginary coefficient of the actual marked receiver
has one normal Riesz lift and one tangential lift. The latter is supported
only in the quadratic slot. Its covector is fixed by this same material
column and the rebase before the spatial receiving point is chosen. -/
theorem markedReceiverRow_coefficient_lifts
    {Z S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype τ] {k : ℕ} (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (col : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (p : Z) (s : Fin 3)
    (b : Fin n →₀ ℕ) (read : ℂ →L[ℝ] ℝ) :
    let mark := fun a x => (markedReceiverRow basis j μ «G» frame strength H ξ col «D» a s (p,x)).coeff b
    let rebase := marked_rebase_linear («D»+1) (normalizedPhysicalMatrix (H p))
    let tangent := if s.val=2 then ∑ i, read ((rebase (col p i)).coeff b) •
      (EuclideanSpace.basisFun (Fin n) ℝ i) else 0
    let normal := fun x => (read.toLinearMap.comp
      (((MvPolynomial.lcoeff ℂ b).comp rebase).restrictScalars ℝ)).comp
      (marked_stress_read j «G» (H p) (ξ p) (col p) x s)
    ∀ x, (WithLp.toLp 2 (fun a => read (mark a x)) : Y) =
      normalSynthesisMap j μ «G» frame strength x ((normal x).toContinuousLinearMap) +
        μ • freeGramRightInverse (fderiv ℝ «G» x) tangent := by
  classical
  intro mark rebase tangent normal x
  let N := normalSynthesisMap j μ «G» frame strength x
  let R := freeGramRightInverse (fderiv ℝ «G» x)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let T := physicalStressArrays j «G» (nativeAmbientRows basis j μ «G» frame strength) (ξ p)
  let word := marked_stress_read j «G» (H p) (ξ p) (col p) x s
  let extra (a : Fin (criticalDim n)) : MvPolynomial (Fin n) ℂ :=
    if s.val=2 then ∑ i, (tangentialReceiver μ «G» x a i : ℂ) • col p i else 0
  have decomp (a : Fin (criticalDim n)) :
      nativeReceiverPolynomial basis j μ «G» frame strength (H p) (ξ p) x a (col p) s =
        word (nativeAmbientRows basis j μ «G» frame strength x a)+extra a := by
    fin_cases s <;> simp [nativeReceiverPolynomial,word,marked_stress_read,receiverPolynomial,
      T,physicalStressArrays,physicalKernelSymbol,physicalConnectionMatrix,directionChange,extra,
      smul_eq_C_mul,add_mul,Finset.sum_add_distrib]
  have tangentRead (a : Fin (criticalDim n)) :
      read ((rebase (extra a)).coeff b) = (μ • R tangent) a := by
    by_cases last : s.val = 2
    · have swap (r : ℝ) (z : ℂ) : read ((r:ℂ)*z) = r*read z := by
        simpa only [Complex.real_smul,smul_eq_mul] using read.map_smul r z
      have entry (i : Fin n) : tangentialReceiver μ «G» x a i = μ*(R (e i) a) := by
        simp [tangentialReceiver,R,e,map_smul,PiLp.smul_apply,smul_eq_mul]
      simp [extra,tangent,last,entry,e,EuclideanSpace.basisFun_apply,map_sum,map_smul,coeff_sum,coeff_smul,Finset.smul_sum,
        PiLp.smul_apply,Finset.sum_apply,smul_eq_mul,swap,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
    · simp [extra,tangent,last]
  ext a
  change read ((rebase (nativeReceiverPolynomial basis j μ «G» frame strength (H p) (ξ p) x a (col p) s)).coeff b) =
    N ((normal x).toContinuousLinearMap) a + (μ • R tangent) a
  rw [decomp,map_add,MvPolynomial.coeff_add,map_add,tangentRead]
  exact congrArg (fun v : ℝ => v+(μ • R tangent) a)
    (ambientStressRow_read basis N a ((normal x).toContinuousLinearMap))

/-- Lowering the entire live coefficient removes the original normal lift.
The quadratic slot is the only surviving covector, and it has no spatial
dependence. This identity is valid for either original quadrature. -/
theorem markedReceiverRow_lowered_coeff
    {Z S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype τ] {k : ℕ} (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (col : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (p : Z) (s : Fin 3)
    (b : Fin n →₀ ℕ) (read : ℂ →L[ℝ] ℝ) (x : X) (inj : Injective (fderiv ℝ «G» x))
    (normal : ∀ v, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ) :
    let f := fun y => (WithLp.toLp 2 (fun a =>
      read ((markedReceiverRow basis j μ «G» frame strength H ξ col «D» a s (p,y)).coeff b)) : Y)
    primaryLowered «G» f x = μ • (if s.val=2 then ∑ i,
      read ((rebasePolynomial («D»+1) (normalizedPhysicalMatrix (H p)) (col p i)).coeff b) •
        (EuclideanSpace.basisFun (Fin n) ℝ i) else 0) := by
  intro f
  let A := fderiv ℝ «G» x
  let N := normalSynthesisMap j μ «G» frame strength x
  have cancel (l : StrongDual ℝ S) : A.adjoint (N l) = 0 := by
    have ortho : N l ∈ (LinearMap.range A.toLinearMap)ᗮ := normal _
    rwa [ContinuousLinearMap.orthogonal_range] at ortho
  have right (c : X) : A.adjoint (freeGramRightInverse A c) = c :=
    (frame_gram_positive_invertible A inj).2.2.self_apply_inverse _
  change A.adjoint (f x) = _
  rw [show f x = _ from markedReceiverRow_coefficient_lifts basis j μ «G» frame strength H ξ col «D» p s b read x,
    map_add,map_smul,cancel,right,zero_add] <;> rfl

end MarkedReceiverSplit

section SmoothedReferenceSlope

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {«ι» : Type*} [Fintype «ι»]

/-- Transport the installed slope receipt to the smoothed comparison
at the attained width. Both the chart and the physical slope stay fixed.
The high derivatives of the smoothed correction retain their buffer powers. -/
theorem exists_smoothed_terminal_slope_hessian_jets (A : BufferedScalarAtlas «ι» n M)
    (m N : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ ρ Hu : ℝ, 0 < ρ ∧ 0 ≤ Hu ∧ ∀ (c : «ι» → X) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ (μ b : ℝ), 0 < μ → 0 < b → b ≤ 1 → 2*b ≤ A.radius →
      ∀ (F W : M → Y) (sf : ContMDiff IM IY ∞ F) (sw : ContMDiff IM IY ∞ W),
      ‖A.lowPosition c s W sw‖ ≤ ρ → ∀ P : ℝ, TerminalReferenceSlopeJets A c s F μ (N+1) P →
      ∀ («D» : SymmetricTensorSection (I:=IM) (M:=M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let «G» := nativeReferenceMap A c s Fbar i
      ∀ y ∈ A.observationSet c s i, ∀ k ≤ N,
        b^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖ ≤ P+Hu := by
  obtain ⟨ρ,Hu,hρ,hHu,displacement⟩ := exists_terminal_sampled_displacement A m N t ht
  refine ⟨ρ,Hu,hρ,hHu,?_⟩
  intro c s hs μ b hμ hb hb₁ room F W sf sw low P price «D» i pair Fbar «G» y hy k hk
  let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
  let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
  let u := μ⁻¹ • (fbar-f)
  have paid := (displacement c s hs μ b hμ hb hb₁ room F W sw low «D» i y hy).2 k hk
  have centered (H : M → Y) : nativePosition (H ∘ ((A.chart i).symm : X → M)) (c i) s =
      nativeReferenceMap A c s H i - fun _ => (s:ℝ)⁻¹ • H ((A.chart i).symm (c i)) := by
    funext z
    exact smul_sub (s:ℝ)⁻¹ _ _
  have pairSame : pair.1 = A.smoothMap c s m b W := (A.smoothMap_eq_physical c s m hb W).symm
  have sbar : ContMDiff IM IY ∞ Fbar := by
    change ContMDiff IM IY ∞ (F+((s:ℝ)*μ) • pair.1)
    rw [pairSame]
    exact sf.add (contMDiff_const_rescale _ (A.smoothMap_contMDiff c s m b sw) _)
  have centerReg (H : M → Y) (rH : ContMDiff IM IY ∞ H) :
      ContDiffAt ℝ ∞ (nativePosition (H ∘ ((A.chart i).symm : X → M)) (c i) s) y := by
    rw [centered]
    exact (nativeReferenceMap_smooth A c s H rH i y hy).sub contDiffAt_const
  have sameJet (H : M → Y) (rH : ContMDiff IM IY ∞ H) :
      iteratedFDeriv ℝ (k+1+1) (nativePosition (H ∘ ((A.chart i).symm : X → M)) (c i) s) y =
      iteratedFDeriv ℝ (k+1+1) (nativeReferenceMap A c s H i) y := by
    rw [centered,iteratedFDeriv_sub_apply ((nativeReferenceMap_smooth A c s H rH i y hy).of_le (by simp))
      contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k+1+1≠0),Pi.zero_apply,sub_zero]
  have su : ContDiffAt ℝ ∞ u y := ((centerReg Fbar sbar).sub (centerReg F sf)).const_smul μ⁻¹
  have update : fbar = f+μ • u := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  have old : ‖iteratedFDeriv ℝ (k+1+1) f y‖ ≤ μ*P := by
    change ‖iteratedFDeriv ℝ (k+1+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ ≤ μ*P
    rw [sameJet F sf]
    exact price i y hy (k+1) (by omega) (by omega)
  have inc : b^k*‖iteratedFDeriv ℝ (k+1+1) u y‖ ≤ Hu := by
    change b^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ u)) y‖ ≤ Hu at paid
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv] at paid
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.le hb₁ (Nat.sub_le k 1)) (norm_nonneg _)).trans paid
  have prior : b^k*‖iteratedFDeriv ℝ (k+1+1) f y‖ ≤ μ*P :=
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.le hb₁)).trans old
  have actualReg := nativeReferenceMap_smooth A c s Fbar sbar i y hy
  have rawReg : ContDiffAt ℝ ∞ (ShapeResponse.rawHessian «G») y :=
    (actualReg.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  rw [iteratedFDeriv_const_smul_apply (rawReg.of_le (by simp)),transport_real_norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  change b^k*(μ⁻¹*‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ «G»)) y‖) ≤ _
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,←sameJet Fbar sbar]
  change b^k*(μ⁻¹*‖iteratedFDeriv ℝ (k+1+1) fbar y‖) ≤ _
  rw [update]
  rw [iteratedFDeriv_add_apply (f:=f) (g:=μ • u) ((centerReg F sf).of_le (by simp)) ((su.const_smul μ).of_le (by simp)),
    iteratedFDeriv_const_smul_apply (f:=u) (su.of_le (by simp))]
  have triangle := norm_add_le (iteratedFDeriv ℝ (k+1+1) f y) (μ • iteratedFDeriv ℝ (k+1+1) u y)
  rw [norm_smul,Real.norm_of_nonneg hμ.le] at triangle
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left triangle (inv_nonneg.mpr hμ.le)) (pow_nonneg hb.le _)).trans
  calc
    _ = μ⁻¹*(b^k*‖iteratedFDeriv ℝ (k+1+1) f y‖+μ*(b^k*‖iteratedFDeriv ℝ (k+1+1) u y‖)) := by ring
    _ ≤ μ⁻¹*(μ*P+μ*Hu) := mul_le_mul_of_nonneg_left
      (add_le_add prior (mul_le_mul_of_nonneg_left inc hμ.le)) (inv_nonneg.mpr hμ.le)
    _ = P+Hu := by rw [←mul_add,←mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul]

end SmoothedReferenceSlope

section WeightedMarkedTaylor

open Installation.NativeAccelerationJets

private def primary_adjoint_eval : (X →L[ℝ] Y) →L[ℝ] Y →L[ℝ] X :=
  (ContinuousLinearMap.adjoint : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem primary_adjoint_eval_norm : ‖primary_adjoint_eval (n:=n)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  let A : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  change ‖A T‖ ≤ 1*‖T‖
  rw [A.norm_map,one_mul]

private theorem primary_segment_param (z v : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    z+t • v ∈ segment ℝ z (z+v) := by
  refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel 1 t,?_⟩
  rw [sub_smul,one_smul,smul_add]
  abel

private theorem transport_jet_unscale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : X → V} {y : X} {k : ℕ} {w c μ : ℝ} (hm : 0 < μ) (rg : ContDiffAt ℝ k g y)
    (hc : w * ‖iteratedFDeriv ℝ k (μ⁻¹ • g) y‖ ≤ c) : w * ‖iteratedFDeriv ℝ k g y‖ ≤ μ*c := by
  rw [iteratedFDeriv_const_smul_apply rg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)] at hc
  calc
    _ = μ*(w*(μ⁻¹*‖iteratedFDeriv ℝ k g y‖)) := by field_simp [hm.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hm.le

/-- A divided Hessian at the real smoothing width controls the difference
of the tangent matrices through one additional order. The observation is
fixed, while the matrix under the Taylor polynomial varies on the segment. -/
private theorem primary_weighted_tangent_difference («G» : X → Y) (μ : ℝ) (hμ : 0 < μ)
    (P : ℝ) (hP : 0 ≤ P) (b : Pos) (Q : ℕ) {O : Set X} (op : IsOpen O)
    (reg : ContDiffOn ℝ ∞ «G» O) (z x : X) (inside : segment ℝ z x ⊆ O)
    (paid : ∀ y ∈ segment ℝ z x, ∀ k ≤ Q,
      (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖ ≤ P) :
    let «D» := fderiv ℝ «G»
    JetBudget (Q+1) b O (segment ℝ z x) (fun y => «D» x-«D» y) ((μ*P)*max (b:ℝ) ‖x-z‖) := by
  intro «D»
  have dg : ContDiffOn ℝ ∞ «D» O := reg.fderiv_of_isOpen op (by simp)
  have H (k : ℕ) (hk : k ≤ Q) (y : X) (hy : y ∈ segment ℝ z x) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ «D») y‖ ≤ μ*P := by
    have rh := (dg.fderiv_of_isOpen op (m:=∞) (by simp)).contDiffAt (op.mem_nhds (inside hy))
    have cost := paid y hy k hk
    change (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • fderiv ℝ «D») y‖ ≤ P at cost
    exact transport_jet_unscale (g := fderiv ℝ «D») hμ (rh.of_le (by simp)) cost
  have ball : segment ℝ z x ⊆ Metric.closedBall x ‖x-z‖ := by
    apply (convex_closedBall x _).segment_subset
    · rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
    · simp
  have C₀ := mul_nonneg hμ.le hP
  refine ⟨(contDiffOn_const.sub dg).of_le (by simp),mul_nonneg C₀ (b.property.le.trans (le_max_left _ _)),?_⟩
  intro k hk y hy
  cases k with
  | zero =>
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    have dif := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (dg.contDiffAt (op.mem_nhds (inside ha))).differentiableAt (by simp))
      (fun a ha => by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using H 0 (Nat.zero_le _) a ha)
      hy (right_mem_segment ℝ z x)
    have sep := ball hy
    rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev y x] at sep
    exact dif.trans (mul_le_mul_of_nonneg_left (sep.trans (le_max_right _ _)) C₀)
  | succ k =>
    have h := (dg.contDiffAt (op.mem_nhds (inside hy))).of_le (by simp : ((k+1:ℕ):ℕ∞ω) ≤ ∞)
    change (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) ((fun _ : X => «D» x)-«D») y‖ ≤ _
    rw [iteratedFDeriv_sub_apply (f:=fun _ : X => «D» x) (g:=«D») contDiffAt_const h,
      iteratedFDeriv_const_of_ne (by omega : k+1≠0) («D» x),
      Pi.zero_apply,zero_sub,norm_neg,← norm_iteratedFDeriv_fderiv]
    calc
      _ = ((b:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ «D») y‖)*b := by rw [pow_succ]; ring
      _ ≤ (μ*P)*(b:ℝ) := mul_le_mul_of_nonneg_right (H k (by omega) y hy) b.property.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) C₀

/-- The finite Taylor error of a coefficient with constant lowered covector.
The spent derivative is the one on the divided Hessian. The coefficient
is measured at the actual buffer width, giving the ratio d/b in the result. -/
theorem primary_constant_lowered_taylor_read («G» f : X → Y) (c : X) (μ : ℝ) (hμ : 0 < μ)
    (P : ℝ) (hP : 0 ≤ P) (b d : Pos) (Q : ℕ) {O : Set X} (op : IsOpen O)
    (sG : ContDiffOn ℝ ∞ «G» O) (sf : ContDiffOn ℝ ∞ f O)
    (constant : ∀ y ∈ O, primaryLowered «G» f y = c) (z V : X) (W : ℝ) :
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    seg ⊆ O → (∀ y ∈ seg, ∀ k ≤ Q,
      (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖ ≤ P) →
    WeightedJetBound (Q+1) b seg f W → ∀ j ≤ Q,
      (d:ℝ)^j*‖iteratedFDeriv ℝ j (fun v => (fderiv ℝ «G» x).adjoint
        (f (z+v)-frechetTaylor f Q z v)) ((d:ℝ) • V)‖ ≤
      (2^(Q+1)*((μ*P)*max (b:ℝ) ‖x-z‖)*W)*((d:ℝ)/b)^(Q+1)*‖V‖^(Q-j+1)/((Q-j).factorial:ℝ) := by
  intro x seg inside hess costs j hj
  let «D» := fderiv ℝ «G»
  let test := fun y => («D» x).adjoint (f y)
  let pair := fun y => primary_adjoint_eval («D» x-«D» y) (f y)
  have delta := primary_weighted_tangent_difference «G» μ hμ P hP b Q op sG z x inside hess
  have book := JetBudget.bilinear op inside primary_adjoint_eval primary_adjoint_eval_norm delta
    (show JetBudget (Q+1) b O seg f W from ⟨sf.of_le (by simp),costs⟩)
  have htest : ContDiffOn ℝ ∞ test O := («D» x).adjoint.contDiff.comp_contDiffOn sf
  have eqn : EqOn test (fun y => pair y+c) O := by
    intro y hy
    let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
    change («D» x).adjoint (f y) = adj («D» x-«D» y) (f y)+c
    rw [map_sub,ContinuousLinearMap.sub_apply,←constant y hy]
    change _ = ((«D» x).adjoint (f y)-(«D» y).adjoint (f y))+(«D» y).adjoint (f y)
    abel
  let B := (2:ℝ)^(Q+1)*((μ*P)*max (b:ℝ) ‖x-z‖)*W
  have track (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z+t • ((d:ℝ) • V) ∈ seg :=
    primary_segment_param z _ ht
  have fee (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (Q+1) test (z+t • ((d:ℝ) • V))‖ ≤ B/(b:ℝ)^(Q+1) := by
    let y := z+t • ((d:ℝ) • V)
    have hnear := eqn.eventuallyEq_of_mem (op.mem_nhds (inside (track t ht)))
    rw [(hnear.iteratedFDeriv ℝ (Q+1)).eq_of_nhds]
    change ‖iteratedFDeriv ℝ (Q+1) (pair + fun _ : X => c) y‖ ≤ _
    rw [
      iteratedFDeriv_add_apply (f:=pair) (g:=fun _ : X => c) (book.1.contDiffAt (op.mem_nhds (inside (track t ht)))) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : Q+1 ≠ 0) c,Pi.zero_apply,add_zero]
    exact (le_div_iff₀ (pow_pos b.property _)).mpr
      ((mul_comm _ _).le.trans (book.2.2 (Q+1) le_rfl y (track t ht)))
  have result := primaryTaylor_scaled_coefficient op htest Q j hj z V (d:ℝ)
    (B/(b:ℝ)^(Q+1)) d.property.le
    (fun t ht => inside (track t ht)) fee
  have hz : z ∈ O := inside (left_mem_segment ℝ z x)
  have same : (fun v => («D» x).adjoint (f (z+v)-frechetTaylor f Q z v)) =
      (fun v => test (z+v)-frechetTaylor test Q z v) := by
    funext v
    rw [map_sub,primaryTaylor_map («D» x).adjoint f Q z v (sf.contDiffAt (op.mem_nhds hz))] <;> rfl
  rw [show (fun v => (fderiv ℝ «G» x).adjoint (f (z+v)-frechetTaylor f Q z v)) = _ from same]
  apply result.trans_eq
  dsimp only [B]
  rw [div_pow]
  ring

private theorem funded_vector_taylor_jet (f : X → Y) (b d : Pos) (Q : ℕ) {O : Set X}
    (op : IsOpen O) (z V : X) (W : ℝ) :
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    seg ⊆ O → ForcingJet (Q+1) b O seg f W →
    ForcingJet Q d O {x} (fun y ↦ f y-frechetTaylor f Q z (y-z)) (W*R) := by
  intro x seg R inside paid
  let err := fun y ↦ f y-frechetTaylor f Q z (y-z)
  let shifted := fun v ↦ f (z+v)-frechetTaylor f Q z v
  have poly : ContDiff ℝ ∞ (frechetTaylor f Q z) := by
    unfold frechetTaylor
    apply ContDiff.sum
    intro k _
    exact ((iteratedFDeriv ℝ k f z).contDiff.comp (contDiff_pi.mpr (fun _ ↦ contDiff_id))).const_smul _
  have se : ContDiffOn ℝ ∞ err O := paid.smooth.sub (poly.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have tr : err = fun y ↦ shifted (-z+y) := by
    funext y
    simp only [err,shifted,show z+(y-z)=y by abel,show -z+y=y-z by abel]
  have spot : -z+x=(d:ℝ) • V := by dsimp only [x]; abel
  have w₀ := paid.budget.2.1
  have ratio0 : 0 ≤ (d:ℝ)/(b:ℝ) := div_nonneg d.property.le b.property.le
  have r₀ : 0 ≤ R := mul_nonneg (pow_nonneg ratio0 _) (pow_nonneg ((norm_nonneg V).trans (le_max_right 1 _)) _)
  apply primaryTaylor_point Q d O x err (W*R) se (mul_nonneg w₀ r₀)
  intro k hk
  rw [tr,iteratedFDeriv_comp_add_left k (-z) x,spot]
  have track (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z+t • ((d:ℝ) • V) ∈ seg := primary_segment_param z _ ht
  have result := primaryTaylor_scaled_coefficient op paid.smooth Q k hk z V (d:ℝ) (W/(b:ℝ)^(Q+1))
    d.property.le (fun t ht ↦ inside (track t ht)) (fun t ht ↦ (le_div_iff₀ (pow_pos b.property _)).mpr
      ((mul_comm _ _).le.trans (paid.budget.2.2 (Q+1) le_rfl _ (track t ht))))
  apply result.trans
  rw [show W/(b:ℝ)^(Q+1)*(d:ℝ)^(Q+1)=W*((d:ℝ)/b)^(Q+1) by rw [div_pow]; ring]
  apply (div_le_self (mul_nonneg (mul_nonneg w₀ (pow_nonneg ratio0 _)) (pow_nonneg (norm_nonneg V) _)) (by exact_mod_cast Nat.factorial_pos (Q-k))).trans
  change _ ≤ W*(((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left 1 ‖V‖) (by omega))) (mul_nonneg w₀ (pow_nonneg ratio0 _))

private theorem transport_eval_sub {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : U →L[ℝ] V →L[ℝ] W)
    (a b : U) (v : V) : L b v = L a v - L (a-b) v := by
  rw [map_sub, ContinuousLinearMap.sub_apply, sub_sub_cancel]

private theorem transport_recenter_point {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : ℕ) (d : Pos) (O : Set X) (x z t : X) (F g : X → W) (B : ℝ)
    (sF : ContDiffOn ℝ ∞ F O) (hB : 0 ≤ B)
    (same : F = fun y => g (-z+y)) (spot : -z+x=t)
    (paid : ∀ k ≤ Q, (d:ℝ)^k * ‖iteratedFDeriv ℝ k g t‖ ≤ B) :
    ForcingJet Q d O {x} F B := by
  apply primaryTaylor_point Q d O x F B sF hB
  intro k hk
  rw [same, iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) k (-z) x, spot]
  exact paid k hk

private theorem transport_anchor_taylor («G» f : X → Y) (cov : X) (μ : ℝ) (hμ : 0 < μ)
    (b d : Pos) (Q : ℕ) (z V : X) {O : Set X} (op : IsOpen O)
    (sG : ContDiffOn ℝ ∞ «G» O) (constant : ∀ y ∈ O, primaryLowered «G» f y = cov)
    (P W : ℝ) (hP : 0 ≤ P) :
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let err := fun y => f y-frechetTaylor f Q z (y-z)
    let C := μ*P*max (b:ℝ) ‖x-z‖
    let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    seg ⊆ O → ContDiffOn ℝ ∞ f O → WeightedJetBound (Q+1) b seg f W →
    (∀ y ∈ seg, ∀ k ≤ Q, (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖ ≤ P) →
    ContDiffOn ℝ ∞ err O →
    ForcingJet Q d O {x} (fun y => (fderiv ℝ «G» x).adjoint (err y)) ((2^(Q+1)*C*W)*R) := by
  intro x seg err C R inside sf cost hess se
  have w0 := cost.1
  have ratio0 : 0 ≤ (d:ℝ)/(b:ℝ) := div_nonneg d.property.le b.property.le
  have r0 : 0 ≤ R := mul_nonneg (pow_nonneg ratio0 _) (pow_nonneg ((norm_nonneg V).trans (le_max_right 1 _)) _)
  have c0 : 0 ≤ C := mul_nonneg (mul_nonneg hμ.le hP) (b.property.le.trans (le_max_left _ _))
  have spot : -z+x=(d:ℝ) • V := by dsimp only [x]; abel
  have relax (B : ℝ) (hb : 0 ≤ B) (k : ℕ) (hk : k ≤ Q) :
      B*((d:ℝ)/b)^(Q+1)*‖V‖^(Q-k+1)/((Q-k).factorial:ℝ) ≤ B*R := by
    apply (div_le_self (mul_nonneg (mul_nonneg hb (pow_nonneg ratio0 _)) (pow_nonneg (norm_nonneg V) _)) (by exact_mod_cast Nat.factorial_pos (Q-k))).trans
    change _ ≤ B*(((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖V‖) (by omega))) (mul_nonneg hb (pow_nonneg ratio0 _))
  have frozen0 : 0 ≤ (2:ℝ)^(Q+1)*C*W := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) c0) w0
  let L : Y →L[ℝ] X := (fderiv ℝ «G» x).adjoint
  let F : X → X := fun y => L (err y)
  let g : X → X := fun v => L (f (z+v)-frechetTaylor f Q z v)
  let B : ℝ := (2:ℝ)^(Q+1)*C*W
  have same : F = fun y => g (-z+y) := by
    funext y
    dsimp only [F,err,g]
    rw [show -z+y=y-z by abel,show z+(y-z)=y by abel]
  have raw : ∀ k ≤ Q, (d:ℝ)^k*‖iteratedFDeriv ℝ k g ((d:ℝ) • V)‖ ≤
      B*((d:ℝ)/b)^(Q+1)*‖V‖^(Q-k+1)/((Q-k).factorial:ℝ) :=
    primary_constant_lowered_taylor_read «G» f cov μ hμ P hP b d Q op sG sf constant z V W inside hess cost
  exact transport_recenter_point Q d O x z ((d:ℝ) • V) F g (B*R) (L.contDiff.comp_contDiffOn se)
    (mul_nonneg frozen0 r0) same spot (fun k hk => (raw k hk).trans (relax B frozen0 k hk))

set_option maxHeartbeats 1400000 in
private theorem movingTaylorOfConstant («G» f : X → Y) (cov : X) (μ : ℝ) (hμ : 0 < μ)
    (b d : Pos) (db : (d:ℝ) ≤ b) (Q : ℕ) (z V : X) {O : Set X} (op : IsOpen O)
    (sG : ContDiffOn ℝ ∞ «G» O) (constant : ∀ y ∈ O, primaryLowered «G» f y = cov)
    (P W : ℝ) (hP : 0 ≤ P) :
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let err := fun y => f y-frechetTaylor f Q z (y-z)
    let C := μ*P*max (b:ℝ) ‖x-z‖
    let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    seg ⊆ O → ContDiffOn ℝ ∞ f O → WeightedJetBound (Q+1) b seg f W →
    (∀ y ∈ seg, ∀ k ≤ Q, (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖ ≤ P) →
    ForcingJet Q d O {x} err (W*R) ∧
    ForcingJet Q d O {x} (primaryLowered «G» err) ((2^(Q+1)*C*W)*R+2^Q*C*(W*R)) := by
  intro x seg err C R inside sf cost hess
  let A := fderiv ℝ «G»
  have single : ({x}:Set X) ⊆ O := singleton_subset_iff.mpr (inside (right_mem_segment ℝ z x))
  have input : ForcingJet (Q+1) b O seg f W := ⟨sf,sf.of_le (by simp),cost⟩
  have pos : ForcingJet Q d O {x} err (W*R) := funded_vector_taylor_jet f b d Q op z V W inside input
  refine ⟨pos,?_⟩
  have anchor := transport_anchor_taylor «G» f cov μ hμ b d Q z V op sG constant P W hP
    inside sf cost hess pos.smooth
  have c0 : 0 ≤ C := mul_nonneg (mul_nonneg hμ.le hP) (b.property.le.trans (le_max_left _ _))
  let diff := fun y => A x-A y
  have sd : ContDiffOn ℝ ∞ diff O := contDiffOn_const.sub (sG.fderiv_of_isOpen op (by simp))
  have delta := primary_weighted_tangent_difference «G» μ hμ P hP b Q op sG z x inside hess
  have diffPrice := primaryTaylor_point Q d O x diff C sd c0 (by
    intro k hk
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le db k) (norm_nonneg _)).trans
      (delta.2.2 k (by omega) x (right_mem_segment ℝ z x)))
  have prod := ForcingJet.bilinear op single primary_adjoint_eval primary_adjoint_eval_norm diffPrice pos
  apply ForcingJet.congr op single (ForcingJet.sub op single anchor prod)
  intro y _
  exact transport_eval_sub primary_adjoint_eval (A x) (A y) (err y)

open PrimaryGaussianTransport SignedPencils.P04 Matrix MvPolynomial in
set_option maxHeartbeats 1400000 in
/-- Read the complete marked coefficient at the moving physical observer. The
same Taylor error is measured in position and after lowering. Each of the two
original quadratures is allowed. The lowering earns the physical slope while
the position estimate only uses the coefficient table at the buffer width. -/
theorem markedReceiverRow_moving_lowered_taylor_jets
    {Z S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype τ] {k : ℕ} (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (hμ : 0 < μ) («G» : X → Y) (frame : X → E k →L[ℝ] Y)
    (strength : X → E k →L[ℝ] E k) (H : Z → Matrix (Fin n) (Fin n) ℂ)
    (ξ : Z → StrongDual ℝ X) (col : Z → Fin n → MvPolynomial (Fin n) ℂ)
    («D» : ℕ) (p : Z) (slot : Fin 3) (e : Fin n →₀ ℕ) (read : ℂ →L[ℝ] ℝ)
    (b d : Pos) (db : (d:ℝ) ≤ b) (Q : ℕ) (z V : X) {O : Set X} (op : IsOpen O)
    (sG : ContDiffOn ℝ ∞ «G» O) (inj : ∀ y ∈ O, Injective (fderiv ℝ «G» y))
    (normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ)
    (P W : ℝ) (hP : 0 ≤ P) :
    let f := fun y => (WithLp.toLp 2 (fun a =>
      read ((markedReceiverRow basis j μ «G» frame strength H ξ col «D» a slot (p,y)).coeff e)) : Y)
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let err := fun y => f y-frechetTaylor f Q z (y-z)
    let C := μ*P*max (b:ℝ) ‖x-z‖
    let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    seg ⊆ O → ContDiffOn ℝ ∞ f O → WeightedJetBound (Q+1) b seg f W →
    (∀ y ∈ seg, ∀ k ≤ Q, (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖ ≤ P) →
    ForcingJet Q d O {x} err (W*R) ∧
    ForcingJet Q d O {x} (primaryLowered «G» err) ((2^(Q+1)*C*W)*R+2^Q*C*(W*R)) := by
  intro f
  let cov : X := μ • (if slot.val=2 then ∑ i,
    read ((rebasePolynomial («D»+1) (normalizedPhysicalMatrix (H p)) (col p i)).coeff e) •
      (EuclideanSpace.basisFun (Fin n) ℝ i) else 0)
  have constant (y : X) (hy : y ∈ O) : primaryLowered «G» f y = cov :=
    markedReceiverRow_lowered_coeff basis j μ «G» frame strength H ξ col «D» p slot e read y (inj y hy) (normal y hy)
  exact movingTaylorOfConstant (n := n) «G» f cov μ hμ b d db Q z V (O := O) op sG constant P W hP

end WeightedMarkedTaylor

section LoweredCarrier

open PrimaryGaussianTransport SignedPencils.P04 Matrix MvPolynomial

private theorem primaryTaylor_kernel_vector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X) (χ : X → ℝ)
    (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ) (e : Fin n → ℕ)
    (z : X) (d v : Pos) (ρ mass : ℝ) (hm : 0 ≤ mass) (J N : ℕ) (O Z : Set X)
    (op : IsOpen O) (seen : Z ⊆ O) (read : ℂ →L[ℝ] ℝ) (contract : ‖read‖ ≤ 1)
    (g : X → V) (sg : ContDiffOn ℝ ∞ g O) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let offset := primaryOffset z d
    let kernel := fun y => primaryCarrier H ξ z d y * primaryTaylor_cutMonomial χ e (ρ,offset y)
    (∀ x ∈ Z, ForcingJet J v univ {x} kernel (A/(1+‖offset x‖)^N)) →
    (∀ x ∈ Z, ρ • offset x ∈ tsupport χ → ForcingJet J v O {x} g (B*(1+‖offset x‖)^N)) →
    ForcingJet J v O Z (fun y => mass • (read (kernel y) • g y)) (mass*((2:ℝ)^J*A*B)) := by
  intro offset kernel carrier original
  have sk : ContDiff ℝ ∞ kernel := (primaryCarrier_smooth ..).mul
    ((primaryTaylor_cutMonomial_growth χ compact smooth e).1.comp
      (contDiff_const.prodMk (by unfold offset primaryOffset; fun_prop)))
  have sm := ((read.contDiff.comp sk).contDiffOn.smul sg).const_smul mass
  refine ⟨sm,sm.of_le (by simp),by positivity,?_⟩
  intro k hk x hx
  by_cases live : ρ • offset x ∈ tsupport χ
  · have withinO : ({x}:Set X) ⊆ O := singleton_subset_iff.mpr (seen hx)
    have base := carrier x hx
    have ker : ForcingJet J v O {x} kernel (A/(1+‖offset x‖)^N) :=
      ⟨sk.contDiffOn,sk.contDiffOn.of_le (by simp),base.budget.2⟩
    have realKer := (ForcingJet.linear op withinO read ker).increase
      (mul_le_of_le_one_left ker.budget.2.1 contract)
    have product := ForcingJet.bilinear op withinO (ContinuousLinearMap.lsmul ℝ ℝ)
      ContinuousLinearMap.opNorm_lsmul_le realKer (original x hx live)
    have total := ForcingJet.scale op withinO mass product
    apply (total.budget.2.2 k hk x (mem_singleton x)).trans_eq
    rw [abs_of_nonneg hm]
    have nonzero : 1+‖offset x‖ ≠ 0 := by positivity
    field_simp [nonzero] <;> ring
  · have off : ∀ᶠ y in 𝓝 x, ρ • offset y ∉ tsupport χ := by
      have dil : Continuous (fun y => ρ • offset y) := by unfold offset primaryOffset; fun_prop
      exact dil.continuousAt.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds live)
    have zero : (fun y => mass • (read (kernel y) • g y)) =ᶠ[𝓝 x] (0 : X → V) := by
      filter_upwards [off] with y hy
      simp [kernel,primaryTaylor_cutMonomial,image_eq_zero_of_notMem_tsupport hy]
    rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity

/-- Multiply an actual marked term by its carrier, polynomial monomial, cutoff
and original mass. The same moving lowering commutes with those scalar factors.
The extra Gaussian moment absorbs the distance traversed on the physical segment. -/
theorem markedReceiverRow_carrier_lowered_jets
    {Z S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype τ] {k : ℕ} (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (hm : 0 < μ) («G» : X → Y) (frame : X → E k →L[ℝ] Y)
    (strength : X → E k →L[ℝ] E k) (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (col : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (p : Z) (slot : Fin 3) (e : Fin n →₀ ℕ)
    (rowRead kerRead : ℂ →L[ℝ] ℝ) (kr : ‖kerRead‖ ≤ 1) (b d v : Pos)
    (db : (d:ℝ) ≤ b) (small : (b:ℝ) ≤ 1) (vd : (v:ℝ) ≤ d) (Q J : ℕ) (order : J ≤ Q)
    (z : X) (O Z₀ : Set X) (op : IsOpen O) (seen : Z₀ ⊆ O) (sg : ContDiffOn ℝ ∞ «G» O)
    (inj : ∀ y ∈ O, Injective (fderiv ℝ «G» y))
    (normal : ∀ y ∈ O, ∀ a, frame y (strength y a) ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ)
    (χ : X → ℝ) (compact : HasCompactSupport χ) (sc : ContDiff ℝ ∞ χ) (ρ mass : ℝ) (hMass : 0 ≤ mass)
    (A P W : ℝ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hW : 0 ≤ W) :
    let f := fun y => (WithLp.toLp 2 (fun a =>
      rowRead ((markedReceiverRow basis j μ «G» frame strength H ξ col «D» a slot (p,y)).coeff e)) : Y)
    let off := primaryOffset z d
    let kernel := fun y => primaryCarrier (H p) (ξ p) z d y * primaryTaylor_cutMonomial χ (fun i => e i) (ρ,off y)
    let term := fun y => mass • (kerRead (kernel y) • (f y-frechetTaylor f Q z (y-z)))
    let h := (d:ℝ)/b
    let B := W*h^(Q+1)
    ContDiffOn ℝ ∞ f O →
    (∀ x ∈ Z₀, ForcingJet J v univ {x} kernel (A/(1+‖off x‖)^(Q+2))) →
    (∀ x ∈ Z₀, ρ • off x ∈ tsupport χ →
      segment ℝ z x ⊆ O ∧ WeightedJetBound (Q+1) b (segment ℝ z x) f W ∧
      ∀ y ∈ segment ℝ z x, ∀ k ≤ Q, (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖ ≤ P) →
    ForcingJet J v O Z₀ term (mass*(2^J*A*B)) ∧
    ForcingJet J v O Z₀ (primaryLowered «G» term) (mass*(2^J*A*((2^(Q+1)+2^Q)*(μ*P)*B))) := by
  intro f off kernel term h B sf carrier table
  let err := fun y => f y-frechetTaylor f Q z (y-z)
  have poly : ContDiff ℝ ∞ (frechetTaylor f Q z) := by
    unfold frechetTaylor
    apply ContDiff.sum
    intro k _
    exact ((iteratedFDeriv ℝ k f z).contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))).const_smul _
  have se : ContDiffOn ℝ ∞ err O := sf.sub (poly.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have slower : ContDiffOn ℝ ∞ (primaryLowered «G» err) O :=
    (primary_adjoint_eval.contDiff.comp_contDiffOn (sg.fderiv_of_isOpen op (by simp))).clm_apply se
  have h0 : 0 ≤ h := div_nonneg d.property.le b.property.le
  have b0 : 0 ≤ B := mul_nonneg hW (pow_nonneg h0 _)
  have thin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : X} {g : X → V} {T : ℝ}
      (jet : ForcingJet Q d O {x} g T) : ForcingJet J v O {x} g T := by
    refine ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,?_⟩
    intro k hk y hy
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le vd k) (norm_nonneg _)).trans
      (jet.budget.2.2 k (hk.trans order) y hy)
  have both (x : X) (hx : x ∈ Z₀) (live : ρ • off x ∈ tsupport χ) :
      ForcingJet J v O {x} err (B*(1+‖off x‖)^(Q+2)) ∧
      ForcingJet J v O {x} (primaryLowered «G» err) (((2^(Q+1)+2^Q)*(μ*P)*B)*(1+‖off x‖)^(Q+2)) := by
    obtain ⟨track,rows,hess⟩ := table x hx live
    have travel : (d:ℝ) • off x=x-z := by simp [off,primaryOffset,smul_smul,d.property.ne']
    have atX : z+(d:ℝ) • off x=x := by rw [travel]; abel
    have fields := markedReceiverRow_moving_lowered_taylor_jets basis j μ hm «G» frame strength H ξ col «D» p slot e
      rowRead b d db Q z (off x) op sg inj normal P W hP
    dsimp only at fields
    rw [atX] at fields
    obtain ⟨pos,lower⟩ := fields track sf rows hess
    let U := 1+‖off x‖
    have one : 1 ≤ U := by dsimp [U]; linarith [norm_nonneg (off x)]
    have smallV : max 1 ‖off x‖ ≤ U := max_le one (by dsimp [U]; linarith)
    have reach : max (b:ℝ) ‖x-z‖ ≤ U := by
      apply max_le (small.trans one)
      rw [← travel,norm_smul,Real.norm_of_nonneg d.property.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (db.trans small)).trans
        (by dsimp only [U]; linarith : ‖off x‖ ≤ U)
    have high : (max 1 ‖off x‖)^(Q+1) ≤ U^(Q+1) :=
      pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) smallV _
    have top : U^(Q+1) ≤ U^(Q+2) := pow_le_pow_right₀ one (by omega)
    constructor
    · apply (thin pos).increase
      change W*(h^(Q+1)*(max 1 ‖off x‖)^(Q+1)) ≤ B*U^(Q+2)
      dsimp only [B]
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left (high.trans top) b0
    · apply (thin lower).increase
      calc
        _ = ((2^(Q+1)+2^Q)*(μ*P)*B) * (max (b:ℝ) ‖x-z‖ * (max 1 ‖off x‖)^(Q+1)) := by dsimp only [h,B]; ring
        _ ≤ ((2^(Q+1)+2^Q)*(μ*P)*B)*(U*U^(Q+1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul reach high (by positivity) (zero_le_one.trans one)) (by positivity)
        _ = _ := by rw [pow_succ U (Q+1)]; ring
  constructor
  · exact primaryTaylor_kernel_vector (H p) (ξ p) χ compact sc (fun i => e i) z d v ρ mass hMass J (Q+2)
      O Z₀ op seen kerRead kr err se A B hA b0 carrier (fun x hx live => (both x hx live).1)
  · have jet := primaryTaylor_kernel_vector (H p) (ξ p) χ compact sc (fun i => e i) z d v ρ mass hMass J
      (Q+2) O Z₀ op seen kerRead kr (primaryLowered «G» err) slower A _ hA (by positivity) carrier
      (fun x hx live => (both x hx live).2)
    apply ForcingJet.congr op seen jet
    intro y _
    change (fderiv ℝ «G» y).adjoint (mass • (kerRead (kernel y) • err y)) = mass • (kerRead (kernel y) • (fderiv ℝ «G» y).adjoint (err y))
    rw [map_smul,map_smul]

end LoweredCarrier

section NativeMarkedSum

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial

def primaryQuadrature (im : Bool) : ℂ →L[ℝ] ℝ := if im then Complex.imCLM else Complex.reCLM

/-- One real product in the original complex carrier and marked coefficient. -/
def nativeMarkedProductTerm (coefficient : Fin (criticalDim n) → X → ℂ) (kernel : X → ℂ)
    (mass : ℝ) (Q : ℕ) (z : X) (carrierIm rowIm : Bool) (x : X) : Y :=
  let row := fun y => (WithLp.toLp 2 (fun a => primaryQuadrature rowIm (coefficient a y)) : Y)
  mass • (primaryQuadrature carrierIm (kernel x) • (row x-frechetTaylor row Q z (x-z)))

private theorem nativeMarkedProductTerm_coordinate (coefficient : Fin (criticalDim n) → X → ℂ)
    (kernel : X → ℂ) (mass : ℝ) (Q : ℕ) (z x : X) (smooth : ∀ a, ContDiffAt ℝ ∞ (coefficient a) z)
    (ci ri : Bool) (a : Fin (criticalDim n)) :
    nativeMarkedProductTerm coefficient kernel mass Q z ci ri x a =
      mass*(primaryQuadrature ci (kernel x)*primaryQuadrature ri
        (coefficient a x-frechetTaylor (coefficient a) Q z (x-z))) := by
  let read := primaryQuadrature ri
  let row := fun y => (WithLp.toLp 2 (fun h => read (coefficient h y)) : Y)
  let proj : Y →L[ℝ] ℝ := EuclideanSpace.proj a
  have sr : ContDiffAt ℝ ∞ row z :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (criticalDim n) => ℝ)).symm.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mpr (fun h => read.contDiff.contDiffAt.comp z (smooth h)))
  have readTaylor : proj (frechetTaylor row Q z (x-z)) = read (frechetTaylor (coefficient a) Q z (x-z)) := by
    rw [primaryTaylor_map proj row Q z (x-z) sr,primaryTaylor_map read (coefficient a) Q z (x-z) (smooth a)]
      <;> rfl
  change proj (mass • (primaryQuadrature ci (kernel x) • (row x-frechetTaylor row Q z (x-z)))) = _
  rw [map_smul,map_smul,map_sub,readTaylor,map_sub] <;> rfl

/-- Expand the signed position error at the material key that produced the
node. Both quadratures contain the same finite columns, Taylor order, masses,
carrier and center. No other Gaussian menu occurs in this identity. -/
theorem nativeTaylor_material_error_expansion
    {Z S τ «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] [Fintype «ι»] {k : ℕ}
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» Q : ℕ) {K Ω : Set Z}
    (T : NativeMaterialBuffer K Ω) (z : Z → X) (buf weight : Z → ℝ)
    (p : Z) (hp : p ∈ K) (hs : (H p).transpose = H p) (pd : (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (bp : 0 < buf p) (d ρ : Pos) (vs : List (Fin n → MvPolynomial (Fin n) ℂ))
    (same : fs.map (fun f => f p) = normalizeHistory (buf p:ℂ) vs)
    (degree : ∀ u : Fin vs.length, ∀ i, (vs.get u i).totalDegree ≤ «D»)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») :
    let U := Fin fs.length × Fin 3
    let rows := fun (u : Fin fs.length × Fin 3) a =>
      markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) «D» a u.2
    let cap := n*(«D»+1)
    let Bx := Fin n → Fin (cap+1)
    let grade := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
    let shift := fun u : Fin fs.length × Fin 3 => u.2.val
    let h := (d:ℝ)/buf p
    let mark := globalNativeTaylorMark Q cap T rows z grade buf weight ξ H
    let coefficient := fun (u : U) (b : Bx) a x => (rows u a (p,x)).coeff (boundedMomentExponent cap b)
    (∀ u b a, ContDiffAt ℝ ∞ (coefficient u b a) (z p)) →
    ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n cap Q))) (ℝ × Z) n,
      A.mark=mark → A.coordinate=frozenCoordinate → A.grade=nativeSlotGrade (n:=n) cap Q shift →
      A.powers=nativeSlotPowers (J:=U) cap Q →
      ∀ target : primaryCutoffBody (fun y => A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ site.window i,
      let B := (A.material site i (h,p) (z p) d ρ target window).spatialSite
      let off := primaryOffset (z p) d
      let θ := fun x => A.cutoff ((ρ:ℝ) • off x)
      let V := fun im => reconstructedPosition j μ «G»
        (covectorChannel im (pulledPrimary (H p) hs pd (ξ p) (z p) d vs)) frame strength
      let mass := fun u : U => (d:ℝ)^2*(h^grade u*(d:ℝ)^shift u)
      let kernel := fun (b : Bx) x => primaryCarrier (H p) (ξ p) (z p) d x *
        primaryTaylor_cutMonomial A.cutoff (fun i => (b i).val) ((ρ:ℝ),off x)
      let term := fun u b => nativeMarkedProductTerm (coefficient u b) (kernel b) (mass u) Q (z p)
      ∀ im : Bool, (if im then B.localImag else B.localReal) - (fun x => θ x • V im x) =
        fun x => -(∑ u : U, ∑ b : Bx, if im then term u b false true x + term u b true false x
          else term u b false false x - term u b true true x) := by
  classical
  intro U rows cap Bx grade shift h mark coefficient reg A markEq coord gradeEq powersEq target window
    B off θ V mass kernel term im
  have atP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Z → E) :
      T.extend f p=f p := (T.extend_germ f (T.includes hp)).eq_of_nhds
  have freq : (A.mark (h,p)).frequency=ξ p := by rw [markEq]; exact atP ξ
  have damp (v : X) : (A.mark (h,p)).damping v v=(primaryHessian (H p) v v).im := by
    rw [markEq]
    change T.extend (materialHessianPart H Complex.imCLM) p v v=_
    rw [atP]; rfl
  have chirp (v : X) : (A.mark (h,p)).chirp v v=(primaryHessian (H p) v v).re := by
    rw [markEq]
    change T.extend (materialHessianPart H Complex.reCLM) p v v=_
    rw [atP]; rfl
  have read := material_column_physical_read basis j μ «G» frame strength H ξ fs vs p hs pd «D»
    (buf p) d bp d.property (z p) same degree
  funext x
  ext a
  let Y₀ := off x
  let P := primaryCarrier (H p) (ξ p) (z p) d x
  let amp := receiverAmplitude grade shift d h (fun u a x => rows u a (p,x)) a
  let frozen := complexMarkReading (mark (h,p)) (nativeSlotGrade (n:=n) cap Q shift)
    (nativeSlotPowers (J:=U) cap Q) Y₀ a
  let E (u : U) (b : Bx) := coefficient u b a x-frechetTaylor (coefficient u b a) Q (z p) (x-z p)
  let C (u : U) (b : Bx) := (mass u:ℂ)*kernel b x*E u b
  have pack : (d:ℂ)^2*P*(θ x:ℂ)*(amp (x,Y₀)-frozen) = ∑ u : U, ∑ b : Bx, C u b := by
    have forward := (nativeTaylorMark_forward Q cap T rows z grade shift buf weight ξ H p
      (T.includes hp) h Y₀ a).2.2.2.2.2
    change frozen = _ at forward
    rw [show h*buf p=(d:ℝ) from div_mul_cancel₀ _ bp.ne'] at forward
    have travel : (d:ℝ) • Y₀=x-z p := by simp [Y₀,off,primaryOffset,smul_smul,d.property.ne']
    rw [forward]
    simp only [amp,receiverAmplitude,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [eval_physical_box cap _ (show (rows u a (p,x)).totalDegree ≤ cap from rebasePolynomial_degree ..),
      frozenRead_eq_taylor,travel]
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [C,E,coefficient,kernel,P,θ,primaryTaylor_cutMonomial,mass,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have node := growingPrimary_material_native_pair A site i (h,p) (z p) d ρ target window coord
    (H p) damp chirp x a
  rw [freq,markEq,gradeEq,powersEq] at node
  change (B.localReal x a:ℂ)+Complex.I*(B.localImag x a:ℂ) = (d:ℂ)^2*P*(θ x:ℂ)*frozen at node
  have both : (V false x a:ℂ)+Complex.I*(V true x a:ℂ)=(d:ℂ)^2*P*amp (x,Y₀) := by
    rw [show V false x a=_ from read false a x,show V true x a=_ from read true a x]
    let w : ℂ := (d:ℂ)^2*P*amp (x,Y₀)
    change (w.re:ℂ) + Complex.I*(w.im:ℂ) = w
    rw [mul_comm Complex.I,Complex.re_add_im]
  have combined : ((B.localReal x a-θ x*V false x a:ℝ):ℂ)+
      Complex.I*((B.localImag x a-θ x*V true x a:ℝ):ℂ) = -(∑ u : U, ∑ b : Bx, C u b) := by
    calc
      _ = ((B.localReal x a:ℂ)+Complex.I*(B.localImag x a:ℂ))-
        (θ x:ℂ)*((V false x a:ℂ)+Complex.I*(V true x a:ℂ)) := by push_cast; ring
      _ = _ := by rw [node,both,←pack]; ring
  let pr : Y →L[ℝ] ℝ := EuclideanSpace.proj a
  have entry (u : U) (b : Bx) (ci ri : Bool) :
      pr (term u b ci ri x) = mass u*(primaryQuadrature ci (kernel b x)*primaryQuadrature ri (E u b)) :=
    nativeMarkedProductTerm_coordinate _ _ _ _ _ _ (reg u b) _ _ _
  cases im
  · change B.localReal x a-θ x*V false x a = pr (-(∑ u : U, ∑ b : Bx, _))
    rw [map_neg,map_sum]
    simp only [map_sum,map_sub,entry,primaryQuadrature,Bool.false_eq_true,if_false,if_true]
    have q := congrArg Complex.re combined
    simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,zero_sub,neg_zero,add_zero,Complex.neg_re] at q
    rw [q]
    congr 1
    simp [C,Complex.mul_re,Complex.mul_im,Finset.mul_sum,mul_sub,mul_assoc]
  · change B.localImag x a-θ x*V true x a = pr (-(∑ u : U, ∑ b : Bx, _))
    rw [map_neg,map_sum]
    simp only [map_sum,map_add,entry,primaryQuadrature,Bool.false_eq_true,if_false,if_true]
    have q := congrArg Complex.im combined
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,Complex.neg_im] at q
    rw [q]
    congr 1
    simp [C,Complex.mul_re,Complex.mul_im,Finset.mul_sum,mul_add,mul_assoc]

private theorem nativeMarked_quadrature_sum {U B : Type*} [Fintype U] [Fintype B]
    («G» : X → Y) (term : U → B → Bool → Bool → X → Y) (field : Bool → X → Y)
    (same : ∀ im, field im=fun x => -(∑ u : U, ∑ b : B, if im then
      term u b false true x+term u b true false x else term u b false false x-term u b true true x))
    (J : ℕ) (v : Pos) (O Z : Set X) (op : IsOpen O) (inside : Z ⊆ O)
    (P L : U → B → ℝ) (parts : ∀ u b ci ri, ForcingJet J v O Z (term u b ci ri) (P u b) ∧
      ForcingJet J v O Z (primaryLowered «G» (term u b ci ri)) (L u b)) :
    ∀ im, ForcingJet J v O Z (field im) (∑ u : U, ∑ b : B, (P u b+P u b)) ∧
      ForcingJet J v O Z (primaryLowered «G» (field im)) (∑ u : U, ∑ b : B, (L u b+L u b)) := by
  classical
  intro im
  have assemble {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (t : U → B → Bool → Bool → X → V) (c : U → B → ℝ)
      (data : ∀ u b i j, ForcingJet J v O Z (t u b i j) (c u b)) :
      ForcingJet J v O Z (fun x => -(∑ u : U, ∑ b : B, if im then
        t u b false true x+t u b true false x else t u b false false x-t u b true true x))
        (∑ u : U, ∑ b : B, (c u b+c u b)) := by
    apply ForcingJet.neg op inside
    apply ForcingJet.sum op inside Finset.univ
    intro u _
    apply ForcingJet.sum op inside Finset.univ
    intro b _
    cases im
    · exact ForcingJet.sub op inside (data u b false false) (data u b true true)
    · exact ForcingJet.add op inside (data u b false true) (data u b true false)
  rw [same im]
  refine ⟨assemble term P (fun u b i j => (parts u b i j).1),?_⟩
  apply ForcingJet.congr op inside
    (assemble (fun u b i j => primaryLowered «G» (term u b i j)) L (fun u b i j => (parts u b i j).2))
  intro x _
  cases im <;> simp [primaryLowered,map_sum]

/-- Charge the finite marked expansion at both readouts of the very same
installed node. The kernel purchase is shared across all columns. Only the
coefficient and Hessian prices on actual live segments enter the Taylor part. -/
theorem nativeTaylor_material_error_jets
    {Z S τ «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] [Fintype «ι»] {k : ℕ}
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (hm : 0<μ)
    («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» Q : ℕ) {K Ω : Set Z}
    (T : NativeMaterialBuffer K Ω) (z : Z → X) (buf weight : Z → ℝ)
    (p : Z) (hp : p ∈ K) (hs : (H p).transpose = H p) (pd : (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (b d ρ v : Pos) (wb : buf p=(b:ℝ)) (db : (d:ℝ)≤b) (b1 : (b:ℝ)≤1) (vd : (v:ℝ)≤d)
    (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) (same : fs.map (fun f => f p)=normalizeHistory (buf p:ℂ) vs)
    (degree : ∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree ≤ «D») (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (i : «ι») (J : ℕ) (order : J≤Q) (O Z₀ : Set X) (op : IsOpen O) (inside : Z₀⊆O)
    (center : z p ∈ O) (sg : ContDiffOn ℝ ∞ «G» O) (inj : ∀ x ∈ O, Injective (fderiv ℝ «G» x))
    (normal : ∀ x ∈ O, ∀ a, frame x (strength x a) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ) :
    let U := Fin fs.length × Fin 3
    let cap := n*(«D»+1)
    let Bx := Fin n → Fin (cap+1)
    let rows := fun (u : Fin fs.length × Fin 3) a => markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) «D» a u.2
    let grade := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
    let shift := fun u : Fin fs.length × Fin 3 => u.2.val
    let h := (d:ℝ)/buf p
    let mark := globalNativeTaylorMark Q cap T rows z grade buf weight ξ H
    let coeff := fun (u : U) (t : Bx) a y => (rows u a (p,y)).coeff (boundedMomentExponent cap t)
    let row := fun u t ri y => (WithLp.toLp 2 (fun a => primaryQuadrature ri (coeff u t a y)) : Y)
    (∀ u t a, ContDiffOn ℝ ∞ (coeff u t a) O) →
    ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n cap Q))) (ℝ × Z) n,
      A.mark=mark → A.coordinate=frozenCoordinate → A.grade=nativeSlotGrade (n:=n) cap Q shift →
      A.powers=nativeSlotPowers (J:=U) cap Q →
      ∀ target : primaryCutoffBody (fun y => A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ site.window i,
      let B := (A.material site i (h,p) (z p) d ρ target window).spatialSite
      let off := primaryOffset (z p) d
      let θ := fun x => A.cutoff ((ρ:ℝ) • off x)
      let V := fun im => reconstructedPosition j μ «G»
        (covectorChannel im (pulledPrimary (H p) hs pd (ξ p) (z p) d vs)) frame strength
      let err := fun im => (if im then B.localImag else B.localReal) - (fun y => θ y • V im y)
      let mass := fun u : U => (d:ℝ)^2*(h^grade u*(d:ℝ)^shift u)
      let kernel := fun (t : Bx) x => primaryCarrier (H p) (ξ p) (z p) d x *
        primaryTaylor_cutMonomial A.cutoff (fun a => (t a).val) ((ρ:ℝ),off x)
      ∀ (A₀ : Bx → ℝ) (W : U → Bx → ℝ) (P : ℝ), (∀ t,0≤A₀ t) → (∀ u t,0≤W u t) → 0≤P →
      (∀ t x, x ∈ Z₀ → ForcingJet J v univ {x} (kernel t) (A₀ t/(1+‖off x‖)^(Q+2))) →
      (∀ x ∈ Z₀, (ρ:ℝ) • off x ∈ tsupport A.cutoff → segment ℝ (z p) x⊆O ∧
        (∀ y ∈ segment ℝ (z p) x, ∀ k≤Q, (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian «G») y‖≤P) ∧
        ∀ u t ri, WeightedJetBound (Q+1) b (segment ℝ (z p) x) (row u t ri) (W u t)) →
      let cost := (∑ u : U, ∑ t : Bx, 2*mass u*((2:ℝ)^J*A₀ t*W u t))*h^(Q+1)
      ∀ im, ForcingJet J v O Z₀ (err im) cost ∧
        ForcingJet J v O Z₀ (primaryLowered «G» (err im)) (μ*((2^(Q+1)+2^Q)*P*cost)) := by
  classical
  intro U cap Bx rows grade shift h mark coeff row regular A mEq coord gEq pEq target window
    B off θ V err mass kernel A₀ W P hA hW hP carrier table cost
  have bp : 0<buf p := by rw [wb]; exact b.property
  let term (u : U) (t : Bx) := nativeMarkedProductTerm (coeff u t) (kernel t) (mass u) Q (z p)
  have expansion := nativeTaylor_material_error_expansion basis j μ «G» frame strength H ξ fs «D» Q T z buf weight
    p hp hs pd bp d ρ vs same degree site i (fun u t a => (regular u t a).contDiffAt (op.mem_nhds center))
    A mEq coord gEq pEq target window
  let C (u : U) (t : Bx) := mass u*((2:ℝ)^J*A₀ t*(W u t*h^(Q+1)))
  let L (u : U) (t : Bx) := mass u*((2:ℝ)^J*A₀ t*((2^(Q+1)+2^Q)*(μ*P)*(W u t*h^(Q+1))))
  have parts (u : U) (t : Bx) (ci ri : Bool) :
      ForcingJet J v O Z₀ (term u t ci ri) (C u t) ∧ ForcingJet J v O Z₀ (primaryLowered «G» (term u t ci ri)) (L u t) := by
    have sr : ContDiffOn ℝ ∞ (row u t ri) O :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (criticalDim n) => ℝ)).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr (fun a => (primaryQuadrature ri).contDiff.comp_contDiffOn (regular u t a)))
    have contract : ‖primaryQuadrature ci‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      rw [one_mul]
      cases ci
      · exact Complex.abs_re_le_norm t
      · exact Complex.abs_im_le_norm t
    have hm₀ : 0≤mass u := by
      dsimp only [mass,h]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (div_nonneg d.property.le bp.le) _) (pow_nonneg d.property.le _))
    have f := markedReceiverRow_carrier_lowered_jets basis j μ hm «G» frame strength H ξ (fs.get u.1) «D» p u.2
      (boundedMomentExponent cap t) (primaryQuadrature ri) (primaryQuadrature ci) contract b d v db b1 vd
      Q J order (z p) O Z₀ op inside sg inj normal A.cutoff A.compactCutoff A.smoothCutoff ρ
      (mass u) hm₀ (A₀ t) P (W u t) (hA t) hP (hW u t) sr
      (fun x hx => by simpa only [boundedMomentExponent_apply,kernel,off] using carrier t x hx)
      (fun x hx live => ⟨(table x hx live).1,(table x hx live).2.2 u t ri,(table x hx live).2.1⟩)
    have termEq : term u t ci ri = fun y => mass u • (primaryQuadrature ci (kernel t y) •
        (row u t ri y - frechetTaylor (row u t ri) Q (z p) (y-z p))) := by
      funext y
      rfl
    rw [termEq]
    simpa only [C,L,h,wb,kernel,off,row,coeff,rows,boundedMomentExponent_apply] using f
  have jets := nativeMarked_quadrature_sum «G» term err expansion J v O Z₀ op inside C L parts
  have cp : (∑ u : U, ∑ t : Bx, (C u t+C u t))=cost := by
    simp only [cost,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [C]
    ring
  have lp : (∑ u : U, ∑ t : Bx, (L u t+L u t))=μ*((2^(Q+1)+2^Q)*P*cost) := by
    simp only [cost,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [L]
    ring
  simpa only [cp,lp] using jets

end NativeMarkedSum

section MarkedCoefficientGeometry

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial

variable {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {k : ℕ}

/-- The installed first-jet floor pays the tangent inverse at the same width
as the divided Hessian. These two fields determine the entire constant-covector
Christoffel stress, including its zeroth and all spatial derivative orders. -/
private theorem tangent_and_constant_stress_exact_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (cG G₀ H : ℝ) (hc : 0<cG) (hg : 0≤G₀) (hH : 0≤H) :
    let R := (2:ℝ)^N*G₀*GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let C := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*H)
    0≤R ∧ 0≤C ∧ ∀ (b : Pos) (μ : ℝ), 0<μ → μ≤1 →
      ∀ («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O Z : Set X),
      IsOpen O → Z⊆O → ∀ R₀ R_B F₀ E₀ : ℝ,
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₀ →
      ForcingJet N b O Z (ShapeResponse.rawHessian «G») H →
      ForcingJet N b O Z (fun x => freeGramRightInverse (fderiv ℝ «G» x)) R ∧
      ∀ a : X, ForcingJet N b O Z (homogeneousStress j «G» (fun _ => a)) (C*‖a‖) := by
  intro R C
  have hr : 0≤R := mul_nonneg (mul_nonneg (by positivity) hg)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) _)
  refine ⟨hr,mul_nonneg (norm_nonneg (integerFeedbackStressRead j)) (mul_nonneg (mul_nonneg (by positivity) hr) hH),?_⟩
  intro b μ _ _ «G» frame strength O Z op inside R₀ R_B F₀ E₀ geo raw
  let A := fderiv ℝ «G»
  let Riesz := fun x => freeGramRightInverse (A x)
  have sA : ContDiffOn ℝ ∞ A O := geo.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨reg,paid⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets_on_samples
    A O Z op inside sA geo.immersion N b cG G₀ b.property hc hg geo.gram (fun t ht x hx => by
      rw [norm_iteratedFDeriv_fderiv]
      exact geo.position t ht x hx)
  have jet : ForcingJet N b O Z Riesz R := ⟨reg,reg.of_le (by simp),hr,paid⟩
  refine ⟨jet,?_⟩
  intro a
  let eval : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y a
  have hEval : ‖eval‖≤‖a‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun M => (M.le_opNorm a).trans_eq (mul_comm _ _))
  let dual : Y →L[ℝ] StrongDual ℝ Y := innerSL ℝ
  have hDual : ‖dual‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by
    change ‖InnerProductSpace.toDual ℝ Y y‖ ≤ 1*‖y‖
    rw [LinearIsometryEquiv.norm_map,one_mul])
  have pole := (ForcingJet.linear op inside dual ((ForcingJet.linear op inside eval jet).increase
    (mul_le_mul_of_nonneg_right hEval hr))).increase
    (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hr) hDual)
  have raised := transport_postcompose_jet X (V := Y) (W := ℝ) op inside pole
  have product := funded_clm_comp_jet op inside raised raw
  have price := ForcingJet.neg op inside (ForcingJet.linear op inside (integerFeedbackStressRead j) product)
  apply ForcingJet.congr op inside (price.increase (le_of_eq (by dsimp only [C]; ring)))
  intro x hx
  have same : packetLeviCivitaForm «G» (fun _ => a) x =
      (-2:ℝ) • ((ContinuousLinearMap.compL ℝ X Y ℝ (dual (Riesz x a))).comp (ShapeResponse.rawHessian «G» x)) := by
    ext u w
    have read := increments_hessian_pairing_gram_normal «G» x u w a (0:Y) (geo.immersion x hx) (by simp)
    change inner ℝ (ShapeResponse.rawHessian «G» x u w) (Riesz x a+0) =
      inner ℝ (primaryChristoffel «G» x u w) a+inner ℝ (primaryNormalHessian «G» x u w) 0 at read
    simp only [add_zero,inner_zero_right] at read
    change inner ℝ (fderiv ℝ (fun _ : X => a) x u) w + inner ℝ (fderiv ℝ (fun _ : X => a) x w) u-
      2*inner ℝ (primaryChristoffel «G» x u w) a = (-2)*inner ℝ (Riesz x a) (ShapeResponse.rawHessian «G» x u w)
    have dc : fderiv ℝ (fun _ : X => a) x = 0 := (hasFDerivAt_const (𝕜:=ℝ) a x).fderiv
    simp only [dc,ContinuousLinearMap.zero_apply,inner_zero_left,zero_add,zero_sub,←read]
    rw [real_inner_comm (Riesz x a)]
    ring
  change (1/2:ℝ) • integerFeedbackStressRead j (packetLeviCivitaForm «G» (fun _ => a) x) = _
  rw [same,map_smul,smul_smul]
  norm_num <;> rfl

theorem PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (cG G₀ H : ℝ) (hc : 0<cG) (hg : 0≤G₀) (hH : 0≤H) :
    ∃ R C : ℝ, 0≤R ∧ 0≤C ∧ ∀ (b : Pos) (μ : ℝ), 0<μ → μ≤1 →
      ∀ («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O Z : Set X),
      IsOpen O → Z⊆O → ∀ R₀ R_B F₀ E₀ : ℝ,
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₀ →
      ForcingJet N b O Z (ShapeResponse.rawHessian «G») H →
      ForcingJet N b O Z (fun x => freeGramRightInverse (fderiv ℝ «G» x)) R ∧
      ∀ a : X, ForcingJet N b O Z (homogeneousStress j «G» (fun _ => a)) (C*‖a‖) := by
  have bought := tangent_and_constant_stress_exact_price (k:=k) j N cG G₀ H hc hg hH
  let R := (2:ℝ)^N*G₀*GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let C := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*H)
  exact ⟨R,C,bought⟩

/-- The native constant-stress price keeps all geometric powers explicit. -/
def constantStressPositionPrice (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (cG G₀:ℝ) : ℝ :=
  let R := (2:ℝ)^N*G₀*GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*G₀)

/-- The observation order itself buys the needed raw Hessian, keeping the
single width loss explicit in the connection price. The common multiplier
is fixed before the width and chart are chosen. -/
theorem PhysicalSourceRowGeometry.constant_stress_jets_from_position_exact
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (cG G₀ : ℝ) (hc : 0<cG) (hg : 0≤G₀) :
    let C:=constantStressPositionPrice j N cG G₀
    0≤C ∧ ∀ (b : Pos) (μ : ℝ), 0<μ → μ≤1 →
      ∀ («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O Z : Set X),
      IsOpen O → Z⊆O → ∀ R₀ R_B F₀ E₀ : ℝ,
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b (N+1) cG G₀ R₀ R_B F₀ E₀ →
      ∀ a : X, ForcingJet N b O Z (homogeneousStress j «G» (fun _ => a)) (C*‖a‖/(b:ℝ)) := by
  intro C
  have early := tangent_and_constant_stress_exact_price (k:=k) j N cG G₀ G₀ hc hg hg
  refine ⟨early.2.1,?_⟩
  intro b μ positive unit «G» frame strength O Z op inside R₀ R_B F₀ E₀ geo a
  have hH : 0≤G₀/(b:ℝ) := div_nonneg hg b.property.le
  have dg : ContDiffOn ℝ ∞ (fderiv ℝ «G») O := geo.smooth.fderiv_of_isOpen op (by simp)
  have hess : ForcingJet N b O Z (ShapeResponse.rawHessian «G») (G₀/(b:ℝ)) := by
    change ForcingJet N b O Z (fderiv ℝ (fderiv ℝ «G»)) (G₀/(b:ℝ))
    apply ForcingJet.derivative op dg hH
    intro k hk x hx
    apply (le_div_iff₀ b.property).2
    calc
      _ = (b:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1+1) «G» x‖ := by
        rw [norm_iteratedFDeriv_fderiv,pow_succ]; ring
      _ ≤ _ := geo.position (k+1) (by omega) x hx
  have bought := (tangent_and_constant_stress_exact_price (k:=k)
    j N cG G₀ (G₀/(b:ℝ)) hc hg hH).2.2 b μ positive unit «G» frame strength O Z op inside
      R₀ R_B F₀ E₀ (geo.lower (Nat.le_succ _)) hess
  refine (bought.2 a).increase (le_of_eq ?_)
  dsimp only [C,constantStressPositionPrice]
  ring


theorem PhysicalSourceRowGeometry.constant_stress_jets_from_position
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (cG G₀ : ℝ) (hc : 0<cG) (hg : 0≤G₀) :
    ∃ C : ℝ,0≤C ∧ ∀ (b : Pos) (μ : ℝ), 0<μ → μ≤1 →
      ∀ («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O Z : Set X),
      IsOpen O → Z⊆O → ∀ R₀ R_B F₀ E₀ : ℝ,
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b (N+1) cG G₀ R₀ R_B F₀ E₀ →
      ∀ a : X, ForcingJet N b O Z (homogeneousStress j «G» (fun _ => a)) (C*‖a‖/(b:ℝ)) :=
  ⟨constantStressPositionPrice j N cG G₀,
    PhysicalSourceRowGeometry.constant_stress_jets_from_position_exact (k:=k) j N cG G₀ hc hg⟩

/-- The Gram inverse majorant loses only the two actual inverse powers
of the fixed carrier scale. Multiplying by the two original map jets
cancels that loss, including the base term of the majorant. -/
private theorem scaled_slowInverseMajorant_bound (N:ℕ) {s b M:ℝ}
    (hs:0<s) (hunit:s≤1) (hb:0≤b) (hM:0≤M) :
    s^2*GlobalEmbedding.Continuation.slowInverseMajorant (b/s^2) (s^2*M) N≤
      GlobalEmbedding.Continuation.slowInverseMajorant b M N := by
  have hp:0<s^2:=sq_pos_of_pos hs
  have sm:s^2≤1:=pow_le_one₀ hs.le hunit _
  induction N with
  | zero =>
    simp only [GlobalEmbedding.Continuation.slowInverseMajorant]
    calc
      _=s^2+b:=by field_simp [hp.ne'] <;> ring
      _≤1+b:=add_le_add_right sm _
  | succ N ih =>
    let A:=GlobalEmbedding.Continuation.slowInverseMajorant (b/s^2) (s^2*M) N
    let B:=GlobalEmbedding.Continuation.slowInverseMajorant b M N
    have aNN:0≤A:=GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (div_nonneg hb hp.le)
      (mul_nonneg hp.le hM) N
    simp only [GlobalEmbedding.Continuation.slowInverseMajorant]
    change s^2*(A+(4:ℝ)^N*A^2*(s^2*M))≤B+(4:ℝ)^N*B^2*M
    calc
      _=s^2*A+(4:ℝ)^N*(s^2*A)^2*M:=by ring
      _≤_:=add_le_add ih (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp.le aNN) ih _) (by positivity)) hM)

theorem constantStressPositionPrice_scaled (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) {s cG G₀:ℝ}
    (hs:0<s) (unit:s≤1) (hc:0<cG) :
    constantStressPositionPrice j N (s^2*cG) (s*G₀)≤constantStressPositionPrice j N cG G₀ := by
  have inverse:(s^2*cG)⁻¹=cG⁻¹/s^2:=by
    field_simp [hs.ne',hc.ne'] <;> ring
  have top:(2:ℝ)^N*(s*G₀)^2=s^2*((2:ℝ)^N*G₀^2):=by ring
  have bound:=scaled_slowInverseMajorant_bound N hs unit (inv_nonneg.mpr hc.le)
    (show 0≤(2:ℝ)^N*G₀^2 from by positivity)
  simp only [constantStressPositionPrice,inverse,top]
  let a:=‖integerFeedbackStressRead j‖*(2:ℝ)^N*(2:ℝ)^N*G₀^2
  have actual:=mul_le_mul_of_nonneg_left bound (show 0≤a from by dsimp only [a]; positivity)
  exact (le_of_eq (by dsimp only [a]; ring)).trans (actual.trans_eq (by dsimp only [a]; ring))

/-- Pay the original chart's stress before selecting its physical carrier
scale. No new map is chosen: only the price of the same stress is enlarged,
and the single observation-width loss remains explicit. -/
theorem PhysicalSourceRowGeometry.constant_stress_jets_from_prepaid_scale
    (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (cG G₀:ℝ) (hc:0<cG) (hg:0≤G₀) :
    let C:=constantStressPositionPrice j N cG G₀
    0≤C ∧ ∀ (s:ℝ),0<s→s≤1→∀ (b:Pos) (μ:ℝ),0<μ→μ≤1→
      ∀ (G:X→Y) (frame:X→E k→L[ℝ]Y) (strength:X→E k→L[ℝ]E k) (O Z:Set X),
      IsOpen O→Z⊆O→∀ R₀ R_B F₀ E₀:ℝ,
      PhysicalSourceRowGeometry j μ G frame strength O Z b b (N+1) (s^2*cG) (s*G₀) R₀ R_B F₀ E₀→
      ∀ a:X,ForcingJet N b O Z (homogeneousStress j G (fun _=>a)) (C*‖a‖/(b:ℝ)) := by
  intro C
  refine ⟨(PhysicalSourceRowGeometry.constant_stress_jets_from_position_exact (k:=k) j N cG G₀ hc hg).1,?_⟩
  intro s hs hOne b μ μPos μOne G frame strength O Z op inside R₀ R_B F₀ E₀ geo a
  have same:=(PhysicalSourceRowGeometry.constant_stress_jets_from_position_exact (k:=k) j N (s^2*cG) (s*G₀)
    (mul_pos (sq_pos_of_pos hs) hc) (mul_nonneg hs.le hg)).2 b μ μPos μOne G frame strength O Z
    op inside R₀ R_B F₀ E₀ geo a
  exact same.increase (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (constantStressPositionPrice_scaled j N hs hOne hc) (norm_nonneg a)) b.property.le)

#print axioms constantStressPositionPrice_scaled
#print axioms PhysicalSourceRowGeometry.constant_stress_jets_from_prepaid_scale

theorem PhysicalSourceRowGeometry.tangent_and_constant_stress_jets
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (cG G₀ H : ℝ) (hc : 0<cG) (hg : 0≤G₀) (hH : 0≤H) :
    ∃ R C : ℝ, 0≤R ∧ 0≤C ∧ ∀ (b : Pos) (μ : ℝ), 0<μ → μ≤1 →
      ∀ («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O Z : Set X),
      IsOpen O → Z⊆O → ∀ R₀ R_B F₀ E₀ : ℝ,
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₀ →
      ForcingJet N b O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H →
      ForcingJet N b O Z (fun x => freeGramRightInverse (fderiv ℝ «G» x)) R ∧
      ∀ a : X, ForcingJet N b O Z (homogeneousStress j «G» (fun _ => a)) (C*‖a‖) := by
  obtain ⟨R,C,hr,hc',pay⟩ := PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw (k:=k) j N cG G₀ H hc hg hH
  refine ⟨R,C,hr,hc',?_⟩
  intro b μ hm small «G» frame strength O Z op inside R₀ R_B F₀ E₀ geo hess
  apply pay b μ hm small «G» frame strength O Z op inside R₀ R_B F₀ E₀ geo
  have fee : |μ| * H≤H := by rw [abs_of_pos hm]; exact mul_le_of_le_one_left hH small
  apply ForcingJet.congr op inside ((ForcingJet.scale op inside μ hess).increase fee)
  intro x _
  simp [Pi.smul_apply,smul_smul,hm.ne']

private theorem transport_lower_slot {A : Type*} (a b c d : A) (s : Fin 3) (low : s.val ≠ 2) :
    (![a,b,c] : Fin 3 → A) s = ![a,b,d] s := by
  fin_cases s
  · rfl
  · rfl
  · exact (low rfl).elim

private theorem marked_stress_read_lower_eq
    (j : S ≃ₗ[ℝ] SymmetricSquare X) («G» G' : X → Y)
    (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (col : Fin n → MvPolynomial (Fin n) ℂ) (x x' : X)
    (slot : Fin 3) (lower : slot.val ≠ 2) :
    marked_stress_read j «G» H ξ col x slot =
      marked_stress_read j G' H ξ col x' slot := by
  apply LinearMap.ext
  intro v
  let row := fun (_ : X) (_ : Unit) => v
  let T₀ := physicalStressArrays j (fun _ : X => (0:Y)) row ξ
  let a := MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (T₀.carrier 0 () i) * col i
  let b := ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => T₀.direction t 0) l () i) *
    envelopeRow 1 (whitenedHessian H) l (col i)
  let c (g : X → Y) (u : X) := ∑ i, MvPolynomial.C ((physicalStressArrays j g row ξ).connection u () i) * col i
  exact transport_lower_slot a b (c «G» x) (c G' x') slot lower

set_option maxHeartbeats 1400000 in
/-- Price a coefficient of the original polynomial through its actual Riesz
lift. The two lower grades have a constant material covector. At grade two,
the varying covectors are exactly the Christoffel stresses of the coordinate
vectors. Only numeric readings of the single normalized column remain. -/
theorem markedReceiverRow_actual_coefficient_jet
    {Z : Type*} [Fintype τ] (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (col : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (p : Z) (slot : Fin 3)
    (e : Fin n →₀ ℕ) (read : ℂ →L[ℝ] ℝ) (N : ℕ) (b : Pos) (O Z₀ : Set X)
    (op : IsOpen O) (inside : Z₀⊆O) (R C B : ℝ)
    (right : ForcingJet N b O Z₀ (fun x => freeGramRightInverse (fderiv ℝ «G» x)) R)
    (christoffel : ∀ a : X, ForcingJet N b O Z₀ (homogeneousStress j «G» (fun _ => a)) (C*‖a‖))
    (synthesis : ForcingJet N b O Z₀ (normalSynthesisMap j μ «G» frame strength) B) :
    let rebase := marked_rebase_linear («D»+1) (normalizedPhysicalMatrix (H p))
    let extract := read.toLinearMap.comp (((MvPolynomial.lcoeff ℂ e).comp rebase).restrictScalars ℝ)
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    let a := fun i => extract (col p i)
    let tangent := if slot.val=2 then ∑ i, a i • e₀ i else 0
    let fixed := (extract.comp (marked_stress_read j (fun _ => (0:Y)) (H p) (ξ p) (col p) 0 slot)).toContinuousLinearMap
    let amount := if slot.val=2 then ∑ i, |a i| * (C*‖e₀ i‖) else ‖fixed‖
    let f := fun y => (WithLp.toLp 2 (fun t =>
      read ((markedReceiverRow basis j μ «G» frame strength H ξ col «D» t slot (p,y)).coeff e)) : Y)
    ForcingJet N b O Z₀ f ((2:ℝ)^N*B*amount+|μ| * (‖tangent‖*R)) := by
  intro rebase extract e₀ a tangent fixed amount f
  let cov := fun x => (extract.comp (marked_stress_read j «G» (H p) (ξ p) (col p) x slot)).toContinuousLinearMap
  have last (x : X) (v : S) :
      marked_stress_read j «G» (H p) (ξ p) (col p) x (2:Fin 3) v =
        ∑ i, homogeneousStress j «G» (fun _ => e₀ i) x v • col p i := by
    have scale (r : ℝ) (g : MvPolynomial (Fin n) ℂ) : r • g = MvPolynomial.C (r:ℂ)*g := by
      rw [←IsScalarTower.algebraMap_smul ℂ r g,smul_eq_C_mul] <;> rfl
    change (∑ i : Fin n,
      MvPolynomial.C ((homogeneousStress j «G» (fun _ => e₀ i) x v : ℝ) : ℂ) *
        col p i) =
      ∑ i : Fin n, homogeneousStress j «G» (fun _ => e₀ i) x v • col p i
    exact Finset.sum_congr rfl (fun i _ => (scale _ _).symm)
  have receive : ForcingJet N b O Z₀ cov amount := by
    by_cases quadratic : slot.val=2
    · have eqSlot : slot=(2:Fin 3) := Fin.ext quadratic
      let t := fun (i : Fin n) => a i • homogeneousStress j «G» (fun _ => e₀ i)
      have table := ForcingJet.sum op inside Finset.univ t (fun i => |a i| * (C*‖e₀ i‖))
        (fun i _ => ForcingJet.scale op inside (a i) (christoffel (e₀ i)))
      rw [show amount = ∑ i, |a i| * (C*‖e₀ i‖) from if_pos quadratic]
      apply ForcingJet.congr op inside table
      intro x _
      ext v
      change extract (marked_stress_read j «G» (H p) (ξ p) (col p) x slot v) = _
      rw [eqSlot,last,map_sum,ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      change extract (homogeneousStress j «G» (fun _ => e₀ i) x v • col p i) =
        a i*homogeneousStress j «G» (fun _ => e₀ i) x v
      rw [map_smul]
      exact mul_comm _ _
    · rw [show amount=‖fixed‖ from if_neg quadratic]
      apply ForcingJet.congr op inside (ForcingJet.const fixed)
      intro x _
      exact congrArg
        (fun L : S →ₗ[ℝ] MvPolynomial (Fin n) ℂ =>
          (extract.comp L).toContinuousLinearMap)
        (marked_stress_read_lower_eq j «G» (fun _ => (0 : Y))
          (H p) (ξ p) (col p) x 0 slot quadratic)
  have lift := transport_apply_jet op inside synthesis receive
  let value : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y tangent
  have contract : ‖value‖≤‖tangent‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun T => (T.le_opNorm tangent).trans_eq (mul_comm _ _))
  have tangential := ForcingJet.scale op inside μ ((ForcingJet.linear op inside value right).increase
    (mul_le_mul_of_nonneg_right contract right.budget.2.1))
  apply ForcingJet.congr op inside (ForcingJet.add op inside lift tangential)
  intro x _
  exact markedReceiverRow_coefficient_lifts basis j μ «G» frame strength H ξ col «D» p slot e read x

private theorem transport_fixed_weight_sum {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ω : Set P} {col : P → Fin n → MvPolynomial (Fin n) ℂ} (sc : SmoothColumnOn Ω col)
    (c : Fin n → MvPolynomial (Fin n) ℂ) :
    SmoothCoefficientsOn Ω (fun p => ∑ i, c i * col p i) :=
  SmoothCoefficientsOn.sum Finset.univ (fun i p => c i * col p i) fun i _ =>
    (SmoothCoefficientsOn.const (c i)).mul (sc i)

private theorem marked_material_inputs_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ω : Set P) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (col : P → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (slot : Fin 3) (e : Fin n →₀ ℕ)
    (read : ℂ →L[ℝ] ℝ) (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p => H p a l) Ω)
    (sξ : ContDiffOn ℝ ∞ ξ Ω) (sc : SmoothColumnOn Ω col)
    (symm : ∀ p ∈ Ω,(H p).transpose=H p) (pos : ∀ p ∈ Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) :
    let rebase := fun p => marked_rebase_linear («D»+1) (normalizedPhysicalMatrix (H p))
    let extract := fun p => read.toLinearMap.comp (((MvPolynomial.lcoeff ℂ e).comp (rebase p)).restrictScalars ℝ)
    (∀ i, ContDiffOn ℝ ∞ (fun p => extract p (col p i)) Ω) ∧
      ContDiffOn ℝ ∞ (fun p => ((extract p).comp
        (marked_stress_read j (fun _ => (0:Y)) (H p) (ξ p) (col p) 0 slot)).toContinuousLinearMap) Ω := by
  intro rebase extract
  have root := (nativeRoot_material_entries H Ω sH symm pos).1
  have wh := whitenedHessian_material_entries H Ω sH symm pos
  have take {f : P → MvPolynomial (Fin n) ℂ} (reg : SmoothCoefficientsOn Ω f) :
      ContDiffOn ℝ ∞ (fun p => extract p (f p)) Ω :=
    read.contDiff.comp_contDiffOn ((rebasePolynomial_smooth Ω («D»+1) (fun p => normalizedPhysicalMatrix (H p)) f
      (fun l i => contDiffOn_const.mul (root l i)) reg) e)
  refine ⟨fun i => take (sc i),?_⟩
  apply contDiffOn_clm_apply.mpr
  intro t
  apply take
  have pc {g : P → ℂ} (reg : ContDiffOn ℝ ∞ g Ω) :
      SmoothCoefficientsOn Ω (fun p => (MvPolynomial.C (g p) : MvPolynomial (Fin n) ℂ)) := by
    simpa only [smul_eq_C_mul,mul_one] using SmoothCoefficientsOn.scale reg
      (SmoothCoefficientsOn.const (1:MvPolynomial (Fin n) ℂ))
  let E₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let row := fun (_ : X) (_ : Unit) => t
  have car (i : Fin n) : ContDiffOn ℝ ∞ (fun p => physicalKernelSymbol j row (ξ p) 0 () i) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (sξ.clm_apply contDiffOn_const)
  have dir (i l : Fin n) : ContDiffOn ℝ ∞ (fun p => directionChange (nativeRoot (H p))
      (fun v => physicalKernelSymbol j row (InnerProductSpace.toDual ℝ X (E₀ v)) 0) l () i) Ω :=
    ContDiffOn.sum (s := Finset.univ) fun v _ => (Complex.ofRealCLM.contDiff.comp_contDiffOn (root l v)).mul contDiffOn_const
  fin_cases slot
  · exact (SmoothCoefficientsOn.const (MvPolynomial.C Complex.I)).mul
      (SmoothCoefficientsOn.sum Finset.univ _ fun i _ => (pc (car i)).mul (sc i))
  · exact SmoothCoefficientsOn.sum Finset.univ _ fun l _ =>
      SmoothCoefficientsOn.sum Finset.univ _ fun i _ => (pc (dir i l)).mul
        (materialEnvelope_regular Ω (fun p => whitenedHessian (H p)) _ wh (sc i) l)
  · let c (i : Fin n) : MvPolynomial (Fin n) ℂ :=
      MvPolynomial.C (physicalConnectionMatrix j (fun _ : X => (0:Y)) row (0 : X) () i)
    exact transport_fixed_weight_sum sc c

/-- Purchase one bound for all real and imaginary marked coefficients on the
fixed compact material menu. The purchase precedes the reference, slope,
buffer width, transported normal frame and observing set. -/
theorem exists_marked_material_buffer_jet_price
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype τ]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X) (N «D» : ℕ)
    (K Ω : Set P) (ck : IsCompact K) (opΩ : IsOpen Ω) (within : K⊆Ω)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X) (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs,SmoothColumnOn Ω f) (symm : ∀ p ∈ Ω,(H p).transpose=H p)
    (pos : ∀ p ∈ Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (cG G₀ H₀ E₀ : ℝ) (cg : 0<cG) (gg : 0≤G₀) (hh : 0≤H₀) (ee : 0≤E₀) :
    let cap := n*(«D»+1)
    ∃ W≥(0:ℝ), ∀ (b : Pos) (μ : ℝ), 0<μ → μ≤1 → ∀ («G» : X → Y)
      (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O Z : Set X), IsOpen O → Z⊆O →
      ∀ R₀ R_B F₀ E₁ : ℝ, PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₁ →
      ForcingJet N b O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H₀ →
      ForcingJet N b O Z (normalSynthesisMap j μ «G» frame strength) E₀ →
      ∀ p∈K, ∀ u : Fin fs.length × Fin 3, ∀ t : Fin n → Fin (cap+1), ∀ ri : Bool, ForcingJet N b O Z
        (fun y => (WithLp.toLp 2 (fun a => primaryQuadrature ri
          ((markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) «D» a u.2 (p,y)).coeff
            (boundedMomentExponent cap t))) : Y)) W := by
  classical
  intro cap
  let U := Fin fs.length × Fin 3
  let T := Fin n → Fin (cap+1)
  let I := U × T × Bool
  let rebase := fun p => marked_rebase_linear («D»+1) (normalizedPhysicalMatrix (H p))
  let extract (a : I) (p : P) := (primaryQuadrature a.2.2).toLinearMap.comp
    (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap a.2.1)).comp (rebase p)).restrictScalars ℝ)
  let val (a : I) (i : Fin n) (p : P) := extract a p (fs.get a.1.1 p i)
  let fixed (a : I) (p : P) := ((extract a p).comp (marked_stress_read j (fun _ => (0:Y))
    (H p) (ξ p) (fs.get a.1.1 p) 0 a.1.2)).toContinuousLinearMap
  have reg (a : I) := marked_material_inputs_smooth Ω j H ξ (fs.get a.1.1) «D» a.1.2
    (boundedMomentExponent cap a.2.1) (primaryQuadrature a.2.2) sH sξ (sc _ (fs.get_mem a.1.1)) symm pos
  obtain ⟨V,hV,vals⟩ := exists_compact_coefficient_jet_price (fun _ : I × Fin n => K) (fun _ => ck)
    (fun i p => val i.1 i.2 p) (fun i p hp => ((reg i.1).1 i.2).contDiffAt (opΩ.mem_nhds (within hp))) 0 0
  obtain ⟨B,hB,fix⟩ := exists_compact_coefficient_jet_price (fun _ : I => K) (fun _ => ck) fixed
    (fun i p hp => (reg i).2.contDiffAt (opΩ.mem_nhds (within hp))) 0 0
  obtain ⟨R,C,hr,hc,geometry⟩ := PhysicalSourceRowGeometry.tangent_and_constant_stress_jets
    (k:=k) j N cG G₀ H₀ cg gg hh
  let basis₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let amount := ∑ i : Fin n, V*‖basis₀ i‖
  have ha : 0≤amount := Finset.sum_nonneg (fun i _ => mul_nonneg hV (norm_nonneg _))
  refine ⟨(2:ℝ)^N*E₀*max B (C*amount)+amount*R,by positivity,?_⟩
  intro b μ hm h1 «G» frame strength O Z op inside R₀ R_B F₀ E₁ geo hess synthesis p hp u t ri
  let i : I := (u,t,ri)
  have price (a : Fin n) : |val i a p| ≤ V := by
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using vals (i,a) 0 le_rfl p hp
  have constPrice : ‖fixed i p‖≤B := by
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using fix i 0 le_rfl p hp
  have sumCost : (∑ a : Fin n, |val i a p| * ‖basis₀ a‖) ≤ amount :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (price a) (norm_nonneg _)
  have tCost : ‖(if u.2.val=2 then ∑ a, val i a p • basis₀ a else 0 : X)‖ ≤ amount := by
    split_ifs
    · exact (norm_sum_le ..).trans (by simpa only [norm_smul,Real.norm_eq_abs] using sumCost)
    · simpa only [norm_zero] using ha
  have nCost : (if u.2.val=2 then ∑ a, |val i a p| * (C*‖basis₀ a‖) else ‖fixed i p‖) ≤ max B (C*amount) := by
    split_ifs
    · apply le_trans _ (le_max_right _ _)
      calc
        _ = C*∑ a, |val i a p| * ‖basis₀ a‖ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left sumCost hc
    · exact constPrice.trans (le_max_left _ _)
  obtain ⟨right,stress⟩ := geometry b μ hm h1 «G» frame strength O Z op inside R₀ R_B F₀ E₁ geo hess
  apply (markedReceiverRow_actual_coefficient_jet basis j μ «G» frame strength H ξ (fs.get u.1) «D» p u.2
    (boundedMomentExponent cap t) (primaryQuadrature ri) N b O Z op inside R C E₀ right stress synthesis).increase
  apply add_le_add (mul_le_mul_of_nonneg_left nCost (by positivity))
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hr) (by rwa [abs_of_pos hm])).trans
    (mul_le_mul_of_nonneg_right tCost hr)

/-- Pay the actual frozen material error from the installed geometry on a set
containing its live segments. All Taylor coefficients and Gaussian moments
are purchased on the original compact menu before choosing the buffer or
the smoothed reference. -/
theorem exists_nativeTaylor_material_lowered_price
    {P «ι» : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype τ] [Fintype «ι»]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X) («D» Q J : ℕ) (order : J≤Q)
    (K Ω : Set P) (ck : IsCompact K) (opΩ : IsOpen Ω) (within : K⊆Ω)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X) (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs,SmoothColumnOn Ω f) (symm : ∀ p ∈ Ω,(H p).transpose=H p)
    (pos : ∀ p ∈ Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) (χ : X → ℝ)
    (bounded : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (cG G₀ H₀ E₀ : ℝ) (cg : 0<cG) (gg : 0≤G₀) (hh : 0≤H₀) (ee : 0≤E₀) :
    ∃ fee≥(0:ℝ), ∀ (b : Pos) (μ : ℝ), 0<μ → μ≤1 → ∀ («G» : X → Y)
      (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O Z : Set X), IsOpen O → Z⊆O →
      ∀ R₀ R_B F₀ E₁ : ℝ, PhysicalSourceRowGeometry j μ «G» frame strength O Z b b (Q+1) cG G₀ R₀ R_B F₀ E₁ →
      ForcingJet (Q+1) b O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H₀ →
      ForcingJet (Q+1) b O Z (normalSynthesisMap j μ «G» frame strength) E₀ →
      ∀ (T : NativeMaterialBuffer K Ω) (z : P → X) (buf weight : P → ℝ) (p : P) (hp : p∈K),
      z p ∈ O → ∀ (d ρ v : Pos), buf p=(b:ℝ) → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 → (ρ:ℝ)≤1 →
      ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ), fs.map (fun f => f p)=normalizeHistory (buf p:ℂ) vs →
      (∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree≤«D») →
      ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (Z₀ : Set X), Z₀⊆O →
      let U := Fin fs.length × Fin 3
      let cap := n*(«D»+1)
      let h := (d:ℝ)/buf p
      let rows := fun (u : Fin fs.length × Fin 3) a => markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) «D» a u.2
      let grade := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
      let shift := fun u : Fin fs.length × Fin 3 => u.2.val
      let mark := globalNativeTaylorMark Q cap T rows z grade buf weight ξ H
      ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n cap Q))) (ℝ × P) n,
      A.mark=mark → A.cutoff=χ → A.coordinate=frozenCoordinate → A.grade=nativeSlotGrade (n:=n) cap Q shift →
      A.powers=nativeSlotPowers (J:=U) cap Q →
      ∀ target : primaryCutoffBody (fun y => A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ site.window i,
      let B := (A.material site i (h,p) (z p) d ρ target window).spatialSite
      let off := primaryOffset (z p) d
      let θ := fun x => A.cutoff ((ρ:ℝ) • off x)
      let V := fun im => reconstructedPosition j μ «G»
        (covectorChannel im (pulledPrimary (H p) (symm p (within hp)) (pos p (within hp)) (ξ p) (z p) d vs)) frame strength
      let err := fun im => (if im then B.localImag else B.localReal)-(fun y => θ y • V im y)
      (∀ x∈Z₀,(ρ:ℝ) • off x∈tsupport A.cutoff → segment ℝ (z p) x⊆Z) →
      let E := fee*((d:ℝ)^2*h^(Q+1))
      ∀ im, ForcingJet J v O Z₀ (err im) E ∧
        ForcingJet J v O Z₀ (primaryLowered «G» (err im)) (μ*((2^(Q+1)+2^Q)*H₀*E)) := by
  classical
  let U := Fin fs.length × Fin 3
  let cap := n*(«D»+1)
  let Bx := Fin n → Fin (cap+1)
  obtain ⟨W,hW,rowsPaid⟩ := exists_marked_material_buffer_jet_price (k:=k) basis j (Q+1) «D» K Ω ck opΩ within
    H ξ fs sH sξ sc symm pos cG G₀ H₀ E₀ cg gg hh ee
  choose A₀ hA carrier using fun t : Bx => exists_primaryTaylor_cut_carrier_moment K ck H ξ
    (fun a l => (sH a l).continuousOn.mono within) (sξ.continuousOn.mono within)
    (fun p hp => symm p (within hp)) (fun p hp => pos p (within hp)) χ bounded sχ (fun i => (t i).val) J (Q+2)
  let fee := ∑ _u : U, ∑ t : Bx, 2*((2:ℝ)^J*A₀ t*W)
  have fac (t : Bx) : 0 ≤ (2:ℝ)^J*A₀ t*W := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hA t)) hW
  have nn : 0≤fee := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun t _ => mul_nonneg (by norm_num) (fac t)
  refine ⟨fee,nn,?_⟩
  intro b μ hm h1 «G» frame strength O Z op seen R₀ R_B F₀ E₁ geo hess synth T z buf weight p hp center
    d ρ v wb db b1 fast small vs same degree site i Z₀ inside _ _ h rows grade shift mark
    A eqMark eqCut eqCoord eqGrade eqPowers target window B off θ V err segments E im
  let coeff := fun (u : U) (t : Bx) a y => (rows u a (p,y)).coeff (boundedMomentExponent cap t)
  let row := fun u t ri y => (WithLp.toLp 2 (fun a => primaryQuadrature ri (coeff u t a y)) : Y)
  have table (u : U) (t : Bx) (ri : Bool) : ForcingJet (Q+1) b O Z (row u t ri) W :=
    rowsPaid b μ hm h1 «G» frame strength O Z op seen R₀ R_B F₀ E₁ geo hess synth p hp u t ri
  have reg (u : U) (t : Bx) (a : Fin (criticalDim n)) : ContDiffOn ℝ ∞ (coeff u t a) O := by
    let pr : Y →L[ℝ] ℝ := EuclideanSpace.proj a
    have re := Complex.ofRealCLM.contDiff.comp_contDiffOn (pr.contDiff.comp_contDiffOn (table u t false).smooth)
    have im := Complex.ofRealCLM.contDiff.comp_contDiffOn (pr.contDiff.comp_contDiffOn (table u t true).smooth)
    apply (re.add ((contDiffOn_const (c:=Complex.I)).mul im)).congr
    intro y _
    change coeff u t a y=((coeff u t a y).re:ℂ)+Complex.I*((coeff u t a y).im:ℂ)
    rw [mul_comm Complex.I,Complex.re_add_im]
  have smallD : (d:ℝ)≤1 := db.trans b1
  have vd : (v:ℝ)≤d := fast.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr smallD)])
  have priced := nativeTaylor_material_error_jets basis j μ hm «G» frame strength H ξ fs «D» Q T z buf weight p hp
    (symm p (within hp)) (pos p (within hp)) b d ρ v wb db b1 vd vs same degree site i J order O Z₀ op inside center
    geo.smooth geo.immersion geo.normal reg A eqMark eqCoord eqGrade eqPowers target window A₀ (fun _ _ => W) H₀
    hA (fun _ _ => hW) hh (fun t x _ => by
      simpa only [eqCut] using carrier t p hp (z p) x d v smallD fast ρ ⟨ρ.property.le,small⟩)
    (fun x hx live => ⟨(segments x hx live).trans seen,
      fun y hy k hk => hess.budget.2.2 k (by omega) y (segments x hx live hy),
      fun u t ri => ⟨hW,fun k hk y hy => (table u t ri).budget.2.2 k hk y (segments x hx live hy)⟩⟩) im
  let mass := fun u : U => (d:ℝ)^2*(h^grade u*(d:ℝ)^shift u)
  let cost := (∑ u : U, ∑ t : Bx, 2*mass u*((2:ℝ)^J*A₀ t*W))*h^(Q+1)
  have ratio : 0≤h ∧ h≤1 := by
    change 0≤(d:ℝ)/buf p ∧ (d:ℝ)/buf p≤1
    rw [wb]
    exact ⟨div_nonneg d.property.le b.property.le,(div_le_one b.property).mpr db⟩
  have massPaid (u : U) : mass u≤(d:ℝ)^2 := mul_le_of_le_one_right (sq_nonneg _)
    (mul_le_one₀ (pow_le_one₀ ratio.1 ratio.2) (pow_nonneg d.property.le _) (pow_le_one₀ d.property.le smallD))
  have cash : cost≤E := by
    change _ ≤ fee*((d:ℝ)^2*h^(Q+1))
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ratio.1 _)
    dsimp only [fee]
    simp only [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro t _
    calc
      _ ≤ 2*(d:ℝ)^2*((2:ℝ)^J*A₀ t*W) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (massPaid u) (by norm_num)) (fac t)
      _ = _ := by ring
  exact ⟨priced.1.increase cash,priced.2.increase (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cash (by positivity)) hm.le)⟩

end MarkedCoefficientGeometry

/-- The actual frozen node is projected in the native coordinates of its
forward node. Only the lowered Taylor error loses a wavelength. The undifferentiated
position pairs with the divided Hessian of the same reference. The annular
variation and the forward projection keep their original signs and prices. -/
theorem fixedGaussian_sourceProjection_of_joint_lowered_taylor (S T : FixedGaussianSite n M)
    (chart : T.chart = S.chart) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (outer : X → Y) (u w : X) (m : ℕ) (ell δ : Pos)
    (fast : (δ:ℝ) ≤ ell) (O Z : Set X) (op : IsOpen O) (seen : Z ⊆ O)
    (target : O ⊆ S.chart.target) (L E₀ H price : ℝ) :
    let raw := F ∘ (S.chart.symm : X → M)
    let «G» := (s:ℝ)⁻¹ • raw
    let Δ := S.localReal-outer
    let corr := outer-T.localReal
    ForcingJet (m+1) ell O Z (primaryLowered «G» Δ) (μ*L) →
    ForcingJet m δ O Z Δ E₀ →
    ForcingJet m δ O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H →
    ForcingJet m δ O Z (fun x => T.sourceProjection F ((s:ℝ)*μ) u w x+
      μ⁻¹*incrementsCoordinateMetricVariation «G» corr x u w) price →
    ForcingJet m δ O Z (S.sourceProjection F ((s:ℝ)*μ) u w)
      (price+(2*(L/(ell:ℝ))+(2:ℝ)^(m+1)*H*E₀)*‖u‖*‖w‖) := by
  intro raw «G» Δ corr lower pos hess joint
  let l := primaryLowered «G» Δ
  have l₀ : 0 ≤ L := nonneg_of_mul_nonneg_right lower.budget.2.1 hμ
  have scaled : ForcingJet (m+1) ell O Z (μ⁻¹ • l) L := by
    apply (ForcingJet.scale op seen μ⁻¹ lower).increase
    rw [abs_of_pos (inv_pos.mpr hμ),←mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul]
  have gradient : ForcingJet m ell O Z (fderiv ℝ (μ⁻¹ • l)) (L/(ell:ℝ)) := by
    apply ForcingJet.derivative op scaled.smooth (div_nonneg l₀ ell.property.le)
    intro k hk x hx
    apply (le_div_iff₀ ell.property).mpr
    calc
      _ = (ell:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) (μ⁻¹ • l) x‖ := by rw [pow_succ]; ring
      _ ≤ _ := scaled.budget.2.2 _ (Nat.succ_le_succ hk) x hx
  have grad : ForcingJet m δ O Z (fderiv ℝ (μ⁻¹ • l)) (L/(ell:ℝ)) := by
    simpa only [max_eq_left ((div_le_one ell.property).2 fast),one_pow,one_mul] using
      gradient.change_width (v:=δ) (U':=O) (Z':=Z) (le_refl m) Subset.rfl Subset.rfl
  have evaluate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → X →L[ℝ] V} {B : ℝ}
      (jet : ForcingJet m δ O Z f B) (v : X) : ForcingJet m δ O Z (fun x => f x v) (B*‖v‖) := by
    let eval : (X →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
    have norm : ‖eval‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun a => (a.le_opNorm v).trans_eq (mul_comm _ _))
    exact (ForcingJet.linear op seen eval jet).increase
      ((mul_le_mul_of_nonneg_right norm jet.budget.2.1).trans_eq (mul_comm _ _))
  have pair {g : X → X} {B : ℝ} (jet : ForcingJet m δ O Z g B) (v : X) :
      ForcingJet m δ O Z (fun x => inner ℝ v (g x)) (‖v‖*B) := by
    let read : X →L[ℝ] ℝ := innerSL ℝ v
    have cost : ‖read‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun a => norm_inner_le_norm v a)
    exact (ForcingJet.linear op seen read jet).increase (mul_le_mul_of_nonneg_right cost jet.budget.2.1)
  let I : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have contract : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a => norm_inner_le_norm v a)
  have differential := ForcingJet.add op seen (pair (evaluate grad u) w) (pair (evaluate grad w) u)
  have curvature := ForcingJet.bilinear op seen I contract (evaluate (evaluate hess u) w) pos
  have amount := ForcingJet.add op seen joint (ForcingJet.sub op seen differential (ForcingJet.scale op seen 2 curvature))
  have fee : price+(‖w‖*(L/(ell:ℝ)*‖u‖)+‖u‖*(L/(ell:ℝ)*‖w‖)+
      |(2:ℝ)| * ((2:ℝ)^m*(H*‖u‖*‖w‖)*E₀)) =
      price+(2*(L/(ell:ℝ))+(2:ℝ)^(m+1)*H*E₀)*‖u‖*‖w‖ := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ (2:ℝ) m]
    ring
  apply ForcingJet.congr op seen (amount.increase fee.le)
  intro x hx
  have reg : ContDiffAt ℝ ∞ raw x :=
    (((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn x
      (target hx)).contDiffAt (S.chart.open_target.mem_nhds (target hx)))
  have sG : ContDiffAt ℝ ∞ «G» x := by
    change ContDiffAt ℝ ∞ (fun y ↦ (s:ℝ)⁻¹ • raw y) x
    exact reg.const_smul ((s:ℝ)⁻¹)
  have dr := reg.differentiableAt (by simp)
  have dg := sG.differentiableAt (by simp)
  have dS := S.local_smooth.1.differentiable (by simp) x
  have dT := T.local_smooth.1.differentiable (by simp) x
  have dΔ := (pos.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have dl := (lower.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have corrEq : corr = S.localReal-T.localReal-Δ := by
    funext y
    change outer y-T.localReal y=S.localReal y-T.localReal y-(S.localReal y-outer y)
    abel
  have dc : DifferentiableAt ℝ corr x := by rw [corrEq]; exact (dS.sub dT).sub dΔ
  have dCorr : fderiv ℝ corr x = fderiv ℝ S.localReal x-fderiv ℝ T.localReal x-fderiv ℝ Δ x := by
    rw [corrEq,fderiv_sub (dS.sub dT) dΔ,fderiv_sub dS dT]
  have scaleD : fderiv ℝ raw x = (s:ℝ) • fderiv ℝ «G» x := by
    rw [show fderiv ℝ «G» x = (s:ℝ)⁻¹ • fderiv ℝ raw x from (dr.hasFDerivAt.const_smul _).fderiv,
      smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
  have projected (B : FixedGaussianSite n M) (same : B.chart=S.chart) :
      B.sourceProjection F ((s:ℝ)*μ) u w x = μ⁻¹*incrementsCoordinateMetricVariation «G» B.localReal x u w := by
    have read := primaryGaussianProjection_metric B F smooth ((s:ℝ)*μ) x u w (by simpa only [same] using target hx)
    rw [same] at read
    have dB := B.local_smooth.1.differentiable (by simp) x
    change B.sourceProjection F ((s:ℝ)*μ) u w x = _ at read
    rw [read,show incrementsCoordinateMetricVariation raw B.localReal x u w = _ from
      (increments_inducedMetric_hasDerivAt raw B.localReal x u w dr dB).deriv,
      show incrementsCoordinateMetricVariation «G» B.localReal x u w = _ from
      (increments_inducedMetric_hasDerivAt «G» B.localReal x u w dg dB).deriv,scaleD]
    simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    field_simp [s.property.ne',hμ.ne'] <;> ring
  have vary (f : X → Y) (df : DifferentiableAt ℝ f x) :
      incrementsCoordinateMetricVariation «G» f x u w =
        inner ℝ (fderiv ℝ «G» x u) (fderiv ℝ f x w)+inner ℝ (fderiv ℝ f x u) (fderiv ℝ «G» x w) :=
    (increments_inducedMetric_hasDerivAt «G» f x u w dg df).deriv
  have split : incrementsCoordinateMetricVariation «G» S.localReal x u w =
      incrementsCoordinateMetricVariation «G» T.localReal x u w+
        (incrementsCoordinateMetricVariation «G» Δ x u w+incrementsCoordinateMetricVariation «G» corr x u w) := by
    rw [vary S.localReal dS,vary T.localReal dT,vary Δ dΔ,vary corr dc,dCorr]
    simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
    ring
  have derivative : fderiv ℝ (μ⁻¹ • l) x = μ⁻¹ • fderiv ℝ l x := (dl.hasFDerivAt.const_smul _).fderiv
  change S.sourceProjection F ((s:ℝ)*μ) u w x =
    (T.sourceProjection F ((s:ℝ)*μ) u w x+μ⁻¹*incrementsCoordinateMetricVariation «G» corr x u w)+
    (inner ℝ w (fderiv ℝ (μ⁻¹ • l) x u)+inner ℝ u (fderiv ℝ (μ⁻¹ • l) x w)-
      2*inner ℝ ((μ⁻¹ • ShapeResponse.rawHessian «G») x u w) (Δ x))
  rw [projected S rfl,projected T chart,split,derivative]
  have read := primaryLCPair_eq_covariant «G» Δ u w x dl
  unfold primaryLCPair at read
  rw [show incrementsCoordinateMetricVariation «G» Δ x u w = _ from
    increments_metric_variation_lowered_pairings «G» Δ x u w (sG.of_le (by simp)) dΔ]
  simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (fderiv ℝ l x u) w,real_inner_comm (fderiv ℝ l x w) u]
  unfold l ShapeResponse.rawHessian
  linarith only [congrArg (fun a : ℝ => μ⁻¹*a) read]

theorem fixedGaussian_sourceProjection_of_lowered_taylor (S T : FixedGaussianSite n M)
    (chart : T.chart = S.chart) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (outer : X → Y) (u w : X) (m : ℕ) (ell δ : Pos)
    (fast : (δ:ℝ) ≤ ell) (O Z : Set X) (op : IsOpen O) (seen : Z ⊆ O)
    (target : O ⊆ S.chart.target) (L E₀ H annFee forwardFee : ℝ) :
    let raw := F ∘ (S.chart.symm : X → M)
    let «G» := (s:ℝ)⁻¹ • raw
    let Δ := S.localReal-outer
    let corr := outer-T.localReal
    ForcingJet (m+1) ell O Z (primaryLowered «G» Δ) (μ*L) →
    ForcingJet m δ O Z Δ E₀ →
    ForcingJet m δ O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H →
    ForcingJet m δ O Z (fun x => μ⁻¹*incrementsCoordinateMetricVariation «G» corr x u w) annFee →
    ForcingJet m δ O Z (T.sourceProjection F ((s:ℝ)*μ) u w) forwardFee →
    ForcingJet m δ O Z (S.sourceProjection F ((s:ℝ)*μ) u w)
      (forwardFee+((2*(L/(ell:ℝ))+(2:ℝ)^(m+1)*H*E₀)*‖u‖*‖w‖+annFee)) := by
  intro raw «G» Δ corr lower pos hess annular forward
  have both := fixedGaussian_sourceProjection_of_joint_lowered_taylor S T chart F smooth s μ hμ outer u w m ell δ
    fast O Z op seen target L E₀ H (forwardFee+annFee) lower pos hess (ForcingJet.add op seen forward annular)
  exact both.increase (le_of_eq (by ring))

/-- Spend the reserved two powers of the actual Gaussian width at the
projection. The forward receipt chooses its own neighborhood; the frozen
and annular receipts are restricted to the intersection at the same observer. -/
theorem fixedGaussian_sourceProjection_at_joint_square_reserve (S T : FixedGaussianSite n M)
    (chart : T.chart=S.chart) (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (s : Pos) (μ : ℝ) (hm : 0<μ)
    (outer : X → Y) (x u w : X) (m Q steps : ℕ) (b δ : Pos) (db : (S.width:ℝ)≤b)
    (b1 : (b:ℝ)≤1) (fast : (δ:ℝ)≤(S.width:ℝ)^2) (O : Set X) (op : IsOpen O) (mem : x∈O)
    (target : O⊆S.chart.target) (fee H price : ℝ) (fee0 : 0≤fee) (hH : 0≤H) :
    let d := (S.width:ℝ)
    let θ := d/b
    let ell : Pos := ⟨d^2,pow_pos S.width.property _⟩
    let gain := d^2*θ^steps
    let E := fee*(d^2*θ^(Q+1))
    let «G» := (s:ℝ)⁻¹ • (F ∘ (S.chart.symm : X → M))
    let Δ := S.localReal-outer
    θ^(Q+1)≤θ^steps*d^2 →
    ForcingJet (m+1) ell O {x} Δ E →
    ForcingJet (m+1) ell O {x} (primaryLowered «G» Δ) (μ*((2^(Q+1)+2^Q)*H*E)) →
    ForcingJet m δ O {x} (μ⁻¹ • ShapeResponse.rawHessian «G») H →
    ForcingJet m δ O {x} (fun y => T.sourceProjection F ((s:ℝ)*μ) u w y+
      μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-T.localReal) y u w) (gain*(price*‖u‖*‖w‖)) →
    ForcingJet m δ O {x} (S.sourceProjection F ((s:ℝ)*μ) u w)
      (gain*((price+(2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee)*‖u‖*‖w‖)) := by
  intro d θ ell gain E «G» Δ reserve pos lower hess joint
  have p : ForcingJet m δ O {x} Δ E := by
    simpa only [max_eq_left ((div_le_one ell.property).mpr fast),one_pow,one_mul] using
      pos.change_width (v:=δ) (U':=O) (Z':={x}) (Nat.le_succ _) Subset.rfl Subset.rfl
  have projected := fixedGaussian_sourceProjection_of_joint_lowered_taylor S T chart F smooth s μ hm outer u w
    m ell δ fast O {x} op (singleton_subset_iff.mpr mem) target _ E H _ lower p hess joint
  have dpos : 0<d := S.width.property
  have small : d^2≤1 := pow_le_one₀ dpos.le (db.trans b1)
  have sq : θ^(Q+1)≤gain := reserve.trans_eq (mul_comm _ _)
  have low : E/(ell:ℝ) ≤ fee*gain := by
    calc
      _ = fee*θ^(Q+1) := by change fee*(d^2*θ^(Q+1))/d^2=_; field_simp [dpos.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sq fee0
  have position : E ≤ fee*gain := by
    apply mul_le_mul_of_nonneg_left _ fee0
    exact (mul_le_of_le_one_left (pow_nonneg (div_nonneg dpos.le b.property.le) _) small).trans sq
  let B := ((2:ℝ)^(Q+1)+2^Q)*H
  have paying : 2*((B*E)/(ell:ℝ))+(2:ℝ)^(m+1)*H*E ≤
      (2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee*gain := by
    calc
      _ = (2*B)*(E/(ell:ℝ))+(2:ℝ)^(m+1)*H*E := by ring
      _ ≤ (2*B)*(fee*gain)+(2:ℝ)^(m+1)*H*(fee*gain) := add_le_add
        (mul_le_mul_of_nonneg_left low (by dsimp [B]; positivity))
        (mul_le_mul_of_nonneg_left position (by positivity))
      _ = _ := by dsimp only [B]; ring
  apply projected.increase
  calc
    _ ≤ gain*(price*‖u‖*‖w‖)+((2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee*gain)*‖u‖*‖w‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right paying (norm_nonneg u)) (norm_nonneg w))
    _ = _ := by ring

theorem fixedGaussian_sourceProjection_at_square_reserve (S T : FixedGaussianSite n M)
    (chart : T.chart=S.chart) (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (s : Pos) (μ : ℝ) (hm : 0<μ)
    (outer : X → Y) (x u w : X) (m Q steps : ℕ) (b δ : Pos) (db : (S.width:ℝ)≤b)
    (b1 : (b:ℝ)≤1) (fast : (δ:ℝ)≤(S.width:ℝ)^2) (O : Set X) (op : IsOpen O) (mem : x∈O)
    (target : O⊆S.chart.target) (fee H ann forward : ℝ) (fee0 : 0≤fee) (hH : 0≤H) :
    let d := (S.width:ℝ)
    let θ := d/b
    let ell : Pos := ⟨d^2,pow_pos S.width.property _⟩
    let gain := d^2*θ^steps
    let E := fee*(d^2*θ^(Q+1))
    let «G» := (s:ℝ)⁻¹ • (F ∘ (S.chart.symm : X → M))
    let Δ := S.localReal-outer
    θ^(Q+1)≤θ^steps*d^2 →
    ForcingJet (m+1) ell O {x} Δ E →
    ForcingJet (m+1) ell O {x} (primaryLowered «G» Δ) (μ*((2^(Q+1)+2^Q)*H*E)) →
    ForcingJet m δ O {x} (μ⁻¹ • ShapeResponse.rawHessian «G») H →
    ForcingJet m δ O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-T.localReal) y u w)
      (gain*(ann*‖u‖*‖w‖)) →
    (∃ U : Set X, IsOpen U ∧ x∈U ∧ ForcingJet m δ U {x} (T.sourceProjection F ((s:ℝ)*μ) u w)
      (gain*(forward*‖u‖*‖w‖))) →
    ∃ U : Set X, IsOpen U ∧ x∈U ∧ U⊆S.chart.target ∧
      ForcingJet m δ U {x} (S.sourceProjection F ((s:ℝ)*μ) u w)
        (gain*((forward+ann+(2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee)*‖u‖*‖w‖)) := by
  intro d θ ell gain E «G» Δ reserve pos lower hess annular before
  obtain ⟨U,opened,here,prev⟩ := before
  have hit : x∈O∩U := ⟨mem,here⟩
  have inside : ({x}:Set X)⊆O∩U := singleton_subset_iff.mpr hit
  have part {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ} {v : Pos}
      {O₁ O₂ : Set X} {f : X → V} {B : ℝ} (sub : O₁⊆O₂) (h : ForcingJet r v O₂ {x} f B) :
      ForcingJet r v O₁ {x} f B := ⟨h.smooth.mono sub,h.budget.1.mono sub,h.budget.2⟩
  have sum := ForcingJet.add (op.inter opened) inside (part inter_subset_right prev) (part inter_subset_left annular)
  have joint := fixedGaussian_sourceProjection_at_joint_square_reserve S T chart F smooth s μ hm outer x u w m Q steps b δ
    db b1 fast (O∩U) (op.inter opened) hit (inter_subset_left.trans target) fee H (forward+ann) fee0 hH reserve
    (part inter_subset_left pos) (part inter_subset_left lower) (part inter_subset_left hess)
    (sum.increase (le_of_eq (by ring)))
  exact ⟨O∩U,op.inter opened,hit,inter_subset_left.trans target,joint⟩

open PrimaryGaussianTransport SignedPencils.P04 in
private theorem negative_normal_variation_read
    («G» corr ν : X → Y) (μ : ℝ) {O : Set X} (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ «G» O) (sν : ContDiffOn ℝ ∞ ν O)
    (eqn : EqOn corr (fun z => -(ν z)) O)
    (normal : ∀ z ∈ O, ν z ∈ (LinearMap.range (fderiv ℝ «G» z).toLinearMap)ᗮ)
    (y : X) (hy : y ∈ O) (u w : X) :
    μ⁻¹ * incrementsCoordinateMetricVariation «G» corr y u w =
      2 * inner ℝ ((μ⁻¹ • ShapeResponse.rawHessian «G») y u w) (ν y) := by
  have dc : DifferentiableAt ℝ corr y :=
    (((sν.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).neg).congr_of_eventuallyEq
      (eqn.eventuallyEq_of_mem (op.mem_nhds hy))
  have zero (v : X) :
      (fun z => inner ℝ (fderiv ℝ «G» z v) (corr z)) =ᶠ[𝓝 y] (0 : X → ℝ) := by
    filter_upwards [op.mem_nhds hy] with z hz
    change inner ℝ (fderiv ℝ «G» z v) (corr z) = 0
    rw [eqn hz, inner_neg_right]
    exact neg_eq_zero.mpr
      (((LinearMap.range (fderiv ℝ «G» z).toLinearMap).mem_orthogonal _).mp
        (normal z hz) _ ⟨v, rfl⟩)
  rw [show incrementsCoordinateMetricVariation «G» corr y u w = _ from
      increments_metric_variation_lowered_pairings «G» corr y u w
        ((smooth.contDiffAt (op.mem_nhds hy)).of_le (by simp)) dc,
      (zero w).fderiv_eq, (zero u).fderiv_eq, eqn hy]
  simp only [fderiv_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply,
    inner_neg_right, Pi.smul_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left]
  have scalar (q t : ℝ) : q * (0 + 0 - 2 * (-t)) = 2 * (q*t) := by ring
  exact scalar μ⁻¹ (inner ℝ (ShapeResponse.rawHessian «G» y u w) (ν y))

open PrimaryGaussianTransport SignedPencils.P04 in
set_option maxHeartbeats 1400000 in
/-- The cutoff difference of a placed forward node is purely normal.
The divided Hessian and the Riesz synthesis already bought for the Taylor
term therefore also pay its full annular variation, at the same width. -/
theorem fixedGaussian_annular_strain_from_synthesis
    {S₀ : Type*} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {k : ℕ}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) («G» : X → Y)
    (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k)
    (θ : X → ℝ) (C : X → X) (Tnode : FixedGaussianSite n M) (O Z : Set X)
    (op : IsOpen O) (inside : Z⊆O) (smooth : ContDiffOn ℝ ∞ «G» O)
    (normal : ∀ x∈O, ∀ v, frame x (str x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ)
    (sθ : ContDiffOn ℝ ∞ θ O) (sc : ContDiffOn ℝ ∞ C O)
    (placed : EqOn Tnode.localReal (reconstructedPosition j μ «G» (fun y => θ y • C y) frame str) O)
    (m : ℕ) (δ : Pos) (H R A : ℝ) (u w : X)
    (hess : ForcingJet m δ O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H)
    (synthesis : ForcingJet m δ O Z (normalSynthesisMap j μ «G» frame str) R)
    (stress : ForcingJet m δ O Z (cutoffStress j θ C) A) :
    let outer := fun y => θ y • reconstructedPosition j μ «G» C frame str y
    ForcingJet m δ O Z (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-Tnode.localReal) y u w)
      ((2:ℝ)^(2*m+1)*H*R*A*‖u‖*‖w‖) := by
  intro outer
  let N := normalSynthesisMap j μ «G» frame str
  let coefficient := cutoffStress j θ C
  let corr := outer-Tnode.localReal
  have paid := transport_apply_jet op inside synthesis stress
  have identity : EqOn corr (fun y => -(N y (coefficient y))) O := by
    intro y hy
    change θ y • reconstructedPosition j μ «G» C frame str y-Tnode.localReal y=_
    rw [placed hy,reconstructedPosition_cutoff j μ «G» θ C frame str
      ((sθ.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
      ((sc.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)),
      ←normalSynthesisMap_cutoff j μ «G» θ C frame str]
    change _= -(N y (coefficient y))
    abel
  have evaluate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → X →L[ℝ] V} {K : ℝ}
      (jet : ForcingJet m δ O Z f K) (a : X) : ForcingJet m δ O Z (fun y => f y a) (K*‖a‖) := by
    let ev : (X →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V a
    have he : ‖ev‖≤‖a‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun t => (t.le_opNorm a).trans_eq (mul_comm _ _))
    exact (ForcingJet.linear op inside ev jet).increase ((mul_le_mul_of_nonneg_right he jet.budget.2.1).trans_eq (mul_comm _ _))
  let I : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun b => norm_inner_le_norm a b)
  have product := ForcingJet.bilinear op inside I hI (evaluate (evaluate hess u) w) paid
  have fee : |(2:ℝ)| * ((2:ℝ)^m*(H*‖u‖*‖w‖)*(2^m*R*A)) = (2:ℝ)^(2*m+1)*H*R*A*‖u‖*‖w‖ := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ,show 2*m=m+m by omega,pow_add]
    ring
  apply ForcingJet.congr op inside ((ForcingJet.scale op inside 2 product).increase fee.le)
  intro y hy
  change μ⁻¹ * incrementsCoordinateMetricVariation «G» corr y u w =
    2 * inner ℝ ((μ⁻¹ • ShapeResponse.rawHessian «G») y u w) (N y (coefficient y))
  exact negative_normal_variation_read «G» corr (fun z => N z (coefficient z))
    μ op smooth paid.smooth identity (fun z hz => normal z hz _) y hy u w

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial in
open scoped Matrix ComplexOrder in
/-- The differentiated cutoff on the actual normalized polynomial list pays one
Gaussian tail. The coefficient box, the forward coframe on the unit ball, and
the cutoff constants are bought on the original compact material menu. -/
theorem exists_compact_native_cut_stress_price {P S : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (J N «D» : ℕ)
    (K O : Set P) (ck : IsCompact K) (ko : K⊆O)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (E n))
    (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ i l,ContDiffOn ℝ ∞ (fun p => H p i l) O) (sξ : ContDiffOn ℝ ∞ ξ O)
    (sc : ∀ f∈fs,SmoothColumnOn O f) (symm : ∀ p∈O,(H p).transpose=H p)
    (pd : ∀ p∈O,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) (χ : E n → ℝ)
    (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ) (one : ∀ y : E n,‖y‖<1 → χ y=1) :
    ∃ A : ℝ, 0≤A ∧ ∀ p (hp : p∈K) (z x : E n) (v d b : Pos), (d:ℝ)≤1 → (d:ℝ)≤b →
      (v:ℝ)≤(d:ℝ)^2 → ∀ ρ∈Icc (0:ℝ) 1, ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
      fs.map (fun f => f p)=normalizeHistory ((b:ℝ):ℂ) vs → (∀ t : Fin vs.length,∀ a,(vs.get t a).totalDegree≤«D») →
      let C := covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)
      ForcingJet J v univ {x} (cutoffStress j (observationCut χ z d ρ) C) (A*((d:ℝ)^2*ρ^(N+1))) := by
  classical
  obtain ⟨amp,ha,columns⟩ := compact_column_spatial_jet K ck fs H 1 J «D»
    (fun f hf a e => (sc f hf a e).mono ko) (fun i l => (sH i l).mono ko)
  obtain ⟨c,hc,B,hB,cut,hcut,tail⟩ := exists_whitened_cut_stress K ck H ξ
    (fun i l => (sH i l).continuousOn.mono ko) (sξ.continuousOn.mono ko)
    (fun p hp => symm p (ko hp)) (fun p hp => pd p (ko hp)) j χ compact smooth one J N («D»+1)
  let ball := Metric.closedBall (0:E n) 1
  have compactBall : IsCompact ball := isCompact_closedBall _ _
  have cont := (nativeCoordinatePoint_joint O H sH symm pd).1.continuousOn.norm
  obtain ⟨W₀,bound⟩ := (ck.prod compactBall).bddAbove_image
    (cont.mono (show K ×ˢ ball ⊆ O ×ˢ (univ:Set (E n)) from fun _ h => ⟨ko h.1,mem_univ _⟩))
  let w := max 1 W₀
  let root := Real.sqrt (2:ℝ)
  let grow := max 1 (root*w)
  let channel := channelBasisPrice n false
  have hch : 0≤channel := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let A := ‖integerFeedbackStressRead j‖*((2:ℝ)^J*cut*(channel*((2:ℝ)^J*B*
    (w^J*((fs.length:ℝ)*((max 1 root)^J*(amp*grow^(«D»+1))))))))
  have hw : 1≤w := le_max_left .. 
  have hg : 1≤grow := le_max_left ..
  have wpos : 0≤w := zero_le_one.trans hw
  have gpos : 0≤grow := zero_le_one.trans hg
  have hA : 0≤A := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  intro p hp z x v d b small db fast ρ hρ vs same degree C
  let W := physicalCoframe (H p) (symm p (ko hp)) (pd p (ko hp))
  have wBound : ‖W.toContinuousLinearMap‖≤w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hw)
    intro a
    by_cases hz : a=0
    · simp [hz]
    have hpos : 0<‖a‖ := norm_pos_iff.mpr hz
    let y := ‖a‖⁻¹ • a
    have hy : ‖y‖=1 := by simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,hpos.ne']
    have hb : y∈ball := by simpa [ball,Metric.mem_closedBall,dist_zero_right,hy]
    have at_unit : ‖W y‖≤w := (show ‖W y‖≤W₀ by
      rw [←nativeForwardPoint_same (H p) (symm p (ko hp)) (pd p (ko hp))]
      exact bound ⟨(p,y),⟨hp,hb⟩,rfl⟩).trans (le_max_right ..)
    have equal : a=‖a‖ • y := by simp [y,smul_smul,hpos.ne']
    calc
      ‖W.toContinuousLinearMap a‖ = ‖‖a‖ • W y‖ := by change ‖W a‖=_; conv_lhs => rw [equal,map_smul]
      _ ≤ w*‖a‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,mul_comm]; gcongr
  let Y₀ := primaryNormalized 1 (W z) d (W x)
  have col (f) (mem : f∈normalizeHistory ((b:ℝ):ℂ) vs) (a : Fin n) :
      SpatialObserverJet J Y₀ (fun y => eval (fun i => (y i:ℂ)) (f a)) (amp*(1+‖Y₀‖)^(«D»+1)) := by
    obtain ⟨g,hg,gEq⟩ := List.mem_map.mp (same.symm ▸ mem)
    have deg : RowDegree «D» f := by
      obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp mem
      let u : Fin vs.length := ⟨t,by simpa only [normalizeHistory_length] using ht⟩
      have row := normalizeHistory_get ((b:ℝ):ℂ) vs u
      change (normalizeHistory ((b:ℝ):ℂ) vs)[t] = _ at row
      rw [←eq,row]
      exact fun i => (totalDegree_smul_le _ _).trans (degree u i)
    subst f
    exact (columns g hg p hp deg Y₀ a).1
  have raw := (tail p hp z x v d b small db fast ρ hρ vs amp ha col).2 false
  have len : vs.length=fs.length := by
    simpa only [List.length_map,normalizeHistory_length] using (congrArg List.length same).symm
  have wone : max 1 ‖W.toContinuousLinearMap‖≤w := max_le hw wBound
  have gone : coframeGrowth W≤grow := max_le hg ((mul_le_mul_of_nonneg_left wBound (Real.sqrt_nonneg _)).trans (le_max_right ..))
  have decay : Real.exp (-c*‖primaryOffset z d x‖^2)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  have cap : (d:ℝ)^3≤(d:ℝ)^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) small
  apply raw.increase
  unfold whitenedCutStressPrice physicalAnnulusPrice
  rw [len]
  calc
    _ = (‖integerFeedbackStressRead j‖*((2:ℝ)^J*cut*(channel*((2:ℝ)^J*(B*Real.exp (-c*‖primaryOffset z d x‖^2))*
      ((max 1 ‖W.toContinuousLinearMap‖)^J*((fs.length:ℝ)*((max 1 root)^J*(amp*(coframeGrowth W)^(«D»+1)))))))))*((d:ℝ)^3*ρ^(N+1)) := by
      dsimp only [channel,root,W]; rw [pow_succ ρ]; field_simp [d.property.ne'] <;> ring
    _ ≤ A*((d:ℝ)^2*ρ^(N+1)) := by
      have absorb : B*Real.exp (-c*‖primaryOffset z d x‖^2)≤B := mul_le_of_le_one_right hB.le decay
      have gw : 0 ≤ coframeGrowth W := zero_le_one.trans (le_max_left ..)
      have mw : 0 ≤ max 1 ‖W.toContinuousLinearMap‖ := zero_le_one.trans (le_max_left ..)
      have mr : 0 ≤ max 1 root := zero_le_one.trans (le_max_left ..)
      have fl : 0 ≤ (fs.length:ℝ) := by positivity
      have gr := pow_le_pow_left₀ gw gone («D»+1)
      have t1 := mul_le_mul_of_nonneg_left gr ha
      have t2 := mul_le_mul_of_nonneg_left t1 (pow_nonneg mr J)
      have t3 := mul_le_mul_of_nonneg_left t2 fl
      have t4 := mul_le_mul (pow_le_pow_left₀ mw wone J) t3
        (mul_nonneg fl (mul_nonneg (pow_nonneg mr J) (mul_nonneg ha (pow_nonneg gw _)))) (pow_nonneg wpos J)
      have t5 := mul_le_mul (mul_le_mul_of_nonneg_left absorb (pow_nonneg (by norm_num : 0 ≤ (2:ℝ)) J)) t4
        (mul_nonneg (pow_nonneg mw _) (mul_nonneg fl (mul_nonneg (pow_nonneg mr _) (mul_nonneg ha (pow_nonneg gw _)))))
        (mul_nonneg (pow_nonneg (by norm_num : 0 ≤ (2:ℝ)) J) hB.le)
      have t6 := mul_le_mul_of_nonneg_left t5 hch
      have t7 := mul_le_mul_of_nonneg_left t6 (mul_nonneg (pow_nonneg (by norm_num : 0 ≤ (2:ℝ)) J) hcut)
      have t8 := mul_le_mul_of_nonneg_left t7 (norm_nonneg (integerFeedbackStressRead j))
      exact mul_le_mul t8 (mul_le_mul_of_nonneg_right cap (pow_nonneg hρ.1 _))
        (mul_nonneg (pow_nonneg d.property.le _) (pow_nonneg hρ.1 _)) hA

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 in
/-- Add the projection of the genuinely reconstructed, cut covector to the
outer-cutoff correction before taking the jet norm. The two complementary
Riesz readings add to the original symmetric-square tensor. -/
theorem fixedGaussian_joint_cutoff_projection (T : FixedGaussianSite n M) (F : M → Y)
    (sf : ContMDiff IM IY ∞ F) (s : Pos) (μ : ℝ) (hm : 0<μ)
    {S₀ : Type*} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {k : ℕ}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k)
    (α : ℝ) (O : Set X) (op : IsOpen O) (target : O⊆T.chart.target) (θ : X → ℝ) (C : X → X)
    (hθ : ContDiffOn ℝ ∞ θ O) (hC : ContDiffOn ℝ ∞ C O) (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ str O) :
    let raw := F ∘ (T.chart.symm : X → M)
    let «G» := (s:ℝ)⁻¹ • raw
    let V := reconstructedPosition j μ «G» C frame str
    let outer := fun x => θ x • V x
    PhysicalShapeRowSource μ α «G» frame str O → (∀ x∈O,Injective (fderiv ℝ «G» x)) →
    (∀ x∈O,∀ a,frame x (str x a) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ) →
    T.localReal=reconstructedPosition j μ «G» (fun x => θ x • C x) frame str →
    ∀ x∈O,∀ u w : X, T.sourceProjection F ((s:ℝ)*μ) u w x+
      μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-T.localReal) x u w =
      θ x*(μ⁻¹*incrementsCoordinateMetricVariation «G» V x u w)+2*cutoffStress j θ C x (j.symm (symmetricSquareProduct X u w)) := by
  intro raw «G» V outer phys imm normal placed x hx u w
  let node := reconstructedPosition j μ «G» (fun y => θ y • C y) frame str
  let row := physicalMaterialShapeRow j μ «G» frame str x
  let inv := metricRowRightInverse (InnerProductSpace.toDual ℝ S₀).toContinuousLinearEquiv row
  let t := j.symm (symmetricSquareProduct X u w)
  have reg : ContDiffAt ℝ ∞ raw x :=
    ((sf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.maximal)).contDiffOn x (target hx)).contDiffAt
      (T.chart.open_target.mem_nhds (target hx))
  have rawDiff := reg.differentiableAt (by simp)
  have gDiff := (phys.regular x hx).differentiableAt (by simp)
  have td := T.local_smooth.1.differentiable (by simp) x
  have scaleD : fderiv ℝ raw x=(s:ℝ) • fderiv ℝ «G» x := by
    rw [show fderiv ℝ «G» x=(s:ℝ)⁻¹ • fderiv ℝ raw x from (rawDiff.hasFDerivAt.const_smul _).fderiv,
      smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
  have native := primaryGaussianProjection_metric T F sf ((s:ℝ)*μ) x u w (target hx)
  have projection : T.sourceProjection F ((s:ℝ)*μ) u w x=μ⁻¹*incrementsCoordinateMetricVariation «G» T.localReal x u w := by
    rw [native,show incrementsCoordinateMetricVariation raw T.localReal x u w = _ from
      (increments_inducedMetric_hasDerivAt raw T.localReal x u w rawDiff td).deriv,
      show incrementsCoordinateMetricVariation «G» T.localReal x u w = _ from
      (increments_inducedMetric_hasDerivAt «G» T.localReal x u w gDiff td).deriv,scaleD]
    simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    field_simp [s.property.ne',hm.ne'] <;> ring
  have cut := cut_primary_metric_variation j μ α hm.ne' «G» frame str θ C O op phys imm hθ hC hf hs normal x hx u w
  have ann := reconstructed_cutoff_outer_strain j μ α hm.ne' «G» frame str O op phys imm hf hs normal θ C hθ hC x hx u w
  change incrementsCoordinateMetricVariation «G» node x u w=θ x*incrementsCoordinateMetricVariation «G» V x u w+
    (2*μ)*cutoffStress j θ C x (t-inv (row t)) at cut
  change incrementsCoordinateMetricVariation «G» (outer-node) x u w=(2*μ)*cutoffStress j θ C x (inv (row t)) at ann
  rw [projection,placed]
  change μ⁻¹*incrementsCoordinateMetricVariation «G» node x u w+μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-node) x u w=_
  rw [cut,ann,map_sub]
  dsimp only [t]
  field_simp [hm.ne'] <;> ring

section OrdinaryPivot

open PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate
local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
variable {S κ κ₀ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype κ] [DecidableEq κ] [Fintype κ₀] [DecidableEq κ₀] {k : ℕ}
  {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}

/-- The fixed minor in the marked Taylor menu solves the coefficient equations
of the physical sample itself. The section retained in every grade is the
original pivot of that menu. -/
theorem ordinary_pivot_transport_cancellations («D» : NormalMeanChart S k F e μ) (order : ℕ)
    (z : E n) (hz : z∈«D».domain) (ξ : StrongDual ℝ (E n)) (b : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (basis : Module.Basis κ ℝ («D».row z).ker) (dim : Module.finrank ℝ («D».row z).ker=n)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker=2)
    (probe : Matrix κ₀ κ ℂ) (cols : Matrix (Fin n) κ₀ ℂ) :
    let pair := nativePhysicalPair «D».stress («D».metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
    let Z := sqrtWeightedColumns (CriticalEmbedding.NewBatch06.phaseImaginaryWeight H) pair.1
    let rows := materialKernelRows «D» z basis
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) basis l (fun i => (sample.2.1 i).1) i a:ℂ)
    let B := nativeRightColumn b
    let car := physicalKernelSymbol «D».stress rows ξ
    let con := physicalConnectionMatrix «D».stress (F ∘ (e.symm : E n → M)) rows
    let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ (E n) (e₀ i))
    let M₀ := Complex.I • car z
    let W := physicalCoframe H sample.2.2.1 sample.2.2.2.2.1
    let U := realMatrixC (nativeRoot H)*pair.1
    let H' := whitenedHessian H
    let P := stressOperators 1 H' (W z) (sourceCoordinates W car) (sourceCoordinates W con)
      (directionCoordinates W (nativeRoot H) dir)
    let R := pivotComplement probe cols M₀
    let vs := transportCoefficients P M₀ L B 1 U order R
    (probe*M₀*cols).det≠0 → n≤Fintype.card κ₀+2 →
    (∀ u≤3*order+n,∀ v≤3*order+n,((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
      ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)≠0) →
    vs.length=order+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs := by
  classical
  intro pair Z rows L B car con dir M₀ W U H' P R vs unit card reserve
  obtain ⟨base,sm,within⟩ := materialKernelRows_spec «D» z hz basis
  have reg (a : κ) := ((sm a).contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)
  have tables := native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hz) «D».row z
    («D».onto z hz) ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp))
    basis rows base reg within ξ b l sample.1 (fun i => (sample.2.1 i).1)
  have du : (L*symbolColumns (fun i => dir i z) B).transpose=pair.1 := tables.1
  have dt : -(L*symbolColumns (spatialEntries car z) B).transpose=pair.2 := tables.2.1
  have rang := marked_ordinary_cokernel «D» z hz ξ b l H sample basis dim ordinary
  have rank : Module.finrank ℂ M₀.mulVecLin.range+2=n :=
    ordinary_physical_symbol_rank «D» z hz ξ b l H sample basis dim ordinary
  have right := pivotComplement_spec probe cols M₀ (isUnit_iff_ne_zero.mpr unit) (by omega)
  let car' := sourceCoordinates W car
  let con' := sourceCoordinates W con
  let dir' := directionCoordinates W (nativeRoot H) dir
  have carrier : car' (W z)=car z := congrArg car (W.symm_apply_apply z)
  have directions : (fun i => dir' i (W z))=directionChange (nativeRoot H) (fun i => dir i z) := by
    funext i
    simp only [dir',directionCoordinates,W.symm_apply_apply]
  have rc (a : κ) (i : Fin n) := (mixedStressCovector «D».stress ξ
    (InnerProductSpace.toDual ℝ (E n) (e₀ i))).differentiableAt.comp z (reg a)
  have spatial := spatialEntries_sourceCoordinates H sample.2.2.1 sample.2.2.2.2.1 car z
    (fun a i => Complex.ofRealCLM.differentiableAt.comp z (rc a i))
  change spatialEntries car' (W z)=directionChange (nativeBack H).transpose (spatialEntries car z) at spatial
  have uEq : (L*symbolColumns (fun i => dir' i (W z)) B).transpose=U := by
    rw [directions,projected_directionChange,du]
  have phase : H'*(L*symbolColumns (fun i => dir' i (W z)) B).transpose =
      -(L*symbolColumns (spatialEntries car' (W z)) B).transpose := by
    rw [spatial,directions]
    apply whitened_projected_interpolation H sample.2.2.1 sample.2.2.2.2.1
    rw [du,dt]; exact sample.2.2.2.1
  have pos : (twoColumnGram U).PosDef := by
    rw [show twoColumnGram U=twoColumnGram Z from nativeRoot_gram H sample.2.2.1 sample.2.2.2.2.1 _,
      show twoColumnGram Z=phaseRowGram pair.1 pair.2 from sqrtWeightedColumns_gram_eq_phaseRowGram H _ _
        sample.2.2.1 sample.2.2.2.1 sample.2.2.2.2.1.posSemidef]
    exact sample.2.2.2.2.2.2.1
  have spec := nativeRoot_spectrum H sample.2.2.1 sample.2.2.2.2.1 pair.1
  have solved := actual_stress_transport_coefficients order 1 zero_lt_one H' (W z) car' con' dir' L B
    (fun _ _ => Complex.conj_ofReal _) (fun i a t => by
      change conj (spatialEntries car' (W z) i a t)= spatialEntries car' (W z) i a t
      rw [spatial]
      exact directionChange_real _ _ (fun l a t => physicalKernelSymbol_fderiv_real «D».stress rows ξ z _ a t (rc a t)) _ _ _)
    (fun i a t => by
      rw [congrArg (fun f : Fin n → Matrix κ (Fin n) ℂ => f i a t) directions]
      exact directionChange_real _ _ (fun _ _ _ => Complex.conj_ofReal _) _ _ _)
    (fun a t => by rw [carrier]; exact Complex.conj_ofReal _)
    (whitenedHessian_symm H sample.2.2.1) (whitenedHessian_imaginary H sample.2.2.1 sample.2.2.2.2.1)
    phase (by rw [carrier]; exact tables.2.2) (by rw [carrier]; exact rang) (by rwa [uEq])
    (by rw [uEq,show gramCross U=gramCross Z from spec.1,show gramDet U=gramDet Z from spec.2.1]
        simpa only [Fintype.card_fin] using reserve)
    R (by rw [carrier]; exact right) order le_rfl
  change (transportCoefficients P (Complex.I • car' (W z)) L B 1
    (L*symbolColumns (fun i => dir' i (W z)) B).transpose order R).length=order+1 ∧ _ at solved
  rw [carrier,uEq] at solved
  exact ⟨solved.1,solved.2.1,solved.2.2.1⟩

private theorem localizePrimaryPivotJet {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {J : ℕ} {v : Pos} {O : Set (E n)} {x : E n} {f : E n → E₁} {C : ℝ}
    (jet : ForcingJet J v univ {x} f C) : ForcingJet J v O {x} f C :=
  ⟨jet.smooth.mono (subset_univ _),jet.budget.1.mono (subset_univ _),jet.budget.2⟩

/-- On the given physical chart the ordinary material pivot supplies the
uncut variation and the differentiated cutoff on the same wave. The outer
price contains one full cutoff reading. The two compact geometry constants
are selected on the actual kernel-coordinate window, before the observer. -/
theorem exists_ordinary_pivot_outer_metric_jets {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
    («D» : NormalMeanChart S k F e μ) (order J N : ℕ) (α : ℝ) (hm : 0<μ)
    (K Ω : Set P₀) (ck : IsCompact K) (ko : K⊆Ω) (H : P₀ → Matrix (Fin n) (Fin n) ℂ)
    (ξ : P₀ → StrongDual ℝ (E n)) (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ i l,ContDiffOn ℝ ∞ (fun p => H p i l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs,SmoothColumnOn Ω f) (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pd : ∀ p∈Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) (χ : E n → ℝ) (compact : HasCompactSupport χ)
    (smooth : ContDiff ℝ ∞ χ) (one : ∀ y : E n,‖y‖<1 → χ y=1) :
    let «G» := F ∘ (e.symm : E n → M)
    let str := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    PhysicalShapeRowSource μ α «G» «D».frame str «D».domain → (∀ x∈«D».domain,Injective (fderiv ℝ «G» x)) →
    ∃ C amp cut tail : ℝ, 0<C ∧ 0≤amp ∧ 0≤cut ∧ 0≤tail ∧ ∀ p (hp : p∈K) (z : E n) (hz : z∈«D».domain)
      (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
      (sample : NativePhysicalSampleAt «D».stress («D».metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) (ξ p) b₀ l (H p))
      (basis : Module.Basis κ ℝ («D».row z).ker), Module.finrank ℝ («D».row z).ker=n →
      Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) (ξ p)).ker=2 →
      let pair := nativePhysicalPair «D».stress («D».metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) (ξ p) b₀ l
      let Z := sqrtWeightedColumns (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)) pair.1
      let rows := materialKernelRows «D» z basis
      let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) basis l (fun i => (sample.2.1 i).1) i a:ℂ)
      let B := nativeRightColumn b₀
      let T := physicalStressArrays «D».stress «G» rows (ξ p)
      let M₀ := Complex.I • T.carrier z
      let W := physicalCoframe (H p) (symm p (ko hp)) (pd p (ko hp))
      let H' := whitenedHessian (H p)
      let ξ' := (ξ p).comp W.symm.toContinuousLinearMap
      let P := (T.inCoframe W (nativeRoot (H p))).operators 1 H' (W z)
      ∀ (probe : Matrix κ₀ κ ℂ) (cols : Matrix (Fin n) κ₀ ℂ), (probe*M₀*cols).det≠0 → n≤Fintype.card κ₀+2 →
      (∀ u≤3*order+n,∀ v≤3*order+n,((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
        ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)≠0) →
      let vs := transportCoefficients P M₀ L B 1 (realMatrixC (nativeRoot (H p))*pair.1) order (pivotComplement probe cols M₀)
      ∃ O : Set (E n), IsOpen O ∧ z∈O ∧ O⊆«D».domain ∧ ∀ A⊆O, IsCompact A →
      ∃ C₀ P₁ : ℝ, 0≤C₀ ∧ 0≤P₁ ∧ ∀ x : E n, ∀ (v d b : Pos), (b:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
        (∀ t∈Icc (0:ℝ) 1,z+t • (x-z)∈A) →
        fs.map (fun f => f p)=normalizeHistory ((b:ℝ):ℂ) vs → ∀ ρ∈Icc (0:ℝ) 1,
        let cov := covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)
        let θ := observationCut χ z d ρ
        let V := reconstructedPosition «D».stress μ «G» cov «D».frame str
        let y₀ := primaryNormalized 1 (W z) d (W x)
        let cost := (max 1 ‖W.toContinuousLinearMap‖)^J*
          physicalPrimaryStressPrice J order 1 H' ξ' (W z) (W x) d v b C C₀ (amp*(1+‖y₀‖)^(3*order+1))
        ∀ u w : E n, let t := «D».stress.symm (symmetricSquareProduct (E n) u w)
        ForcingJet J v O {x} (fun y => θ y*(μ⁻¹*incrementsCoordinateMetricVariation «G» V y u w)+
          2*cutoffStress «D».stress θ cov y t)
          ((2:ℝ)^J*cut*(2*∑ _a : κ,(2:ℝ)^J*(‖t‖*P₁)*cost)+2*(‖t‖*(tail*((d:ℝ)^2*ρ^(N+1))))) := by
  classical
  intro «G» str phys imm
  obtain ⟨C,hC,arrays⟩ := exists_primary_array_price n J κ
  obtain ⟨cut,hcut,cutoff⟩ := exists_observation_cut_prices χ compact smooth J
  obtain ⟨tail,ht,annulus⟩ := exists_compact_native_cut_stress_price «D».stress J N (3*order) K Ω ck ko
    H ξ fs sH sξ sc symm pd χ compact smooth one
  obtain ⟨amp,ha,columns⟩ := compact_column_spatial_jet K ck fs (fun p => whitenedHessian (H p)) 1 J (3*order)
    (fun f hf i e => (sc f hf i e).mono ko) (fun i l => (whitenedHessian_material_entries H Ω sH symm pd i l).mono ko)
  refine ⟨C,amp,cut,tail,hC,ha,hcut,ht,?_⟩
  intro p hp z hz b₀ l sample basis dim ordinary pair Z rows L B T M₀ W H' ξ' P probe cols unit card reserve vs
  obtain ⟨len,grade,zero⟩ := ordinary_pivot_transport_cancellations «D» order z hz (ξ p) b₀ l (H p) sample
    basis dim ordinary probe cols unit card reserve
  have degree := receiver_transport_cap vs grade order len.le
  obtain ⟨O,op,here,inD,atRoom⟩ := material_whitened_stress_metric_price «D» J order C arrays z hz basis (H p)
    (symm p (ko hp)) (pd p (ko hp)) (ξ p) α hm.ne' phys imm
  refine ⟨O,op,here,inD,?_⟩
  intro A sub ca
  obtain ⟨C₀,P₁,h₀,h₁,geometry⟩ := atRoom A sub ca
  refine ⟨C₀,P₁,h₀,h₁,?_⟩
  intro x v d b b1 db fast track same ρ hr cov θ V y₀ cost u w t
  have endpt := track 1 (by simp)
  have mem : x∈O := sub (by simpa only [one_smul,show z+(x-z)=x by abel] using endpt)
  have inside := singleton_subset_iff.mpr mem
  have profile : PrimaryColumnJets J 1 H' y₀ b vs (amp*(1+‖y₀‖)^(3*order+1)) := by
    intro f hf i
    obtain ⟨g,mg,equal⟩ := List.mem_map.mp (same.symm ▸ hf)
    have deg : RowDegree (3*order) f := by
      obtain ⟨v,hv,e⟩ := List.mem_iff_getElem.mp hf
      let a : Fin vs.length := ⟨v,by simpa only [normalizeHistory_length] using hv⟩
      have eq := normalizeHistory_get ((b:ℝ):ℂ) vs a
      change (normalizeHistory ((b:ℝ):ℂ) vs)[v]=_ at eq
      rw [←e,eq]
      exact fun i => (totalDegree_smul_le _ _).trans (degree a i)
    subst f
    exact columns g mg p hp deg y₀ i
  have live := (geometry x v d b b1 db fast track vs len zero _
    (by positivity : 0≤amp*(1+‖y₀‖)^(3*order+1)) profile).2 u w
  have uncut : ForcingJet J v O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» V y u w)
      (2*∑ _a : κ,(2:ℝ)^J*(‖t‖*P₁)*cost) := by
    have measured := ForcingJet.scale op inside μ⁻¹ live.1
    apply measured.increase (le_of_eq ?_)
    change |μ⁻¹| * (|2*μ| * (∑ _a : κ, ((2:ℝ)^J*(‖t‖*P₁)*cost))) = 2 * (∑ _a : κ, ((2:ℝ)^J*(‖t‖*P₁)*cost))
    rw [abs_of_pos (inv_pos.mpr hm), abs_of_pos (mul_pos (by norm_num) hm), ←mul_assoc,
      show μ⁻¹*(2*μ)=2 by field_simp [hm.ne']]
  have d1 := db.trans b1
  have vd : (v:ℝ)≤d := fast.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr d1)])

  have principal := ForcingJet.product op inside (localizePrimaryPivotJet (O := O) (cutoff z x v d vd ρ hr).1) uncut
  have tailJet := localizePrimaryPivotJet (O := O) (annulus p hp z x v d b d1 db fast ρ hr vs same degree)
  let read : StrongDual ℝ S →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ t
  have readNorm : ‖read‖≤‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun f => (f.le_opNorm t).trans_eq (mul_comm _ _))
  have applied := (ForcingJet.linear op inside read tailJet).increase (mul_le_mul_of_nonneg_right readNorm tailJet.budget.2.1)
  have total := ForcingJet.add op inside principal (ForcingJet.scale op inside 2 applied)
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at total
  apply ForcingJet.congr op inside total
  intro y _
  rfl

/-- Transport the normal chart to the attained reference while retaining its
stress coordinates, metric, forcing and support. Only the physical material
row and its normal frame are replaced by the ones certified at that reference. -/
def PhysicalSourceRowGeometry.transportMeanChart {oldF : M → E (criticalDim n)} {oldμ : ℝ}
    (template : NormalMeanChart S k oldF e oldμ) (frame : E n → E k →L[ℝ] E (criticalDim n))
    (str : E n → E k →L[ℝ] E k) (O Z : Set (E n)) (op : IsOpen O) (sub : O⊆template.domain)
    (covered : template.support⊆O) {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry template.stress μ (F ∘ (e.symm : E n → M)) frame str O Z ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    NormalMeanChart S k F e μ where
  domain := O
  openDomain := op
  inside := sub.trans template.inside
  support := template.support
  compact := template.compact
  buffered := covered
  stress := template.stress
  metric := template.metric
  row := physicalMaterialShapeRow template.stress μ (F ∘ (e.symm : E n → M)) frame str
  frame := fun y => (frame y).comp (str y)
  forcing := template.forcing
  metricSmooth := template.metricSmooth.mono sub
  rowSmooth := geo.rowSmooth
  frameSmooth := geo.frameSmooth.clm_comp geo.strengthSmooth
  forcingSmooth := template.forcingSmooth.mono sub
  positive := fun x hx => template.positive x (sub hx)
  onto := geo.onto
  vanishes := fun x hx => template.vanishes x (sub hx)
  normal := geo.normal
  shape := geo.reading

private theorem transport_joint_in_chart (T : FixedGaussianSite n M) (F : M → Y)
    (sf : ContMDiff IM IY ∞ F) (s : Pos) (r : ℝ) (hr : 0<r)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k)
    (α : ℝ) (O : Set X) (op : IsOpen O) (target : O⊆T.chart.target) (θ : X → ℝ) (C : X → X)
    (hθ : ContDiffOn ℝ ∞ θ O) (hC : ContDiffOn ℝ ∞ C O) (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ str O)
    (G' : X → Y) (same : (s:ℝ)⁻¹ • (F ∘ (T.chart.symm : X → M)) = G') :
    let V := reconstructedPosition j r G' C frame str
    let outer := fun x => θ x • V x
    PhysicalShapeRowSource r α G' frame str O → (∀ x∈O,Injective (fderiv ℝ G' x)) →
    (∀ x∈O,∀ a,frame x (str x a) ∈ (LinearMap.range (fderiv ℝ G' x).toLinearMap)ᗮ) →
    T.localReal=reconstructedPosition j r G' (fun x => θ x • C x) frame str →
    ∀ x∈O,∀ u w : X, T.sourceProjection F ((s:ℝ)*r) u w x+
      r⁻¹*incrementsCoordinateMetricVariation G' (outer-T.localReal) x u w =
      θ x*(r⁻¹*incrementsCoordinateMetricVariation G' V x u w)+2*cutoffStress j θ C x (j.symm (symmetricSquareProduct X u w)) := by
  subst G'
  exact fixedGaussian_joint_cutoff_projection T F sf s r hr j frame str α O op target θ C hθ hC hf hs

private abbrev transportedPivotEstimates {«ι» P₀ : Type*} [Fintype «ι»]
    {oldF : M → E (criticalDim n)} {oldμ : ℝ}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (template : NormalMeanChart S k oldF (site.chart i) oldμ)
    (frame : E n → E k →L[ℝ] E (criticalDim n)) (str : E n → E k →L[ℝ] E k)
    (O : Set (E n)) (order J N : ℕ) (K Ω : Set P₀) (ko : K⊆Ω)
    (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
    (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ))
    (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pd : ∀ p∈Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (χ : E n → ℝ) («G» : E n → E (criticalDim n))
    («D» : NormalMeanChart S k site.G (site.chart i) site.slope) : Prop :=
    ∃ C amp cut tail : ℝ, 0<C ∧ 0≤amp ∧ 0≤cut ∧ 0≤tail ∧ ∀ (p : P₀) (hp : p∈K) (z : E n) (hz : z∈O)
      (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
      (sample : NativePhysicalSampleAt template.stress (template.metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) (ξ p) b₀ l (H p))
      (basis : Module.Basis κ ℝ («D».row z).ker), Module.finrank ℝ («D».row z).ker=n →
      Module.finrank ℝ (mixedStressPencil template.stress («D».row z) (ξ p)).ker=2 →
      let pair := nativePhysicalPair template.stress (template.metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) (ξ p) b₀ l
      let Z := sqrtWeightedColumns (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)) pair.1
      let rows := materialKernelRows «D» z basis
      let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) basis l (fun i => (sample.2.1 i).1) i a:ℂ)
      let B := nativeRightColumn b₀
      let T := physicalStressArrays template.stress «G» rows (ξ p)
      let M₀ := Complex.I • T.carrier z
      let W := physicalCoframe (H p) (symm p (ko hp)) (pd p (ko hp))
      let H' := whitenedHessian (H p)
      let ξ' := (ξ p).comp W.symm.toContinuousLinearMap
      let P := (T.inCoframe W (nativeRoot (H p))).operators 1 H' (W z)
      ∀ (probe : Matrix κ₀ κ ℂ) (cols : Matrix (Fin n) κ₀ ℂ), (probe*M₀*cols).det≠0 → n≤Fintype.card κ₀+2 →
      (∀ u≤3*order+n,∀ v≤3*order+n,((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
        ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)≠0) →
      let vs := transportCoefficients P M₀ L B 1 (realMatrixC (nativeRoot (H p))*pair.1) order (pivotComplement probe cols M₀)
      ∃ U : Set (E n), IsOpen U ∧ z∈U ∧ U⊆O ∧ ∀ A⊆U, IsCompact A →
      ∃ C₀ P₁ : ℝ, 0≤C₀ ∧ 0≤P₁ ∧ ∀ x : E n, ∀ (v d b : Pos), (b:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
        (∀ t∈Icc (0:ℝ) 1,z+t • (x-z)∈A) → fs.map (fun f => f p)=normalizeHistory ((b:ℝ):ℂ) vs →
        ∀ ρ∈Icc (0:ℝ) 1, ∀ η : E n → ℝ, ∀ forward : PositiveForwardMaterial site i template.stress site.slope «G» frame str
          (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) vs χ η ρ z d,
        let node : FixedGaussianSite n M := forward.placed.spatialSite
        let cov : E n → E n := covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)
        let θ : E n → ℝ := observationCut χ z d ρ
        let V : E n → E (criticalDim n) := reconstructedPosition template.stress site.slope «G» cov frame str
        let y₀ := primaryNormalized 1 (W z) d (W x)
        let cost : ℝ := (max 1 ‖W.toContinuousLinearMap‖)^J*
          physicalPrimaryStressPrice J order 1 H' ξ' (W z) (W x) d v b C C₀ (amp*(1+‖y₀‖)^(3*order+1))
        ∀ u w : E n, let t := template.stress.symm (symmetricSquareProduct (E n) u w)
        let price : ℝ := (2:ℝ)^J*cut*(2*∑ _a : κ,(2:ℝ)^J*(‖t‖*P₁)*cost)+2*(‖t‖*(tail*((d:ℝ)^2*ρ^(N+1))))
        ForcingJet J v U {x} (fun y => θ y*(site.slope⁻¹*incrementsCoordinateMetricVariation «G» V y u w)+
          2*cutoffStress template.stress θ cov y t) price ∧
        ForcingJet J v U {x} (fun y => node.sourceProjection site.reference site.σ u w y+
          site.slope⁻¹*incrementsCoordinateMetricVariation «G» ((fun a => θ a • V a)-node.localReal) y u w) price

private theorem transport_joint_jet {J : ℕ} {v : Pos} {O U : Set X} {x : X} {p : ℝ} {f g : X → ℝ}
    (opU : IsOpen U) (xU : x ∈ U) (uO : U ⊆ O) (paid : ForcingJet J v U {x} f p)
    (joint : EqOn g f O) : ForcingJet J v U {x} g p :=
  ForcingJet.congr opU (singleton_subset_iff.mpr xU) paid (fun _ hy => joint (uO hy))

set_option diagnostics true in
/-- Both the ordinary material estimate and its placed comparison are read
on the transported chart of the same site. The true forward material supplies
its chart and its entire reconstructed position in these coordinates. -/
theorem exists_transported_pivot_joint_projection {«ι» P₀ : Type*} [Fintype «ι»] [NormedAddCommGroup P₀]
    [NormedSpace ℝ P₀] {oldF : M → E (criticalDim n)} {oldμ : ℝ}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (template : NormalMeanChart S k oldF (site.chart i) oldμ)
    (frame : E n → E k →L[ℝ] E (criticalDim n)) (str : E n → E k →L[ℝ] E k)
    (O Z₀ : Set (E n)) (op : IsOpen O) (sub : O⊆template.domain) (covered : template.support⊆O)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {Ngeo : ℕ}
    (geo : PhysicalSourceRowGeometry template.stress site.slope (site.G ∘ ((site.chart i).symm : E n → M))
      frame str O Z₀ ell Δ Ngeo cG G₀ R₀ R_B F₀ E₀)
    (order J N : ℕ) (α : ℝ) (hm : 0<site.slope)
    (K Ω : Set P₀) (ck : IsCompact K) (ko : K⊆Ω) (H : P₀ → Matrix (Fin n) (Fin n) ℂ)
    (ξ : P₀ → StrongDual ℝ (E n)) (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs,SmoothColumnOn Ω f) (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pd : ∀ p∈Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) (χ : E n → ℝ) (compact : HasCompactSupport χ)
    (smooth : ContDiff ℝ ∞ χ) (one : ∀ y : E n,‖y‖<1 → χ y=1) :
    let «G» := site.G ∘ ((site.chart i).symm : E n → M)
    let «D» : NormalMeanChart S k site.G (site.chart i) site.slope :=
      PhysicalSourceRowGeometry.transportMeanChart (F:=site.G) (e:=site.chart i) (μ:=site.slope)
        template frame str O Z₀ op sub covered geo
    PhysicalShapeRowSource site.slope α «G» frame str O →
    transportedPivotEstimates (κ := κ) (κ₀ := κ₀) site i template frame str O order J N K Ω ko H ξ fs
      symm pd χ «G» «D» := by
  classical
  intro «G» «D» shape
  unfold transportedPivotEstimates
  let idStrength := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
  have trueShape : PhysicalShapeRowSource site.slope α «G» «D».frame idStrength «D».domain :=
    ⟨shape.positive,shape.regular,shape.floor⟩
  have pricePack := exists_ordinary_pivot_outer_metric_jets
    (F:=site.G) (e:=site.chart i) (μ:=site.slope) (κ:=κ) (κ₀:=κ₀) «D» order J N α hm K Ω ck ko H ξ fs sH sξ sc symm pd χ compact smooth one trueShape geo.immersion
  let C := pricePack.choose
  have amps := pricePack.choose_spec
  let amp := amps.choose
  have cuts := amps.choose_spec
  let cut := cuts.choose
  have tails := cuts.choose_spec
  let tail := tails.choose
  have estimates := tails.choose_spec
  have source := estimates.2.2.2.2
  refine Exists.intro C (Exists.intro amp (Exists.intro cut (Exists.intro tail ?_)))
  refine And.intro estimates.1 (And.intro estimates.2.1 (And.intro estimates.2.2.1 (And.intro estimates.2.2.2.1 ?_)))
  intro p hp z hz b₀ l sample basis dim ordinary pair Z rows L B T M₀ W H' ξ' P probe cols unit card reserve vs
  have neighborhoods := source p hp z hz b₀ l sample basis dim ordinary probe cols unit card reserve
  let U := neighborhoods.choose
  have localData := neighborhoods.choose_spec
  have opU : IsOpen U := localData.1
  have uO : U ⊆ O := localData.2.2.1
  have localPrice := localData.2.2.2
  refine ⟨U,opU,localData.2.1,uO,?_⟩
  intro A aU compactA
  have compactData := localPrice A aU compactA
  let C₀ := compactData.choose
  have bounds := compactData.choose_spec
  let P₁ := bounds.choose
  have control := bounds.choose_spec
  have table := control.2.2
  refine ⟨C₀,P₁,control.1,control.2.1,?_⟩
  intro x v d b b1 db fast segment same ρ hr η forward node cov θ V y₀ cost u w t price
  have original : ForcingJet J v U {x} (fun y => θ y*(site.slope⁻¹*incrementsCoordinateMetricVariation «G» V y u w)+
      2*cutoffStress template.stress θ cov y t) price :=
    table x v d b b1 db fast segment same ρ hr u w
  refine ⟨original,?_⟩
  have atOne := segment 1 (by simp)
  have xU : x∈U := aU (by simpa only [one_smul,show z+(x-z)=x by abel] using atOne)
  have chart : node.chart=site.chart i := congrArg site.chart forward.source
  have target : O⊆node.chart.target := by rw [chart]; exact sub.trans template.inside
  have normalized : (site.scale:ℝ)⁻¹ • (site.reference ∘ (node.chart.symm : E n → M))=«G» := by rw [chart]; rfl
  have placed : node.localReal = reconstructedPosition template.stress site.slope «G»
      (fun y => θ y • cov y) frame str := by
    funext y
    exact congrFun forward.realField y
  have joint : EqOn (fun y => node.sourceProjection site.reference site.σ u w y+
      site.slope⁻¹*incrementsCoordinateMetricVariation «G» ((fun a => θ a • V a)-node.localReal) y u w)
      (fun y => θ y*(site.slope⁻¹*incrementsCoordinateMetricVariation «G» V y u w)+
        2*cutoffStress template.stress θ cov y t) O := by
    intro y hy
    exact transport_joint_in_chart (n:=n) (k:=k) node site.reference site.smooth site.scale site.slope hm
      template.stress frame str α O op target θ cov (observationCut_smooth χ smooth z d ρ).contDiffOn
      (covectorChannel_smooth false _ (pulledPrimary_smooth (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)).contDiffOn
      geo.frameSmooth geo.strengthSmooth «G» normalized shape geo.immersion geo.normal placed y hy u w
  exact transport_joint_jet opU xU uO original joint

open GlobalEmbedding.Upgrade NewBatch01 Coefficients.Continuation Metric in
/-- On the elected ordinary sheet one fixed minor serves the full angular
body. The finite transport denominators are separated first at its marked
surd and then on a single neighborhood, before the affine scale is set. -/
theorem exists_marked_cell_transport_window {r : ℕ} {P K₁ : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [FiniteDimensional ℝ K₁]
    («D» : NormalMeanChart S k F e μ) (x₀ : E n) (hx : x₀∈«D».domain)
    (s : NativeCubicCenter r «D».stress («D».metric x₀) (e₀).toBasis («D».row x₀) (fderiv ℝ «D».row x₀) P K₁ κ₀)
    (c : NativeMarkedCell r (E n) P (E n) S (E k) (Fin n)) (opened : IsOpen c.guard)
    (smooth : c.smoothOnGuard) {law : Measure (NativeMarkSource r c.d)} {support : Set (NativeMarkSource r c.d)}
    (works : c.works «D».stress («D».metric x₀) (e₀).toBasis s law support («D».nativeChartJet x₀))
    (basis : Module.Basis κ ℝ («D».row x₀).ker) (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (order : ℕ) :
    let inc := «D».nativeCellPoint c
    let ξ := fun p => s.chart (1,c.angle (inc p))
    let o := (x₀,c.sectionPoint («D».nativeChartJet x₀))
    ∃ graph : KernelAtlasChart «D».row («D».row x₀).ker x₀, graph.domain⊆«D».domain ∧ ∃ rank : ℕ, rank+2=n ∧
    ∃ (probe : Matrix (Fin rank) κ ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
      (U : Set (E n × NativeMarkSource r c.d)), IsOpen U ∧ o∈U ∧
      (∀ p∈U, let a := inc p
        let pair := nativePhysicalPair «D».stress («D».metric p.1) (e₀).toBasis («D».row p.1) (fderiv ℝ «D».row p.1)
          (ξ p) (c.right a) (c.left a)
        let Z := sqrtWeightedColumns (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (c.hessian a)) pair.1
        let rows := nativeGraphRows «D» graph basis p.1
        p.1∈graph.domain ∧ a∈c.guard ∧
        NativePhysicalSampleAt «D».stress («D».metric p.1) (e₀).toBasis («D».row p.1) (fderiv ℝ «D».row p.1)
          (ξ p) (c.right a) (c.left a) (c.hessian a) ∧
        Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker=2 ∧
        (probe*(Complex.I • physicalKernelSymbol «D».stress rows (ξ p) p.1)*cols).det≠0 ∧
        ∀ u≤3*order+n, ∀ v≤3*order+n, ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
          ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)≠0) ∧
      ∀ body : Set (NativeMarkSource r c.d), IsCompact body → ∃ ε>0, ∃ a₀>0,
        ∀ x∈ball x₀ ε, ∀ a∈Ioc (0:ℝ) a₀, MapsTo (fun θ => (x,c.sectionPoint («D».nativeChartJet x)+a • θ)) body U := by
  classical
  intro inc ξ o
  let field := markedCellAngularField «D» (e₀).toBasis x₀ hx s c opened smooth works
  obtain ⟨graph,inD⟩ := exists_native_kernel_graph «D» x₀ hx
  let dom := field.guard ∩ Prod.fst ⁻¹' graph.domain
  have opDom : IsOpen dom := field.isOpen_guard.inter (graph.isOpen_domain.preimage continuous_fst)
  have hDom : o∈dom := ⟨field.anchor,graph.center_mem⟩
  obtain ⟨hw,sectionReg,_,_,_,_,surd,_,_,_,_,onGuard,onSheet,_⟩ := works
  have cell {p} (hp : p∈dom) : inc p∈c.guard := hp.1.2
  have ordinary (p) (hp : p∈dom) : Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker=2 := by
    obtain ⟨hit,_,sheet⟩ := onSheet (inc p) (cell hp)
    exact ((sheet _ hit).2 rfl).1
  obtain ⟨rankEq,probe,cols,W,opW,oW,wD,pivot,_,_⟩ := exists_ordinary_material_pivot «D» graph basis inD balance
    dom opDom Prod.fst ξ contDiffOn_fst (fun _ hp => hp.2) (field.face.mono inter_subset_left)
    field.right field.left field.hessian (fun p hp => field.physical p hp.1) ordinary o hDom
  let rate := fun t : (E n × ((S →L[ℝ] E k) × (E n →L[ℝ] S →L[ℝ] E k))) × NativeMarkSource r c.d =>
    nativePhysicalRatio «D».stress («D».metric x₀) (e₀).toBasis t.1.2.1 t.1.2.2
      (s.chart (1,c.angle t)) (c.right t) (c.left t) (c.hessian t)
  let rr := fun p => rate (inc p)
  have regInc := («D».nativeCellPoint_smooth c).contDiffAt
    ((«D».openDomain.preimage continuous_fst).mem_nhds (show o.1∈«D».domain from hx))
  have rrCont : ContinuousAt rr o := ((onGuard (inc o) hw).2.comp o regInc).continuousAt
  have eqSurd : rr o = quadraticSurd c.surd := surd
  have irr : Irrational (rr o) := by rw [eqSurd]; exact quadraticSurd_irrational c.surd
  let rat := fun q : Fin (3*order+n+1) × Fin (3*order+n+1) => ((q.2.val:ℝ)+1)/((q.1.val:ℝ)+1)
  have avoid : rr o∉range rat := by
    rintro ⟨⟨u,v⟩,eq⟩
    apply irr
    refine ⟨((v.val:ℚ)+1)/((u.val:ℚ)+1),?_⟩
    push_cast
    exact eq
  have hnear : W ∩ rr ⁻¹' (range rat)ᶜ ∈ 𝓝 o :=
    inter_mem (opW.mem_nhds oW) (rrCont.preimage_mem_nhds ((finite_range rat).isClosed.isOpen_compl.mem_nhds avoid))
  obtain ⟨δ,δpos,hit⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨graph,inD,_,rankEq,probe,cols,ball o δ,isOpen_ball,mem_ball_self δpos,?_,?_⟩
  · intro p hp a pair Z rows
    have wp := (hit hp).1
    have dp := wD wp
    have hZ := field.physical p dp.1
    refine ⟨dp.2,cell dp,hZ,ordinary p dp,pivot p wp,?_⟩
    have ratio : rr p=spectralRatio (gramCross Z) (gramDet Z) :=
      native_ground_ratio_metric «D».stress («D».row p.1) («D».onto p.1 (inD dp.2)) («D».metric x₀) («D».metric p.1)
        («D».positive x₀ hx) («D».positive p.1 (inD dp.2)) (e₀).toBasis _ _ _ _ hZ.1 _
    have pos : (twoColumnGram Z).PosDef := by
      rw [show twoColumnGram Z=phaseRowGram pair.1 pair.2 from sqrtWeightedColumns_gram_eq_phaseRowGram
        (c.hessian a) pair.1 pair.2 hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2.1.posSemidef]
      exact hZ.2.2.2.2.2.2.1
    intro u hu v hv cancel
    have neg := (signed_gram_eigenvalues Z pos).2.1
    apply (hit hp).2
    refine ⟨(⟨u,by omega⟩,⟨v,by omega⟩),?_⟩
    rw [ratio]
    change ((v:ℝ)+1)/((u:ℝ)+1)=spectralPlus (gramCross Z) (gramDet Z)/|spectralMinus (gramCross Z) (gramDet Z)|
    rw [abs_of_neg neg]
    apply (div_eq_div_iff (by positivity) (neg_ne_zero.mpr neg.ne)).mpr
    nlinarith only [cancel]
  · intro body compact
    obtain ⟨a₀,ap,tube⟩ := exists_native_affine_body_scale body compact o δ δpos
    have jetCont := («D».nativeChartJet_smooth.contDiffAt («D».openDomain.mem_nhds hx)).continuousAt
    have rawCont := sectionReg.continuousAt.comp jetCont
    have nearX : ∀ᶠ x in 𝓝 x₀, x∈ball x₀ (δ/4) ∧ c.sectionPoint («D».nativeChartJet x)∈ball o.2 (δ/4) :=
      by
        filter_upwards [Metric.ball_mem_nhds x₀ (show 0 < δ/4 by positivity),
          rawCont.preimage_mem_nhds (Metric.ball_mem_nhds o.2 (show 0 < δ/4 by positivity))] with x h₁ h₂
        exact ⟨h₁,h₂⟩
    obtain ⟨ε,ep,small⟩ := Metric.mem_nhds_iff.mp nearX
    exact ⟨ε,ep,a₀,ap,fun x hx a ha => tube x (small hx).1 _ (small hx).2 a ha.1 ha.2⟩

#print axioms exists_marked_cell_transport_window

open GlobalEmbedding.Upgrade Metric in
/-- The elected cell produces a Taylor menu on a compact neighborhood of the
unchanged section. Its coefficients solve the physical transport equations on
the elected graph, including at every point of the original affine angular body. -/
theorem exists_marked_cell_native_taylor_menu {r : ℕ} {P K₁ τ : Type*} [Fintype τ]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [FiniteDimensional ℝ K₁]
    («D» : NormalMeanChart S k F e μ) (x₀ : E n) (hx : x₀∈«D».domain)
    (s : NativeCubicCenter r «D».stress («D».metric x₀) (e₀).toBasis («D».row x₀) (fderiv ℝ «D».row x₀) P K₁ κ₀)
    (c : NativeMarkedCell r (E n) P (E n) S (E k) (Fin n)) (opened : IsOpen c.guard)
    (smooth : c.smoothOnGuard) {law : Measure (NativeMarkSource r c.d)} {support : Set (NativeMarkSource r c.d)}
    (scale : 0<c.scale) (buffer : ℝ) (paid : 0<buffer)
    (cellOn : ∀ raw∈ball («D».nativeChartJet x₀) buffer, c.works «D».stress («D».metric x₀) (e₀).toBasis s law support raw)
    (basis : Module.Basis κ ℝ («D».row x₀).ker) (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (full : Module.Basis τ ℝ S) (order q : ℕ) (χ : E n → ℝ) (regχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (α : ℝ) (shape : PhysicalShapeRowSource μ α (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ y∈«D».domain,Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) y)) :
    let Z₀ := E n × NativeMarkSource r c.d
    let inc := «D».nativeCellPoint c
    let ξ := fun p => s.chart (1,c.angle (inc p))
    let H := fun p => c.hessian (inc p)
    let «G» := F ∘ (e.symm : E n → M)
    let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    ∃ graph : KernelAtlasChart «D».row («D».row x₀).ker x₀, graph.domain⊆«D».domain ∧ ∃ rank : ℕ, rank+2=n ∧
    ∃ (probe : Matrix (Fin rank) κ ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ) (Ω K : Set Z₀),
      IsOpen Ω ∧ IsCompact K ∧ K⊆Ω ∧ (∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) ∧ ContDiffOn ℝ ∞ ξ Ω ∧
      (∀ body : Set (NativeMarkSource r c.d), IsCompact body → ∃ ε>0, ∃ a₀>0, a₀≤c.scale ∧
        ∀ x∈ball x₀ ε, c.works «D».stress («D».metric x₀) (e₀).toBasis s law support («D».nativeChartJet x) ∧
          ∀ a∈Ioc (0:ℝ) a₀, MapsTo (fun θ => (x,c.sectionPoint («D».nativeChartJet x)+a • θ)) body K) ∧
      ∀ (b weight : Z₀ → ℝ), ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ weight Ω →
      ∃ fs : List (Z₀ → Fin n → MvPolynomial (Fin n) ℂ), (∀ f∈fs,SmoothColumnOn Ω f) ∧
        (∀ p∈Ω,
          let pair := nativePhysicalPair «D».stress («D».metric p.1) (e₀).toBasis («D».row p.1) (fderiv ℝ «D».row p.1)
            (ξ p) (c.right (inc p)) (c.left (inc p))
          ∃ hz : p.1∈graph.domain, ∃ sample : NativePhysicalSampleAt «D».stress («D».metric p.1) (e₀).toBasis («D».row p.1)
            (fderiv ℝ «D».row p.1) (ξ p) (c.right (inc p)) (c.left (inc p)) (H p),
          let β := nativeGraphFrame «D» graph basis p.1 hz
          let Z := sqrtWeightedColumns (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)) pair.1
          let arr := physicalStressArrays «D».stress «G» (materialKernelRows «D» p.1 β) (ξ p)
          let M₀ := Complex.I • arr.carrier p.1
          let left : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row p.1) β (c.left (inc p))
            (fun i => (sample.2.1 i).1) i a:ℂ)
          let W := physicalCoframe (H p) sample.2.2.1 sample.2.2.2.2.1
          let Op := (arr.inCoframe W (nativeRoot (H p))).operators 1 (whitenedHessian (H p)) (W p.1)
          let vs := transportCoefficients Op M₀ left (nativeRightColumn (c.right (inc p))) 1
            (realMatrixC (nativeRoot (H p))*pair.1) order (pivotComplement probe cols M₀)
          Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker=2 ∧ (probe*M₀*cols).det≠0 ∧
          (∀ u≤3*order+n, ∀ v≤3*order+n, ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
            ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)≠0) ∧
          fs.map (fun f => f p)=normalizeHistory (b p:ℂ) vs ∧ vs.length=order+1 ∧
            GradedCoefficients vs ∧ CoefficientsVanish Op vs) ∧
        let J₀ := Fin fs.length × Fin 3
        let cap := n*(3*order+1)
        let row := fun (u : Fin fs.length × Fin 3) a => markedReceiverRow full «D».stress μ «G» «D».frame idStr H ξ (fs.get u.1) (3*order) a u.2
        let grade := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
        ∃ T : NativeMaterialBuffer K Ω, ∃ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot J₀ n cap q))) (ℝ × Z₀) n,
          A.mark=globalNativeTaylorMark q cap T row Prod.fst grade b weight ξ H ∧
          A.parameters=Icc (0:ℝ) 1 ×ˢ K ∧ A.cutoff=χ ∧ A.coordinate=frozenCoordinate ∧
          A.grade=nativeSlotGrade (n:=n) cap q (fun u : Fin fs.length × Fin 3 => u.2.val) ∧
          A.powers=nativeSlotPowers (J:=J₀) cap q := by
  classical
  intro Z₀ inc ξ H «G» idStr
  let o : Z₀ := (x₀,c.sectionPoint («D».nativeChartJet x₀))
  have works := cellOn («D».nativeChartJet x₀) (mem_ball_self paid)
  let field := markedCellAngularField «D» (e₀).toBasis x₀ hx s c opened smooth works
  obtain ⟨graph,inD,rank,rankEq,probe,cols,V,opV,oV,live,_⟩ :=
    exists_marked_cell_transport_window «D» x₀ hx s c opened smooth works basis balance order
  have visible {p : Z₀} (hp : p∈V) : p∈field.guard := ⟨inD (live p hp).1,(live p hp).2.1⟩
  have sH (i j : Fin n) : ContDiffOn ℝ ∞ (fun p : Z₀ => H p i j) V :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp field.smoothHessian i) j).mono (fun _ => visible)
  have symm (p : Z₀) (hp : p∈V) := (live p hp).2.2.1.2.2.1
  have pos (p : Z₀) (hp : p∈V) := (live p hp).2.2.1.2.2.2.2.1
  obtain ⟨Ω,W,op,opW,origin,inV,forward,back⟩ := exists_native_whitened_window V opV «D».domain «D».openDomain H
    Prod.fst sH contDiffOn_fst symm pos o oV hx
  obtain ⟨δ,δpos,band⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds origin)
  let K : Set Z₀ := closedBall o (δ/2)
  have ck : IsCompact K := isCompact_closedBall _ _
  have ko : K⊆Ω := fun p hp => band (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hp) (by linarith)))
  have see : Ω⊆field.guard := fun _ h => visible (inV h)
  refine ⟨graph,inD,rank,rankEq,probe,cols,Ω,K,op,ck,ko,fun i j => (sH i j).mono inV,field.face.mono see,?_,?_⟩
  · intro body compact
    obtain ⟨a₀,ap,tube⟩ := exists_native_affine_body_scale body compact o (δ/2) (by positivity)
    have chart := («D».nativeChartJet_smooth.contDiffAt («D».openDomain.mem_nhds hx)).continuousAt
    have raw := works.2.1.continuousAt.comp chart
    have hnear : ∀ᶠ x in 𝓝 x₀, «D».nativeChartJet x∈ball («D».nativeChartJet x₀) buffer ∧
        x∈ball x₀ ((δ/2)/4) ∧ c.sectionPoint («D».nativeChartJet x)∈ball o.2 ((δ/2)/4) :=
      by
        filter_upwards [chart.preimage_mem_nhds (ball_mem_nhds _ paid),
          Metric.ball_mem_nhds x₀ (show 0 < (δ/2)/4 by positivity),
          raw.preimage_mem_nhds (Metric.ball_mem_nhds o.2 (show 0 < (δ/2)/4 by positivity))] with x h₁ h₂ h₃
        exact ⟨h₁,h₂,h₃⟩
    obtain ⟨ε,ep,hit⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨ε,ep,min a₀ c.scale,lt_min ap scale,min_le_right _ _,?_⟩
    intro x hx
    have here := hit hx
    exact ⟨cellOn _ here.1,fun a ha θ hθ => ball_subset_closedBall
      (tube x here.2.1 _ here.2.2 a ha.1 (ha.2.trans (min_le_left _ _)) hθ)⟩
  intro b weight sb sw
  let rows := fun p : Z₀ => nativeGraphRows «D» graph basis p.1
  let car := fun p : Z₀ => physicalKernelSymbol «D».stress (rows p) (ξ p)
  let con := fun p : Z₀ => physicalConnectionMatrix «D».stress «G» (rows p)
  let dir := fun (p : Z₀) i => physicalKernelSymbol «D».stress (rows p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
  let L := fun (p : Z₀) i a => (nativeGraphLeft «D» graph basis (c.left (inc p)) i a:ℂ)
  let B := fun p : Z₀ => nativeRightColumn (c.right (inc p))
  let U := fun p : Z₀ => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
  let R := fun p : Z₀ => pivotComplement probe cols (Complex.I • car p p.1)
  let Q := fun p : Z₀ => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b p:ℂ)
  let fs := materialCoefficients Q R L B 1 U (fun p => (b p:ℂ)) order
  have centered : MapsTo (Prod.fst : Z₀ → E n) Ω graph.domain := fun _ hp => (live _ (inV hp)).1
  have symbol := nativeGraphSymbol_joint «D» graph basis Ω Prod.fst ξ contDiffOn_fst centered (field.face.mono see)
  have connection := nativeGraphConnection_joint «D» graph basis Ω Prod.fst contDiffOn_fst centered «G»
    (fun y hy => (shape.regular y hy).contDiffWithinAt) imm
  have direction (i : Fin n) := nativeGraphSymbol_joint «D» graph basis Ω Prod.fst
    (fun _ => InnerProductSpace.toDual ℝ (E n) (e₀ i)) contDiffOn_fst centered contDiffOn_const
  have left (i a) : ContDiffOn ℝ ∞ (fun p => L p i a) Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (nativeGraphLeft_smooth «D» graph basis Ω field.left (fun t => (field.smoothLeft t).mono see) i a)
  have right := nativeRightColumn_smoothOn Ω field.right (fun t => (field.smoothRight t).mono see)
  have gram (p) (hp : p∈Ω) := nativeGraph_projected_pair «D» graph basis inD p.1 (centered hp)
    (ξ p) (c.right (inc p)) (c.left (inc p)) (H p) (live p (inV hp)).2.2.1
  have unit (p) (hp : p∈Ω) := (live p (inV hp)).2.2.2.2.1
  have gap (p : Z₀) (hp : p∈Ω) : ∀ u≤3*order+n, ∀ v≤3*order+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U p)) (gramDet (U p))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U p)) (gramDet (U p))≠0 := by
    rw [(gram p hp).2.2.1,(gram p hp).2.2.2]
    exact (live p (inV hp)).2.2.2.2.2
  have entries := fun i j => (sH i j).mono inV
  have sym := fun p hp => symm p (inV hp)
  have pd := fun p hp => pos p (inV hp)
  have sf := native_whitened_material_smooth Ω op «D».domain W opW order H Prod.fst car con dir probe cols L B
    (fun p => (b p:ℂ)) entries contDiffOn_fst sym pd forward back symbol connection direction left right
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sb) unit (fun p hp => (gram p hp).2.1) gap
  obtain ⟨T,A,mark,params,cut,co,gr,powers,same⟩ := exists_native_transport_material_family full «D».stress μ α «G» «D».frame idStr
    K Ω «D».domain W ck ko op «D».openDomain opW shape imm «D».frameSmooth contDiffOn_const «D».normal
    H ξ Prod.fst car con dir probe cols L B b weight order q χ regχ compactχ entries (field.face.mono see)
    contDiffOn_fst sym pd forward back symbol connection direction left right sb sw unit (fun p hp => (gram p hp).2.1) gap
  refine ⟨fs,sf order le_rfl,?_,T,A,mark,params,cut,co,gr,powers⟩
  intro p hp pair
  have hg := centered hp
  have sample := (live p (inV hp)).2.2.1
  refine ⟨hg,sample,?_⟩
  intro β Z arr M₀ left₀ W₀ Op vs
  have eqRows := nativeGraphRows_same «D» graph basis p.1 hg
  have eqLeft : L p=left₀ := by
    ext i a
    exact congrArg Complex.ofReal (congrFun (congrFun
      (nativeGraphLeft_same «D» graph basis p.1 hg _ (fun i => (sample.2.1 i).1)) i) a)
  have raw := same p hp sample.2.2.1 sample.2.2.2.2.1
  have eqU : U p=realMatrixC (nativeRoot (H p))*pair.1 := (gram p hp).1
  change fs.map (fun f => f p)=normalizeHistory (b p:ℂ) (transportCoefficients
    (stressOperators 1 (whitenedHessian (H p)) (W₀ p.1) (sourceCoordinates W₀ (car p))
      (sourceCoordinates W₀ (con p)) (directionCoordinates W₀ (nativeRoot (H p)) (dir p)))
    (Complex.I • car p p.1) (L p) (B p) 1 (U p) order (pivotComplement probe cols (Complex.I • car p p.1))) at raw
  have rowCar : car p=arr.carrier := congrArg (fun t => physicalKernelSymbol «D».stress t (ξ p)) eqRows
  have rowCon : con p=arr.connection := congrArg (physicalConnectionMatrix «D».stress «G») eqRows
  have rowDir : dir p=arr.direction := congrArg (fun t i => physicalKernelSymbol «D».stress t
    (InnerProductSpace.toDual ℝ (E n) (e₀ i))) eqRows
  rw [eqLeft,eqU,rowCar,rowCon,rowDir] at raw
  have rankB := normalChart_cokernel_dimension «D» p.1 (inD hg) balance
  have minor : (probe*M₀*cols).det≠0 := by
    change (probe*(Complex.I • arr.carrier p.1)*cols).det≠0
    rw [←rowCar]
    exact unit p hp
  refine ⟨(live p (inV hp)).2.2.2.1,minor,(live p (inV hp)).2.2.2.2.2,raw,?_⟩
  exact ordinary_pivot_transport_cancellations «D» order p.1 (inD hg) (ξ p) (c.right (inc p)) (c.left (inc p))
    (H p) sample β rankB (live p (inV hp)).2.2.2.1 probe cols minor (by simpa using rankEq.ge)
    (live p (inV hp)).2.2.2.2.2

#print axioms exists_marked_cell_native_taylor_menu

end OrdinaryPivot

open Metric PrimaryGaussianTransport in
/-- Both physical bands put the entire dilated cutoff inside a purchased
ball. The smaller radius retains the determinant loss of the elected cell.
The last implication gives the travel condition on any room containing the
larger ball without assuming that the room is convex. -/
theorem PhysicalIterationStandard.exists_native_cutoff_segment_room {«ι» : Type*} [Fintype «ι»] {r : ℕ}
    (sampling : PhysicalFeedbackParameters n r) (χ : E n → ℝ) (compact : HasCompactSupport χ)
    (room : ℝ) (positive : 0<room) :
    ∃ cap>0, ∀ (atlas : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : Pos) (hs : (s:ℝ)≤1)
      (B : ℕ → TransferBlock) (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
      (F : M → E (criticalDim n)) (σ : ℝ) (state : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas c s hs B g F σ r state → (B r).ε=blockExponent r/2048 →
      state.amplitude≤cap → ∀ exponent : ℝ, blockExponent r≤exponent →
      let h := state.amplitude
      let d : Pos := ⟨Real.sqrt (h^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
      let b := state.width*h^(B r).ε
      let ρ := h^sampling.β
      ∀ z : E n, let inner := ball z (b*room*h^sampling.detLoss)
        primaryCutoffBody (fun y => χ (ρ • y)) z d⊆inner ∧
        (∀ x : E n, ρ • primaryOffset z d x∈tsupport χ → segment ℝ z x⊆inner) ∧
        ∀ O : Set (E n), ball z (b*room)⊆O →
          ∀ x : E n, ρ • primaryOffset z d x∈tsupport χ → x∈O ∧ segment ℝ z x⊆O := by
  have cutCompact : IsCompact (tsupport χ) := compact
  obtain ⟨Mχ,bound⟩ := cutCompact.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let A := |Mχ|+1
  have aPos : 0<A := by dsimp [A]; positivity
  have loss : 0≤sampling.detLoss := add_nonneg sampling.eta_pos.le (mul_nonneg (by positivity) sampling.beta_pos.le)
  let gap := physicalFeedbackMargin r-sampling.β-sampling.detLoss
  have gPos : 0<gap := by dsimp only [gap]; linarith only [sampling.sampling_ratio_gap,sampling.beta_pos]
  let charge := room/(2*A)
  have chPos : 0<charge := div_pos positive (by positivity)
  let cap := charge^gap⁻¹
  have cp : 0<cap := Real.rpow_pos_of_pos chPos _
  have paid : cap^gap=charge := by
    rw [show cap=charge^gap⁻¹ from rfl,←Real.rpow_mul chPos.le,inv_mul_cancel₀ gPos.ne',Real.rpow_one]
  refine ⟨cap,cp,?_⟩
  intro atlas c s hs B g F σ state std reserve small exponent lower h d b ρ z inner
  have hh : 0<h := state.positive
  have hb : 0<b := mul_pos state.width_pos (Real.rpow_pos_of_pos hh _)
  have hρ : 0<ρ := Real.rpow_pos_of_pos hh _
  have hd : 0<(d:ℝ) := d.property
  have budget : A*h^gap<room := by
    have roomCharge : A*charge=room/2 := by dsimp [charge]; field_simp [aPos.ne'] <;> ring
    calc
      _ ≤ A*cap^gap := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le small gPos.le) aPos.le
      _ = room/2 := by rw [paid,roomCharge]
      _ < room := by linarith
  have hL := Real.rpow_pos_of_pos hh sampling.detLoss
  have oneL := Real.rpow_le_one hh.le state.small.le loss
  have size : (d:ℝ)/ρ ≤ b*(h^gap*h^sampling.detLoss) := by
    have ratio : (d:ℝ)/b≤h^(physicalFeedbackMargin r) := (std.spatialPrimary_ratio reserve lower).1
    have product : h^gap*h^sampling.detLoss*h^sampling.β=h^(physicalFeedbackMargin r) := by
      rw [←Real.rpow_add hh,←Real.rpow_add hh]
      congr 1
      dsimp only [gap]
      ring
    apply (div_le_iff₀ hρ).mpr
    calc
      _ ≤ h^(physicalFeedbackMargin r)*b := (div_le_iff₀ hb).mp ratio
      _ = _ := by dsimp only [ρ]; rw [←product]; ring
  have live (x : E n) (hx : ρ • primaryOffset z d x∈tsupport χ) : x∈inner := by
    have measured := bound (ρ • primaryOffset z d x) hx
    change ‖ρ • primaryOffset z d x‖≤Mχ at measured
    have normCap : ‖ρ • primaryOffset z d x‖≤A := measured.trans (by dsimp [A]; linarith only [le_abs_self Mχ])
    have distEq : ((d:ℝ)/ρ) • (ρ • primaryOffset z d x)=x-z := by
      rw [smul_smul,div_mul_cancel₀ _ hρ.ne']
      simp [primaryOffset,smul_smul,hd.ne']
    apply mem_ball.mpr
    rw [dist_eq_norm]
    calc
      _ = ((d:ℝ)/ρ)*‖ρ • primaryOffset z d x‖ := by
        conv_lhs => rw [←distEq]
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hd hρ)]
      _ ≤ (b*(h^gap*h^sampling.detLoss))*A := mul_le_mul size normCap (norm_nonneg _) (by positivity)
      _ = (b*h^sampling.detLoss)*(A*h^gap) := by ring
      _ < (b*h^sampling.detLoss)*room := mul_lt_mul_of_pos_left budget (mul_pos hb hL)
      _ = _ := by ring
  have center : z∈inner := mem_ball_self (mul_pos (mul_pos hb positive) hL)
  have convex : Convex ℝ inner := convex_ball _ _
  have outer : inner⊆ball z (b*room) := Metric.ball_subset_ball
    (mul_le_of_le_one_right (mul_nonneg hb.le positive.le) oneL)
  refine ⟨?_,fun x hx => convex.segment_subset center (live x hx),?_⟩
  · intro x hx
    exact live x ((tsupport_comp_subset_preimage χ (continuous_const_smul ρ : Continuous (fun y : E n => ρ • y)))
      ((primaryCutoffBody_offset (fun y => χ (ρ • y)) z d x).1 hx))
  · intro O roomFits x hx
    exact ⟨roomFits (outer (live x hx)),(convex.segment_subset center (live x hx)).trans (outer.trans roomFits)⟩

#print axioms PhysicalIterationStandard.exists_native_cutoff_segment_room

private theorem primary_undo_rotation (θ a b p q g h : ℝ)
    (frame : Complex.exp (-((θ:ℝ):ℂ)*Complex.I)*((a:ℂ)+Complex.I*(b:ℂ)) =
      (p:ℂ)+Complex.I*(q:ℂ)+Complex.I*((g:ℂ)+Complex.I*(h:ℂ))) :
    a = Real.cos θ*(p-h)-Real.sin θ*(q+g) := by
  let c := Complex.exp (((θ:ℝ):ℂ)*Complex.I)
  have phase : c*(Complex.exp (-((θ:ℝ):ℂ)*Complex.I)) = 1 := by
    dsimp [c]
    rw [neg_mul,Complex.exp_neg,mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  have rot := congrArg (fun t : ℂ ↦ c*t) frame
  change c*(Complex.exp (-((θ:ℝ):ℂ)*Complex.I)*_) = c*_ at rot
  rw [← mul_assoc,phase,one_mul] at rot
  have real := congrArg Complex.re rot
  simp only [c,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] at real
  linarith only [real]

/-- The three terms used in the finite homogeneous transport equation.
The phase contribution uses the opposite quadrature in each slot. -/
def primaryGaussianTransportPiece (S : FixedGaussianSite n M) (F : M → Y) (σ : ℝ)
    (im : Bool) (k : Fin 3) (u v x : X) : ℝ :=
  let «G» := F ∘ (S.chart.symm : X → M)
  let w := (S.width:ℝ)^2
  match k with
  | 0 => σ⁻¹*primaryLCPair «G» (primaryGaussianEnvelope S im) u v x
  | 1 => σ⁻¹*primaryIIPair «G» (primaryGaussianEnvelope S im) u v x
  | 2 => if im then σ⁻¹*primaryPhasePair «G» (primaryGaussianEnvelope S false) S.covector w u v x
         else -σ⁻¹*primaryPhasePair «G» (primaryGaussianEnvelope S true) S.covector w u v x

/-- Directly conjugate the metric of the same two original manifold
fields. Neither the lowered covectors nor the normal components are
independently prescribed, even when the characteristic pencil is singular. -/
theorem primaryGaussianProjection_transport (S : FixedGaussianSite n M)
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) (u v x : X) (hx : x ∈ S.chart.target)
    (imm : Injective (fderiv ℝ (F ∘ (S.chart.symm : X → M)) x)) :
    let θ := GaussianPrimary.phase S.covector S.center x/(S.width:ℝ)^2
    S.sourceProjection F σ u v x =
      Real.cos θ*(∑ k, primaryGaussianTransportPiece S F σ false k u v x) -
      Real.sin θ*(∑ k, primaryGaussianTransportPiece S F σ true k u v x) := by
  intro θ
  let «G» := F ∘ (S.chart.symm : X → M)
  let P := primaryGaussianEnvelope S false
  let Q := primaryGaussianEnvelope S true
  let w := (S.width:ℝ)^2
  let ψ := GaussianPrimary.phase S.covector S.center
  have g : ContDiffAt ℝ ∞ «G» x :=
    (((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn x hx).contDiffAt
      (S.chart.open_target.mem_nhds hx))
  have hp : DifferentiableAt ℝ P x := (primaryGaussianEnvelope_smooth S false).differentiable (by simp) x
  have hq : DifferentiableAt ℝ Q x := (primaryGaussianEnvelope_smooth S true).differentiable (by simp) x
  have deriv : HasFDerivAt ψ S.covector x := by
    have h : HasFDerivAt ψ (S.covector.comp (ContinuousLinearMap.id ℝ X)) x :=
      S.covector.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const S.center)
    rwa [ContinuousLinearMap.comp_id] at h
  have oscillation := increments_scaled_oscillatory_metric_conjugation «G» P Q ψ w x u v
    (g.differentiableAt (by simp)) hp hq deriv.differentiableAt
  let variation (f : X → Y) := incrementsCoordinateMetricVariation «G» f x u v
  have phaseRead : Complex.exp (-((θ:ℝ):ℂ)*Complex.I)*((variation S.localReal:ℂ)+Complex.I*(variation S.localImag:ℂ)) =
      (variation P:ℂ)+Complex.I*(variation Q:ℂ)+Complex.I*((primaryPhasePair «G» P S.covector w u v x:ℂ)+
        Complex.I*(primaryPhasePair «G» Q S.covector w u v x:ℂ)) := by
    change Complex.exp (-((θ:ℝ):ℂ)*Complex.I)*((variation S.localReal:ℂ)+Complex.I*(variation S.localImag:ℂ)) = _ at oscillation
    rw [oscillation,deriv.fderiv]
    unfold primaryPhasePair
    push_cast
    ring
  have real := primary_undo_rotation θ (variation S.localReal) (variation S.localImag) (variation P) (variation Q)
    (primaryPhasePair «G» P S.covector w u v x) (primaryPhasePair «G» Q S.covector w u v x) phaseRead
  have re := primary_metric_lc_normal «G» P x u v (g.of_le (by simp)) imm hp
  have im := primary_metric_lc_normal «G» Q x u v (g.of_le (by simp)) imm hq
  rw [primaryGaussianProjection_metric S F smooth σ x u v hx]
  change σ⁻¹*variation S.localReal = _
  rw [real]
  change variation P = _ at re
  change variation Q = _ at im
  rw [re,im]
  simp only [Fin.sum_univ_three, primaryGaussianTransportPiece, Bool.false_eq_true, if_false, if_true]
  change σ⁻¹*(Real.cos θ*(_-_)-Real.sin θ*(_+_)) = _
  ring

end Physical

section Coefficients
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Cancel each low polynomial coefficient after summing the three
physical readings, at the level of a full spatial derivative tensor.
Width derivatives at the endpoint are one-sided. The top derivative
comes from the unfactored primitive terms on the whole width segment. -/
theorem primaryTransport_taylor_price (S : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Fin 3 → ℝ → A) (C : Fin 3 → ℝ≥0)
    (smooth : ∀ i, ContDiffOn ℝ (S+1) (f i) (Icc 0 t))
    (cancel : ∀ k ≤ S, ∑ i, iteratedDerivWithin k (f i) (Icc 0 t) 0 = 0)
    (top : ∀ i, ∀ s ∈ Icc 0 t, ‖iteratedDerivWithin (S+1) (f i) (Icc 0 t) s‖ ≤ C i) :
    ‖∑ i, f i t‖ ≤ t^(S+1)*(∑ i, (C i:ℝ)) := by
  classical
  let F := fun s ↦ ∑ i, f i s
  have reg : ContDiffOn ℝ (S+1) F (Icc 0 t) := ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ smooth i)
  have derivative (q : ℕ) (hq : q ≤ S+1) (s : ℝ) (hs : s ∈ Icc 0 t) :
      iteratedDerivWithin q F (Icc 0 t) s = ∑ i, iteratedDerivWithin q (f i) (Icc 0 t) s := by
    exact iteratedDerivWithin_fun_sum hs (uniqueDiffOn_Icc ht)
      (fun i _ ↦ (smooth i s hs).of_le (by exact_mod_cast hq))
  have end0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.le⟩
  have empty : taylorWithinEval F S (Icc 0 t) 0 t = 0 := by
    rw [taylor_within_apply]
    exact Finset.sum_eq_zero (fun j hj ↦ by
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [derivative j (by omega) 0 end0,cancel j hj',smul_zero])
  have cap (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖iteratedDerivWithin (S+1) F (Icc 0 t) s‖ ≤ ∑ i, (C i:ℝ) := by
    rw [derivative _ le_rfl s hs]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ top i s hs))
  have bound := taylor_mean_remainder_bound ht.le reg (right_mem_Icc.mpr ht.le) cap
  rw [empty,sub_zero,sub_zero] at bound
  have one : (1:ℝ) ≤ S.factorial := by exact_mod_cast Nat.factorial_pos S
  exact bound.trans ((div_le_self (by positivity) one).trans_eq (mul_comm _ _))

end Coefficients

section Remainder
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]

/-- The two finite sums are unmodulated stress residuals. Rotation is
performed exactly once with the affine carrier of the original field. -/
def primaryTransportRotated (S : FixedGaussianSite n M) (row : Bool → X → X → X → ℝ)
    (a b x : X) : ℝ :=
  let θ := GaussianPrimary.phase S.covector S.center x/(S.width:ℝ)^2
  Real.cos θ*row false a b x - Real.sin θ*row true a b x

def primaryTransportPrice (m : ℕ) (freq re im : ℝ) : ℝ :=
  (2:ℝ)^m*(max 1 freq)^m*(re+im)

/-- A slow terminal envelope is remodulated on the actual fast receiver
width. The exact numerical fee comes from the two paid real terminal
rows and the affine phase; its exponent is the full requested m. -/
theorem primaryTransport_rotated_jet (S : FixedGaussianSite n M) (row : Bool → X → X → X → ℝ)
    (m : ℕ) (ell δ : Pos) (slow : (δ:ℝ) ≤ ell) (fast : (δ:ℝ) ≤ (S.width:ℝ)^2)
    (Ω Z : Set X) (op : IsOpen Ω) (inside : Z ⊆ Ω) (a b : X) (fee : Bool → ℝ)
    (jets : ∀ im, ForcingJet m ell Ω Z (row im a b) (fee im*(‖a‖*‖b‖))) :
    ForcingJet m δ Ω Z (primaryTransportRotated S row a b)
      (primaryTransportPrice m ‖S.covector‖ (fee false) (fee true)*(‖a‖*‖b‖)) := by
  let w : Pos := ⟨(S.width:ℝ)^2,sq_pos_of_pos S.width.property⟩
  let θ := fun x ↦ GaussianPrimary.phase S.covector S.center x/(w:ℝ)
  have shrink {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {f : X → U} {C : ℝ}
      {d : Pos} (le : (δ:ℝ) ≤ d) (j : ForcingJet m d Ω Z f C) : ForcingJet m δ Ω Z f C := by
    simpa only [max_eq_left ((div_le_one d.property).2 le),one_pow,one_mul] using
      j.change_width (v:=δ) (U':=Ω) (Z':=Z) (le_refl m) Subset.rfl Subset.rfl
  have cs := shrink (d:=w) fast (spatialPrimary_affine_trig Real.cos Real.contDiff_cos
    Real.abs_iteratedDeriv_cos_le_one S.covector S.center w m Ω Z)
  have sn := shrink (d:=w) fast (spatialPrimary_affine_trig Real.sin Real.contDiff_sin
    Real.abs_iteratedDeriv_sin_le_one S.covector S.center w m Ω Z)
  have product := ForcingJet.sub op inside (ForcingJet.product op inside cs (shrink slow (jets false)))
    (ForcingJet.product op inside sn (shrink slow (jets true)))
  apply product.increase
  unfold primaryTransportPrice
  exact le_of_eq (by ring)

/-- The physical scale t=d/b stays positive throughout the operation.
Use normalized width jets of the explicit primitive functions before
taking the terminal quotient. The lower coefficient identities are on
the sum of LC, normal-Hessian and cross-phase terms, not on each in
isolation. -/
def primaryTransportNormalized (field : Bool → Fin 3 → ℝ → X → X → X → ℝ)
    (t : ℝ) (steps : ℕ) (im : Bool) (u v x : X) : ℝ :=
  (t^steps)⁻¹ * (∑ i, field im i t u v x)

theorem primaryTransport_normalized_jets (field : Bool → Fin 3 → ℝ → X → X → X → ℝ)
    (t : Pos) (S m : ℕ) (ell : Pos) (Ω Z : Set X) (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (price : Bool → Fin 3 → ℝ≥0) (im : Bool) (a b : X)
    (regular : ∀ i, ContDiffOn ℝ ∞ (field im i t a b) Ω)
    (widthReg : ∀ i x, x ∈ Z → ∀ q ≤ m, ContDiffOn ℝ (S+1)
      (fun s ↦ iteratedFDeriv ℝ q (field im i s a b) x) (Icc 0 (t:ℝ)))
    (cancel : ∀ x ∈ Z, ∀ q ≤ m, ∀ j ≤ S,
      ∑ i, iteratedDerivWithin j (fun s ↦ iteratedFDeriv ℝ q (field im i s a b) x) (Icc 0 (t:ℝ)) 0 = 0)
    (highest : ∀ i x, x ∈ Z → ∀ q ≤ m, ∀ s ∈ Icc 0 (t:ℝ),
      (ell:ℝ)^q*‖iteratedDerivWithin (S+1) (fun p ↦ iteratedFDeriv ℝ q (field im i p a b) x) (Icc 0 (t:ℝ)) s‖ ≤
        (price im i:ℝ)*(‖a‖*‖b‖)) :
    ForcingJet m ell Ω Z (primaryTransportNormalized field t (S+1) im a b)
      ((∑ i, (price im i:ℝ))*(‖a‖*‖b‖)) := by
  classical
  let total := fun x ↦ ∑ i, field im i t a b x
  have smooth : ContDiffOn ℝ ∞ total Ω := ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ regular i)
  have full : ContDiffOn ℝ ∞ (primaryTransportNormalized field t (S+1) im a b) Ω := by
    change ContDiffOn ℝ ∞ (fun y => (((t:ℝ)^(S+1))⁻¹ : ℝ) • total y) Ω
    exact smooth.const_smul (((t:ℝ)^(S+1))⁻¹)
  refine ⟨full,full.of_le (by simp),mul_nonneg (Finset.sum_nonneg (fun i _ ↦ (price im i).2))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)),?_⟩
  intro q hq x hx
  let funs := fun i (s : ℝ) ↦ iteratedFDeriv ℝ q (field im i s a b) x
  let amount := fun i ↦ (price im i:ℝ)*(‖a‖*‖b‖)/(ell:ℝ)^q
  have quo : 0 < (ell:ℝ)^q := pow_pos ell.property _
  let C : Fin 3 → ℝ≥0 := fun i ↦ ⟨amount i,div_nonneg (mul_nonneg (price im i).2
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) quo.le⟩
  have localTaylor := primaryTransport_taylor_price S t.property funs C
    (fun i ↦ widthReg i x hx q hq) (cancel x hx q hq) (fun i s hs ↦
      (le_div_iff₀ quo).mpr (by simpa only [mul_comm ((ell:ℝ)^q)] using highest i x hx q hq s hs))
  have atX := op.mem_nhds (inside hx)
  have smoothX : ContDiffAt ℝ q total x := (smooth.contDiffAt atX).of_le (by simp)
  change (ell:ℝ)^q * ‖iteratedFDeriv ℝ q (fun y => (((t:ℝ)^(S+1))⁻¹ : ℝ) • total y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' smoothX,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos t.property _))]
  have totalJets : iteratedFDeriv ℝ q total x = ∑ i, funs i t := by
    rw [show total = ∑ i, field im i t a b by funext y; simp only [total,Finset.sum_apply]]
    exact iteratedFDeriv_sum_apply (fun i _ ↦ ((regular i).contDiffAt atX).of_le (by simp))
  rw [totalJets]
  have divided := mul_le_mul_of_nonneg_left localTaylor (inv_nonneg.mpr (pow_nonneg t.property.le (S+1)))
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero (S+1) t.property.ne'),one_mul] at divided
  apply (mul_le_mul_of_nonneg_left divided quo.le).trans_eq
  change (ell:ℝ)^q * (∑ i, (price im i : ℝ) * (‖a‖ * ‖b‖) / (ell:ℝ)^q) =
    (∑ i, (price im i : ℝ)) * (‖a‖ * ‖b‖)
  rw [← Finset.sum_div,← Finset.sum_mul, mul_comm ((ell:ℝ)^q), div_mul_cancel₀ _ quo.ne']

/-- Each primitive width extension is tested at the original mark
before differentiating. Its signed sum gives the C projection germ
and the exact scale w(d/b)^(S+1). This identity also holds outside
the compact footprint as long as the source equalities hold there. -/
theorem primaryTransport_projection_germ (S : FixedGaussianSite n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (σ : ℝ) (buffer : Pos) (steps : ℕ) (Ω : Set X) (op : IsOpen Ω) (inChart : Ω ⊆ S.chart.target)
    (imm : ∀ x ∈ Ω, Injective (fderiv ℝ (F ∘ (S.chart.symm : X → M)) x))
    (field : Bool → Fin 3 → ℝ → X → X → X → ℝ)
    (atMark : ∀ im i x, x ∈ Ω → ∀ u v, primaryGaussianTransportPiece S F σ im i u v x =
      (S.width:ℝ)^2*field im i ((S.width:ℝ)/buffer) u v x) (x : X) (hx : x ∈ Ω) (u v : X) :
    let t := (S.width:ℝ)/buffer
    S.sourceProjection F σ u v =ᶠ[𝓝 x]
      (((S.width:ℝ)^2*t^steps) • primaryTransportRotated S (primaryTransportNormalized field t steps) u v) := by
  intro t
  filter_upwards [op.mem_nhds hx] with y hy
  rw [primaryGaussianProjection_transport S F smooth σ u v y (inChart hy) (imm y hy)]
  have pieces (im : Bool) : (∑ i, primaryGaussianTransportPiece S F σ im i u v y) =
      (S.width:ℝ)^2 * ∑ i, field im i t u v y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ atMark im i y hy u v)
  rw [pieces false,pieces true]
  simp only [primaryTransportRotated,primaryTransportNormalized,Pi.smul_apply,smul_eq_mul]
  have nz : t^steps ≠ 0 := pow_ne_zero _ (div_pos S.width.property buffer.property).ne'
  field_simp [nz] <;> ring

end Remainder

section Purchase
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]

/-- The row actually passed to both reconstruction consumers. The
normalization uses the same positive buffer as the nominal expansion;
it does not involve the error price or a supremum over future marks. -/
def primaryTransportFinalRow («D» : FixedGaussianSite n M) (buffer : Pos) (steps : ℕ)
    (fields : Bool → Fin 3 → ℝ → X → X → X → ℝ) : X → X → X → ℝ :=
  primaryTransportRotated «D» (primaryTransportNormalized fields ((«D».width:ℝ)/buffer) steps)

/-- A single producer for the three primitive inputs of the spatial
first-weight consumer. Form each positive-width residual only after
all its low coefficients have cancelled; the last supplied prices are
mixed derivatives of the primitive, unfactored deformation. -/
theorem primaryTransportFinalRow_spec («D» : FixedGaussianSite n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (σ : ℝ) (buffer ell δ : Pos) (S m : ℕ) (Ω : Set X) (op : IsOpen Ω) (inside : «D».footprint ⊆ Ω)
    (target : Ω ⊆ «D».chart.target) (imm : ∀ x ∈ Ω, Injective (fderiv ℝ (F ∘ («D».chart.symm : X → M)) x))
    (slower : (δ:ℝ) ≤ ell) (fast : (δ:ℝ) ≤ («D».width:ℝ)^2)
    (field : Bool → Fin 3 → ℝ → X → X → X → ℝ) (price : Bool → Fin 3 → ℝ≥0)
    (freq : ℝ≥0) (freqBound : ‖«D».covector‖ ≤ freq) :
    let t : Pos := ⟨(«D».width:ℝ)/buffer,div_pos «D».width.property buffer.property⟩
    let I := Icc 0 (t:ℝ)
    let jets := fun im i (x a b : X) (q : ℕ) (s : ℝ) ↦ iteratedFDeriv ℝ q (field im i s a b) x
    let E₀ := primaryTransportPrice m freq (∑ j, (price false j:ℝ)) (∑ j, (price true j:ℝ))
    let row := primaryTransportFinalRow «D» buffer (S+1) field
    (∀ im i x, x ∈ Ω → ∀ a b, primaryGaussianTransportPiece «D» F σ im i a b x = («D».width:ℝ)^2*field im i t a b x) →
    (∀ im i a b, ContDiffOn ℝ ∞ (field im i t a b) Ω) →
    (∀ im i x, x ∈ «D».footprint → ∀ a b q, q ≤ m → ContDiffOn ℝ (S+1) (jets im i x a b q) I) →
    (∀ im x, x ∈ «D».footprint → ∀ a b q, q ≤ m → ∀ j ≤ S,
      ∑ i, iteratedDerivWithin j (jets im i x a b q) I 0 = 0) →
    (∀ im i x, x ∈ «D».footprint → ∀ a b q, q ≤ m → ∀ s ∈ I,
      (ell:ℝ)^q*‖iteratedDerivWithin (S+1) (jets im i x a b q) I s‖ ≤ (price im i:ℝ)*(‖a‖*‖b‖)) →
    (∀ x ∈ «D».footprint, ∀ a b, «D».sourceProjection F σ a b =ᶠ[𝓝 x]
      (((«D».width:ℝ)^2*(t:ℝ)^(S+1)) • row a b)) ∧
    (∀ x ∈ «D».footprint, ∀ a b, ContDiffAt ℝ m (row a b) x) ∧
    ∀ x ∈ «D».footprint, ∀ q ≤ m, ∀ a b, (δ:ℝ)^q*‖iteratedFDeriv ℝ q (row a b) x‖ ≤ E₀*‖a‖*‖b‖ := by
  intro t I jets E₀ row placed reg widthReg cancel highest
  have remJets (a b : X) (im : Bool) := primaryTransport_normalized_jets field t S m ell Ω «D».footprint op
    inside price im a b (fun i ↦ reg im i a b)
    (fun i x hx q hq ↦ widthReg im i x hx a b q hq)
    (fun x hx q hq ↦ cancel im x hx a b q hq)
    (fun i x hx q hq s hs ↦ highest im i x hx a b q hq s hs)
  have paid (a b : X) := primaryTransport_rotated_jet «D» (primaryTransportNormalized field t (S+1))
    m ell δ slower fast Ω «D».footprint op inside a b (fun im ↦ ∑ i, (price im i:ℝ)) (remJets a b)
  refine ⟨fun x hx a b ↦ primaryTransport_projection_germ «D» F smooth σ buffer (S+1) Ω op target imm
    field placed x (inside hx) a b,fun x hx a b ↦ ((paid a b).smooth.contDiffAt (op.mem_nhds (inside hx))).of_le (by simp),?_⟩
  intro x hx q hq a b
  have h := (paid a b).budget.2.2 q hq x hx
  have phaseCost := pow_le_pow_left₀ (show 0 ≤ max 1 ‖«D».covector‖ by positivity) (max_le_max_left 1 freqBound) m
  have fees : 0 ≤ (∑ i, (price false i:ℝ)) + (∑ i, (price true i:ℝ)) := by positivity
  have early := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left phaseCost (show 0 ≤ (2:ℝ)^m by positivity)) fees
  exact h.trans ((mul_le_mul_of_nonneg_right early (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by
    dsimp only [E₀,primaryTransportPrice]
    ring))

end Purchase

section KernelCoefficients
open PrimaryGaussianTransport
variable {M H : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {k : ℕ}
local notation "Nrm" => E k

/-- Stress reading after the normal part in the same pencil has been eliminated.
The dual coefficient and the source of its argument therefore come from
different operations. Their prices can be purchased separately. -/
def primaryKernelArgument (j : H ≃ₗ[ℝ] SymmetricSquare X) (B : X → H →L[ℝ] Nrm)
    (u v x : X) : H :=
  let t := j.symm (symmetricSquareProduct X u v)
  t - metricRowRightInverse (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv (B x) (B x t)

def primaryHighCoefficients (length steps : ℕ) : Finset (Fin length) :=
  Finset.univ.filter fun i ↦ steps ≤ i.val

/-- This terminal row uses only the surviving coefficients. Both its width
powers and the shape projection act on the original stress coefficients. -/
def primaryFiniteKernelRow {length : ℕ} (coeff : Fin length → X → StrongDual ℝ H)
    (argument : X → X → X → H) (steps : ℕ) (t : ℝ) (u v x : X) : ℝ :=
  ∑ i ∈ primaryHighCoefficients length steps, t^(i.val-steps)*coeff i x (argument u v x)

private theorem primaryFiniteKernel_factor {length steps : ℕ} (t : ℝ) (a : Fin length → ℝ)
    (cancel : ∀ i, i.val < steps → a i = 0) :
    ∑ i, t^i.val*a i = t^steps*∑ i ∈ primaryHighCoefficients length steps, t^(i.val-steps)*a i := by
  classical
  rw [Finset.mul_sum]
  unfold primaryHighCoefficients
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : steps ≤ i.val
  · rw [if_pos h,← mul_assoc,← pow_add,Nat.add_sub_of_le h]
  · rw [if_neg h,cancel i (Nat.lt_of_not_ge h),mul_zero]

/-- The initial terms need no individual norm estimate. Their restriction
to the stress kernel vanishes on the original open buffer. The surviving
terms are bounded as full duals, before testing on this particular kernel
or on any particular two tangent vectors. -/
theorem primaryFiniteKernelRow_jet {length : ℕ} (coeff : Fin length → X → StrongDual ℝ H)
    (argument : X → X → X → H) (steps m : ℕ) (t δ : Pos) (small : (t:ℝ) ≤ 1)
    (Ω Z : Set X) (op : IsOpen Ω) (seen : Z ⊆ Ω) (price : Fin length → ℝ≥0) (K : ℝ≥0)
    (high : ∀ i, steps ≤ i.val → ForcingJet m δ Ω Z (coeff i) (price i))
    (kernel : ∀ u v, ForcingJet m δ Ω Z (argument u v) ((K:ℝ)*(‖u‖*‖v‖))) (u v : X) :
    ForcingJet m δ Ω Z (primaryFiniteKernelRow coeff argument steps t u v)
      (((2:ℝ)^m * (∑ i ∈ primaryHighCoefficients length steps, (price i:ℝ)) * K) * (‖u‖*‖v‖)) := by
  classical
  let indices := primaryHighCoefficients length steps
  let E : StrongDual ℝ H →L[ℝ] H →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _
  have contract : ‖E‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f‖ ≤ 1*‖f‖
    simp
  have part (i : Fin length) (hi : i ∈ indices) :
      ForcingJet m δ Ω Z (fun x ↦ (t:ℝ)^(i.val-steps)*coeff i x (argument u v x))
        ((price i:ℝ)*((2:ℝ)^m*K*(‖u‖*‖v‖))) := by
    have h : steps ≤ i.val := (Finset.mem_filter.mp hi).2
    have ev := ForcingJet.bilinear op seen E contract (high i h) (kernel u v)
    have term := ForcingJet.scale op seen ((t:ℝ)^(i.val-steps)) ev
    apply term.increase
    rw [abs_of_nonneg (pow_nonneg t.property.le _)]
    exact (mul_le_of_le_one_left ev.budget.2.1 (pow_le_one₀ t.property.le small)).trans_eq (by ring)
  have total := ForcingJet.sum op seen indices _ _ part
  apply total.increase
  rw [← Finset.sum_mul]
  dsimp only [indices]
  exact le_of_eq (by ring)

/-- The expansion of the full stress is obtained by differentiating the
actual finite covector polynomial. The identity is valid before reading
a kernel direction and before imposing any homogeneous equation. -/
theorem primaryStress_of_finite_covector (j : H ≃ₗ[ℝ] SymmetricSquare X) («G» : X → Y)
    (C : X → X) (length : ℕ) (w t : ℝ) (p : Fin length → X → X)
    (Ω : Set X) (op : IsOpen Ω) (smooth : ∀ i, ContDiffOn ℝ ∞ (p i) Ω)
    (placed : EqOn C (fun y ↦ ∑ i, (w*t^i.val) • p i y) Ω) {x : X} (hx : x ∈ Ω) :
    (2:ℝ) • homogeneousStress j «G» C x =
      w • ∑ i, t^i.val • ((2:ℝ) • homogeneousStress j «G» (p i) x) := by
  classical
  let l := fun i : Fin length ↦ w*t^i.val
  have loc := op.mem_nhds hx
  have reg (i : Fin length) : DifferentiableAt ℝ (p i) x := ((smooth i).contDiffAt loc).differentiableAt (by simp)
  have dx : fderiv ℝ C x = ∑ i, l i • fderiv ℝ (p i) x := by
    rw [(placed.eventuallyEq_of_mem loc).fderiv_eq]
    exact (HasFDerivAt.fun_sum (fun i _ ↦ (reg i).hasFDerivAt.const_smul (l i))).fderiv
  have atx : C x = ∑ i, l i • p i x := placed hx
  have forms : packetLeviCivitaForm «G» C x = ∑ i, l i • packetLeviCivitaForm «G» (p i) x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    let Γ := primaryChristoffel «G» x u v
    change inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u - 2*inner ℝ Γ (C x) = _
    rw [dx,atx]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = l i*(inner ℝ (fderiv ℝ (p i) x u) v + inner ℝ (fderiv ℝ (p i) x v) u -
      2*inner ℝ Γ (p i x))
    ring
  have two (c : X → X) : (2:ℝ) • homogeneousStress j «G» c x =
      integerFeedbackStressRead j (packetLeviCivitaForm «G» c x) := by
    unfold homogeneousStress
    rw [smul_smul]
    norm_num
  simp only [two,forms,map_sum,map_smul,Finset.smul_sum,smul_smul,l]

/-- The homogeneous equations can be handed over as the complete finite
expansion of the *uncorrected full dual* of the chosen covector. Normal
reconstruction projects each coefficient with the actual kernel of the
same shape map. Low coefficients need only annihilate that kernel.
The bound on the surviving duals contains no inverse power of d/b. -/
theorem placed_primary_projection_of_kernel_coefficients («D» : FixedGaussianSite n M)
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (j : H ≃ₗ[ℝ] SymmetricSquare X)
    (σ α : ℝ) (nonzero : σ ≠ 0) (C : X → X)
    (frame : X → Nrm →L[ℝ] Y) (strength : X → Nrm →L[ℝ] Nrm)
    (Ω : Set X) (op : IsOpen Ω) (seen : «D».footprint ⊆ Ω) (inside : Ω ⊆ «D».chart.target)
    (length steps m : ℕ) (buffer δ : Pos) (narrow : («D».width:ℝ) ≤ buffer)
    (coeff : Fin length → X → StrongDual ℝ H) (price : Fin length → ℝ≥0) (K : ℝ≥0) :
    let «G» := F ∘ («D».chart.symm : X → M)
    let B := physicalMaterialShapeRow j σ «G» frame strength
    let argument := primaryKernelArgument j B
    let t := («D».width:ℝ)/buffer
    let row := primaryFiniteKernelRow coeff argument steps t
    let E₀ := (2:ℝ)^m*(∑ i ∈ primaryHighCoefficients length steps, (price i:ℝ))*K
    PhysicalShapeRowSource σ α «G» frame strength Ω →
    (∀ x ∈ Ω, Injective (fderiv ℝ «G» x)) →
    ContDiffOn ℝ ∞ C Ω → ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    (∀ x ∈ Ω, ∀ a : Nrm, frame x (strength x a) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ) →
    EqOn «D».localReal (reconstructedPosition j σ «G» C frame strength) Ω →
    (∀ x ∈ Ω, (2:ℝ) • homogeneousStress j «G» C x =
      («D».width:ℝ)^2 • ∑ i, t^i.val • coeff i x) →
    (∀ i, i.val < steps → ∀ x ∈ Ω, ∀ u v, coeff i x (argument u v x) = 0) →
    (∀ i, steps ≤ i.val → ForcingJet m δ Ω «D».footprint (coeff i) (price i)) →
    (∀ u v, ForcingJet m δ Ω «D».footprint (argument u v) ((K:ℝ)*(‖u‖*‖v‖))) →
    (∀ x ∈ «D».footprint, ∀ u v, «D».sourceProjection F σ u v =ᶠ[𝓝 x]
      (((«D».width:ℝ)^2*t^steps) • row u v)) ∧
    (∀ x ∈ «D».footprint, ∀ u v, ContDiffAt ℝ m (row u v) x) ∧
    ∀ x ∈ «D».footprint, ∀ q ≤ m, ∀ u v, (δ:ℝ)^q*‖iteratedFDeriv ℝ q (row u v) x‖ ≤ E₀*‖u‖*‖v‖ := by
  intro «G» B argument t row E₀ source imm hc hf hs normal placed expansion annihilates high kernel
  let tt : Pos := ⟨t,div_pos «D».width.property buffer.property⟩
  have paid (u v : X) := primaryFiniteKernelRow_jet coeff argument steps m tt δ
    ((div_le_one buffer.property).mpr narrow) Ω «D».footprint op seen price K high kernel u v
  refine ⟨?_,fun x hx u v ↦ ((paid u v).smooth.contDiffAt (op.mem_nhds (seen hx))).of_le (by simp),?_⟩
  · intro x hx u v
    have germ := placed_source_projection_eq_kernel «D» F smooth j σ α nonzero C frame strength
      op seen inside source imm hc hf hs normal placed x hx u v
    apply germ.trans
    filter_upwards [op.mem_nhds (seen hx)] with y hy
    let a := argument u v y
    have dual := congrArg (fun f : StrongDual ℝ H ↦ f a) (expansion y hy)
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul] at dual
    change 2*homogeneousStress j «G» C y a = ((«D».width:ℝ)^2*t^steps)*row u v y
    rw [dual,primaryFiniteKernel_factor t (fun i ↦ coeff i y a)
      (fun i hi ↦ annihilates i hi y hy u v)]
    dsimp only [row,primaryFiniteKernelRow,a]
    ring
  · intro x hx q hq u v
    exact ((paid u v).budget.2.2 q hq x hx).trans_eq (by dsimp only [E₀]; ring)

end KernelCoefficients

section Atlas
variable {M Θ V P «ι» : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype «ι»] [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : Measure Θ} {φ : Θ → V} {N : ℕ}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
variable {model : GaussianPacketModel n P} {L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}

/-- Fill the C endpoint structure itself for the sampled marks. The
angular measure and its nodes are exactly those selected by the caller. -/
def gaussianProjectionRemainder_of_transportCoefficients («D» : GaussianAtlasMarks model L Θ)
    (R : PositiveMomentRule μ φ N) (m S : ℕ) (buffer : Pos) (ell : Fin N → Pos)
    (Ω : Fin N → Set X) (op : ∀ i, IsOpen (Ω i))
    (field : Fin N → Bool → Fin 3 → ℝ → X → X → X → ℝ) (price : Bool → Fin 3 → ℝ≥0) (freq : ℝ≥0) :
    let B := fun i ↦ «D».material (R.node i)
    let t := fun i ↦ (((B i).width:ℝ)/buffer)
    let I := fun i ↦ Icc 0 (t i)
    let jet := fun i im j (x a b : X) (q : ℕ) (p : ℝ) ↦ iteratedFDeriv ℝ q (field i im j p a b) x
    let E₀ := primaryTransportPrice m freq (∑ j, (price false j:ℝ)) (∑ j, (price true j:ℝ))
    (∀ i, (B i).footprint ⊆ Ω i) → (∀ i, Ω i ⊆ (B i).chart.target) →
    (∀ i x, x ∈ Ω i → Injective (fderiv ℝ (L.reference ∘ ((B i).chart.symm : X → M)) x)) →
    (∀ i, L.δ ≤ ell i) → (∀ i, L.δ ≤ ((B i).width:ℝ)^2) → (∀ i, ‖(B i).covector‖ ≤ freq) →
    (∀ i im j x, x ∈ Ω i → ∀ a b, primaryGaussianTransportPiece (B i) L.reference L.σ im j a b x =
      ((B i).width:ℝ)^2*field i im j (t i) a b x) →
    (∀ i im j a b, ContDiffOn ℝ ∞ (field i im j (t i) a b) (Ω i)) →
    (∀ i im j x, x ∈ (B i).footprint → ∀ a b q, q ≤ m → ContDiffOn ℝ (S+1) (jet i im j x a b q) (I i)) →
    (∀ i im x, x ∈ (B i).footprint → ∀ a b q, q ≤ m → ∀ k ≤ S, ∑ j, iteratedDerivWithin k (jet i im j x a b q) (I i) 0 = 0) →
    (∀ i im j x, x ∈ (B i).footprint → ∀ a b q, q ≤ m → ∀ s ∈ I i,
      ((ell i):ℝ)^q*‖iteratedDerivWithin (S+1) (jet i im j x a b q) (I i) s‖ ≤ (price im j:ℝ)*(‖a‖*‖b‖)) →
    «D».ProjectionRemainder R m (S+1) buffer E₀ := by
  intro B t I jet E₀ seen fit imm slow fast frequency placed smooth widthReg coefficients last
  let δ : Pos := ⟨L.δ,Real.rpow_pos_of_pos L.positive _⟩
  have all (i : Fin N) := primaryTransportFinalRow_spec (B i) L.reference L.smooth L.σ buffer (ell i) δ
    S m (Ω i) (op i) (seen i) (fit i) (imm i) (slow i) (fast i) (field i) price freq (frequency i)
    (placed i) (smooth i) (widthReg i) (coefficients i) (last i)
  exact { row := fun i ↦ primaryTransportFinalRow (B i) buffer (S+1) (field i)
          reconstructed := fun i ↦ (all i).1
          smooth := fun i ↦ (all i).2.1
          cost := fun i ↦ (all i).2.2 }


open PrimaryGaussianTransport in
/-- The purchased two-row primitive is used at the original angular nodes.
This version takes the finite expansion of the covector itself and the actual
coefficient equations on the characteristic kernel, prior to any projection
of the Gaussian position. It reuses C's normal reconstruction at each node. -/
def gaussianProjectionRemainder_of_kernel_covectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {k : ℕ}
    («D» : GaussianAtlasMarks model L Θ) (R : PositiveMomentRule μ φ N)
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (α : ℝ) (nz : L.σ ≠ 0)
    (length steps m : ℕ) (buffer : Pos) (Ω : Fin N → Set X) (op : ∀ i, IsOpen (Ω i))
    (C : Fin N → X → X) (p : Fin N → Fin length → X → X)
    (frame : Fin N → X → E k →L[ℝ] Y) (strength : Fin N → X → E k →L[ℝ] E k)
    (price : Fin length → ℝ≥0) (K : ℝ≥0) :
    let D₀ := fun i ↦ «D».material (R.node i)
    let d := fun i ↦ ((D₀ i).width:ℝ)
    let t := fun i ↦ d i/buffer
    let «G» := fun i ↦ L.reference ∘ ((D₀ i).chart.symm : X → M)
    let B := fun i ↦ physicalMaterialShapeRow j L.σ («G» i) (frame i) (strength i)
    let arg := fun i ↦ primaryKernelArgument j (B i)
    let coeff := fun i l x ↦ (2:ℝ) • homogeneousStress j («G» i) (p i l) x
    let δ : Pos := ⟨L.δ,Real.rpow_pos_of_pos L.positive _⟩
    let E₀ := (2:ℝ)^m*(∑ l ∈ primaryHighCoefficients length steps, (price l:ℝ))*K
    (∀ i, d i ≤ buffer) → (∀ i, (D₀ i).footprint ⊆ Ω i) → (∀ i, Ω i ⊆ (D₀ i).chart.target) →
    (∀ i, PhysicalShapeRowSource L.σ α («G» i) (frame i) (strength i) (Ω i)) →
    (∀ i x, x ∈ Ω i → Injective (fderiv ℝ («G» i) x)) →
    (∀ i, ContDiffOn ℝ ∞ (C i) (Ω i)) → (∀ i, ContDiffOn ℝ ∞ (frame i) (Ω i)) →
    (∀ i, ContDiffOn ℝ ∞ (strength i) (Ω i)) →
    (∀ i x, x ∈ Ω i → ∀ z : E k, frame i x (strength i x z) ∈ (LinearMap.range (fderiv ℝ («G» i) x).toLinearMap)ᗮ) →
    (∀ i, EqOn (D₀ i).localReal (reconstructedPosition j L.σ («G» i) (C i) (frame i) (strength i)) (Ω i)) →
    (∀ i l, ContDiffOn ℝ ∞ (p i l) (Ω i)) →
    (∀ i, EqOn (C i) (fun x ↦ ∑ l, ((d i)^2*(t i)^l.val) • p i l x) (Ω i)) →
    (∀ i l, l.val < steps → ∀ x ∈ Ω i, ∀ u v, coeff i l x (arg i u v x) = 0) →
    (∀ i l, steps ≤ l.val → ForcingJet m δ (Ω i) (D₀ i).footprint (coeff i l) (price l)) →
    (∀ i u v, ForcingJet m δ (Ω i) (D₀ i).footprint (arg i u v) ((K:ℝ)*(‖u‖*‖v‖))) →
    «D».ProjectionRemainder R m steps buffer E₀ := by
  intro D₀ d t «G» B arg coeff δ E₀ narrow seen chart source imm hc hf hs orth same smooth poly low high kernel
  have all (i : Fin N) := placed_primary_projection_of_kernel_coefficients (D₀ i) L.reference L.smooth
    j L.σ α nz (C i) (frame i) (strength i) (Ω i) (op i) (seen i) (chart i)
    length steps m buffer δ (narrow i) (coeff i) price K (source i) (imm i) (hc i) (hf i) (hs i)
    (orth i) (same i) (fun _ hx ↦ primaryStress_of_finite_covector j («G» i) (C i) length ((d i)^2)
      (t i) (p i) (Ω i) (op i) (smooth i) (poly i) hx) (low i) (high i) (kernel i)
  exact { row := fun i ↦ primaryFiniteKernelRow (coeff i) (arg i) steps (t i)
          reconstructed := fun i ↦ (all i).1
          smooth := fun i ↦ (all i).2.1
          cost := fun i ↦ (all i).2.2 }

end Atlas

#print axioms primary_metric_lc_normal
#print axioms primaryGaussianProjection_transport
#print axioms primaryTransport_taylor_price
#print axioms primaryTransport_normalized_jets
#print axioms primaryStress_of_finite_covector
#print axioms primaryFiniteKernelRow_jet
#print axioms placed_primary_projection_of_kernel_coefficients
#print axioms primaryTransportFinalRow_spec
#print axioms gaussianProjectionRemainder_of_transportCoefficients
#print axioms gaussianProjectionRemainder_of_kernel_covectors

section PhysicalSlope

open Endpoint.PrimaryGaussianTransport MvPolynomial NewBatch09

private theorem primary_inverse_scalar {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) (B : U →L[ℝ] V) : (c • B).inverse = c⁻¹ • B.inverse := by
  by_cases zero : c = 0
  · simp [zero]
  let L := c • ContinuousLinearMap.id ℝ V
  let L' := c⁻¹ • ContinuousLinearMap.id ℝ V
  have left : L.comp L' = ContinuousLinearMap.id ℝ V := by
    ext x
    simp [L,L',smul_smul,zero]
  have right : L'.comp L = ContinuousLinearMap.id ℝ V := by
    ext x
    simp [L,L',smul_smul,zero]
  have unit : L.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse left right
  have inverse : L.inverse = L' := ContinuousLinearMap.inverse_eq left right
  have scaled : c • B = L.comp B := by ext x; rfl
  rw [scaled,unit.inverse_comp_of_left,inverse]
  ext x
  simp [L']

/-- The transpose and Gram factors scale by c and c² on the original
metric row. The identity also covers the zero value of the total inverse
on a singular Gram operator. -/
theorem metricRowRightInverse_scalar {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : U ≃L[ℝ] StrongDual ℝ U) (B : U →L[ℝ] V) (c : ℝ) :
    metricRowRightInverse H (c • B) = c⁻¹ • metricRowRightInverse H B := by
  have transpose : metricRowTranspose (c • B) = c • metricRowTranspose B := by
    apply ContinuousLinearMap.ext
    intro l
    apply ContinuousLinearMap.ext
    intro x
    change l (c • B x) = c • l (B x)
    exact map_smul l c (B x)
  have gram : metricRowGram H (c • B) = (c*c) • metricRowGram H B := by
    apply ContinuousLinearMap.ext
    intro l
    change c • B (H.symm (metricRowTranspose (c • B) l)) = (c*c) • B (H.symm (metricRowTranspose B l))
    rw [transpose]
    simp only [ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  have scalar : (c*c)⁻¹*c = c⁻¹ := by
    by_cases z : c = 0
    · simp [z]
    · field_simp [z] <;> ring
  apply ContinuousLinearMap.ext
  intro y
  change H.symm (metricRowTranspose (c • B) ((metricRowGram H (c • B)).inverse y)) =
    c⁻¹ • H.symm (metricRowTranspose B ((metricRowGram H B).inverse y))
  rw [transpose,gram,primary_inverse_scalar]
  simp only [ContinuousLinearMap.smul_apply,map_smul,smul_smul,scalar]

variable {S τ Z : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] {k : ℕ}
local notation "Nm" => E k

private theorem primary_material_row_scalar (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    («G» : X → Y) (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (x : X) :
    physicalMaterialShapeRow j μ «G» frame strength x = μ⁻¹ • physicalMaterialShapeRow j 1 «G» frame strength x := by
  have scaled (i : Fin k) :
      normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i) x =
        μ⁻¹ • normalizedNormalShapeRow 1 «G» (physicalShapeColumns frame strength i) x := by
    ext v w
    change μ⁻¹ * _ = μ⁻¹ * ((1 : ℝ)⁻¹ * _)
    simp only [inv_one,one_mul]
  apply ContinuousLinearMap.ext
  intro t
  ext i
  change integerFeedbackStressRead j (normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i) x) t =
    μ⁻¹ • (integerFeedbackStressRead j (normalizedNormalShapeRow 1 «G» (physicalShapeColumns frame strength i) x) t)
  simp only [scaled,map_smul,ContinuousLinearMap.smul_apply]

theorem normalSynthesisMap_physical_slope (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    («G» : X → Y) (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (x : X) :
    normalSynthesisMap j μ «G» frame strength x = μ • normalSynthesisMap j 1 «G» frame strength x := by
  let B := physicalMaterialShapeRow j 1 «G» frame strength x
  let H := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have inverse : metricRowRightInverse H (physicalMaterialShapeRow j μ «G» frame strength x) =
      μ • metricRowRightInverse H B := by
    rw [primary_material_row_scalar j μ «G» frame strength x,metricRowRightInverse_scalar,inv_inv]
  apply ContinuousLinearMap.ext
  intro l
  let sharp := (InnerProductSpace.toDual ℝ Nm).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change frame x (strength x (sharp (l.comp (metricRowRightInverse H (physicalMaterialShapeRow j μ «G» frame strength x))))) =
    μ • frame x (strength x (sharp (l.comp (metricRowRightInverse H B))))
  rw [inverse,ContinuousLinearMap.comp_smul]
  simp only [map_smul]

private theorem primary_ambient_row_scalar (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) («G» : X → Y) (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm)
    (x : X) (a : Fin (criticalDim n)) :
    nativeAmbientRows basis j μ «G» frame strength x a = μ • nativeAmbientRows basis j 1 «G» frame strength x a := by
  unfold nativeAmbientRows
  rw [normalSynthesisMap_physical_slope j μ «G» frame strength x]
  simp only [ambientStressRow,ContinuousLinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

/-- All three rows of the marked physical receiver use the original
slope once. The frame, elected column, Hessian and observation mark
are identical on the two sides. -/
theorem markedReceiverRow_physical_slope (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) («G» : X → Y) (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (f : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (a : Fin (criticalDim n)) (s : Fin 3) (p : Z × X) :
    markedReceiverRow basis j μ «G» frame strength H ξ f «D» a s p =
      (μ : ℂ) • markedReceiverRow basis j 1 «G» frame strength H ξ f «D» a s p := by
  unfold markedReceiverRow
  rw [← rebasePolynomial_scale]
  apply congrArg
  let T := fun t : ℝ ↦ physicalStressArrays j «G» (nativeAmbientRows basis j t «G» frame strength) (ξ p.1)
  have row := primary_ambient_row_scalar basis j μ «G» frame strength p.2 a
  have car (i : Fin n) : (T μ).carrier p.2 a i = (μ : ℂ)*(T 1).carrier p.2 a i := by
    simp only [T,physicalStressArrays,physicalKernelSymbol,row,map_smul,smul_eq_mul,Complex.ofReal_mul]
  have conn (i : Fin n) : (T μ).connection p.2 a i = (μ : ℂ)*(T 1).connection p.2 a i := by
    simp only [T,physicalStressArrays,physicalConnectionMatrix,row,map_smul,smul_eq_mul,Complex.ofReal_mul]
  have direction (t i : Fin n) : (T μ).direction t p.2 a i = (μ : ℂ)*(T 1).direction t p.2 a i := by
    simp only [T,physicalStressArrays,physicalKernelSymbol,row,map_smul,smul_eq_mul,Complex.ofReal_mul]
  have rotated (t i : Fin n) : directionChange (nativeRoot (H p.1)) (fun l ↦ (T μ).direction l p.2) t a i =
      (μ : ℂ)*directionChange (nativeRoot (H p.1)) (fun l ↦ (T 1).direction l p.2) t a i := by
    simp only [directionChange,direction,Finset.mul_sum,mul_left_comm]
  have tangent (i : Fin n) : (tangentialReceiver μ «G» p.2 a i : ℂ) =
      (μ : ℂ)*(tangentialReceiver 1 «G» p.2 a i : ℂ) := by
    simp [tangentialReceiver,map_smul,PiLp.smul_apply,smul_eq_mul]
  have combined (i : Fin n) : (T μ).connection p.2 a i+(tangentialReceiver μ «G» p.2 a i : ℂ) =
      (μ : ℂ)*((T 1).connection p.2 a i+(tangentialReceiver 1 «G» p.2 a i : ℂ)) := by
    rw [conn,tangent,mul_add]
  have sum (b : Fin n → ℂ) (v : Fin n → MvPolynomial (Fin n) ℂ) :
      (∑ i,C ((μ : ℂ)*b i)*v i) = C (μ : ℂ)*∑ i,C (b i)*v i := by
    simp only [map_mul,Finset.mul_sum,mul_assoc]
  fin_cases s
  · change C Complex.I*(∑ i,C ((T μ).carrier p.2 a i)*f p.1 i) =
      (μ : ℂ) • (C Complex.I*(∑ i,C ((T 1).carrier p.2 a i)*f p.1 i))
    simp only [car,sum,smul_eq_C_mul]
    ring
  · change (∑ t,∑ i,C (directionChange _ (fun l ↦ (T μ).direction l p.2) t a i)*_) =
      (μ : ℂ) • (∑ t,∑ i,C (directionChange _ (fun l ↦ (T 1).direction l p.2) t a i)*_)
    simp only [rotated,sum,smul_eq_C_mul,Finset.mul_sum]
  · change (∑ i,C ((T μ).connection p.2 a i+(tangentialReceiver μ «G» p.2 a i : ℂ))*f p.1 i) =
      (μ : ℂ) • (∑ i,C ((T 1).connection p.2 a i+(tangentialReceiver 1 «G» p.2 a i : ℂ))*f p.1 i)
    simp only [combined,sum,smul_eq_C_mul]

/-- The fixed-mark Taylor coefficient at the true slope costs exactly |μ|
times the corresponding coefficient jet of the unit-slope receiver. -/
theorem norm_markedReceiverRow_coeff_jet_physical_slope (basis : Module.Basis τ ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) («G» : X → Y) (frame : X → Nm →L[ℝ] Y)
    (strength : X → Nm →L[ℝ] Nm) (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (f : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (a : Fin (criticalDim n)) (s : Fin 3)
    (p : Z) (b : Fin n →₀ ℕ) (q : ℕ) (x : X) :
    let row := fun t : ℝ ↦ fun y : X ↦ (markedReceiverRow basis j t «G» frame strength H ξ f «D» a s (p,y)).coeff b
    ContDiffAt ℝ q (row 1) x → ‖iteratedFDeriv ℝ q (row μ) x‖ = |μ| * ‖iteratedFDeriv ℝ q (row 1) x‖ := by
  intro row regular
  have same : row μ = (μ : ℂ) • row 1 := by
    funext y
    simp only [row,Pi.smul_apply,markedReceiverRow_physical_slope basis j μ «G» frame strength H ξ f «D» a s (p,y),
      coeff_smul]
  rw [same,iteratedFDeriv_const_smul_apply regular,norm_smul,Complex.norm_real,Real.norm_eq_abs]

private theorem primary_ray_real_scalar (μ : ℝ) (f : X → ℂ) (z v : X) (q : ℕ) :
    rayCoefficient (fun x ↦ μ • f x) z v q = (μ : ℂ)*rayCoefficient f z v q := by
  have jet : iteratedFDeriv ℝ q (fun y ↦ μ • f y) z (fun _ ↦ v) =
      μ • iteratedFDeriv ℝ q f z (fun _ ↦ v) := by
    by_cases zero : μ = 0
    · subst μ
      cases q with
      | zero => simp [iteratedFDeriv_zero_apply]
      | succ q =>
        simp only [zero_smul,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q),Pi.zero_apply,
          ContinuousMultilinearMap.zero_apply]
    let A := μ • ContinuousLinearMap.id ℝ ℂ
    let B := μ⁻¹ • ContinuousLinearMap.id ℝ ℂ
    have ab : A.comp B = ContinuousLinearMap.id ℝ ℂ := by
      ext x
      simp [A,B,smul_smul,zero]
    have ba : B.comp A = ContinuousLinearMap.id ℝ ℂ := by
      ext x
      simp [A,B,smul_smul,zero]
    let e : ℂ ≃L[ℝ] ℂ :=
      { toFun := A
        invFun := B
        left_inv := fun w ↦ DFunLike.congr_fun ba w
        right_inv := fun w ↦ DFunLike.congr_fun ab w
        map_add' := A.map_add
        map_smul' := A.map_smul
        continuous_toFun := A.continuous
        continuous_invFun := B.continuous }
    change iteratedFDeriv ℝ q (e ∘ f) z (fun _ ↦ v) = e (iteratedFDeriv ℝ q f z (fun _ ↦ v))
    rw [e.iteratedFDeriv_comp_left] <;> rfl
  unfold rayCoefficient
  rw [jet]
  simp only [Complex.real_smul]
  ring

private theorem primary_frozenRead_scalar (μ : ℝ) (P Q : X → MvPolynomial (Fin n) ℂ)
    (same : ∀ x, P x = (μ : ℂ) • Q x) (k «D» : ℕ) (z v : X) (d : ℝ) :
    frozenRead k «D» P z v d = (μ : ℂ)*frozenRead k «D» Q z v d := by
  have ray (b : Fin n → Fin («D»+1)) (l : ℕ) :
      rayCoefficient (fun x ↦ (P x).coeff (boundedMomentExponent «D» b)) z v l =
        (μ : ℂ)*rayCoefficient (fun x ↦ (Q x).coeff (boundedMomentExponent «D» b)) z v l := by
    have coeff : (fun x ↦ (P x).coeff (boundedMomentExponent «D» b)) =
        fun x ↦ μ • (Q x).coeff (boundedMomentExponent «D» b) := by
      funext x
      simp only [same x,coeff_smul,smul_eq_mul,Complex.real_smul]
    rw [coeff,primary_ray_real_scalar]
  simp only [frozenRead,frozenRow_eval,ray,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro b _
  ring

open Endpoint.GaussianPrimary SignedPencils.P04 NewBatch06 Matrix
open scoped Matrix ComplexOrder

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The receiver amplitude and its finite Taylor mark use the same scalar
on every physical polynomial row. Even at centers outside a smooth chart,
Taylor coefficients respect this scaling by the total iterated derivative. -/
theorem native_receiver_minus_frozen_scalar {J : Type*} [Fintype J]
    {K Ω : Set Z} (T : NativeMaterialBuffer K Ω) (q «D» : ℕ) (μ : ℝ)
    (P Q : J → Fin (criticalDim n) → Z × X → MvPolynomial (Fin n) ℂ)
    (z : Z → X) (grade shift : J → ℕ) (buf weight : Z → ℝ) (ξ : Z → StrongDual ℝ X)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (p : Z) (hp : p ∈ T.body) (d h : ℝ) (x v : X)
    (a : Fin (criticalDim n)) (same : ∀ i y, P i a (p,y) = (μ : ℂ) • Q i a (p,y)) :
    let diff := fun rows : J → Fin (criticalDim n) → Z × X → MvPolynomial (Fin n) ℂ ↦
      receiverAmplitude grade shift d h (fun i b y ↦ rows i b (p,y)) a (x,v) -
        complexMarkReading (globalNativeTaylorMark q «D» T rows z grade buf weight ξ H (h,p))
          (nativeSlotGrade (n:=n) «D» q shift) (nativeSlotPowers (J:=J) «D» q) v a
    diff P = (μ : ℂ)*diff Q := by
  intro diff
  let amp := fun rows : J → Fin (criticalDim n) → Z × X → MvPolynomial (Fin n) ℂ ↦
    receiverAmplitude grade shift d h (fun i b y ↦ rows i b (p,y)) a (x,v)
  let frozen := fun rows : J → Fin (criticalDim n) → Z × X → MvPolynomial (Fin n) ℂ ↦
    complexMarkReading (globalNativeTaylorMark q «D» T rows z grade buf weight ξ H (h,p))
      (nativeSlotGrade (n:=n) «D» q shift) (nativeSlotPowers (J:=J) «D» q) v a
  have direct : amp P = (μ : ℂ)*amp Q := by
    simp only [amp,receiverAmplitude,same,smul_eq_C_mul,map_mul,eval_C,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have forward (rows : J → Fin (criticalDim n) → Z × X → MvPolynomial (Fin n) ℂ) :
      frozen rows = ∑ i,(h:ℂ)^grade i*((h*buf p:ℝ):ℂ)^shift i*
        frozenRead q «D» (fun y ↦ rows i a (p,y)) (z p) v (h*buf p) :=
    (nativeTaylorMark_forward q «D» T rows z grade shift buf weight ξ H p hp h v a).2.2.2.2.2
  have stored : frozen P = (μ : ℂ)*frozen Q := by
    rw [forward P,forward Q,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [primary_frozenRead_scalar μ _ _ (same i)]
    ring
  change amp P-frozen P = (μ : ℂ)*(amp Q-frozen Q)
  rw [direct,stored,mul_sub]



/-- The original shape-source floor gives a unit-slope floor for exactly the
same map, normal frame and strengths. -/
theorem PhysicalShapeRowSource.unit_slope {μ α : ℝ} {«G» : X → Y}
    {frame : X → Nm →L[ℝ] Y} {strength : X → Nm →L[ℝ] Nm} {O : Set X}
    (source : PhysicalShapeRowSource μ α «G» frame strength O) (nz : μ ≠ 0) :
    PhysicalShapeRowSource 1 (|μ| * α) «G» frame strength O := by
  refine ⟨mul_pos (abs_pos.mpr nz) source.positive,source.regular,?_⟩
  intro x hx w
  let cols := physicalShapeColumns frame strength
  have normRow (i : Fin k) : normalizedNormalShapeRow μ «G» (cols i) x =
      μ⁻¹ • normalizedNormalShapeRow 1 «G» (cols i) x := by
    ext v u
    change μ⁻¹*_ = μ⁻¹*((1:ℝ)⁻¹*_)
    simp only [inv_one,one_mul]
  have synthesis : normalRowSynthesis μ «G» cols x w = μ⁻¹ • normalRowSynthesis 1 «G» cols x w := by
    rw [normalRowSynthesis_apply μ «G» cols x w,normalRowSynthesis_apply 1 «G» cols x w,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [normRow]
    exact smul_comm _ _ _
  have lower := mul_le_mul_of_nonneg_left (source.floor x hx w) (abs_nonneg μ)
  change |μ| * (α*‖w‖) ≤ |μ| * ‖normalRowSynthesis μ «G» cols x w‖ at lower
  rw [synthesis,norm_smul,Real.norm_eq_abs,abs_inv,← mul_assoc |μ| |μ|⁻¹,mul_inv_cancel₀ (abs_ne_zero.mpr nz),one_mul] at lower
  simpa only [mul_assoc] using lower

/-- Fix the unit-slope geometry and choose its single Taylor price before
the physical slope. Both the live amplitude and the Taylor mark below
are then evaluated at that same later slope on the whole footprint. -/
theorem exists_uniform_slope_markedReceiver_cut_position_jet
    (basis : Module.Basis τ ℝ S) (σ : S ≃ₗ[ℝ] SymmetricSquare X) (α : ℝ)
    («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (K Ω : Set Z) (L O : Set X) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K ⊆ Ω) (lo : L ⊆ O) (T : NativeMaterialBuffer K Ω)
    (phys : PhysicalShapeRowSource 1 α «G» frame strength O) (imm : ∀ x ∈ O, Injective (fderiv ℝ «G» x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x ∈ O, ∀ v : E k, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» Q J steps : ℕ)
    (order : J ≤ Q) (depth : steps+1 ≤ Q)
    (sf : ∀ f ∈ fs, SmoothColumnOn Ω f) (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p ↦ H p a l) Ω)
    (sξ : ContDiffOn ℝ ∞ ξ Ω) (symm : ∀ p ∈ Ω, (H p).transpose = H p)
    (pos : ∀ p ∈ Ω, (CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (bounded : HasCompactSupport χ) (sc : ContDiff ℝ ∞ χ)
    (z : Z → X) (buf weight : Z → ℝ) :
    let rows := fun (t : ℝ) (u : Fin fs.length × Fin 3) a ↦
      markedReceiverRow basis σ t «G» frame strength H ξ (fs.get u.1) «D» a u.2
    let cap := n*(«D»+1)
    let grade := fun u : Fin fs.length × Fin 3 ↦ positiveGrade fs u.1
    let shift := fun u : Fin fs.length × Fin 3 ↦ u.2.val
    ∃ A ≥ (0:ℝ), ∀ (μ : ℝ), ∀ p ∈ K, ∀ (d v : Pos), (d:ℝ) ≤ buf p → buf p ≤ 1 → (v:ℝ) ≤ (d:ℝ)^2 →
      ∀ ρ ∈ Icc (0:ℝ) 1, ∀ Z₀ ⊆ O,
      (∀ x ∈ Z₀, ρ • primaryOffset (z p) d x ∈ tsupport χ → ∀ t ∈ Icc (0:ℝ) 1, z p+t • (x-z p) ∈ L) →
      ∀ a : Fin (criticalDim n),
      let h := (d:ℝ)/buf p
      let offset := primaryOffset (z p) d
      let mark := globalNativeTaylorMark Q cap T (rows μ) z grade buf weight ξ H (h,p)
      let amp := receiverAmplitude grade shift d h (fun u a x ↦ rows μ u a (p,x)) a
      let frozen := complexMarkReading mark (nativeSlotGrade (n:=n) cap Q shift)
        (nativeSlotPowers (J:=Fin fs.length × Fin 3) cap Q)
      ForcingJet J v O Z₀ (fun x ↦ (d:ℝ)^2 • (primaryCarrier (H p) (ξ p) (z p) d x *
        (χ (ρ • offset x):ℂ) * (amp (x,offset x)-frozen (offset x) a)))
        (|μ| * (A*((d:ℝ)^4*h^steps))) := by
  classical
  intro rows cap grade shift
  obtain ⟨A,nonneg,unit⟩ := exists_markedReceiver_cut_position_jet basis σ 1 α «G» frame strength K Ω L O
    ck cl opΩ op ko lo T phys imm hf ht normal H ξ fs «D» Q J steps order depth sf sH sξ symm pos
    χ bounded sc z buf weight
  refine ⟨A,nonneg,?_⟩
  intro μ p hp d v db bufOne fast ρ hρ Z₀ inside track a h offset mark amp frozen
  let unitMark := globalNativeTaylorMark Q cap T (rows 1) z grade buf weight ξ H (h,p)
  let unitAmp := receiverAmplitude grade shift d h (fun i b y ↦ rows 1 i b (p,y)) a
  let unitFrozen := complexMarkReading unitMark (nativeSlotGrade (n:=n) cap Q shift)
    (nativeSlotPowers (J:=Fin fs.length × Fin 3) cap Q)
  apply ForcingJet.congr op inside (ForcingJet.scale op inside μ
    (unit p hp d v db bufOne fast ρ hρ Z₀ inside track a))
  intro y _
  have split := native_receiver_minus_frozen_scalar T Q cap μ (rows μ) (rows 1) z grade shift buf weight
    ξ H p (T.includes hp) d h y (offset y) a
    (fun i x ↦ markedReceiverRow_physical_slope basis σ μ «G» frame strength H ξ (fs.get i.1) «D» a i.2 (p,x))
  change amp (y,offset y)-frozen (offset y) a = (μ : ℂ)*(unitAmp (y,offset y)-unitFrozen (offset y) a) at split
  change (d:ℝ)^2 • (primaryCarrier (H p) (ξ p) (z p) d y * (χ (ρ • offset y):ℂ) *
    (amp (y,offset y)-frozen (offset y) a)) = μ • ((d:ℝ)^2 •
      (primaryCarrier (H p) (ξ p) (z p) d y * (χ (ρ • offset y):ℂ) *
        (unitAmp (y,offset y)-unitFrozen (offset y) a)))
  rw [split]
  simp only [Complex.real_smul]
  ring

/-- For a covector synthesized in the actual normal space at each receiver,
the divided mixed strain reads the canonical Riesz projection at that same
point. The covector may include a nonconstant cutoff. -/
theorem normalSynthesisMap_divided_strain (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ α : ℝ) (nonzero : μ ≠ 0) («G» : X → Y)
    (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) {Ω : Set X}
    (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α «G» frame strength Ω)
    (imm : ∀ x ∈ Ω, Injective (fderiv ℝ «G» x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x ∈ Ω, ∀ v : Nm, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ)
    (T : X → StrongDual ℝ S) (hT : ContDiffOn ℝ ∞ T Ω) (x : X) (hx : x ∈ Ω) (u v : X) :
    let B := physicalMaterialShapeRow j μ «G» frame strength
    let R := fun z ↦ metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B z)
    let ν := fun z ↦ normalSynthesisMap j μ «G» frame strength z (T z)
    μ⁻¹ * incrementsCoordinateMetricVariation «G» ν x u v =
      -2 * T x (R x (B x (j.symm (symmetricSquareProduct X u v)))) := by
  intro B R ν
  let e := fun z ↦ (T z).comp (R z)
  let sharp := (InnerProductSpace.toDual ℝ Nm).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have g : ContDiffOn ℝ ∞ «G» Ω := fun z hz ↦ (source.regular z hz).contDiffWithinAt
  have sb : ContDiffOn ℝ ∞ B Ω := by
    apply physicalMaterialShapeRow_smooth j μ «G» frame strength
    intro i
    apply contDiffOn_infty.mpr
    intro d
    exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ «G» _ op d
      (g.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
      (fun z hz ↦ normal z hz _)
  have sr : ContDiffOn ℝ ∞ R Ω :=
    (contMDiffOn_metricRowRightInverse (fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv)
      B contMDiffOn_const sb.contMDiffOn (fun _ _ w hw ↦ real_inner_self_pos.mpr hw) (source.material_onto j)).contDiffOn
  have sn : ContDiffOn ℝ ∞ ν Ω :=
    hf.clm_apply (hs.clm_apply (sharp.contDiff.comp_contDiffOn (hT.clm_comp sr)))
  have lower (z : X) (hz : z ∈ Ω) : primaryLowered «G» ν z = 0 := by
    have h := normal z hz (sharp (e z))
    rw [ContinuousLinearMap.orthogonal_range] at h
    exact h
  have dz (a : X) : fderiv ℝ (fun z ↦ inner ℝ (fderiv ℝ «G» z a) (ν z)) x = 0 := by
    have hz : (fun z ↦ inner ℝ (fderiv ℝ «G» z a) (ν z)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [op.mem_nhds hx] with z hz
      calc
        _ = inner ℝ (primaryLowered «G» ν z) a :=
          (real_inner_comm _ _).trans ((fderiv ℝ «G» z).adjoint_inner_left a (ν z)).symm
        _ = 0 := by rw [lower z hz,inner_zero_left]
    rw [hz.fderiv_eq]
    simp
  have projection : primaryNormal «G» ν x = ν x := by
    simp [primaryNormal,lower x hx]
  let t := j.symm (symmetricSquareProduct X u v)
  let K := (frame x).comp (strength x)
  have read : B x t = μ⁻¹ • K.adjoint (primaryNormalHessian «G» x u v) :=
    physicalMaterialShapeRow_read j μ «G» frame strength (source.regular x hx) u v
  have pair : inner ℝ (primaryNormalHessian «G» x u v) (ν x) = μ * e x (B x t) := by
    calc
      _ = inner ℝ (K.adjoint (primaryNormalHessian «G» x u v)) (sharp (e x)) :=
        (K.adjoint_inner_left _ _).symm
      _ = e x (K.adjoint (primaryNormalHessian «G» x u v)) :=
        (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
      _ = _ := by rw [read,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ nonzero,one_mul]
  rw [primary_metric_lc_normal «G» ν x u v ((source.regular x hx).of_le (by simp))
    (imm x hx) ((sn.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))]
  unfold primaryLCPair primaryIIPair
  rw [dz v,dz u,lower x hx,projection,pair]
  simp only [ContinuousLinearMap.zero_apply,inner_zero_right,mul_zero,add_zero,sub_zero,zero_add]
  change μ⁻¹ * (-2 * (μ * T x (R x (B x t)))) = -2 * T x (R x (B x t))
  field_simp [nonzero] <;> ring

private theorem native_normal_projection_gram («G» : X → Y) {Ω : Set X} (op : IsOpen Ω)
    (reg : ContDiffOn ℝ ∞ «G» Ω) (imm : ∀ z ∈ Ω, Injective (fderiv ℝ «G» z)) :
    let A := fderiv ℝ «G»
    let P := fun z ↦ (LinearMap.range (fderiv ℝ «G» z).toLinearMap)ᗮ.starProjection
    ContDiffOn ℝ ∞ P Ω ∧ ∀ z ∈ Ω, ∀ b, P z b = b-freeGramRightInverse (A z) ((A z).adjoint b) := by
  intro A P
  let R := fun z ↦ freeGramRightInverse (A z)
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  have sa : ContDiffOn ℝ ∞ A Ω := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have sr : ContDiffOn ℝ ∞ R Ω := (freeGramRightInverse_contMDiffOn A sa.contMDiffOn imm).contDiffOn
  have sadj : ContDiffOn ℝ ∞ (fun z ↦ (A z).adjoint) Ω := adj.contDiff.comp_contDiffOn sa
  have gram : ContDiffOn ℝ ∞ (fun z ↦ ContinuousLinearMap.id ℝ Y - (R z).comp (A z).adjoint) Ω :=
    contDiffOn_const.sub (sr.clm_comp sadj)
  have coordinate (z : X) (hz : z ∈ Ω) (b : Y) : P z b = b-R z ((A z).adjoint b) := by
    let t := R z ((A z).adjoint b)
    have mem : t ∈ LinearMap.range (A z).toLinearMap := ⟨_,rfl⟩
    have killed : P z t = 0 := by
      change (LinearMap.range (A z).toLinearMap)ᗮ.starProjection t = 0
      rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr mem,sub_self]
    have perp : b-t ∈ (LinearMap.range (A z).toLinearMap)ᗮ :=
      primaryNormal_orthogonal «G» (fun _ ↦ b) z (imm z hz)
    have fixed : P z (b-t) = b-t := Submodule.starProjection_eq_self_iff.mpr perp
    rw [map_sub,killed,sub_zero] at fixed
    exact fixed
  exact ⟨gram.congr (fun z hz ↦ ContinuousLinearMap.ext (coordinate z hz)),coordinate⟩

/-- The variation of the true normal projection on an actual tangent
vector is the negative full second fundamental form. This identifies
the geometric derivative needed when the Taylor center and receiver differ. -/
theorem native_normal_projection_derivative_tangent («G» : X → Y) {Ω : Set X} (op : IsOpen Ω)
    (reg : ContDiffOn ℝ ∞ «G» Ω) (imm : ∀ z ∈ Ω, Injective (fderiv ℝ «G» z))
    (x : X) (hx : x ∈ Ω) (u v : X) :
    let P := fun z ↦ (LinearMap.range (fderiv ℝ «G» z).toLinearMap)ᗮ.starProjection
    fderiv ℝ P x u (fderiv ℝ «G» x v) = -primaryNormalHessian «G» x u v := by
  intro P
  let A := fderiv ℝ «G»
  have sa : ContDiffOn ℝ ∞ A Ω := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have sp := (native_normal_projection_gram «G» op reg imm).1
  have da := (sa.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have dp := (sp.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have b : DifferentiableAt ℝ (fun z ↦ A z v) x := da.clm_apply (differentiableAt_const v)
  have tangent : (fun z ↦ P z (A z v)) = fun _ ↦ (0 : Y) := by
    funext z
    change (LinearMap.range (A z).toLinearMap)ᗮ.starProjection (A z v) = 0
    have mem : A z v ∈ LinearMap.range (A z).toLinearMap := ⟨v,rfl⟩
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr mem,sub_self]
  have derivative : fderiv ℝ (fun z ↦ P z (A z v)) x u =
      P x (fderiv ℝ A x u v) + fderiv ℝ P x u (A x v) := by
    rw [fderiv_clm_apply dp b, fderiv_clm_apply da (differentiableAt_const v)]
    simp [P]
  rw [tangent] at derivative
  change fderiv ℝ P x u (A x v) = -(P x (fderiv ℝ A x u v))
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_comm]
  simpa using derivative.symm

/-- The differential of the actual normal projection is determined by the
full second fundamental form and the tangent coordinates of this same jet. -/
theorem native_normal_projection_derivative_eq («G» : X → Y) {Ω : Set X} (op : IsOpen Ω)
    (reg : ContDiffOn ℝ ∞ «G» Ω) (imm : ∀ z ∈ Ω, Injective (fderiv ℝ «G» z))
    (x : X) (hx : x ∈ Ω) (u : X) :
    let A := fderiv ℝ «G» x
    let P := fun z ↦ (LinearMap.range (fderiv ℝ «G» z).toLinearMap)ᗮ.starProjection
    let J := (A.adjoint.comp A).inverse.comp A.adjoint
    let C := ((P x).comp (fderiv ℝ (fderiv ℝ «G») x u)).comp J
    fderiv ℝ P x u = -C-C.adjoint := by
  intro A P J C
  let «D» := fderiv ℝ P x u
  let T := (LinearMap.range A.toLinearMap).starProjection
  let adj : (Y →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] Y) := ContinuousLinearMap.adjoint
  have smooth := (native_normal_projection_gram «G» op reg imm).1
  have dp : DifferentiableAt ℝ P x := (smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have self (z : X) : adj (P z) = P z :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection _)
  have sT : T.adjoint = T :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection _)
  have same : adj ∘ P = P := funext self
  have dself : «D».adjoint = «D» := by
    have h := congrArg (fun L : X →L[ℝ] (Y →L[ℝ] Y) ↦ L u)
      (adj.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x dp.hasFDerivAt).fderiv
    change fderiv ℝ (adj ∘ P) x u = adj «D» at h
    rw [same] at h
    exact h.symm
  have idem : (fun z ↦ (P z).comp (P z)) = P := by
    funext z
    apply ContinuousLinearMap.ext
    intro w
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ w)
  have product (w : Y) : «D» w = P x («D» w) + «D» (P x w) := by
    have h := congrArg (fun L : X →L[ℝ] (Y →L[ℝ] Y) ↦ L u w) (fderiv_clm_comp dp dp)
    rw [idem] at h
    exact h
  have split (w : Y) : T w = w-P x w := by
    change (LinearMap.range A.toLinearMap).starProjection w =
      w-(LinearMap.range A.toLinearMap)ᗮ.starProjection w
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have block : «D».comp T = -C := by
    apply ContinuousLinearMap.ext
    intro w
    have coordinates : T w = A (J w) := by
      rw [split,(native_normal_projection_gram «G» op reg imm).2 x hx w]
      change w-(w-A (J w)) = _
      abel
    change «D» (T w) = -(C w)
    rw [coordinates]
    exact native_normal_projection_derivative_tangent «G» op reg imm x hx u (J w)
  have dual : T.comp «D» = -C.adjoint := by
    have h := congrArg (fun B : Y →L[ℝ] Y ↦ B.adjoint) block
    rw [ContinuousLinearMap.adjoint_comp,sT,dself,map_neg] at h
    exact h
  calc
    «D» = «D».comp T + T.comp «D» := by
      apply ContinuousLinearMap.ext
      intro w
      change «D» w = «D» (T w) + T («D» w)
      rw [split,split,map_sub]
      calc
        «D» w = «D» w + («D» w - (P x («D» w) + «D» (P x w))) := by rw [← product w]; abel
        _ = _ := by abel
    _ = -C-C.adjoint := by rw [block,dual]; abel

open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget in
/-- A lower singular-value bound and the divided full second fundamental
form of this very map bound the derivative of its entire normal projector. -/
theorem norm_divided_native_normal_projection_derivative_le («G» : X → Y) {Ω : Set X} (op : IsOpen Ω)
    (reg : ContDiffOn ℝ ∞ «G» Ω) (imm : ∀ z ∈ Ω, Injective (fderiv ℝ «G» z))
    (x : X) (hx : x ∈ Ω) (a μ : ℝ) (ha : 0 < a)
    (floor : ∀ v, a*‖v‖ ≤ ‖fderiv ℝ «G» x v‖) :
    let P := fun z ↦ (LinearMap.range (fderiv ℝ «G» z).toLinearMap)ᗮ.starProjection
    ‖μ⁻¹ • fderiv ℝ P x‖ ≤ (2/a)*‖μ⁻¹ • nativeSecondFormArray «G» x‖ := by
  intro P
  let A := fderiv ℝ «G» x
  let J := (A.adjoint.comp A).inverse.comp A.adjoint
  let adj : (Y →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] Y) := ContinuousLinearMap.adjoint
  let II := μ⁻¹ • nativeSecondFormArray «G» x
  have jbound : ‖J‖ ≤ a⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
    intro w
    have tangent := (native_normal_projection_gram «G» op reg imm).2 x hx w
    change (LinearMap.range A.toLinearMap)ᗮ.starProjection w = w-A (J w) at tangent
    rw [Submodule.starProjection_orthogonal_val] at tangent
    have coord := sub_right_injective tangent
    rw [mul_comm,← div_eq_mul_inv]
    apply (le_div_iff₀ ha).mpr
    calc
      ‖J w‖*a = a*‖J w‖ := mul_comm _ _
      _ ≤ ‖A (J w)‖ := floor _
      _ ≤ ‖w‖ := by
        rw [← coord]
        exact (LinearMap.range A.toLinearMap).norm_starProjection_apply_le w
  apply ContinuousLinearMap.opNorm_le_bound (μ⁻¹ • fderiv ℝ P x) (mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.le) (norm_nonneg II))
  intro u
  let C := ((P x).comp (fderiv ℝ (fderiv ℝ «G») x u)).comp J
  have d := native_normal_projection_derivative_eq «G» op reg imm x hx u
  change fderiv ℝ P x u = -C-adj C at d
  have scale : (II u).comp J = μ⁻¹ • C := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  change ‖μ⁻¹ • (fderiv ℝ P x u)‖ ≤ (2/a)*‖II‖*‖u‖
  rw [d,smul_sub,smul_neg,← adj.map_smul,← scale]
  calc
    ‖-((II u).comp J)-adj ((II u).comp J)‖ ≤ ‖-((II u).comp J)‖+‖adj ((II u).comp J)‖ := norm_sub_le _ _
    _ = 2*‖(II u).comp J‖ := by rw [norm_neg,adj.norm_map]; ring
    _ ≤ 2*((‖II‖*‖u‖)*a⁻¹) := mul_le_mul_of_nonneg_left
      (((II u).opNorm_comp_le J).trans (mul_le_mul (II.le_opNorm u) jbound (norm_nonneg _) (by positivity)))
        (by norm_num)
    _ = (2/a)*‖II‖*‖u‖ := by ring

open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget in
/-- Compare the actual normal projectors at a Taylor center and receiver
using only the full curvature price on their common segment. -/
theorem divided_native_normal_projection_sub_le («G» : X → Y) {Ω : Set X} (op : IsOpen Ω)
    (reg : ContDiffOn ℝ ∞ «G» Ω) (imm : ∀ z ∈ Ω, Injective (fderiv ℝ «G» z))
    (x y : X) (inside : segment ℝ x y ⊆ Ω) (a μ K : ℝ) (ha : 0 < a)
    (floor : ∀ z ∈ segment ℝ x y, ∀ v, a*‖v‖ ≤ ‖fderiv ℝ «G» z v‖)
    (curvature : ∀ z ∈ segment ℝ x y, ‖μ⁻¹ • nativeSecondFormArray «G» z‖ ≤ K) :
    let P := fun z ↦ (LinearMap.range (fderiv ℝ «G» z).toLinearMap)ᗮ.starProjection
    ‖μ⁻¹ • (P y - P x)‖ ≤ ((2/a)*K)*‖y-x‖ := by
  intro P
  have dp (z : X) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ P z :=
    ((native_normal_projection_gram «G» op reg imm).1.contDiffAt (op.mem_nhds (inside hz))).differentiableAt (by simp)
  have bound (z : X) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ (fun w ↦ μ⁻¹ • P w) z‖ ≤ (2/a)*K := by
    rw [fderiv_fun_const_smul (dp z hz)]
    exact (norm_divided_native_normal_projection_derivative_le «G» op reg imm z (inside hz) a μ ha
      (floor z hz)).trans (mul_le_mul_of_nonneg_left (curvature z hz) (by positivity))
  rw [smul_sub]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (dp z hz).const_smul μ⁻¹) bound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

private theorem primary_riesz_adjoint_left (B : S →L[ℝ] Nm) (surj : Surjective B) :
    let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B
    LeftInverse R.adjoint B.adjoint := by
  intro R
  have right : B.comp R = ContinuousLinearMap.id ℝ Nm := by
    apply ContinuousLinearMap.ext
    intro x
    exact metricRowRightInverse_rightInverse _ (fun _ h ↦ real_inner_self_pos.mpr h) B surj x
  have left := congrArg (fun T : Nm →L[ℝ] Nm ↦ T.adjoint) right
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at left
  exact fun x ↦ DFunLike.congr_fun left x

/-- With the Riesz metric the material section is the Gram section of the
adjoint of that very row. Both have values in the range of the adjoint. -/
theorem metricRowRightInverse_riesz_eq_freeGram (B : S →L[ℝ] Nm) (surj : Surjective B) :
    metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B =
      freeGramRightInverse B.adjoint := by
  let H := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse H B
  have inj := (primary_riesz_adjoint_left B surj).injective
  let A := B.adjoint
  let gram := A.adjoint.comp A
  have unit : gram.IsInvertible := (frame_gram_positive_invertible A inj).2.2
  apply ContinuousLinearMap.ext
  intro u
  let η := (metricRowGram H B).inverse u
  let v := (InnerProductSpace.toDual ℝ Nm).symm η
  have value : R u = A v := by
    apply (InnerProductSpace.toDual ℝ S).injective
    apply ContinuousLinearMap.ext
    intro w
    change inner ℝ (H.symm (metricRowTranspose B η)) w = inner ℝ (B.adjoint v) w
    calc
      _ = (metricRowTranspose B η) w := InnerProductSpace.toDual_symm_apply
      _ = η (B w) := rfl
      _ = inner ℝ v (B w) := InnerProductSpace.toDual_symm_apply.symm
      _ = inner ℝ (B.adjoint v) w := (B.adjoint_inner_left w v).symm
  have right : B (R u) = u :=
    metricRowRightInverse_rightInverse H (fun _ h ↦ real_inner_self_pos.mpr h) B surj u
  have gv : gram v = u := by
    change B.adjoint.adjoint (A v) = u
    rw [ContinuousLinearMap.adjoint_adjoint,← value,right]
  change R u = A (gram.inverse u)
  rw [value]
  exact congrArg A (unit.bijective.1 (gv.trans (unit.self_apply_inverse u).symm))

theorem primary_material_row_jet (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {μ cG G₀ R₀ R_B F₀ E₀ B₀ : ℝ} {N : ℕ} {b : Pos} {«G» : X → Y}
    {frame : X → Nm →L[ℝ] Y} {strength : X → Nm →L[ℝ] Nm} {Ω Z : Set X}
    (geo : PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen Ω) (inside : Z ⊆ Ω) (b1 : (b : ℝ) ≤ 1)
    (hR : 0 ≤ R₀) (hB : 0 ≤ B₀)
    (zero : ∀ x ∈ Z, ‖physicalMaterialShapeRow j μ «G» frame strength x‖ ≤ B₀) :
    ForcingJet N b Ω Z (physicalMaterialShapeRow j μ «G» frame strength)
      (B₀ + ‖Coefficients.ReachedShape.assembleShapeRows k j‖ * R₀) := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows k j
  let row := fun i : Fin k ↦ normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i)
  let H := fun y (i : Fin k) ↦ row i y
  have reg : ContDiffOn ℝ ∞ H Ω := contDiffOn_pi.mpr geo.components
  refine ⟨geo.rowSmooth,geo.rowSmooth.of_le (by simp),add_nonneg hB (mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) hR),?_⟩
  intro d hd x hx
  by_cases dz : d = 0
  · subst d
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (zero x hx).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg A) hR))
  have rt : ContDiffAt ℝ d H x := (reg.contDiffAt (op.mem_nhds (inside hx))).of_le (by simp)
  have all : ‖iteratedFDeriv ℝ d H x‖ ≤ ∑ i, ‖iteratedFDeriv ℝ d (row i) x‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    let pr : (Fin k → (X →L[ℝ] X →L[ℝ] ℝ)) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.proj i
    have read : (iteratedFDeriv ℝ d H x v) i = iteratedFDeriv ℝ d (row i) x v := by
      change pr.compContinuousMultilinearMap (iteratedFDeriv ℝ d H x) v =
        iteratedFDeriv ℝ d (pr ∘ H) x v
      rw [pr.iteratedFDeriv_comp_left rt le_rfl]
    rw [read]
    exact ((iteratedFDeriv ℝ d (row i) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ d (row l) x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (by positivity))
  change (b : ℝ)^d * ‖iteratedFDeriv ℝ d (A ∘ H) x‖ ≤ B₀ + ‖A‖ * R₀
  rw [A.iteratedFDeriv_comp_left rt le_rfl]
  calc
    _ ≤ (b : ℝ)^d * (‖A‖ * ∑ i, ‖iteratedFDeriv ℝ d (row i) x‖) :=
      mul_le_mul_of_nonneg_left ((A.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left all (norm_nonneg A))) (pow_nonneg b.property.le _)
    _ = ‖A‖ * ∑ i, (b : ℝ)^d * ‖iteratedFDeriv ℝ d (row i) x‖ := by rw [← Finset.mul_sum]; ring
    _ ≤ ‖A‖ * (R₀ * (b : ℝ)) := mul_le_mul_of_nonneg_left (geo.rows d (by omega) hd x hx) (norm_nonneg A)
    _ ≤ ‖A‖ * R₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR b1) (norm_nonneg A)
    _ ≤ _ := le_add_of_nonneg_left hB

#print axioms primary_material_row_jet

/-- Buy a jet of the actual material normal synthesis before the width and
comparison are selected. The extra price `B₀` is only for the undifferentiated
material row. The installed geometry supplies all its positive orders and the
zeroth order of its canonical Riesz section. -/
theorem PhysicalSourceRowGeometry.normalSynthesisMap_jet (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N : ℕ) (B₀ R₀ R_B F₀ E₀ : ℝ) (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Pos), (b : ℝ) ≤ 1 → ∀ (μ cG G₀ : ℝ) («G» : X → Y)
      (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (Ω Z : Set X),
      IsOpen Ω → Z ⊆ Ω → PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ Z, ‖physicalMaterialShapeRow j μ «G» frame strength x‖ ≤ B₀) →
      ForcingJet N b Ω Z (normalSynthesisMap j μ «G» frame strength) C := by
  let M := B₀ + ‖Coefficients.ReachedShape.assembleShapeRows k j‖ * R₀
  let c := ((1+R_B)⁻¹)^2
  let P := (2:ℝ)^N*M*GlobalEmbedding.Continuation.slowInverseMajorant c⁻¹ ((2:ℝ)^N*M^2) N
  let sharp := (InnerProductSpace.toDual ℝ Nm).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L : (Nm →L[ℝ] S) →L[ℝ] (StrongDual ℝ S →L[ℝ] Nm) :=
    ((ContinuousLinearMap.compL ℝ (StrongDual ℝ S) (StrongDual ℝ Nm) Nm) sharp).comp
      (ContinuousLinearMap.compL ℝ Nm S ℝ).flip
  have hm : 0 ≤ M := add_nonneg hB (mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) hR)
  have hc₀ : 0 < 1+R_B := by linarith
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hc₀)
  have hp : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hm)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) N)
  obtain ⟨cL,hcL,payL⟩ := transport_linear_price (n := n)
    (U := Nm →L[ℝ] S) (V := StrongDual ℝ S →L[ℝ] Nm) L
  refine ⟨(2:ℝ)^N*F₀*((2:ℝ)^N*E₀*(cL*P)),mul_nonneg (mul_nonneg (by positivity) hF)
    (mul_nonneg (mul_nonneg (by positivity) hE) (mul_nonneg hcL hp)),?_⟩
  intro b hb μ cG G₀ «G» frame strength Ω Z op inside geo hzero
  let B := physicalMaterialShapeRow j μ «G» frame strength
  let A := fun x ↦ (B x).adjoint
  let R := fun x ↦ metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)
  have row : ForcingJet N b Ω Z B M := primary_material_row_jet j geo op inside hb hR hB hzero
  let adj : (S →L[ℝ] Nm) →L[ℝ] (Nm →L[ℝ] S) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := S) (F := Nm)).toContinuousLinearEquiv.toContinuousLinearMap
  have sa : ContDiffOn ℝ ∞ A Ω := adj.contDiff.comp_contDiffOn row.smooth
  have inj (x : X) (hx : x ∈ Ω) : Injective (A x) := (primary_riesz_adjoint_left (B x) (geo.onto x hx)).injective
  have floor (x : X) (hx : x ∈ Z) (v : Nm) : c*‖v‖^2 ≤ ‖A x v‖^2 := by
    have left := primary_riesz_adjoint_left (B x) (geo.onto x (inside hx)) v
    have rb : ‖(R x).adjoint‖ ≤ R_B := (ContinuousLinearMap.adjoint.norm_map (R x)).le.trans (geo.inverse x hx)
    have bound : ‖v‖ ≤ (1+R_B)*‖A x v‖ := calc
      _ = ‖(R x).adjoint (A x v)‖ := (congrArg norm left).symm
      _ ≤ ‖(R x).adjoint‖*‖A x v‖ := (R x).adjoint.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (rb.trans (by linarith)) (norm_nonneg _)
    have lower : (1+R_B)⁻¹*‖v‖ ≤ ‖A x v‖ := (inv_mul_le_iff₀ hc₀).2 bound
    calc
      _ = ((1+R_B)⁻¹*‖v‖)^2 := by dsimp only [c]; ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hc₀.le) (norm_nonneg _)) lower 2
  obtain ⟨sr,prices⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets_on_samples
    A Ω Z op inside sa inj N b c M b.property hc hm floor
    (GlobalEmbedding.Continuation.actual_adjoint_slow_jets B N b M Z row.budget.2.2)
  have gram : ForcingJet N b Ω Z (fun x ↦ freeGramRightInverse (A x)) P :=
    ⟨sr,sr.of_le (by simp),hp,prices⟩
  have inverse : ForcingJet N b Ω Z R P := ForcingJet.congr op inside gram
    (fun x hx ↦ metricRowRightInverse_riesz_eq_freeGram (B x) (geo.onto x hx))
  have frames : ForcingJet N b Ω Z frame F₀ :=
    ⟨geo.frameSmooth,geo.frameSmooth.of_le (by simp),hF,fun d hd x hx ↦ (geo.frameJets d hd x hx).1⟩
  have held : ForcingJet N b Ω Z strength E₀ :=
    ⟨geo.strengthSmooth,geo.strengthSmooth.of_le (by simp),hE,fun d hd x hx ↦ (geo.frameJets d hd x hx).2⟩
  have raised := payL op inside inverse
  have packed := funded_clm_comp_jet op inside held raised
  exact funded_clm_comp_jet op inside frames packed

/-- At a true observation the undifferentiated material row is paid by the
divided Hessian of the same comparison and the two held-frame prices. -/
theorem PhysicalSourceRowGeometry.material_row_norm_le (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {μ cG G₀ R₀ R_B F₀ E₀ H₀ ell Δ : ℝ} {N : ℕ} {«G» : X → Y}
    {frame : X → Nm →L[ℝ] Y} {strength : X → Nm →L[ℝ] Nm} {Ω Z : Set X}
    (geo : PhysicalSourceRowGeometry j μ «G» frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (inside : Z ⊆ Ω) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hH : 0 ≤ H₀) (x : X) (hx : x ∈ Z)
    (price : ‖μ⁻¹ • ShapeResponse.rawHessian «G» x‖ ≤ H₀) :
    ‖physicalMaterialShapeRow j μ «G» frame strength x‖ ≤
      ‖Coefficients.ReachedShape.assembleShapeRows k j‖ * (F₀*E₀*H₀) := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows k j
  let Q := normalHessianPair («X» := X) (H := Y)
  have norms : ‖frame x‖ ≤ F₀ ∧ ‖strength x‖ ≤ E₀ := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using geo.frameJets 0 (Nat.zero_le N) x hx
  rw [Coefficients.ReachedShape.assembled_material_shape]
  apply (A.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hF hE) hH)).mpr
  intro i
  let col := physicalShapeColumns frame strength i
  let e : Nm := EuclideanSpace.single i 1
  have held : ‖strength x e‖ ≤ E₀ := by
    simpa only [e,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using
      ((strength x).le_opNorm e).trans (mul_le_mul_of_nonneg_right norms.2 (norm_nonneg e))
  have column : ‖col x‖ ≤ F₀*E₀ := ((frame x).le_opNorm (strength x e)).trans
    (mul_le_mul norms.1 held (norm_nonneg _) hF)
  have normal (y : X) (hy : y ∈ Ω) : col y ∈ PolarGap.firstJetNormal (fderiv ℝ «G» y) :=
    geo.normal y hy e
  have read : normalizedNormalShapeRow μ «G» col x = Q (col x) (μ⁻¹ • ShapeResponse.rawHessian «G» x) :=
    (normalizedNormalShapeRow_eqOn_hessian μ «G» col normal (inside hx)).trans
      ((Q (col x)).map_smul μ⁻¹ (ShapeResponse.rawHessian «G» x)).symm
  change ‖normalizedNormalShapeRow μ «G» col x‖ ≤ _
  rw [read]
  exact transport_contract Q (norm_normalHessianPair_le_one («X» := X) (H := Y)) column price

/-- A bound for the divided raw Hessian buys the synthesis jet without
a separate zeroth material-row price. All the input fields are retained. -/
theorem PhysicalSourceRowGeometry.normalSynthesisMap_jet_of_divided_hessian (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N : ℕ) (H₀ R₀ R_B F₀ E₀ : ℝ) (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Pos), (b : ℝ) ≤ 1 → ∀ (μ cG G₀ : ℝ) («G» : X → Y)
      (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (Ω Z : Set X),
      IsOpen Ω → Z ⊆ Ω → PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ Z, ‖μ⁻¹ • ShapeResponse.rawHessian «G» x‖ ≤ H₀) →
      ForcingJet N b Ω Z (normalSynthesisMap j μ «G» frame strength) C := by
  let B₀ := ‖Coefficients.ReachedShape.assembleShapeRows k j‖ * (F₀*E₀*H₀)
  have hB : 0 ≤ B₀ := mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) (mul_nonneg (mul_nonneg hF hE) hH)
  obtain ⟨C,hC,buy⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet (k := k) j N B₀ R₀ R_B F₀ E₀ hB hR hright hF hE
  refine ⟨C,hC,?_⟩
  intro b hb μ cG G₀ «G» frame strength Ω Z op inside geo price
  exact buy b hb μ cG G₀ «G» frame strength Ω Z op inside geo
    (fun x hx ↦ PhysicalSourceRowGeometry.material_row_norm_le j geo inside hF hE hH x hx (price x hx))

section SmoothedSynthesis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {«ι» : Type*} [Fintype «ι»]

/-- Read the installed slope ticket on the smoothed comparison that supplied
the material row. The low-position allowance and synthesis price are fixed
before the atlas centers, smoothing width and reached frame. -/
theorem exists_smoothed_terminal_normalSynthesisMap_jet_of_first_slope (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (m N : ℕ) (t : ℝ) (ht : 0 < t)
    (P R₀ R_B F₀ E₀ : ℝ) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ (c : «ι» → X) (s : Pos), (s : ℝ) ≤ 1 →
      ∀ (μ : ℝ) (b : Pos), 0 < μ → (b : ℝ) ≤ 1 → 2*(b : ℝ) ≤ A.radius →
      ∀ (F W : M → Y) (sf : ContMDiff IM IY ∞ F) (sw : ContMDiff IM IY ∞ W),
      ‖A.lowPosition c s W sw‖ ≤ ρ → TerminalReferenceSlopeJets A c s F μ 1 P →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s : ℝ)*(b : ℝ)) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let «G» := nativeReferenceMap A c s Fbar i
      ∀ (cG G₀ : ℝ) (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (Ω Z : Set X),
      IsOpen Ω → Z ⊆ Ω → Z ⊆ A.observationSet c s i →
      PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
      ForcingJet N b Ω Z (normalSynthesisMap j μ «G» frame strength) C := by
  obtain ⟨ρ,Hu,hρ,_,hessian⟩ := exists_smoothed_terminal_slope_hessian_jets A m 0 t ht
  obtain ⟨C,hC,buy⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet_of_divided_hessian (k := k) j N
    (max 0 (P+Hu)) R₀ R_B F₀ E₀ (le_max_left _ _) hR hright hF hE
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro c s hs μ b hμ hb room F W sf sw low slope «D» i pair Fbar «G» cG G₀ frame strength Ω Z op inside observed geo
  apply buy b hb μ cG G₀ «G» frame strength Ω Z op inside geo
  intro x hx
  apply le_trans _ (le_max_right 0 (P+Hu))
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.smul_apply] using
    hessian c s hs μ b hμ b.property hb room F W sf sw low P slope «D» i x (observed hx) 0 le_rfl

/-- Retain the earlier interface by restricting its installed slope table
to the first derivative actually used to price the row's zeroth order. -/
theorem exists_smoothed_terminal_normalSynthesisMap_jet (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (m N : ℕ) (t : ℝ) (ht : 0 < t)
    (P R₀ R_B F₀ E₀ : ℝ) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ (c : «ι» → X) (s : Pos), (s : ℝ) ≤ 1 →
      ∀ (μ : ℝ) (b : Pos), 0 < μ → (b : ℝ) ≤ 1 → 2*(b : ℝ) ≤ A.radius →
      ∀ (F W : M → Y) (sf : ContMDiff IM IY ∞ F) (sw : ContMDiff IM IY ∞ W),
      ‖A.lowPosition c s W sw‖ ≤ ρ → TerminalReferenceSlopeJets A c s F μ (N+1) P →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s : ℝ)*(b : ℝ)) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let «G» := nativeReferenceMap A c s Fbar i
      ∀ (cG G₀ : ℝ) (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (Ω Z : Set X),
      IsOpen Ω → Z ⊆ Ω → Z ⊆ A.observationSet c s i →
      PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
      ForcingJet N b Ω Z (normalSynthesisMap j μ «G» frame strength) C := by
  obtain ⟨ρ,C,hρ,hC,buy⟩ := exists_smoothed_terminal_normalSynthesisMap_jet_of_first_slope
    (k := k) A j m N t ht P R₀ R_B F₀ E₀ hR hright hF hE
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro c s hs μ b hμ hb room F W sf sw low slope
  exact buy c s hs μ b hμ hb room F W sf sw low
    (fun i y hy l hl horder ↦ slope i y hy l hl (by omega))

end SmoothedSynthesis

section FundedProjection

open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation
open Installation.DonorGramJets (nativeScale)

set_option maxHeartbeats 1400000 in
/-- A funded full second-form jet on the original room prices the whole
differential of the same normal projector. The tangent coordinate operator
is the inverse Gram of the actual derivative followed by its adjoint. -/
theorem exists_funded_normal_projection_derivative_jet (n N : ℕ) (a L P : ℝ)
    (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ («G» : E n → E (criticalDim n)) (μ : ℝ) (b : Pos), (b : ℝ) ≤ 1 →
      ∀ (Ω Z V : Set (E n)) (J : ℕ), N ≤ J → IsOpen Ω → Z ⊆ Ω → Z ⊆ V →
      ContDiffOn ℝ ∞ «G» Ω → (∀ x ∈ Ω, Injective (fderiv ℝ «G» x)) →
      (∀ x ∈ Z, ∀ v, a^2*‖v‖^2 ≤ ‖fderiv ℝ «G» x v‖^2) →
      (∀ d ≤ N, ∀ x ∈ Z, (b : ℝ)^d*‖iteratedFDeriv ℝ (d+1) «G» x‖ ≤ L) →
      JetBudget J nativeScale V V (fun x ↦ μ⁻¹ • nativeSecondFormArray «G» x) P →
      let proj := fun x ↦ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ.starProjection
      ForcingJet N b Ω Z (μ⁻¹ • fderiv ℝ proj) C := by
  let c := a^2
  let K := slowInverseMajorant c⁻¹ ((2:ℝ)^N*L^2) N
  let dual := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E (criticalDim n)) (F := E (criticalDim n))).toContinuousLinearEquiv.toContinuousLinearMap
  let symmOp := (ContinuousLinearMap.compL ℝ (E n) _ _) dual
  let read := (ContinuousLinearMap.compL ℝ (E (criticalDim n)) (E n) (E (criticalDim n))).flip
  obtain ⟨r,hr,payRead⟩ := transport_linear_price (n := n)
    (U := E (criticalDim n) →L[ℝ] E n)
    (V := (E n →L[ℝ] E (criticalDim n)) →L[ℝ] E (criticalDim n) →L[ℝ] E (criticalDim n)) read
  obtain ⟨r',hr',paySymm⟩ := transport_linear_price (n := n)
    (U := E n →L[ℝ] E (criticalDim n) →L[ℝ] E (criticalDim n))
    (V := E n →L[ℝ] E (criticalDim n) →L[ℝ] E (criticalDim n)) symmOp
  let C₁ := (2:ℝ)^N*(r*((2:ℝ)^N*K*L))*(max 0 P)
  have hc : 0 < c := sq_pos_of_pos ha
  have hK : 0 ≤ K := slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) N
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (mul_nonneg hr (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hK) hL)))
    (le_max_left _ _)
  refine ⟨C₁+r'*C₁,add_nonneg hC₁ (mul_nonneg hr' hC₁),?_⟩
  intro «G» μ b hb Ω Z V J order op inside funded reg imm floor pos room proj
  let A := fderiv ℝ «G»
  let I₀ := fun x ↦ ((A x).adjoint.comp (A x)).inverse
  let left := fun x ↦ (I₀ x).comp (A x).adjoint
  let II := fun x ↦ μ⁻¹ • nativeSecondFormArray «G» x
  let adj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E n) (F := E (criticalDim n))).toContinuousLinearEquiv.toContinuousLinearMap
  have sa : ContDiffOn ℝ ∞ A Ω := reg.fderiv_of_isOpen op (m := ∞) (by simp)
  have sAdj : ContDiffOn ℝ ∞ (fun x ↦ (A x).adjoint) Ω := adj.contDiff.comp_contDiffOn sa
  have prices (d : ℕ) (hd : d ≤ N) (x : E n) (hx : x ∈ Z) : (b : ℝ)^d*‖iteratedFDeriv ℝ d A x‖ ≤ L := by
    change (b : ℝ)^d*‖iteratedFDeriv ℝ d (fderiv ℝ «G») x‖ ≤ L
    rw [norm_iteratedFDeriv_fderiv]
    exact pos d hd x hx
  obtain ⟨smoothInv,invPrices⟩ := actual_gram_inverse_slow_jets_on_samples A Ω Z op inside sa imm
    N b c L b.property hc hL floor prices
  have invJet : ForcingJet N b Ω Z I₀ K := ⟨smoothInv,smoothInv.of_le (by simp),hK,invPrices⟩
  have adjJet : ForcingJet N b Ω Z (fun x ↦ (A x).adjoint) L :=
    ⟨sAdj,sAdj.of_le (by simp),hL,actual_adjoint_slow_jets A N b L Z prices⟩
  have leftJet : ForcingJet N b Ω Z left ((2:ℝ)^N*K*L) :=
    funded_clm_comp_jet (n := n) op inside invJet adjJet
  let lift := ContinuousLinearMap.compL ℝ (E n) (E (criticalDim n)) (E (criticalDim n))
  have sproj := (native_normal_projection_gram «G» op reg imm).1
  have sRaw := sa.fderiv_of_isOpen op (m := ∞) (by simp)
  have sII : ContDiffOn ℝ ∞ II Ω := by
    have regForm := ((lift.contDiff.comp_contDiffOn sproj).clm_comp sRaw).const_smul μ⁻¹
    apply regForm.congr
    intro x _
    exact ContinuousLinearMap.ext (fun u => ContinuousLinearMap.ext (fun v => rfl))
  have iiJet : ForcingJet N b Ω Z II (max 0 P) := by
    refine ⟨sII,sII.of_le (by simp),le_max_left _ _,?_⟩
    intro d hd x hx
    have raw : ‖iteratedFDeriv ℝ d II x‖ ≤ P := by
      simpa only [nativeScale,one_pow,one_mul] using room.2.2 d (hd.trans order) x (funded hx)
    exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.property.le hb)).trans raw).trans (le_max_right _ _)
  let S₁ := fun x ↦ (read (left x)).comp (II x)
  have first : ForcingJet N b Ω Z S₁ C₁ :=
    funded_clm_comp_jet (n := n) op inside (payRead op inside leftJet) iiJet
  have result := ForcingJet.sub op inside (ForcingJet.neg op inside first) (paySymm op inside first)
  apply ForcingJet.congr op inside result
  intro x hx
  apply ContinuousLinearMap.ext
  intro u
  let C₀ := ((proj x).comp (fderiv ℝ (fderiv ℝ «G») x u)).comp (left x)
  have deriv : fderiv ℝ proj x u = -C₀-dual C₀ := native_normal_projection_derivative_eq «G» op reg imm x hx u
  have scale : S₁ x u = μ⁻¹ • C₀ := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  change μ⁻¹ • fderiv ℝ proj x u = -(S₁ x u)-dual (S₁ x u)
  rw [deriv,smul_sub,smul_neg,← dual.map_smul,← scale]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {«ι» : Type*} [Fintype «ι»]

/-- At the initial state the smoothed displacement vanishes identically.
Consequently the first correction ticket and the preordered full normal
room ticket measure exactly the same installed map and physical slope. -/
theorem exists_first_installed_projection_derivative_jet (N : ℕ) (a L roomPrice : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
      (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (Fout : M → Y) (μ ρ h : ℝ)
      (hp : 0 < h) (small : h < 1),
      let start := PhysicalIterationState.first (n := n) (M := M) h hp small
      ∀ sourceOrder : ℕ, N ≤ sourceOrder → PhysicalCorrectionOrderAt A c s B g Fout μ L a ρ 0 sourceOrder start →
      ∀ (i : «ι») (Ω Z V : Set X) (J : ℕ) (ell : Pos),
      N ≤ J → IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i → Z ⊆ V →
      (ell : ℝ) ≤ start.width*start.amplitude^(B 0).ε →
      let «G» := nativeReferenceMap A c s Fout i
      JetBudget J nativeScale V V (fun x ↦ μ⁻¹ • nativeSecondFormArray «G» x) roomPrice →
      let proj := fun x ↦ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ.starProjection
      ForcingJet N ell Ω Z (μ⁻¹ • fderiv ℝ proj) C ∧
        ∀ x y : X, segment ℝ x y ⊆ Z → ‖μ⁻¹ • (proj y-proj x)‖ ≤ C*‖y-x‖ := by
  obtain ⟨C,hC,buy⟩ := exists_funded_normal_projection_derivative_jet n N a (max L 1) roomPrice ha
    (zero_le_one.trans (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro A c s hs B g Fout μ ρ h hp small start sourceOrder enough source i Ω Z V J ell order op inside observed funded narrow «G» room proj
  let b := start.width*start.amplitude^(B 0).ε
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition Fout start.position σ) σ start.amplitude
  let T := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let pair := smoothedCorrectionPair (B 0).grade b T.part T.chart T.cutoff start.position «D»
  let K := scaledMomentKernel b (smoothingKernel n (B 0).grade)
  have zero : chartSmoothing MeasureTheory.volume K T.part T.chart T.cutoff (0 : M → Y) = 0 := by
    simpa only [zero_smul] using chartSmoothing_const_smul MeasureTheory.volume K T.part T.chart T.cutoff 0 (0 : M → Y)
  have zp : pair.1 = 0 := zero
  have same : installedPosition Fout pair.1 σ = Fout := by simp only [zp,installedPosition,smul_zero,add_zero]
  let H := nativeReferenceMap A c s (installedPosition Fout pair.1 σ) i
  have measured : ContDiffOn ℝ ∞ H Ω ∧ (∀ x ∈ Ω, Injective (fderiv ℝ H x)) ∧
      (∀ x ∈ Z, ∀ v : X, a^2*‖v‖^2 ≤ ‖fderiv ℝ H x v‖^2) ∧
      ∀ d ≤ sourceOrder, ∀ x ∈ Z, (ell : ℝ)^d*‖iteratedFDeriv ℝ (d+1) H x‖ ≤ max L 1 :=
    source.carrier_map_prices hs ha i Ω Z inside observed ell ell.property.le narrow
  have sameChart : H = «G» := congrArg (fun f ↦ nativeReferenceMap A c s f i) same
  rw [sameChart] at measured
  have b1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg start.positive.le _) start.width_le_one).trans
    (Real.rpow_le_one start.positive.le start.small.le (B 0).ε_pos.le)
  have jet := buy «G» μ ell (narrow.trans b1) Ω Z V J order op inside funded measured.1 measured.2.1
    measured.2.2.1 (fun d hd ↦ measured.2.2.2 d (hd.trans enough)) room
  refine ⟨jet,?_⟩
  intro x y segmentIn
  have regP := (native_normal_projection_gram «G» op measured.1 measured.2.1).1
  have dp (z : X) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ proj z :=
    (regP.contDiffAt (op.mem_nhds (inside (segmentIn hz)))).differentiableAt (by simp)
  have bound (z : X) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ (fun w ↦ μ⁻¹ • proj w) z‖ ≤ C := by
    rw [fderiv_fun_const_smul (dp z hz)]
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.smul_apply] using jet.budget.2.2 0 (Nat.zero_le N) z (segmentIn hz)
  rw [smul_sub]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (dp z hz).const_smul μ⁻¹)
    bound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

private theorem funded_anchored_projection {O : Set X} (op : IsOpen O) (P : X → Y →L[ℝ] Y)
    (reg : ContDiffOn ℝ ∞ P O) (μ : ℝ) (hμ : 0 < μ) (b : Pos) (Q : ℕ) (z x : X)
    (inside : segment ℝ z x ⊆ O) (C : ℝ)
    (paid : ForcingJet Q b O (segment ℝ z x) (μ⁻¹ • fderiv ℝ P) C) :
    ForcingJet (Q+1) b O (segment ℝ z x) (fun y ↦ P y-P x) (μ*(C*max (b:ℝ) ‖x-z‖)) := by
  let R := μ⁻¹ • P
  have sr : ContDiffOn ℝ ∞ R O := reg.const_smul μ⁻¹
  have diff : ForcingJet Q b O (segment ℝ z x) (fderiv ℝ R) C := ForcingJet.congr op inside paid (by
    intro y hy
    change fderiv ℝ (fun w ↦ μ⁻¹ • P w) y = μ⁻¹ • fderiv ℝ P y
    rw [fderiv_fun_const_smul ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))])
  have ball : segment ℝ z x ⊆ Metric.closedBall x ‖x-z‖ := by
    apply (convex_closedBall x _).segment_subset
    · rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
    · simp
  have hC := paid.budget.2.1
  have anchored : ForcingJet (Q+1) b O (segment ℝ z x) (fun y ↦ R y-R x) (C*max (b:ℝ) ‖x-z‖) := by
    have ss : ContDiffOn ℝ ∞ (fun y ↦ R y-R x) O := sr.sub contDiffOn_const
    refine ⟨ss,ss.of_le (by simp),mul_nonneg hC (b.property.le.trans (le_max_left _ _)),?_⟩
    intro k hk y hy
    cases k with
    | zero =>
      simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      have bound := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (sr.contDiffAt (op.mem_nhds (inside hw))).differentiableAt (by simp))
        (fun w hw ↦ by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using diff.budget.2.2 0 (Nat.zero_le Q) w hw)
        (right_mem_segment ℝ z x) hy
      have sep : ‖y-x‖ ≤ ‖x-z‖ := by simpa only [Metric.mem_closedBall,dist_eq_norm] using ball hy
      exact bound.trans (mul_le_mul_of_nonneg_left (sep.trans (le_max_right _ _)) hC)
    | succ k =>
      have ry : ContDiffAt ℝ (k+1 : ℕ) R y := (sr.contDiffAt (op.mem_nhds (inside hy))).of_le (by simp)
      change (b:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) (R - fun _ ↦ R x) y‖ ≤ _
      rw [iteratedFDeriv_sub_apply ry contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k+1≠0),
        Pi.zero_apply,sub_zero,←norm_iteratedFDeriv_fderiv]
      calc
        _ = ((b:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ R) y‖)*b := by rw [pow_succ]; ring
        _ ≤ C*(b:ℝ) := mul_le_mul_of_nonneg_right (diff.budget.2.2 k (by omega) y hy) b.property.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hC
  have scaled := ForcingJet.scale op inside μ anchored
  rw [abs_of_pos hμ] at scaled
  apply ForcingJet.congr op inside scaled
  intro y _
  change P y-P x = μ • (μ⁻¹ • P y-μ⁻¹ • P x)
  rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul,one_smul]

private theorem funded_taylor_at_receiver {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K N : ℕ} {d b : Pos} {O Z : Set X} {f : X → V} {C : ℝ} (paid : ForcingJet N b O Z f C)
    (grade : K ≤ N) (width : (d : ℝ) ≤ b) {x : X} (hit : x ∈ Z) :
    ForcingJet K d O {x} f C := by
  refine ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,?_⟩
  intro k hk y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le width k) (norm_nonneg _)).trans
    (paid.budget.2.2 k (hk.trans grade) _ hit)

/-- Lower the actual normal coefficient at the fixed receiver and at the
moving receiver. The fixed tangent projection of the coefficient equals a
projection difference times that coefficient. Moving the tangent projector
introduces a second product containing the same paid difference. -/
theorem funded_normal_coefficient_lowered_taylor_jets («G» ν : X → Y) (μ : ℝ) (hμ : 0 < μ)
    (Q : ℕ) (b d : Pos) (db : (d:ℝ) ≤ b) (z V : X) {O : Set X} (op : IsOpen O)
    (reg : ContDiffOn ℝ ∞ «G» O) (imm : ∀ y ∈ O, Injective (fderiv ℝ «G» y))
    (normal : ∀ y ∈ O, ν y ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ) (C W A₀ : ℝ) :
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let proj := fun y ↦ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ.starProjection
    let D₀ := μ*(C*max (b:ℝ) ‖x-z‖)
    let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    let F₀ := ((2:ℝ)^(Q+1)*D₀*W)*R
    let err := fun y ↦ ν y-frechetTaylor ν Q z (y-z)
    seg ⊆ O → ForcingJet Q b O seg (μ⁻¹ • fderiv ℝ proj) C →
    ForcingJet (Q+1) b O seg ν W → ForcingJet Q b O seg (fderiv ℝ «G») A₀ →
    ForcingJet Q d O {x} err (W*R) ∧
      ForcingJet Q d O {x} (fun y ↦ (fderiv ℝ «G» x).adjoint (err y)) (A₀*F₀) ∧
      ForcingJet Q d O {x} (primaryLowered «G» err) ((2:ℝ)^Q*A₀*(F₀+(2:ℝ)^Q*D₀*(W*R))) := by
  intro x seg proj D₀ R F₀ err inside slope coefficient tangent
  let T := ContinuousLinearMap.id ℝ Y-proj x
  let Δ := fun y ↦ proj y-proj x
  let applyY := ContinuousLinearMap.id ℝ (Y →L[ℝ] Y)
  have xs : x ∈ seg := right_mem_segment ℝ z x
  have single : ({x} : Set X) ⊆ O := singleton_subset_iff.mpr (inside xs)
  have sp := (native_normal_projection_gram «G» op reg imm).1
  have delta : ForcingJet (Q+1) b O seg Δ D₀ := funded_anchored_projection op proj sp μ hμ b Q z x inside C slope
  have product := ForcingJet.bilinear op inside applyY ContinuousLinearMap.norm_id_le delta coefficient
  have test : ForcingJet (Q+1) b O seg (T ∘ ν) ((2:ℝ)^(Q+1)*D₀*W) := by
    apply ForcingJet.congr op inside product
    intro y hy
    change ν y-proj x (ν y) = proj y (ν y)-proj x (ν y)
    rw [Submodule.starProjection_eq_self_iff.mpr (normal y hy)]
  have pos := funded_vector_taylor_jet ν b d Q op z V W inside coefficient
  have taylor := funded_vector_taylor_jet (T ∘ ν) b d Q op z V _ inside test
  have fixed : ForcingJet Q d O {x} (fun y ↦ T (err y)) F₀ := by
    apply ForcingJet.congr op single taylor
    intro y _
    change T (ν y-frechetTaylor ν Q z (y-z)) = T (ν y)-frechetTaylor (T ∘ ν) Q z (y-z)
    rw [map_sub,primaryTaylor_map T ν Q z (y-z) (coefficient.smooth.contDiffAt
      (op.mem_nhds (inside (left_mem_segment ℝ z x))))]
  have cancel (y : X) (v : Y) : (fderiv ℝ «G» y).adjoint (proj y v) = 0 := by
    have mem : proj y v ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ := Submodule.starProjection_apply_mem _ v
    rwa [ContinuousLinearMap.orthogonal_range] at mem
  have dx : ‖(fderiv ℝ «G» x).adjoint‖ ≤ A₀ := by
    exact (ContinuousLinearMap.adjoint.norm_map (fderiv ℝ «G» x)).le.trans (by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using tangent.budget.2.2 0 (Nat.zero_le Q) x xs)
  have fixedRead := (ForcingJet.linear op single (fderiv ℝ «G» x).adjoint fixed).increase
    (mul_le_mul_of_nonneg_right dx fixed.budget.2.1)
  refine ⟨pos,ForcingJet.congr op single fixedRead (fun y _ ↦ ?_),?_⟩
  · change (fderiv ℝ «G» x).adjoint (err y) = (fderiv ℝ «G» x).adjoint (err y-proj x (err y))
    rw [map_sub _ (err y) (proj x (err y)),cancel,sub_zero]
  · have deltaAt := funded_taylor_at_receiver (K := Q) delta (by omega) db xs
    have term := ForcingJet.bilinear op single applyY ContinuousLinearMap.norm_id_le deltaAt pos
    have transverse := ForcingJet.sub op single fixed term
    have dg := funded_taylor_at_receiver tangent le_rfl db xs
    have read := ForcingJet.bilinear op single primary_adjoint_eval primary_adjoint_eval_norm dg transverse
    apply ForcingJet.congr op single read
    intro y _
    change (fderiv ℝ «G» y).adjoint (err y) = (fderiv ℝ «G» y).adjoint
      ((err y-proj x (err y))-(proj y (err y)-proj x (err y)))
    rw [show (err y-proj x (err y))-(proj y (err y)-proj x (err y)) = err y-proj y (err y) by abel,
      map_sub _ (err y) (proj y (err y)),cancel,sub_zero]

/-- The canonical material row uses only the normal part of the Hessian.
The original room ticket and held-frame values pay its operator norm. -/
theorem PhysicalSourceRowGeometry.material_row_norm_of_full_normal (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {μ cG G₀ R₀ R_B F₀ E₀ H₀ ell Δ : ℝ} {N : ℕ} {«G» : X → Y}
    {frame : X → Nm →L[ℝ] Y} {strength : X → Nm →L[ℝ] Nm} {O Z : Set X}
    (geo : PhysicalSourceRowGeometry j μ «G» frame strength O Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hH : 0 ≤ H₀) (x : X) (hx : x ∈ Z)
    (price : ‖μ⁻¹ • nativeSecondFormArray «G» x‖ ≤ H₀) :
    ‖physicalMaterialShapeRow j μ «G» frame strength x‖ ≤
      ‖Coefficients.ReachedShape.assembleShapeRows k j‖*(F₀*E₀*H₀) := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows k j
  let pair := normalHessianPair («X» := X) (H := Y)
  have values : ‖frame x‖ ≤ F₀ ∧ ‖strength x‖ ≤ E₀ := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using geo.frameJets 0 (Nat.zero_le N) x hx
  rw [Coefficients.ReachedShape.assembled_material_shape]
  apply (A.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hF hE) hH)).mpr
  intro i
  let e : Nm := EuclideanSpace.single i 1
  let v := frame x (strength x e)
  have held : ‖strength x e‖ ≤ E₀ := by
    simpa only [e,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using
      ((strength x).le_opNorm e).trans (mul_le_mul_of_nonneg_right values.2 (norm_nonneg e))
  have column : ‖v‖ ≤ F₀*E₀ := ((frame x).le_opNorm _).trans
    (mul_le_mul values.1 held (norm_nonneg _) hF)
  change ‖μ⁻¹ • pair v (nativeSecondFormArray «G» x)‖ ≤ _
  rw [← (pair v).map_smul μ⁻¹ (nativeSecondFormArray «G» x)]
  exact transport_contract pair (norm_normalHessianPair_le_one («X» := X) (H := Y)) column price

private theorem transport_room_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {B : ℝ} {J : ℕ} {O : Set X} {x : X}
    (h : JetBudget J nativeScale O O f B) (hx : x ∈ O) : ‖f x‖ ≤ B := by
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h.2.2 0 (Nat.zero_le J) x hx

/-- Purchase the actual normal part of a material coefficient and both
Taylor readings from a funded full-curvature room and the same geometry.
The covector can vary throughout the room. -/
theorem exists_funded_normalSynthesis_lowered_taylor_jets (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (Q : ℕ) (a G₀ H₀ R₀ R_B F₀ E₀ : ℝ) (ha : 0 < a) (hG : 0 ≤ G₀) (hH : 0 ≤ H₀)
    (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (μ : ℝ), 0 < μ → ∀ («G» : X → Y)
      (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (τ : X → StrongDual ℝ S)
      (b d : Pos), (d:ℝ) ≤ b → (b:ℝ) ≤ 1 → ∀ (z V : X) (O room : Set X) (J : ℕ) (fee : ℝ),
      let x := z+(d:ℝ) • V
      let seg := segment ℝ z x
      let ν := fun y ↦ normalSynthesisMap j μ «G» frame strength y (τ y)
      let err := fun y ↦ ν y-frechetTaylor ν Q z (y-z)
      let W := (2:ℝ)^(Q+1)*B*fee
      let D₀ := μ*(C*max (b:ℝ) ‖x-z‖)
      let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
      let fixed := ((2:ℝ)^(Q+1)*D₀*W)*R
      IsOpen O → seg ⊆ O → seg ⊆ room → Q ≤ J →
      PhysicalSourceRowGeometry j μ «G» frame strength O seg b b (Q+1) (a^2) G₀ R₀ R_B F₀ E₀ →
      JetBudget J nativeScale room room (fun y ↦ μ⁻¹ • nativeSecondFormArray «G» y) H₀ →
      ForcingJet (Q+1) b O seg τ fee →
      ForcingJet Q d O {x} err (W*R) ∧
        ForcingJet Q d O {x} (fun y ↦ (fderiv ℝ «G» x).adjoint (err y)) (G₀*fixed) ∧
        ForcingJet Q d O {x} (primaryLowered «G» err) ((2:ℝ)^Q*G₀*(fixed+(2:ℝ)^Q*D₀*(W*R))) := by
  let B₀ := ‖Coefficients.ReachedShape.assembleShapeRows k j‖*(F₀*E₀*H₀)
  have hB : 0 ≤ B₀ := mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) (mul_nonneg (mul_nonneg hF hE) hH)
  obtain ⟨B,hB',synthesize⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet (k := k) j (Q+1) B₀ R₀ R_B F₀ E₀ hB hR hright hF hE
  obtain ⟨C,hC,project⟩ := exists_funded_normal_projection_derivative_jet n Q a G₀ H₀ ha hG
  refine ⟨C,B,hC,hB',?_⟩
  intro μ hμ «G» frame strength τ b d db hb z V O room J fee x seg ν err W D₀ R fixed op inside seen grade geo paid covector
  have bRow (y : X) (hy : y ∈ seg) : ‖physicalMaterialShapeRow j μ «G» frame strength y‖ ≤ B₀ :=
    PhysicalSourceRowGeometry.material_row_norm_of_full_normal j geo hF hE hH y hy (transport_room_zero paid (seen hy))
  have synthesis : ForcingJet (Q+1) b O seg (normalSynthesisMap j μ «G» frame strength) B :=
    synthesize b hb μ (a^2) G₀ «G» frame strength O seg op inside geo bRow
  have value : ForcingJet (Q+1) b O seg ν W := transport_apply_jet op inside synthesis covector
  have slope := project «G» μ b hb O seg room J grade op inside seen geo.smooth geo.immersion geo.gram
    (fun r hr ↦ geo.position r (by omega)) paid
  have sg := geo.smooth.fderiv_of_isOpen op (m := ∞) (by simp)
  have tangent : ForcingJet Q b O seg (fderiv ℝ «G») G₀ := by
    refine ⟨sg,sg.of_le (by simp),hG,?_⟩
    intro r hr y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact geo.position r (by omega) y hy
  have hn : ∀ y ∈ O, ν y ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ :=
    fun y hy => geo.normal y hy _
  exact funded_normal_coefficient_lowered_taylor_jets «G» ν μ hμ Q b d db z V op geo.smooth geo.immersion
    hn C W G₀ inside slope value tangent

/-- The first feedback table pays the ordinary Hessian on the installed chart.
The centered position and the native reference have identical positive jets. -/
theorem FeedbackReferenceTables.rawHessian_jet {A : BufferedScalarAtlas «ι» n M}
    {c : «ι» → X} {s : Pos} {F : M → Y} {h₀ ε : ℝ} {N : ℕ}
    (table : FeedbackReferenceTables A c s F h₀ ε N) (smooth : ContMDiff IM IY ∞ F)
    (i : «ι») (h u : ℝ) (hh : 0 < h) (entry : h ≤ h₀) (hu : 0 < u) (unit : u ≤ 1)
    (b : Pos) (hb : (b : ℝ) ≤ 1) (narrow : (b : ℝ) ≤ u*h^ε)
    (O Z₀ : Set X) (op : IsOpen O) (seen : Z₀ ⊆ A.observationSet c s i)
    (reg : ContDiffOn ℝ ∞ (nativeReferenceMap A c s F i) O) :
    ForcingJet N b O Z₀ (ShapeResponse.rawHessian (nativeReferenceMap A c s F i)) (1/2) := by
  let «G» := nativeReferenceMap A c s F i
  have sh : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian «G») O :=
    (reg.fderiv_of_isOpen op (m := ∞) (by simp)).fderiv_of_isOpen op (by simp)
  refine ⟨sh,sh.of_le (by simp),by norm_num,?_⟩
  intro l hl x hx
  have measured := (table h u hh entry hu unit i x (seen hx) l hl).2
  have power : (b:ℝ)^l ≤ (u*h^ε)^(l-1) :=
    (pow_le_pow_of_le_one b.property.le hb (by omega : l-1≤l)).trans
      (pow_le_pow_left₀ b.property.le narrow _)
  apply (mul_le_mul_of_nonneg_right power (norm_nonneg _)).trans
  simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv] at measured ⊢
  rw [nativeReferenceMap_eq_centered_jet A c s F smooth i x (seen hx) (l+1+1) (by omega)]
  exact measured

private theorem funded_split_lowered_taylor_jets («G» f r : X → Y) (μ : ℝ) (hμ : 0 < μ)
    (Q : ℕ) (b d : Pos) (db : (d:ℝ) ≤ b) (z V : X) {O : Set X} (op : IsOpen O)
    (reg : ContDiffOn ℝ ∞ «G» O) (imm : ∀ y ∈ O, Injective (fderiv ℝ «G» y))
    (normal : ∀ y ∈ O, f y-μ • r y ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ)
    (C W K L : ℝ) (small : μ ≤ 1) :
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let proj := fun y ↦ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ.starProjection
    let D₀ := C*max (b:ℝ) ‖x-z‖
    let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    let err := fun y ↦ f y-frechetTaylor f Q z (y-z)
    seg ⊆ O → ForcingJet Q b O seg (μ⁻¹ • fderiv ℝ proj) C →
    ForcingJet (Q+1) b O seg f W → ForcingJet (Q+1) b O seg r K →
    ForcingJet Q b O seg (fderiv ℝ «G») L →
    ForcingJet Q d O {x} err (W*R) ∧ ForcingJet Q d O {x} (primaryLowered «G» err)
      (μ*((2:ℝ)^Q*L*((2:ℝ)^(Q+1)*D₀*(W+K)*R+(2:ℝ)^Q*D₀*((W+K)*R)+K*R))) := by
  intro x seg proj D₀ R err inside slope coef riesz dg
  let ν := f-μ • r
  let ne := fun y ↦ ν y-frechetTaylor ν Q z (y-z)
  let te := fun y ↦ r y-frechetTaylor r Q z (y-z)
  have single : ({x} : Set X) ⊆ O := singleton_subset_iff.mpr (inside (right_mem_segment ℝ z x))
  have sz : O ∈ 𝓝 z := op.mem_nhds (inside (left_mem_segment ℝ z x))
  have scaled := ForcingJet.scale op inside μ riesz
  have kBound : |μ| * K ≤ K := by
    rw [abs_of_pos hμ]
    exact mul_le_of_le_one_left riesz.budget.2.1 small
  have nPaid : ForcingJet (Q+1) b O seg ν (W+K) :=
    ForcingJet.sub op inside coef (scaled.increase kBound)
  have lowered := (funded_normal_coefficient_lowered_taylor_jets «G» ν μ hμ Q b d db z V op reg imm
    normal C (W+K) L inside slope nPaid dg).2.2
  have tPaid := funded_vector_taylor_jet r b d Q op z V K inside riesz
  have tRead := ForcingJet.bilinear op single primary_adjoint_eval primary_adjoint_eval_norm
    (funded_taylor_at_receiver dg le_rfl db (right_mem_segment ℝ z x)) tPaid
  have both := ForcingJet.add op single lowered (ForcingJet.scale op single μ tRead)
  have sf := coef.smooth.contDiffAt sz
  have sr := riesz.smooth.contDiffAt sz
  let scalar := μ • ContinuousLinearMap.id ℝ Y
  have expand (y : X) : err y = ne y + μ • te y := by
    change f y-frechetTaylor f Q z (y-z) =
      ((f y-μ • r y)-frechetTaylor (f-μ • r) Q z (y-z)) + μ • (r y-frechetTaylor r Q z (y-z))
    rw [primaryTaylor_sub f (μ • r) Q z (y-z) sf (sr.const_smul μ)]
    have commute : frechetTaylor (μ • r) Q z (y-z) = μ • frechetTaylor r Q z (y-z) :=
      (primaryTaylor_map scalar r Q z (y-z) sr).symm
    rw [commute,smul_sub]
    abel
  refine ⟨funded_vector_taylor_jet f b d Q op z V W inside coef,?_⟩
  apply ForcingJet.congr op single (both.increase (le_of_eq (by
    rw [abs_of_pos hμ]
    dsimp only [D₀,R]
    ring)))
  intro y _
  change (fderiv ℝ «G» y).adjoint (err y) =
    (fderiv ℝ «G» y).adjoint (ne y)+μ • (fderiv ℝ «G» y).adjoint (te y)
  rw [expand,map_add,map_smul]

open SignedPencils.P04 NewBatch06 Matrix MvPolynomial in
/-- The marked coefficient of the original installed reference is a normal
lift plus its slope times a tangent inverse. The full second form prices the
change of normal plane, while the first feedback table prices the ordinary
Christoffel term. Both Taylor readings use the same installed chart. -/
theorem exists_funded_markedReceiverRow_lowered_taylor_jets
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (Q : ℕ) (a L P R₀ R_B F₀ E₀ : ℝ) (ha : 0 < a) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ C B U T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ U ∧ 0 ≤ T ∧
    ∀ (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Pos) (Fout : M → Y),
      ContMDiff IM IY ∞ Fout → ∀ (i : «ι») (h₀ ε h u : ℝ) (N : ℕ), Q+1 ≤ N →
      FeedbackReferenceTables A c s Fout h₀ ε N → 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm)
      (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
      (col : Z → Fin n → MvPolynomial (Fin n) ℂ) («D» : ℕ) (p : Z) (slot : Fin 3)
      (e : Fin n →₀ ℕ) (read : ℂ →L[ℝ] ℝ) (b d : Pos), (d:ℝ) ≤ b → (b:ℝ) ≤ 1 →
      (b:ℝ) ≤ u*h^ε → ∀ (z V : X) (O room : Set X) (J : ℕ),
      let «G» := nativeReferenceMap A c s Fout i
      let x := z+(d:ℝ) • V
      let seg := segment ℝ z x
      let rebase := marked_rebase_linear («D»+1) (normalizedPhysicalMatrix (H p))
      let extract := read.toLinearMap.comp (((MvPolynomial.lcoeff ℂ e).comp rebase).restrictScalars ℝ)
      let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
      let coeff := fun i => extract (col p i)
      let t := if slot.val=2 then ∑ i, coeff i • e₀ i else 0
      let fixed := (extract.comp (marked_stress_read j (fun _ => (0:Y)) (H p) (ξ p) (col p) 0 slot)).toContinuousLinearMap
      let amount := if slot.val=2 then ∑ i, |coeff i| * (T*‖e₀ i‖) else ‖fixed‖
      let K := ‖t‖*U
      let W := (2:ℝ)^(Q+1)*B*amount+K
      let f := fun y => (WithLp.toLp 2 (fun l =>
        read ((markedReceiverRow basis j μ «G» frame strength H ξ col «D» l slot (p,y)).coeff e)) : Y)
      let err := fun y ↦ f y-frechetTaylor f Q z (y-z)
      let D₀ := C*max (b:ℝ) ‖x-z‖
      let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
      IsOpen O → seg ⊆ O → seg ⊆ room → seg ⊆ A.observationSet c s i → Q ≤ J →
      PhysicalSourceRowGeometry j μ «G» frame strength O seg b b (Q+1) (a^2) L R₀ R_B F₀ E₀ →
      JetBudget J nativeScale room room (fun y ↦ μ⁻¹ • nativeSecondFormArray «G» y) P →
      ForcingJet Q d O {x} err (W*R) ∧ ForcingJet Q d O {x} (primaryLowered «G» err)
        (μ*((2:ℝ)^Q*L*((2:ℝ)^(Q+1)*D₀*(W+K)*R+(2:ℝ)^Q*D₀*((W+K)*R)+K*R))) := by
  let B₀ := ‖Coefficients.ReachedShape.assembleShapeRows k j‖*(F₀*E₀*P)
  have hB : 0 ≤ B₀ := mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) (mul_nonneg (mul_nonneg hF hE) hP)
  obtain ⟨B,hB',synthesize⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet (k := k) j
    (Q+1) B₀ R₀ R_B F₀ E₀ hB hR hright hF hE
  obtain ⟨C,hC,project⟩ := exists_funded_normal_projection_derivative_jet n Q a L P ha hL
  obtain ⟨U,T,hU,hT,stress⟩ := PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw
    (k := k) j (Q+1) (a^2) L (1/2) (sq_pos_of_pos ha) hL (by norm_num)
  refine ⟨C,B,U,T,hC,hB',hU,hT,?_⟩
  intro A c s Fout smooth i h₀ ε h u N enough table hh entry hu unit μ hμ small frame strength
    H ξ col «D» p slot e read b d db hb narrow z V O room J «G» x seg rebase extract e₀ coeff t fixed
    amount K W f err D₀ R op inside live observed grade geo full
  have ordinary := FeedbackReferenceTables.rawHessian_jet
    (A := A) (c := c) (s := s) (F := Fout) (h₀ := h₀) (ε := ε) (N := Q+1)
    (fun h' u' hp he up ue i' y hy l hl ↦ table h' u' hp he up ue i' y hy l (hl.trans enough))
    smooth i h u hh entry hu unit b hb narrow O seg op observed geo.smooth
  have bRow (y : X) (hy : y ∈ seg) : ‖physicalMaterialShapeRow j μ «G» frame strength y‖ ≤ B₀ :=
    PhysicalSourceRowGeometry.material_row_norm_of_full_normal j geo hF hE hP y hy (transport_room_zero full (live hy))
  have synthesis := synthesize b hb μ (a^2) L «G» frame strength O seg op inside geo bRow
  obtain ⟨right,connection⟩ := stress b μ hμ small «G» frame strength O seg op inside R₀ R_B F₀ E₀ geo ordinary
  have row := markedReceiverRow_actual_coefficient_jet basis j μ «G» frame strength H ξ col «D» p slot e read
    (Q+1) b O seg op inside U T B right connection synthesis
  have k0 : 0 ≤ K := mul_nonneg (norm_nonneg _) hU
  have adjCost : |μ| * K ≤ K := by
    rw [abs_of_pos hμ]
    exact mul_le_of_le_one_left k0 small
  have paid : ForcingJet (Q+1) b O seg f W := by
    apply row.increase
    change (2:ℝ)^(Q+1)*B*amount + |μ| * K ≤ (2:ℝ)^(Q+1)*B*amount + K
    exact add_le_add le_rfl adjCost
  let r := fun y ↦ freeGramRightInverse (fderiv ℝ «G» y) t
  let eval : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y t
  have contract : ‖eval‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun M ↦ (M.le_opNorm t).trans_eq (mul_comm _ _))
  have riesz : ForcingJet (Q+1) b O seg r K :=
    (ForcingJet.linear op inside eval right).increase (mul_le_mul_of_nonneg_right contract hU)
  have normal (y : X) (hy : y ∈ O) : f y-μ • r y ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ := by
    rw [show f y = _ from markedReceiverRow_coefficient_lifts basis j μ «G» frame strength H ξ col «D» p slot e read y]
    change _ + μ • r y - μ • r y ∈ _
    rw [add_sub_cancel_right]
    exact geo.normal y hy _
  have slope := project «G» μ b hb O seg room J grade op inside live geo.smooth geo.immersion geo.gram
    (fun l hl ↦ geo.position l (by omega)) full
  have sg := geo.smooth.fderiv_of_isOpen op (m := ∞) (by simp)
  have dg : ForcingJet Q b O seg (fderiv ℝ «G») L := by
    refine ⟨sg,sg.of_le (by simp),hL,?_⟩
    intro l hl y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact geo.position l (by omega) y hy
  exact funded_split_lowered_taylor_jets «G» f r μ hμ Q b d db z V op geo.smooth geo.immersion normal
    C W K L small inside slope paid riesz dg

open SignedPencils.P04 NewBatch06 Matrix MvPolynomial in
/-- One early purchase covers both quadratures, every slot and all bounded
moment exponents of the fixed compact column menu on the installed map. -/
theorem exists_funded_marked_material_lowered_taylor_jets
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X) (Q «D» : ℕ)
    (K Ω : Set P) (ck : IsCompact K) (opΩ : IsOpen Ω) (within : K ⊆ Ω)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs,SmoothColumnOn Ω f) (symm : ∀ p ∈ Ω,(H p).transpose=H p)
    (pos : ∀ p ∈ Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (a L fullPrice R₀ R_B F₀ E₀ : ℝ) (ha : 0 < a) (hL : 0 ≤ L) (hP : 0 ≤ fullPrice)
    (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    let cap := n*(«D»+1)
    ∃ C₀ W K₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ W ∧ 0 ≤ K₀ ∧
    ∀ (A : BufferedScalarAtlas «ι» n M) (centers : «ι» → X) (s : Pos) (Fout : M → Y),
    ContMDiff IM IY ∞ Fout → ∀ (i : «ι») (h₀ ε h u₀ : ℝ) (N : ℕ), Q+1 ≤ N →
    FeedbackReferenceTables A centers s Fout h₀ ε N → 0 < h → h ≤ h₀ → 0 < u₀ → u₀ ≤ 1 →
    ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm)
    (b d : Pos), (d:ℝ) ≤ b → (b:ℝ) ≤ 1 → (b:ℝ) ≤ u₀*h^ε → ∀ (z V : X) (O room : Set X) (J : ℕ),
    let «G» := nativeReferenceMap A centers s Fout i
    let x := z+(d:ℝ) • V
    let seg := segment ℝ z x
    let D₀ := C₀*max (b:ℝ) ‖x-z‖
    let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
    IsOpen O → seg ⊆ O → seg ⊆ room → seg ⊆ A.observationSet centers s i → Q ≤ J →
    PhysicalSourceRowGeometry j μ «G» frame strength O seg b b (Q+1) (a^2) L R₀ R_B F₀ E₀ →
    JetBudget J nativeScale room room (fun y ↦ μ⁻¹ • nativeSecondFormArray «G» y) fullPrice →
    ∀ p∈K, ∀ u : Fin fs.length × Fin 3, ∀ t : Fin n → Fin (cap+1), ∀ ri : Bool,
      let f := fun y => (WithLp.toLp 2 (fun l => primaryQuadrature ri
        ((markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) «D» l u.2 (p,y)).coeff
           (boundedMomentExponent cap t))) : Y)
      let err := fun y ↦ f y-frechetTaylor f Q z (y-z)
      ForcingJet Q d O {x} err (W*R) ∧ ForcingJet Q d O {x} (primaryLowered «G» err)
        (μ*((2:ℝ)^Q*L*((2:ℝ)^(Q+1)*D₀*(W+K₀)*R+(2:ℝ)^Q*D₀*((W+K₀)*R)+K₀*R))) := by
  classical
  intro cap
  let U := Fin fs.length × Fin 3
  let T := Fin n → Fin (cap+1)
  let I := U × T × Bool
  let rebase := fun p => marked_rebase_linear («D»+1) (normalizedPhysicalMatrix (H p))
  let extract (a : I) (p : P) := (primaryQuadrature a.2.2).toLinearMap.comp
    (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap a.2.1)).comp (rebase p)).restrictScalars ℝ)
  let val (a : I) (i : Fin n) (p : P) := extract a p (fs.get a.1.1 p i)
  let fixed (a : I) (p : P) := ((extract a p).comp (marked_stress_read j (fun _ => (0:Y))
    (H p) (ξ p) (fs.get a.1.1 p) 0 a.1.2)).toContinuousLinearMap
  have reg (a : I) := marked_material_inputs_smooth Ω j H ξ (fs.get a.1.1) «D» a.1.2
    (boundedMomentExponent cap a.2.1) (primaryQuadrature a.2.2) sH sξ (sc _ (fs.get_mem a.1.1)) symm pos
  obtain ⟨V,hV,vals⟩ := exists_compact_coefficient_jet_price (fun _ : I × Fin n => K) (fun _ => ck)
    (fun i p => val i.1 i.2 p) (fun i p hp => ((reg i.1).1 i.2).contDiffAt (opΩ.mem_nhds (within hp))) 0 0
  obtain ⟨B,hB,fix⟩ := exists_compact_coefficient_jet_price (fun _ : I => K) (fun _ => ck) fixed
    (fun i p hp => (reg i).2.contDiffAt (opΩ.mem_nhds (within hp))) 0 0
  obtain ⟨C₀,E₁,R,C,hC₀,hE₁,hr,hc,buy⟩ := exists_funded_markedReceiverRow_lowered_taylor_jets
    («ι»:=«ι») (M:=M) (Z:=P) (k:=k) basis j Q a L fullPrice R₀ R_B F₀ E₀ ha hL hP hR hright hF hE
  let basis₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let amount := ∑ i : Fin n, V*‖basis₀ i‖
  have ha : 0≤amount := Finset.sum_nonneg (fun i _ => mul_nonneg hV (norm_nonneg _))
  let K₀ := amount*R
  let W := (2:ℝ)^(Q+1)*E₁*max B (C*amount)+K₀
  have hK₀ : 0 ≤ K₀ := mul_nonneg ha hr
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨C₀,W,K₀,hC₀,hW,hK₀,?_⟩
  intro A centers s Fout smooth chart h₀ ε h u₀ N enough table hh entry hu unit μ hμ small frame strength
    b d db hb narrow z V₀ O room J «G» x seg D₀ factor op inside seen observed order geo full p hp u t ri f err
  let i : I := (u,t,ri)
  have price (a : Fin n) : |val i a p| ≤ V := by
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using vals (i,a) 0 le_rfl p hp
  have constPrice : ‖fixed i p‖≤B := by
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using fix i 0 le_rfl p hp
  have sumCost : (∑ a : Fin n, |val i a p| * ‖basis₀ a‖) ≤ amount :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (price a) (norm_nonneg _)
  have tCost : ‖(if u.2.val=2 then ∑ a, val i a p • basis₀ a else 0 : X)‖ ≤ amount := by
    split_ifs
    · exact (norm_sum_le ..).trans (by simpa only [norm_smul,Real.norm_eq_abs] using sumCost)
    · simpa only [norm_zero] using ha
  have nCost : (if u.2.val=2 then ∑ a, |val i a p| * (C*‖basis₀ a‖) else ‖fixed i p‖) ≤ max B (C*amount) := by
    split_ifs
    · apply le_trans _ (le_max_right _ _)
      calc
        _ = C*∑ a, |val i a p| * ‖basis₀ a‖ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left sumCost hc
    · exact constPrice.trans (le_max_left _ _)
  have got := buy A centers s Fout smooth chart h₀ ε h u₀ N enough table hh entry hu unit
    μ hμ small frame strength H ξ (fs.get u.1) «D» p u.2 (boundedMomentExponent cap t) (primaryQuadrature ri)
    b d db hb narrow z V₀ O room J op inside seen observed order geo full
  let localK := ‖(if u.2.val=2 then ∑ a, val i a p • basis₀ a else 0 : X)‖*R
  let localW := (2:ℝ)^(Q+1)*E₁*(if u.2.val=2 then ∑ a, |val i a p| * (C*‖basis₀ a‖) else ‖fixed i p‖)+localK
  have kc : localK ≤ K₀ := mul_le_mul_of_nonneg_right tCost hr
  have wc : localW ≤ W := add_le_add (mul_le_mul_of_nonneg_left nCost (by positivity)) kc
  have pref : 0 ≤ D₀ := mul_nonneg hC₀ (b.property.le.trans (le_max_left _ _))
  have wf : 0 ≤ factor := mul_nonneg (pow_nonneg (div_nonneg d.property.le b.property.le) _)
    (pow_nonneg ((norm_nonneg V₀).trans (le_max_right 1 _)) _)
  refine ⟨got.1.increase (mul_le_mul_of_nonneg_right wc wf),got.2.increase ?_⟩
  change μ*((2:ℝ)^Q*L*((2:ℝ)^(Q+1)*D₀*(localW+localK)*factor+
    (2:ℝ)^Q*D₀*((localW+localK)*factor)+localK*factor)) ≤ _
  gcongr <;> first | exact wc | exact kc

end FundedProjection

end PhysicalSlope

#print axioms metricRowRightInverse_scalar
#print axioms FeedbackReferenceTables.rawHessian_jet
#print axioms exists_funded_markedReceiverRow_lowered_taylor_jets
#print axioms exists_funded_marked_material_lowered_taylor_jets
#print axioms normalSynthesisMap_physical_slope
#print axioms markedReceiverRow_physical_slope
#print axioms norm_markedReceiverRow_coeff_jet_physical_slope
#print axioms native_receiver_minus_frozen_scalar
#print axioms PhysicalShapeRowSource.unit_slope
#print axioms exists_uniform_slope_markedReceiver_cut_position_jet
#print axioms normalSynthesisMap_divided_strain
#print axioms native_normal_projection_derivative_tangent
#print axioms native_normal_projection_derivative_eq
#print axioms norm_divided_native_normal_projection_derivative_le
#print axioms divided_native_normal_projection_sub_le
#print axioms metricRowRightInverse_riesz_eq_freeGram
#print axioms PhysicalSourceRowGeometry.normalSynthesisMap_jet
#print axioms PhysicalSourceRowGeometry.material_row_norm_le
#print axioms PhysicalSourceRowGeometry.normalSynthesisMap_jet_of_divided_hessian
#print axioms exists_smoothed_terminal_normalSynthesisMap_jet
#print axioms exists_smoothed_terminal_normalSynthesisMap_jet_of_first_slope
#print axioms exists_funded_normal_projection_derivative_jet
#print axioms exists_first_installed_projection_derivative_jet
#print axioms funded_normal_coefficient_lowered_taylor_jets
#print axioms PhysicalSourceRowGeometry.material_row_norm_of_full_normal
#print axioms exists_funded_normalSynthesis_lowered_taylor_jets


end CriticalEmbedding.Convergence
end
