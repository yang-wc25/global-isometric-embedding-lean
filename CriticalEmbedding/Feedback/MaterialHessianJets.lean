import CriticalEmbedding.Convergence.PhysicalReferenceJetBudget
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain

/-!
# Divided Hessian data for the actual material site

A positive-order curvature bound with one power saved buys the entire
first derivative of the divided Hessian. Only the value of the Hessian
retains the late zeroth-order price. The smoothness domain is the full
native chart target, and the observation set need not be open.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Smoothing

private abbrev materialHessianMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialHessianMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialHessianMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] materialHessianMapNorm materialHessianMapSeminorm materialHessianMapSpace

private abbrev materialHessianMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialHessianMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := materialHessianMapNorm A B
  infer_instance

attribute [local instance 2300] materialHessianMapOpNorm materialHessianMapTopology

private abbrev materialHessianLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E q)

attribute [local instance 2450] materialHessianLinearSeminorm

private abbrev materialHessianSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] materialHessianSecondSeminorm

private theorem material_jet_norm_smul {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (a : ℝ) (L : U [×k]→L[ℝ] V) : ‖a • L‖ = |a| * ‖L‖ := by
  rw [norm_smul,Real.norm_eq_abs]

/-- The full flight contains the wide band, hence also every finer
band. This comparison uses only the very same amplitude and stage. -/
theorem material_flight_covers {a e y : ℝ} (pos : 0 < a) (unit : a ≤ 1)
    (rate : 0 < e) (fine : e ≤ y) :
    Real.sqrt (a^y) ≤ 33*a^(e/2-e/640) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul pos.le]
  exact (Real.rpow_le_rpow_of_exponent_ge pos unit
    (by linarith only [rate,fine] : e/2-e/640 ≤ y*(1/2))).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg pos.le _) (by norm_num))

variable {n : ℕ} {M idx κ : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {u : ℝ // 0 < u}

private theorem chart_divided_hessian_norm
    (site : MixedPhysicalSite κ idx n M) (i : idx) (z : Model) (hz : z ∈ site.obs i)
    (k : ℕ) :
    let G := nativeReferenceMap site.atlas site.center site.scale site.reference i
    let f := nativePosition (site.reference ∘ ((site.atlas.chart i).symm : Model → M))
      (site.center i) site.scale
    ‖iteratedFDeriv ℝ k (site.slope⁻¹ • ShapeResponse.rawHessian G) z‖ =
      ‖site.slope⁻¹ • iteratedFDeriv ℝ (k+2) f z‖ := by
  intro G f
  have base : ContDiffAt ℝ ∞ G z :=
    nativeReferenceMap_smooth site.atlas site.center site.scale site.reference site.smooth i z hz
  have raw : ContDiffAt ℝ ∞ (ShapeResponse.rawHessian G) z :=
    (base.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  rw [iteratedFDeriv_const_smul_apply (raw.of_le (by simp)),material_jet_norm_smul,
    material_jet_norm_smul]
  change |site.slope⁻¹| * ‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ G)) z‖ = _
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  have centered : iteratedFDeriv ℝ (k+2) G z = iteratedFDeriv ℝ (k+2) f z :=
    nativeReferenceMap_eq_centered_jet site.atlas site.center site.scale site.reference
      site.smooth i z hz (k+2) (by omega)
  rw [centered]

/-- Read the divided Hessian and its derivative on the material chart.
The two prices need no reciprocal of the chosen slope. -/
theorem MixedPhysicalSite.material_hessian_jets (site : MixedPhysicalSite κ idx n M)
    (i : idx) (J : ℕ) (d : ℝ) (unit : d ≤ 1) (early late ε : ℝ)
    (pos : 0 ≤ early) (paid : 0 ≤ ε) :
    let f := nativePosition (site.reference ∘ ((site.atlas.chart i).symm : Model → M))
      (site.center i) site.scale
    (∀ z ∈ site.obs i,
      (∀ k ≤ 1, ‖site.slope⁻¹ • iteratedFDeriv ℝ (k+2) f z‖ ≤
        early+1+(if k = 0 then late else 1)+ε) ∧
      ∀ k, 0 < k → k ≤ J → ∀ v : ℝ, 0 < v → v ≤ d →
        v^(k-1) * ‖site.slope⁻¹ • iteratedFDeriv ℝ (k+2) f z‖ ≤ early+2+ε) →
    ∀ ell : Pos, (ell:ℝ) ≤ d →
    let G := (site.scale:ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : Model → M))
    let A := site.slope⁻¹ • ShapeResponse.rawHessian G
    ForcingJet J ell (site.chart i).target (site.obs i) A (early+2+ε+max 0 late) ∧
      ∀ j, j+1 ≤ J →
        ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ A) (early+2+ε) := by
  intro f rows ell fit G A
  have regular : ContDiffOn ℝ ∞ A (site.chart i).target := by
    intro z hz
    have member := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
    have raw : ContDiffAt ℝ ∞ (site.reference ∘ ((site.chart i).symm : Model → M)) z :=
      (site.smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas member hz)).contDiffAt
    have base : ContDiffAt ℝ ∞ G z := raw.const_smul (site.scale:ℝ)⁻¹
    have second : ContDiffAt ℝ ∞ (ShapeResponse.rawHessian G) z :=
      (base.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
    exact (second.const_smul site.slope⁻¹).contDiffWithinAt
  have price : 0 ≤ early+2+ε := by linarith only [pos,paid]
  have high (k : ℕ) (positive : 0 < k) (limit : k ≤ J) (z : Model) (hz : z ∈ site.obs i) :
      (ell:ℝ)^(k-1)*‖iteratedFDeriv ℝ k A z‖ ≤ early+2+ε := by
    have same : ‖iteratedFDeriv ℝ k A z‖ = ‖site.slope⁻¹ • iteratedFDeriv ℝ (k+2) f z‖ :=
      chart_divided_hessian_norm site i z hz k
    rw [same]
    exact (rows z hz).2 k positive limit ell ell.property fit
  refine ⟨⟨regular,regular.of_le (by simp),add_nonneg price (le_max_left _ _),?_⟩,?_⟩
  · intro k hk z hz
    by_cases zero : k = 0
    · subst k
      have same : ‖iteratedFDeriv ℝ 0 A z‖ = ‖site.slope⁻¹ • iteratedFDeriv ℝ (0+2) f z‖ :=
        chart_divided_hessian_norm site i z hz 0
      rw [pow_zero,one_mul,same]
      have base := (rows z hz).1 0 (Nat.zero_le _)
      rw [if_pos rfl] at base
      exact base.trans (by linarith only [le_max_right (0:ℝ) late])
    have shrink := pow_le_pow_of_le_one ell.property.le (fit.trans unit) (Nat.sub_le k 1)
    exact (mul_le_mul_of_nonneg_right shrink (norm_nonneg _)).trans
      ((high k (Nat.pos_of_ne_zero zero) hk z hz).trans (le_add_of_nonneg_right (le_max_left _ _)))
  intro j hj
  have next : ContDiffOn ℝ ∞ (fderiv ℝ A) (site.chart i).target := by
    intro z hz
    exact ((regular.contDiffAt ((site.chart i).open_target.mem_nhds hz)).fderiv_right
      (m:=∞) (by simp)).contDiffWithinAt
  refine ⟨next,next.of_le (by simp),price,?_⟩
  intro k hk z hz
  rw [norm_iteratedFDeriv_fderiv]
  simpa only [Nat.add_sub_cancel] using high (k+1) (by omega) (by omega) z hz

#print axioms material_flight_covers
#print axioms MixedPhysicalSite.material_hessian_jets
end CriticalEmbedding.Convergence
end
