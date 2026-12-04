import CriticalEmbedding.Installation.NormalColumns
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Change of the normalized second array in native coordinates

The old graph, its perturbation and its transported normal are the physical
maps in the difference quotient. The low bounds use first through third raw
derivatives on an open native chart. No normal column is chosen globally.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.ShapeResponse

open NormalColumns FirstJetClass PolarGap GlobalEmbedding.NormalPolar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pointwise sum of the value norm and first spatial derivative norm. -/
def firstNorm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) (x : E) : ℝ :=
  ‖f x‖ + ‖fderiv ℝ f x‖

private theorem firstNorm_nonneg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) (x : E) : 0 ≤ firstNorm f x := add_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem firstNorm_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → G} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    firstNorm (f + g) x ≤ firstNorm f x + firstNorm g x := by
  simp only [firstNorm, fderiv_add hf hg, Pi.add_apply]
  linarith [norm_add_le (f x) (g x), norm_add_le (fderiv ℝ f x) (fderiv ℝ g x)]

private theorem firstNorm_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : ℝ) {f : E → G} {x : E} (hf : DifferentiableAt ℝ f x) :
    firstNorm (c • f) x = ‖c‖ * firstNorm f x := by
  simp only [firstNorm, Pi.smul_apply, fderiv_const_smul hf, norm_smul, mul_add]

private theorem firstNorm_inner {f g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    firstNorm (fun y => inner ℝ (f y) (g y)) x ≤ firstNorm f x * firstNorm g x := by
  have hd : ‖fderiv ℝ (fun y => inner ℝ (f y) (g y)) x‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro d
    rw [fderiv_inner_apply ℝ hf hg]
    calc
      _ ≤ ‖inner ℝ (f x) (fderiv ℝ g x d)‖ + ‖inner ℝ (fderiv ℝ f x d) (g x)‖ := norm_add_le _ _
      _ ≤ ‖f x‖ * (‖fderiv ℝ g x‖ * ‖d‖) + (‖fderiv ℝ f x‖ * ‖d‖) * ‖g x‖ := by
        gcongr
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm d) (norm_nonneg _))
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((fderiv ℝ f x).le_opNorm d) (norm_nonneg _))
      _ = _ := by ring
  dsimp only [firstNorm]
  nlinarith [norm_inner_le_norm (𝕜 := ℝ) (f x) (g x),
    mul_nonneg (norm_nonneg (fderiv ℝ f x)) (norm_nonneg (fderiv ℝ g x))]

private theorem firstNorm_mul {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    firstNorm (fun y => f y * g y) x ≤ firstNorm f x * firstNorm g x := by
  simpa only [Real.inner_apply, mul_comm] using firstNorm_inner hf hg

-- Fix the ordinary operator-norm instances at each successive jet order.
private local instance jetOneNormed : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance jetOneSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance jetTwoNormed : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance jetTwoSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance jetThreeNormed : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

abbrev rawHessian (f : E → F) := fderiv ℝ (fderiv ℝ f)

/-- The raw-jet ceilings coincide with standard Euclidean C³ derivative norms. -/
theorem raw_jet_norms (f : E → F) (x : E) :
    ‖rawHessian f x‖ = ‖iteratedFDeriv ℝ 2 f x‖ ∧
    ‖fderiv ℝ (rawHessian f) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  constructor
  · exact ((norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f)).symm).trans
      (norm_iteratedFDeriv_fderiv (n := 1))
  · calc
      _ = ‖iteratedFDeriv ℝ 1 (rawHessian f) x‖ := (norm_iteratedFDeriv_one _).symm
      _ = ‖iteratedFDeriv ℝ 2 (fderiv ℝ f) x‖ := norm_iteratedFDeriv_fderiv (n := 1)
      _ = _ := norm_iteratedFDeriv_fderiv (n := 2)

def hessianVector (f : E → F) (v w x : E) : F := rawHessian f x v w

private theorem apply_unit {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) {v : V} (hv : ‖v‖ ≤ 1) :
    ‖T v‖ ≤ ‖T‖ := (T.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg T))

private theorem hessianVector_differentiable_bound (f : E → F) (v w x : E)
    (hf : ContDiffAt ℝ 3 f x) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    DifferentiableAt ℝ (hessianVector f v w) x ∧
      firstNorm (hessianVector f v w) x ≤ ‖rawHessian f x‖ + ‖fderiv ℝ (rawHessian f) x‖ := by
  let L : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F := (ContinuousLinearMap.apply ℝ F w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) v)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro H
    rw [one_mul]
    change ‖H v w‖ ≤ ‖H‖
    exact (apply_unit (H v) hw).trans (apply_unit H hv)
  have hd : DifferentiableAt ℝ (rawHessian f) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h := L.hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  change ‖L (rawHessian f x)‖ + ‖fderiv ℝ (L ∘ rawHessian f) x‖ ≤ _
  rw [h.fderiv]
  have hval := (L.le_opNorm (rawHessian f x)).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hder := (L.opNorm_comp_le (fderiv ℝ (rawHessian f) x)).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  simpa only [one_mul] using add_le_add hval hder

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The same ambient polar operator used in `actualColumnResponse`. -/
def transportedColumn (f u : E → F) (μ : ℝ) (ν : E → F) (x : E) : F :=
  actualPolarOperator (firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection
    (firstJetNormal (fderiv ℝ f x)).starProjection (ν x)

omit [FiniteDimensional ℝ F] in
theorem transportedColumn_eq (f u : E → F) {μ : ℝ} (hμ : μ ≠ 0) (ν : E → F) :
    transportedColumn f u μ ν = ν + μ • actualColumnResponse f u μ ν := by
  funext x
  simp [actualColumnResponse, transportedColumn, smul_smul, hμ]

/-- Weighted difference of the actual normalized second-array entries. -/
def dividedEntry (f u : E → F) (μ : ℝ) (ν : E → F) (v w x : E) : ℝ :=
  μ⁻¹ * (inner ℝ (transportedColumn f u μ ν x) (hessianVector (f + μ • u) v w x) -
    inner ℝ (ν x) (hessianVector f v w x))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem rawHessian_add_on (f u : E → F) (μ : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hu : ContDiffOn ℝ 2 u Ω) (x : E) (hx : x ∈ Ω) :
    rawHessian (f + μ • u) x = rawHessian f x + μ • rawHessian u x := by
  have hfirst : fderiv ℝ (f + μ • u) =ᶠ[𝓝 x] fderiv ℝ f + μ • fderiv ℝ u := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hfy := ((hf y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
    have huy := ((hu y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
    simp only [fderiv_add hfy (huy.const_smul μ), fderiv_const_smul huy, Pi.add_apply, Pi.smul_apply]
  have hd {g : E → F} (hg : ContDiffOn ℝ 2 g Ω) : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (((hg x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  exact hfirst.fderiv_eq.trans (by rw [fderiv_add (hd hf) ((hd hu).const_smul μ), fderiv_const_smul (hd hu)])

omit [FiniteDimensional ℝ F] in
/-- Germ identity on the physical old and new graphs. The positive scale
cancels exactly, before any norm is taken. -/
theorem dividedEntry_eventuallyEq (f u : E → F) {μ : ℝ} (hμ : μ ≠ 0)
    (ν : E → F) (v w : E) (Ω : Set E) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hu : ContDiffOn ℝ 2 u Ω) (x : E) (hx : x ∈ Ω) :
    dividedEntry f u μ ν v w =ᶠ[𝓝 x] fun y =>
      inner ℝ (actualColumnResponse f u μ ν y) (hessianVector f v w y) +
      inner ℝ (transportedColumn f u μ ν y) (hessianVector u v w y) := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  have hh : hessianVector (f + μ • u) v w y = hessianVector f v w y + μ • hessianVector u v w y := by
    simp only [hessianVector, rawHessian_add_on f u μ Ω hΩ hf hu y hy, add_apply, smul_apply]
  have hq : actualColumnResponse f u μ ν y = μ⁻¹ • (transportedColumn f u μ ν y - ν y) := rfl
  rw [dividedEntry, hh, hq, inner_add_right, real_inner_smul_right, real_inner_smul_left, inner_sub_left]
  field_simp
  ring


/-- Within the numerical first-jet class the column is precisely the
old-to-new normal isometry at the perturbed physical position. -/
theorem transportedColumn_eq_normal_isometry (f u : E → F) (μ a B : ℝ) (ν : E → F) (x : E)
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x)
    (ha : 0 < a) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hfx : fderiv ℝ f x ∈ firstJets B a)
    (hdu : ‖fderiv ℝ u x‖ ≤ a/6) (hn : ν x ∈ firstJetNormal (fderiv ℝ f x)) :
    ∃ e : firstJetNormal (fderiv ℝ f x) ≃ₗᵢ[ℝ] firstJetNormal (fderiv ℝ (f+μ • u) x),
      transportedColumn f u μ ν x = (e ⟨ν x, hn⟩ : F) := by
  let K := firstJetNormal (fderiv ℝ f x)
  let L := firstJetNormal (fderiv ℝ (f+μ • u) x)
  have hsmall : μ * ‖fderiv ℝ u x‖ ≤ a/6 :=
    (mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)).trans (by simpa only [one_mul] using hdu)
  have hgap : ‖L.starProjection - K.starProjection‖ < 1 := by
    dsimp [L, K]
    rw [fderiv_add hf (hu.const_smul μ), fderiv_const_smul hu]
    calc
      _ ≤ (μ * ‖fderiv ℝ u x‖) * (3/a) := normal_projection_gap _ _ a μ ha hμ.le hfx.2 (by linarith)
      _ ≤ (a/6)*(3/a) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ < 1 := by field_simp; linarith
  refine ⟨actualNormalPolarEquiv L K hgap, ?_⟩
  have hp : K.orthogonalProjectionOnto (ν x) = ⟨ν x, hn⟩ :=
    Subtype.ext (K.starProjection_eq_self_iff.mpr hn)
  change actualPolarOperator L.starProjection K.starProjection (ν x) = _
  rw [← actualNormalPolarEquiv_operator L K hgap]
  simp only [ContinuousLinearMap.comp_apply, hp]
  rfl

/-- Uniform local C¹ control of a left-weighted entry of the normalized second
array. R is a common upper bound for the six independently measured raw norms
of the old Hessian, its derivative, the old column and the scalar multiplier.
The constant is chosen before the charts, graphs, scale, and radius. -/
theorem exists_uniform_weighted_entry_bound (B a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 3 f Ω → ContDiffOn ℝ 3 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ ρ : ℝ, 0 < μ → μ ≤ 1 → 0 ≤ ρ →
      ρ ≤ 1 → ρ ≤ a/6 →
      ‖rawHessian f x‖ ≤ R → ‖fderiv ℝ (rawHessian f) x‖ ≤ R →
      ‖fderiv ℝ u x‖ ≤ ρ → ‖rawHessian u x‖ ≤ ρ → ‖fderiv ℝ (rawHessian u) x‖ ≤ ρ →
      ∀ (ν : E → F) (A : E → ℝ), DifferentiableAt ℝ ν x → DifferentiableAt ℝ A x →
      (∀ᶠ y in 𝓝 x, ν y ∈ firstJetNormal (fderiv ℝ f y)) →
      ‖ν x‖ ≤ R → ‖fderiv ℝ ν x‖ ≤ R → ‖A x‖ ≤ R → ‖fderiv ℝ A x‖ ≤ R →
      ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      DifferentiableAt ℝ (fun y => A y * dividedEntry f u μ ν v w y) x ∧
      firstNorm (fun y => A y * dividedEntry f u μ ν v w y) x ≤ K * ρ := by
  obtain ⟨C₁,hC₁,C₂,hC₂,hcol⟩ := exists_uniform_actual_column_bounds (E := E) (F := F) B a ha
  let L := C₁*R + (C₂*R+C₁)*R + C₁*R
  let T := L*(2*R) + (2*R+L)*2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨2*R*T + 1, by positivity, ?_⟩
  intro f u Ω hΩ hf hu x hx hfx μ ρ hμ hμ1 hρ hρ1 hsmall hF₂ hF₃ hU₁ hU₂ hU₃
    ν A hν hA hn hν₀ hν₁ hA₀ hA₁ v w hv hw
  have hf₂ := hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hu₂ := hu.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  let Q := actualColumnResponse f u μ ν
  let N := transportedColumn f u μ ν
  obtain ⟨hQd, hQ₀, hQ₁⟩ := hcol f u Ω hΩ hf₂ hu₂ x hx hfx μ hμ hμ1 (hU₁.trans hsmall) ν hν hn
  have hQ : firstNorm Q x ≤ L*ρ := by
    apply (add_le_add hQ₀ hQ₁).trans
    calc
      _ ≤ C₁*ρ*R + ((C₂*ρ*R+C₁*ρ)*R + (C₁*ρ)*R) := by gcongr
      _ = _ := by dsimp [L]; ring
  have hNf : N = ν + μ • Q := transportedColumn_eq f u hμ.ne' ν
  have hNd : DifferentiableAt ℝ N x := by
    rw [hNf]
    exact hν.add (hQd.const_smul μ)
  have hνn : firstNorm ν x ≤ 2*R := by dsimp [firstNorm]; linarith
  have hN : firstNorm N x ≤ 2*R + L := by
    rw [hNf]
    apply (firstNorm_add hν (hQd.const_smul μ)).trans
    rw [firstNorm_smul _ hQd, Real.norm_eq_abs, abs_of_pos hμ]
    apply add_le_add hνn
    calc
      μ * firstNorm Q x ≤ 1 * (L * ρ) := mul_le_mul hμ1 hQ (firstNorm_nonneg Q x) zero_le_one
      _ ≤ L := by simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_left hρ1 hL
  obtain ⟨hFd,hFn⟩ := hessianVector_differentiable_bound f v w x ((hf x hx).contDiffAt (hΩ.mem_nhds hx)) hv hw
  obtain ⟨hUd,hUn⟩ := hessianVector_differentiable_bound u v w x ((hu x hx).contDiffAt (hΩ.mem_nhds hx)) hv hw
  have hFn' : firstNorm (hessianVector f v w) x ≤ 2*R := hFn.trans (by linarith)
  have hUn' : firstNorm (hessianVector u v w) x ≤ 2*ρ := hUn.trans (by linarith)
  let p := fun y => inner ℝ (Q y) (hessianVector f v w y)
  let q := fun y => inner ℝ (N y) (hessianVector u v w y)
  have hp : DifferentiableAt ℝ p x := hQd.inner ℝ hFd
  have hq : DifferentiableAt ℝ q x := hNd.inner ℝ hUd
  have hp₀ : firstNorm p x ≤ (L*ρ)*(2*R) :=
    (firstNorm_inner hQd hFd).trans (mul_le_mul hQ hFn' (firstNorm_nonneg _ _) (mul_nonneg hL hρ))
  have hq₀ : firstNorm q x ≤ (2*R+L)*(2*ρ) :=
    (firstNorm_inner hNd hUd).trans (mul_le_mul hN hUn' (firstNorm_nonneg _ _) (by positivity))
  have he : dividedEntry f u μ ν v w =ᶠ[𝓝 x] p+q :=
    dividedEntry_eventuallyEq f u hμ.ne' ν v w Ω hΩ hf₂ hu₂ x hx
  have hd := he.differentiableAt_iff.mpr (hp.add hq)
  have hs : firstNorm (dividedEntry f u μ ν v w) x ≤ T*ρ := by
    have hid : firstNorm (dividedEntry f u μ ν v w) x = firstNorm (p+q) x := by
      simp only [firstNorm, he.eq_of_nhds, he.fderiv_eq]
    rw [hid]
    apply (firstNorm_add hp hq).trans
    calc
      _ ≤ _ := add_le_add hp₀ hq₀
      _ = _ := by dsimp [T]; ring
  refine ⟨hA.mul hd, (firstNorm_mul hA hd).trans ?_⟩
  have hAn : firstNorm A x ≤ 2*R := (add_le_add hA₀ hA₁).trans_eq (by ring)
  calc
    _ ≤ (2*R)*(T*ρ) := mul_le_mul hAn hs (firstNorm_nonneg _ _) (by positivity)
    _ ≤ _ := by nlinarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem hessianVector_firstJet (f : E → F) (v w x : E) (hf : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ (hessianVector f v w) x ∧
      ∀ d : E, fderiv ℝ (hessianVector f v w) x d = fderiv ℝ (rawHessian f) x d v w := by
  let L : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F := (ContinuousLinearMap.apply ℝ F w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) v)
  have hd : DifferentiableAt ℝ (rawHessian f) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have H := L.hasFDerivAt.comp x hd.hasFDerivAt
  exact ⟨H.differentiableAt, fun d => congrArg (fun T : E →L[ℝ] F => T d) H.fderiv⟩

/-- Spatial differential of an actual weighted column. This includes the
derivative of the multiplier, the response column and the transported column,
as well as the raw third derivatives of both graphs. -/
theorem weighted_entry_fderiv_apply (B a : ℝ) (ha : 0 < a) (f u : E → F) (Ω : Set E)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) (hu : ContDiffOn ℝ 3 u Ω)
    (x : E) (hx : x ∈ Ω) (hfx : fderiv ℝ f x ∈ firstJets B a)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hdu : ‖fderiv ℝ u x‖ ≤ a/6)
    (ν : E → F) (A : E → ℝ) (hν : DifferentiableAt ℝ ν x) (hA : DifferentiableAt ℝ A x)
    (hn : ∀ᶠ y in 𝓝 x, ν y ∈ firstJetNormal (fderiv ℝ f y)) (v w d : E) :
    let Q := actualColumnResponse f u μ ν
    let N := transportedColumn f u μ ν
    fderiv ℝ (fun y => A y * dividedEntry f u μ ν v w y) x d =
      A x * (inner ℝ (Q x) (fderiv ℝ (rawHessian f) x d v w) +
             inner ℝ (fderiv ℝ Q x d) (hessianVector f v w x) +
            (inner ℝ (N x) (fderiv ℝ (rawHessian u) x d v w) +
             inner ℝ (fderiv ℝ N x d) (hessianVector u v w x))) +
      dividedEntry f u μ ν v w x * fderiv ℝ A x d := by
  obtain ⟨_,_,_,_,hcol⟩ := exists_uniform_actual_column_bounds (E := E) (F := F) B a ha
  let Q := actualColumnResponse f u μ ν
  let N := transportedColumn f u μ ν
  have hf₂ := hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hu₂ := hu.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hdQ : DifferentiableAt ℝ Q x := (hcol f u Ω hΩ hf₂ hu₂ x hx hfx μ hμ hμ1 hdu ν hν hn).1
  have hdN : DifferentiableAt ℝ N x := by
    change DifferentiableAt ℝ (transportedColumn f u μ ν) x
    rw [transportedColumn_eq f u hμ.ne' ν]
    exact hν.add (hdQ.const_smul μ)
  obtain ⟨hDf,hJf⟩ := hessianVector_firstJet f v w x ((hf x hx).contDiffAt (hΩ.mem_nhds hx))
  obtain ⟨hDu,hJu⟩ := hessianVector_firstJet u v w x ((hu x hx).contDiffAt (hΩ.mem_nhds hx))
  let p := fun y => inner ℝ (Q y) (hessianVector f v w y)
  let q := fun y => inner ℝ (N y) (hessianVector u v w y)
  have hp : DifferentiableAt ℝ p x := hdQ.inner ℝ hDf
  have hq : DifferentiableAt ℝ q x := hdN.inner ℝ hDu
  have he : dividedEntry f u μ ν v w =ᶠ[𝓝 x] p+q :=
    dividedEntry_eventuallyEq f u hμ.ne' ν v w Ω hΩ hf₂ hu₂ x hx
  rw [fderiv_fun_mul hA (he.differentiableAt_iff.mpr (hp.add hq)), he.fderiv_eq, fderiv_add hp hq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [show fderiv ℝ p x d = _ from fderiv_inner_apply ℝ hdQ hDf d,
    show fderiv ℝ q x d = _ from fderiv_inner_apply ℝ hdN hDu d, hJf, hJu]

omit [FiniteDimensional ℝ E] in
private theorem firstNorm_finite_sum {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (s : Finset ι) (b : ι → E → G) (x : E) (hd : ∀ i ∈ s, DifferentiableAt ℝ (b i) x) :
    firstNorm (fun y => ∑ i ∈ s, b i y) x ≤ ∑ i ∈ s, firstNorm (b i) x := by
  simp only [firstNorm, fderiv_fun_sum hd, Finset.sum_add_distrib]
  exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)

/-- A row of any fixed finite coordinate representation of the left multiplier.
The normal columns and multiplier entries may vary independently on the chart.
The operator radius is uniform over output rows and tangent vectors of norm
at most one, including an empty family of columns. -/
theorem exists_uniform_finite_row_bound {ι : Type*} (s : Finset ι) (B a R : ℝ)
    (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 3 f Ω → ContDiffOn ℝ 3 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ ρ : ℝ, 0 < μ → μ ≤ 1 → 0 ≤ ρ →
      ρ ≤ 1 → ρ ≤ a/6 →
      ‖rawHessian f x‖ ≤ R → ‖fderiv ℝ (rawHessian f) x‖ ≤ R →
      ‖fderiv ℝ u x‖ ≤ ρ → ‖rawHessian u x‖ ≤ ρ → ‖fderiv ℝ (rawHessian u) x‖ ≤ ρ →
      ∀ (ν : ι → E → F) (A : ι → E → ℝ),
      (∀ i ∈ s, DifferentiableAt ℝ (ν i) x ∧ DifferentiableAt ℝ (A i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R ∧ ‖A i x‖ ≤ R ∧ ‖fderiv ℝ (A i) x‖ ≤ R) →
      ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      DifferentiableAt ℝ (fun y => ∑ i ∈ s, A i y * dividedEntry f u μ (ν i) v w y) x ∧
      firstNorm (fun y => ∑ i ∈ s, A i y * dividedEntry f u μ (ν i) v w y) x ≤ K * ρ := by
  obtain ⟨K,hK,hentry⟩ := exists_uniform_weighted_entry_bound (E := E) (F := F) B a R ha hR
  refine ⟨((s.card : ℝ)+1)*K, by positivity, ?_⟩
  intro f u Ω hΩ hf hu x hx hfx μ ρ hμ hμ1 hρ hρ1 hs hF₂ hF₃ hU₁ hU₂ hU₃ ν A hall v w hv hw
  let b := fun i y => A i y * dividedEntry f u μ (ν i) v w y
  have each (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (b i) x ∧ firstNorm (b i) x ≤ K*ρ := by
    obtain ⟨hν,hA,hn,hν₀,hν₁,hA₀,hA₁⟩ := hall i hi
    exact hentry f u Ω hΩ hf hu x hx hfx μ ρ hμ hμ1 hρ hρ1 hs hF₂ hF₃ hU₁ hU₂ hU₃
      (ν i) (A i) hν hA hn hν₀ hν₁ hA₀ hA₁ v w hv hw
  have dh := fun i hi => (each i hi).1
  refine ⟨DifferentiableAt.fun_sum dh, (firstNorm_finite_sum s b x dh).trans ?_⟩
  calc
    _ ≤ ∑ _i ∈ s, K*ρ := Finset.sum_le_sum fun i hi => (each i hi).2
    _ = s.card*(K*ρ) := by simp
    _ ≤ _ := by nlinarith [mul_nonneg hK.le hρ]

end CriticalEmbedding.Installation.ShapeResponse
