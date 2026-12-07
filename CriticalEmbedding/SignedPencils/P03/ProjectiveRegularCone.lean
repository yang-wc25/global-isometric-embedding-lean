import CriticalEmbedding.SignedPencils.P03.ConicRegularLocus

/-! # Regular homogeneous equations from affine projective charts

An affine projective chart is given by a covector and a point on its
one-level set. Project onto the covector kernel, then divide by the radial
coordinate. This extends arbitrary smooth local equations on the affine
chart to homogeneous equations on its full cone, preserving the entire
normal rank.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Topology Filter
open scoped ContDiff

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (l : StrongDual ℝ X) (v : X) (hv : l v = 1)

/-- The component of x in the translation space of the affine slice. -/
def projectiveTangentProjection : X →L[ℝ] l.ker :=
  ((LinearMap.id - l.toLinearMap.smulRight v).codRestrict l.ker (fun x => by
    change l (x - l x • v) = 0
    rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self])).toContinuousLinearMap

/-- Coordinates of the unique representative v+y with l(v+y)=1. -/
def projectiveAffineCoordinates (x : X) : l.ker :=
  (l x)⁻¹ • projectiveTangentProjection l v hv x

theorem projectiveAffineCoordinates_section (y : l.ker) :
    projectiveAffineCoordinates l v hv (v+(y:X)) = y := by
  have hl : l (v+(y:X)) = 1 := by rw [map_add,hv,show l (y:X)=0 from y.property,add_zero]
  apply Subtype.ext
  change (l (v+(y:X)))⁻¹ • (v+(y:X)-l (v+(y:X)) • v) = (y:X)
  rw [hl,inv_one,one_smul,one_smul]
  abel

theorem projectiveAffineCoordinates_ray (c : ℝ) (hc : c ≠ 0) (x : X) :
    projectiveAffineCoordinates l v hv (c • x) = projectiveAffineCoordinates l v hv x := by
  simp only [projectiveAffineCoordinates,map_smul,smul_eq_mul,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hc,mul_one]

theorem projectiveAffineCoordinates_reconstruct {x : X} (hx : l x ≠ 0) :
    l x • (v+(projectiveAffineCoordinates l v hv x : X)) = x := by
  change l x • (v+(l x)⁻¹ • (x-l x • v)) = x
  rw [smul_add,smul_smul,mul_inv_cancel₀ hx,one_smul]
  abel

private theorem projective_radial_domain_open : IsOpen {x : X | l x ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage l.continuous

theorem projectiveAffineCoordinates_smooth :
    ContDiffOn ℝ ∞ (projectiveAffineCoordinates l v hv) {x | l x ≠ 0} :=
  (l.contDiff.contDiffOn.inv (fun _ hx => hx)).smul (projectiveTangentProjection l v hv).contDiff.contDiffOn

/-- A scaled affine section through x is a smooth local right inverse.
This gives submersivity on the complete cone, including negative scales. -/
theorem projectiveAffineCoordinates_submersive {x : X} (hx : l x ≠ 0) :
    Function.Surjective (fderiv ℝ (projectiveAffineCoordinates l v hv) x) := by
  let R := projectiveAffineCoordinates l v hv
  let σ (u : l.ker) := l x • (v+(u:X))
  have hσ : ContDiff ℝ ∞ σ := (contDiff_const.add l.ker.subtypeL.contDiff).const_smul (l x)
  have hcenter : σ (R x) = x := projectiveAffineCoordinates_reconstruct l v hv hx
  have he : R ∘ σ = id := funext fun y =>
    (projectiveAffineCoordinates_ray l v hv (l x) hx (v+(y:X))).trans
      (projectiveAffineCoordinates_section l v hv y)
  have hR : DifferentiableAt ℝ R (σ (R x)) := by
    rw [hcenter]
    exact ((projectiveAffineCoordinates_smooth l v hv).contDiffAt
      ((projective_radial_domain_open l).mem_nhds hx)).differentiableAt (by simp)
  have hd := (hR.hasFDerivAt.comp (R x) ((hσ.differentiable (by simp)) (R x)).hasFDerivAt).fderiv
  rw [he,fderiv_id,hcenter] at hd
  intro z
  exact ⟨fderiv ℝ σ (R x) z,(DFunLike.congr_fun hd z).symm⟩

def projectiveRegularConeDomain (O : Set l.ker) : Set X :=
  {x | l x ≠ 0 ∧ projectiveAffineCoordinates l v hv x ∈ O}

def projectiveRegularConeEquation (f : l.ker → Z) : X → Z :=
  f ∘ projectiveAffineCoordinates l v hv

theorem projectiveRegularConeDomain_open (O : Set l.ker) (hO : IsOpen O) :
    IsOpen (projectiveRegularConeDomain l v hv O) := by
  let R := projectiveAffineCoordinates l v hv
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hn,hx⟩
  have hU := (projective_radial_domain_open l).mem_nhds hn
  have hc : ContinuousAt R x :=
    ((projectiveAffineCoordinates_smooth l v hv).contDiffAt hU).continuousAt
  exact inter_mem hU (hc.preimage_mem_nhds (hO.mem_nhds hx))

theorem projectiveRegularConeDomain_ray (O : Set l.ker) (c : ℝ) (hc : c ≠ 0) (x : X) :
    c • x ∈ projectiveRegularConeDomain l v hv O ↔ x ∈ projectiveRegularConeDomain l v hv O := by
  change (l (c • x) ≠ 0 ∧ projectiveAffineCoordinates l v hv (c • x) ∈ O) ↔
    (l x ≠ 0 ∧ projectiveAffineCoordinates l v hv x ∈ O)
  rw [map_smul,smul_eq_mul,projectiveAffineCoordinates_ray l v hv c hc x]
  constructor
  · rintro ⟨hne,ho⟩
    exact ⟨(mul_ne_zero_iff.mp hne).2,ho⟩
  · rintro ⟨hne,ho⟩
    exact ⟨mul_ne_zero hc hne,ho⟩

theorem projectiveRegularConeEquation_ray (f : l.ker → Z) (c : ℝ) (hc : c ≠ 0) (x : X) :
    projectiveRegularConeEquation l v hv f (c • x) = projectiveRegularConeEquation l v hv f x := by
  exact congrArg f (projectiveAffineCoordinates_ray l v hv c hc x)

theorem projectiveRegularConeEquation_smooth (O : Set l.ker) (f : l.ker → Z) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (projectiveRegularConeEquation l v hv f) (projectiveRegularConeDomain l v hv O) :=
  hf.comp ((projectiveAffineCoordinates_smooth l v hv).mono (fun _ h => h.1)) (fun _ h => h.2)

/-- All linearized equations of the projective stratum survive on the
cone. Conversely, every normal direction supplied there already comes from
the underlying affine stratum. -/
theorem projectiveRegularConeEquation_submersive_iff (O : Set l.ker) (hO : IsOpen O)
    (f : l.ker → Z) (hf : ContDiffOn ℝ ∞ f O) {x : X} (hx : x ∈ projectiveRegularConeDomain l v hv O) :
    Function.Surjective (fderiv ℝ (projectiveRegularConeEquation l v hv f) x) ↔
      Function.Surjective (fderiv ℝ f (projectiveAffineCoordinates l v hv x)) := by
  let R := projectiveAffineCoordinates l v hv
  have hr : DifferentiableAt ℝ R x := ((projectiveAffineCoordinates_smooth l v hv).contDiffAt
    ((projective_radial_domain_open l).mem_nhds hx.1)).differentiableAt (by simp)
  have hfx := (hf.contDiffAt (hO.mem_nhds hx.2)).differentiableAt (by simp)
  change Function.Surjective (fderiv ℝ (f ∘ R) x) ↔ _
  rw [fderiv_comp x hfx hr]
  exact ⟨fun h => Function.Surjective.of_comp h,fun h => h.comp (projectiveAffineCoordinates_submersive l v hv hx.1)⟩

/-- A projective zero chart covers the whole line of each of its
representatives and no additional directions. -/
theorem projectiveRegularCone_zero_iff (O : Set l.ker) (f : l.ker → Z) (x : X) :
    (x ∈ projectiveRegularConeDomain l v hv O ∧ projectiveRegularConeEquation l v hv f x = 0) ↔
      ∃ y ∈ O, f y = 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ x = c • (v+(y:X)) := by
  constructor
  · rintro ⟨⟨hx,hO⟩,hf⟩
    exact ⟨projectiveAffineCoordinates l v hv x,hO,hf,l x,hx,
      (projectiveAffineCoordinates_reconstruct l v hv hx).symm⟩
  · rintro ⟨y,hy,hf,c,hc,rfl⟩
    have hn : l (v+(y:X)) = 1 := by rw [map_add,hv,show l (y:X)=0 from y.property,add_zero]
    have hcoord := (projectiveAffineCoordinates_ray l v hv c hc (v+(y:X))).trans
      (projectiveAffineCoordinates_section l v hv y)
    exact ⟨⟨by rw [map_smul,hn,smul_eq_mul,mul_one]; exact hc,hcoord.symm ▸ hy⟩,
      (congrArg f hcoord).trans hf⟩

end CriticalEmbedding.SignedPencils.P03
