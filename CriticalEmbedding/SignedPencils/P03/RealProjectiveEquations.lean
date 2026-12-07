import CriticalEmbedding.SignedPencils.P03.ProjectiveRegularCone
import GlobalEmbedding.Paper.RegularLevelLocalGraph
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Real forms of regular projective equations

On the real locus of a holomorphic equation defined over the reals, its
real derivative is the restriction of the complex derivative. Surjectivity
over the complex coefficients therefore gives the same normal codimension
over the real coefficients. All statements concern the fixed regular
affine chart on which those equations are given.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology
open GlobalEmbedding.Paper
open scoped ContDiff ComplexConjugate

def projectiveRealInclusion (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.piMap (fun _ => Complex.ofRealCLM)

def projectiveRealPart (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.piMap (fun _ => Complex.reCLM)

def projectiveRealEquation {n c : ℕ} (f : (Fin n → ℂ) → (Fin c → ℂ)) :
    (Fin n → ℝ) → (Fin c → ℝ) := projectiveRealPart c ∘ f ∘ projectiveRealInclusion n

private theorem real_inclusion_real_part {c : ℕ} {z : Fin c → ℂ} (h : ∀ j, (z j).im = 0) :
    projectiveRealInclusion c (projectiveRealPart c z) = z := by
  funext j
  apply Complex.ext
  · rfl
  · change (0 : ℝ) = (z j).im
    exact (h j).symm

/-- The full real Jacobian has exactly the real form of the complex
Jacobian. This uses preservation of real points only along the real
source neighborhood. -/
theorem realProjectiveEquation_jacobian {n c : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (f : (Fin n → ℂ) → (Fin c → ℂ)) (hreal : ∀ y ∈ U, ∀ j, (f (projectiveRealInclusion n y) j).im = 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (L : (Fin n → ℂ) →L[ℂ] (Fin c → ℂ))
    (hf : HasFDerivAt f L (projectiveRealInclusion n x)) :
    let g := projectiveRealEquation f
    (HasFDerivAt g ((projectiveRealPart c).comp ((L.restrictScalars ℝ).comp (projectiveRealInclusion n))) x) ∧
      ∀ v, L (projectiveRealInclusion n v) = projectiveRealInclusion c (fderiv ℝ g x v) := by
  let R := projectiveRealInclusion n
  let i := projectiveRealInclusion c
  let g := projectiveRealEquation f
  have h₁ := (hf.restrictScalars ℝ).comp x R.hasFDerivAt
  have hg := (projectiveRealPart c).hasFDerivAt.comp x h₁
  have hg' : HasFDerivAt g (fderiv ℝ g x) x := hg.differentiableAt.hasFDerivAt
  have he : f ∘ R =ᶠ[𝓝 x] i ∘ g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (real_inclusion_real_part (hreal y hy)).symm
  have h := h₁.unique ((i.hasFDerivAt.comp x hg').congr_of_eventuallyEq he)
  exact ⟨hg,fun v => DFunLike.congr_fun h v⟩

/-- A real tangent preimage is obtained by taking the real part of a
complex preimage. The imaginary contribution has zero real part. -/
theorem realProjectiveEquation_surjective {n c : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (f : (Fin n → ℂ) → (Fin c → ℂ)) (hreal : ∀ y ∈ U, ∀ j, (f (projectiveRealInclusion n y) j).im = 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (L : (Fin n → ℂ) →L[ℂ] (Fin c → ℂ))
    (hf : HasFDerivAt f L (projectiveRealInclusion n x)) (hL : Function.Surjective L) :
    Function.Surjective (fderiv ℝ (projectiveRealEquation f) x) := by
  let R := projectiveRealInclusion n
  let i := projectiveRealInclusion c
  let D := fderiv ℝ (projectiveRealEquation f) x
  have hr (v) : L (R v) = i (D v) := (realProjectiveEquation_jacobian U hU f hreal hx L hf).2 v
  intro u
  obtain ⟨z,hz⟩ := hL (i u)
  let a := fun j => (z j).re
  let b := fun j => (z j).im
  have he : R a + Complex.I • R b = z := by
    funext j
    change ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j
    rw [mul_comm,Complex.re_add_im]
  have hread : i (D a) + Complex.I • i (D b) = i u := by
    rw [← hr,← hr,← map_smul,← map_add,he,hz]
  refine ⟨a,funext fun j => ?_⟩
  have h := congrArg (fun v : Fin c → ℂ => (v j).re) hread
  change (((D a j : ℝ) : ℂ) + Complex.I * ((D b j : ℝ) : ℂ)).re = u j at h
  simpa using h

/-- Smooth real points of a real-defined complex zero chart have an
actual real parametrization of dimension n-c near each regular zero. -/
theorem realProjectiveEquation_local_stratum {n c : ℕ} (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (f : (Fin n → ℂ) → (Fin c → ℂ)) (hf : ContDiffOn ℂ ∞ f U)
    (hreal : ∀ y, projectiveRealInclusion n y ∈ U → ∀ j, (f (projectiveRealInclusion n y) j).im = 0)
    {x : Fin n → ℝ} (hx : projectiveRealInclusion n x ∈ U)
    (hz : f (projectiveRealInclusion n x) = 0)
    (hL : Function.Surjective (fderiv ℂ f (projectiveRealInclusion n x))) :
    c ≤ n ∧ ∃ (V : Set (Fin n → ℝ)) (A : Set (Fin (n-c) → ℝ)) (γ : (Fin (n-c) → ℝ) → (Fin n → ℝ)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ projectiveRealInclusion n ⁻¹' U ∧ IsOpen A ∧ 0 ∈ A ∧ ContDiffOn ℝ ∞ γ A ∧
        γ '' A = V ∩ {y | f (projectiveRealInclusion n y) = 0} := by
  let R := projectiveRealInclusion n
  let U' := R ⁻¹' U
  let g := projectiveRealEquation f
  have hU' : IsOpen U' := hU.preimage R.continuous
  have hg : ContDiffOn ℝ ∞ g U' := (projectiveRealPart c).contDiff.comp_contDiffOn
    ((hf.restrict_scalars ℝ).comp R.contDiff.contDiffOn (fun _ hy => hy))
  have hder := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hs := realProjectiveEquation_surjective U' hU' f hreal hx _ hder hL
  have hzero : g x = 0 := by change projectiveRealPart c (f (R x)) = 0; rw [hz,map_zero]
  have hrank : finrank ℝ (fderiv ℝ g x).range = c := by
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_fin_fun]
  obtain ⟨hc,V,A,γ,hV,hxV,hVU,hA,hA0,hγ,him⟩ := regular_level_local_graph_euclidean hU' hg hx hzero hrank
  refine ⟨hc,V,A,γ,hV,hxV,hVU,hA,hA0,hγ,him.trans ?_⟩
  ext y
  constructor
  · rintro ⟨hy,hgy⟩
    have he := real_inclusion_real_part (hreal y (hVU hy))
    have h : g y = 0 := hgy
    change projectiveRealInclusion c (g y) = f (R y) at he
    rw [h,map_zero] at he
    exact ⟨hy,he.symm⟩
  · rintro ⟨hy,hfy⟩
    refine ⟨hy,show g y = 0 from ?_⟩
    change projectiveRealPart c (f (R y)) = 0
    rw [show f (R y) = 0 from hfy,map_zero]



/-- The actual complex extension of real polynomial entries. -/
def projectivePolynomialComplexEvaluation {n c : ℕ} (p : Fin c → MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℂ) : Fin c → ℂ := fun i => MvPolynomial.eval₂Hom Complex.ofRealHom z (p i)

theorem projectivePolynomialComplexEvaluation_real {n c : ℕ} (p : Fin c → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    projectivePolynomialComplexEvaluation p (projectiveRealInclusion n x) =
      projectiveRealInclusion c (fun i => MvPolynomial.eval x (p i)) := by
  funext i
  change MvPolynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom ∘ x) (p i) =
    Complex.ofRealHom (MvPolynomial.eval x (p i))
  rw [MvPolynomial.eval₂_comp]

theorem projectivePolynomialComplexEvaluation_smooth {n c : ℕ} (p : Fin c → MvPolynomial (Fin n) ℝ) :
    ContDiff ℂ ∞ (projectivePolynomialComplexEvaluation p) := by
  have hpoly (q : MvPolynomial (Fin n) ℝ) :
      ContDiff ℂ ∞ (fun z : Fin n → ℂ => MvPolynomial.eval₂Hom Complex.ofRealHom z q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval₂Hom_C] using
        (contDiff_const : ContDiff ℂ ∞ (fun _ : Fin n → ℂ => Complex.ofRealHom a))
    | add q₁ q₂ h₁ h₂ => simpa only [map_add] using h₁.add h₂
    | mul_X q i h =>
      have hi : ContDiff ℂ ∞ (fun z : Fin n → ℂ => z i) :=
        (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).contDiff
      simpa only [map_mul,MvPolynomial.eval₂Hom_X'] using (h.mul hi)
  exact contDiff_pi.mpr fun i => hpoly (p i)

/-- At an actual regular complex zero of a specified real polynomial
system the local real zero set has real dimension n-c. No regularity or
Jacobian rank on the real locus is assumed. -/
theorem realPolynomial_regular_zero_chart {n c : ℕ} (p : Fin c → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, MvPolynomial.eval x (p i) = 0)
    (hL : Function.Surjective (fderiv ℂ (projectivePolynomialComplexEvaluation p) (projectiveRealInclusion n x))) :
    c ≤ n ∧ ∃ (V : Set (Fin n → ℝ)) (A : Set (Fin (n-c) → ℝ)) (γ : (Fin (n-c) → ℝ) → (Fin n → ℝ)),
      IsOpen V ∧ x ∈ V ∧ IsOpen A ∧ 0 ∈ A ∧ ContDiffOn ℝ ∞ γ A ∧
        γ '' A = V ∩ {y | ∀ i, MvPolynomial.eval y (p i) = 0} := by
  let f := projectivePolynomialComplexEvaluation p
  have hz : f (projectiveRealInclusion n x) = 0 := by
    rw [show f (projectiveRealInclusion n x) =
      projectiveRealInclusion c (fun i => MvPolynomial.eval x (p i)) from projectivePolynomialComplexEvaluation_real p x]
    rw [show (fun i => MvPolynomial.eval x (p i)) = 0 from funext hx,map_zero]
  have hreal (y : Fin n → ℝ) (_ : projectiveRealInclusion n y ∈ (univ : Set (Fin n → ℂ))) (j : Fin c) :
      (f (projectiveRealInclusion n y) j).im = 0 := by
    rw [show f (projectiveRealInclusion n y) = _ from projectivePolynomialComplexEvaluation_real p y]
    rfl
  obtain ⟨hc,V,A,γ,hV,hxV,_,hA,hA0,hγ,him⟩ := realProjectiveEquation_local_stratum univ isOpen_univ f
    (projectivePolynomialComplexEvaluation_smooth p).contDiffOn hreal (mem_univ _) hz hL
  refine ⟨hc,V,A,γ,hV,hxV,hA,hA0,hγ,him.trans ?_⟩
  ext y
  constructor
  · rintro ⟨hy,hfy⟩
    refine ⟨hy,fun i => ?_⟩
    have he := congrFun ((projectivePolynomialComplexEvaluation_real p y).symm.trans hfy) i
    exact congrArg Complex.re he
  · rintro ⟨hy,hpy⟩
    refine ⟨hy,?_⟩
    change f (projectiveRealInclusion n y) = 0
    rw [show f (projectiveRealInclusion n y) = _ from projectivePolynomialComplexEvaluation_real p y]
    rw [show (fun i => MvPolynomial.eval y (p i)) = 0 from funext hpy,map_zero]

end CriticalEmbedding.SignedPencils.P03
