import CriticalEmbedding.SignedPencils.P03.AnalyticSingularCharts
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Dimension of the real locus of a complex polynomial projection

A nonempty real immersed chart has a linear reading with open image.
Every complex polynomial relation among these readings would vanish on a
real open set. Their classes in the complex coordinate algebra are
therefore algebraically independent. Pulling back the source ideal along
a polynomial map gives a closed cover of the actual projected points;
its coordinate algebra injects into the source coordinate algebra.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology MvPolynomial
open scoped ContDiff

abbrev ComplexChartPolynomial (n : ℕ) := MvPolynomial (Fin n) ℂ

def realChartInclusion {n : ℕ} (x : RealChartSpace n) : Fin n → ℂ := fun i => Complex.ofRealHom (x i)

def realLocusOfComplexIdeal {n : ℕ} (I : Ideal (ComplexChartPolynomial n)) : Set (RealChartSpace n) :=
  {x | I ≤ RingHom.ker (MvPolynomial.eval (realChartInclusion x))}

private theorem eval_complex_on_real_analytic {n : ℕ} (p : ComplexChartPolynomial n)
    (x : RealChartSpace n) : AnalyticAt ℝ (fun y => eval (realChartInclusion y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (analyticAt_const (𝕜 := ℝ) (x := x) (v := a))
  | add p q hp hq =>
    have he : (fun y : RealChartSpace n => eval (realChartInclusion y) (p+q)) =
        (fun y => eval (realChartInclusion y) p)+(fun y => eval (realChartInclusion y) q) := by
      funext y
      exact map_add _ _ _
    rw [he]
    exact hp.add hq
  | mul_X p i hp =>
    let L : RealChartSpace n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hi : AnalyticAt ℝ (fun z : RealChartSpace n => realChartInclusion z i) x := by
      exact (Complex.ofRealCLM.analyticAt (L x)).comp (L.analyticAt x)
    have he : (fun y : RealChartSpace n => eval (realChartInclusion y) (p*X i)) =
        (fun y => eval (realChartInclusion y) p)*(fun y => realChartInclusion y i) := by
      funext y
      change eval (realChartInclusion y) (p*X i) =
        eval (realChartInclusion y) p * realChartInclusion y i
      rw [map_mul,eval_X]
    rw [he]
    exact hp.mul hi

/-- Hilbert's basis theorem reduces the entire ideal, including ideals
defined by elimination, to finitely many real analytic equations. -/
theorem realLocusOfComplexIdeal_countable_branches {n : ℕ} (I : Ideal (ComplexChartPolynomial n)) :
    ∃ (K : Type) (_ : Countable K) (b : K → RealAnalyticBranch n),
      realLocusOfComplexIdeal I = ⋃ i, (b i).image := by
  classical
  obtain ⟨P,hP⟩ := I.fg_of_isNoetherianRing
  let f := fun (p : P) (x : RealChartSpace n) => eval (realChartInclusion x) p.val
  let q := fun (p : P) (x : RealChartSpace n) => (f p x).re^2 + (f p x).im^2
  have hq (p : P) : AnalyticOnNhd ℝ (q p) univ := by
    intro x _
    have ha := eval_complex_on_real_analytic p.val x
    exact (((Complex.reCLM.analyticAt _).comp ha).pow 2).add (((Complex.imCLM.analyticAt _).comp ha).pow 2)
  obtain ⟨K,hK,b,hb⟩ := realAnalytic_system_countable_branches univ isOpen_univ q hq
  refine ⟨K,hK,b,?_⟩
  rw [← hb,univ_inter]
  ext x
  constructor
  · intro hx p
    have hmem : p.val ∈ I := hP ▸ Ideal.subset_span p.property
    have hval : f p x = 0 := hx hmem
    simp [q,hval]
  · intro hx
    change I ≤ RingHom.ker (eval (realChartInclusion x))
    rw [← hP,Ideal.span_le]
    intro p hp
    let a : P := ⟨p,hp⟩
    have he : (f a x).re^2 + (f a x).im^2 = 0 := hx a
    change f a x = 0
    apply Complex.ext
    · change (f a x).re = 0
      nlinarith [sq_nonneg (f a x).im,sq_nonneg (f a x).re]
    · change (f a x).im = 0
      nlinarith [sq_nonneg (f a x).im,sq_nonneg (f a x).re]

private def complexChartLinearReading {n d : ℕ} (L : RealChartSpace n →L[ℝ] RealChartSpace d)
    (j : Fin d) : ComplexChartPolynomial n :=
  ∑ i, X i * C (Complex.ofRealHom (L (Pi.basisFun ℝ (Fin n) i) j))

private theorem complexChartLinearReading_eval {n d : ℕ} (L : RealChartSpace n →L[ℝ] RealChartSpace d)
    (x : RealChartSpace n) (j : Fin d) :
    eval (realChartInclusion x) (complexChartLinearReading L j) = realChartInclusion (L x) j := by
  have he := congrArg (fun v => L v j) ((Pi.basisFun ℝ (Fin n)).sum_repr x)
  have hr : (∑ i, x i * L (Pi.basisFun ℝ (Fin n) i) j) = L x j := by
    simpa only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.basisFun_repr] using he
  have hc := congrArg Complex.ofRealHom hr
  simpa only [complexChartLinearReading,map_sum,map_mul,eval_X,eval_C,realChartInclusion] using hc

/-- An actual nonempty real immersed branch forces as many algebraically
independent complex linear functions in the coordinate ring as its real
dimension. -/
theorem realAnalyticBranch_dim_le_complex_trdeg {n : ℕ} (I : Ideal (ComplexChartPolynomial n))
    (b : RealAnalyticBranch n) (hne : b.domain.Nonempty) (hb : b.image ⊆ realLocusOfComplexIdeal I) :
    (b.dim : Cardinal) ≤ Algebra.trdeg ℂ (ComplexChartPolynomial n ⧸ I) := by
  classical
  obtain ⟨z,hz⟩ := hne
  let D := fderiv ℝ b.map z
  obtain ⟨L₀,hL⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (b.immersive z hz))
  let L := L₀.toContinuousLinearMap
  let g := L ∘ b.map
  have hder := L.hasFDerivAt.comp z (b.analytic z hz).differentiableAt.hasFDerivAt
  have hsur : Function.Surjective (fderiv ℝ g z) := by
    rw [hder.fderiv]
    intro y
    exact ⟨y,DFunLike.congr_fun hL y⟩
  have hsm : ContDiffAt ℝ ∞ g z := L.contDiff.contDiffAt.comp z (b.analytic z hz).contDiffAt
  have hmap := (hsm.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsur)
  have hnb : g '' b.domain ∈ 𝓝 (g z) := hmap ▸ (image_mem_map (b.isOpen_domain.mem_nhds hz))
  obtain ⟨O,hsub,hO,hzO⟩ := mem_nhds_iff.mp hnb
  let p := complexChartLinearReading L
  let π := Ideal.Quotient.mkₐ ℂ I
  have hind : AlgebraicIndependent ℂ (fun j => π (p j)) := by
    apply algebraicIndependent_iff.mpr
    intro F hF
    by_contra hneF
    obtain ⟨y,hy,hnon⟩ := exists_nonzero_polynomial_on_real_open (Pi.basisFun ℝ (Fin b.dim))
      Complex.ofRealHom Complex.ofReal_injective O hO ⟨g z,hzO⟩ F hneF
    obtain ⟨w,hw,he⟩ := hsub hy
    have hπ : π (aeval p F) = 0 := (comp_aeval_apply p π F).trans hF
    have hI : aeval p F ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hπ
    have hzero : eval (realChartInclusion (b.map w)) (aeval p F) = 0 :=
      hb (mem_image_of_mem b.map hw) hI
    have hev := comp_aeval_apply p (aeval (R := ℂ) (realChartInclusion (b.map w))) F
    change eval (realChartInclusion (b.map w)) (aeval p F) =
      eval (fun j => eval (realChartInclusion (b.map w)) (p j)) F at hev
    have hcoords : (fun j => eval (realChartInclusion (b.map w)) (p j)) = realChartInclusion y := by
      funext j
      exact (complexChartLinearReading_eval L (b.map w) j).trans (congrArg (fun a => realChartInclusion a j) he)
    rw [hcoords] at hev
    apply hnon
    change eval (fun i => Complex.ofRealHom (y i)) F = 0
    exact hev.symm.trans hzero
  simpa using hind.cardinalMk_le_trdeg

/-- For a polynomial projection of a complex source variety, even when
the only witness over a real target point is complex, the real
elimination locus has a countable cover by nonempty analytic immersions.
Every chart dimension is bounded by the source coordinate algebra. -/
theorem complexPolynomialProjection_real_branches {m n : ℕ}
    (J : Ideal (ComplexChartPolynomial m)) (f : Fin n → ComplexChartPolynomial m) :
    let I := J.comap (aeval f : ComplexChartPolynomial n →ₐ[ℂ] ComplexChartPolynomial m)
    ∃ (K : Type) (_ : Countable K) (b : K → RealAnalyticBranch n),
      realLocusOfComplexIdeal I = (⋃ i, (b i).image) ∧
      (∀ i, (b i).domain.Nonempty ∧ ((b i).dim : Cardinal) ≤ Algebra.trdeg ℂ (ComplexChartPolynomial m ⧸ J)) ∧
      ∀ (x : RealChartSpace n) (y : Fin m → ℂ), J ≤ RingHom.ker (eval y) →
        (∀ i, eval y (f i) = realChartInclusion x i) → ∃ i, x ∈ (b i).image := by
  classical
  let F := (aeval f : ComplexChartPolynomial n →ₐ[ℂ] ComplexChartPolynomial m)
  let I := J.comap F
  obtain ⟨K,hK,b,hb⟩ := realLocusOfComplexIdeal_countable_branches I
  letI : Countable K := hK
  let A := {i : K // (b i).domain.Nonempty}
  have heq : realLocusOfComplexIdeal I = ⋃ i : A, (b i.val).image := by
    ext x
    rw [hb]
    constructor
    · intro h
      obtain ⟨i,z,hz,he⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨i,z,hz⟩,z,hz,he⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i.val,hi⟩
  have hdim := _root_.trdeg_le_of_injective (Ideal.quotientMapₐ J F (I := I) le_rfl)
    (Ideal.quotientMap_injective (I := J) (f := F.toRingHom))
  refine ⟨A,inferInstance,fun i => b i.val,heq,?_,?_⟩
  · intro i
    have hsub : (b i.val).image ⊆ realLocusOfComplexIdeal I := fun x hx => heq.symm ▸ mem_iUnion.mpr ⟨i,hx⟩
    exact ⟨i.property,(realAnalyticBranch_dim_le_complex_trdeg I (b i.val) i.property hsub).trans hdim⟩
  · intro x y hy he
    apply mem_iUnion.mp
    rw [← heq]
    intro p hp
    have hzero : eval y (F p) = 0 := hy hp
    have hev := comp_aeval_apply f (aeval (R := ℂ) y) p
    change eval y (F p) = eval (fun j => eval y (f j)) p at hev
    rw [funext he] at hev
    exact hev.symm.trans hzero

end CriticalEmbedding.SignedPencils.P03
