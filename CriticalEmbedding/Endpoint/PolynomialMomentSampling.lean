import CriticalEmbedding.Endpoint.FixedMomentSampling
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Actual polynomial moments of the original angular source

The moment rows are evaluations of distinct nonconstant monomials. A
box in the range of the original source proves their affine independence
by polynomial extensionality. No finite positive rule is an input to
this proof. In particular it also applies when the list of moments is
empty, as happens at precision zero or in zero source dimension.

The finite list below includes every monomial whose exponent in each
coordinate is at most the prescribed precision. Its size, the number of
positive strata, and the original moment integral are fixed before the
spectral tests. Polynomial exactness and the Banach row error estimate
always compare with that same original probability law.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators Topology RealInnerProductSpace Classical

namespace CriticalEmbedding.Endpoint

section Monomials

variable {σ ι Θ : Type*} [Fintype ι]

/-- A literal unit-coefficient monomial, evaluated in the source
coordinates rather than in any selected-node measure. -/
def angularMonomial (a : σ →₀ ℕ) (x : σ → ℝ) : ℝ :=
  MvPolynomial.eval x (MvPolynomial.monomial a 1)

theorem angularMonomial_zero (x : σ → ℝ) : angularMonomial 0 x = 1 := by
  simp [angularMonomial,MvPolynomial.eval_monomial]

theorem angularMonomial_continuous (a : σ →₀ ℕ) : Continuous (angularMonomial a) :=
  MvPolynomial.continuous_eval _

def polynomialMoments (a : ι → σ →₀ ℕ) (coordinates : Θ → σ → ℝ) :
    Θ → EuclideanSpace ℝ ι :=
  fun θ => (EuclideanSpace.equiv ι ℝ).symm (fun i => angularMonomial (a i) (coordinates θ))

theorem polynomialMoments_apply (a : ι → σ →₀ ℕ) (coordinates : Θ → σ → ℝ)
    (θ : Θ) (i : ι) : polynomialMoments a coordinates θ i = angularMonomial (a i) (coordinates θ) := rfl

theorem polynomialMoments_continuous [TopologicalSpace Θ]
    (a : ι → σ →₀ ℕ) (coordinates : Θ → σ → ℝ) (hc : Continuous coordinates) :
    Continuous (polynomialMoments a coordinates) :=
  (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
    (continuous_pi fun i => (angularMonomial_continuous (a i)).comp hc)

/-- The scalar polynomial whose coefficients are an actual Euclidean
moment-space vector. -/
def momentReadingPolynomial (a : ι → σ →₀ ℕ) (u : EuclideanSpace ℝ ι) : MvPolynomial σ ℝ :=
  ∑ i, MvPolynomial.monomial (a i) (u i)

theorem momentReadingPolynomial_eval (a : ι → σ →₀ ℕ) (u : EuclideanSpace ℝ ι)
    (coordinates : Θ → σ → ℝ) (θ : Θ) :
    MvPolynomial.eval (coordinates θ) (momentReadingPolynomial a u) =
      inner ℝ (polynomialMoments a coordinates θ) u := by
  simp [momentReadingPolynomial,MvPolynomial.eval_sum,MvPolynomial.eval_monomial,
    polynomialMoments,angularMonomial,PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem momentReadingPolynomial_coeff (a : ι → σ →₀ ℕ) (injective : Function.Injective a)
    (u : EuclideanSpace ℝ ι) (i : ι) :
    (momentReadingPolynomial a u).coeff (a i) = u i := by
  classical
  simp only [momentReadingPolynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    injective.eq_iff]
  simp

/-- A box with infinite coordinate sides detects the actual polynomial
coefficients. The full source may have arbitrary additional parameters;
only its coordinate range is used here. -/
theorem polynomialMoments_faithful (a : ι → σ →₀ ℕ) (injective : Function.Injective a)
    (nonconstant : ∀ i, a i ≠ 0) (coordinates : Θ → σ → ℝ)
    (side : σ → Set ℝ) (infinite : ∀ j, (side j).Infinite)
    (contains : Set.pi Set.univ side ⊆ Set.range coordinates) :
    AffineMomentFaithful (polynomialMoments a coordinates) := by
  intro u c constant
  have identity : momentReadingPolynomial a u = MvPolynomial.C c := by
    apply MvPolynomial.funext_set side infinite
    intro x hx
    obtain ⟨θ,rfl⟩ := contains hx
    rw [momentReadingPolynomial_eval,MvPolynomial.eval_C]
    exact constant θ
  ext i
  have hi := congrArg (fun p : MvPolynomial σ ℝ => p.coeff (a i)) identity
  rw [momentReadingPolynomial_coeff a injective u i,
    MvPolynomial.coeff_C_of_ne_zero (nonconstant i)] at hi
  exact hi

/-- A genuine open coordinate box is enough; there is no assumption
about already selected cubature representatives. -/
theorem polynomialMoments_faithful_openBox (a : ι → σ →₀ ℕ)
    (injective : Function.Injective a) (nonconstant : ∀ i, a i ≠ 0)
    (coordinates : Θ → σ → ℝ) (lo hi : σ → ℝ) (width : ∀ j, lo j < hi j)
    (contains : Set.pi Set.univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coordinates) :
    AffineMomentFaithful (polynomialMoments a coordinates) :=
  polynomialMoments_faithful a injective nonconstant coordinates _
    (fun j => Set.Ioo_infinite (width j)) contains

end Monomials

section CompactSource

variable {σ ι Θ : Type*} [Fintype ι] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ]

/-- Compactness pays the integrability of these actual moment rows. No
moment bound or integrability certificate is required from a finite rule. -/
theorem polynomialMoments_integrable (μ : Measure Θ) [IsFiniteMeasure μ]
    (a : ι → σ →₀ ℕ) (coordinates : Θ → σ → ℝ) (hc : Continuous coordinates) :
    Integrable (polynomialMoments a coordinates) μ := by
  have h := polynomialMoments_continuous a coordinates hc
  obtain ⟨C,bound⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact (integrable_const C).mono' h.aestronglyMeasurable_of_compactSpace
    (ae_of_all _ fun θ => bound θ (mem_univ θ))

end CompactSource

section PolynomialRows

variable {σ ι Θ B : Type*} [Fintype ι]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A real linear reading of the finite actual monomial vector, with
values in the same Banach observation space as the physical derivative. -/
def polynomialRowLinear (coefficient : ι → B) : EuclideanSpace ℝ ι →L[ℝ] B :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ∑ i, v i • coefficient i
    map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [mul_smul,Finset.smul_sum] }

theorem polynomialRowLinear_apply (coefficient : ι → B) (v : EuclideanSpace ℝ ι) :
    polynomialRowLinear coefficient v = ∑ i, v i • coefficient i := rfl

def polynomialRow (a : ι → σ →₀ ℕ) (coefficient : ι → B) (constant : B)
    (coordinates : Θ → σ → ℝ) (θ : Θ) : B :=
  constant + ∑ i, angularMonomial (a i) (coordinates θ) • coefficient i

theorem polynomialRow_affine (a : ι → σ →₀ ℕ) (coefficient : ι → B) (constant : B)
    (coordinates : Θ → σ → ℝ) (θ : Θ) :
    polynomialRow a coefficient constant coordinates θ =
      constant + polynomialRowLinear coefficient (polynomialMoments a coordinates θ) := rfl

variable [CompleteSpace B] [MeasurableSpace Θ]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {a : ι → σ →₀ ℕ}
  {coordinates : Θ → σ → ℝ} {N : ℕ}

theorem PositiveMomentRule.polynomialRow_exact
    (R : PositiveMomentRule μ (polynomialMoments a coordinates) N)
    (coefficient : ι → B) (constant : B)
    (hi : Integrable (polynomialMoments a coordinates) μ) :
    (∑ k, R.weight k • polynomialRow a coefficient constant coordinates (R.node k)) =
      ∫ θ, polynomialRow a coefficient constant coordinates θ ∂μ := by
  simpa only [polynomialRow_affine] using R.affine_exact (polynomialRowLinear coefficient) constant hi

/-- The same positive rule controls the error of a true observation row
by its distance to a displayed polynomial. The original integral is
unchanged and the price has no dependence on the number of nodes. -/
theorem PositiveMomentRule.error_of_polynomialRow
    (R : PositiveMomentRule μ (polynomialMoments a coordinates) N)
    (coefficient : ι → B) (constant : B) (f : Θ → B)
    (hi : Integrable (polynomialMoments a coordinates) μ) (hf : Integrable f μ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (close : ∀ θ, ‖f θ-polynomialRow a coefficient constant coordinates θ‖ ≤ δ) :
    ‖(∑ k, R.weight k • f (R.node k)) - ∫ θ, f θ ∂μ‖ ≤ 2*δ := by
  exact R.error_of_affine_approximation (polynomialRowLinear coefficient) constant f hi hf hδ close

/-- One node tuple serves every attained observation jet. The derivative
index belongs to Γ, so no selected node or weight is differentiated. -/
theorem PositiveMomentRule.uniform_polynomialRow_error {Γ : Type*}
    (R : PositiveMomentRule μ (polynomialMoments a coordinates) N) (K : Set Γ)
    (coefficient : Γ → ι → B) (constant : Γ → B) (f : Γ → Θ → B)
    (hi : Integrable (polynomialMoments a coordinates) μ)
    (hf : ∀ p ∈ K, Integrable (f p) μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (close : ∀ p ∈ K, ∀ θ, ‖f p θ-polynomialRow a (coefficient p) (constant p) coordinates θ‖ ≤ δ) :
    ∀ p ∈ K, ‖(∑ k, R.weight k • f p (R.node k)) - ∫ θ, f p θ ∂μ‖ ≤ 2*δ := by
  intro p hp
  exact R.error_of_polynomialRow (coefficient p) (constant p) (f p) hi (hf p hp) hδ (close p hp)

end PolynomialRows

section BoundedPrecision

variable {σ : Type*} [Fintype σ]

/-- A finite coordinatewise degree table. The zero exponent will be
handled by the mass row of the same rule. -/
def boundedMomentExponent (P : ℕ) (v : σ → Fin (P+1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (v j).val)

theorem boundedMomentExponent_apply (P : ℕ) (v : σ → Fin (P+1)) (j : σ) :
    boundedMomentExponent P v j = (v j).val := by
  simp [boundedMomentExponent]

theorem boundedMomentExponent_injective (P : ℕ) : Function.Injective (boundedMomentExponent (σ := σ) P) := by
  intro x y equal
  funext j
  apply Fin.ext
  simpa only [boundedMomentExponent_apply] using congrArg (fun m : σ →₀ ℕ => m j) equal

def PolynomialMomentIndex (σ : Type*) [Fintype σ] (P : ℕ) :=
  {v : σ → Fin (P+1) // boundedMomentExponent P v ≠ 0}

instance (P : ℕ) : Fintype (PolynomialMomentIndex σ P) :=
  inferInstanceAs (Fintype {v : σ → Fin (P+1) // boundedMomentExponent P v ≠ 0})

def polynomialMomentExponent (P : ℕ) (i : PolynomialMomentIndex σ P) : σ →₀ ℕ :=
  boundedMomentExponent P i.val

theorem polynomialMomentExponent_injective (P : ℕ) :
    Function.Injective (polynomialMomentExponent (σ := σ) P) := by
  intro x y same
  exact Subtype.ext (boundedMomentExponent_injective P same)

theorem polynomialMomentExponent_ne_zero (P : ℕ) (i : PolynomialMomentIndex σ P) :
    polynomialMomentExponent P i ≠ 0 := i.property

theorem polynomialMomentExponent_le (P : ℕ) (i : PolynomialMomentIndex σ P) (j : σ) :
    polynomialMomentExponent P i j ≤ P := by
  change boundedMomentExponent P i.val j ≤ P
  rw [boundedMomentExponent_apply]
  exact Nat.le_of_lt_succ (i.val j).isLt

/-- Every actual nonconstant monomial of the specified degree has its
own index; it is neither approximated nor assigned an independent copy. -/
theorem exists_polynomialMomentExponent (P : ℕ) (m : σ →₀ ℕ)
    (nonzero : m ≠ 0) (bounded : ∀ j, m j ≤ P) :
    ∃ i : PolynomialMomentIndex σ P, polynomialMomentExponent P i = m := by
  let v : σ → Fin (P+1) := fun j => ⟨m j,Nat.lt_succ_of_le (bounded j)⟩
  have equal : boundedMomentExponent P v = m := by
    ext j
    simp only [boundedMomentExponent_apply,v]
  exact ⟨⟨v,by rwa [equal]⟩,equal⟩

/-- This covers total degree at most P as well, and deliberately makes
no ambient embedding-dimension restriction depend on P. -/
def PolynomialPrecision (P : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ j, m j ≤ P

/-- The ordinary total-degree Taylor precision is contained in the
explicit finite coordinatewise table used here. -/
theorem polynomialPrecision_of_totalDegree (P : ℕ) (p : MvPolynomial σ ℝ)
    (degree : p.totalDegree ≤ P) : PolynomialPrecision P p := by
  intro m hm j
  exact (MvPolynomial.monomial_le_degreeOf j hm).trans
    ((MvPolynomial.degreeOf_le_totalDegree p j).trans degree)

theorem polynomialPrecision_constant (P : ℕ) (c : ℝ) : PolynomialPrecision P (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  intro m hm j
  have support := (MvPolynomial.mem_support_iff.mp hm)
  by_cases zero : m = 0
  · simp [zero]
  · exact False.elim (support (MvPolynomial.coeff_C_of_ne_zero zero c))

theorem polynomialPrecision_monomial (P : ℕ) (m : σ →₀ ℕ) (c : ℝ) (bounded : ∀ j, m j ≤ P) :
    PolynomialPrecision P (MvPolynomial.monomial m c) := by
  classical
  intro d hd j
  have nonzero := MvPolynomial.mem_support_iff.mp hd
  have same : m = d := by
    by_contra no
    exact nonzero (by simp [MvPolynomial.coeff_monomial,no])
  simpa only [← same] using bounded j

/-- Equality of the actual polynomial, proved coefficient by coefficient.
The mass coefficient and all nonzero coefficients are kept separate. -/
theorem polynomialPrecision_decomposition (P : ℕ) (p : MvPolynomial σ ℝ)
    (precision : PolynomialPrecision P p) :
    p = MvPolynomial.C (p.coeff 0) +
      ∑ i : PolynomialMomentIndex σ P, MvPolynomial.monomial (polynomialMomentExponent P i)
        (p.coeff (polynomialMomentExponent P i)) := by
  classical
  ext m
  simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  by_cases zero : m = 0
  · subst m
    simp [MvPolynomial.coeff_C,polynomialMomentExponent_ne_zero]
  · rw [MvPolynomial.coeff_C_of_ne_zero zero,zero_add]
    by_cases bounded : ∀ j, m j ≤ P
    · obtain ⟨i,rfl⟩ := exists_polynomialMomentExponent P m zero bounded
      simp only [(polynomialMomentExponent_injective (σ := σ) P).eq_iff]
      simp
    · have absent : m ∉ p.support := fun hm => bounded (precision m hm)
      rw [MvPolynomial.notMem_support_iff.mp absent]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro i _
      have distinct : polynomialMomentExponent P i ≠ m := by
        intro equal
        apply bounded
        intro j
        rw [← equal]
        exact polynomialMomentExponent_le P i j
      simp [distinct]

theorem polynomialPrecision_eval (P : ℕ) (p : MvPolynomial σ ℝ)
    (precision : PolynomialPrecision P p) (x : σ → ℝ) :
    MvPolynomial.eval x p = p.coeff 0 +
      ∑ i : PolynomialMomentIndex σ P,
        angularMonomial (polynomialMomentExponent P i) x * p.coeff (polynomialMomentExponent P i) := by
  conv_lhs => rw [polynomialPrecision_decomposition P p precision]
  simp [MvPolynomial.eval_sum,MvPolynomial.eval_monomial,angularMonomial,mul_comm]

end BoundedPrecision

section ExactRules

variable {σ Θ : Type*} [Fintype σ] [MeasurableSpace Θ]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {coordinates : Θ → σ → ℝ} {P N : ℕ}

theorem PositiveMomentRule.precision_exact
    (R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coordinates) N)
    (hi : Integrable (polynomialMoments (polynomialMomentExponent (σ := σ) P) coordinates) μ)
    (p : MvPolynomial σ ℝ) (precision : PolynomialPrecision P p) :
    (∑ k, R.weight k * MvPolynomial.eval (coordinates (R.node k)) p) =
      ∫ θ, MvPolynomial.eval (coordinates θ) p ∂μ := by
  have same (θ : Θ) : MvPolynomial.eval (coordinates θ) p =
      polynomialRow (polynomialMomentExponent P) (fun i => p.coeff (polynomialMomentExponent P i))
        (p.coeff 0) coordinates θ := by
    simpa only [polynomialRow,smul_eq_mul] using polynomialPrecision_eval P p precision (coordinates θ)
  simp_rw [same]
  simpa only [smul_eq_mul] using R.polynomialRow_exact
    (fun i => p.coeff (polynomialMomentExponent P i)) (p.coeff 0) hi

/-- Exactness at the Taylor precision P follows from the actual
polynomial's degree, with no extra moment rows chosen after sampling. -/
theorem PositiveMomentRule.totalDegree_exact
    (R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coordinates) N)
    (hi : Integrable (polynomialMoments (polynomialMomentExponent (σ := σ) P) coordinates) μ)
    (p : MvPolynomial σ ℝ) (degree : p.totalDegree ≤ P) :
    (∑ k, R.weight k * MvPolynomial.eval (coordinates (R.node k)) p) =
      ∫ θ, MvPolynomial.eval (coordinates θ) p ∂μ :=
  R.precision_exact hi p (polynomialPrecision_of_totalDegree P p degree)

end ExactRules

section FixedStrata

variable {σ Θ : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ] [Nonempty Θ]

/-- The complete polynomial cubature is produced from the original
source, rather than assumed as a moment-faithfulness interface. Its
count and open strata precede every later divisor test and small width. -/
theorem exists_fixed_polynomial_spectral_rule (μ : Measure Θ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (coordinates : Θ → σ → ℝ) (hc : Continuous coordinates)
    (lo hi : σ → ℝ) (width : ∀ j, lo j < hi j)
    (contains : Set.pi Set.univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coordinates) (P : ℕ) :
    ∃ (N : ℕ) (hN : 0 < N) (stratum : Fin N → Set Θ),
      (∀ k, IsOpen (stratum k) ∧ (stratum k).Nonempty) ∧
      ∀ (I : Type*) [Fintype I] (Φ : I → Θ → ℝ) (price : I → ℝ),
        (∀ i, 0 ≤ price i) →
        (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
          μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) →
        ∃ ε > 0, ε ≤ 1 ∧
          ∃ R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coordinates) N,
            (∀ k, R.node k ∈ stratum k) ∧
            (∀ k i, SpectralSeparated (Φ i (R.node k)) ε) ∧
            ∀ p : MvPolynomial σ ℝ, PolynomialPrecision P p →
              (∑ k, R.weight k * MvPolynomial.eval (coordinates (R.node k)) p) =
                ∫ θ, MvPolynomial.eval (coordinates θ) p ∂μ := by
  let a := polynomialMomentExponent (σ := σ) P
  have regular := polynomialMoments_continuous a coordinates hc
  have integrable := polynomialMoments_integrable μ a coordinates hc
  have faithful := polynomialMoments_faithful_openBox a (polynomialMomentExponent_injective P)
    (polynomialMomentExponent_ne_zero P) coordinates lo hi width contains
  obtain ⟨N,hN,U,openU,choose⟩ := exists_fixed_spectral_moment_rule μ _ regular integrable faithful
  refine ⟨N,hN,U,openU,?_⟩
  intro I _ Φ price positive bound
  obtain ⟨ε,hε,hε1,R,inside,spectral⟩ := choose I Φ price positive bound
  exact ⟨ε,hε,hε1,R,inside,spectral,fun p hp => R.precision_exact integrable p hp⟩

/-- All Banach-valued monomial rows use the same original measure and
same early count. This is the interface used after taking native jets
at a fixed physical site. -/
theorem exists_fixed_polynomial_strata (μ : Measure Θ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (coordinates : Θ → σ → ℝ) (hc : Continuous coordinates)
    (lo hi : σ → ℝ) (width : ∀ j, lo j < hi j)
    (contains : Set.pi Set.univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coordinates) (P : ℕ) :
    ∃ (N : ℕ) (hN : 0 < N) (center : Fin N → Θ) (stratum : Fin N → Set Θ),
      (∀ k, IsOpen (stratum k) ∧ center k ∈ stratum k) ∧
      ∀ node : Fin N → Θ, (∀ k, node k ∈ stratum k) →
        ∃ R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := σ) P) coordinates) N,
          R.node = node ∧
          Function.Surjective (fun c : Fin N → ℝ =>
            (∑ k, c k, ∑ k, c k • polynomialMoments (polynomialMomentExponent P) coordinates (node k))) := by
  exact exists_fixed_positive_moment_strata μ _
    (polynomialMoments_continuous _ coordinates hc)
    (polynomialMoments_integrable μ _ coordinates hc)
    (polynomialMoments_faithful_openBox _ (polynomialMomentExponent_injective P)
      (polynomialMomentExponent_ne_zero P) coordinates lo hi width contains)

end FixedStrata
end CriticalEmbedding.Endpoint
end
