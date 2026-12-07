import CriticalEmbedding.Endpoint.PolynomialMomentSampling
import GlobalEmbedding.Offline.TaylorAlongLine
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Actual angular Taylor rows on a fixed positive moment rule

The Taylor polynomial is formed from the actual Fréchet derivatives of
the observation. Expanding each multilinear diagonal in the standard
basis gives literal monomials in the original angular coordinates.
Consequently the previously elected positive rule integrates that very
Taylor polynomial exactly. The remainder is paid on an early compact
parameter tube, before the later radius and the spectral tests.

The same construction applies to the native spatial jets of a jointly
smooth observation. The angular nodes are fixed while those jets are
taken; no derivatives of a choice of good nodes enter these statements.
-/

noncomputable section

open Set MeasureTheory GlobalEmbedding.Offline
open scoped BigOperators Topology ContDiff Classical

namespace CriticalEmbedding.Endpoint

section SpatialJets

variable {P X B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Spatial differentiation keeps the parameter fixed. Its true joint
smoothness follows by pulling back the full derivative along the fixed
inclusion of the spatial variable. -/
theorem spatial_slice_jet_smooth (f : P × X → B) (smooth : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (fun t : P × X => iteratedFDeriv ℝ k (fun y => f (t.1,y)) t.2) := by
  let inclusion := ContinuousLinearMap.inr ℝ P X
  let pull : ((P × X) [×k]→L[ℝ] B) →L[ℝ] (X [×k]→L[ℝ] B) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inclusion)
  have eq : (fun t : P × X => iteratedFDeriv ℝ k (fun y => f (t.1,y)) t.2) =
      fun t => pull (iteratedFDeriv ℝ k f t) := by
    funext t
    let base : P × X := (t.1,0)
    let shifted := fun s : P × X => f (base+s)
    have path (y : X) : base+inclusion y=(t.1,y) := by simp [base,inclusion]
    have chart : (fun y : X => f (t.1,y)) = shifted ∘ inclusion :=
      funext fun y => congrArg f (path y).symm
    have reg : ContDiff ℝ ∞ shifted :=
      smooth.comp (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun s : P × X => base+s))
    rw [chart,inclusion.iteratedFDeriv_comp_right reg t.2 (by simp)]
    change (iteratedFDeriv ℝ k (fun s : P × X => f (base+s)) (inclusion t.2)).compContinuousLinearMap
      (fun _ => inclusion) = _
    rw [iteratedFDeriv_comp_add_left,path]
    all_goals rfl
  rw [eq]
  exact pull.contDiff.comp (smooth.iteratedFDeriv_right (m:=∞) (i:=k) (by simp))

theorem spatial_slice_jet_continuous (f : P × X → B) (smooth : ContDiff ℝ ∞ f) (k : ℕ) :
    Continuous (fun t : P × X => iteratedFDeriv ℝ k (fun y => f (t.1,y)) t.2) :=
  (spatial_slice_jet_smooth f smooth k).continuous

end SpatialJets

section ActualMonomials

variable {σ Θ B : Type*} [Fintype σ] [NormedAddCommGroup B] [NormedSpace ℝ B]

def angularVector (coordinates : Θ → σ → ℝ) (θ : Θ) : EuclideanSpace ℝ σ :=
  (EuclideanSpace.equiv σ ℝ).symm (coordinates θ)

@[simp] theorem angularVector_apply (coordinates : Θ → σ → ℝ) (θ : Θ) (i : σ) :
    angularVector coordinates θ i = coordinates θ i := rfl

theorem angularVector_continuous [TopologicalSpace Θ] (coordinates : Θ → σ → ℝ)
    (hc : Continuous coordinates) : Continuous (angularVector coordinates) :=
  (EuclideanSpace.equiv σ ℝ).symm.continuous.comp hc

/-- The word keeps repeated angular directions; its degree is at most
its length, also for the empty word and the zero-dimensional source. -/
def angularWordPolynomial {k : ℕ} (word : Fin k → σ) : MvPolynomial σ ℝ :=
  ∏ j, MvPolynomial.X (word j)

theorem angularWordPolynomial_eval {k : ℕ} (word : Fin k → σ) (x : σ → ℝ) :
    MvPolynomial.eval x (angularWordPolynomial word) = ∏ j, x (word j) := by
  simp [angularWordPolynomial]

theorem angularWordPolynomial_degree {k : ℕ} (word : Fin k → σ) :
    (angularWordPolynomial word).totalDegree ≤ k := by
  simpa [angularWordPolynomial] using
    MvPolynomial.totalDegree_finsetProd Finset.univ (fun j : Fin k => (MvPolynomial.X (word j) : MvPolynomial σ ℝ))

/-- This is an equality of the actual continuous multilinear map,
obtained by expanding each argument, not a polynomial approximation
supplied as an extra premise. -/
theorem angular_multilinear_expansion {k : ℕ}
    (L : (EuclideanSpace ℝ σ) [×k]→L[ℝ] B) (v : EuclideanSpace ℝ σ) :
    L (fun _ => v) = ∑ word : Fin k → σ, (∏ j, v (word j)) •
      L (fun j => EuclideanSpace.basisFun σ ℝ (word j)) := by
  let basis := EuclideanSpace.basisFun σ ℝ
  have expansion : v = ∑ i, v i • basis i := (basis.sum_repr v).symm
  calc
    L (fun _ => v) = L (fun _ => ∑ i, v i • basis i) :=
      congrArg L (funext fun _ => expansion)
    _ = ∑ word : Fin k → σ, L (fun j => v (word j) • basis (word j)) :=
      L.toMultilinearMap.map_sum (fun (_ : Fin k) i => v i • basis i)
    _ = _ := Finset.sum_congr rfl fun word _ =>
      L.toMultilinearMap.map_smul_univ (fun j => v (word j)) (fun j => basis (word j))

end ActualMonomials

section CompactIntegration

variable {Θ B : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ] [NormedAddCommGroup B]

/-- Integrability is paid on the original compact source. -/
theorem compact_source_integrable (μ : Measure Θ) [IsFiniteMeasure μ]
    (f : Θ → B) (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable_of_compactSpace
    (ae_of_all _ fun θ => hC θ (mem_univ θ))

end CompactIntegration

section ExactTaylor

variable {σ Θ B : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {coordinates : Θ → σ → ℝ} {P N : ℕ}

local notation "X" => EuclideanSpace ℝ σ
local notation "moments" => polynomialMoments (polynomialMomentExponent (σ:=σ) P) coordinates

theorem PositiveMomentRule.scalar_polynomial_smul_exact (R : PositiveMomentRule μ moments N)
    (hc : Continuous coordinates) (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ P) (v : B) :
    (∑ i, R.weight i • (MvPolynomial.eval (coordinates (R.node i)) p • v)) =
      ∫ θ, MvPolynomial.eval (coordinates θ) p • v ∂μ := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have integral : Integrable (fun θ => MvPolynomial.eval (coordinates θ) p) μ :=
    compact_source_integrable μ _ ((MvPolynomial.continuous_eval p).comp hc)
  have exactRow := R.totalDegree_exact (polynomialMoments_integrable μ _ coordinates hc) p hp
  change (∑ i, R.weight i • L (MvPolynomial.eval (coordinates (R.node i)) p)) =
    ∫ θ, L (MvPolynomial.eval (coordinates θ) p) ∂μ
  rw [L.integral_comp_comm integral,← exactRow]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (map_smul L (R.weight i) (MvPolynomial.eval (coordinates (R.node i)) p)).symm

/-- Positive moments integrate every actual multilinear diagonal of
degree at most the early precision. -/
theorem PositiveMomentRule.angular_multilinear_exact (R : PositiveMomentRule μ moments N)
    (hc : Continuous coordinates) {k : ℕ} (hk : k ≤ P) (L : X [×k]→L[ℝ] B) :
    (∑ i, R.weight i • L (fun _ => angularVector coordinates (R.node i))) =
      ∫ θ, L (fun _ => angularVector coordinates θ) ∂μ := by
  let coefficient := fun word : Fin k → σ => L (fun j => EuclideanSpace.basisFun σ ℝ (word j))
  let term := fun (word : Fin k → σ) θ => MvPolynomial.eval (coordinates θ) (angularWordPolynomial word) • coefficient word
  have expansion (θ : Θ) : L (fun _ => angularVector coordinates θ) = ∑ word, term word θ := by
    simpa only [term,coefficient,angularWordPolynomial_eval,angularVector_apply] using
      angular_multilinear_expansion L (angularVector coordinates θ)
  have integral (word : Fin k → σ) : Integrable (term word) μ :=
    compact_source_integrable μ _ (((MvPolynomial.continuous_eval _).comp hc).smul continuous_const)
  calc
    _ = ∑ word : Fin k → σ, ∑ i, R.weight i • term word (R.node i) := by
      simp_rw [expansion,Finset.smul_sum]
      rw [Finset.sum_comm]
    _ = ∑ word : Fin k → σ, ∫ θ, term word θ ∂μ := by
      apply Finset.sum_congr rfl
      intro word _
      exact R.scalar_polynomial_smul_exact hc _ ((angularWordPolynomial_degree word).trans hk) _
    _ = ∫ θ, ∑ word : Fin k → σ, term word θ ∂μ :=
      (integral_finsetSum Finset.univ (fun word _ => integral word)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun θ => (expansion θ).symm)

theorem PositiveMomentRule.scaled_angular_multilinear_exact (R : PositiveMomentRule μ moments N)
    (hc : Continuous coordinates) {k : ℕ} (hk : k ≤ P) (L : X [×k]→L[ℝ] B) (r : ℝ) :
    (∑ i, R.weight i • L (fun _ => r • angularVector coordinates (R.node i))) =
      ∫ θ, L (fun _ => r • angularVector coordinates θ) ∂μ := by
  have homogeneous (θ : Θ) : L (fun _ => r • angularVector coordinates θ) =
      r^k • L (fun _ => angularVector coordinates θ) := by
    have h := L.toMultilinearMap.map_smul_univ
      (fun _ : Fin k => r) (fun _ => angularVector coordinates θ)
    change L (fun _ => r • angularVector coordinates θ) =
      (∏ _ : Fin k, r) • L (fun _ => angularVector coordinates θ) at h
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  simp_rw [homogeneous]
  rw [integral_smul]
  calc
    _ = r^k • ∑ i, R.weight i • L (fun _ => angularVector coordinates (R.node i)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    _ = _ := congrArg (fun b : B => r^k • b) (R.angular_multilinear_exact hc hk L)

theorem angular_taylor_continuous (hc : Continuous coordinates) (f : X → B) (x : X) (r : ℝ) :
    Continuous (fun θ => frechetTaylor f P x (r • angularVector coordinates θ)) := by
  unfold frechetTaylor
  apply continuous_finset_sum
  intro k _
  exact continuous_const.smul ((iteratedFDeriv ℝ k f x).cont.comp
    (continuous_pi fun _ => (continuous_const : Continuous (fun _ : Θ => r)).smul
      (angularVector_continuous coordinates hc)))

/-- The actual Fréchet Taylor polynomial is integrated exactly by this
same rule. No smoothness of f is needed for exactness alone. -/
theorem PositiveMomentRule.angular_taylor_exact (R : PositiveMomentRule μ moments N)
    (hc : Continuous coordinates) (f : X → B) (x : X) (r : ℝ) :
    (∑ i, R.weight i • frechetTaylor f P x (r • angularVector coordinates (R.node i))) =
      ∫ θ, frechetTaylor f P x (r • angularVector coordinates θ) ∂μ := by
  let term := fun k θ => ((k.factorial : ℝ)⁻¹) •
    iteratedFDeriv ℝ k f x (fun _ => r • angularVector coordinates θ)
  have integral (k : ℕ) : Integrable (term k) μ := compact_source_integrable μ _
    (continuous_const.smul ((iteratedFDeriv ℝ k f x).cont.comp
      (continuous_pi fun _ => (continuous_const : Continuous (fun _ : Θ => r)).smul
        (angularVector_continuous coordinates hc))))
  change (∑ i, R.weight i • ∑ k ∈ Finset.range (P+1), term k (R.node i)) =
    ∫ θ, ∑ k ∈ Finset.range (P+1), term k θ ∂μ
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm,integral_finsetSum _ (fun k _ => integral k)]
  apply Finset.sum_congr rfl
  intro k hk
  have degree : k ≤ P := by have := Finset.mem_range.mp hk; omega
  change (∑ i, R.weight i • (((k.factorial : ℝ)⁻¹) •
    iteratedFDeriv ℝ k f x (fun _ => r • angularVector coordinates (R.node i)))) = _
  calc
    _ = ((k.factorial : ℝ)⁻¹) • ∑ i, R.weight i •
        iteratedFDeriv ℝ k f x (fun _ => r • angularVector coordinates (R.node i)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    _ = ((k.factorial : ℝ)⁻¹) • ∫ θ,
        iteratedFDeriv ℝ k f x (fun _ => r • angularVector coordinates θ) ∂μ :=
      congrArg (fun b : B => ((k.factorial : ℝ)⁻¹) • b)
        (R.scaled_angular_multilinear_exact hc degree _ r)
    _ = _ := (integral_smul _ _).symm

end ExactTaylor

section ActualRemainder

variable {Θ V B : Type*} [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {φ : Θ → V} {N : ℕ}

/-- A positive rule costs twice the uniform error to any function it
actually integrates. This estimate has no cardinality factor. -/
theorem PositiveMomentRule.error_of_exact_function (R : PositiveMomentRule μ φ N)
    (f p : Θ → B) (hf : Integrable f μ) (hp : Integrable p μ)
    (exactness : (∑ i, R.weight i • p (R.node i)) = ∫ θ, p θ ∂μ)
    {δ : ℝ} (close : ∀ θ, ‖f θ-p θ‖ ≤ δ) :
    ‖(∑ i, R.weight i • f (R.node i)) - ∫ θ, f θ ∂μ‖ ≤ 2*δ := by
  let err := fun θ => f θ-p θ
  have decomposition : (∑ i, R.weight i • f (R.node i)) - ∫ θ, f θ ∂μ =
      (∑ i, R.weight i • err (R.node i)) - ∫ θ, err θ ∂μ := by
    rw [integral_sub hf hp]
    simp only [err,smul_sub,Finset.sum_sub_distrib]
    rw [exactness]
    abel
  have finite : ‖∑ i, R.weight i • err (R.node i)‖ ≤ δ := by
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ i, R.weight i * ‖err (R.node i)‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (R.positive i)]
      _ ≤ ∑ i, R.weight i*δ := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (close (R.node i)) (R.positive i).le)
      _ = δ := by rw [← Finset.sum_mul,R.total,one_mul]
  have continuum : ‖∫ θ, err θ ∂μ‖ ≤ δ := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (C:=δ) (.of_forall close))
  rw [decomposition]
  exact (norm_sub_le _ _).trans (by linarith)

end ActualRemainder

section TaylorEstimate

variable {σ Θ B : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {coordinates : Θ → σ → ℝ} {P N : ℕ}

local notation "X" => EuclideanSpace ℝ σ
local notation "moments" => polynomialMoments (polynomialMomentExponent (σ:=σ) P) coordinates

/-- The actual derivative bound on the actual segment supplies the
polynomial approximation used above. The full angular observation
occurs on the left. -/
theorem PositiveMomentRule.angular_taylor_error (R : PositiveMomentRule μ moments N)
    (hc : Continuous coordinates) (f : X → B) (hf : ContDiff ℝ (P+1) f) (x : X)
    (radius size bound : ℝ) (hr : 0 ≤ radius) (hb : 0 ≤ bound)
    (sizeBound : ∀ θ, ‖angularVector coordinates θ‖ ≤ size)
    (derivative : ∀ θ, ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (P+1) f (x+t • (radius • angularVector coordinates θ))‖ ≤ bound) :
    ‖(∑ i, R.weight i • f (x+radius • angularVector coordinates (R.node i))) -
      ∫ θ, f (x+radius • angularVector coordinates θ) ∂μ‖ ≤
        2*(bound*(radius*size)^(P+1)/(P.factorial : ℝ)) := by
  have observed : Continuous (fun θ => f (x+radius • angularVector coordinates θ)) :=
    hf.continuous.comp
      ((continuous_const : Continuous (fun _ : Θ => x)).add
        ((continuous_const : Continuous (fun _ : Θ => radius)).smul
          (angularVector_continuous coordinates hc)))
  apply R.error_of_exact_function _ _ (compact_source_integrable μ _ observed)
    (compact_source_integrable μ _ (angular_taylor_continuous hc f x radius))
    (R.angular_taylor_exact hc f x radius)
  intro θ
  have native := norm_sub_frechetTaylor_le hf x (radius • angularVector coordinates θ) bound (derivative θ)
  have scale : ‖radius • angularVector coordinates θ‖ ≤ radius*size := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (sizeBound θ) hr
  exact native.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) scale _) hb) (Nat.cast_nonneg _))

end TaylorEstimate

section EarlyPrice

variable {σ Θ A B : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {coordinates : Θ → σ → ℝ}

local notation "X" => EuclideanSpace ℝ σ

/-- This compact tube is fixed using only the early cap and the original
angular source, never a width-dependent selection of nodes. -/
def angularMaterialTube (coordinates : Θ → σ → ℝ) (K : Set A) (S : Set X) (cap : ℝ) : Set (A × X) :=
  (fun z : (A × X) × (ℝ × Θ) => (z.1.1,z.1.2+z.2.1 • angularVector coordinates z.2.2)) ''
    ((K ×ˢ S) ×ˢ (Icc (0:ℝ) cap ×ˢ (univ : Set Θ)))

theorem angularMaterialTube_compact (hc : Continuous coordinates) {K : Set A} {S : Set X}
    (hk : IsCompact K) (hs : IsCompact S) (cap : ℝ) : IsCompact (angularMaterialTube coordinates K S cap) := by
  have cv := angularVector_continuous coordinates hc
  have cont : Continuous (fun z : (A × X) × (ℝ × Θ) => (z.1.1,z.1.2+z.2.1 • angularVector coordinates z.2.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.add (continuous_snd.fst.smul (cv.comp continuous_snd.snd)))
  exact ((hk.prod hs).prod (isCompact_Icc.prod isCompact_univ)).image cont

theorem angularMaterialTube_segment {K : Set A} {S : Set X} {cap radius : ℝ} {a : A} {x : X}
    (ha : a ∈ K) (hx : x ∈ S) (hr : radius ∈ Icc (0:ℝ) cap) (θ : Θ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (a,x+t • (radius • angularVector coordinates θ)) ∈ angularMaterialTube coordinates K S cap := by
  have small : t*radius ∈ Icc (0:ℝ) cap :=
    ⟨mul_nonneg ht.1 hr.1,(mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩
  refine ⟨((a,x),(t*radius,θ)),⟨⟨ha,hx⟩,small,mem_univ θ⟩,?_⟩
  simp only [smul_smul]

/-- One early constant works for every positive moment rule, every
material and observation on the prescribed compacts, and every later
radius up to the cap. It comes from actual joint derivatives. -/
theorem exists_uniform_angular_taylor_price (hc : Continuous coordinates) (f : A × X → B)
    (smooth : ContDiff ℝ ∞ f) (K : Set A) (S : Set X) (hk : IsCompact K) (hs : IsCompact S)
    (cap : ℝ) (P : ℕ) :
    ∃ C > 0, ∀ (N : ℕ)
      (R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coordinates) N),
      ∀ a ∈ K, ∀ x ∈ S, ∀ radius ∈ Icc (0:ℝ) cap,
        ‖(∑ i, R.weight i • f (a,x+radius • angularVector coordinates (R.node i))) -
          ∫ θ, f (a,x+radius • angularVector coordinates θ) ∂μ‖ ≤ C*radius^(P+1) := by
  obtain ⟨size₀,hsize⟩ := isCompact_univ.exists_bound_of_continuousOn
    (angularVector_continuous coordinates hc).continuousOn
  let size := max 1 size₀
  have hsizePos : 0 < size := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have sizes (θ : Θ) : ‖angularVector coordinates θ‖ ≤ size :=
    (hsize θ (mem_univ θ)).trans (le_max_right _ _)
  have compact := angularMaterialTube_compact hc hk hs cap
  obtain ⟨bound₀,hbound⟩ := compact.exists_bound_of_continuousOn
    (spatial_slice_jet_continuous f smooth (P+1)).continuousOn
  let bound := max 1 bound₀
  have hboundPos : 0 < bound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := 2*bound*size^(P+1)/(P.factorial : ℝ)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N R a ha x hx radius hr
  have localSmooth : ContDiff ℝ (P+1) (fun z => f (a,z)) :=
    (smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have der (θ : Θ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (P+1) (fun z => f (a,z)) (x+t • (radius • angularVector coordinates θ))‖ ≤ bound :=
    (hbound _ (angularMaterialTube_segment ha hx hr θ ht)).trans (le_max_right _ _)
  calc
    _ ≤ 2*(bound*(radius*size)^(P+1)/(P.factorial : ℝ)) :=
      R.angular_taylor_error hc _ localSmooth x radius size bound hr.1 hboundPos.le sizes der
    _ = C*radius^(P+1) := by dsimp only [C]; rw [mul_pow]; ring

/-- The scale conversion used by the angular remainder keeps the
precision and exponent explicit. -/
theorem angular_taylor_rpow {h : ℝ} (hh : 0 ≤ h) (σ : ℝ) (P : ℕ) :
    (h^σ)^(P+1) = h^(((P+1 : ℕ) : ℝ)*σ) := by
  rw [← Real.rpow_mul_natCast hh σ (P+1),mul_comm σ]

end EarlyPrice

section NativeJetRows

variable {σ Θ A Z B : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {coordinates : Θ → σ → ℝ}

local notation "X" => EuclideanSpace ℝ σ

def nativeAngularJet (f : (A × Z) × X → B) (j : ℕ) (t : (A × Z) × X) : Z [×j]→L[ℝ] B :=
  iteratedFDeriv ℝ j (fun z => f ((t.1.1,z),t.2)) t.1.2

theorem nativeAngularJet_smooth (f : (A × Z) × X → B) (smooth : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (nativeAngularJet f j) := by
  let shuffled := fun t : (A × X) × Z => f ((t.1.1,t.2),t.1.2)
  have forward : ContDiff ℝ ∞ (fun t : (A × X) × Z => ((t.1.1,t.2),t.1.2)) := by
    fun_prop
  have backward : ContDiff ℝ ∞ (fun t : (A × Z) × X => ((t.1.1,t.2),t.1.2)) := by
    fun_prop
  have sh : ContDiff ℝ ∞ shuffled := smooth.comp forward
  exact (spatial_slice_jet_smooth shuffled sh j).comp backward

/-- A single price pays every native derivative through m of the true
joint observation. Derivatives are taken before the same angular rule
is applied, with no node differentiation. -/
theorem exists_uniform_native_angular_taylor_price (hc : Continuous coordinates)
    (f : (A × Z) × X → B) (smooth : ContDiff ℝ ∞ f)
    (K : Set A) (W : Set Z) (S : Set X) (hk : IsCompact K) (hw : IsCompact W) (hs : IsCompact S)
    (cap : ℝ) (P m : ℕ) :
    ∃ C > 0, ∀ (N : ℕ)
      (R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coordinates) N),
      ∀ j ≤ m, ∀ a ∈ K, ∀ z ∈ W, ∀ x ∈ S, ∀ radius ∈ Icc (0:ℝ) cap,
        ‖(∑ i, R.weight i • nativeAngularJet f j ((a,z),x+radius • angularVector coordinates (R.node i))) -
          ∫ θ, nativeAngularJet f j ((a,z),x+radius • angularVector coordinates θ) ∂μ‖ ≤ C*radius^(P+1) := by
  have each (j : Fin (m+1)) := exists_uniform_angular_taylor_price (μ:=μ) hc
    (nativeAngularJet f j.val) (nativeAngularJet_smooth f smooth j.val) (K ×ˢ W) S (hk.prod hw) hs cap P
  choose price positive paid using each
  let C := 1+∑ j, price j
  have nonnegative : 0 ≤ ∑ j, price j := Finset.sum_nonneg fun j _ => (positive j).le
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro N R j hj a ha z hz x hx radius hr
  let grade : Fin (m+1) := ⟨j,by omega⟩
  have common : price grade ≤ C := by
    have h := Finset.single_le_sum (fun l _ => (positive l).le) (Finset.mem_univ grade)
    change price grade ≤ 1+∑ l, price l
    linarith
  exact (paid grade N R (a,z) ⟨ha,hz⟩ x hx radius hr).trans
    (mul_le_mul_of_nonneg_right common (pow_nonneg hr.1 _))

end NativeJetRows

section FixedElection

variable {σ Θ A B : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ] [Nonempty Θ]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

local notation "X" => EuclideanSpace ℝ σ

/-- The actual Taylor price and the cardinality are selected before
the spectral tests. After selecting good points and positive moment
weights, the same tuple works for all later radii and observations. -/
theorem exists_fixed_spectral_taylor_rule (μ : Measure Θ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (coordinates : Θ → σ → ℝ) (hc : Continuous coordinates)
    (lo hi : σ → ℝ) (width : ∀ j, lo j < hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j)) ⊆ range coordinates)
    (f : A × X → B) (smooth : ContDiff ℝ ∞ f) (K : Set A) (S : Set X)
    (hk : IsCompact K) (hs : IsCompact S) (cap : ℝ) (P : ℕ) :
    ∃ C > 0, ∃ (N : ℕ) (stratum : Fin N → Set Θ), 0 < N ∧
      (∀ i, IsOpen (stratum i) ∧ (stratum i).Nonempty) ∧
      ∀ (I : Type*) [Fintype I] (test : I → Θ → ℝ) (price : I → ℝ), (∀ i, 0 ≤ price i) →
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i, μ (spectralFailure (test i) ε) ≤ ENNReal.ofReal (price i*ε)) →
      ∃ ε > 0, ε ≤ 1 ∧ ∃ R : PositiveMomentRule μ
        (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coordinates) N,
        (∀ i, R.node i ∈ stratum i) ∧ (∀ i l, SpectralSeparated (test l (R.node i)) ε) ∧
        ∀ a ∈ K, ∀ x ∈ S, ∀ h : ℝ, 0 ≤ h → ∀ exponent : ℝ, h^exponent ≤ cap →
          ‖(∑ i, R.weight i • f (a,x+h^exponent • angularVector coordinates (R.node i))) -
            ∫ θ, f (a,x+h^exponent • angularVector coordinates θ) ∂μ‖ ≤
              C*h^(((P+1 : ℕ) : ℝ)*exponent) := by
  obtain ⟨C,hC,paid⟩ := exists_uniform_angular_taylor_price (μ:=μ) hc f smooth K S hk hs cap P
  obtain ⟨N,hN,stratum,openS,elect⟩ := exists_fixed_polynomial_spectral_rule μ coordinates hc lo hi width box P
  refine ⟨C,hC,N,stratum,hN,openS,?_⟩
  intro I inst test price positive bound
  obtain ⟨ε,he,he1,R,inside,separated,exactness⟩ := elect I test price positive bound
  refine ⟨ε,he,he1,R,inside,separated,?_⟩
  intro a ha x hx h hh exponent small
  simpa only [angular_taylor_rpow hh exponent P] using
    paid N R a ha x hx (h^exponent) ⟨Real.rpow_nonneg hh _,small⟩

end FixedElection
end CriticalEmbedding.Endpoint
end
