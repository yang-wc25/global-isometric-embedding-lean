import CriticalEmbedding.Correction.SpectralSampling
import GlobalEmbedding.Paper.MatrixExponentialMomentSmoothInverse
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive moment rules with their number of strata chosen first

A full-support probability law and a faithful finite moment map produce
a finite positively spanning set after centering by the actual moment.
Its strict margin persists on fixed open strata. After choosing any
point in every stratum, exponential zero-moment weights give a positive
rule with the original mass and all original moments. Thus the number
of angular labels is chosen before the small-divisor threshold.

The final approximation bound acts on an arbitrary Banach observation
row. In particular one can insert an actual native derivative row after
taking that derivative at the fixed site. No selected node or weight is
differentiated in the spatial variable.
-/

noncomputable section

open Set Filter MeasureTheory Metric GlobalEmbedding.Paper
open scoped BigOperators Topology RealInnerProductSpace ContDiff ENNReal

namespace CriticalEmbedding.Endpoint

/-- The literal strict failure event used by the spectral source. -/
def spectralFailure {Θ : Type*} (Φ : Θ → ℝ) (ε : ℝ) : Set Θ :=
  {θ | ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ,
    |(q : ℝ)*Φ θ-(p : ℝ)| < ε/(q : ℝ)^2}

/-- A positive quantitative reserve for every integer denominator. -/
def SpectralSeparated (x ε : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ p : ℤ, ε/(q : ℝ)^2 ≤ |(q : ℝ)*x-(p : ℝ)|

theorem spectralSeparated_of_not_failure {Θ : Type*} {Φ : Θ → ℝ} {ε : ℝ} {θ : Θ}
    (good : θ ∉ spectralFailure Φ ε) : SpectralSeparated (Φ θ) ε := by
  intro q hq p
  exact le_of_not_gt (fun h ↦ good ⟨q,hq,p,h⟩)

section FiniteEvents

variable {Θ I : Type*} [MeasurableSpace Θ] [Fintype I]

private theorem ofReal_sampling_sum (s : Finset I) (f : I → ℝ) (nonnegative : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ih,ENNReal.ofReal_add (nonnegative i) (Finset.sum_nonneg (fun j _ ↦ nonnegative j))]

/-- A single price pays all divisor failures. The union is taken on the
original source; no independence of the ratio functions is needed. -/
theorem finite_spectral_failure_bound (μ : Measure Θ) (Φ : I → Θ → ℝ) (price : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ price i) {ε : ℝ} (hε : 0 ≤ ε)
    (bound : ∀ i, μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) :
    μ (⋃ i,spectralFailure (Φ i) ε) ≤ ENNReal.ofReal ((∑ i,price i)*ε) := by
  calc
    _ ≤ ∑ i,μ (spectralFailure (Φ i) ε) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ i,ENNReal.ofReal (price i*ε) := Finset.sum_le_sum (fun i _ ↦ bound i)
    _ = ENNReal.ofReal (∑ i,price i*ε) :=
      ofReal_sampling_sum Finset.univ _ (fun i ↦ mul_nonneg (nonnegative i) hε)
    _ = _ := by rw [Finset.sum_mul]

/-- Pull the same scalar event back to the compact parameter source.
Almost everywhere regularity of the scalar law is sufficient: no
global measurability of a spectral ratio outside its window is asserted. -/
theorem spectral_failure_bound_of_source_law {E : Type*} [MeasurableSpace E]
    (μ : Measure Θ) (Q : Measure E) (source : Θ → E) (measurable : Measurable source)
    (law : μ.map source = Q) (Φ : E → ℝ) (ε : ℝ) (price : ℝ≥0∞)
    (bound : Q (spectralFailure Φ ε) ≤ price) :
    μ (spectralFailure (Φ ∘ source) ε) ≤ price := by
  change μ (source ⁻¹' spectralFailure Φ ε) ≤ price
  exact (Measure.le_map_apply measurable.aemeasurable _).trans (by rw [law]; exact bound)

end FiniteEvents


section Centered

variable {Θ V : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- No nonzero linear functional of the listed moments is constant on
the original source. This is a property of the moment functions, not of
any already chosen finite cubature. -/
def AffineMomentFaithful (φ : Θ → V) : Prop :=
  ∀ u : V, ∀ c : ℝ, (∀ θ, inner ℝ (φ θ) u = c) → u = 0

/-- Every nonzero centered linear reading has both signs on the same
full-support law. Integrating the nonnegative opposite reading proves
strictness; no finite nodes or positive weights are assumed. -/
theorem centered_moments_positive (μ : Measure Θ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (φ : Θ → V) (continuous : Continuous φ)
    (integrable : Integrable φ μ) (faithful : AffineMomentFaithful φ) :
    ∀ u : V, u ≠ 0 → ∃ θ, 0 < inner ℝ (φ θ - ∫ x, φ x ∂μ) u := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  intro u hu
  by_contra! no
  let m := ∫ x, φ x ∂μ
  let f := fun θ => inner ℝ u (m - φ θ)
  let dual : V →L[ℝ] ℝ := InnerProductSpace.toDual ℝ V u
  have ci : Integrable (fun θ => m - φ θ) μ := (integrable_const m).sub integrable
  have fi : Integrable f μ := dual.integrable_comp ci
  have fc : Continuous f := continuous_const.inner (continuous_const.sub continuous)
  have positive : 0 ≤ f := by
    intro θ
    have h := no θ
    change 0 ≤ inner ℝ u (m - φ θ)
    rw [real_inner_comm,inner_sub_left]
    change inner ℝ (φ θ-m) u ≤ 0 at h
    rw [inner_sub_left] at h
    linarith
  have mean : (∫ θ, m - φ θ ∂μ) = 0 := by
    rw [integral_sub (integrable_const m) integrable]
    simp [m]
  have zero : (∫ θ, f θ ∂μ) = 0 := by
    change (∫ θ, dual (m - φ θ) ∂μ) = 0
    rw [dual.integral_comp_comm ci,mean,map_zero]
  have ae := (integral_eq_zero_iff_of_nonneg positive fi).mp zero
  have all : f = fun _ => 0 := (fc.ae_eq_iff_eq μ continuous_const).mp ae
  apply hu
  apply faithful u (inner ℝ m u)
  intro θ
  have eq := congrFun all θ
  dsimp [f] at eq
  rw [real_inner_comm,inner_sub_left] at eq
  exact (sub_eq_zero.mp eq).symm

variable [Nonempty Θ]

/-- A compact sphere chooses finitely many actual source points. An
extra original point keeps the index set nonempty in dimension zero. -/
theorem exists_finite_centered_moment_menu (v : Θ → V)
    (sign : ∀ u : V, u ≠ 0 → ∃ θ, 0 < inner ℝ (v θ) u) :
    ∃ (N : ℕ) (hN : 0 < N) (node : Fin N → Θ),
      ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v (node i)) u := by
  classical
  let O : Θ → Set V := fun θ => {u | 0 < inner ℝ (v θ) u}
  have op (θ : Θ) : IsOpen (O θ) :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have cover : sphere (0 : V) 1 ⊆ ⋃ θ, O θ := by
    intro u hu
    have un := mem_sphere_zero_iff_norm.mp hu
    have une : u ≠ 0 := by intro he; simp [he] at un
    obtain ⟨θ,hit⟩ := sign u une
    exact mem_iUnion.mpr ⟨θ,hit⟩
  obtain ⟨s,all⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover O op cover
  let θ₀ : Θ := Classical.choice inferInstance
  let t := insert θ₀ s
  letI : Nonempty t := ⟨⟨θ₀,Finset.mem_insert_self _ _⟩⟩
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  refine ⟨Fintype.card t,Fintype.card_pos,fun i => (e.symm i).val,?_⟩
  intro u hu
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let unit := (‖u‖⁻¹ : ℝ) • u
  have normUnit : ‖unit‖ = 1 := by
    simp [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne']
  obtain ⟨θ,hθ,hit⟩ := mem_iUnion₂.mp (all (mem_sphere_zero_iff_norm.mpr normUnit))
  let a : t := ⟨θ,Finset.mem_insert_of_mem hθ⟩
  refine ⟨e a,?_⟩
  have h : 0 < ‖u‖⁻¹ * inner ℝ (v θ) u := by
    simpa only [O,mem_setOf_eq,unit,real_inner_smul_right] using hit
  have h' : 0 < inner ℝ (v θ) u := (mul_pos_iff_of_pos_left (inv_pos.mpr hn)).mp h
  simpa only [e.symm_apply_apply] using h'

end Centered

section Weights

variable {«ι» V : Type*} [Fintype «ι»] [Nonempty «ι»]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The selected weights are computed from the selected evaluations,
after all representatives have been chosen. -/
def centeredMomentMass (v : «ι» → V) : ℝ :=
  ∑ i, Real.exp (inner ℝ (v i) (matrixExponentialMomentInverse v 0))

def centeredMomentWeight (v : «ι» → V) (i : «ι») : ℝ :=
  Real.exp (inner ℝ (v i) (matrixExponentialMomentInverse v 0)) / centeredMomentMass v

theorem centeredMomentMass_pos (v : «ι» → V) : 0 < centeredMomentMass v :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem centeredMomentWeight_pos (v : «ι» → V) (i : «ι») : 0 < centeredMomentWeight v i :=
  div_pos (Real.exp_pos _) (centeredMomentMass_pos v)

theorem centeredMomentWeight_total (v : «ι» → V) : ∑ i, centeredMomentWeight v i = 1 := by
  simp only [centeredMomentWeight,← Finset.sum_div]
  exact div_self (centeredMomentMass_pos v).ne'

theorem centeredMomentWeight_zero (v : «ι» → V)
    (sign : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u) :
    ∑ i, centeredMomentWeight v i • v i = 0 := by
  have zero : (∑ i, Real.exp (inner ℝ (v i) (matrixExponentialMomentInverse v 0)) • v i) = 0 :=
    matrixExponentialMomentInverse_moment v sign 0
  calc
    _ = (centeredMomentMass v)⁻¹ •
        (∑ i, Real.exp (inner ℝ (v i) (matrixExponentialMomentInverse v 0)) • v i) := by
      simp only [Finset.smul_sum,centeredMomentWeight,div_eq_mul_inv,smul_smul,mul_comm]
    _ = 0 := by rw [zero,smul_zero]

/-- The Hessian is built from these actual evaluations. It supplies an
explicit right inverse of the centered moment map. -/
def centeredMomentSolve (v : «ι» → V) (y : V) (i : «ι») : ℝ :=
  inner ℝ (v i) ((matrixExponentialHessian v 0).inverse y)

theorem centeredMomentSolve_read (v : «ι» → V)
    (sign : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u) (y : V) :
    ∑ i, centeredMomentSolve v y i • v i = y := by
  have gram (u : V) : matrixExponentialHessian v 0 u =
      ∑ i, inner ℝ (v i) u • v i := by
    simp [matrixExponentialHessian,ContinuousLinearMap.sum_apply,InnerProductSpace.rankOne_apply]
  rw [show (∑ i, centeredMomentSolve v y i • v i) =
    matrixExponentialHessian v 0 ((matrixExponentialHessian v 0).inverse y) from (gram _).symm]
  exact (matrixExponentialHessian_isInvertible v sign 0).self_apply_inverse y

/-- Remove the mass of the moment solve using the same positive
zero-moment vector. The augmented moment matrix therefore has full row
rank; this is a consequence of the actual centered evaluations. -/
theorem centered_augmented_moments_surjective (v : «ι» → V)
    (sign : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u) :
    Function.Surjective (fun a : «ι» → ℝ => (∑ i, a i, ∑ i, a i • v i)) := by
  rintro ⟨mass,y⟩
  let a := centeredMomentSolve v y
  let total := ∑ i, a i
  let w := centeredMomentWeight v
  refine ⟨fun i => a i + (mass-total)*w i,?_⟩
  apply Prod.ext
  · simp only [Finset.sum_add_distrib,← Finset.mul_sum,centeredMomentWeight_total,w,total]
    ring
  · simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
    rw [centeredMomentSolve_read v sign y,centeredMomentWeight_zero v sign,smul_zero,add_zero]

end Weights

section Rules

variable {Θ V : Type*} [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A rule on the original source and original moment integral. The
normalization remains visible for arbitrary subsequent observation rows. -/
structure PositiveMomentRule (μ : Measure Θ) (φ : Θ → V) (N : ℕ) where
  node : Fin N → Θ
  weight : Fin N → ℝ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1
  moment : ∑ i, weight i • φ (node i) = ∫ θ, φ θ ∂μ

def positiveMomentRule (μ : Measure Θ) (φ : Θ → V) {N : ℕ} (hN : 0 < N)
    (node : Fin N → Θ)
    (sign : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (φ (node i) - ∫ θ, φ θ ∂μ) u) :
    PositiveMomentRule μ φ N := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let m := ∫ θ, φ θ ∂μ
  let v := fun i => φ (node i) - m
  let w := centeredMomentWeight v
  refine ⟨node,w,centeredMomentWeight_pos v,centeredMomentWeight_total v,?_⟩
  have zero := centeredMomentWeight_zero v sign
  change (∑ i, w i • (φ (node i) - m)) = 0 at zero
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,centeredMomentWeight_total,one_smul,w] at zero
  exact sub_eq_zero.mp zero

theorem PositiveMomentRule.weight_le_one {μ : Measure Θ} {φ : Θ → V} {N : ℕ}
    (R : PositiveMomentRule μ φ N) (i : Fin N) : R.weight i ≤ 1 := by
  rw [← R.total]
  exact Finset.single_le_sum (fun j _ => (R.positive j).le) (Finset.mem_univ i)

variable [TopologicalSpace Θ] [Nonempty Θ]

/-- The count and open strata are fixed from the original moment map
and law. Every tuple of points admitted by these strata has a positive
exact rule and a surjective augmented evaluation map. -/
theorem exists_fixed_positive_moment_strata (μ : Measure Θ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (φ : Θ → V) (continuous : Continuous φ)
    (integrable : Integrable φ μ) (faithful : AffineMomentFaithful φ) :
    ∃ (N : ℕ) (hN : 0 < N) (center : Fin N → Θ) (stratum : Fin N → Set Θ),
      (∀ i, IsOpen (stratum i) ∧ center i ∈ stratum i) ∧
      ∀ node : Fin N → Θ, (∀ i, node i ∈ stratum i) →
        ∃ R : PositiveMomentRule μ φ N, R.node = node ∧
          Function.Surjective (fun a : Fin N → ℝ => (∑ i, a i, ∑ i, a i • φ (node i))) := by
  classical
  let m := ∫ θ, φ θ ∂μ
  let v := fun θ => φ θ - m
  obtain ⟨N,hN,center,sign⟩ := exists_finite_centered_moment_menu v
    (centered_moments_positive μ φ continuous integrable faithful)
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨ε,r,hε,hr,stable⟩ := finite_positive_span_stable (v ∘ center)
    (fun u hu => by simpa only [Function.comp_apply,real_inner_comm] using sign u hu)
  let U := fun i => {θ | ‖φ θ - φ (center i)‖ < ε}
  have op (i) : IsOpen (U i) := isOpen_lt (continuous.sub continuous_const).norm continuous_const
  have base (i) : center i ∈ U i := by simpa [U] using hε
  refine ⟨N,hN,center,U,fun i => ⟨op i,base i⟩,?_⟩
  intro node inside
  have perturb (i) : ‖v (node i) - (v ∘ center) i‖ ≤ ε := by
    have h : ‖φ (node i)-φ (center i)‖ ≤ ε :=
      (show ‖φ (node i)-φ (center i)‖ < ε from inside i).le
    have equal : v (node i) - (v ∘ center) i = φ (node i) - φ (center i) := by
      dsimp [v]
      abel
    rwa [equal]
  have margin := (stable (v ∘ node) perturb).1
  have sign' (u : V) (hu : u ≠ 0) : ∃ i, 0 < inner ℝ (v (node i)) u := by
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have normUnit : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne']
    obtain ⟨i,hi⟩ := margin _ normUnit
    refine ⟨i,?_⟩
    have pos : 0 < inner ℝ ((‖u‖⁻¹ : ℝ) • u) (v (node i)) := hr.trans_le hi
    rw [real_inner_smul_left,real_inner_comm] at pos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hn)).mp pos
  refine ⟨positiveMomentRule μ φ hN node sign',rfl,?_⟩
  rintro ⟨a,y⟩
  obtain ⟨weights,eq⟩ := centered_augmented_moments_surjective (v ∘ node) sign' (a,y-a • m)
  have hm : (∑ i, weights i) = a := congrArg Prod.fst eq
  have hy : (∑ i, weights i • v (node i)) = y-a • m := congrArg Prod.snd eq
  refine ⟨weights,Prod.ext hm ?_⟩
  change (∑ i, weights i • (φ (node i)-m)) = y-a • m at hy
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hm] at hy
  change (∑ i, weights i • φ (node i)) = y
  have cancelled := congrArg (fun z : V => z + a • m) hy
  simpa only [sub_add_cancel] using cancelled

end Rules

section GoodNodes

variable {Θ V : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [Nonempty Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem finite_positive_moment_floor {N : ℕ} (b : Fin N → ℝ) (pos : ∀ i, 0 < b i) :
    ∃ a > 0, ∀ i, a ≤ b i := by
  classical
  have finite (s : Finset (Fin N)) : ∃ a > 0, ∀ i ∈ s, a ≤ b i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a,ha,below⟩ := ih
      refine ⟨min (b i) a,lt_min (pos i) ha,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (below j hj)
  obtain ⟨a,ha,below⟩ := finite Finset.univ
  exact ⟨a,ha,fun i => below i (Finset.mem_univ i)⟩

/-- The early fixed strata have a common positive mass reserve. A later
bad set smaller than that reserve misses a point in every stratum. -/
theorem fixed_strata_good_nodes (μ : Measure Θ) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {N : ℕ} (U : Fin N → Set Θ) (openU : ∀ i, IsOpen (U i)) (nonempty : ∀ i, (U i).Nonempty) :
    ∃ η > 0, ∀ bad : Set Θ, μ bad ≤ ENNReal.ofReal η →
      ∃ node : Fin N → Θ, ∀ i, node i ∈ U i ∧ node i ∉ bad := by
  classical
  let b := fun i => (μ (U i)).toReal / 2
  have pos (i) : 0 < b i := half_pos (ENNReal.toReal_pos
    ((openU i).measure_pos μ (nonempty i)).ne' (measure_ne_top μ _))
  obtain ⟨η,hη,le⟩ := finite_positive_moment_floor b pos
  refine ⟨η,hη,?_⟩
  intro bad small
  have one (i) : ∃ θ ∈ U i, θ ∉ bad := by
    by_contra! all
    have sub : U i ⊆ bad := all
    have less : ENNReal.ofReal η < μ (U i) := by
      apply (ENNReal.ofReal_lt_iff_lt_toReal hη.le (measure_ne_top μ _)).mpr
      have positive := ENNReal.toReal_pos ((openU i).measure_pos μ (nonempty i)).ne' (measure_ne_top μ _)
      exact (le i).trans_lt (half_lt_self positive)
    exact (not_lt_of_ge ((measure_mono sub).trans small)) less
  choose node inside good using one
  exact ⟨node,fun i => ⟨inside i,good i⟩⟩

/-- Both the number of labels and their original-source strata precede
every spectral test and its threshold. The weights are recomputed from
the chosen good tuple, preserving mass and every requested moment. -/
theorem exists_fixed_spectral_moment_rule (μ : Measure Θ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (φ : Θ → V) (continuous : Continuous φ)
    (integrable : Integrable φ μ) (faithful : AffineMomentFaithful φ) :
    ∃ (N : ℕ) (hN : 0 < N) (stratum : Fin N → Set Θ),
      (∀ i, IsOpen (stratum i) ∧ (stratum i).Nonempty) ∧
      ∀ (I : Type*) [Fintype I] (Φ : I → Θ → ℝ) (price : I → ℝ),
        (∀ i, 0 ≤ price i) →
        (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i,
          μ (spectralFailure (Φ i) ε) ≤ ENNReal.ofReal (price i*ε)) →
        ∃ ε > 0, ε ≤ 1 ∧ ∃ R : PositiveMomentRule μ φ N,
          (∀ j, R.node j ∈ stratum j) ∧ ∀ j i, SpectralSeparated (Φ i (R.node j)) ε := by
  classical
  obtain ⟨N,hN,center,U,openU,rules⟩ := exists_fixed_positive_moment_strata μ φ continuous integrable faithful
  obtain ⟨η,hη,nodes⟩ := fixed_strata_good_nodes μ U (fun i => (openU i).1) (fun i => ⟨center i,(openU i).2⟩)
  refine ⟨N,hN,U,fun i => ⟨(openU i).1,⟨center i,(openU i).2⟩⟩,?_⟩
  intro I _ Φ price nonnegative bound
  let B := ∑ i, price i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => nonnegative i)
  let ε := min 1 (η/(B+1))
  have he : 0 < ε := lt_min one_pos (div_pos hη (by positivity))
  have he1 : ε ≤ 1 := min_le_left _ _
  have paid : B*ε ≤ η := by
    have h := (le_div_iff₀ (show 0 < B+1 by positivity)).mp (min_le_right 1 (η/(B+1)))
    change ε*(B+1) ≤ η at h
    nlinarith
  let bad := ⋃ i, spectralFailure (Φ i) ε
  have small : μ bad ≤ ENNReal.ofReal η :=
    (finite_spectral_failure_bound μ Φ price nonnegative he.le (bound ε he.le he1)).trans
      (ENNReal.ofReal_le_ofReal paid)
  obtain ⟨node,inside⟩ := nodes bad small
  obtain ⟨R,eq,_⟩ := rules node (fun i => (inside i).1)
  refine ⟨ε,he,he1,R,?_,?_⟩
  · simpa only [eq] using fun i => (inside i).1
  · intro j i
    rw [eq]
    apply spectralSeparated_of_not_failure
    intro hit
    exact (inside j).2 (mem_iUnion.mpr ⟨i,hit⟩)

end GoodNodes

section Approximation

variable {Θ V B : Type*} [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {φ : Θ → V} {N : ℕ}

/-- Exactness on the actual finite moment space includes the mass row. -/
theorem PositiveMomentRule.affine_exact (R : PositiveMomentRule μ φ N)
    (L : V →L[ℝ] B) (c : B) (hi : Integrable φ μ) :
    (∑ i, R.weight i • (c + L (φ (R.node i)))) = ∫ θ, c + L (φ θ) ∂μ := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have linear : (∑ i, R.weight i • L (φ (R.node i))) = L (∫ θ, φ θ ∂μ) := by
    rw [← R.moment]
    simp only [map_sum,map_smul]
  rw [integral_add (integrable_const c) (L.integrable_comp hi),L.integral_comp_comm hi]
  simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,R.total,one_smul,linear]
  simp

/-- An error in a Banach observation row is charged twice, once for
the exact positive rule and once for the original probability integral.
The constant does not depend on the number or placement of its nodes. -/
theorem PositiveMomentRule.error_of_affine_approximation (R : PositiveMomentRule μ φ N)
    (L : V →L[ℝ] B) (c : B) (f : Θ → B) (hi : Integrable φ μ) (hf : Integrable f μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (close : ∀ θ, ‖f θ - (c+L (φ θ))‖ ≤ δ) :
    ‖(∑ i, R.weight i • f (R.node i)) - ∫ θ, f θ ∂μ‖ ≤ 2*δ := by
  let p := fun θ => c + L (φ θ)
  have hp : Integrable p μ := (integrable_const c).add (L.integrable_comp hi)
  let err := fun θ => f θ - p θ
  have decompose : (∑ i, R.weight i • f (R.node i)) - ∫ θ, f θ ∂μ =
      (∑ i, R.weight i • err (R.node i)) - ∫ θ, err θ ∂μ := by
    rw [integral_sub hf hp]
    simp only [err,smul_sub,Finset.sum_sub_distrib]
    rw [R.affine_exact L c hi]
    abel
  have finite : ‖∑ i, R.weight i • err (R.node i)‖ ≤ δ := by
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ i, R.weight i * ‖err (R.node i)‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (R.positive i)]
      _ ≤ ∑ i, R.weight i * δ := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (close (R.node i)) (R.positive i).le)
      _ = δ := by rw [← Finset.sum_mul,R.total,one_mul]
  have integral : ‖∫ θ, err θ ∂μ‖ ≤ δ := by
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (C := δ) (.of_forall close))
  rw [decompose]
  exact (norm_sub_le _ _).trans (by linarith)

/-- All compact observation rows may use one rule: the rule depends on
the moment evaluations alone, not on the selected observation or its
derivative order. The approximation hypothesis can be discharged by a
Taylor polynomial in those moments. -/
theorem PositiveMomentRule.uniform_observation_error {Γ : Type*}
    (R : PositiveMomentRule μ φ N) (K : Set Γ) (f : Γ → Θ → B)
    (linear : Γ → V →L[ℝ] B) (constant : Γ → B) (hi : Integrable φ μ)
    (hf : ∀ p ∈ K, Integrable (f p) μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (close : ∀ p ∈ K, ∀ θ, ‖f p θ - (constant p+linear p (φ θ))‖ ≤ δ) :
    ∀ p ∈ K, ‖(∑ i, R.weight i • f p (R.node i)) - ∫ θ, f p θ ∂μ‖ ≤ 2*δ := by
  intro p hp
  exact R.error_of_affine_approximation (linear p) (constant p) (f p) hi (hf p hp) hδ (close p hp)

end Approximation
end CriticalEmbedding.Endpoint
end
