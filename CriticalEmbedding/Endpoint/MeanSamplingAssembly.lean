import CriticalEmbedding.Endpoint.MeanKernelCompatibility
import CriticalEmbedding.Endpoint.MeanFourierAssembly
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import CriticalEmbedding.Convergence.Smoothing.TensorJetEvaluation
import GlobalEmbedding.Offline.CompactParametricIntegral
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite simultaneous sampling of physical mean tensors

The parameter space describes material sites or normalized angular marks.
One finite measurable partition, with its actual cell masses, is chosen
after the compact observation sets, all observed jet orders and a positive
error allowance. Its physical positions are global fields and are held
fixed under observation derivatives. Labels, including resonant ones,
remain present in the Fourier residual.
-/

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1

variable {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The sets are disjoint even if the original metric balls overlap.
Every mark belongs to exactly one cell. Centres and later representative
marks are separate so that all choices in a sufficiently small ball
obey the same quadrature estimate. -/
structure MeanSamplingCells (Θ : Type*) [MetricSpace Θ] [MeasurableSpace Θ] (r : ℝ) where
  count : ℕ
  origin : Fin count → Θ
  cell : Fin count → Set Θ
  measurable : ∀ i, MeasurableSet (cell i)
  partition : ∀ x, ∃! i, x ∈ cell i
  close : ∀ i x, x ∈ cell i → dist x (origin i) < r

theorem exists_meanSamplingCells (r : ℝ) (hr : 0 < r) : Nonempty (MeanSamplingCells Θ r) := by
  classical
  obtain ⟨net, _, finite, covers⟩ := (isCompact_univ : IsCompact (univ : Set Θ)).finite_cover_balls hr
  letI : Fintype net := finite.fintype
  let N := Fintype.card net
  let c : Fin N → Θ := fun i ↦ ((Fintype.equivFin net).symm i).val
  have cover (x : Θ) : ∃ i, x ∈ Metric.ball (c i) r := by
    obtain ⟨b,hb'⟩ := Set.mem_iUnion.mp (covers (Set.mem_univ x))
    obtain ⟨hb,h⟩ := Set.mem_iUnion.mp hb'
    exact ⟨Fintype.equivFin net ⟨b,hb⟩, by simpa [c] using h⟩
  let S := fun i : Fin N ↦ Metric.ball (c i) r \ ⋃ j : {j : Fin N // j < i}, Metric.ball (c j.val) r
  refine ⟨⟨N, c, S, fun i ↦ Metric.isOpen_ball.measurableSet.diff
    (MeasurableSet.iUnion (fun j ↦ Metric.isOpen_ball.measurableSet)), ?_, fun _ _ hx ↦ hx.1⟩⟩
  intro x
  let hits := Finset.univ.filter (fun i ↦ x ∈ Metric.ball (c i) r)
  obtain ⟨j,hj⟩ := cover x
  have hn : hits.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let first := hits.min' hn
  have hf : first ∈ hits := Finset.min'_mem _ _
  have earlier : ∀ {l}, l ∈ hits → first ≤ l := fun hl ↦ Finset.min'_le _ _ hl
  refine ⟨first, ⟨(Finset.mem_filter.mp hf).2, ?_⟩, ?_⟩
  · rintro h
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
    exact (not_lt_of_ge (earlier (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))) l.property
  · intro l hl
    have hle := earlier (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.1⟩)
    by_contra hne
    have hlt : first < l := lt_of_le_of_ne hle (Ne.symm hne)
    exact hl.2 (Set.mem_iUnion.mpr ⟨⟨first, hlt⟩, (Finset.mem_filter.mp hf).2⟩)

namespace MeanSamplingCells

variable {r : ℝ} (P : MeanSamplingCells Θ r) (μ : Measure Θ) [IsFiniteMeasure μ]

def weight (i : Fin P.count) : ℝ := μ.real (P.cell i)

theorem weight_nonneg (i : Fin P.count) : 0 ≤ P.weight μ i := ENNReal.toReal_nonneg

def sum (pick : Fin P.count → Θ) (f : Θ → B) : B := ∑ j, P.weight μ j • f (pick j)

private def step (value : Fin P.count → B) (x : Θ) : B :=
  ∑ i, (P.cell i).indicator (fun _ ↦ value i) x

private theorem step_at (value : Fin P.count → B) {i : Fin P.count} {x : Θ} (hx : x ∈ P.cell i) :
    P.step value x = value i := by
  classical
  have unique (j : Fin P.count) (hj : x ∈ P.cell j) : j = i := (P.partition x).unique hj hx
  unfold step
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun h ↦ hji (unique j h)) _
  · simp

private theorem step_integrable (value : Fin P.count → B) : Integrable (P.step value) μ :=
  integrable_finsetSum Finset.univ (fun i _ ↦ (integrable_const _).indicator (P.measurable i))

private theorem integral_step (value : Fin P.count → B) :
    (∫ x, P.step value x ∂μ) = ∑ i, P.weight μ i • value i := by
  change (∫ x, ∑ i, (P.cell i).indicator (fun _ ↦ value i) x ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun i _ ↦ (integrable_const _).indicator (P.measurable i))]
  simp only [integral_indicator_const _ (P.measurable _), weight]

theorem sum_weights : ∑ i, P.weight μ i = μ.real univ := by
  have h (x : Θ) : P.step (fun _ ↦ (1 : ℝ)) x = 1 := by
    obtain ⟨i,hi,_⟩ := P.partition x
    exact P.step_at _ hi
  have integral := P.integral_step μ (fun _ ↦ (1 : ℝ))
  simpa only [h, integral_const, smul_eq_mul, mul_one] using integral.symm

/-- A bound on oscillation over pairs of nearby parameters prices the
actual weighted sum, including arbitrary allowed choices of representatives.
The error uses the mass of this particular law. -/
theorem sum_sub_integral_le (pick : Fin P.count → Θ) (chooseClose : ∀ i, dist (pick i) (P.origin i) < r)
    (f : Θ → B) (hf : Integrable f μ) (tol : ℝ)
    (osc : ∀ x y, dist x y < 2*r → ‖f x - f y‖ ≤ tol) :
    ‖P.sum μ pick f - ∫ x, f x ∂μ‖ ≤ tol * μ.real univ := by
  rw [sum, ← P.integral_step μ (fun i ↦ f (pick i)), ← integral_sub (P.step_integrable μ _) hf]
  apply norm_integral_le_of_norm_le_const
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨i,hi,_⟩ := P.partition x
  rw [P.step_at _ hi]
  apply osc
  calc
    dist (pick i) x ≤ dist (pick i) (P.origin i) + dist (P.origin i) x := dist_triangle _ _ _
    _ < 2*r := by linarith [chooseClose i, P.close i x hi, dist_comm (P.origin i) x]

end MeanSamplingCells

/-- A jointly continuous finite family of actual observation jets.
The extra derivative is used to differentiate the angular integral on
an open neighbourhood of the closed window. -/
structure NativeMeanObservation (Θ X B : Type*) [TopologicalSpace Θ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B] (m : ℕ) where
  domain : Set X
  openDomain : IsOpen domain
  window : Set X
  compact : IsCompact window
  inside : window ⊆ domain
  field : Θ → X → B
  regular : ∀ θ, ContDiffOn ℝ ∞ (field θ) domain
  joint : ∀ k ≤ m+1, ContinuousOn (fun p : X × Θ ↦ iteratedFDeriv ℝ k (field p.2) p.1) (domain ×ˢ univ)

namespace NativeMeanObservation

variable {m : ℕ} (A : NativeMeanObservation Θ X B m)

def mean (μ : Measure Θ) (x : X) : B := ∫ θ, A.field θ x ∂μ

def jet (k : ℕ) (x : X) (θ : Θ) := iteratedFDeriv ℝ k (A.field θ) x

private theorem slice {V : Type*} [TopologicalSpace V] {f : X × Θ → V}
    (h : ContinuousOn f (A.domain ×ˢ univ)) {x : X} (hx : x ∈ A.domain) : Continuous fun θ ↦ f (x, θ) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hx, trivial⟩)

private theorem int_of_cont (μ : Measure Θ) [IsFiniteMeasure μ] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Θ → V} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem jet_integrable (μ : Measure Θ) [IsFiniteMeasure μ] (k : ℕ) (hk : k ≤ m+1) {x : X} (hx : x ∈ A.domain) :
    Integrable (A.jet k x) μ := int_of_cont μ (A.slice (A.joint k hk) hx)

/-- Compact angular support gives a local uniform dominating bound on
the derivative. The result identifies the true differentiated integral. -/
private theorem jetIntegral_derivative (μ : Measure Θ) [IsFiniteMeasure μ] (k : ℕ) (hk : k ≤ m)
    {z : X} (hz : z ∈ A.domain) :
    HasFDerivAt (fun y ↦ ∫ θ, A.jet k y θ ∂μ)
      (∫ θ, fderiv ℝ (iteratedFDeriv ℝ k (A.field θ)) z ∂μ) z := by
  let der := fun p : X × Θ ↦ fderiv ℝ (iteratedFDeriv ℝ k (A.field p.2)) p.1
  let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ X) B
  have hd : ContinuousOn der (A.domain ×ˢ univ) :=
    curry.continuous.comp_continuousOn (A.joint (k+1) (by omega))
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp (A.openDomain.mem_nhds hz)
  let K := Metric.closedBall z (s/2)
  have inside : K ⊆ A.domain := fun y hy ↦ sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
  have compact : IsCompact (K ×ˢ (univ : Set Θ)) := (isCompact_closedBall z (s/2)).prod isCompact_univ
  have normCont : ContinuousOn (fun w : X × Θ ↦
      ‖iteratedFDeriv ℝ (k+1) (A.field w.2) w.1‖) (K ×ˢ univ) :=
    (A.joint (k+1) (by omega)).norm.mono (Set.prod_mono inside Set.Subset.rfl)
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn normCont
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := K)
    (F := fun y θ ↦ A.jet k y θ) (F' := fun y θ ↦ der (y,θ))
    (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds z (half_pos hs))
  · filter_upwards [A.openDomain.mem_nhds hz] with y hy
    exact (A.jet_integrable μ k (by omega) hy).aestronglyMeasurable
  · exact A.jet_integrable μ k (by omega) hz
  · exact (int_of_cont μ (A.slice hd hz)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro θ y hy
    calc
      ‖der (y,θ)‖ = ‖iteratedFDeriv ℝ (k+1) (A.field θ) y‖ :=
        curry.norm_map (iteratedFDeriv ℝ (k+1) (A.field θ) y)
      _ ≤ C := by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hC (y,θ) ⟨hy,trivial⟩
  · exact integrable_const C
  · apply Filter.Eventually.of_forall
    intro θ y hy
    have smooth := (A.regular θ).contDiffAt (A.openDomain.mem_nhds (inside hy))
    have order : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
    exact (smooth.differentiableAt_iteratedFDeriv (m := k) order).hasFDerivAt

theorem mean_jet (μ : Measure Θ) [IsFiniteMeasure μ] (k : ℕ) (hk : k ≤ m+1) {z : X} (hz : z ∈ A.domain) :
    iteratedFDeriv ℝ k (A.mean μ) z = ∫ θ, A.jet k z θ ∂μ := by
  induction k generalizing z with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ X B).symm
    exact (L.toContinuousLinearEquiv.integral_comp_comm (fun θ ↦ A.field θ z)).symm
  | succ k ih =>
    letI : NormedAddCommGroup (X →L[ℝ] X [×k]→L[ℝ] B) :=
      ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (X →L[ℝ] X [×k]→L[ℝ] B) :=
      ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ)
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ X) B).symm
    have germ : iteratedFDeriv ℝ k (A.mean μ) =ᶠ[𝓝 z] (fun y ↦ ∫ θ, A.jet k y θ ∂μ) := by
      filter_upwards [A.openDomain.mem_nhds hz] with y hy
      exact ih (by omega) hy
    have d := (A.jetIntegral_derivative μ k (by omega) hz).congr_of_eventuallyEq germ
    change L (fderiv ℝ (iteratedFDeriv ℝ k (A.mean μ)) z) = _
    rw [d.fderiv]
    exact (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := X →L[ℝ] X [×k]→L[ℝ] B) (F := X [×(k+1)]→L[ℝ] B) L.toContinuousLinearEquiv
      (fun θ ↦ fderiv ℝ (iteratedFDeriv ℝ k (A.field θ)) z)).symm

theorem mean_regular (μ : Measure Θ) [IsFiniteMeasure μ] : ContDiffOn ℝ m (A.mean μ) A.domain := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn A.openDomain.uniqueDiffOn).2
  have diff (k : ℕ) (hk : k ≤ m) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k (A.mean μ) A.domain) A.domain := by
    intro z hz
    have germ : iteratedFDerivWithin ℝ k (A.mean μ) A.domain =ᶠ[𝓝 z] (fun y ↦ ∫ θ, A.jet k y θ ∂μ) := by
      filter_upwards [A.openDomain.mem_nhds hz] with y hy
      exact (iteratedFDerivWithin_of_isOpen k A.openDomain hy).trans (A.mean_jet μ k (by omega) hy)
    exact ((A.jetIntegral_derivative μ k hk hz).congr_of_eventuallyEq germ).differentiableAt.differentiableWithinAt
  exact ⟨fun k hk ↦ (diff k hk).continuousOn, fun k hk ↦ diff k hk.le⟩

end NativeMeanObservation

namespace MeanSamplingCells

variable {r : ℝ} (P : MeanSamplingCells Θ r) (μ : Measure Θ) [IsFiniteMeasure μ]

def sampled {m : ℕ} (pick : Fin P.count → Θ) (A : NativeMeanObservation Θ X B m) (x : X) : B :=
  P.sum μ pick (fun θ ↦ A.field θ x)

theorem sampled_regular {m : ℕ} (pick : Fin P.count → Θ) (A : NativeMeanObservation Θ X B m) :
    ContDiffOn ℝ ∞ (P.sampled μ pick A) A.domain :=
  ContDiffOn.sum (s := Finset.univ) (fun j _ ↦ (A.regular (pick j)).const_smul (P.weight μ j))

theorem sampled_jet {m : ℕ} (pick : Fin P.count → Θ) (A : NativeMeanObservation Θ X B m)
    (k : ℕ) {x : X} (hx : x ∈ A.domain) :
    iteratedFDeriv ℝ k (P.sampled μ pick A) x = P.sum μ pick (A.jet k x) := by
  have reg (i : Fin P.count) : ContDiffAt ℝ k (A.field (pick i)) x :=
    ((A.regular _).contDiffAt (A.openDomain.mem_nhds hx)).of_le (by simp)
  unfold sampled sum
  rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ (reg j).const_smul (P.weight μ j))]
  apply Finset.sum_congr rfl
  intro j _
  exact iteratedFDeriv_const_smul_apply' (reg j)

end MeanSamplingCells

private theorem common_sampling_radius {«ι» : Type*} (s : Finset «ι») (R : «ι» → ℝ) (pos : ∀ i, 0 < R i) :
    ∃ d > 0, ∀ i ∈ s, d ≤ R i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,hd,below⟩ := ih
    refine ⟨min (R i) d, lt_min (pos i) hd, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (below j hj)

variable {Γ «ι» : Type*} [PseudoMetricSpace Γ] [CompactSpace Γ] [Fintype «ι»]

/-- The continuous family of currently admitted inputs may still be
selected after the sample. Compactness is required of this actual
parameter family and its observation windows as a whole. -/
structure MaterialObservationFamily (Γ «ι» Θ X B : Type*) [TopologicalSpace Γ] [TopologicalSpace Θ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B] (m : ℕ) where
  atInput : Γ → «ι» → NativeMeanObservation Θ X B m
  window : «ι» → Set X
  compact : ∀ b, IsCompact (window b)
  inside : ∀ p b, window b ⊆ (atInput p b).domain
  uniformJets : ∀ b k, k ≤ m → ContinuousOn (fun t : (Γ × X) × Θ ↦
    iteratedFDeriv ℝ k ((atInput t.1.1 b).field t.2) t.1.2) ((univ ×ˢ window b) ×ˢ univ)

variable {m : ℕ}

/-- One fixed weighted sample controls all material inputs, charts and
native tensor derivatives through the given order. The finite cells
are chosen before their nodes and before the eventual material input. -/
theorem exists_simultaneous_mean_sample (A : MaterialObservationFamily Γ «ι» Θ X B m)
    (μ : Measure Θ) [IsFiniteMeasure μ] (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ r > 0, ∃ P : MeanSamplingCells Θ r, ∀ pick : Fin P.count → Θ,
      (∀ i, dist (pick i) (P.origin i) < r) → ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m,
      δ^k * ‖iteratedFDeriv ℝ k (P.sampled μ pick (A.atInput p b) - (A.atInput p b).mean μ) z‖ ≤ ε := by
  classical
  let mass := μ.real univ
  have hm : 0 ≤ mass := ENNReal.toReal_nonneg
  let tol := fun k : ℕ ↦ ε / ((1 + δ^k) * (1+mass))
  have ht (k) : 0 < tol k := by dsimp [tol]; positivity
  have rad (i : «ι» × Fin (m+1)) : ∃ s > 0, ∀ p, ∀ z ∈ A.window i.1, ∀ θ θ' : Θ, dist θ θ' < s →
      ‖(A.atInput p i.1).jet i.2.val z θ - (A.atInput p i.1).jet i.2.val z θ'‖ ≤ tol i.2.val := by
    have K := ((isCompact_univ : IsCompact (univ : Set Γ)).prod (A.compact i.1)).prod
      (isCompact_univ : IsCompact (univ : Set Θ))
    obtain ⟨s,hs,osc⟩ := Metric.uniformContinuousOn_iff.mp
      (K.uniformContinuousOn_of_continuous (A.uniformJets i.1 i.2.val (by omega))) _ (ht _)
    refine ⟨s,hs,?_⟩
    intro p z hz θ θ' h
    have closeEnough : dist ((p,z),θ) ((p,z),θ') < s := by simpa [Prod.dist_eq] using h
    simpa only [dist_eq_norm,NativeMeanObservation.jet] using (osc ((p,z),θ) ⟨⟨trivial,hz⟩,trivial⟩
      ((p,z),θ') ⟨⟨trivial,hz⟩,trivial⟩ closeEnough).le
  choose R hR bound using rad
  obtain ⟨d,hd,small⟩ := common_sampling_radius Finset.univ R hR
  obtain ⟨P⟩ := exists_meanSamplingCells (Θ := Θ) (d/2) (by linarith)
  refine ⟨d/2,by linarith,P,?_⟩
  intro pick admissible p b z hz k hk
  let a := A.atInput p b
  let j : «ι» × Fin (m+1) := (b,⟨k,by omega⟩)
  have hdom : z ∈ a.domain := A.inside p b hz
  have point (x y : Θ) (hxy : dist x y < 2*(d/2)) : ‖a.jet k z x - a.jet k z y‖ ≤ tol k :=
    bound j p z hz x y (lt_of_lt_of_le (by linarith : dist x y < d) (small j (Finset.mem_univ _)))
  have hq := P.sum_sub_integral_le μ pick admissible (a.jet k z) (a.jet_integrable μ k (by omega) hdom)
    (tol k) point
  rw [iteratedFDeriv_sub_apply (((P.sampled_regular μ pick a).contDiffAt
    (a.openDomain.mem_nhds hdom)).of_le (by simp)) (((a.mean_regular μ).contDiffAt
    (a.openDomain.mem_nhds hdom)).of_le (by exact_mod_cast hk)), P.sampled_jet μ pick a k hdom,
    a.mean_jet μ k (by omega) hdom]
  calc
    _ ≤ δ^k * (tol k * mass) := mul_le_mul_of_nonneg_left hq (pow_nonneg hδ _)
    _ ≤ ε := by
      have hd' : 0 < (1+δ^k)*(1+mass) := by positivity
      calc
        _ = (ε * (δ^k*mass)) / ((1+δ^k)*(1+mass)) := by dsimp [tol]; ring
        _ ≤ ε := (div_le_iff₀ hd').mpr (mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hδ k]) hε.le)

private abbrev samplingDualNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private abbrev samplingFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private abbrev samplingFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := (samplingFormNorm V).toSeminormedAddCommGroup
private abbrev samplingFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
attribute [local instance 2300] samplingDualNorm samplingFormNorm samplingFormSeminorm samplingFormSpace

/-- The tensor quadrature price scales with both tested chart directions
and with every native derivative slot. It also covers zero directions. -/
theorem quadrature_bilinear_jet {n : ℕ} {O : Set (E n)} (hO : IsOpen O) {z : E n} (hz : z ∈ O)
    {f : E n → ChartForm (E n)} {k : ℕ} (reg : ContDiffWithinAt ℝ k f O z)
    {δ fee : ℝ} (hδ : 0 ≤ δ) (bound : δ^k * ‖iteratedFDeriv ℝ k f z‖ ≤ fee) (u v : E n) :
    Nonempty (QuarticComponentJet (fun y ↦ f y u v) z k δ (fee * (‖u‖*‖v‖))) := by
  have regAt := reg.contDiffAt (hO.mem_nhds hz)
  refine ⟨⟨O,hO,hz,(reg.clm_apply contDiffWithinAt_const).clm_apply contDiffWithinAt_const,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k hO hz]
  calc
    _ ≤ δ^k * (‖iteratedFDeriv ℝ k f z‖ * ‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (bilinear_coefficient_jet_norm_le regAt u v) (pow_nonneg hδ _)
    _ = (δ^k * ‖iteratedFDeriv ℝ k f z‖) * (‖u‖*‖v‖) := by ring
    _ ≤ fee * (‖u‖*‖v‖) := mul_le_mul_of_nonneg_right bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))

section GlobalPrimary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X₀" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X₀)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- A mark selects one pair of global physical positions. Chart indices
are absent from the choice. The family can include the center and
angular variables in the mark and can carry a previously fixed density. -/
structure GlobalSamplingPrimary (Θ : Type*) (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] where
  realPosition : Θ → M → E (criticalDim n)
  imagPosition : Θ → M → E (criticalDim n)
  realSmooth : ∀ θ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (realPosition θ)
  imagSmooth : ∀ θ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (imagPosition θ)

namespace GlobalSamplingPrimary

def ofMaterialSource {Ω : Type*} [MeasurableSpace Ω] {S : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {k : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X₀} {σ : ℝ}
    {«D» : NormalMeanChart S k F e σ} {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}
    (L : MaterialPrimarySource A) {d : ℝ} (hd : 0 < d)
    (center : Θ → X₀) (angle : Θ → Ω) : GlobalSamplingPrimary Θ n M where
  realPosition θ := L.realPosition d (center θ) (angle θ)
  imagPosition θ := L.imagPosition d (center θ) (angle θ)
  realSmooth θ := L.realSmooth d hd (center θ) (angle θ)
  imagSmooth θ := L.imagSmooth d hd (center θ) (angle θ)

variable (G : GlobalSamplingPrimary Θ n M)

def chartMean (e : OpenPartialHomeomorph M X₀) (θ : Θ) : X₀ → ChartForm X₀ :=
  chartTensorField e (physicalHermitianMeanTensor (G.realPosition θ) (G.imagPosition θ)).val

theorem chartMean_smooth (e : OpenPartialHomeomorph M X₀) (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (θ : Θ) :
    ContDiffOn ℝ ∞ (G.chartMean e θ) e.target := by
  change ContDiffOn ℝ ∞ (chartTensorField e ((1/2 : ℝ) •
    (inducedMetric (I := IM) (G.realPosition θ) + inducedMetric (I := IM) (G.imagPosition θ)))) e.target
  rw [chartTensorField_smul, chartTensorField_add]
  exact ((chartTensorField_inducedMetric_contDiffOn e he _ (G.realSmooth θ)).add
    (chartTensorField_inducedMetric_contDiffOn e he _ (G.imagSmooth θ))).const_smul (1/2 : ℝ)

/-- A nonnegative mass or material density multiplies the position by
its square root. This is constant with respect to the manifold variable
at each fixed site. -/
def reweight (ρ : Θ → ℝ) : GlobalSamplingPrimary Θ n M where
  realPosition θ := Real.sqrt (ρ θ) • G.realPosition θ
  imagPosition θ := Real.sqrt (ρ θ) • G.imagPosition θ
  realSmooth θ := (show ContDiff ℝ ∞ (fun v : Y ↦ Real.sqrt (ρ θ) • v) from
    contDiff_id.const_smul _).contMDiff.comp (G.realSmooth θ)
  imagSmooth θ := (show ContDiff ℝ ∞ (fun v : Y ↦ Real.sqrt (ρ θ) • v) from
    contDiff_id.const_smul _).contMDiff.comp (G.imagSmooth θ)

private theorem scale_metric (V : M → Y) (hv : ContMDiff IM IY ∞ V)
    (a : ℝ) (x : M) (u v : TangentSpace IM x) :
    inducedMetric (I := IM) (a • V) x u v = a^2 * inducedMetric (I := IM) V x u v := by
  change inner ℝ (actualVelocity (I := IM) (a • V) x u) (actualVelocity (I := IM) (a • V) x v) = _
  rw [show actualVelocity (I := IM) (a • V) x = _ from ambientDerivative_const_rescale V hv a x]
  change inner ℝ (a • actualVelocity (I := IM) V x u) (a • actualVelocity (I := IM) V x v) =
    a^2 * inner ℝ (actualVelocity (I := IM) V x u) (actualVelocity (I := IM) V x v)
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem chartMean_reweight (ρ : Θ → ℝ) (hρ : ∀ θ, 0 ≤ ρ θ) (e : OpenPartialHomeomorph M X₀)
    (θ : Θ) (z : X₀) : (G.reweight ρ).chartMean e θ z = ρ θ • G.chartMean e θ z := by
  ext u v
  let x := e.symm z
  let a := inverseChartTangent e z u
  let b := inverseChartTangent e z v
  change (1/2 : ℝ) * (inducedMetric (I := IM) (Real.sqrt (ρ θ) • G.realPosition θ) x a b +
    inducedMetric (I := IM) (Real.sqrt (ρ θ) • G.imagPosition θ) x a b) =
    ρ θ * ((1/2 : ℝ) * (inducedMetric (I := IM) (G.realPosition θ) x a b +
      inducedMetric (I := IM) (G.imagPosition θ) x a b))
  rw [scale_metric _ (G.realSmooth θ), scale_metric _ (G.imagSmooth θ), Real.sq_sqrt (hρ θ)]
  ring

def select {J : Type*} (pick : J → Θ) : GlobalSamplingPrimary J n M :=
  ⟨G.realPosition ∘ pick, G.imagPosition ∘ pick, fun j ↦ G.realSmooth _, fun j ↦ G.imagSmooth _⟩

def observed {m : ℕ} (e : OpenPartialHomeomorph M X₀) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (K : Set X₀) (hK : IsCompact K) (inside : K ⊆ e.target)
    (reg : ∀ k ≤ m+1, ContinuousOn (fun p : X₀ × Θ ↦ iteratedFDeriv ℝ k (G.chartMean e p.2) p.1)
      (e.target ×ˢ univ)) : NativeMeanObservation Θ X₀ (ChartForm X₀) m :=
  ⟨e.target,e.open_target,K,hK,inside,G.chartMean e,G.chartMean_smooth e he,reg⟩

/-- At a fixed actual center and positive width, the normalized angular
Gram in this source is the same tensor integral used for quadrature.
The physical placement must hold almost everywhere at the chosen width;
pointwise right-hand germs alone do not supply a uniform width. -/
theorem material_source_mean_reading {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {k : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X₀} {σ : ℝ}
    {«D» : NormalMeanChart S k F e σ} {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Θ}
    (L : MaterialPrimarySource A) {d : ℝ} (hd : 0 < d) (x y u v : X₀)
    (pos : ∀ θ, 0 ≤ L.scalar d x y θ)
    (placed : ∀ᵐ θ ∂L.siteLaw x, L.resolved x y θ d = L.transport.symm (L.scalar d x y θ •
      «D».readGlobalMeanTensor (physicalHermitianMeanTensor (L.realPosition d x θ) (L.imagPosition d x θ))
        (L.observation d x y)))
    (hi : Integrable (fun θ ↦ L.resolved x y θ d) (L.siteLaw x)) :
    let U := (ofMaterialSource L hd (fun _ : Θ ↦ x) id).reweight (fun θ ↦ L.scalar d x y θ)
    (∫ θ, U.chartMean e θ (L.observation d x y) u v ∂L.siteLaw x) =
      L.transport (∫ θ, L.resolved x y θ d ∂L.siteLaw x) («D».stress.symm (symmetricSquareProduct X₀ u v)) := by
  intro U
  let q := «D».stress.symm (symmetricSquareProduct X₀ u v)
  let W := ofMaterialSource L hd (fun _ : Θ ↦ x) id
  rw [← L.transport.integral_comp_comm]
  let read := fun θ ↦ L.transport.toContinuousLinearMap (L.resolved x y θ d)
  have int : Integrable read (L.siteLaw x) := L.transport.toContinuousLinearMap.integrable_comp hi
  change _ = (∫ θ, read θ ∂L.siteLaw x) q
  rw [ContinuousLinearMap.integral_apply int q]
  apply integral_congr_ae
  filter_upwards [placed] with θ hθ
  change _ = L.transport (L.resolved x y θ d) q
  rw [hθ, L.transport.apply_symm_apply]
  change (W.reweight (fun θ ↦ L.scalar d x y θ)).chartMean e θ (L.observation d x y) u v = _
  rw [W.chartMean_reweight _ pos]
  change L.scalar d x y θ * quarticPacketComponent e u v
    (physicalHermitianMeanTensor (L.realPosition d x θ) (L.imagPosition d x θ)).val (L.observation d x y) =
    L.scalar d x y θ * «D».readGlobalMeanTensor _ (L.observation d x y) q
  rw [«D».readGlobalMeanTensor_slot]

end GlobalSamplingPrimary

namespace MeanSamplingCells

variable {r : ℝ} (P : MeanSamplingCells Θ r) (μ : Measure Θ) [IsFiniteMeasure μ]
variable (pick : Fin P.count → Θ) (G : GlobalSamplingPrimary Θ n M)

def positions : GlobalSamplingPrimary (Fin P.count) n M :=
  (G.select pick).reweight (P.weight μ)

def weightField (wavelength : Fin P.count → ℝ) : QuarticWeight n M :=
  let U := P.positions μ pick G
  ⟨P.count,0,U.realPosition,U.imagPosition,contMDiff_const,U.realSmooth,wavelength⟩

/-- The quadrature is the sum of the Hermitian self terms of the actual
selected, weighted positions. Its identity precedes any chart jet
estimate and applies at all points, including zero cell masses. -/
theorem sampled_diagonal (e : OpenPartialHomeomorph M X₀) (z : X₀) :
    ∑ i, (P.positions μ pick G).chartMean e i z =
      P.sum μ pick (fun θ ↦ G.chartMean e θ z) := by
  apply Finset.sum_congr rfl
  intro i _
  exact G.chartMean_reweight (fun _ ↦ P.weight μ i) (fun _ ↦ P.weight_nonneg μ i) e (pick i) z

end MeanSamplingCells

/-- A common finite atlas of compact windows and a compact class of
material data. All the native observations are defined from the same
global primary fields, so sampling never elects a second packet on
a chart overlap. -/
structure GlobalPrimaryObservations (Γ «ι» Θ : Type*) [TopologicalSpace Γ] [TopologicalSpace Θ]
    (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (m : ℕ) where
  primary : Γ → GlobalSamplingPrimary Θ n M
  chart : «ι» → OpenPartialHomeomorph M (E n)
  maximal : ∀ b, chart b ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M
  window : «ι» → Set (E n)
  compact : ∀ b, IsCompact (window b)
  inside : ∀ b, window b ⊆ (chart b).target
  jets : ∀ p b k, k ≤ m+1 → ContinuousOn (fun t : E n × Θ ↦
    iteratedFDeriv ℝ k ((primary p).chartMean (chart b) t.2) t.1) ((chart b).target ×ˢ univ)
  joint : ∀ b k, k ≤ m → ContinuousOn (fun t : (Γ × E n) × Θ ↦
    iteratedFDeriv ℝ k ((primary t.1.1).chartMean (chart b) t.2) t.1.2) ((univ ×ˢ window b) ×ˢ univ)

namespace GlobalPrimaryObservations

variable (A : GlobalPrimaryObservations Γ «ι» Θ n M m)

def family (A : GlobalPrimaryObservations Γ «ι» Θ n M m) : MaterialObservationFamily Γ «ι» Θ X₀ (ChartForm X₀) m where
  atInput p b := (A.primary p).observed (A.chart b) (A.maximal b) (A.window b) (A.compact b) (A.inside b) (A.jets p b)
  window := A.window
  compact := A.compact
  inside _ b := A.inside b
  uniformJets := A.joint

def continuum (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (μ : Measure Θ) (p : Γ) (b : «ι») : X₀ → ChartForm X₀ := (A.family.atInput p b).mean μ

def finiteDiagonal {r : ℝ} (P : MeanSamplingCells Θ r) (μ : Measure Θ) [IsFiniteMeasure μ]
    (pick : Fin P.count → Θ) (p : Γ) (b : «ι») (y : X₀) : ChartForm X₀ :=
  ∑ j, (P.positions μ pick (A.primary p)).chartMean (A.chart b) j y

theorem finiteDiagonal_eq {r : ℝ} (P : MeanSamplingCells Θ r) (μ : Measure Θ) [IsFiniteMeasure μ]
    (pick : Fin P.count → Θ) (p : Γ) (b : «ι») :
    A.finiteDiagonal P μ pick p b = P.sampled μ pick (A.family.atInput p b) := by
  funext y
  exact P.sampled_diagonal μ pick (A.primary p) (A.chart b) y

/-- Evaluate a paid operator error on two directions of the registered
global tensor, keeping the cells, their masses and their representatives. -/
theorem sampled_component_jet_of_operator_bound {r : ℝ} (P : MeanSamplingCells Θ r)
    (μ : Measure Θ) [IsFiniteMeasure μ] (pick : Fin P.count → Θ) (p : Γ) (b : «ι»)
    {z : X₀} (hz : z ∈ A.window b) {k : ℕ} (hk : k ≤ m) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (bound : δ^k * ‖iteratedFDeriv ℝ k
      (P.sampled μ pick (A.family.atInput p b) - (A.family.atInput p b).mean μ) z‖ ≤ ε)
    (u v : X₀) : Nonempty (QuarticComponentJet (fun y ↦
      A.finiteDiagonal P μ pick p b y u v - A.continuum μ p b y u v) z k δ (ε * (‖u‖*‖v‖))) := by
  rw [A.finiteDiagonal_eq]
  let obs := A.family.atInput p b
  have reg := ((P.sampled_regular μ pick obs).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)).sub
    ((obs.mean_regular μ).of_le (by exact_mod_cast hk))
  exact quadrature_bilinear_jet obs.openDomain (A.inside b hz) (reg z (A.inside b hz)) hδ bound u v

/-- The same finite family of actual global positions prices every
tested scalar mean jet by `ε ‖u‖ ‖v‖`. The caller can still choose the
admitted input after the representative marks have been chosen. -/
theorem exists_global_primary_sample (μ : Measure Θ) [IsFiniteMeasure μ] (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ r > 0, ∃ P : MeanSamplingCells Θ r, ∀ pick : Fin P.count → Θ,
      (∀ i, dist (pick i) (P.origin i) < r) → ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : X₀,
      Nonempty (QuarticComponentJet (fun y ↦
        A.finiteDiagonal P μ pick p b y u v - A.continuum μ p b y u v) z k δ (ε * (‖u‖*‖v‖))) := by
  obtain ⟨r,hr,P,all⟩ := exists_simultaneous_mean_sample A.family μ δ ε hδ hε
  refine ⟨r,hr,P,?_⟩
  intro pick hp p b z hz k hk u v
  exact A.sampled_component_jet_of_operator_bound P μ pick p b hz hk hδ (all pick hp p b z hz k hk) u v

end GlobalPrimaryObservations

open scoped ComplexConjugate

/-- Demodulating a full velocity by a unit phase preserves its Hermitian
self tensor. This identifies the diagonal in the finite Fourier row
with the Hermitian tensor that was actually integrated. -/
theorem hermitianPair_demodulated {d : ℕ} (a : ℂ) (unit : ‖a‖ = 1) (r i s j : E d) :
    fourierHermitianPair (demodulatedVelocity a r i) (demodulatedVelocity a s j) =
      (1/2 : ℝ) * (inner ℝ r s + inner ℝ i j) := by
  have cancel : conj (a⁻¹) * a⁻¹ = 1 := by rw [Complex.conj_mul', norm_inv, unit]; norm_num
  calc
    _ = ∑ c, (r c*s c + i c*j c)/2 := by
      apply Finset.sum_congr rfl
      intro c _
      let v : ℂ := (r c : ℂ) + Complex.I * (i c : ℂ)
      let w : ℂ := (s c : ℂ) + Complex.I * (j c : ℂ)
      change (conj (a⁻¹*v) * (a⁻¹*w)).re / 2 = _
      rw [map_mul, show (conj (a⁻¹)*conj v)*(a⁻¹*w) = (conj (a⁻¹)*a⁻¹)*(conj v*w) by ring,
        cancel, one_mul]
      simp [v,w,Complex.mul_re,Complex.mul_im] <;> ring
    _ = _ := by
      simp only [PiLp.inner_apply, Real.inner_apply, ← Finset.sum_add_distrib, ← Finset.sum_div]
      ring

variable {r : ℝ} (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (P : MeanSamplingCells Θ r)
variable (μ : Measure Θ) [IsFiniteMeasure μ] (pick : Fin P.count → Θ) (p : Γ)
variable («λ₀» : Fin P.count → ℝ)

theorem weighted_positions_Hermitian (b : «ι»)
    (carrier : WeightCarrierTable (P.weightField μ pick (A.primary p) «λ₀»)) (z u v : X₀) :
    let W := P.weightField μ pick (A.primary p) «λ₀»
    (∑ j : Fin W.count, fourierHermitianPair
      (weightFourierVelocity W carrier.phase (A.chart b) (some j) z u)
      (weightFourierVelocity W carrier.phase (A.chart b) (some j) z v)) =
       A.finiteDiagonal P μ pick p b z u v := by
  intro W
  unfold GlobalPrimaryObservations.finiteDiagonal
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact hermitianPair_demodulated (carrier.phase j z) (carrier.unit j z)
    (weightChartVelocity (A.chart b) (W.realField j) z u) (weightChartVelocity (A.chart b) (W.imagField j) z u)
    (weightChartVelocity (A.chart b) (W.realField j) z v) (weightChartVelocity (A.chart b) (W.imagField j) z v)

/-- Remaining finite terms after removing only the actual Hermitian
diagonal. The doubled phases, all signed ordered cross terms and every
resonant zero-character overlap remain. The finite principal symbols
are those elected for the new weight. -/
def finitePrincipalRemainder {N : ℕ} («D» : QuarticComponentData n «ι» N) (b : «ι»)
    (carrier : WeightCarrierTable (P.weightField μ pick (A.primary p) «λ₀»)) (u v z : X₀) : ℝ :=
  -(selfFourierGram carrier (A.chart b) z u v - A.finiteDiagonal P μ pick p b z u v +
    ∑ j, («D».carrier b j z * «D».principal b j u v z).re)

def continuumForcing (T : Demand) (b : «ι») (u v z : X₀) : ℝ :=
  quarticPacketComponent (A.chart b) u v T.val z - A.continuum μ p b z u v

/-- The target tensor and all finite principal symbols cancel in
the exact places in the sampled second-weight forcing. -/
theorem secondMeanSampling_identity {N : ℕ} («D» : QuarticComponentData n «ι» N) (T : Demand)
    (carrier : «ι» → WeightCarrierTable (P.weightField μ pick (A.primary p) «λ₀»)) (b : «ι») (u v : X₀) :
    let Q : SelectedMeanForcing n M «ι» := .second T (P.weightField μ pick (A.primary p) «λ₀») carrier
    (fun z ↦ Q.observed b (A.chart b) z u v - (∑ j, («D».carrier b j z * «D».principal b j u v z).re) -
      continuumForcing A μ p T b u v z) =
      (finitePrincipalRemainder A P μ pick p «λ₀» «D» b (carrier b) u v) -
      (fun z ↦ A.finiteDiagonal P μ pick p b z u v - A.continuum μ p b z u v) := by
  intro Q
  funext z
  simp only [Q,SelectedMeanForcing.observed,continuumForcing,finitePrincipalRemainder,Pi.sub_apply]
  ring

private theorem subtract_component_jets {f g : X₀ → ℝ} {z : X₀} {k : ℕ} {δ a b : ℝ}
    (hδ : 0 ≤ δ) (p : QuarticComponentJet f z k δ a) (q : QuarticComponentJet g z k δ b) :
    Nonempty (QuarticComponentJet (f-g) z k δ (a+b)) := by
  let O := p.window ∩ q.window
  have hO : IsOpen O := p.isOpen.inter q.isOpen
  have hz : z ∈ O := ⟨p.mem,q.mem⟩
  have pf := p.reg.mono (show O ⊆ p.window from inter_subset_left)
  have qf := q.reg.mono (show O ⊆ q.window from inter_subset_right)
  refine ⟨⟨O,hO,hz,pf.sub qf,?_⟩⟩
  rw [iteratedFDerivWithin_sub_apply pf qf hO.uniqueDiffOn hz]
  calc
    _ ≤ δ^k * (_ + _) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hδ _)
    _ ≤ a+b := by rw [mul_add]; exact add_le_add (p.restrict_bound hO hz) (q.restrict_bound hO hz)

/-- Combine the spatial quadrature with the angular error at each of its
actual representatives. The angular rows have the orientation returned
by a positive moment rule. Each error is charged its own spatial mass. -/
theorem registered_cell_quadrature_jet {Cell : Type*} [Fintype Cell]
    (mass : Cell → ℝ) (hm : ∀ c, 0 ≤ mass c)
    (A : X₀ → ChartForm X₀) (mean sample : Cell → X₀ → ChartForm X₀)
    (u v z : X₀) (k : ℕ) {δ spatialFee : ℝ} (hδ : 0 ≤ δ) (fee : Cell → ℝ)
    (spatial : Nonempty (QuarticComponentJet
      (fun y ↦ A y u v - (∑ c, mass c • mean c y) u v) z k δ spatialFee))
    (angular : ∀ c, 0 < mass c → Nonempty (QuarticComponentJet
      (fun y ↦ sample c y u v - mean c y u v) z k δ (fee c))) :
    Nonempty (QuarticComponentJet (fun y ↦ A y u v - (∑ c, mass c • sample c y) u v)
      z k δ (spatialFee + ∑ c, mass c * fee c)) := by
  classical
  let err := fun c (y : X₀) ↦ sample c y u v - mean c y u v
  let weighted := fun c (y : X₀) ↦ mass c • err c y
  let total := fun y ↦ ∑ c, weighted c y
  have each (c : Cell) : ContDiffAt ℝ k (weighted c) z ∧
      δ^k * ‖iteratedFDeriv ℝ k (weighted c) z‖ ≤ mass c * fee c := by
    by_cases hc : mass c = 0
    · have zero : weighted c = (0 : X₀ → ℝ) := by funext y; simp [weighted, hc]
      rw [zero, hc, zero_mul]
      exact ⟨contDiffAt_const, by simp [iteratedFDeriv_zero]⟩
    · obtain ⟨row⟩ := angular c (lt_of_le_of_ne (hm c) (Ne.symm hc))
      have regular : ContDiffAt ℝ k (err c) z := row.reg.contDiffAt (row.isOpen.mem_nhds row.mem)
      have bound : δ^k * ‖iteratedFDeriv ℝ k (err c) z‖ ≤ fee c := by
        simpa only [iteratedFDerivWithin_of_isOpen k row.isOpen row.mem] using row.bound
      refine ⟨regular.const_smul (mass c), ?_⟩
      rw [show weighted c = mass c • err c from rfl, iteratedFDeriv_const_smul_apply regular,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (hm c)]
      calc
        δ^k * (mass c * ‖iteratedFDeriv ℝ k (err c) z‖) =
            mass c * (δ^k * ‖iteratedFDeriv ℝ k (err c) z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left bound (hm c)
  have combined : QuarticComponentJet total z k δ (∑ c, mass c * fee c) := by
    have smooth : ContDiffAt ℝ k total z :=
      ContDiffAt.sum (s := Finset.univ) (fun c _ ↦ (each c).1)
    refine ⟨univ, isOpen_univ, mem_univ z, smooth.contDiffWithinAt, ?_⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    unfold total
    rw [iteratedFDeriv_fun_sum_apply (fun c _ ↦ (each c).1)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hδ k)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ ↦ (each c).2)
  have split : (fun y ↦ A y u v - (∑ c, mass c • sample c y) u v) =
      (fun y ↦ A y u v - (∑ c, mass c • mean c y) u v) - total := by
    funext y
    simp only [Pi.sub_apply, total, weighted, err, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [split]
  exact subtract_component_jets hδ (Classical.choice spatial) combined

/-- At a fixed observer only the active spatial centers contribute to the
angular error price. The sampled tensor itself still uses every center. -/
theorem registered_active_cell_quadrature_jet {Cell : Type*} [Fintype Cell]
    (active : Finset Cell) (mass : Cell → ℝ) (hm : ∀ c, 0 ≤ mass c)
    (A : X₀ → ChartForm X₀) (mean sample : Cell → X₀ → ChartForm X₀)
    (u v z : X₀) (k : ℕ) {δ spatialFee : ℝ} (hδ : 0 ≤ δ) (fee : Cell → ℝ)
    (spatial : Nonempty (QuarticComponentJet
      (fun y ↦ A y u v - (∑ c, mass c • mean c y) u v) z k δ spatialFee))
    (off : ∀ c ∉ active, 0 < mass c →
      (fun y ↦ sample c y u v) =ᶠ[𝓝 z] (fun y ↦ mean c y u v))
    (angular : ∀ c ∈ active, 0 < mass c → Nonempty (QuarticComponentJet
      (fun y ↦ sample c y u v - mean c y u v) z k δ (fee c))) :
    Nonempty (QuarticComponentJet (fun y ↦ A y u v - (∑ c, mass c • sample c y) u v)
      z k δ (spatialFee + ∑ c ∈ active, mass c * fee c)) := by
  classical
  let localFee (c : Cell) := if c ∈ active then fee c else 0
  have priced (c : Cell) (hc : 0 < mass c) : Nonempty (QuarticComponentJet
      (fun y ↦ sample c y u v - mean c y u v) z k δ (localFee c)) := by
    by_cases hit : c ∈ active
    · simpa only [localFee, if_pos hit] using angular c hit hc
    · have zero : (fun y ↦ sample c y u v - mean c y u v) =ᶠ[𝓝 z] (0 : X₀ → ℝ) := by
        filter_upwards [off c hit hc] with y hy
        exact sub_eq_zero.mpr hy
      have reg : ContDiffAt ℝ k (0 : X₀ → ℝ) z := contDiffAt_const
      refine ⟨⟨univ, isOpen_univ, mem_univ z, (reg.congr_of_eventuallyEq zero).contDiffWithinAt, ?_⟩⟩
      rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z), (zero.iteratedFDeriv ℝ k).eq_of_nhds]
      simp [localFee, hit, iteratedFDeriv_zero]
  have price : ∑ c, mass c * localFee c = ∑ c ∈ active, mass c * fee c := by
    calc
      _ = ∑ c ∈ active, mass c * localFee c :=
        (Finset.sum_subset (Finset.subset_univ active) (fun c _ hc ↦ by simp [localFee, hc])).symm
      _ = _ := Finset.sum_congr rfl (fun c hc ↦ by simp [localFee, hc])
  rw [← price]
  exact registered_cell_quadrature_jet mass hm A mean sample u v z k hδ localFee spatial priced

/-- Buy the angular Taylor price on the compact model before choosing the
cell law or its positive rule. The original observation germ identifies
all native derivatives, so the rule used in the sampled tensor pays its
own angular row at every observation order. -/
theorem exists_registered_native_angular_jet_price {Axis Par : Type*} [Fintype Axis]
    [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    (coords : Θ → Axis → ℝ) (cc : Continuous coords)
    (f : (Par × X₀) × EuclideanSpace ℝ Axis → ChartForm X₀) (smooth : ContDiff ℝ ∞ f)
    (K : Set Par) (W : Set X₀) (S : Set (EuclideanSpace ℝ Axis))
    (hK : IsCompact K) (hW : IsCompact W) (hS : IsCompact S) (cap : ℝ) (P m : ℕ) :
    ∃ C > 0, ∀ (μ : Measure Θ) [IsProbabilityMeasure μ] (N : ℕ)
      (R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ := Axis) P) coords) N)
      (obs : NativeMeanObservation Θ X₀ (ChartForm X₀) m),
      ∀ a ∈ K, ∀ z ∈ W, z ∈ obs.domain → ∀ x ∈ S, ∀ ρ ∈ Icc (0 : ℝ) cap,
      (∀ θ, obs.field θ =ᶠ[𝓝 z] fun y ↦ f ((a,y),x + ρ • angularVector coords θ)) →
      ∀ k ≤ m, ∀ δ : ℝ, 0 ≤ δ → ∀ u v : X₀,
      Nonempty (QuarticComponentJet (fun y ↦
        (∑ i, R.weight i • obs.field (R.node i) y) u v - obs.mean μ y u v)
        z k δ ((δ^k * (C * ρ^(P+1))) * (‖u‖ * ‖v‖))) := by
  classical
  obtain ⟨s₀, hs₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (angularVector_continuous coords cc).continuousOn
  let size := max 1 s₀
  have hsize : 0 < size := zero_lt_one.trans_le (le_max_left _ _)
  have sizes (θ : Θ) : ‖angularVector coords θ‖ ≤ size :=
    (hs₀ θ (mem_univ θ)).trans (le_max_right _ _)
  let tube := angularMaterialTube coords (K ×ˢ W) S cap
  have compact : IsCompact tube := angularMaterialTube_compact cc (hK.prod hW) hS cap
  have perOrder (j : Fin (m+1)) := compact.exists_bound_of_continuousOn
    (spatial_slice_jet_continuous (nativeAngularJet f j.val) (nativeAngularJet_smooth f smooth j.val) (P+1)).continuousOn
  choose H held using perOrder
  let B := 1 + ∑ j, |H j|
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have covers (j : Fin (m+1)) : H j ≤ B := by
    have h := Finset.single_le_sum (f := fun i ↦ |H i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp only [B]
    linarith [le_abs_self (H j)]
  let C := 2*B*size^(P+1)/(P.factorial : ℝ)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro μ prob N R obs a ha z hz seen x hx ρ hρ same k hk δ hδ u v
  let ang := fun p ↦ nativeAngularJet f k ((a,z),p)
  have localSmooth : ContDiff ℝ (P+1) ang :=
    ((nativeAngularJet_smooth f smooth k).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  let j : Fin (m+1) := ⟨k, by omega⟩
  have segment (θ : Θ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((a,z), x + t • (ρ • angularVector coords θ)) ∈ tube :=
    angularMaterialTube_segment (show (a,z) ∈ K ×ˢ W from ⟨ha,hz⟩) hx hρ θ ht
  have error := R.angular_taylor_error cc ang localSmooth x ρ size B hρ.1 hB.le sizes
    (fun θ t ht ↦ (held j _ (segment θ t ht)).trans (covers j))
  have read (θ : Θ) : obs.jet k z θ = ang (x + ρ • angularVector coords θ) :=
    ((same θ).iteratedFDeriv ℝ k).eq_of_nhds
  let sampled := fun y ↦ ∑ i, R.weight i • obs.field (R.node i) y
  have rs (i : Fin N) : ContDiffAt ℝ k (obs.field (R.node i)) z :=
    ((obs.regular _).contDiffAt (obs.openDomain.mem_nhds seen)).of_le (by simp)
  have rsample : ContDiffAt ℝ k sampled z := ContDiffAt.sum (s := Finset.univ)
    (fun i _ ↦ (rs i).const_smul (R.weight i))
  have rmean : ContDiffAt ℝ k (obs.mean μ) z :=
    ((obs.mean_regular μ).contDiffAt (obs.openDomain.mem_nhds seen)).of_le (by exact_mod_cast hk)
  apply quadrature_bilinear_jet (f := sampled - obs.mean μ) obs.openDomain seen
    (rsample.sub rmean).contDiffWithinAt hδ
  rw [iteratedFDeriv_sub_apply rsample rmean, obs.mean_jet μ k (by omega) seen]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ k)
  unfold sampled
  rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ (rs i).const_smul (R.weight i))]
  have jets (i : Fin N) : iteratedFDeriv ℝ k (fun y ↦ R.weight i • obs.field (R.node i) y) z =
      R.weight i • ang (x + ρ • angularVector coords (R.node i)) := by
    calc
      _ = R.weight i • obs.jet k z (R.node i) := iteratedFDeriv_const_smul_apply' (rs i)
      _ = _ := by rw [read]
  simp_rw [jets, read]
  exact error.trans_eq (by dsimp only [C]; rw [mul_pow]; ring)

/-- A common position/velocity price for an actual, already constructed
global normal mean. The finite compact atlas is fixed before choosing
the common price. It includes position degree zero and the native
velocity rows through the requested degree. -/
theorem exists_common_normalMean_price {α : Type*} (I : Finset α) (fields : α → QuarticMeanField n M)
    (chart : «ι» → OpenPartialHomeomorph M X₀) (maximal : ∀ b, chart b ∈ IsManifold.maximalAtlas IM ∞ M)
    (K : «ι» → Set X₀) (hK : ∀ b, IsCompact (K b)) (inside : ∀ b, K b ⊆ (chart b).target)
    (δ : ℝ) (m : ℕ) :
    ∃ C > 0, ∀ b, ∀ z ∈ K b, meanObservationPrice
      ((finiteNormalMean I fields).field ∘ ((chart b).symm : X₀ → M)) z m δ ≤ C := by
  classical
  let V := finiteNormalMean I fields
  have localPrice (b : «ι») : ∃ C : ℝ, ∀ z ∈ K b,
      meanObservationPrice (V.field ∘ ((chart b).symm : X₀ → M)) z m δ ≤ C := by
    let e := chart b
    let f := V.field ∘ (e.symm : X₀ → M)
    have hf : ContDiffOn ℝ ∞ f e.target :=
      (V.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (maximal b))).contDiffOn
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) e.target := hf.fderiv_of_isOpen e.open_target (by simp)
    have each (j : Fin (m+3)) : ContinuousOn (fun z ↦ δ^j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖) e.target :=
      continuousOn_const.mul ((ContinuousOn.continuousOn_iteratedFDeriv hd e.open_target (by simp)).norm)
    have reg : ContinuousOn (fun z ↦ meanObservationPrice f z m δ) e.target :=
      hf.continuousOn.norm.sup (continuousOn_finsetSum Finset.univ (fun j _ ↦ each j))
    obtain ⟨C,hC⟩ := (hK b).exists_bound_of_continuousOn (reg.mono (inside b))
    exact ⟨C,fun z hz ↦ (le_abs_self _).trans (hC z hz)⟩
  choose c hc using localPrice
  refine ⟨1 + ∑ b, |c b|,by positivity,?_⟩
  intro b z hz
  have h := Finset.single_le_sum (f := fun j ↦ |c j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ b)
  linarith [hc b z hz,le_abs_self (c b)]

/-- Only the actual native values and iterated velocity derivatives of
the finite normal family enter this regularity assumption. The common
price is selected from its compact image before the sample or eventual
member of the compact material class is selected. -/
structure NormalMeanNativeFamily {α : Type*} (I : Finset α) (fields : Γ → α → QuarticMeanField n M)
    (chart : «ι» → OpenPartialHomeomorph M X₀) (K : «ι» → Set X₀) (m : ℕ) : Prop where
  position : ∀ b, ContinuousOn (fun t : Γ × X₀ ↦ (finiteNormalMean I (fields t.1)).field ((chart b).symm t.2))
    (univ ×ˢ K b)
  velocity : ∀ b (j : Fin (m+3)), ContinuousOn (fun t : Γ × X₀ ↦
    iteratedFDeriv ℝ j.val (fderiv ℝ ((finiteNormalMean I (fields t.1)).field ∘ ((chart b).symm : X₀ → M))) t.2)
    (univ ×ˢ K b)

theorem exists_uniform_normalMean_price {α : Type*} (I : Finset α) (fields : Γ → α → QuarticMeanField n M)
    (chart : «ι» → OpenPartialHomeomorph M X₀) (K : «ι» → Set X₀) (hK : ∀ b, IsCompact (K b)) (δ : ℝ) (m : ℕ)
    (raw : NormalMeanNativeFamily I fields chart K m) :
    ∃ C > 0, ∀ p b, ∀ z ∈ K b, meanObservationPrice
      ((finiteNormalMean I (fields p)).field ∘ ((chart b).symm : X₀ → M)) z m δ ≤ C := by
  classical
  have localPrice (b : «ι») : ∃ c : ℝ, ∀ p z, z ∈ K b → meanObservationPrice
      ((finiteNormalMean I (fields p)).field ∘ ((chart b).symm : X₀ → M)) z m δ ≤ c := by
    let value := fun t : Γ × X₀ ↦ meanObservationPrice
      ((finiteNormalMean I (fields t.1)).field ∘ ((chart b).symm : X₀ → M)) t.2 m δ
    have cont : ContinuousOn value (univ ×ˢ K b) :=
      (raw.position b).norm.sup (continuousOn_finsetSum Finset.univ
        (fun j _ ↦ continuousOn_const.mul (raw.velocity b j).norm))
    obtain ⟨c,hc⟩ := ((isCompact_univ : IsCompact (univ : Set Γ)).prod (hK b)).exists_bound_of_continuousOn cont
    exact ⟨c,fun p z hz ↦ (le_abs_self _).trans (hc (p,z) ⟨trivial,hz⟩)⟩
  choose c hc using localPrice
  refine ⟨1 + ∑ b, |c b|,by positivity,?_⟩
  intro p b z hz
  have h := Finset.single_le_sum (f := fun j ↦ |c j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ b)
  linarith [hc b p z hz,le_abs_self (c b)]

/-- Remaining estimates refer to the finite principal return and the
continuous normal solve separately. The former includes every surviving
signed Fourier interaction. The sampled-versus-continuous Hermitian
integral error is paid by the finite cells, uniformly on the window. -/
def SecondMeanPrincipalAndNormal {N : ℕ} («D» : QuarticComponentData n «ι» N) (T : Demand)
    (F : M → Y) (σ δ ε : ℝ) (carrier : «ι» → WeightCarrierTable (P.weightField μ pick (A.primary p) «λ₀»))
    {α : Type*} (I : Finset α) (fields : α → QuarticMeanField n M) : Prop :=
  ∀ b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : X₀,
    ∃ (O : Set X₀) (read : α → X₀ → X₀ → X₀ → ℝ) (fast slow : ℝ),
      IsOpen O ∧ z ∈ O ∧ (∀ l ∈ I, NormalMeanReading F (A.chart b) σ (fields l) O (read l)) ∧
      (fast + ε*(‖u‖*‖v‖)) + slow ≤ «D».meanError b z k * (‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (finitePrincipalRemainder A P μ pick p «λ₀» «D» b (carrier b) u v) z k δ fast) ∧
      Nonempty (QuarticComponentJet (fun y ↦ continuumForcing A μ p T b u v y - ∑ l ∈ I, read l u v y) z k δ slow)

/-- Assemble the mean of the actual second weight from the supplied
representatives and their paid quadrature on the original law. -/
theorem secondMeanReady_of_sampled_quadrature {N : ℕ} («D» : QuarticComponentData n «ι» N)
    (T : Demand) (F : M → Y) (hF : ContMDiff IM IY ∞ F) {σ δ ε : ℝ} (hσ : σ ≠ 0) (hδ : 0 ≤ δ)
    (carrier : «ι» → WeightCarrierTable (P.weightField μ pick (A.primary p) «λ₀»))
    {α : Type*} (I : Finset α) (fields : α → QuarticMeanField n M)
    (value : ∀ b, ∀ z ∈ A.window b,
      meanObservationPrice ((finiteNormalMean I fields).field ∘ ((A.chart b).symm : X₀ → M)) z m δ ≤
        «D».meanValue b z)
    (quad : ∀ b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : X₀,
      Nonempty (QuarticComponentJet (fun y ↦ A.finiteDiagonal P μ pick p b y u v -
        A.continuum μ p b y u v) z k δ (ε * (‖u‖*‖v‖))))
    (costs : SecondMeanPrincipalAndNormal A P μ pick p «λ₀» «D» T F σ δ ε carrier I fields) :
    «D».MeanReady A.chart A.window (quarticSecondForcing T (P.weightField μ pick (A.primary p) «λ₀»))
      F σ δ m (finiteNormalMean I fields) := by
  let Q : SelectedMeanForcing n M «ι» := .second T (P.weightField μ pick (A.primary p) «λ₀») carrier
  apply meanReady_of_actual_fourier_sampling Q «D» A.chart A.window F hF A.maximal A.inside hσ hδ m I fields value
  intro b z hz k hk u v
  obtain ⟨O,read,fast,slow,hO,mem,rows,total,⟨nonmean⟩,normal⟩ := costs b z hz k hk u v
  obtain ⟨sample⟩ := quad b z hz k hk u v
  refine ⟨O,read,continuumForcing A μ p T b u v,fast + ε*(‖u‖*‖v‖),slow,hO,mem,rows,total,?_,normal⟩
  rw [secondMeanSampling_identity A P μ pick p «λ₀» «D» T carrier b u v]
  exact subtract_component_jets hδ nonmean sample

/-- After the global family and its finite normal output are fixed,
choose a common native value budget and finite sampling cells. For every
admissible tuple of nodes this gives the actual second-weight mean
return on precisely that previously sampled global weight. -/
theorem exists_sampled_secondMeanReady (μ : Measure Θ) [IsFiniteMeasure μ] (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε)
    {α : Type*} (I : Finset α) (fields : Γ → α → QuarticMeanField n M)
    (raw : NormalMeanNativeFamily I fields A.chart A.window m) :
    ∃ C > 0, ∃ r > 0, ∃ P : MeanSamplingCells Θ r,
      ∀ pick : Fin P.count → Θ, (∀ i, dist (pick i) (P.origin i) < r) →
      ∀ (p : Γ) («λ₀» : Fin P.count → ℝ) (N : ℕ) («D» : QuarticComponentData n «ι» N) (T : Demand)
        (F : M → Y), ContMDiff IM IY ∞ F → ∀ σ : ℝ, σ ≠ 0 →
      ∀ carrier : «ι» → WeightCarrierTable (P.weightField μ pick (A.primary p) «λ₀»),
      (∀ b, ∀ z ∈ A.window b, C ≤ «D».meanValue b z) →
      SecondMeanPrincipalAndNormal A P μ pick p «λ₀» «D» T F σ δ ε carrier I (fields p) →
      «D».MeanReady A.chart A.window (quarticSecondForcing T (P.weightField μ pick (A.primary p) «λ₀»))
        F σ δ m (finiteNormalMean I (fields p)) := by
  obtain ⟨C,hC,paid⟩ := exists_uniform_normalMean_price I fields A.chart A.window A.compact δ m raw
  obtain ⟨r,hr,P,quad⟩ := A.exists_global_primary_sample μ δ ε hδ hε
  refine ⟨C,hC,r,hr,P,?_⟩
  intro pick hp p «λ₀» N «D» T F hF σ hσ carrier hvalue costs
  exact secondMeanReady_of_sampled_quadrature A P μ pick p «λ₀» «D» T F hF hσ hδ carrier I (fields p)
    (fun b z hz ↦ (paid p b z hz).trans (hvalue b z hz)) (quad pick hp p) costs


section MaterialRow

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {l : ℕ} {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- The zeroth coefficient of the assembled material operator, extended
outside the material domain only to provide an ambient function for jets. -/
def NormalMeanChart.primaryMeanLeadingOnChart
    («D» : NormalMeanChart S l F e σ) (cover : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω)
    (table : MaterialPrimaryTable cover) («T» : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M)) (C : ℝ) (y : (E n)) : StrongDual ℝ S := by
  classical
  exact if h : y ∈ «D».domain then
    let stage := constructedMeanGrade cover (fun z ↦ «D».readGlobalMeanTensor «T» z.1) C table.operator 0
    table.operator 0 stage.2 ⟨y,h⟩
    else 0

/-- On a plateau of the placed normal field, the original target minus
the physical finite-width angular integral and the actual normal strain
is exactly the leading coefficient minus that same angular integral.
This equality holds on the full plateau and can therefore be used at
every derivative order. The leading coefficient is computed by the
actual material table that produced the normal displacement. -/
theorem NormalMeanChart.exists_sampling_continuousPrimary_row [T2Space M]
    («D» : NormalMeanChart S l F e σ) (cover : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω)
    (table : MaterialPrimaryTable cover) («T» : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M)) (C : ℝ)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F) (hσ : σ ≠ 0)
    (cut : (E n) → ℝ) (hw : ContDiffOn ℝ ∞ («D».materialMeanDifference cover table «T» C 0) «D».domain)
    (hc : ContDiffOn ℝ ∞ cut «D».domain) (outside : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0)
    (G : GlobalSamplingPrimary Θ n M) (μ : Measure Θ) :
    let w := «D».materialMeanDifference cover table «T» C 0
    let row := fun u v y ↦ -(cut y * w y («D».stress.symm (symmetricSquareProduct (E n) u v)))
    let avg := fun u v y ↦ (∫ θ, G.chartMean e θ y ∂μ) u v
    let lhs := fun (V : QuarticMeanField n M) u v y ↦ quarticPacketComponent e u v «T».val y -
      avg u v y - quarticPacketComponent e u v (linearStrain (I := 𝓘(ℝ,E n)) σ F V.field) y
    let rhs := fun u v y ↦ «D».primaryMeanLeadingOnChart cover table «T» C y
      («D».stress.symm (symmetricSquareProduct (E n) u v)) - avg u v y
    ∃ V : QuarticMeanField n M, tsupport V.field ⊆ e.symm '' «D».support ∧
      NormalMeanReading F e σ V «D».domain row ∧
      ∀ O ⊆ «D».domain, (∀ y ∈ O, cut y = 1) → ∀ u v : (E n),
        EqOn (lhs V u v) (rhs u v) O ∧ ∀ j,
          EqOn (iteratedFDerivWithin ℝ j (lhs V u v) O) (iteratedFDerivWithin ℝ j (rhs u v) O) O := by
  classical
  intro w row avg lhs rhs
  obtain ⟨V,hs,_,reading,strain⟩ := «D».exists_placed_continuousPrimaryMean chart smooth hσ cover table «T» C 0
    cut hw hc outside
  refine ⟨V,hs,reading,?_⟩
  intro O included plateau u v
  let q := «D».stress.symm (symmetricSquareProduct (E n) u v)
  have eq : EqOn (lhs V u v) (rhs u v) O := by
    intro y hy
    have hyd := included hy
    have coeff := («D».materialMeanDifference_coefficients cover table «T» C ⟨y,hyd⟩).1
    have atq := congrArg (fun H : StrongDual ℝ S ↦ H q) coeff
    have scalar : «D».primaryMeanLeadingOnChart cover table «T» C y q - w y q =
        quarticPacketComponent e u v «T».val y := by
      rw [← «D».readGlobalMeanTensor_slot]
      simpa only [NormalMeanChart.primaryMeanLeadingOnChart, dif_pos hyd, ContinuousLinearMap.sub_apply, w] using atq
    change quarticPacketComponent e u v «T».val y - avg u v y -
      quarticPacketComponent e u v (linearStrain (I := 𝓘(ℝ,E n)) σ F V.field) y =
      «D».primaryMeanLeadingOnChart cover table «T» C y q - avg u v y
    rw [strain y hyd u v]
    change quarticPacketComponent e u v «T».val y - avg u v y - -(cut y * w y q) = _
    rw [plateau y hy, one_mul]
    linarith
  exact ⟨eq, fun j ↦ eq.iteratedFDerivWithin j⟩

end MaterialRow

end GlobalPrimary

/-- The positive weights of the original columns have exact moment `target` on
their signed region. A compact set of joint parameters can contain the entire
product of the allowed node bodies, so one bound covers all node choices. -/
theorem registered_exact_moment_weights_with_jet_price
    {«ι» V : Type*} [Fintype «ι»] [Nonempty «ι»]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (O : Set X) (hO : IsOpen O) (v : X → «ι» → V) (target : X → V)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ v x i) O) (ht : ContDiffOn ℝ ∞ target O) :
    let G := {x ∈ O | ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v x i) u}
    let aim := fun x ↦ target x - ∑ i, v x i
    let w := fun x i ↦ 1 + Real.exp (inner ℝ (v x i) (matrixExponentialMomentInverse (v x) (aim x)))
    IsOpen G ∧ (∀ x i, 1 < w x i) ∧ (∀ x ∈ G, ∑ i, w x i • v x i = target x) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x ↦ w x i) G) ∧
      ∀ (K : Set X), IsCompact K → K ⊆ G → ∀ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ i (k : ℕ), k ≤ J → ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun z ↦ w z i) x‖ ≤ C := by
  classical
  intro G aim w
  have inside : G ⊆ O := fun _ hx ↦ hx.1
  have signed (x : X) (hx : x ∈ G) : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v x i) u := hx.2
  have openG : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro o ho
    have sign : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ u (v o i) := by
      intro u hu
      simpa only [real_inner_comm] using signed o ho u hu
    obtain ⟨ε, r, hε, hr, stable⟩ := finite_positive_span_stable (v o) sign
    let W := O ∩ (fun z ↦ v z - v o) ⁻¹' ball (0 : «ι» → V) ε
    have reg : ContDiffOn ℝ ∞ v O := contDiffOn_pi.mpr hv
    have opened : IsOpen W :=
      (reg.sub contDiffOn_const).continuousOn.isOpen_inter_preimage hO isOpen_ball
    have here : o ∈ W := ⟨inside ho, by simpa [W] using hε⟩
    apply Filter.mem_of_superset (opened.mem_nhds here)
    intro z hz
    refine ⟨hz.1, ?_⟩
    have located : v z - v o ∈ ball (0 : «ι» → V) ε := hz.2
    have small : ‖v z - v o‖ < ε := by simpa only [mem_ball, dist_zero_right] using located
    have margin := (stable (v z) (fun i ↦ (norm_le_pi_norm (v z - v o) i).trans small.le)).1
    intro u hu
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have unit : ‖‖u‖⁻¹ • u‖ = 1 := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), hn.ne']
    obtain ⟨i, hi⟩ := margin _ unit
    have hit : 0 < ‖u‖⁻¹ * inner ℝ u (v z i) := by
      simpa only [real_inner_smul_left] using hr.trans_le hi
    exact ⟨i, by simpa only [real_inner_comm] using (mul_pos_iff_of_pos_left (inv_pos.mpr hn)).mp hit⟩
  have cols (i : «ι») := (hv i).mono inside
  have sumReg : ContDiffOn ℝ ∞ (fun x ↦ ∑ i, v x i) G :=
    ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ cols i)
  have root := matrixExponentialMomentInverse_contDiffOn G openG v aim cols
    ((ht.mono inside).sub sumReg) signed
  have smooth (i : «ι») : ContDiffOn ℝ ∞ (fun x ↦ w x i) G :=
    contDiffOn_const.add (((cols i).inner ℝ root).exp)
  refine ⟨openG, fun x i ↦ lt_add_of_pos_right _ (Real.exp_pos _), ?_, smooth, ?_⟩
  · intro x hx
    have full : (∑ i, Real.exp (inner ℝ (v x i) (matrixExponentialMomentInverse (v x) (aim x))) •
        v x i) = aim x := matrixExponentialMomentInverse_moment (v x) (signed x hx) (aim x)
    simp only [w, add_smul, one_smul, Finset.sum_add_distrib, full, aim]
    abel
  · intro K compact subset J
    obtain ⟨C, hC, bound⟩ := exists_compact_coefficient_jet_price (fun _ : «ι» ↦ K) (fun _ ↦ compact)
      (fun i x ↦ w x i) (fun i x hx ↦ (smooth i).contDiffAt (openG.mem_nhds (subset hx))) 0 J
    exact ⟨C, hC, fun i k hk x hx ↦ by simpa only [Nat.add_zero] using bound i k hk x hx⟩

/-- A change of linear coordinates preserves each registered exponential weight.
The inverse moment variable pulls back by the adjoint of the change of coordinates. -/
theorem registered_exact_moment_weight_change_coordinates
    {«ι» V W : Type*} [Fintype «ι»] [Nonempty «ι»]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (v : «ι» → V) (signed : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u)
    (target : V) (L : V ≃L[ℝ] W) (i : «ι») :
    1 + Real.exp (inner ℝ (v i) (matrixExponentialMomentInverse v (target - ∑ j, v j))) =
      1 + Real.exp (inner ℝ (L (v i)) (matrixExponentialMomentInverse (fun j ↦ L (v j))
        (L target - ∑ j, L (v j)))) := by
  classical
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  let A := L.toContinuousLinearMap
  let moved := fun j ↦ L (v j)
  let aim := target - ∑ j, v j
  let z := matrixExponentialMomentInverse moved (L target - ∑ j, moved j)
  have pair (x : V) (y : W) : inner ℝ x (A.adjoint y) = inner ℝ (L x) y :=
    A.adjoint_inner_right _ _
  have signedMoved (y : W) (hy : y ≠ 0) : ∃ j, 0 < inner ℝ (moved j) y := by
    have nonzero : A.adjoint y ≠ 0 := by
      intro h
      have eq := pair (L.symm y) y
      rw [h, inner_zero_right, L.apply_symm_apply] at eq
      exact hy (inner_self_eq_zero.mp eq.symm)
    obtain ⟨j, hj⟩ := signed (A.adjoint y) nonzero
    exact ⟨j, hj.trans_eq (pair (v j) y)⟩
  have pulled : matrixExponentialMoment v (A.adjoint z) = aim := by
    apply L.injective
    calc
      L (matrixExponentialMoment v (A.adjoint z)) = matrixExponentialMoment moved z := by
        simp only [matrixExponentialMoment, moved, map_sum, map_smul, pair]
      _ = L target - ∑ j, moved j := matrixExponentialMomentInverse_moment moved signedMoved _
      _ = L aim := by simp only [aim, moved, map_sub, map_sum]
  have roots : matrixExponentialMomentInverse v aim = A.adjoint z :=
    matrixExponentialMoment_injective v signed ((matrixExponentialMomentInverse_moment v signed aim).trans pulled.symm)
  change 1 + Real.exp (inner ℝ (v i) (matrixExponentialMomentInverse v aim)) =
    1 + Real.exp (inner ℝ (moved i) z)
  rw [roots, pair]

/-- The joint compact price also bounds the spatial derivatives with any one
allowed node tuple held fixed. The body only restricts node values. -/
theorem registered_exact_moment_weights_spatial_jet_price
    {P «ι» V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Fintype «ι»] [Nonempty «ι»]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (O : Set (X × P)) (hO : IsOpen O) (v : X × P → «ι» → V) (target : X × P → V)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun p ↦ v p i) O) (ht : ContDiffOn ℝ ∞ target O)
    (K : Set X) (body : Set P) (hK : IsCompact K) (hbody : IsCompact body)
    (inside : K ×ˢ body ⊆ O)
    (signed : ∀ p ∈ K ×ˢ body, ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v p i) u) :
    let aim := fun p ↦ target p - ∑ i, v p i
    let w := fun p i ↦ 1 + Real.exp (inner ℝ (v p i) (matrixExponentialMomentInverse (v p) (aim p)))
    ∀ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ body, ∀ i (k : ℕ), k ≤ J → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (fun y ↦ w (y, θ) i) x‖ ≤ C := by
  intro aim w J
  let G := {p ∈ O | ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v p i) u}
  have spec := registered_exact_moment_weights_with_jet_price O hO v target hv ht
  have openG : IsOpen G := spec.1
  have included : K ×ˢ body ⊆ G := fun p hp ↦ ⟨inside hp, signed p hp⟩
  obtain ⟨C, hC, joint⟩ := spec.2.2.2.2 (K ×ˢ body) (hK.prod hbody) included J
  refine ⟨C, hC, ?_⟩
  intro θ hθ i k hk x hx
  let f := fun p : X × P ↦ w p i
  let L := ContinuousLinearMap.inl ℝ X P
  let b : X × P := (0, θ)
  let shift := fun p : X × P ↦ b + p
  let U := shift ⁻¹' G
  have reg : ContDiffOn ℝ ∞ f G := spec.2.2.2.1 i
  have tr : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have op : IsOpen U := openG.preimage tr.continuous
  have dom : IsOpen (L ⁻¹' U) := op.preimage L.continuous
  have shifted : ContDiffOn ℝ ∞ (f ∘ shift) U := reg.comp tr.contDiffOn (fun _ hp ↦ hp)
  have path (y : X) : b + L y = (y, θ) := by simp [b, L]
  have loc : L x ∈ U := by
    change b + L x ∈ G
    rw [path]
    exact included ⟨hx, hθ⟩
  have chain := L.iteratedFDerivWithin_comp_right shifted op.uniqueDiffOn dom.uniqueDiffOn loc
    (i := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k dom loc, iteratedFDerivWithin_of_isOpen k op loc] at chain
  have slice : (fun y : X ↦ w (y, θ) i) = (f ∘ shift) ∘ L :=
    funext fun y ↦ congrArg f (path y).symm
  have translate : iteratedFDeriv ℝ k (f ∘ shift) (L x) = iteratedFDeriv ℝ k f (x, θ) :=
    (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) k b (L x)).trans
      (congrArg (iteratedFDeriv ℝ k f) (path x))
  rw [slice, chain, translate]
  apply ((iteratedFDeriv ℝ k f (x, θ)).norm_compContinuousLinearMap_le (fun _ : Fin k ↦ L)).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have normL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ X P
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) normL)).trans
    (joint i k hk (x, θ) ⟨hx, hθ⟩)

/-- Uniform spatial derivative bounds on every fixed vector give the same
bound on the operator field, including at order zero. -/
theorem norm_iteratedFDeriv_operator_le_of_fixed_vectors
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : X → V →L[ℝ] F) (x : X) (k : ℕ) (smooth : ContDiffAt ℝ k A x)
    {ell C : ℝ} (hell : 0 ≤ ell) (hC : 0 ≤ C)
    (fixed : ∀ v : V, ell^k * ‖iteratedFDeriv ℝ k (fun y ↦ A y v) x‖ ≤ C * ‖v‖) :
    ell^k * ‖iteratedFDeriv ℝ k A x‖ ≤ C := by
  have hscale := pow_nonneg hell k
  have scaled : ‖ell^k • iteratedFDeriv ℝ k A x‖ = ell^k * ‖iteratedFDeriv ℝ k A x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
  rw [← scaled]
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro directions
  have hprod : 0 ≤ ∏ j, ‖directions j‖ := Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hprod)
  intro v
  let eval : (V →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have read : (iteratedFDeriv ℝ k A x directions) v =
      iteratedFDeriv ℝ k (fun y ↦ A y v) x directions := by
    change eval.compContinuousMultilinearMap (iteratedFDeriv ℝ k A x) directions =
      iteratedFDeriv ℝ k (eval ∘ A) x directions
    rw [eval.iteratedFDeriv_comp_left smooth le_rfl]
  change ‖ell^k • ((iteratedFDeriv ℝ k A x directions) v)‖ ≤ (C * ∏ j, ‖directions j‖) * ‖v‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale, read]
  calc
    _ ≤ ell^k * (‖iteratedFDeriv ℝ k (fun y ↦ A y v) x‖ * ∏ j, ‖directions j‖) :=
      mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ k (fun y ↦ A y v) x).le_opNorm directions) hscale
    _ = (ell^k * ‖iteratedFDeriv ℝ k (fun y ↦ A y v) x‖) * ∏ j, ‖directions j‖ := (mul_assoc _ _ _).symm
    _ ≤ (C * ‖v‖) * ∏ j, ‖directions j‖ := mul_le_mul_of_nonneg_right (fixed v) hprod
    _ = _ := by ring

end CriticalEmbedding.Endpoint
end

