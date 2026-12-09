import CriticalEmbedding.SignedPencils.P03.RawSchurGraphElection
import CriticalEmbedding.SignedPencils.P03.SchurMarkedDimension

/-! # Remove the auxiliary frame from the moving marked Schur election

The chart inputs may contain the moving held space, its register, all
mark coordinates and the normalized witnesses. Their projections keep
the original raw parameter, the auxiliary change of frame and every
direction. One full-measure raw set then handles every mark and every
subsequently selected immersed direction patch. The numerical fee uses
the actual lower register dimension `n/20-1`.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeMarkedSchurElection

open Module Set Function MeasureTheory Filter
open CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped ContDiff MeasureTheory

abbrev joinedDim (k g : ℕ) := finrank ℝ (RealChartSpace k × RealChartSpace g)
abbrev JoinedRaw (k g : ℕ) := RealChartSpace (joinedDim k g)

/-- This fixed coordinate choice includes the raw and frame parameters
before either the mark or the direction patch is selected. -/
def joinRaw (k g : ℕ) :
    (RealChartSpace k × RealChartSpace g) ≃L[ℝ] JoinedRaw k g :=
  (finBasis ℝ (RealChartSpace k × RealChartSpace g)).equivFun.toContinuousLinearEquiv

theorem joinedDim_eq (k g : ℕ) : joinedDim k g=k+g := by
  simp [joinedDim,RealChartSpace,Module.finrank_prod]

section Projection

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {k g G d : ℕ} {I : Type*} [Countable I]

/-- A countable family of true projected charts pays for arbitrary
mark variables. An invertible gauge is chosen once after the raw value,
and before all the direction patches quantified in the conclusion. -/
theorem ae_raw_avoids_of_gauged_charts
    (bad : RealChartSpace k → Z → (Fin G → X) → Prop)
    (lifted : RealChartSpace k → RealChartSpace g → Z → (Fin G → X) → Prop)
    (gauges : Set (RealChartSpace g)) (openG : IsOpen gauges) (liveG : gauges.Nonempty)
    (preserve : ∀ q a,a∈gauges → ∀ z u,bad q z u → lifted q a z u)
    (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (parameter : ∀ i,RealChartSpace (m i) → JoinedRaw k g)
    (directions : ∀ i,RealChartSpace (m i) → Fin G → X)
    (dim : ∀ i,m i<joinedDim k g+G*d)
    (hp : ∀ i,DifferentiableOn ℝ (parameter i) (O i))
    (hd : ∀ i,DifferentiableOn ℝ (directions i) (O i))
    (cover : ∀ q a,a∈gauges → ∀ z u,lifted q a z u →
      ∃ i t,t∈O i ∧ parameter i t=joinRaw k g (q,a) ∧ directions i t=u) :
    ∀ᵐ q : RealChartSpace k,∀ (V : Set (Fin G → RealChartSpace d))
      (F : (Fin G → RealChartSpace d) → Fin G → X) (z : Fin G → RealChartSpace d),
      IsOpen V → z∈V → ContDiffAt ℝ ∞ F z → Injective (fderiv ℝ F z) →
        ∃ y∈V,∀ a : Z,¬bad q a (F y) := by
  have h := ae_directionTupleFiberRegular m O parameter directions dim hp hd
  let e := joinRaw k g
  let μ : Measure (RealChartSpace k × RealChartSpace g) :=
    (volume : Measure (RealChartSpace k)).prod volume
  haveI : (Measure.map e μ).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have measure : QuasiMeasurePreserving e μ volume :=
    ⟨e.continuous.measurable,absolutelyContinuous_of_isAddLeftInvariant
      (Measure.map e μ) volume (NeZero.ne _)⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (measure.ae h)] with q hq
  obtain ⟨a,ha,regular⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (openG.measure_pos volume liveG).ne' (ae_restrict_of_ae hq)
  intro V F z hV hz hF mono
  obtain ⟨y,hy,avoid⟩ := regular V F z hV hz hF mono
  refine ⟨y,hy,?_⟩
  intro b failure
  obtain ⟨i,t,ht,hparam,hdir⟩ := cover q a ha b (F y) (preserve q a ha b (F y) failure)
  exact avoid i t ht hparam hdir

end Projection

section Gauges

variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

abbrev gaugeDim := finrank ℝ (K →L[ℝ] K)

/-- The coordinate gauge acts on exactly the original kernel model. -/
def gaugeReadout : RealChartSpace (gaugeDim K) ≃L[ℝ] (K →L[ℝ] K) :=
  (finBasis ℝ (K →L[ℝ] K)).equivFun.toContinuousLinearEquiv.symm

def invertibleGauges : Set (RealChartSpace (gaugeDim K)) :=
  {a | (gaugeReadout K a).IsInvertible}

theorem invertibleGauges_open : IsOpen (invertibleGauges K) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (gaugeReadout K).continuous

theorem invertibleGauges_nonempty : (invertibleGauges K).Nonempty := by
  refine ⟨(gaugeReadout K).symm (ContinuousLinearMap.id ℝ K),?_⟩
  change (gaugeReadout K ((gaugeReadout K).symm (ContinuousLinearMap.id ℝ K))).IsInvertible
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨ContinuousLinearEquiv.refl ℝ K,rfl⟩

end Gauges

section OriginalFrames

variable {X K Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {k G d r : ℕ} {I : Type*} [Countable I]
  (W : Z → Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Z → Submodule ℝ X)

private local instance movingFormGroup (z : Z) : AddCommGroup (W z) :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The held form space and its tested register may vary with the mark.
The graph frame and every eligible mark are the original ones. The
only extra variable used in the proof is removed from the conclusion. -/
theorem ae_original_ordered_schur_of_charts
    (eligible : RealChartSpace k → Z → Prop)
    (T : (q : RealChartSpace k) → (z : Z) → eligible q z → K →ₗ[ℝ] W z)
    (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (parameter : ∀ i,RealChartSpace (m i) → JoinedRaw k (gaugeDim K))
    (directions : ∀ i,RealChartSpace (m i) → Fin G → X)
    (dim : ∀ i,m i<joinedDim k (gaugeDim K)+G*d)
    (hp : ∀ i,DifferentiableOn ℝ (parameter i) (O i))
    (hd : ∀ i,DifferentiableOn ℝ (directions i) (O i))
    (cover : ∀ q a,a∈invertibleGauges K → ∀ (z : Z) (hz : eligible q z) (u : Fin G → X),
      orderedSchurFailureTuple (W z) (P z) r ((T q z hz).comp (gaugeReadout K a).toLinearMap) u →
      ∃ i t,t∈O i ∧ parameter i t=joinRaw k (gaugeDim K) (q,a) ∧ directions i t=u) :
    ∀ᵐ q : RealChartSpace k,∀ (V : Set (Fin G → RealChartSpace d))
      (F : (Fin G → RealChartSpace d) → Fin G → X) (z : Fin G → RealChartSpace d),
      IsOpen V → z∈V → ContDiffAt ℝ ∞ F z → Injective (fderiv ℝ F z) →
        ∃ y∈V,∀ (a : Z) (ha : eligible q a),
          ¬orderedSchurFailureTuple (W a) (P a) r (T q a ha) (F y) := by
  let bad := fun q z (u : Fin G → X) => ∃ hz : eligible q z,
    orderedSchurFailureTuple (W z) (P z) r (T q z hz) u
  let lifted := fun q a z (u : Fin G → X) => ∃ hz : eligible q z,
    orderedSchurFailureTuple (W z) (P z) r ((T q z hz).comp (gaugeReadout K a).toLinearMap) u
  have preserve (q a) (ha : a∈invertibleGauges K) (z : Z) (u : Fin G → X)
      (h : bad q z u) : lifted q a z u := by
    obtain ⟨hz,hzbad⟩ := h
    obtain ⟨e,he⟩ := (show (gaugeReadout K a).IsInvertible from ha)
    refine ⟨hz,?_⟩
    rw [←he]
    exact orderedSchurFailureTuple_reindex (W z) (P z) (T q z hz) u e.toLinearEquiv.symm hzbad
  have cover' (q a) (ha : a∈invertibleGauges K) (z : Z) (u : Fin G → X)
      (h : lifted q a z u) :
      ∃ i t,t∈O i ∧ parameter i t=joinRaw k (gaugeDim K) (q,a) ∧ directions i t=u := by
    obtain ⟨hz,hzbad⟩ := h
    exact cover q a ha z hz u hzbad
  filter_upwards [ae_raw_avoids_of_gauged_charts bad lifted (invertibleGauges K)
    (invertibleGauges_open K) (invertibleGauges_nonempty K) preserve m O parameter directions dim hp hd cover']
    with q hq
  intro V F z hV hz hF mono
  obtain ⟨y,hy,avoid⟩ := hq V F z hV hz hF mono
  exact ⟨y,hy,fun a ha hbad => avoid a ⟨ha,hbad⟩⟩

end OriginalFrames

section AbsoluteFee

def originalSchurJ (n : ℕ) := 13603*(Nat.sqrt n+1)
def originalHighDimension (n : ℕ) := n-(pencilTestDim 96 n+1)
def originalRestrictedFee (n r : ℕ) := 64*((n/20-1)-(originalSchurJ n+64*r+1))

/-- The lower register rank is paid literally, including its lost one
dimension. The square-root allowance includes perfect-square n. -/
theorem original_registered_schur_fee {n r : ℕ} (large : 1000000000000≤n)
    (logarithmic : pencilTestDim 96 n+1≤n/1000) (corank : r<2*(Nat.sqrt n+1)) :
    64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r := by
  have root : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr large
  have scale : 1000000*Nat.sqrt n≤n :=
    (Nat.mul_le_mul_right (Nat.sqrt n) root).trans (by simpa only [pow_two] using Nat.sqrt_le' n)
  unfold originalHighDimension originalRestrictedFee originalSchurJ
  omega

/-- This threshold is fixed before all manifold, metric, register and
rotation data. Only the fixed logarithmic corank-96 bound enters it. -/
theorem absolute_original_registered_schur_fee (N₀ : ℕ) :
    ∃ N : ℕ,N₀≤N ∧ ∀ n,N≤n → ∀ r,r<2*(Nat.sqrt n+1) →
      64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r := by
  obtain ⟨D,hD⟩ := CriticalEmbedding.SignedPencils.P02.eventually_pencilTestDim_div
    96 1000 (by norm_num) (by norm_num)
  refine ⟨max N₀ (max D 1000000000000),le_max_left _ _,?_⟩
  intro n hn r hr
  have tail : max D 1000000000000≤n := (le_max_right N₀ _).trans hn
  exact original_registered_schur_fee ((le_max_right D _).trans tail)
    (hD n ((le_max_left D _).trans tail)).2 hr

/-- A chart may use the actual larger register dimension. Its raw and
gauge coordinates both remain on the right side of the strict bound. -/
theorem original_registered_chart_dimension {n r raw gauge dim marks ell : ℕ}
    (budget : 64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r)
    (marked : marks≤n+1+n/20) (register : n/20-1≤ell)
    (cost : dim+64*(ell-(originalSchurJ n+64*r+1))≤raw+gauge+marks+64*n) :
    dim<raw+gauge+64*originalHighDimension n := by
  unfold originalRestrictedFee at budget
  omega

end AbsoluteFee

#print axioms ae_raw_avoids_of_gauged_charts
#print axioms ae_original_ordered_schur_of_charts
#print axioms absolute_original_registered_schur_fee
#print axioms original_registered_chart_dimension

end CriticalEmbedding.Coefficients.NativeMarkedSchurElection
