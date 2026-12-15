import CriticalEmbedding.Endpoint.NativeUniformKernelPrices
import CriticalEmbedding.Endpoint.MaterialTargetJets

/-! Buy the movement tolerance before choosing the chart.  This uses only a
uniform pointwise bound on right inverses. No smooth choice of a witness
and no derivative of an electable inverse is needed. -/
noncomputable section
open Set Function Metric Filter Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace ENNReal NNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Installation Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

section Uniform
variable {S V : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem registered_projected_column_tolerance
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S,q ≠ 0 → 0 < met q q)
    (fee bound M L γ : ℝ) (hp : 0 ≤ L) (margin : 0 < γ) :
    ∃ K > (0:ℝ), ∃ η > (0:ℝ), η ≤ 1 ∧
    ∀ B C : S →L[ℝ] V, ‖B‖ ≤ fee → ‖C‖ ≤ fee →
      (∃ R : V →L[ℝ] S, B.comp R = ContinuousLinearMap.id ℝ V ∧ ‖R‖ ≤ bound) →
      (∃ R : V →L[ℝ] S, C.comp R = ContinuousLinearMap.id ℝ V ∧ ‖R‖ ≤ bound) →
      ‖C - B‖ ≤ η →
      ‖metricKernelProjection (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv C -
        metricKernelProjection (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B‖ ≤ 1/4 ∧
      ∀ H G : StrongDual ℝ S, ‖H‖ ≤ M → ‖G-H‖ ≤ L*η →
      ‖metricKernelProjection met B (met.symm H)‖ ≤ K ∧
      ‖metricKernelProjection met C (met.symm G) - metricKernelProjection met B (met.symm H)‖ ≤ γ/2 := by
  classical
  let rows := closedBall (0 : S →L[ℝ] V) fee
  let rightSet := closedBall (0 : V →L[ℝ] S) bound
  let paired := {p : (S →L[ℝ] V) × (V →L[ℝ] S) |
    p.1.comp p.2 = ContinuousLinearMap.id ℝ V}
  have closed : IsClosed paired := by
    have continuous : Continuous (fun p : (S →L[ℝ] V) × (V →L[ℝ] S) => p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    exact isClosed_eq continuous continuous_const
  let family := Prod.fst '' ((rows ×ˢ rightSet) ∩ paired)
  have compact : IsCompact family :=
    (((isCompact_closedBall (0 : S →L[ℝ] V) fee).prod (isCompact_closedBall (0 : V →L[ℝ] S) bound)).inter_right closed).image continuous_fst
  have onto (B : S →L[ℝ] V) (h : B ∈ family) : Surjective B := by
    obtain ⟨⟨T,R⟩,⟨_,hTR⟩,hT⟩ := h
    change T.comp R = ContinuousLinearMap.id ℝ V at hTR
    change T=B at hT
    subst T
    intro v
    exact ⟨R v,DFunLike.congr_fun hTR v⟩

  have registered (B : S →L[ℝ] V) (hB : ‖B‖ ≤ fee)
      (inv : ∃ R : V →L[ℝ] S, B.comp R = ContinuousLinearMap.id ℝ V ∧ ‖R‖ ≤ bound) :
      B ∈ family := by
    obtain ⟨R,hR,small⟩ := inv
    refine ⟨(B,R),⟨⟨?_,?_⟩,hR⟩,rfl⟩
    · simpa only [rows,mem_closedBall,dist_zero_right] using hB
    · simpa only [rightSet,mem_closedBall,dist_zero_right] using small
  let cover := family ×ˢ closedBall (0 : StrongDual ℝ S) (M + L)
  let projected := fun p : (S →L[ℝ] V) × StrongDual ℝ S =>
    metricKernelProjection met p.1 (met.symm p.2)
  have compactAll : IsCompact cover := compact.prod (isCompact_closedBall _ _)
  have proj : ContDiffOn ℝ ∞ (metricKernelProjection met : (S →L[ℝ] V) → _) family :=
    contDiffOn_metricKernelProjection (fun _ : S →L[ℝ] V => met) id contDiffOn_const
      contDiff_id.contDiffOn (fun _ _ => positive) onto
  have cont : ContinuousOn projected cover :=
    (proj.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
      (met.symm.continuous.comp continuous_snd).continuousOn
  obtain ⟨K,hK⟩ := compactAll.exists_bound_of_continuousOn cont
  obtain ⟨δ,hδ,applyMove⟩ := Metric.uniformContinuousOn_iff.mp
    (compactAll.uniformContinuousOn_of_continuous cont) (γ/2) (half_pos margin)
  let normal := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have smooth : ContDiffOn ℝ ∞ (metricKernelProjection normal : (S →L[ℝ] V) → _) family :=
    contDiffOn_metricKernelProjection (fun _ : S →L[ℝ] V => normal) id contDiffOn_const
      contDiff_id.contDiffOn (fun _ _ q hq => real_inner_self_pos.mpr hq) onto
  obtain ⟨ζ,hζ,rMove⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous smooth.continuousOn) (1/4) (by norm_num)
  let η := min (min 1 (ζ/2)) (δ/(2+L))
  have pos : 0 < η := lt_min (lt_min one_pos (half_pos hζ)) (by positivity)
  have unit : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have touch : η + L*η < δ := by
    have ht := (le_div_iff₀ (show 0 < 2+L by positivity)).mp
      (show η ≤ δ/(2+L) from min_le_right _ _)
    linarith only [ht,pos]
  refine ⟨max K 1,zero_lt_one.trans_le (le_max_right _ _),η,pos,unit,?_⟩
  intro B C hB hC invB invC movement
  constructor
  · have closeRow : _root_.dist C B < ζ := by
      rw [dist_eq_norm]
      exact movement.trans_lt (lt_of_le_of_lt
        ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hζ))
    simpa only [dist_eq_norm,normal] using
      (rMove C (registered C hC invC) B (registered B hB invB) closeRow).le
  intro H G base shift
  have HB : (B,H) ∈ cover :=
    ⟨registered B hB invB,mem_closedBall.mpr (by rw [dist_zero_right];exact base.trans (le_add_of_nonneg_right hp))⟩
  have GC : (C,G) ∈ cover := by
    refine ⟨registered C hC invC,mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    have upper := mul_le_of_le_one_right hp unit
    exact (norm_le_norm_sub_add G H).trans ((add_le_add (shift.trans upper) base).trans_eq (add_comm ..))
  have close : _root_.dist (C,G) (B,H) < δ := by
    change max (_root_.dist C B) (_root_.dist G H) < δ
    rw [dist_eq_norm,dist_eq_norm]
    exact max_lt (movement.trans_lt (lt_of_le_of_lt
      (le_add_of_nonneg_right (mul_nonneg hp pos.le)) touch))
      (shift.trans_lt (lt_of_le_of_lt (le_add_of_nonneg_left pos.le) touch))
  refine ⟨(hK (B,H) HB).trans (le_max_left _ _),?_⟩
  simpa only [dist_eq_norm,projected] using (applyMove (C,G) GC (B,H) HB close).le

end Uniform

open PrimaryGaussianTransport

/-- One tolerance, before the failure and the choice of angular body,
buys both a common graph at the selected point and the column-motion
hypothesis of the measured sheet. The kernel coordinates are read on
the very same chart using the fixed orthogonal frame at the center. -/
theorem registered_physical_column_tolerance
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {n k : ℕ} (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S,q ≠ 0 → 0 < met q q)
    (fee bound M₀ L γ : ℝ) (hp : 0 ≤ L) (margin : 0 < γ) :
    ∃ K > (0:ℝ), ∃ η > (0:ℝ), η ≤ 1 ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
        {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
        (R : NormalMeanChart S k F e σ) (y : R.domain),
      (∀ z ∈ R.domain, R.metric z = met) →
      (∀ z ∈ R.domain, ‖R.row z‖ ≤ fee) →
      (∀ z ∈ R.domain, ∃ A : E k →L[ℝ] S,
        (R.row z).comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound) →
      (∀ z ∈ R.domain, ‖R.row z - R.row y.val‖ ≤ η) →
      (∀ z ∈ R.domain, ‖graphRieszProjection R z - graphRieszProjection R y.val‖ ≤ 1/4) ∧
      ∀ (c : KernelAtlasChart R.row (R.row y.val).ker y.val),
        c.coordinates = (R.row y.val).ker.orthogonalProjectionOnto →
        ∀ (inGraph : R.domain ⊆ c.domain) {d : ℕ}
          (frame : (R.row y.val).ker ≃ₗᵢ[ℝ] E d) (column : R.domain → StrongDual ℝ S),
        let coordinates := fun z : R.domain =>
          (c.fiberEquiv z.val (inGraph z.property)).symm.trans frame.toContinuousLinearEquiv
        let vector := fun z : R.domain => coordinates z (R.projectMean z.val z.property (column z))
        ‖column y‖ ≤ M₀ → (∀ z, ‖column z - column y‖ ≤ L*η) →
        ‖vector y‖ ≤ K ∧ ∀ z, ‖vector z - vector y‖ ≤ γ/2 := by
  obtain ⟨K,pos,η,small,one,paid⟩ :=
    registered_projected_column_tolerance (V:=E k) met positive fee bound M₀ L γ hp margin
  refine ⟨K,pos,η,small,one,?_⟩
  intro M _ _ _ F e σ R y fixed rows right movement
  have both (z : E n) (hz : z ∈ R.domain) :=
    paid (R.row y.val) (R.row z) (rows _ y.property) (rows _ hz)
      (right _ y.property) (right _ hz) (movement z hz)
  constructor
  · intro z hz
    have spelling (x : E n) : graphRieszProjection R x =
        metricKernelProjection (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (R.row x) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [spelling z, spelling y.val]
    exact (both z hz).1
  intro c projected inGraph d frame column coordinates vector center changed
  let solution := fun z : R.domain => (R.projectMean z.val z.property (column z) : S)
  have solutionEq (z : R.domain) :
      solution z = metricKernelProjection met (R.row z.val) (met.symm (column z)) := by
    change metricKernelProjection (R.metric z.val) (R.row z.val)
      ((R.metric z.val).symm (column z)) = _
    rw [fixed _ z.property]
  have bounds (z : R.domain) : ‖solution y‖ ≤ K ∧ ‖solution z - solution y‖ ≤ γ/2 := by
    rw [solutionEq y,solutionEq z]
    exact (both z.val z.property).2 _ _ center (changed z)
  have representation (z : R.domain) : vector z = frame (c.coordinates (solution z)) := by
    rw [show c.coordinates (solution z) =
      (c.fiberEquiv z.val (inGraph z.property)).symm (R.projectMean z.val z.property (column z))
        from c.coordinates_eq _ _ _]
    rfl
  have bound (x : S) : ‖c.coordinates x‖ ≤ ‖x‖ := by
    rw [projected]
    exact (R.row y.val).ker.norm_orthogonalProjectionOnto_apply_le _
  constructor
  · rw [representation,frame.norm_map]
    exact (bound _).trans (bounds y).1
  · intro z
    rw [representation z,representation y,←map_sub,frame.norm_map,←map_sub]
    exact (bound _).trans (bounds z).2

#print axioms registered_projected_column_tolerance
#print axioms registered_physical_column_tolerance
end CriticalEmbedding.Endpoint
