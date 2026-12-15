import CriticalEmbedding.Feedback.NormalPriceRows
import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps
import CriticalEmbedding.Foundations.Phase1.KernelUniform

/-! Pulling a full-order inverse tariff back to the original installed row.
No derivative of the pointwise auxiliary right inverse is required. -/
noncomputable section
open Set Function Metric Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

variable {S V : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The entire compact image of bounded right-invertible pairs is used.
The inverse being differentiated is the genuine weighted row inverse, not
the witness of surjectivity and not a discontinuously selected section. -/
theorem registered_closed_inverse_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < met q q)
    (fee bound : ℝ) (J : ℕ) :
    ∃ price > (0:ℝ), ∀ B : S →L[ℝ] V, ‖B‖ ≤ fee →
      (∃ R : V →L[ℝ] S, B.comp R = ContinuousLinearMap.id ℝ V ∧ ‖R‖ ≤ bound) →
      FullMetricRowJetPrice met J price B := by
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
  let reader : (S →L[ℝ] V) → V →L[ℝ] S := metricRowRightInverse met
  have smooth (B : S →L[ℝ] V) (h : B ∈ family) : ContDiffAt ℝ ∞ reader B := by
    have tr : ContDiffAt ℝ ∞ (metricRowTranspose : (S →L[ℝ] V) → _) B :=
      contDiff_metricRowTranspose.contDiffAt
    have gram : ContDiffAt ℝ ∞ (metricRowGram met : (S →L[ℝ] V) → _) B := by
      change ContDiffAt ℝ ∞ (fun T : S →L[ℝ] V =>
        T.comp (met.symm.toContinuousLinearMap.comp (metricRowTranspose T))) B
      exact contDiffAt_id.clm_comp (contDiffAt_const.clm_comp tr)
    have inv : ContDiffAt ℝ ∞ (fun T : S →L[ℝ] V => (metricRowGram met T).inverse) B :=
      ((metricRowGram_isInvertible met positive B (onto B h)).contDiffAt_map_inverse (n:=∞)).comp B gram
    change ContDiffAt ℝ ∞ (fun T : S →L[ℝ] V =>
      met.symm.toContinuousLinearMap.comp ((metricRowTranspose T).comp (metricRowGram met T).inverse)) B
    exact contDiffAt_const.clm_comp (tr.clm_comp inv)
  have each (k : ℕ) : ∃ C > (0:ℝ), ∀ B ∈ family, ‖iteratedFDeriv ℝ k reader B‖ ≤ C := by
    have continuous : ContinuousOn (iteratedFDeriv ℝ k reader) family :=
      fun B h => ((smooth B h).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C,pay⟩ := compact.exists_bound_of_continuousOn continuous
    exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun B h => (pay B h).trans (le_max_left _ _)⟩
  choose cost pos paid using each
  let total := ∑ i ∈ Finset.range (J+1),cost i
  have charge {k : ℕ} (hk : k ≤ J) : cost k ≤ total :=
    Finset.single_le_sum (fun j _ => (pos j).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨total,(pos 0).trans_le (charge (Nat.zero_le J)),?_⟩
  rintro B hB ⟨R,hR,small⟩
  have h : B ∈ family := by
    refine ⟨(B,R),⟨⟨?_,?_⟩,hR⟩,rfl⟩
    · simpa only [rows,mem_closedBall,dist_zero_right] using hB
    · simpa only [rightSet,mem_closedBall,dist_zero_right] using small
  have prices (k : ℕ) (hk : k ≤ J) : ‖iteratedFDeriv ℝ k reader B‖ ≤ total :=
    (paid k B h).trans (charge hk)
  refine ⟨onto B h,metricRowRightInverse_rightInverse met positive B (onto B h),?_,prices⟩
  simpa only [reader,norm_iteratedFDeriv_zero] using prices 0 (Nat.zero_le _)

local notation "Pos" => {a:ℝ // 0 < a}

private theorem registered_smaller_price {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {J D₀ : ℕ} {v t : Pos} {Z U : Set X}
    {f : X → Y} {P Q : ℝ} (price : WeightedJetBound D₀ t U f P)
    (hj : J ≤ D₀) (tiny : (v:ℝ) ≤ (t:ℝ)) (sub : Z ⊆ U) (small : P ≤ Q) :
    WeightedJetBound J v Z f Q := by
  refine ⟨price.1.trans small,?_⟩
  intro k hk z hz
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2.le tiny k) (norm_nonneg _)).trans
    ((price.2 k (hk.trans hj) z (sub hz)).trans small)


section
variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] {S₀ : Type}
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
local notation "Model" => E n
local notation "Target" => E (criticalDim n)
local notation "Out" => E k

/-- To be passed as the forcing to the installed chart constructor. Its
eight-radius collar is equal to one on the actual four-radius mask. -/
def registeredRoomForce (y : Model) (u : Pos) (force : Model → StrongDual ℝ S₀) :
    Model → StrongDual ℝ S₀ :=
  fun z => materialScaledBump y ⟨2*(u:ℝ),mul_pos two_pos u.2⟩ z • force z

theorem registeredRoomForce_contDiffOn (y : Model) (u : Pos)
    {force : Model → StrongDual ℝ S₀} {U : Set Model}
    (regular : ContDiffOn ℝ ∞ force U) : ContDiffOn ℝ ∞ (registeredRoomForce y u force) U :=
  (materialScaledBump_contDiff y _).contDiffOn.smul regular

/-- The old center, underlying metric and installed map are unchanged.
Choose the inverse fee before the actual site, force and aperture. Both
the target and source inclusions are inherited from the paid 256u ball.
All positive test lengths through 2*(128u), not just 128u, are covered. -/
theorem registered_paid_normal_room
    (metric : S₀ ≃L[ℝ] StrongDual ℝ S₀) (positive : ∀ q:S₀, q ≠ 0 → 0 < metric q q)
    (fee bound : ℝ) (J : ℕ) :
    ∃ price > (0:ℝ), ∀ {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (N : NormalMeanChart S₀ k F e σ) (y : Model) (u t : Pos) (obs source : Set Model)
      (L : ℕ) (η : ℝ) (force : Model → StrongDual ℝ S₀),
      J ≤ L → η ≤ 1 → 256*(u:ℝ) ≤ (t:ℝ) →
      let V := closedBall y (t:ℝ)
      V ⊆ obs ∩ N.domain → obs ⊆ source →
      N.metric = (fun _ => metric) →
      (∀ z ∈ closedBall y ((t:ℝ)/2), N.forcing =ᶠ[𝓝 z] registeredRoomForce y u force) →
      (∀ z ∈ V, ∃ R : Out →L[ℝ] S₀, (N.row z).comp R = ContinuousLinearMap.id ℝ Out ∧ ‖R‖ ≤ bound) →
      WeightedJetBound L t V N.row fee →
      WeightedJetBound L t V (fderiv ℝ N.row) fee →
      WeightedJetBound L t V N.frame (1+η) →
      ∃ R : NormalMeanChart S₀ k F e σ,
        R.stress = N.stress ∧ R.metric = N.metric ∧ R.row = N.row ∧ R.frame = N.frame ∧
        R.forcing = N.forcing ∧ EqOn R.forcing force (closedBall y (4*(u:ℝ))) ∧
        (∀ z ∈ R.domain, N.groundVector z = R.groundVector z) ∧
        R.domain ⊆ obs ∧ R.domain ⊆ source ∧
        (∀ z ∈ R.domain, R.metric z = metric) ∧
        PurchasedNormalRowBounds R metric J R.domain (128*(u:ℝ)) fee price ∧
        R.support = closedBall y (8*(u:ℝ)) ∧
        closedBall y (16*(u:ℝ)) ⊆ R.domain ∧
        R.domain ⊆ ball y (32*(u:ℝ)) ∧
        closedBall y (64*(u:ℝ)) ⊆ source ∧
        IsCompact (closure R.domain) ∧ closure R.domain ⊆ e.target := by
  obtain ⟨price,hp,pay⟩ := registered_closed_inverse_price (V:=Out) metric positive fee bound (J+513)
  refine ⟨price,hp,?_⟩
  intro F e σ N y u t obs source L η force hj eh width V inV seen met active right row high frame
  have hu := u.property
  let U := ball y (32*(u:ℝ))
  have half : U ⊆ closedBall y ((t:ℝ)/2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [hu,width]))
  have inner : closedBall y ((t:ℝ)/2) ⊆ V :=
    closedBall_subset_closedBall (half_le_self t.2.le)
  have broad : closure U ⊆ V :=
    (closure_minimal (show U ⊆ V from half.trans inner) isClosed_closedBall)
  have domain : U ⊆ N.domain := (half.trans inner).trans (inV.trans inter_subset_right)
  have observed : V ⊆ obs := inV.trans inter_subset_left
  have vanish (z : Model) (hz : z ∈ U) (off : z ∉ closedBall y (8*(u:ℝ))) :
      N.forcing z = 0 := by
    rw [(active z (half hz)).eq_of_nhds]
    let v : Pos := ⟨2*(u:ℝ),mul_pos two_pos u.2⟩
    have dead : z ∉ tsupport (materialScaledBump y v) := by
      rw [materialScaledBump_tsupport,show 4*(v:ℝ) = 8*(u:ℝ) by dsimp [v]; ring]
      exact off
    change materialScaledBump y v z • force z = 0
    rw [image_eq_zero_of_notMem_tsupport dead,zero_smul]
  let R : NormalMeanChart S₀ k F e σ := {
    domain := U
    openDomain := isOpen_ball
    inside := domain.trans N.inside
    support := closedBall y (8*(u:ℝ))
    compact := isCompact_closedBall _ _
    buffered := closedBall_subset_ball (show 8*(u:ℝ)<32*(u:ℝ) by linarith only [hu])
    stress := N.stress
    metric := N.metric
    row := N.row
    frame := N.frame
    forcing := N.forcing
    metricSmooth := N.metricSmooth.mono domain
    rowSmooth := N.rowSmooth.mono domain
    frameSmooth := N.frameSmooth.mono domain
    forcingSmooth := N.forcingSmooth.mono domain
    positive := fun z hz => N.positive z (domain hz)
    onto := fun z hz => N.onto z (domain hz)
    vanishes := vanish
    normal := fun z hz => N.normal z (domain hz)
    shape := fun z hz => N.shape z (domain hz) }
  have here : U ⊆ V := half.trans inner
  refine ⟨R,rfl,rfl,rfl,rfl,rfl,?_,fun _ _ => rfl,here.trans observed,
      here.trans (observed.trans seen),fun z _ => congrFun met z,?_,rfl,
      closedBall_subset_ball (show 16*(u:ℝ)<32*(u:ℝ) by linarith only [hu]),Subset.rfl,
      (closedBall_subset_closedBall (by linarith only [hu,width])).trans (observed.trans seen),
      (isCompact_closedBall y (t:ℝ)).of_isClosed_subset isClosed_closure broad,
      broad.trans ((inV.trans inter_subset_right).trans N.inside)⟩
  · intro z hz
    change N.forcing z = force z
    have live : z ∈ closedBall y ((t:ℝ)/2) :=
      closedBall_subset_closedBall (by linarith only [hu,width]) hz
    rw [(active z live).eq_of_nhds]
    let v : Pos := ⟨2*(u:ℝ),mul_pos two_pos u.2⟩
    change materialScaledBump y v z • force z = force z
    have hp₀ := mem_closedBall.mp hz
    rw [materialScaledBump_one y v (by dsimp [v]; linarith only [hp₀]),one_smul]
  · constructor
    · intro z hz
      have bounded : ‖N.row z‖ ≤ fee := by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
          row.2 0 (Nat.zero_le L) z (here hz)
      exact pay (N.row z) bounded (right z (here hz))
    · intro v hv Z hZ
      have sub := hZ.trans here
      have small : (v:ℝ) ≤ (t:ℝ) := by linarith only [width,hv]
      exact ⟨registered_smaller_price row hj small sub le_rfl,
        registered_smaller_price high hj small sub le_rfl,
        registered_smaller_price frame hj small sub (by linarith only [eh])⟩

end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
