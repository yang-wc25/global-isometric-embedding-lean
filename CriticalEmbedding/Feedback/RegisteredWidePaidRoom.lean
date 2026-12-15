import CriticalEmbedding.Feedback.RegisteredMeasuredOwnerAtlas

/-! The full measured chart and its narrow, mask-supported restriction
are funded by one jet receipt. The halo used below is the *original*
closed t/2 agreement set of the installed forcing. -/
noncomputable section
open Set Function Metric Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8300
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {a:ℝ // 0<a}
private theorem wide_restrict_price {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
/-- A second restriction, not a change of scale. No assumption beyond
the installed half-ball is used to remove the forcing off its support. -/
theorem registered_wide_normal_room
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
        PurchasedNormalRowBounds R metric J R.domain (min (128*(u:ℝ)) (1/2)) fee price ∧
        R.support = closedBall y (8*(u:ℝ)) ∧
        R.domain = ball y (128*(u:ℝ)) ∧
        closedBall y (64*(u:ℝ)) ⊆ R.domain ∧
        closedBall y (64*(u:ℝ)) ⊆ source ∧
        IsCompact (closure R.domain) ∧ closure R.domain ⊆ e.target := by
  obtain ⟨price,hp,pay⟩ := registered_closed_inverse_price (V:=Out) metric positive fee bound (J+513)
  refine ⟨price,hp,?_⟩
  intro F e σ N y u t obs source L η force hj eh width V inV seen met active right row high frame
  have hu := u.property
  let U := ball y (128*(u:ℝ))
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
    buffered := closedBall_subset_ball (show 8*(u:ℝ)<128*(u:ℝ) by linarith only [hu])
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
       rfl,closedBall_subset_ball (show 64*(u:ℝ)<128*(u:ℝ) by linarith only [hu]),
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
      have small : (v:ℝ) ≤ (t:ℝ) := by
        have half₁ := hv.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ)≤2))
        linarith only [hu,width,half₁]
      exact ⟨wide_restrict_price row hj small sub le_rfl,
        wide_restrict_price high hj small sub le_rfl,
        wide_restrict_price frame hj small sub (by linarith only [eh])⟩
end

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M]
    [CompactSpace M] {idx : Type*} [Fintype idx]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Model" => E n
local notation "Out" => E k
local notation "IM" => 𝓘(ℝ,Model)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

/-- The small partition is left intact. At each of its original
centers, use its actual installed chart to pay for the wider window
required by the two-level Gaussian room. The input mark, and even
the forcing cut, do not depend on this additional window. -/
theorem registered_wide_same_mask
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (fee bound : ℝ) (order : ℕ) :
    ∃ inverse > (0:ℝ), ∀ (site : Site) (stage : ℕ) (i : idx) (y : Model) (mask : M → ℝ)
      (N R : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (force : Model → StrongDual ℝ S) (L : ℕ) (η : ℝ), order ≤ L → η ≤ 1 →
    let u : Pos := ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
      by have hp := site.positive; positivity⟩
    let t : Pos := ⟨66 * Real.sqrt (site.amplitude^(blockExponent stage-blockExponent stage/320)),
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))⟩
    let V := closedBall y (t:ℝ)
    V ⊆ site.obs i ∩ N.domain →
    N.metric = (fun _ => metric) →
    (∀ z ∈ closedBall y ((t:ℝ)/2), N.forcing =ᶠ[𝓝 z] registeredRoomForce y u force) →
    (∀ z ∈ V, ∃ right : Out →L[ℝ] S, (N.row z).comp right = ContinuousLinearMap.id ℝ Out ∧ ‖right‖ ≤ bound) →
    WeightedJetBound L t V N.row fee →
    WeightedJetBound L t V (fderiv ℝ N.row) fee →
    WeightedJetBound L t V N.frame (1+η) →
    R.metric = N.metric → R.stress = N.stress →
    R.row = N.row → R.frame = N.frame → R.forcing = N.forcing →
    R.support = closedBall y (8*(u:ℝ)) → R.domain ⊆ ball y (32*(u:ℝ)) →
    (∀ z ∈ R.domain, N.groundVector z = R.groundVector z) →
    tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' closedBall y (4*(u:ℝ)) →
    closedBall y (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i →
    ∃ W : NormalMeanChart S k site.reference (site.chart i) site.σ,
      W.domain = ball y (128*(u:ℝ)) ∧ W.support = R.support ∧
      W.stress = R.stress ∧ W.metric = R.metric ∧ W.metric = (fun _ => metric) ∧
      W.row = R.row ∧ W.frame = R.frame ∧ W.forcing = R.forcing ∧
      (∀ z ∈ W.domain, N.groundVector z = W.groundVector z) ∧
      R.domain ⊆ W.domain ∧ (∀ z ∈ R.domain, W.groundVector z = R.groundVector z) ∧
      W.domain ⊆ site.obs i ∧ ball y (32*(u:ℝ)) ⊆ site.obs i ∧
      closedBall y (64*(u:ℝ)) ⊆ W.domain ∩ CenteredGaussianMenu.sourceInterior site i ∧
      PurchasedNormalRowBounds W metric order (ball y (128*(u:ℝ))) (min (128*(u:ℝ)) (1/2)) fee inverse ∧
      (∀ x ∈ tsupport mask, site.chart i x ∈ W.domain ∧ W.forcing (site.chart i x) = force (site.chart i x)) ∧
      IsCompact (closure W.domain) ∧ closure W.domain ⊆ (site.chart i).target := by
  obtain ⟨price,hp,pay⟩ := registered_wide_normal_room (n:=n) (k:=k) (M:=M) metric positive fee bound order
  refine ⟨price,hp,?_⟩
  intro site stage i y mask N R force L η hl hη u t V whole met active right rows high frame
    sameMet sameStress sameRow sameFrame sameForce sameBody inside ground supported physical
  have ht : (t:ℝ) = 256*(u:ℝ) := registered_owner_width stage site.positive
  obtain ⟨W,st,wm,wr,wf,ws,read,common,observed,_,_,normal,body,room,inner,_,compact,chart⟩ :=
    pay N y u t (site.obs i) (site.obs i) L η force hl hη ht.ge whole (Subset.rfl) met active right rows high frame
  have hu := u.2
  have extended : ball y (32*(u:ℝ)) ⊆ W.domain := by
    rw [room]
    exact ball_subset_ball (by linarith only [hu])
  have extend := inside.trans extended
  refine ⟨W,room,body.trans sameBody.symm,st.trans sameStress.symm,wm.trans sameMet.symm,wm.trans met,
    wr.trans sameRow.symm,wf.trans sameFrame.symm,ws.trans sameForce.symm,common,extend,
    fun z hz => (common z (extend hz)).symm.trans (ground z hz),observed,extended.trans observed,
    fun z hz => ⟨inner hz,physical hz⟩,?_,?_,compact,chart⟩
  · rw [← room]
    exact normal
  · intro x hx
    have live : site.chart i x ∈ closedBall y (4*(u:ℝ)) := (supported hx).2
    exact ⟨inner (closedBall_subset_closedBall (by linarith only [hu]) live),read live⟩

#print axioms registered_wide_normal_room
#print axioms registered_wide_same_mask
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
