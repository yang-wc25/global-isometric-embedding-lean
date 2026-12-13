import CriticalEmbedding.Convergence.PhysicalOwnerVelocity
import CriticalEmbedding.Feedback.MaskedFourthMean
import CriticalEmbedding.Feedback.SecondaryAmplitudes

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

private def registeredCompFee (N : ℕ) (A B : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N+1), (i.factorial:ℝ)*|B| * |A| ^ i

private theorem registered_comp_nn (N : ℕ) (A B : ℝ) : 0 ≤ registeredCompFee N A B :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem registered_composition
    {«D» V W : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {v w : Pos} {O : Set «D»} {U : Set V} {z : «D»} {f : «D» → V} {g : V → W}
    {A B : ℝ} (opened : IsOpen O) (inside : z ∈ O) (op : IsOpen U) (point : f z ∈ U)
    (left : ContDiffOn ℝ ∞ f O) (right : ContDiffOn ℝ ∞ g U) (one : (w:ℝ) ≤ 1)
    (inner : ∀ j, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f z‖ ≤ (|A| * (w:ℝ)/(v:ℝ))^j)
    (outer : WeightedJetBound N w {f z} g B) :
    WeightedJetBound N v {z} (g ∘ f) (registeredCompFee N A B) := by
  have nearU : O ∩ f ⁻¹' U ∈ 𝓝 z := inter_mem (opened.mem_nhds inside)
    ((left.continuousOn.continuousAt (opened.mem_nhds inside)).preimage_mem_nhds (op.mem_nhds point))
  obtain ⟨P,sub,good,hit⟩ := _root_.mem_nhds_iff.mp nearU
  have maps : MapsTo f P U := fun _ hy => (sub hy).2
  refine ⟨registered_comp_nn _ _ _,?_⟩
  intro k hk y hy
  rw [mem_singleton_iff.mp hy]
  have reg : ContDiffOn ℝ (k : ℕ∞ω) f P :=
    (left.mono (fun _ h => (sub h).1)).of_le (by simp)
  have chain := norm_iteratedFDerivWithin_comp_le
    (right.of_le (by simp : (k : ℕ∞ω) ≤ ∞)) reg (n:=k) le_rfl
    op.uniqueDiffOn good.uniqueDiffOn maps hit
    (C:=|B| / (w:ℝ)^k) («D»:=|A| * (w:ℝ)/(v:ℝ))
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i op point]
      apply (le_div_iff₀ (pow_pos w.property k)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one w.property.le one hi) (norm_nonneg _)).trans
        ((outer.2 i (hi.trans hk) _ (mem_singleton _)).trans (le_abs_self _)))
    (fun i hi hik => by
      rw [iteratedFDerivWithin_of_isOpen i good hit]
      exact inner i hi (hik.trans hk))
  rw [iteratedFDerivWithin_of_isOpen k good hit] at chain
  calc
    _ ≤ (v:ℝ)^k*((k.factorial:ℝ)*(|B| / (w:ℝ)^k)*(|A| * (w:ℝ)/(v:ℝ))^k) :=
      mul_le_mul_of_nonneg_left chain (pow_nonneg v.property.le _)
    _ = (k.factorial:ℝ)*|B| * |A| ^ k := by
      rw [div_pow,mul_pow]
      field_simp [v.property.ne',w.property.ne'] <;> ring
    _ ≤ _ := Finset.single_le_sum
      (f:=fun i : ℕ => (i.factorial:ℝ)*|B| * |A| ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : k < N+1))

private theorem registered_right_inverse
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (row : X → S →L[ℝ] CriticalEmbedding.E h)
    {O : Set X} {z : X} (op : IsOpen O) (mem : z ∈ O)
    (regular : ContDiffOn ℝ ∞ row O) (onto : ∀ y ∈ O, Surjective (row y))
    {N J : ℕ} (grade : N ≤ J) {v : Pos} {B K : ℝ}
    (rows : WeightedJetBound N v {z} row B)
    (full : FullMetricRowJetPrice met J K (row z)) :
    ForcingJet N v O {z} (fun y => metricRowRightInverse met (row y))
      (registeredCompFee N (max 1 B) K) := by
  let U := {R : S →L[ℝ] CriticalEmbedding.E h | Surjective R}
  let g : (S →L[ℝ] CriticalEmbedding.E h) → CriticalEmbedding.E h →L[ℝ] S := metricRowRightInverse met
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have right : ContDiffOn ℝ ∞ g U := fun R hr =>
    (metricRowRightInverse_smooth met positive R hr).contDiffWithinAt
  have composed := right.comp regular (show MapsTo row O U from fun x hx => onto x hx)
  have cap : 1 ≤ max 1 B := le_max_left _ _
  refine ⟨composed,composed.of_le (by simp),
    registered_composition (N:=N) (v:=v) (f:=row) (g:=g) (A:=max 1 B) (B:=K)
      (w:=⟨1,one_pos⟩) op mem opened full.1
      regular right le_rfl ?_ ?_⟩
  · intro i hi hik
    change ‖iteratedFDeriv ℝ i row z‖ ≤ (|max 1 B| * 1/(v:ℝ))^i
    rw [abs_of_nonneg (zero_le_one.trans cap),mul_one,div_pow]
    apply (le_div_iff₀ (pow_pos v.property i)).mpr
    rw [mul_comm]
    have power : max 1 B ≤ (max 1 B)^i := by simpa only [pow_one] using pow_le_pow_right₀ cap hi
    exact (rows.2 i hik z (mem_singleton _)).trans ((le_max_right _ _).trans power)
  · refine ⟨(norm_nonneg _).trans full.2.2.1,?_⟩
    intro i hi x hx
    rw [mem_singleton_iff.mp hx]
    change (1:ℝ)^i*‖iteratedFDeriv ℝ i g (row z)‖ ≤ K
    rw [one_pow,one_mul]
    exact full.2.2.2 i (hi.trans grade)

private def registeredRiesz (h : ℕ) : StrongDual ℝ (CriticalEmbedding.E h) →L[ℝ] CriticalEmbedding.E h :=
  (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def registeredNormalFieldFee (h N : ℕ) (B K C : ℝ) : ℝ :=
  2^N*2*(‖registeredRiesz h‖*(|(-1/2:ℝ)| * (2^N*C*registeredCompFee N (max 1 B) K)))

private theorem registered_position_jet
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (row : X → S →L[ℝ] CriticalEmbedding.E h) (frame : X → CriticalEmbedding.E h →L[ℝ] Y)
    {O : Set X} {z : X} (op : IsOpen O) (mem : z ∈ O)
    (regular : ContDiffOn ℝ ∞ row O) (onto : ∀ y ∈ O, Surjective (row y))
    {N J : ℕ} (grade : N ≤ J) {v : Pos} {B K C : ℝ}
    (rows : WeightedJetBound N v {z} row B)
    (full : FullMetricRowJetPrice met J K (row z))
    (frames : ForcingJet N v O {z} frame 2)
    (cov : X → StrongDual ℝ S) (force : ForcingJet N v O {z} cov C) :
    ForcingJet N v O {z} (fun y => frame y
      (registeredRiesz h ((-1/2:ℝ) • metricRowCoefficient met (row y) (cov y))))
      (registeredNormalFieldFee h N B K C) := by
  have invJet := registered_right_inverse met positive row op mem regular onto grade rows full
  have sub := singleton_subset_iff.mpr mem
  have coeff := ForcingJet.bilinear op sub (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E h) S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ (CriticalEmbedding.E h) S ℝ) force invJet
  have val := ForcingJet.linear op sub (registeredRiesz h) (ForcingJet.scale op sub (-1/2:ℝ) coeff)
  exact ForcingJet.bilinear op sub (ContinuousLinearMap.id ℝ (CriticalEmbedding.E h →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le frames val

private theorem registered_tensor_in_owner (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (owner obs : L) (z : X) (inside : z ∈ CenteredGaussianMenu.sourceInterior site obs)
    (live : (site.chart obs).symm z ∈ (site.chart owner).source)
    (window : (site.chart obs).symm z ∈ site.window owner)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (gain : ℝ)
    (regular : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain • chartTensorField ob T.val) ob.target)
    {v : Pos} (one : (v:ℝ) ≤ 1) {N : ℕ} {C : ℝ}
    (paid : WeightedJetBound N v {z} (gain • chartTensorField (site.chart obs) T.val) C) :
    let T₀ := registeredOwnerTransition site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let y := site.chart owner ((site.chart obs).symm z)
    WeightedJetBound N v {y} (gain • chartTensorField (site.chart owner) T.val)
      (materialTensorPullbackPrice N T₀*C) := by
  intro T₀ y
  let e := site.chart owner
  let ob := site.chart obs
  let g : X → X := (ob : M → X) ∘ (e.symm : X → M)
  let O := e.target ∩ (e.symm : X → M) ⁻¹' ob.source
  let F := gain • chartTensorField ob T.val
  have maximal (a : L) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have ho : z ∈ ob.target := (interior_subset inside).1
  have eq : e.symm y = ob.symm z := e.left_inv live
  have gz : g y = z := (congrArg ob eq).trans (ob.right_inv ho)
  have opened : IsOpen O := e.isOpen_inter_preimage_symm ob.open_source
  have mem : y ∈ O := ⟨e.map_source live,show e.symm y ∈ ob.source from eq.symm ▸ ob.map_target ho⟩
  have sg : ContDiffOn ℝ ∞ g O := maximalTransition_contDiffOn (maximal obs) (maximal owner)
  let tr := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l => (site.closed l).isCompact) site.inside (N+1)
  have bounds (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ N+1) : ‖iteratedFDeriv ℝ j g y‖ ≤ T₀^j := by
    refine tr.choose_spec.2 obs owner (site.center obs) (site.center owner) site.scale site.smallScale
      j lo hi y mem.1 ?_
    change e.symm y ∈ site.window obs ∩ site.window owner
    rw [eq]
    exact ⟨(interior_subset inside).2,window⟩
  have native : WeightedJetBound N v {g y} F C := by rw [gz]; exact paid
  have pull := material_tensor_pullback_point_price g F opened ob.open_target sg (regular ob (maximal obs))
    y mem (by rw [gz]; exact ho) v one N tr.choose_spec.1 native bounds
  have same : gain • chartTensorField e T.val =ᶠ[𝓝 y]
      (fun x => (F (g x)).bilinearComp (fderiv ℝ g x) (fderiv ℝ g x)) := by
    filter_upwards [opened.mem_nhds mem] with x hx
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (fun a : ℝ => gain*a)
      (quarticPacketComponent_chart_transition ob e (maximal obs) (maximal owner) T.val x u w hx.1 hx.2)
  refine ⟨pull.1,?_⟩
  intro i hi x hx
  rw [mem_singleton_iff.mp hx,(same.iteratedFDeriv ℝ i).eq_of_nhds]
  exact pull.2 i hi _ (mem_singleton _)

private def registeredOwnerAmount (h N : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) (B K C : ℝ) : ℝ :=
  let a := materialNativeAmplitudePrice atlas geometry N
  let τ := registeredOwnerTransition atlas geometry N
  let cov := (2:ℝ)^N*(2^N*a*a)*(‖integerFeedbackStressRead tensor‖*(materialTensorPullbackPrice N τ*C))
  registeredCompFee N τ (registeredNormalFieldFee h N B K cov)

def registeredFourthFieldPrice (h N : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) (B K C : ℝ) : ℝ :=
  (physicalMaterialOverlap (n:=n) M L : ℝ)*registeredOwnerAmount h N tensor atlas geometry B K C

section Owner
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

abbrev registeredOwnerChart (i : ↥E₀.labels) :=
  (R i.val).dividedEquation (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

private theorem registered_owner_field_at
    (i : ↥E₀.labels) (a : L) (z : X) (inside : z ∈ CenteredGaussianMenu.sourceInterior site a)
    (live : (site.chart a).symm z ∈ tsupport (E₀.amplitude R i))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (gain : ℝ)
    (regular : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain • chartTensorField ob T.val) ob.target)
    {J N : ℕ} (grade : N ≤ J) {v w : Pos} (one : (v:ℝ) ≤ 1) (thin : (v:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w)
    {B K C t : ℝ} (fit : (v:ℝ) ≤ 2*t)
    (rows : PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window t B K)
    (paid : WeightedJetBound N v {z} (gain • chartTensorField (site.chart a) T.val) C) :
    let «D» := registeredOwnerChart R E₀ i
    let P := normalTensorPosition «D» T (E₀.part i)
    WeightedJetBound N v {z} (gain • (P ∘ ((site.chart a).symm : X → M)))
      (registeredOwnerAmount h N tensor site.atlas ⟨site.window,site.closed,site.inside⟩ B K C) := by
  intro «D» P
  let e := site.chart (owner i.val)
  let ob := site.chart a
  let g : X → X := (e : M → X) ∘ (ob.symm : X → M)
  let y := g z
  let geom : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
  let τ := registeredOwnerTransition site.atlas geom N
  let A := materialNativeAmplitudePrice site.atlas geom N
  let F := gain • chartTensorField e T.val
  let α := E₀.amplitude R i ∘ (e.symm : X → M)
  let cov := fun x => (α x * α x) • integerFeedbackStressRead tensor (F x)
  let cost := (2:ℝ)^N*(2^N*A*A)*(‖integerFeedbackStressRead tensor‖*(materialTensorPullbackPrice N τ*C))
  let point := fun x => «D».frame x
    (registeredRiesz h ((-1/2:ℝ) • metricRowCoefficient metric («D».row x) (cov x)))
  have maximal (b : L) : site.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have active := E₀.subordinate i (show ob.symm z ∈ tsupport (E₀.part i : M → ℝ) by
    rwa [←((E₀.amplitude_data R).1 i).2.2.1])
  have room : y ∈ (R i.val).active := ((E₀.buffer i.val).2
    (Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
      (Metric.ball_subset_closedBall active.2))).1
  have localPoint : y ∈ «D».domain := room
  have src : y ∈ CenteredGaussianMenu.sourceInterior site (owner i.val) :=
    (R i.val).source (subset_closure room)
  have inWindow : ob.symm z ∈ site.window (owner i.val) := by
    have hy : e.symm (e (ob.symm z)) ∈ site.window (owner i.val) := (interior_subset src).2
    rwa [e.left_inv active.1] at hy
  have tensorJet : ForcingJet N v «D».domain {y} F (materialTensorPullbackPrice N τ*C) :=
    ⟨(regular e (maximal _)).mono «D».inside,((regular e (maximal _)).mono «D».inside).of_le (by simp),
      registered_tensor_in_owner site (owner i.val) a z inside active.1 inWindow T gain regular one paid⟩
  have sm : ContDiffOn ℝ ∞ α «D».domain := by
    intro x hx
    exact (((((E₀.amplitude_data R).1 i).1.contMDiffAt).comp x
      (contMDiffAt_symm_of_mem_maximalAtlas (maximal _) («D».inside hx))).contDiffAt).contDiffWithinAt
  obtain ⟨_,fee⟩ := E₀.physical_amplitude_observer R w bumps site.smallScale N (owner i.val)
    {y} (singleton_subset_iff.mpr src)
  have amp : ForcingJet N v «D».domain {y} α A := by
    refine ⟨sm,sm.of_le (by simp),(fee i).1,?_⟩
    intro k hk x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le thin k) (norm_nonneg _)).trans
      ((fee i).2 k hk x hx)
  have sub := singleton_subset_iff.mpr localPoint
  have force : ForcingJet N v «D».domain {y} cov cost :=
    ForcingJet.product «D».openDomain sub (ForcingJet.product «D».openDomain sub amp amp)
      (ForcingJet.linear «D».openDomain sub (integerFeedbackStressRead tensor) tensorJet)
  have fields := rows.2 v fit (R i.val).active (R i.val).subset
  have row : WeightedJetBound N v {y} «D».row B := by
    refine ⟨fields.1.1,?_⟩
    intro j hj x hx
    rw [mem_singleton_iff.mp hx]
    exact fields.1.2 j (hj.trans grade) y room
  have frame : ForcingJet N v «D».domain {y} «D».frame 2 := by
    refine ⟨«D».frameSmooth,«D».frameSmooth.of_le (by simp),fields.2.2.1,?_⟩
    intro j hj x hx
    rw [mem_singleton_iff.mp hx]
    exact fields.2.2.2 j (hj.trans grade) y room
  have met (x : X) : «D».metric x = metric := congrFun (R i.val).metric_eq x
  have positive : ∀ p : S, p ≠ 0 → 0 < metric p p := by
    rw [←met y]
    exact «D».positive y localPoint
  have field : ForcingJet N v «D».domain {y} point (registeredNormalFieldFee h N B K cost) :=
    registered_position_jet metric positive «D».row «D».frame «D».openDomain localPoint «D».rowSmooth «D».onto
      (grade.trans (Nat.le_add_right _ 513)) row (rows.1 y ((R i.val).subset room)) frame cov force
  let O := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  have opened : IsOpen O := ob.isOpen_inter_preimage_symm e.open_source
  have here : z ∈ O := ⟨(interior_subset inside).1,active.1⟩
  have sg : ContDiffOn ℝ ∞ g O := maximalTransition_contDiffOn (maximal _) (maximal _)
  let tr := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l => (site.closed l).isCompact) site.inside (N+1)
  have pr (k : ℕ) (hk : 1 ≤ k) (bound : k ≤ N) :
      ‖iteratedFDeriv ℝ k g z‖ ≤ (|τ| * (v:ℝ)/(v:ℝ))^k := by
    rw [mul_div_assoc,div_self v.property.ne',mul_one,abs_of_nonneg (zero_le_one.trans
      (show 1 ≤ τ from tr.choose_spec.1))]
    exact tr.choose_spec.2 (owner i.val) a (site.center (owner i.val)) (site.center a)
      site.scale site.smallScale k hk (by omega) z here.1 ⟨inWindow,(interior_subset inside).2⟩
  have observed := registered_composition (A:=τ) (g:=point) (f:=g) (v:=v) (w:=v) opened here
    «D».openDomain localPoint sg field.smooth one pr field.budget.2
  have equal : gain • (P ∘ (ob.symm : X → M)) =ᶠ[𝓝 z] point ∘ g := by
    filter_upwards [opened.mem_nhds here] with x hx
    have eq : e.symm (g x) = ob.symm x := e.left_inv hx.2
    have center : (α (g x) * α (g x)) = E₀.part i (ob.symm x) := by
      dsimp only [α,Function.comp_apply]
      rw [eq,((E₀.amplitude_data R).1 i).2.2.2,pow_two]
    have stress : «D».stress = tensor := (R i.val).tensor_eq
    let lift := (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E h) S ℝ).flip
      (metricRowRightInverse metric («D».row (g x)))
    let J₀ := («D».frame (g x)).comp ((registeredRiesz h).comp ((-1/2:ℝ) • lift))
    change gain • «D».frame (g x) (registeredRiesz h
      ((-1/2:ℝ) • metricRowCoefficient («D».metric (g x)) («D».row (g x))
        (E₀.part i (ob.symm x) • «D».readGlobalMeanTensor T (g x)))) = J₀ (cov (g x))
    rw [met,«D».readGlobalMeanTensor_eq_fixedStressRead,stress]
    change gain • J₀ (E₀.part i (ob.symm x) • integerFeedbackStressRead tensor
      (chartTensorField e T.val (g x))) =
      J₀ ((α (g x) * α (g x)) • integerFeedbackStressRead tensor
        (gain • chartTensorField e T.val (g x)))
    rw [center,map_smul (integerFeedbackStressRead tensor),←map_smul J₀,smul_comm gain]
  refine ⟨observed.1,?_⟩
  intro k hk x hx
  rw [mem_singleton_iff.mp hx,(equal.iteratedFDeriv ℝ k).eq_of_nhds]
  exact observed.2 k hk _ (mem_singleton _)

private theorem registered_sum_at
    (a : L) (z : X) (inside : z ∈ CenteredGaussianMenu.sourceInterior site a)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (gain : ℝ)
    (regular : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain • chartTensorField ob T.val) ob.target)
    {J N : ℕ} (grade : N ≤ J) {v w : Pos} (one : (v:ℝ) ≤ 1) (thin : (v:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w)
    {B K C t : ℝ} (fit : (v:ℝ) ≤ 2*t)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (paid : WeightedJetBound N v {z} (gain • chartTensorField (site.chart a) T.val) C) :
    let F := fun i : ↥E₀.labels => normalTensorPosition (registeredOwnerChart R E₀ i) T (E₀.part i)
    (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (F i)) →
    ForcingJet N v (site.chart a).target {z}
      (gain • ((∑ i, F i) ∘ ((site.chart a).symm : X → M)))
      (registeredFourthFieldPrice h N tensor site.atlas ⟨site.window,site.closed,site.inside⟩ B K C) := by
  intro F smooth
  let ob := site.chart a
  let f := fun i => gain • (F i ∘ (ob.symm : X → M))
  let amount := registeredOwnerAmount h N tensor site.atlas ⟨site.window,site.closed,site.inside⟩ B K C
  have nn : 0 ≤ amount := registered_comp_nn _ _ _
  have target : z ∈ ob.target := (interior_subset inside).1
  have maximal := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have reg (i : ↥E₀.labels) : ContDiffOn ℝ ∞ (f i) ob.target := by
    have ordinary : ContDiffOn ℝ ∞ (F i ∘ (ob.symm : X → M)) ob.target := by
      intro x hx
      exact ((smooth i).contMDiffAt.comp x
        (contMDiffAt_symm_of_mem_maximalAtlas maximal hx)).contDiffAt.contDiffWithinAt
    exact ordinary.const_smul gain
  have away (i : ↥E₀.labels) (off : ob.symm z ∉ tsupport (E₀.amplitude R i)) :
      f i =ᶠ[𝓝 z] 0 := by
    have outside : ob.symm z ∉ tsupport (E₀.part i : M → ℝ) := by
      rwa [←((E₀.amplitude_data R).1 i).2.2.1]
    have far : ∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport (E₀.part i : M → ℝ) :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds target)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds outside)
    filter_upwards [far] with y hy
    simp [f,F,normalTensorPosition,image_eq_zero_of_notMem_tsupport hy,metricRowCoefficient]
  have each (i : ↥E₀.labels) : WeightedJetBound N v {z} (f i) amount := by
    by_cases live : ob.symm z ∈ tsupport (E₀.amplitude R i)
    · exact registered_owner_field_at R E₀ i a z inside live T gain regular grade one thin bumps fit
        (rows i.val) paid
    refine ⟨nn,?_⟩
    intro k hk x hx
    have zero : iteratedFDeriv ℝ k (f i) z = 0 := by
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
        ((away i live).iteratedFDeriv ℝ k).eq_of_nhds
    rw [mem_singleton_iff.mp hx,zero,norm_zero,mul_zero]
    exact nn
  have total := weighted_jet_sum_overlap f ob.open_target reg (singleton_subset_iff.mpr target)
    v N (physicalMaterialOverlap (n:=n) M L) each nn
  have same : gain • ((∑ i, F i) ∘ (ob.symm : X → M)) = fun x => ∑ i, f i x := by
    funext x
    simp only [f,Function.comp_apply,Pi.smul_apply,Finset.sum_apply,Finset.smul_sum]
  change ForcingJet N v ob.target {z} (gain • ((∑ i, F i) ∘ (ob.symm : X → M))) _
  rw [same]
  have smoothSum : ContDiffOn ℝ ∞ (fun x => ∑ i, f i x) ob.target :=
    ContDiffOn.sum (s:=Finset.univ) (fun i _ => reg i)
  refine ⟨smoothSum,smoothSum.of_le (by simp),total ?_⟩
  obtain ⟨hw,_,_,_,overlap,support,_⟩ := bumps
  intro x hx
  rw [mem_singleton_iff.mp hx]
  let patch := fun i : ↥E₀.labels => materialPhysicalBump (site.chart (owner i.val))
    (R i.val).center (⟨(w:ℝ),hw⟩ : Pos)
  have subset : Finset.univ.filter (fun i : ↥E₀.labels => z ∈ tsupport (f i)) ⊆
      Finset.univ.filter (fun i : ↥E₀.labels => ob.symm z ∈ tsupport (patch i)) := by
    intro i hi
    have hit : ob.symm z ∈ tsupport (E₀.amplitude R i) := by
      by_contra off
      exact (notMem_tsupport_iff_eventuallyEq.mpr (away i off)) (Finset.mem_filter.mp hi).2
    have names : tsupport (E₀.amplitude R i) = tsupport (patch i) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,names ▸ hit⟩
  exact (Finset.card_le_card subset).trans (overlap (ob.symm z))

set_option maxHeartbeats 42000000 in
/-- Place the complementary part of a smooth symmetric tensor in the
original partition. The same finite sum gives all observer readings and
every order of the velocity estimate. The overlap is charged once. -/
theorem ReachedGaussianPartition.registered_normal_synthesis
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target) :
    let A := fun i : ↥E₀.labels => normalTensorPosition (registeredOwnerChart R E₀ i) T (E₀.part i)
    ∃ P : QuarticMeanField n M, P.field = ∑ i, A i ∧
      (∀ i, tsupport (A i) ⊆ tsupport (E₀.part i : M → ℝ)) ∧
      (∀ a z, z ∈ (site.chart a).target →
        P.field ((site.chart a).symm z) ∈ Installation.PolarGap.firstJetNormal
          (fderiv ℝ (site.reference ∘ ((site.chart a).symm : X → M)) z)) ∧
      (∀ a z, z ∈ (site.chart a).target → ∀ u v : X,
        chartTensorField (site.chart a) T.val z u v -
          chartTensorField (site.chart a) (linearStrain (I:=IM) site.σ site.reference P.field) z u v =
          ∑ i, E₀.part i ((site.chart a).symm z) *
            normalKernelRead (registeredOwnerChart R E₀ i) T (site.chart a) z u v) ∧
      ∀ a z, z ∈ CenteredGaussianMenu.sourceInterior site a →
      ∀ {J N : ℕ}, N ≤ J → ∀ {v w : Pos}, (v:ℝ) ≤ 1 → (v:ℝ) ≤ w →
      E₀.PhysicalBumps R w → ∀ {B K C t : ℝ}, (v:ℝ) ≤ 2*t →
      (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K) →
      WeightedJetBound N v {z} (chartTensorField (site.chart a) T.val) C →
      ForcingJet N v (site.chart a).target {z} (P.field ∘ ((site.chart a).symm : X → M))
        (registeredFourthFieldPrice h N tensor site.atlas ⟨site.window,site.closed,site.inside⟩ B K C) := by
  classical
  intro A
  let cnt := Fintype.card ↥E₀.labels
  let name : Fin cnt ≃ ↥E₀.labels := (Fintype.equivFin ↥E₀.labels).symm
  let own := fun i : Fin cnt ↦ owner (name i).val
  let mask := fun i : Fin cnt ↦ (E₀.part (name i) : M → ℝ)
  let cut := fun i : Fin cnt ↦ materialChartPart (site.chart (own i)) (E₀.part (name i))
  let equations := fun i : Fin cnt ↦ (R (name i).val).dividedEquation (cut i)
      (E₀.charts (name i)).1 (E₀.charts (name i)).2.1 (E₀.charts (name i)).2.2.1
  have total (x : M) : ∑ i, mask i x = 1 :=
    (name.sum_comp (fun i : ↥E₀.labels ↦ E₀.part i x)).trans (E₀.sum x)
  have src (i : Fin cnt) : tsupport (mask i) ⊆ (site.chart (own i)).source :=
    (E₀.subordinate (name i)).trans inter_subset_left
  obtain ⟨means,support,position,readings,equality⟩ := place_normal_tensor_on_partition site T smooth own equations mask total src cut
    (fun i ↦ (E₀.charts (name i)).1) (fun _ ↦ rfl)
    (fun i ↦ materialChartPart_tsupport (site.chart (own i)) (E₀.part (name i)) (src i))
    (fun i ↦ (E₀.charts (name i)).2.2.2.1)
  let P := finiteNormalMean Finset.univ means
  have same : P.field = ∑ i, A i := by
    change (∑ i, (means i).field) = _
    calc
      _ = ∑ i, A (name i) := Finset.sum_congr rfl (fun i _ => position i)
      _ = _ := name.sum_comp A
  have pos (i : ↥E₀.labels) : (means (name.symm i)).field = A i := by
    have p : (means (name.symm i)).field = A (name (name.symm i)) := position _
    rwa [name.apply_symm_apply] at p
  refine ⟨P,same,?_,?_,?_,?_⟩
  · intro i
    rw [← pos i]
    have bounded := support (name.symm i)
    dsimp only [mask] at bounded
    rwa [name.apply_symm_apply] at bounded
  · intro a z hz
    let e := site.chart a
    let F := site.reference ∘ (e.symm : X → M)
    let G := site.G ∘ (e.symm : X → M)
    have he : e ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    have sf : ContDiffOn ℝ ∞ F e.target :=
      (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    have scale : fderiv ℝ G z = (site.scale:ℝ)⁻¹ • fderiv ℝ F z :=
      (((sf.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul
        ((site.scale:ℝ)⁻¹)).fderiv
    obtain ⟨O,read,_,point,seen⟩ := readings a z hz
    have normal : P.field (e.symm z) ∈ Installation.PolarGap.firstJetNormal (fderiv ℝ G z) := by
      change (∑ i, (means i).field) (e.symm z) ∈ _
      rw [Finset.sum_apply]
      apply Submodule.sum_mem
      intro i _
      cases seen i with
      | active D₁ inside same _ =>
        have val : (means i).field (e.symm z) = D₁.position z := same point
        rw [val]
        exact D₁.normal z (inside point) _
      | inactive outside =>
        rw [image_eq_zero_of_notMem_tsupport (outside z point)]
        exact Submodule.zero_mem _
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    apply (Submodule.mem_orthogonal _ _).mp normal
    refine ⟨(site.scale:ℝ) • v,?_⟩
    change (fderiv ℝ G z) ((site.scale:ℝ) • v) = (fderiv ℝ F z) v
    rw [scale,ContinuousLinearMap.smul_apply,map_smul,inv_smul_smul₀ site.scale.property.ne']
  · intro a z hz u v
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    have shift := mixed_divided_strain_observer site P (site.chart a) he hz
    rw [← shift]
    exact (equality a z hz u v).trans (name.sum_comp (fun i : ↥E₀.labels =>
      E₀.part i ((site.chart a).symm z) *
        normalKernelRead (registeredOwnerChart R E₀ i) T (site.chart a) z u v))
  · intro a z hz J N high v w one thin bumps B K C t fit rows paid
    have regular (i : ↥E₀.labels) : ContMDiff IM 𝓘(ℝ,Y) ∞ (A i) := by
      rw [← pos i]
      exact (means _).smooth
    have bought := registered_sum_at R E₀ a z hz T 1
      (fun ob ho => by rw [one_smul]; exact smooth ob ho)
      (v:=v) (w:=w) (C:=C) high one thin bumps fit rows
      (by rw [one_smul]; exact paid) regular
    rw [one_smul] at bought
    rw [same]
    exact bought

#print axioms ReachedGaussianPartition.registered_normal_synthesis

end Owner

/-- Only the actual row-kernel error remains to be paid. The normalized
fourth tensor and the previously purchased rows pay movement on the same
family. The finite overlap and both transitions occur in the early bill. -/
theorem ReachedGaussianPartition.registered_fourth_mean_of_kernel
    [DecidableEq L] {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (J : ℕ) (B K t : ℝ) (positive : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (thin : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (fine : blockExponent stage ≤ site.exponent)
    (inside : ∀ a, site.obs a ⊆ CenteredGaussianMenu.sourceInterior site a) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    let A₀ := (site.amplitude^(blockExponent stage))^(-3:ℝ)*site.amplitude^(-(blockExponent stage/32))
    let cnt := Fintype.card ↥E₀.labels
    let name : Fin cnt ≃ ↥E₀.labels := (Fintype.equivFin ↥E₀.labels).symm
    let own := fun i : Fin cnt ↦ owner (name i).val
    let mask := fun i : Fin cnt ↦ (E₀.part (name i) : M → ℝ)
    let cut := fun i : Fin cnt ↦ materialChartPart (site.chart (own i)) (E₀.part (name i))
    let N := fun i : Fin cnt ↦ (R (name i).val).dividedEquation (cut i)
      (E₀.charts (name i)).1 (E₀.charts (name i)).2.1 (E₀.charts (name i)).2.2.1
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let v : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let price := registeredFourthFieldPrice h (grade+3) tensor site.atlas
      ⟨site.window,site.closed,site.inside⟩ B K 1
    grade+3 ≤ J →
    ((grade+3:ℕ):ℝ)*price*site.amplitude^(1/40:ℝ) ≤ (cost.meanMovement 2:ℝ) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ a z, z ∈ site.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
      ForcingJet (quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n stage) 2) v O {z}
        (A₀⁻¹ • chartTensorField (site.chart a) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ a z, z ∈ site.obs a → ∀ k ≤ grade, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ ∑ i, mask i ((site.chart a).symm y) *
          normalKernelRead (N i) T (site.chart a) y u v) z k site.δ
        (((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖)))) →
    Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m U V Z) := by
  intro T A₀ cnt name own mask cut N grade v price high gate bill cheap jets normalized error
  obtain ⟨means,_,positions,readings,equality⟩ :=
    E₀.sample_normalized_fourth_with_positions R phase wave stage U V Z normalized
  let F := fun i : ↥E₀.labels => normalTensorPosition (registeredOwnerChart R E₀ i) T (E₀.part i)
  let field := ∑ i, F i
  have smooth (i : ↥E₀.labels) : ContMDiff IM 𝓘(ℝ,Y) ∞ (F i) := by
    have equal : (means (name.symm i)).field = F (name (name.symm i)) := positions (name.symm i)
    rw [name.apply_symm_apply] at equal
    rw [←equal]
    exact (means (name.symm i)).smooth
  have same : (finiteNormalMean Finset.univ means).field = field := by
    change (∑ i, (means i).field) = ∑ i, F i
    calc
      _ = ∑ i, F (name i) := Finset.sum_congr rfl (fun i _ => positions i)
      _ = _ := name.sum_comp F
  have vw : (v:ℝ) ≤ t/128 := thin
  have v1 : (v:ℝ) ≤ 1 := vw.trans bumps.choose_spec.1
  have δv : site.δ ≤ (v:ℝ) := by
    have p := Real.rpow_pos_of_pos site.positive (blockExponent stage)
    have s := Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le
    refine (Real.rpow_le_rpow_of_exponent_ge site.positive site.small fine).trans ?_
    change site.amplitude^(blockExponent stage) ≤ Real.sqrt (site.amplitude^(blockExponent stage))
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge p s (by norm_num))
  have move (a : L) (z : X) (hz : z ∈ site.obs a) :
      meanObservationPrice (field ∘ ((site.chart a).symm : X → M)) z grade site.δ ≤
        (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) := by
    obtain ⟨O,op,mem,sub,jet⟩ := jets a z hz
    have paid : WeightedJetBound (grade+3) v {z}
        (A₀⁻¹ • chartTensorField (site.chart a) T.val) 1 := by
      refine ⟨zero_le_one,?_⟩
      intro i hi x hx
      exact (jet.budget.2.2 i (hi.trans (Nat.le_add_right _ _)) x hx).trans cheap
    have used := registered_sum_at R E₀ a z (inside a hz) T A₀⁻¹ normalized high
      (w:=⟨t/128,positive⟩) v1 vw bumps (vw.trans (show t/128 ≤ 2*t by linarith only [positive])) rows paid smooth
    exact registered_fourth_movement_of_forcing site.positive site.small (blockExponent_pos stage).le
      fine gate δv (site.chart a).open_target (sub mem) (field ∘ ((site.chart a).symm : X → M)) used
  have target (a : L) {z : X} (hz : z ∈ site.obs a) : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  refine ⟨⟨cnt,means,?_,fun a z hz ↦ readings a z (target a hz),?_⟩⟩
  · intro a z hz
    rw [same]
    exact move a z hz
  · intro a z hz k hk u v
    obtain ⟨jet⟩ := error a z hz k hk u v
    let O := jet.window ∩ (site.chart a).target
    have opened : IsOpen O := jet.isOpen.inter (site.chart a).open_target
    have mem : z ∈ O := ⟨jet.mem,target a hz⟩
    have eq : EqOn (fun y ↦ chartBilinCoefficient (site.chart a) T.val u v y -
        quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
          (finiteNormalMean Finset.univ means).field) y)
        (fun y ↦ ∑ i, mask i ((site.chart a).symm y) *
          normalKernelRead (N i) T (site.chart a) y u v) O :=
      fun y hy ↦ equality a y hy.2 u v
    refine ⟨⟨O,opened,mem,?_,?_⟩⟩
    · exact (jet.reg.mono (show O ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
        (fun _ hy ↦ eq hy) mem
    · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k mem]
      exact jet.restrict_bound opened mem

#print axioms registeredFourthFieldPrice
#print axioms ReachedGaussianPartition.registered_fourth_mean_of_kernel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
