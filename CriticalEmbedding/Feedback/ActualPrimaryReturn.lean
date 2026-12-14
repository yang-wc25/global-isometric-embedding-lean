import CriticalEmbedding.Feedback.ReturnGeometry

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
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Pos" => {t : ℝ // 0 < t}
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000

/-- Split off the last leg while retaining the same intermediate vertices. -/
theorem registered_mesh_path_snoc {legRadius : ℝ} (k : ℕ) (p z : M)
    (path : RegisteredMeshPath site legRadius (k+1) p z) :
    ∃ y, RegisteredMeshPath site legRadius k p y ∧ RegisteredMeshLeg site legRadius y z := by
  induction k generalizing p with
  | zero =>
    change ∃ y, RegisteredMeshLeg site legRadius p y ∧ y = z at path
    obtain ⟨y,leg,eq⟩ := path
    subst y
    exact ⟨p,show p = p from rfl,leg⟩
  | succ k ih =>
    change ∃ q, RegisteredMeshLeg site legRadius p q ∧
      RegisteredMeshPath site legRadius (k+1) q z at path
    obtain ⟨q,leg,tail⟩ := path
    obtain ⟨y,first,last⟩ := ih q tail
    refine ⟨y,?_,last⟩
    change ∃ q, RegisteredMeshLeg site legRadius p q ∧ RegisteredMeshPath site legRadius k q y
    exact ⟨q,leg,first⟩

/-- The original room buffer pays for the starting point of the last
leg. The last comparison itself supplies visibility of its endpoint. -/
theorem ReachedGaussianPartition.registered_mesh_path_last_bound
    (i : ↥E₀.labels) {legRadius u v : ℝ} (hu : 0 ≤ u)
    (move : ∀ p y, p ∈ site.window (owner i.val) → RegisteredMeshLeg site legRadius p y →
      y ∈ (site.chart (owner i.val)).source ∧
      dist (site.chart (owner i.val) y) (site.chart (owner i.val) p) ≤ u ∧
      dist (site.chart (owner i.val) y) (site.chart (owner i.val) p) ≤ v)
    (k : ℕ) (z : M) :
    let e := site.chart (owner i.val)
    ∀ (p : M) (b : ℝ), p ∈ e.source → dist (e p) (R i.val).center ≤ b →
      b+(k:ℝ)*u ≤ E₀.width i.val → RegisteredMeshPath site legRadius (k+1) p z →
      z ∈ e.source ∧ dist (e z) (e p) ≤ ((k:ℝ)+1)*u ∧ dist (e z) (e p) ≤ ((k:ℝ)+1)*v := by
  intro e p b seen closeAt fit path
  obtain ⟨y,first,last⟩ := registered_mesh_path_snoc k p z path
  obtain ⟨visible,du,dv⟩ := E₀.registered_mesh_path_bound R i hu move k y p b seen closeAt fit first
  have inBall : dist (e y) (R i.val).center ≤ E₀.width i.val :=
    (dist_triangle _ (e p) _).trans ((add_le_add du closeAt).trans ((add_comm _ _).le.trans fit))
  have inner := (E₀.buffer i.val).2 (Metric.mem_closedBall.mpr inBall)
  have win := (interior_subset ((R i.val).source (subset_closure inner.1))).2
  change e.symm (e y) ∈ site.window (owner i.val) at win
  rw [e.left_inv visible] at win
  obtain ⟨inside,small,cost⟩ := move y z win last
  refine ⟨inside,?_,?_⟩
  · rw [add_mul,one_mul,add_comm ((k:ℝ)*u) u]
    exact (dist_triangle _ (e y) _).trans (add_le_add small du)
  · rw [add_mul,one_mul,add_comm ((k:ℝ)*v) v]
    exact (dist_triangle _ (e y) _).trans (add_le_add cost dv)

/-- A fourth pullback is available at the original width. The initial
support costs four bump radii and the first three legs cost twelve. -/
theorem ReachedGaussianPartition.registered_mesh_spread_four
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    {z : M} {B : Set M}
    (reach : ∀ p ∈ B, RegisteredMeshPath site
      ((2*((n:ℝ)+1))*Real.sqrt (site.amplitude^(blockExponent stage))) 4 p z) :
    let C := registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let center := fun o => site.chart o z
    ∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
      let o := owner i.val
      z ∈ (site.chart o).source ∧
      dist (center o) (site.chart o p) ≤ 16*(w:ℝ) ∧
      dist (center o) (site.chart o p) ≤
        (step:ℝ)*(((4*C:ℕ):ℝ)*site.amplitude^(-(P.β+P.β))) := by
  intro C center i p hp live o
  let e := site.chart o
  let legRadius := (2*((n:ℝ)+1))*Real.sqrt (site.amplitude^(blockExponent stage))
  let v := (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))
  have space : (step:ℝ) =
      Real.sqrt (site.amplitude^(blockExponent stage+2*P.β))*site.amplitude^P.β := by
    change (step:ℝ) = Real.sqrt (site.amplitude^site.exponent)*site.amplitude^P.β at spacing
    rwa [fine] at spacing
  have wp := w.property
  have sp := step.property
  have ap := site.positive
  have move : ∀ q y, q ∈ site.window o → RegisteredMeshLeg site legRadius q y →
      y ∈ e.source ∧ dist (e y) (e q) ≤ 4*(w:ℝ) ∧ dist (e y) (e q) ≤ v := by
    rintro q y hq (rfl | ⟨a,x,hx,ys,qs,dx,dy⟩)
    · refine ⟨site.inside _ hq,?_,?_⟩
      · rw [dist_self]; positivity
      · rw [dist_self]; unfold v; positivity
    · rw [hw]
      exact registered_radial_owner_distance site.atlas ⟨site.window,site.closed,site.inside⟩
        P site.positive paid space site.center site.scale site.smallScale a o q x y hq hx ys qs dx dy
  obtain ⟨_,_,buffer,_,_,supportEq,_⟩ := bumps
  let bump := materialPhysicalBump e (R i.val).center w
  have buf : Metric.closedBall (R i.val).center (4*(w:ℝ)) ⊆ e.target :=
    (buffer i).trans inter_subset_right
  have here : p ∈ tsupport bump := by
    have eq : tsupport (E₀.amplitude R i) = tsupport bump :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq i)
    exact eq ▸ live
  obtain ⟨seen,closeAt⟩ := materialPhysicalBump_support_read e (R i.val).center w buf here
  have fit : 4*(w:ℝ)+((3:ℕ):ℝ)*(4*(w:ℝ)) ≤ E₀.width i.val := by
    calc
      _ = 16*(w:ℝ) := by push_cast; ring
      _ ≤ _ := wide i
  obtain ⟨visible,close,cost⟩ := E₀.registered_mesh_path_last_bound R i
    (u := 4*(w:ℝ)) (by positivity) move 3 z p (4*(w:ℝ)) seen closeAt fit (reach p hp)
  refine ⟨visible,close.trans_eq ?_,cost.trans_eq ?_⟩
  · push_cast
    ring
  · unfold v
    push_cast
    ring

#print axioms registered_mesh_path_snoc
#print axioms ReachedGaussianPartition.registered_mesh_path_last_bound
#print axioms ReachedGaussianPartition.registered_mesh_spread_four

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
