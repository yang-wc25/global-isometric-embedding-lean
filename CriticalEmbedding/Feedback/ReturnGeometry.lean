import CriticalEmbedding.Feedback.ActualPrimaryPalettePrice
import CriticalEmbedding.Feedback.ElectionCosts
import CriticalEmbedding.Feedback.TrimmedPrimary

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
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section RegisteredForwardGrid
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section SharpPrimaryJoin
open Set Filter Function Convergence Correction.IntegerCarriers
open scoped Topology Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

section RegisteredReturnGeometry
open Set Convergence Convergence.Smoothing
open scoped Topology Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

/-- One leg in a witness chart. The point in its physical window is needed
for the collar comparison, even when the placed window leaves that window. -/
def RegisteredMeshLeg (s : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (legRadius : ℝ) (p y : M) : Prop :=
  p = y ∨ ∃ o : L, ∃ x ∈ s.window o,
    y ∈ (s.chart o).source ∧ p ∈ (s.chart o).source ∧
    dist (s.chart o x) (s.chart o p) ≤ legRadius ∧ dist (s.chart o y) (s.chart o p) ≤ legRadius

/-- Both endpoints may be measured from the same lattice center. The
source radius plus the placed radius must fit the coarse diameter. -/
theorem registered_mesh_leg_of_balls {legRadius a b : ℝ} {p y : M} (o : L) (z : X)
    (source : p ∈ site.window o) (placed : y ∈ (site.chart o).source)
    (first : site.chart o p ∈ Metric.closedBall z a)
    (second : site.chart o y ∈ Metric.closedBall z b) (fit : b+a ≤ legRadius) :
    RegisteredMeshLeg site legRadius p y := by
  have back : dist z (site.chart o p) ≤ a := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp first
  have bound : dist (site.chart o y) (site.chart o p) ≤ legRadius :=
    (dist_triangle _ z _).trans ((add_le_add (Metric.mem_closedBall.mp second) back).trans fit)
  refine Or.inr ⟨o,p,source,placed,site.inside _ source,?_,bound⟩
  rw [dist_self]
  exact dist_nonneg.trans bound

def RegisteredMeshPath (s : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (legRadius : ℝ) : ℕ → M → M → Prop
  | 0, p, z => p = z
  | k+1, p, z => ∃ y, RegisteredMeshLeg s legRadius p y ∧ RegisteredMeshPath s legRadius k y z

variable {J : Type*}

/-- Each pullback adds one leg. Points already in the old region can stay. -/
theorem registered_mesh_path_pullback {legRadius : ℝ} {room window : J → Set M} {B : Set M}
    {k : ℕ} {z : M}
    (placed : ∀ c, ∀ p ∈ room c, ∀ y ∈ window c, RegisteredMeshLeg site legRadius p y)
    (prev : ∀ y ∈ B, RegisteredMeshPath site legRadius k y z) :
    ∀ p ∈ returnSourceRegion room window B, RegisteredMeshPath site legRadius (k+1) p z := by
  rintro p (hp | ⟨c,hp,y,hy,yw⟩)
  · rw [RegisteredMeshPath]
    exact ⟨p,Or.inl rfl,prev p hp⟩
  · rw [RegisteredMeshPath]
    exact ⟨y,placed c p hp y yw,prev y hy⟩

/-- The same anchor works for all points of all three nested regions. -/
theorem registered_mesh_paths {legRadius : ℝ} (room w₂ w₃ : J → Set M) (c : J)
    {z : M} (hz : z ∈ room c)
    (base : ∀ p ∈ room c, ∀ y ∈ room c, RegisteredMeshLeg site legRadius p y)
    (second : ∀ a, ∀ p ∈ room a, ∀ y ∈ w₂ a, RegisteredMeshLeg site legRadius p y)
    (third : ∀ a, ∀ p ∈ room a, ∀ y ∈ w₃ a, RegisteredMeshLeg site legRadius p y) :
    (∀ p ∈ room c, RegisteredMeshPath site legRadius 1 p z) ∧
    (∀ p ∈ returnSourceRegion room w₃ (room c), RegisteredMeshPath site legRadius 2 p z) ∧
    ∀ p ∈ returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)),
      RegisteredMeshPath site legRadius 3 p z := by
  have first : ∀ p ∈ room c, RegisteredMeshPath site legRadius 1 p z := by
    intro p hp
    change ∃ y, RegisteredMeshLeg site legRadius p y ∧ y = z
    exact ⟨z,base p hp z hz,rfl⟩
  have pulled := registered_mesh_path_pullback third first
  exact ⟨first,pulled,registered_mesh_path_pullback second pulled⟩

/-- At each intermediate point the original room buffer recovers the
owner window required for the pulled comparison. -/
theorem ReachedGaussianPartition.registered_mesh_path_bound
    (i : ↥E₀.labels) {legRadius u v : ℝ} (hu : 0 ≤ u)
    (move : ∀ p y, p ∈ site.window (owner i.val) → RegisteredMeshLeg site legRadius p y →
      y ∈ (site.chart (owner i.val)).source ∧
      dist (site.chart (owner i.val) y) (site.chart (owner i.val) p) ≤ u ∧
      dist (site.chart (owner i.val) y) (site.chart (owner i.val) p) ≤ v)
    (k : ℕ) (z : M) :
    let e := site.chart (owner i.val)
    ∀ (p : M) (b : ℝ), p ∈ e.source → dist (e p) (R i.val).center ≤ b →
      b+(k:ℝ)*u ≤ E₀.width i.val → RegisteredMeshPath site legRadius k p z →
      z ∈ e.source ∧ dist (e z) (e p) ≤ (k:ℝ)*u ∧ dist (e z) (e p) ≤ (k:ℝ)*v := by
  intro e
  induction k with
  | zero =>
    intro p b seen closeAt fit path
    change p = z at path
    subst p
    exact ⟨seen,by simp,by simp⟩
  | succ k ih =>
    intro p b seen closeAt fit path
    rw [RegisteredMeshPath] at path
    obtain ⟨y,leg,rest⟩ := path
    rw [Nat.cast_succ,add_mul,one_mul] at fit ⊢
    have ku : 0 ≤ (k:ℝ)*u := mul_nonneg (Nat.cast_nonneg _) hu
    have inBall : dist (e p) (R i.val).center ≤ E₀.width i.val :=
      closeAt.trans (by linarith only [ku,hu,fit])
    have inner := (E₀.buffer i.val).2 (Metric.mem_closedBall.mpr inBall)
    have win := (interior_subset ((R i.val).source (subset_closure inner.1))).2
    change e.symm (e p) ∈ site.window (owner i.val) at win
    rw [e.left_inv seen] at win
    obtain ⟨visible,small,cost⟩ := move p y win leg
    have close : dist (e y) (R i.val).center ≤ b+u :=
      (dist_triangle _ (e p) _).trans ((add_le_add small closeAt).trans_eq (add_comm u b))
    obtain ⟨inside,du,dv⟩ := ih y (b+u) visible close (by linarith only [fit]) rest
    refine ⟨inside,(dist_triangle _ (e y) _).trans (add_le_add du small),?_⟩
    simpa only [add_mul,one_mul] using (dist_triangle (e z) (e y) (e p)).trans (add_le_add dv cost)

/-- The room radii and bump scale are taken from the same radial purchase. -/
theorem ReachedGaussianPartition.registered_return_widths {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage) (w : Pos)
    (width : E₀.width = fun x => (R x).radius/2)
    (t : ℝ) (ht : t = (1+32:ℝ)*site.amplitude^
      (blockExponent stage/2-P.β-(blockExponent stage/640-P.β)))
    (hw : (w:ℝ) = t/128) (radius : ∀ x, (R x).radius = t/4) :
    (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 ∧
      ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val := by
  constructor
  · rw [hw,ht,show blockExponent stage/2-P.β-(blockExponent stage/640-P.β) =
        blockExponent stage/2-blockExponent stage/640 by ring]
    norm_num
  · intro i
    rw [width,hw]
    change 16*(t/128) ≤ (R i.val).radius/2
    rw [radius]
    linarith

/-- For k = 1, 2, 3 the common-center radii are 4w, 8w, 12w.
The second estimate keeps the actual displacement in units of the
fine lattice step. Its integer coefficient is fixed before sampling. -/
theorem ReachedGaussianPartition.registered_mesh_spread
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    {k : ℕ} (hk : k ≤ 3) {z : M} {B : Set M}
    (reach : ∀ p ∈ B, RegisteredMeshPath site
      ((2*((n:ℝ)+1))*Real.sqrt (site.amplitude^(blockExponent stage))) k p z) :
    let C := registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let center := fun o => site.chart o z
    ∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
      let o := owner i.val
      z ∈ (site.chart o).source ∧
      dist (center o) (site.chart o p) ≤ (k:ℝ)*(4*(w:ℝ)) ∧
      dist (center o) (site.chart o p) ≤
        (step:ℝ)*(((k*C:ℕ):ℝ)*site.amplitude^(-(P.β+P.β))) := by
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
  have fit : 4*(w:ℝ)+(k:ℝ)*(4*(w:ℝ)) ≤ E₀.width i.val := by
    have small : (k:ℝ) ≤ 3 := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 4*(w:ℝ))
    linarith only [h,wide i]
  obtain ⟨visible,close,cost⟩ := E₀.registered_mesh_path_bound R i
    (u := 4*(w:ℝ)) (by positivity) move k z p (4*(w:ℝ)) seen closeAt fit (reach p hp)
  refine ⟨visible,close,cost.trans_eq ?_⟩
  unfold v
  rw [Nat.cast_mul]
  ring

/-- On the twice returned region the common center does not depend on
the Gaussian label. Empty starting rooms need no choice of a point. -/
theorem ReachedGaussianPartition.registered_mesh_double_centers
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (room w₂ w₃ : J → Set M) (c : J) :
    let legRadius := (2*((n:ℝ)+1))*Real.sqrt (site.amplitude^(blockExponent stage))
    let C := registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let B := returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))
    (∀ p ∈ room c, ∀ y ∈ room c, RegisteredMeshLeg site legRadius p y) →
    (∀ a, ∀ p ∈ room a, ∀ y ∈ w₂ a, RegisteredMeshLeg site legRadius p y) →
    (∀ a, ∀ p ∈ room a, ∀ y ∈ w₃ a, RegisteredMeshLeg site legRadius p y) →
    ∃ center : L → X, ∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
      dist (center (owner i.val)) (site.chart (owner i.val) p) ≤ 12*(w:ℝ) ∧
      dist (center (owner i.val)) (site.chart (owner i.val) p) ≤
        (step:ℝ)*(((3*C:ℕ):ℝ)*site.amplitude^(-(P.β+P.β))) := by
  intro legRadius C B base second third
  by_cases hroom : (room c).Nonempty
  · obtain ⟨z,hz⟩ := hroom
    have reach := (registered_mesh_paths room w₂ w₃ c hz base second third).2.2
    refine ⟨fun o => site.chart o z,?_⟩
    intro i p hp live
    obtain ⟨_,closeAt,price⟩ := E₀.registered_mesh_spread R P paid w bumps hw wide fine step
      spacing (k:=3) (by decide) reach i p hp live
    exact ⟨closeAt.trans_eq (by push_cast; ring),price⟩
  · have empty : room c = ∅ := Set.not_nonempty_iff_eq_empty.mp hroom
    have none : B = ∅ := by simp [B,returnSourceRegion,empty]
    refine ⟨fun _ => 0,?_⟩
    intro i p hp
    rw [none] at hp
    exact False.elim hp

#print axioms registered_mesh_leg_of_balls
#print axioms registered_mesh_paths
#print axioms ReachedGaussianPartition.registered_mesh_path_bound
#print axioms ReachedGaussianPartition.registered_return_widths
#print axioms ReachedGaussianPartition.registered_mesh_spread
#print axioms ReachedGaussianPartition.registered_mesh_double_centers
end RegisteredReturnGeometry

/-- Read both mesh bounds and the projection error from the same
flight gain that supplies the failed state's rooms. -/
theorem registered_flight_grid_gain {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (fine : site.exponent = blockExponent r + 2*P.β)
    (w : Pos)
    (width : (w:ℝ) = (1+32:ℝ)*site.amplitude^
      (blockExponent r/2-P.β-(blockExponent r/640-P.β))/128)
    (flight : RegisteredFlightGain P site.amplitude) :
    let d := Real.sqrt site.δ
    let steps := 2*(nativeGridFeedbackDepth n r-520+1)
    (w:ℝ) = 33*site.amplitude^(blockExponent r/2-blockExponent r/640)/128 ∧
      Real.sqrt (site.amplitude^(blockExponent r)) ≤ (w:ℝ) ∧ d ≤ (w:ℝ) ∧
      d^2*(d/(w:ℝ))^steps ≤ site.amplitude^(2:ℝ) := by
  intro d steps
  have same : (w:ℝ) = (1+32:ℝ)*site.amplitude^(blockExponent r/2-blockExponent r/640)/128 := by
    rw [width,show blockExponent r/2-P.β-(blockExponent r/640-P.β) =
      blockExponent r/2-blockExponent r/640 by ring]
  have fineWidth : d = Real.sqrt (site.amplitude^(blockExponent r+2*P.β)) := by
    change Real.sqrt (site.amplitude^site.exponent) = _
    rw [fine]
  have coarse := flight.2.2 (blockExponent r) (Or.inl rfl)
  have precise := flight.2.2 (blockExponent r+2*P.β) (Or.inr rfl)
  rw [same,fineWidth]
  exact ⟨by norm_num,coarse.2.1,precise.2.1,precise.2.2.1⟩

#print axioms registered_flight_grid_gain

theorem ReachedGaussianPartition.registered_wide_room_bound (C : ℕ)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (B : Set M) (center : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      dist (center (owner i.val)) (site.chart (owner i.val) x) ≤ (C:ℝ)*(w:ℝ)) :
    (Finset.univ.filter fun i : ↥E₀.labels => ∃ x ∈ B, x ∈ tsupport (E₀.amplitude R i)).card ≤
      Fintype.card L * registeredWideProbeCount n C * physicalMaterialOverlap (n:=n) M L := by
  classical
  obtain ⟨hw,_,buffer,_,overlap,supportEq,_⟩ := bumps
  let bump := fun i : ↥E₀.labels => materialPhysicalBump
    (site.chart (owner i.val)) (R i.val).center w
  let Q := (registered_wide_probe_exists n C).choose
  let I := (Finset.univ : Finset L) ×ˢ Q
  let probe (t : L × X) := (site.chart t.1).symm (center t.1 + (w:ℝ) • t.2)
  let atProbe (t : L × X) := Finset.univ.filter fun i : ↥E₀.labels => probe t ∈ tsupport (bump i)
  let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ x ∈ B, x ∈ tsupport (E₀.amplitude R i)
  let H := physicalMaterialOverlap (n:=n) M L
  have all : kept ⊆ I.biUnion atProbe := by
    intro i hi
    obtain ⟨_,x,hx,live⟩ := Finset.mem_filter.mp hi
    let a := owner i.val
    let e := site.chart a
    let v := (R i.val).center
    have buf : Metric.closedBall v (4*(w:ℝ)) ⊆ e.target := (buffer i).trans inter_subset_right
    have here : x ∈ tsupport (bump i) := by
      have eq : tsupport (E₀.amplitude R i) = tsupport (bump i) :=
        (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq i)
      exact eq ▸ live
    have close : dist (e x) v ≤ 4*(w:ℝ) :=
      (materialPhysicalBump_support_read e v w buf here).2
    have five : dist (center a) v ≤ ((C:ℝ)+4)*(w:ℝ) := by
      refine (dist_triangle (center a) (e x) v).trans ?_
      exact (add_le_add (spread i x hx live) close).trans_eq (by ring)
    let y := (w:ℝ)⁻¹ • (v-center a)
    have hy : dist y 0 ≤ (C:ℝ)+4 := by
      dsimp only [y]
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos w.property,
        inv_mul_eq_div,← dist_eq_norm,dist_comm]
      exact (div_le_iff₀ w.property).mpr five
    obtain ⟨q,mem,nearby⟩ := (registered_wide_probe_exists n C).choose_spec y hy
    let z := center a + (w:ℝ) • q
    have back : (w:ℝ) • y = v-center a := by
      dsimp only [y]
      rw [smul_smul,mul_inv_cancel₀ w.property.ne',one_smul]
    have diff : z-v = (w:ℝ) • (q-y) := by
      rw [smul_sub,back]
      dsimp only [z]
      abel
    have localDist : dist z v ≤ (w:ℝ) := by
      rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,abs_of_pos w.property,
        ← dist_eq_norm,dist_comm]
      exact (mul_le_mul_of_nonneg_left nearby.le w.property.le).trans_eq (mul_one _)
    have target : z ∈ e.target := buf (Metric.mem_closedBall.mpr
      (localDist.trans (by linarith only [w.property])))
    have paid : bump i (probe (a,q)) = 1 := by
      change materialPhysicalBump e v w (e.symm z) = 1
      apply materialPhysicalBump_one e v w (e.map_target target)
      rw [e.right_inv target]
      exact localDist.trans (by linarith only [w.property])
    refine Finset.mem_biUnion.mpr ⟨(a,q),Finset.mem_product.mpr ⟨Finset.mem_univ _,mem⟩,?_⟩
    have nz : bump i (probe (a,q)) ≠ 0 := fun hx₀ => one_ne_zero (paid.symm.trans hx₀)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra off
    exact nz (image_eq_zero_of_notMem_tsupport off)
  calc
    kept.card ≤ (I.biUnion atProbe).card := Finset.card_le_card all
    _ ≤ ∑ t ∈ I, (atProbe t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ I, H := Finset.sum_le_sum (fun t _ => overlap (probe t))
    _ = Fintype.card L * registeredWideProbeCount n C * H := by
      rw [Finset.sum_const,nsmul_eq_mul]
      dsimp only [I]
      rw [Finset.card_product,Finset.card_univ] <;> rfl

#print axioms ReachedGaussianPartition.registered_wide_room_bound

def registeredCoarseCount (n C : ℕ) (M L : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [Fintype L] (sheets : ℕ) : ℕ :=
  registeredReturnCount n M L sheets +
    (C+1)^n * (Fintype.card L * registeredWideProbeCount n C *
      physicalMaterialOverlap (n:=n) M L) * sheets

/-- Both box counts contain the same original return count. This comparison
works for all sheet counts, including zero, without comparing probe sets. -/
theorem registered_actual_coarse_dominate (n : ℕ) (M L : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [Fintype L] (small large sheets : ℕ) :
    registeredCoarseCount n large M L sheets ≤
      registeredActualPaletteFactor n (Fintype.card L) large * registeredCoarseCount n small M L sheets := by
  let m := physicalMaterialOverlap (n:=n) M L * sheets
  let a := registeredReturnCount n M L sheets
  let f := (large+1)^n * (Fintype.card L * registeredWideProbeCount n large)
  have one : 1 ≤ (2:ℕ)^n := Nat.succ_le_of_lt (by positivity)
  have hm : m ≤ a :=
    (show m ≤ 2^n*m by simpa only [one_mul] using Nat.mul_le_mul_right m one).trans
      (registeredReturnCount_bounds n M L sheets).1
  have hs : a ≤ registeredCoarseCount n small M L sheets := by
    unfold registeredCoarseCount
    exact Nat.le_add_right _ _
  have eq : registeredCoarseCount n large M L sheets = a + f*m := by
    simp only [registeredCoarseCount,a,f,m,Nat.mul_assoc]
  rw [eq]
  exact palette_box_bound n (Fintype.card L) large m a _ hm hs

#print axioms registered_actual_coarse_dominate


#print axioms registeredCoarseCount

theorem ReachedGaussianPartition.registered_coarse_exact_tags [DecidableEq L] (C : ℕ)
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (B : Set M) (center : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      ∀ j, |(center (owner i.val) - site.chart (owner i.val) x) j| ≤
        (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    let room := E₀.chargedGridRoom R order step atoms
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (scale : Fin U.weight.count → ℝ),
    (∀ a, (src a).source = (geometryAt a).1 ∧ (src a).center = (geometryAt a).2.1 ∧
      (src a).frequency = (geometryAt a).2.2 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(geometryAt a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ a, U.weight.realField a = scale a • (src a).onManifold (src a).nativeReal) →
    (∀ a, U.weight.imagField a = scale a • (src a).onManifold (src a).nativeImag) →
    let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ x ∈ B, x ∈ tsupport (E₀.amplitude R i)
    let num := (C+1)^n*kept.card*sheets*angles
    let T := site.amplitude^(-(P.β+P.β))
    (U.occupiedLetters B).card ≤ (U.occupiedModes B).card ∧
      ((U.occupiedModes B).card:ℝ) ≤ (num:ℝ)*(9*T)^n := by
  classical
  intro d U room geometryAt src scale tagged re im kept num T
  have hT : 1 ≤ T := registered_primary_amplitude site.positive site.small P.beta_pos.le
  have home (a) : (src a).source = owner (room a).val := (tagged a).1
  have live (a) : (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) :=
    (tagged a).2.2.2.1
  have basic := E₀.registered_primary_count R P sheets angles order 3 w bumps
    sheetCap step spacing atoms angleCap src home live (fun a => by
      intro y hy j
      simpa only [NNReal.coe_ofNat] using (tagged a).2.2.2.2 y hy j)
  let tags := physicalMaterialOverlap (n:=n) M L*sheets*angles
  have each (b z) (hz : z ∈ site.obs b) :
      ((activeIntegerPacketModes site.chart (fun a => (src a).source)
        (fun a => (src a).body) b z).card:ℝ) ≤ (tags:ℝ)*(9*T)^n := by
    refine (basic b z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ n)
      (Nat.cast_nonneg _))
    · have tp := zero_lt_one.trans_le hT
      change 0 ≤ 2*((3:ℝ≥0):ℝ)*T+3
      positivity
    · change 2*((3:ℝ≥0):ℝ)*T+3 ≤ 9*T
      rw [NNReal.coe_ofNat]
      linarith only [hT]
  let cover : MixedPrimaryCover site U := {
    source := fun a => (src a).source
    body := fun a => (src a).body
    primary := fun a => .inl a.val
    label := fun _ => Or.inl rfl
    closed := fun a => (src a).closedBody
    realBody := by
      intro a
      rw [re a]
      exact (tsupport_smul_subset_right (fun _ : M => scale a) _).trans (src a).real_spec.2.1
    imagBody := by
      intro a
      rw [im a]
      exact (tsupport_smul_subset_right (fun _ : M => scale a) _).trans (src a).imag_spec.2.1
    countRate := (primaryGridCountRate n tags 2 2).coefficient
    loss := (primaryGridCountRate n tags 2 2).loss*⟨P.β,P.beta_pos.le⟩
    count := fun b z hz => (each b z hz).trans_eq
      (registered_primary_count_price (n:=n) site.positive P.beta_pos.le tags) }
  have letters := U.occupiedLetters_bound cover.hasLetterOrder B
  rw [Nat.mul_one] at letters
  refine ⟨letters,?_⟩
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin layout).symm
  let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let angle := fun a => (enum a).2.2
  let sites (i : ↥E₀.labels) := physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  let idx := fun a => -(pick a).2.val
  have inj : Injective (fun a => (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have scaled : (d:ℝ)*(3/site.amplitude^P.β) = (step:ℝ)*(3*T) := by
    rw [spacing]
    change Real.sqrt site.δ * (3/site.amplitude^P.β) =
      Real.sqrt site.δ * site.amplitude^P.β * (3 * site.amplitude^(-(P.β+P.β)))
    rw [show -(P.β+P.β) = (-P.β)+(-P.β) by ring,Real.rpow_add site.positive,
      Real.rpow_neg site.positive.le]
    field_simp [(Real.rpow_pos_of_pos site.positive P.β).ne'] <;> ring
  refine le_trans ?_ (registered_primary_count_price (n:=n) site.positive P.beta_pos.le num).symm.le
  refine cover.occupied_price_on_coarse_region B room (fun _ => 0)
    (fun i => center (owner i.val)) (fun _ => step) idx
    (fun a => (pick a).1.val) (fun a => (angle a).val) inj
    kept kept.card sheets angles le_rfl ?_
    (fun a => (pick a).1.isLt.trans_le (sheetCap _))
    (fun a => (angle a).isLt.trans_le (angleCap _ _)) P.β P.beta_pos.le C ?_ ?_
  · intro a y hy hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(src a).chart.symm y,hit,live a ⟨y,hy,rfl⟩⟩
  · intro a y hy j
    change |(y - nativeGridCenter (0:X) step (idx a)) j| ≤ (step:ℝ)*(3*T)
    have grid : (geometryAt a).2.1 = nativeGridCenter (0:X) step (idx a) :=
      physicalLatticeSite_original step (pick a).2.val
    rw [← grid]
    exact ((tagged a).2.2.2.2 y hy j).trans_eq scaled
  · intro a y hy hit j
    have seen := spread (room a) ((src a).chart.symm y) hit (live a ⟨y,hy,rfl⟩) j
    have chartEq : site.chart (owner (room a).val) ((src a).chart.symm y) = y := by
      rw [← home a]
      exact (src a).chart.right_inv ((src a).target hy)
    rw [chartEq] at seen
    exact seen

theorem ReachedGaussianPartition.registered_coarse_receipt [DecidableEq L] (C : ℕ)
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (fit : (step:ℝ)*site.amplitude^(-(P.β+P.β)) ≤ (w:ℝ)) (B : Set M) (center : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      dist (center (owner i.val)) (site.chart (owner i.val) x) ≤
        (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    let room := E₀.chargedGridRoom R order step atoms
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (scale : Fin U.weight.count → ℝ),
    (∀ a, (src a).source = (geometryAt a).1 ∧ (src a).center = (geometryAt a).2.1 ∧
      (src a).frequency = (geometryAt a).2.2 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(geometryAt a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ a, U.weight.realField a = scale a • (src a).onManifold (src a).nativeReal) →
    (∀ a, U.weight.imagField a = scale a • (src a).onManifold (src a).nativeImag) →
    let num := registeredCoarseCount n C M L sheets*angles
    let T := site.amplitude^(-(P.β+P.β))
    let K := ⌊(num:ℝ)*(9*T)^n⌋₊
    let rate := primaryGridCountRate n num 2 2
    (K:ℝ) ≤ (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss*⟨P.β,P.beta_pos.le⟩:ℝ≥0):ℝ)) ∧
      (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
  classical
  intro d U room geometryAt src scale tagged re im num T K rate
  have tp : 0 < T := Real.rpow_pos_of_pos site.positive _
  have stepLe : (step:ℝ)*((C:ℝ)*T) ≤ (C:ℝ)*(w:ℝ) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg _)
  have coords (i : ↥E₀.labels) (x : M) (hx : x ∈ B) (hit : x ∈ tsupport (E₀.amplitude R i))
      (j : Fin n) : |(center (owner i.val) - site.chart (owner i.val) x) j| ≤ (step:ℝ)*((C:ℝ)*T) := by
    have sub := spread i x hx hit
    rw [dist_eq_norm] at sub
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le
      (center (owner i.val) - site.chart (owner i.val) x) j).trans sub
  have pack := E₀.registered_wide_room_bound R C w bumps B center
    (fun i x hx hit => (spread i x hx hit).trans stepLe)
  obtain ⟨letters,actual⟩ := E₀.registered_coarse_exact_tags R C P sheets angles order w bumps
    sheetCap step spacing atoms angleCap prim B center coords src scale tagged re im
  have paid : (U.occupiedModes B).card ≤ K := by
    apply Nat.le_floor
    refine actual.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have funded := (Nat.mul_le_mul_right sheets (Nat.mul_le_mul_left ((C+1)^n) pack)).trans
      (Nat.le_add_left _ (registeredReturnCount n M L sheets))
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right angles funded)
  refine ⟨?_,paid,letters.trans paid⟩
  exact (Nat.floor_le (by positivity : 0 ≤ (num:ℝ)*(9*T)^n)).trans_eq
    (registered_primary_count_price (n:=n) site.positive P.beta_pos.le num)

/-- Use the same trimmed positions for the primary solve, the observed
velocity and subsequent room counts. The coefficient of the grid count
is fixed before any observation or return window is chosen. -/
theorem ReachedGaussianPartition.registered_primary_with_coarse_prices [DecidableEq L] (C : ℕ)
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (flight : RegisteredFlightGain P site.amplitude)
    (widthEq : (w:ℝ) = (1+32:ℝ)*site.amplitude^
      (blockExponent stage/2-P.β-(blockExponent stage/640-P.β))/128)
    (m : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape freq err : ℝ≥0)
    (reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160)
    (other : Key → M → ℝ) (later : Key → ℝ) :
    let count := registeredCoarseCount n C M L sheets
    let slots := angles
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms geometry stage m count slots
      det dv power pre mass intensity shape freq)
    let depth := nativeGridFeedbackDepth n stage
    let H := quarticFeedbackOrder m depth
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    let room := E₀.chargedGridRoom R order step atoms
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    let steps := 2*(nativeGridFeedbackDepth n stage-520+1)
    let buffer := w
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (t : Fin U.weight.count → ℝ),
    (∀ i, (src i).width = d) →
    (∀ a, (src a).source = (geometryAt a).1 ∧ (src a).center = (geometryAt a).2.1 ∧
      (src a).frequency = (geometryAt a).2.2 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(geometryAt a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ i, t i ≤ ((mass*intensity:ℝ≥0):ℝ)^2) →
    ∀ raw : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
      ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
      ((src i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) H,
    (∀ i, (raw i).profile ≤ shape) → (∀ i, ‖(raw i).frequency‖ ≤ freq) →
    (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((src i).spatialSite.sourceProjection site.reference site.σ u v)
          (((d:ℝ)^2*((d:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖))) →
    let ρ := fun i => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) →
    (∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) →
    let A := spatialPrimaryTotalPrice n (count*slots) 1 2 (mass*intensity)
    A*(packetTransitionPrice (site.transition H) H*spatialPrimaryNativePrice H freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    let phase := chargedPhaseRegister src other
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases phase wave
    ((∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) ∧
    U.weight.mean = 0 ∧ (∀ i, U.label i = Finsupp.single (.inl i.val) 1) ∧
    ∃ cover : MixedPrimaryCover installed U,
      cover.countRate ≤ cost.primaryCount.coefficient ∧
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) ∧
      (∀ i, cover.source i = (src i).source) ∧ (∀ i, cover.body i = (src i).body) ∧
      ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*P.β) →
      ∀ o z, z ∈ site.obs o →
        let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
          cost.primary (P.β+P.η) 0 z) ∧
    ∀ (B : Set M) (center : L → X),
      (∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) x) ≤
          (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) →
      ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
          site.amplitude^(-((cost.primaryCount.loss:ℝ)*(P.β+P.η))) ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
  intro count slots geometry cost depth H d U room geometryAt steps buffer src t width tagged
    intensityCap raw profile frequency projection ρ re im A move last phase wave installed
  obtain ⟨_,coarse,_,gain⟩ := registered_flight_grid_gain P site fine w widthEq flight
  constructor
  · refine registered_primary_purchase site atoms prim P fine m count slots det dv power pre
      mass intensity shape freq err reserve other later src src t steps buffer width
      (fun a => ⟨rfl,rfl,rfl,Set.Subset.rfl⟩) intensityCap ?_ raw profile frequency gain projection
      re im move last
    intro b z hz
    have paid := E₀.registered_primary_charged_count R P sheets angles order w bumps sheetCap step
      spacing atoms angleCap src (fun a => (tagged a).1) (fun a => (tagged a).2.2.2.1)
      (fun a y hy j => by simpa only [NNReal.coe_ofNat] using (tagged a).2.2.2.2 y hy j) b z hz
    have extra : registeredReturnCount n M L sheets ≤ count := Nat.le_add_right _ _
    have tp : 0 < site.amplitude^(-(P.β+P.β)) := Real.rpow_pos_of_pos site.positive _
    exact paid.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right slots extra)) (by positivity))
  intro B center spread
  have fit : (step:ℝ)*site.amplitude^(-(P.β+P.β)) ≤ (w:ℝ) := by
    have eq := registered_site_step_mul_scaled_return P site fine step spacing 1
    rw [one_mul,one_mul] at eq
    exact eq.le.trans coarse
  obtain ⟨paid,obs,letters⟩ := E₀.registered_coarse_receipt R C P sheets angles order w bumps
    sheetCap step spacing atoms angleCap prim fit B center spread src ρ tagged re im
  refine ⟨_,paid.trans ?_,obs,letters⟩
  let base := primaryGridCountRate n (count*slots) 2 2
  have widen : base.loss ≤ cost.primaryCount.loss := by
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dv) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  have loss : ((base.loss*⟨P.β,P.beta_pos.le⟩ : ℝ≥0):ℝ) ≤
      (cost.primaryCount.loss:ℝ)*(P.β+P.η) := by
    have bound (b : ℝ≥0) : ((base.loss*b:ℝ≥0):ℝ) = (base.loss:ℝ)*(b:ℝ) := by
      simp only [NNReal.coe_mul]
    exact (bound ⟨P.β,P.beta_pos.le⟩).le.trans
      (mul_le_mul (show (base.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ) from widen)
        (le_add_of_nonneg_right P.eta_pos.le) P.beta_pos.le cost.primaryCount.loss.property)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg loss))
    cost.primaryCount.coefficient.property

#print axioms ReachedGaussianPartition.registered_primary_with_coarse_prices

/-- Apply the purchased coarse estimate to both pullbacks. The same real
price bounds the modes and letters in every cell, even if the natural
number produced by the estimate depends on the cell. -/
theorem ReachedGaussianPartition.registered_two_return_prices
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    {U : Weight} {price : ℝ} {J : Type*} :
    let C := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let legRadius := (2*((n:ℝ)+1))*Real.sqrt (site.amplitude^(blockExponent stage))
    (∀ (B : Set M) (center : L → X),
      (∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) p) ≤
          (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) →
      ∃ K : ℕ, (K:ℝ) ≤ price ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K) →
    ∀ (room w₂ w₃ : J → Set M),
    (∀ a, ∀ p ∈ room a, ∀ y ∈ room a, RegisteredMeshLeg site legRadius p y) →
    (∀ a, ∀ p ∈ room a, ∀ y ∈ w₂ a, RegisteredMeshLeg site legRadius p y) →
    (∀ a, ∀ p ∈ room a, ∀ y ∈ w₃ a, RegisteredMeshLeg site legRadius p y) →
    ∀ c : J,
      let B := returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))
      ((U.occupiedModes B).card:ℝ) ≤ price ∧ ((U.occupiedLetters B).card:ℝ) ≤ price := by
  intro C legRadius receipt room w₂ w₃ base second third c B
  obtain ⟨center,spread⟩ := E₀.registered_mesh_double_centers R P paid w bumps hw wide fine
    step spacing room w₂ w₃ c (base c) second third
  obtain ⟨K,cap,modes,letters⟩ := receipt B center (fun i p hp live => (spread i p hp live).2)
  refine ⟨le_trans ?_ cap,le_trans ?_ cap⟩
  · exact_mod_cast modes
  · exact_mod_cast letters

#print axioms ReachedGaussianPartition.registered_two_return_prices

section RegisteredNativeWindows
open Convergence.Smoothing
variable [DecidableEq L]

/-- The physical source is both visible and subordinate. -/
theorem registered_physical_source_point (site : Site)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    {p : M} (hp : p ∈ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx) :
    p ∈ site.window o ∧ site.chart o p ∈ nativeGridPaletteWindow site origins b o idx := by
  rcases hp with ⟨x,hx,rfl⟩
  have member := (nativeGridPaletteWindow_spec site origins b o idx).2.2 hx
  rw [(site.chart o).right_inv member.1]
  refine ⟨?_,member⟩
  obtain ⟨y,hy,eq⟩ := hx
  have core := physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hy
  change site.chart o y = x at eq
  rw [← eq,(site.chart o).left_inv (site.atlas.subordinate o core)]
  exact carry o core

/-- Use the original physical source as the first endpoint, and either
the original palette or the observed material ball as the second. -/
theorem registered_physical_grid_leg (site : Site)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    {p y : M} (hp : p ∈ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx)
    (hy : y ∈ (site.chart o).symm '' (nativeGridPaletteWindow site origins b o idx ∪
      Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b))) :
    RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y := by
  obtain ⟨source,member⟩ := registered_physical_source_point site carry origins b o idx hp
  have live : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty := by
    obtain ⟨q,hq,_⟩ := hp
    exact ⟨q,hq⟩
  let c := nativeGridCenter (origins o) b idx
  have first : site.chart o p ∈ Metric.closedBall c (((n:ℝ)+1)*(b:ℝ)) :=
    Metric.mem_closedBall.mpr (original_charged_palette_center_radius site origins b o idx member)
  have lower : Real.sqrt (n:ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n,?_⟩
    rcases Nat.eq_zero_or_pos n with zero|positive
    · simp [zero]
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast positive
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_nonneg.mpr one)]
  rcases hy with ⟨z,hz,rfl⟩
  have obs : z ∈ (site.chart o).target := by
    rcases hz with palette | ball
    · exact palette.1
    · exact nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
        (physicalGrid_closedBall_observed site origins b o idx live fits ball)
  have second : site.chart o ((site.chart o).symm z) ∈ Metric.closedBall c (((n:ℝ)+1)*(b:ℝ)) := by
    rw [(site.chart o).right_inv obs]
    apply Metric.mem_closedBall.mpr
    rcases hz with palette | ball
    · exact original_charged_palette_center_radius site origins b o idx palette
    · exact (Metric.mem_closedBall.mp ball).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right lower 1) b.property.le)
  exact registered_mesh_leg_of_balls (site:=site) o c source ((site.chart o).map_target obs)
    first second (by apply le_of_eq; ring)

#print axioms registered_physical_source_point
#print axioms registered_physical_grid_leg
/-- The room inclusion used for counting also gives the body inclusion
for the chart image of the same partition support. -/
theorem registered_physical_body_of_support (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (f : M → ℝ) (sub : tsupport f ⊆ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx) :
    (site.chart o) '' tsupport f ⊆
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := sub hx
  rw [(site.chart o).right_inv ((nativeGridPaletteWindow_spec site origins b o idx).2.2 hy).1]
  exact hy

/-- Recover the closed physical source from its chart image. -/
theorem registered_physical_source_closed (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ) :
    IsClosed ((site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx) := by
  let e := site.chart o
  have back (f : M → ℝ) (inside : tsupport f ⊆ e.source) :
      IsClosed (e.symm '' (e '' tsupport f)) := by
    have eq : e.symm '' (e '' tsupport f) = tsupport f := by
      ext x
      constructor
      · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
        rw [e.left_inv (inside hp)]
        exact hp
      · exact fun hx => ⟨e x,⟨x,hx,rfl⟩,e.left_inv (inside hx)⟩
    rw [eq]
    exact isClosed_tsupport _
  apply back
  intro x hx
  exact site.atlas.subordinate o (physicalGridMask_tsupport site.atlas site.center site.scale
    origins b o idx hx)

/-- Outside the material ball the two positions need only vanish wherever
the selected partition function vanishes. The selected word supplies a
point in the original body, so the whole ball is observed in this chart. -/
theorem registered_native_mode_windows (site : Site) {J : Type*} [Fintype J]
    {U V Z : Weight} {i : Fin 3} (G : RegisteredGridSpectrum site U V Z i J)
    (origins : L → X) (b : Pos) (cell : J → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (sub : ∀ c, G.body c ⊆ physicalGridSourceBody site.atlas site.center site.scale
      origins b (G.origin c) (cell c)) (modes : Fin G.count → QuarticModeField n M) :
    let ball := fun c => Metric.closedBall (nativeGridCenter (origins (G.origin c)) b (cell c))
      (materialGridRadius n b)
    let window := fun c => (site.chart (G.origin c)).symm ''
      (nativeGridPaletteWindow site origins b (G.origin c) (cell c) ∪ ball c)
    (∀ a x,
      let c := mixedGridCell G.labels a
      G.partition c x = 0 → x ∉ (site.chart (G.origin c)).symm '' ball c →
        (modes a).realField x = 0 ∧ (modes a).imagField x = 0) →
    ∀ a, tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
      window (mixedGridCell G.labels a) := by
  intro ball window off a
  let c := mixedGridCell G.labels a
  let o := G.origin c
  let e := site.chart o
  let src := physicalGridSourceBody site.atlas site.center site.scale origins b o (cell c)
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c)
      (i.val+2) (G.body c) (site.forcing U V Z i o) := (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
  have live : src.Nonempty := ⟨z,sub c hz⟩
  have target : ball c ⊆ e.target := fun _ hx =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      (physicalGrid_closedBall_observed site origins b o (cell c) live fits hx)
  have compact : IsCompact (e.symm '' ball c) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono target)
  let K := (e.symm '' src) ∪ (e.symm '' ball c)
  have closed : IsClosed K :=
    (registered_physical_source_closed site origins b o (cell c)).union compact.isClosed
  have inside : K ⊆ window c := by
    rintro _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · exact ⟨y,Or.inl ((nativeGridPaletteWindow_spec site origins b o (cell c)).2.2 hy),rfl⟩
    · exact ⟨y,Or.inr hy,rfl⟩
  have zero (x : M) (hx : x ∉ K) :
      (modes a).realField x = 0 ∧ (modes a).imagField x = 0 := by
    refine off a x ?_ (fun h => hx (Or.inr h))
    by_contra nz
    obtain ⟨seen,hit⟩ := G.carries c x nz
    exact hx (Or.inl ⟨e x,sub c hit,e.left_inv seen⟩)
  apply Set.Subset.trans _ inside
  apply Set.union_subset
  · apply closure_minimal _ closed
    intro x hx
    by_contra absent
    exact hx (zero x absent).1
  · apply closure_minimal _ closed
    intro x hx
    by_contra absent
    exact hx (zero x absent).2

#print axioms registered_physical_body_of_support
#print axioms registered_physical_source_closed
#print axioms registered_native_mode_windows

/-- The normalized grid coordinates have squared norm at most n.
The extra unit in the material radius puts the whole palette in the open ball. -/
theorem registered_palette_inside_material_ball (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ) :
    nativeGridPaletteWindow site origins b o idx ⊆
      Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) := by
  intro p hp
  let e := site.chart o
  let c := nativeGridCenter (origins o) b idx
  let v := nativeChart e c b (e.symm p)
  have q (j : Fin n) : |v j| ≤ 1 := (hp.2.2 j).le
  have sq : ‖v‖^2 ≤ (n:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin n, ‖v j‖^2 ≤ ∑ _j : Fin n, (1:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using q j) _
      _ = (n:ℝ) := by simp
  have bound := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq (norm_nonneg v)] at bound
  have iden : p-c = (b:ℝ) • v := by
    change p-c=(b:ℝ) • ((b:ℝ)⁻¹ • (e (e.symm p)-c))
    rw [e.right_inv hp.1,smul_smul,mul_inv_cancel₀ b.property.ne',one_smul]
  apply Metric.mem_ball.mpr
  change dist p c < (Real.sqrt (n:ℝ)+1)*(b:ℝ)
  rw [dist_eq_norm,iden,norm_smul,Real.norm_eq_abs,abs_of_pos b.property,
    mul_comm (Real.sqrt (n:ℝ)+1)]
  exact mul_lt_mul_of_pos_left (by linarith only [bound]) b.property

/-- A subordinate partition function has compact support in the solving
chart. The physical source inclusion already places it in the chart source. -/
theorem registered_native_partition_compact (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (f : M → ℝ) (sub : tsupport f ⊆ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx) :
    IsCompact ((site.chart o) '' tsupport f) ∧
    (site.chart o) '' tsupport f ⊆
      Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) := by
  have body : physicalGridSourceBody site.atlas site.center site.scale origins b o idx ⊆
      nativeGridPaletteWindow site origins b o idx :=
    (nativeGridPaletteWindow_spec site origins b o idx).2.2
  have visible : tsupport f ⊆ (site.chart o).source := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := sub hp
    exact (site.chart o).map_target (body hy).1
  have compact : IsCompact (tsupport f) := (isClosed_tsupport f).isCompact
  refine ⟨compact.image_of_continuousOn ((site.chart o).continuousOn.mono visible),?_⟩
  exact (registered_physical_body_of_support site origins b o idx f sub).trans
    (body.trans (registered_palette_inside_material_ball site origins b o idx))

/-- Localize the mask on the actual partition image and put a second
smooth plateau around the resulting source, both in the same open ball. -/
theorem registered_native_double_masks (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (f : M → ℝ) (sub : tsupport f ⊆ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx)
    (mask : X → ℝ) :
    let O := Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    ContDiffOn ℝ ∞ mask O →
    ∃ source χ : X → ℝ, ContDiff ℝ ∞ source ∧ HasCompactSupport source ∧
      tsupport source ⊆ O ∧ EqOn source mask ((site.chart o) '' tsupport f) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  intro O smooth
  obtain ⟨compact,inside⟩ := registered_native_partition_compact site origins b o idx f sub
  exact CriticalEmbedding.Convergence.registered_double_masks
    compact Metric.isOpen_ball inside mask smooth

#print axioms registered_palette_inside_material_ball
#print axioms registered_native_partition_compact
#print axioms registered_native_double_masks

/-- Count the fourth spectrum with both returned fields on the original cells. -/
theorem registered_fourth_count_on_physical_grid (site : Site)
    {J : Type*} [Fintype J] (U : Weight) (cover : MixedPrimaryCover site U)
    (origins : L → X) (b : Pos) (chart : J → L) (cell : J → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (part : SmoothPartitionOfUnity J IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (site.chart (chart c)).source)
    (price : ℝ) :
    let room := fun j => (site.chart (chart j)).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b (chart j) (cell j)
    let ball := fun j => Metric.closedBall (nativeGridCenter (origins (chart j)) b (cell j))
      (materialGridRadius n b)
    let window := fun j => (site.chart (chart j)).symm ''
      (nativeGridPaletteWindow site origins b (chart j) (cell j) ∪ ball j)
    (∀ c, tsupport (part c) ⊆ room c) →
    (∀ c, ((U.occupiedModes
      (returnSourceRegion room window (returnSourceRegion room window (room c)))).card:ℝ) ≤ price) →
    ∀ (v : Fin (RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).count → ℝ) (P : QuarticMeanField n M)
      (p : Fin (RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).count → QuarticModeField n M),
      (∀ a x,
        let c := mixedGridCell (RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).labels a
        part c x = 0 → x ∉ (site.chart (chart c)).symm '' ball c →
          (p a).realField x = 0 ∧ (p a).imagField x = 0) →
      ∀ (w : Fin (RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).count → ℝ) (Q : QuarticMeanField n M)
        (q : Fin (RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).count → QuarticModeField n M),
        (∀ a x,
          let c := mixedGridCell (RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).labels a
          part c x = 0 → x ∉ (site.chart (chart c)).symm '' ball c →
            (q a).realField x = 0 ∧ (q a).imagField x = 0) →
        ∀ (slots : Finset (Fin (RegisteredGridSpectrum.fourthPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).count)) (cells : Finset J),
          (∀ a ∈ slots, mixedGridCell (RegisteredGridSpectrum.fourthPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).labels a ∈ cells) →
          slots.card ≤ cells.card * (1+2*⌊price⌋₊)^4 ∧
          (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^4 := by
  intro room ball window sub cap v P p off₂ w Q q off₃ slots cells used
  let G₂ := RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside
  let V := G₂.pricedReturn v P p
  let G₃ := RegisteredGridSpectrum.thirdPriceGrid site U V cover (G₂.hasLetterOrder v P p) chart part inside
  let Z := G₃.pricedReturn w Q q
  let G₄ := RegisteredGridSpectrum.fourthPriceGrid site U V Z cover (G₂.hasLetterOrder v P p) (G₃.hasLetterOrder w Q q) chart part inside
  have bodySub := fun c => registered_physical_body_of_support site origins b (chart c)
    (cell c) (part c) (sub c)
  have placed₂ := registered_native_mode_windows site G₂ origins b cell fits bodySub p off₂
  have placed₃ := registered_native_mode_windows site G₃ origins b cell fits bodySub q off₃
  exact RegisteredGridSpectrum.fourth_count_of_placed_returns site U cover chart part inside
    room window window sub price cap v P p placed₂ w Q q placed₃ slots cells used

#print axioms registered_fourth_count_on_physical_grid

end RegisteredNativeWindows

/-- The material ball and the palette use the same charged mesh.
Their union thus supplies both return windows on every actual source. -/
theorem ReachedGaussianPartition.registered_native_return_prices [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    {U : Weight} {price : ℝ} {J : Type*} :
    let C := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ (B : Set M) (center : L → X),
      (∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) p) ≤
          (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) →
      ∃ K : ℕ, (K:ℝ) ≤ price ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K) →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    ∀ (origins : L → X) (chart : J → L) (cell : J → Fin n → ℤ),
    let room := fun j => (site.chart (chart j)).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b (chart j) (cell j)
    let window := fun j => (site.chart (chart j)).symm ''
      (nativeGridPaletteWindow site origins b (chart j) (cell j) ∪
       Metric.closedBall (nativeGridCenter (origins (chart j)) b (cell j)) (materialGridRadius n b))
    ∀ j : J,
      let B := returnSourceRegion room window (returnSourceRegion room window (room j))
      ((U.occupiedModes B).card:ℝ) ≤ price ∧ ((U.occupiedLetters B).card:ℝ) ≤ price := by
  intro C b receipt carry origins chart cell room window
  let legRadius := (2*((n:ℝ)+1))*(b:ℝ)
  have fits : 2*materialGridRadius n b ≤ site.atlas.radius := paid.2.2.2.1
  have leg : ∀ j, ∀ p ∈ room j, ∀ y ∈ window j, RegisteredMeshLeg site legRadius p y :=
    fun j _ hp _ hy => registered_physical_grid_leg site carry origins b (chart j) (cell j) fits hp hy
  have sub : ∀ j, room j ⊆ window j := by
    intro j y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨z,Or.inl ((nativeGridPaletteWindow_spec site origins b (chart j) (cell j)).2.2 hz),rfl⟩
  exact E₀.registered_two_return_prices (U:=U) (price:=price) (J:=J) R P paid w bumps hw wide fine step spacing receipt
    room window window (fun j p hp y hy => leg j p hp y (sub j hy)) leg leg

#print axioms ReachedGaussianPartition.registered_native_return_prices

end SharpPrimaryJoin
end RegisteredForwardGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
