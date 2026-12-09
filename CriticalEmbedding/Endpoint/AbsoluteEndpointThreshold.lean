import CriticalEmbedding.Endpoint.ComplexOrdinaryDimension
import CriticalEmbedding.Endpoint.FeedbackSourceEndpoint
import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint
import CriticalEmbedding.Installation.TerminalSampledShape
import CriticalEmbedding.Endpoint.ManifoldCases
import CriticalEmbedding.Coefficients.CommonSparseSupports
import CriticalEmbedding.Coefficients.BasicRestrictionElection
import CriticalEmbedding.Coefficients.ComplexPrefixFrame
import CriticalEmbedding.Coefficients.NativeEmbeddedMetricStart
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Reference.H2Approximation
import CriticalEmbedding.Convergence.PhysicalInitialClass

/-!
# A single absolute threshold for the material, pencil and reference endpoints

The numerical sparse projection uses the total size of the trimmed funded
graph. This is larger than its maximum degree. The dimension is fixed
before choosing its actual funded layout, a chart, any scalar name, or a
price for a later regularity block. We elect numerical registers for every
support pattern at once and then use one scalar tuple in the prescribed
material window. The restricted rank concerns the image of the
actual basic firsts at that same material parameter and point.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Matrix Module Manifold Bundle Coefficients Coefficients.Continuation Incidence
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology AtlasParameterInstances TensorProduct

universe u v

/-- The arguments of all these existence and quantitative bounds are
absolute. The sparse projection uses the funded *total* of 6000000000
and the affine whole-form projection uses 7000022+13603 in the released
inventory. Neither numerical parameter is a number of chart centers. -/
def absoluteEndpointThreshold : ℕ :=
  max (max releasedOrdinaryThreshold (basicRestrictionThreshold 7013625))
    (max (max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose)
      FundedInventory.exists_released_layout.choose)

theorem absoluteEndpointThreshold_released {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    releasedOrdinaryThreshold ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)

theorem absoluteEndpointThreshold_sparse {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n :=
  (le_max_left _ _).trans ((le_max_right _ _).trans hn)

theorem absoluteEndpointThreshold_basic {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    basicRestrictionThreshold 7013625 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)

theorem absoluteEndpointThreshold_layout {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    FundedInventory.exists_released_layout.choose ≤ n :=
  (le_max_right _ _).trans ((le_max_right _ _).trans hn)

theorem absoluteEndpointThreshold_realSlice {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    realSliceDimensionThreshold ≤ n := (le_max_left _ _).trans (absoluteEndpointThreshold_released hn)

theorem absoluteEndpointThreshold_source {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    2^40 ≤ n := (fixedDimensionThreshold_covers (realSlice_fixed (absoluteEndpointThreshold_realSlice hn))).1

/-- The admissible dimensions have a true target coordinate, before any
choice of an origin or a separating component translation. -/
theorem absoluteEndpointThreshold_coordinate {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    0 < criticalDim n := by
  have hlarge := absoluteEndpointThreshold_source hn
  have hsplit := (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).reference.1
  omega

/-- A budget for every admissible color, register width, signed group
count and released basic image. It can be used before fixing the
complex witness rank, marked-space dimension or corank loss. -/
structure EndpointDimensionData (n : ℕ) : Prop where
  source : 2^40 ≤ n
  exactTarget : (2*n-1)+verticalSlotCount n = criticalDim n
  targetCoordinate : 0 < criticalDim n
  legacy : FixedDimensionNumerics n
  slice : AbsoluteDimensionNumerics n 13603
  sparse : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n
  movingBasic : basicRestrictionThreshold 7013625 ≤ n
  whole : absoluteComplexRankThreshold 7013625 ≤ n
  projector : SignedPencilScratch.pencilTestDim 96 n + 1 ≤ n/9 ∧ n/9 ≤ n/8
  group : ∀ J d, J ≤ 13603*ceilSqrt n → d+96*96+1 = n/9 →
    SignedGroupDimensionBounds n J ∧
    96*installedGroupCount n+n < d+(97*n)/100 ∧
    2*installedGroupCount n+J < d ∧ 2*n+n/20 < 3916*installedGroupCount n
  basic : ∀ m h s r, releasedOrdinaryInventory n m → h ≤ n+1+n/20 → n/400 ≤ s → s ≤ n → r ≤ 9*s/10 →
    h + basicExtensionSlots n s + ((r+1).choose 2+r*(s-r)) < m
  isolates : ∀ m, 2*n*(Nat.sqrt n+1) ≤ m+35*(Nat.sqrt n+1) →
    ∀ r ≤ Nat.sqrt n+3, n + ((r+1).choose 2 - 1 + r*(n-r)) < m

theorem absoluteEndpointDimensionData {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    EndpointDimensionData n := by
  let slice := absoluteEndpointThreshold_realSlice hn
  have large := absoluteEndpointThreshold_source hn
  have fixed := realSlice_fixed slice
  have test := fixed_pencil_obstruction fixed
  exact ⟨large,(realSlice_numerics slice).reference.1,absoluteEndpointThreshold_coordinate hn,
    fixedDimensionNumerics fixed,realSlice_numerics slice,absoluteEndpointThreshold_sparse hn,absoluteEndpointThreshold_basic hn,
    (le_max_right _ _).trans (absoluteEndpointThreshold_released hn),⟨test.1,test.2.1⟩,
    fun _ _ hj hd => realSlice_signedGroup_fees slice hj hd,
    fun _ _ _ _ hm hh hmin hs hr => releasedOrdinary_basic_fee slice hm hh hmin hs hr,
    fun _ hm => complexIsolateReserve_fee (C := 35) (by omega) hm⟩

/-- Elect the actual funded position table before any deletion patterns,
and retain its original slot identifiers when producing the released lists. -/
theorem absoluteEndpoint_released_layout {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    let positive : 0 < n := (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive
    ∃ (k : ℕ) (pos : Fin ((n-1).choose 2) ≃ FundedInventory.FullPositions n positive (Fin k)),
      (n+1).choose 2 ≤ (FundedInventory.ordinarySlots pos).card + 7000022*n*(Nat.sqrt n+1) ∧
      ∀ erased : Finset (Fin ((n-1).choose 2)), erased.card ≤ 13603*n*(Nat.sqrt n+1) →
        releasedOrdinaryInventory n (releasedOrdinaryAtoms pos erased).card := by
  intro hpos
  obtain ⟨k,pos,hc⟩ := FundedInventory.exists_released_layout.choose_spec n
    (absoluteEndpointThreshold_layout hn) hpos
  refine ⟨k,pos,hc,?_⟩
  intro erased he
  exact releasedOrdinaryAtoms_inventory (D := Unit) rfl pos (fun _ => erased) (fun _ => he) ()

/-- No point or component is chosen to establish the dimension bound.
At a positive target dimension the componentwise and general endpoint use
exactly the same tail. -/
theorem absoluteEndpoint_connected_iff {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    PrescribedMetricAt.{u} n ↔ PrescribedMetricAtConnected.{u} n :=
  prescribedMetricAt_iff_connected (absoluteEndpointThreshold_coordinate hn)

theorem prescribedMetricTarget_of_absoluteEndpointConnected
    (connected : ∀ n ≥ absoluteEndpointThreshold, PrescribedMetricAtConnected.{u} n) :
    PrescribedMetricTarget.{u} :=
  ⟨absoluteEndpointThreshold, fun n hn => (absoluteEndpoint_connected_iff hn).mpr (connected n hn)⟩

section Basic

variable {E H M N D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {p n : ℕ}

/-- On one raw material tuple the released ordinary family has its absolute
rank and its lower rank on the actual basic image. The stored complement
is the projection defined by the chart-to-cotangent transport. -/
structure ReleasedBasicMaterial (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (b : Basis (Fin n) ℝ E) (basic : Fin (n/20) ↪ N)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ) : Prop where
  whole : ReleasedComplexOrdinary A coords f₀ b count live t
  image : ∀ (c : A.centers) (x : E), x ∈ (extChartAt I c.val).target →
    let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b basic c.val (t,x))
    P.rank = n/20 ∨ P.rank = n/20-1
  relative : ∀ (c : A.centers) (d : D), t ∉ releasedBasicBad A coords f₀ b (live d) basic (c : M)

/-- Use the strict whole and moving-image estimates from the same joint
basic-ordinary jet projection. In particular the exceptional sets require
no separate choice of the basic matrix or of its rank stratum. -/
theorem ae_absoluteEndpoint_releasedBasic [Countable D]
    (hn : absoluteEndpointThreshold ≤ n) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (basic : Fin (n/20) ↪ N) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdis : ∀ d, Disjoint (range basic) (range (live d)))
    (hinv : ∀ d, releasedOrdinaryInventory n (count d)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ReleasedBasicMaterial A coords f₀ b basic count live t := by
  have hd : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  filter_upwards [ae_affineBasicRestrictionRank (C := 7013625) A coords f₀ hf b hd basic count live hdis
    (absoluteEndpointThreshold_basic hn) hinv] with t ht
  refine ⟨?_,fun c x hx => (ht c x hx).1,?_⟩
  · intro c x hx d Q hQ hs hzero
    have rank := ((ht c x hx).2 d Q hQ hs hzero).1
    omega
  · rintro c d ⟨x,hx,Q,hQ,hs,hzero,low⟩
    have rank := ((ht c x hx).2 d Q hQ hs hzero).2
    let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b basic c.val (t,x))
    change (basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank ≤ 9*P.rank/10 at low
    change 9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank at rank
    omega

theorem disjoint_releasedAtomNames {V : Type*} [Fintype V] {k : ℕ}
    (basic : Fin k ↪ N) (raw : V ↪ N) (s : Finset V) (hd : Disjoint (range basic) (range raw)) :
    Disjoint (range basic) (range (releasedAtomNames raw s)) := by
  apply Set.disjoint_left.mpr
  rintro y hy ⟨i,rfl⟩
  exact (Set.disjoint_left.mp hd) hy ⟨_,rfl⟩

/-- Both quantitative ranks refer to one unnormalized pair of physical
forms at the same point. Ordinary rows come from the released list and
the smaller matrix is the table on the actual basic cotangent vectors. -/
theorem ReleasedBasicMaterial.ranks_at_source (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (basic : Fin (n/20) ↪ N) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedBasicMaterial A coords f₀ b basic count live t) (x : M) (d : D)
    (e : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)))
    (F G : LinearMap.BilinForm ℝ (StrongDual ℝ (TangentSpace I x)))
    (hF : ∀ i j, F i j = F j i) (hG : ∀ i j, G i j = G j i) (nz : F ≠ 0 ∨ G ≠ 0)
    (rows : ∀ i, let z := mvfderiv I (affineGlobalField A f₀ (coords t) (live d i)) x
      F z z = 0 ∧ G z z = 0) :
    let u := fun i => mvfderiv I (affineGlobalField A f₀ (coords t) (basic i)) x
    let T := Matrix.of fun i j => (⟨F (u i) (u j),G (u i) (u j)⟩ : ℂ)
    98*n/100 < (ordinaryComplexMatrix e F G).rank ∧
      9*finrank ℝ (Submodule.span ℝ (range u))/10 < T.rank := by
  obtain ⟨c,hc,_⟩ := A.covers x
  exact ⟨good.whole.at_forms A coords f₀ hf b count live t x d e F G hF hG nz rows,
    releasedBasic_rank_at_source A coords f₀ hf b (live d) basic c x hc t (good.relative c d) F G hF hG nz rows⟩

end Basic

section Reserve

open Coefficients.ComplexPrefix

/-- The full released inventory can fund the rounded reserve on the
ordinary scalar family itself, even with the larger real-slice bill. -/
theorem absoluteEndpoint_reserve_fits {n m : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    (hm : releasedOrdinaryInventory n m) : 2*n*(Nat.sqrt n+1) ≤ m := by
  have positive := (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive
  have root := realSlice_released_root (absoluteEndpointThreshold_realSlice hn)
  have slack : 2*(7013625+2)*(Nat.sqrt n+1) ≤ n := by omega
  have paid := Nat.mul_le_mul_left n slack
  have two : (n+1)*n ≤ 2*((n+1).choose 2)+1 := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    omega
  unfold releasedOrdinaryInventory at hm
  nlinarith only [two,hm,paid,positive]

/-- Select genuine unrelated atoms in the funded layout before any
physical row is marked. Their position identifiers remain available to
measure the intersection with the changed positions. -/
theorem absoluteEndpoint_choose_isolates {n q : ℕ} {Ordinary : Type*} [Fintype Ordinary]
    (hn : absoluteEndpointThreshold ≤ n) (pos : Fin q ≃ FundedInventory.FullPositions n
      (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive Ordinary)
    (hq : q = (n-1).choose 2) : Nonempty (Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary) := by
  have hm := releasedOrdinaryAtoms_inventory (D := Unit) hq pos (fun _ => ∅) (by simp) ()
  have enough := absoluteEndpoint_reserve_fits hn hm
  simp [releasedOrdinaryAtoms] at enough
  let e := Fintype.equivFin Ordinary
  let sub : Fin (2*n*(Nat.sqrt n+1)) ↪ Fin (Fintype.card Ordinary) :=
    ⟨fun i => ⟨i.val,i.isLt.trans_le enough⟩,fun i j hij => Fin.ext (congrArg Fin.val hij)⟩
  exact ⟨sub.trans e.symm.toEmbedding⟩

variable {E H M N Ordinary : Type*} [Fintype N] [Fintype Ordinary]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n p q : ℕ}

/-- All allowed changes are read at one mark in the initially reserved
ordinary coordinates. The scalar names are those of the funded layout. -/
def EndpointIsolateReserve
    {hn : 0 < n} (pos : Fin q ≃ FundedInventory.FullPositions n hn Ordinary)
    (raw : Ordinary ↪ N) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Basis (Fin n) ℝ E) (t : Fin p → ℝ) : Prop :=
  let damaged := fun (u : Finset (Fin q)) => Finset.univ.filter (fun i => FundedInventory.ordinarySlot pos (keep i) ∈ u)
  let alive := fun (u : Finset (Fin q)) => Finset.univ \ damaged u
  ∀ (c : A.centers) (u : Finset (Fin q)), (damaged u).card ≤ 35*(Nat.sqrt n+1) →
    ∀ x ∈ (extChartAt I (c : M)).target, Reserve (Nat.sqrt n+1) (fun i =>
      (affineMaterialReadings A coords f₀ b c (t,x) (releasedAtomNames (keep.trans raw) (alive u) i)).2)

/-- Intersect the actual deleted positions with the prechosen reserve.
A large deletion elsewhere in the funded graph does not spend any of
these names. All allowed deletions are tested at the same affine tuple. -/
theorem ae_absoluteEndpoint_prefixReserve
    (hn : absoluteEndpointThreshold ≤ n) (pos : Fin q ≃ FundedInventory.FullPositions n
      (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive Ordinary)
    (raw : Ordinary ↪ N) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E) :
    let damaged := fun (u : Finset (Fin q)) => Finset.univ.filter (fun i => FundedInventory.ordinarySlot pos (keep i) ∈ u)
    let alive := fun (u : Finset (Fin q)) => Finset.univ \ damaged u
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (u : Finset (Fin q)),
      (damaged u).card ≤ 35*(Nat.sqrt n+1) → ∀ x ∈ (extChartAt I (c : M)).target,
        Reserve (Nat.sqrt n+1) (fun i => (affineMaterialReadings A coords f₀ b c (t,x)
          (releasedAtomNames (keep.trans raw) (alive u) i)).2) := by
  intro damaged alive
  let Menu := {u : Finset (Fin q) // (damaged u).card ≤ 35*(Nat.sqrt n+1)}
  let count := fun u : Menu => (alive u.val).card
  let names := fun u : Menu => releasedAtomNames (keep.trans raw) (alive u.val)
  have paid (u : Menu) : 2*n*(Nat.sqrt n+1) ≤ count u+35*(Nat.sqrt n+1) := by
    have h : (Finset.univ : Finset (Fin (2*n*(Nat.sqrt n+1)))).card ≤
        (alive u.val).card+(damaged u.val).card := Finset.card_le_card_sdiff_add_card
    simpa only [Finset.card_univ,Fintype.card_fin] using h.trans (Nat.add_le_add_left u.property _)
  have large := absoluteEndpointThreshold_source hn
  filter_upwards [ae_affine_isolate_reserve (C := 35) A coords f₀ hf b count names (by omega) paid] with t ht
  exact fun c u hu => ht c ⟨u,hu⟩

section PhysicalGraph

open Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory Incidence.FundedBaseline
open Incidence.OldClassification Incidence.OldRows Incidence.SharpBaseline Incidence.BaselineBlocks

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- The large prefix reserve can use the very same 6000000000 menu as
the short-support election. Count only one diagonal per reserved atom.
Keeping the entire neighborhood at each reserved atom would introduce
an extra square-root factor. The ordinary and special labels are
disjoint in the original physical vertex indexing. -/
theorem absoluteEndpoint_physicalReserveMenu {n v : ℕ} {Ord : Type*} [Fintype Ord]
    (hn : absoluteEndpointThreshold ≤ n) (e : Fin v ≃ PhysicalVertices n Ord)
    (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ord) (base : Fin v → Finset (Fin v))
    (hbase : ∀ i, (base i).card ≤ extendedDegree (oldDegree n)+1) :
    let split : Fin v ≃ Ord ⊕ PhysicalVertices n Empty := e.trans splitOrdinary
    let right : PhysicalVertices n Empty ↪ Fin v := Function.Embedding.inr.trans split.symm.toEmbedding
    let left : Fin (2*n*(Nat.sqrt n+1)) ↪ Fin v :=
      (keep.trans Function.Embedding.inl).trans split.symm.toEmbedding
    let special := Finset.univ.map right
    let reserved := Finset.univ.map left
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      (∀ i ∈ special, g.val i = base i) ∧ (∀ i ∈ reserved, g.val i = {i}) ∧
      (∀ i, i ∉ special → i ∉ reserved → g.val i = ∅) ∧
      (∑ i, (g.val i).card) ≤ 5922000002*n*(Nat.sqrt n+1) := by
  intro split right left special reserved
  let graph := includeIsolatedDiagonals (trim base special) reserved
  have hdis (i : Fin v) (hi : i ∈ reserved) : i ∉ special := by
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
    rintro h
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp h
    have impossible := congrArg split (hk.trans hj.symm)
    change split (split.symm (Sum.inr k)) = split (split.symm (Sum.inl (keep j))) at impossible
    simp at impossible
  have onOld (i : Fin v) (hi : i ∈ special) : graph i = base i := by
    have hout : i ∉ reserved := fun hr => hdis i hr hi
    simp [graph,includeIsolatedDiagonals,trim,hi,hout]
  have onReserve (i : Fin v) (hi : i ∈ reserved) : graph i = {i} := by
    simp [graph,includeIsolatedDiagonals,trim,hi,hdis i hi]
  have away (i : Fin v) (hi : i ∉ special) (hr : i ∉ reserved) : graph i = ∅ := by
    simp [graph,includeIsolatedDiagonals,trim,hi,hr]
  have degree (i : Fin v) : (graph i).card ≤ extendedDegree (oldDegree n)+1 := by
    by_cases hs : i ∈ special
    · rw [onOld i hs]
      exact hbase i
    · by_cases hr : i ∈ reserved
      · rw [onReserve i hr,Finset.card_singleton]
        omega
      · simp [away i hs hr]
  have large := absoluteEndpointThreshold_source hn
  have hd := closed_star_846 (n := n) (by omega)
  have hs : special.card ≤ 7000000*n := by
    dsimp only [special]
    rw [Finset.card_map,Finset.card_univ]
    exact special_card_le (n := n) (by omega)
  have hr : reserved.card = 2*n*(Nat.sqrt n+1) := by simp [reserved]
  have cost := (trim_sum base special (846*(Nat.sqrt n+1)) (fun i => (hbase i).trans hd)).trans
    (Nat.mul_le_mul_right _ hs)
  have summed : (∑ i, (graph i).card) ≤ 5922000002*n*(Nat.sqrt n+1) := by
    apply (includeIsolatedDiagonals_bill (trim base special) reserved).2.trans
    calc
      _ ≤ (7000000*n)*(846*(Nat.sqrt n+1)) + reserved.card := Nat.add_le_add_right cost _
      _ = 5922000002*n*(Nat.sqrt n+1) := by rw [hr]; ring
  have big : (∑ i, (graph i).card) ≤ 6000000000*n*(Nat.sqrt n+1) :=
    summed.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  exact ⟨⟨graph,degree,big⟩,onOld,onReserve,away,summed⟩

end PhysicalGraph

end Reserve

section Election

variable {O U A L B R J N E H M : Type*}
  [Fintype O] [Fintype U] [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {n v h d p q Δ : ℕ}

/-- The full real and every plane-restricted complex test use the same
numerical registers and the chart readings of the same raw material field. -/
def EndpointSparseMaterial (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (b : Basis (Fin n) ℝ E) (inputs : RegisteredInputs L R U J ↪ N)
    (ord : Fin v ≃ RegisteredNames O A B J) (Δ : ℕ) (w : JointNumberSpace O U A L B R)
    (t : Fin p → ℝ) : Prop :=
  ∀ (c : atlas.centers) (x : E), x ∈ (extChartAt I (c : M)).target →
    let α := affineRestrictedElementaryReadings atlas f₀ b inputs (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,x)
    ∀ graph : SparseStarMenu n v 6000000000 Δ,
      realTwoComplexSixteen graph.val (realSparseMaterialColumns ord w α)

/-- The raw material window and extra conull requirements may depend on
the elected registers. Whole-form rank, relative basic rank, joint firsts,
inertia and the full sparse tests all use this one scalar tuple. -/
theorem elect_absoluteEndpoint_material {Deletion Sign Site : Type*} [Countable Deletion] [Countable Sign]
    (hn : absoluteEndpointThreshold ≤ n)
    (jointCells : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J) (o : Fin (selectedRegisterWidth n) ↪ U)
    (la : Fin (selectedRegisterWidth n) ↪ L) (ra : Fin (selectedRegisterWidth n) ↪ R)
    (degree : Δ ≤ 846*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (inputs : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R)) (hV : IsOpen V) (hne : V.Nonempty)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (sold : Sign → ℕ) (signNames : ∀ z, Fin (sold z) ↪ N) (active : Sign → Finset Site)
    (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n))
    (hc : ∀ z, Set.InjOn siteColor (↑(active z) : Set Site))
    (hi : ∀ z, verticalSlotCount n ≤ sold z + inertiaBatchSlots n + 13603*(n*ceilSqrt n))
    (hs : ∀ z a, a ∈ (active z).image name → a.card ≤ 2)
    {Ordinary : Type*} [Fintype Ordinary]
    (pos : Fin ((n-1).choose 2) ≃ FundedInventory.FullPositions n (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive Ordinary)
    (raw : Ordinary ↪ N) (hdis : Disjoint (range basic) (range raw))
    (erased : Deletion → Finset (Fin ((n-1).choose 2))) (he : ∀ z, (erased z).card ≤ 13603*n*(Nat.sqrt n+1))
    (extra : JointNumberSpace O U A L B R → (Fin p → ℝ) → Prop)
    (hextra : ∀ w ∈ V, smallNumericalRegisters (J := J) (10000*(Δ+1)) w →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), extra w t)
    (window : JointNumberSpace O U A L B R → Set (FiniteJetParameters atlas N))
    (opened : ∀ w ∈ V, IsOpen (window w)) (feasible : ∀ w ∈ V, (window w).Nonempty) :
    let atoms := fun z => releasedOrdinaryAtoms pos (erased z)
    let count := fun z => (atoms z).card
    let live := fun z => releasedAtomNames raw (atoms z)
    ∃ keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary, ∃ w ∈ V, smallNumericalRegisters (J := J) (10000*(Δ+1)) w ∧
      ∃ t, coords t ∈ window w ∧ extra w t ∧ EndpointSparseMaterial atlas coords f₀ b inputs ord Δ w t ∧
        EndpointIsolateReserve pos raw keep atlas coords f₀ b t ∧
        ReleasedBasicMaterial atlas coords f₀ b basic count live t ∧
        MaterialRankInertia I (affineGlobalField atlas f₀ (coords t)) joint basic color sold signNames active name := by
  intro atoms count live
  have hd : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have degree' : Δ ≤ 6000000000*(Nat.sqrt n+1) :=
    degree.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨keep⟩ := absoluteEndpoint_choose_isolates hn pos rfl
  have reserve : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), EndpointIsolateReserve pos raw keep atlas coords f₀ b t :=
    ae_absoluteEndpoint_prefixReserve hn pos raw keep atlas coords f₀ hf b
  obtain ⟨w,hw,hreg,hsparse⟩ := electCommonSparseSupportMenu 6000000000 (absoluteEndpointThreshold_sparse hn)
    jointCells idx ord o la ra Δ degree' atlas coords num f₀ hf b inputs V hV hne
  have rel := ae_absoluteEndpoint_releasedBasic hn atlas coords f₀ hf b basic count live
    (fun z => disjoint_releasedAtomNames basic raw (atoms z) hdis) (releasedOrdinaryAtoms_inventory rfl pos erased he)
  have sign := ae_realSliceRankInertia (absoluteEndpointThreshold_realSlice hn) atlas coords f₀ hf b hd
    joint basic color sold signNames active name siteColor hc hi hs
  obtain ⟨u,hu⟩ := feasible w hw
  have hop := (opened w hw).preimage coords.continuous
  have hnon : (coords ⁻¹' window w).Nonempty := ⟨coords.symm u,by simpa using hu⟩
  exact ⟨keep,w,hw,hreg,((frequently_ae_mem_iff.mpr (hop.measure_pos volume hnon).ne').and_eventually
    ((hextra w hw hreg).and (hsparse.and (reserve.and (rel.and sign))))).exists⟩

end Election

section Installed

variable {E H M N D S F Y : Type*} {p n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The measured installation inherits both estimates for every nonzero
pair of held stresses. The third output uses the physical basic rows of
the initially elected field, as in the moving-image projection. -/
theorem ReleasedBasicMaterial.installed_measured {Site Color : Type*} [Fintype Site]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (basic : Fin (n/20) ↪ N) (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedBasicMaterial A coords f₀ b₀ basic count names t) (x : M) (d : D)
    (L : MeasuringLayout Site Color N) (η : Site → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = fun i => affineGlobalField A f₀ (coords t) i y)
    (live : ∀ i, L.slot (names d i) = none)
    {b : Basis (Fin n) ℝ (StrongDual ℝ E)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare E} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows (X:=E) j C b B R)
    (rows : ∀ i, IsMeasuredSquare b B (mvfderiv I (fun y => Φ y (names d i)) x))
    (two : ∀ u v, LinearIndependent ℝ ![u,v] →
      finrank ℝ (coefficientDoubleKernel b B u v) ≤ 13603*ceilSqrt n) :
    InstalledGroupRankBounds a ∧
    ∀ (u v : B.ker), u ≠ 0 ∨ v ≠ 0 →
      let f := pencilStressReading b u.val
      let g := pencilStressReading b v.val
      let α := fun i => mvfderiv I (affineGlobalField A f₀ (coords t) (basic i)) x
      let T := Matrix.of fun i k => (⟨f (α i) (α k),g (α i) (α k)⟩ : ℂ)
      98*n/100 < (ordinaryComplexMatrix b f g).rank ∧
        9*finrank ℝ (Submodule.span ℝ (range α))/10 < T.rank := by
  have hraw (i : Fin (count d)) : IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (names d i)) x) := by
    have eqn : (fun y => Φ y (names d i)) = affineGlobalField A f₀ (coords t) (names d i) := by
      funext y
      exact L.solved_unassigned_row η _ (Φ y) ε y (solve y) (names d i) (live i)
    rw [← eqn]
    exact rows i
  refine ⟨a.groupBounds_of_released A coords f₀ hf b₀ count names t good.whole x d hraw two,?_⟩
  intro u v nz
  have inj (w : B.ker) (hw : w ≠ 0) : pencilStressReading b w.val ≠ 0 := by
    intro hz
    exact hw (Subtype.ext ((pencilStressReading_injective b) (hz.trans (map_zero _).symm)))
  exact good.ranks_at_source A coords f₀ hf b₀ basic count names t x d b _ _
    (fun i k => materialStress_symm u.val _ _) (fun i k => materialStress_symm v.val _ _)
    (nz.imp (inj u) (inj v)) (fun i => ⟨(hraw i).vanishes u,(hraw i).vanishes v⟩)

/-- Signed group families on the same installed physical pencil. The
ordinary batch used for the two inertia signs and the larger released
ordinary batch carry separate deletion indices. Their common raw field,
cutoff solution and installed coefficient operator are fixed throughout. -/
theorem absoluteEndpoint_signedGroups {Sign Site Meas Color G : Type*} [Countable Sign] [Fintype Meas] [Fintype G]
    (hn : absoluteEndpointThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (sold : Sign → ℕ) (signNames : ∀ z, Fin (sold z) ↪ N) (active : Sign → Finset Site)
    (siteNames : Site → Finset (Fin (2*(n/2))))
    (good : ReleasedBasicMaterial A coords f₀ b₀ basic count names t)
    (sign : MaterialRankInertia I (affineGlobalField A f₀ (coords t)) joint basic color sold signNames active siteNames)
    (x : M) (d : D) (z : Sign) (ref : M → EuclideanSpace ℝ (Fin (2*n-1)))
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref x))
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (C : S →L[ℝ] F)
    (b : Basis (Fin n) ℝ (StrongDual ℝ E))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] (normalSpace (I := I) ref x))
    (a : InstalledPencilRows (X:=E) j C b B R) (hC : Function.Surjective C) (w : C.ker) (hw : w ≠ 0)
    (L : MeasuringLayout Meas Color N) (η : Meas → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = fun i => affineGlobalField A f₀ (coords t) i y)
    (live : ∀ i, L.slot (names d i) = none)
    (rows : ∀ i, IsMeasuredSquare b B (mvfderiv I (fun y => Φ y (names d i)) x))
    (signedRows : ∀ i, IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (signNames z i)) x))
    (single : ∀ i, ({i} : Finset _) ∉ (active z).image siteNames →
      IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (joint i)) x))
    (pair : ∀ i k, i ≠ k → color i = color k → ({i,k} : Finset _) ∉ (active z).image siteNames →
      IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (joint i)) x +
        mvfderiv I (affineGlobalField A f₀ (coords t) (joint k)) x))
    (two : ∀ u v, LinearIndependent ℝ ![u,v] →
      finrank ℝ (coefficientDoubleKernel b B u v) ≤ 13603*ceilSqrt n)
    (entries : a.heldTensorEntries) (β : G → StrongDual ℝ E) (mask : G → ℝ) :
    InstalledSignedGroupFamily a hC w 1 β mask ∧ InstalledSignedGroupFamily a hC w (-1) β mask := by
  have dim : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b₀
  have bounds := a.groupBounds_of_measuredReleased A coords f₀ hf b₀ count names t good.whole x d
    L η Φ ε solve live rows two
  exact sign.signedGroupFamilies (absoluteEndpointThreshold_realSlice hn) dim x z ref href j C b B R a hC w hw
    signedRows single pair bounds entries β mask

end Installed


section Reference

open Convergence Convergence.Smoothing Installation Correction.Phase1 GlobalEmbedding.Offline Topology
open scoped NNReal

section FiniteEntrance

open Reference

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

/-- The protected height fixes a positive Gram lower bound before the atlas,
physical slope and first amplitude. A finite primitive correction in the
complementary coordinates gives the requested residual on the same closed embedding. -/
theorem absoluteEndpoint_finiteEmbeddingEntrance {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (R : E (criticalDim n) →L[ℝ] E (2*n+1)) (cb db κ : ℝ), 0 < cb ∧ 0 < db ∧ 0 < κ ∧
      ∀ {ι : Type v} [Fintype ι] (A : BufferedScalarAtlas ι n M) (μ h : ℝ), 0 < μ → 0 < h →
      ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
        IsClosedEmbedding F ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
        (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ,E n)) F x v v) ∧
        (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h) ∧
        Draft.heightMargins (R ∘ F) (fun x y ↦ (riemannianEDist 𝓘(ℝ,E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let k := 2*n+1
  let pad := criticalDim n - (k+k)
  have large := absoluteEndpointThreshold_source hn
  have room : k+k ≤ criticalDim n := by
    have hm := Nat.mul_le_mul_left n (show 9 ≤ n+1 by omega)
    dsimp [k,criticalDim]
    omega
  let J : E ((k+k)+pad) ≃ₗᵢ[ℝ] E (criticalDim n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show (k+k)+pad = criticalDim n by dsimp [pad]; omega))
  let L := J.toLinearIsometry.comp (graphLeft (k+k) pad)
  let R := (graphHeight k k).comp ((graphHorizontal (k+k) pad).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have read (z : E (k+k)) : R (L z) = graphHeight k k z := by
    change graphHeight k k (graphHorizontal (k+k) pad (J.symm (J (graphLeft (k+k) pad z)))) = _
    simp
  obtain ⟨b,hb,embed,imm⟩ := heightExists_of_compact (n := n) (M := M)
  obtain ⟨κ,hκ,lower⟩ := exists_uniform_immersion_gram_lower g b hb imm
  obtain ⟨cb,db,margins⟩ := exists_heightMargins_of_injective_immersion g b (hb.of_le (by simp)) embed.injective imm
  obtain ⟨δ,hδ,g₁,first,_⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t,ht,g₂,second,_⟩ := exists_reserved_height_metric g₁ b hb
  let P : M → E k := fun x ↦ t • b x
  have smoothP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E k) ∞ P :=
    ((t • ContinuousLinearMap.id ℝ (E k)).contMDiff (n := ∞)).comp hb
  have immP (x : M) : Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E k) P x) := by
    intro v w hvw
    change mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x v = mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x w at hvw
    rw [mvfderiv_const_scale b t hb x] at hvw
    exact imm x ((smul_right_inj ht.ne').mp hvw)
  have gramP (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      inducedMetric (I := 𝓘(ℝ,E n)) P x v v = t^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v v := by
    change inner ℝ (mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x v) (mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x v) =
      t^2 * inner ℝ (mvfderiv 𝓘(ℝ,E n) b x v) (mvfderiv 𝓘(ℝ,E n) b x v)
    rw [mvfderiv_const_scale b t hb x, smul_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  obtain ⟨ρ,C,hρ,_,correct⟩ := exists_fixed_metric_correction_scheme_of_dimension
    (show n+2 ≤ k by dsimp [k]; omega) g₂
  have close (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      |g₂.inner x v v - g₂.inner x v v| ≤ ρ * g₂.inner x v v := by
    rw [sub_self,abs_zero]
    apply mul_nonneg hρ.le
    by_cases hv : v = 0
    · simp [hv]
    · exact (g₂.pos x v hv).le
  refine ⟨R,δ*cb,δ*db,δ^2*κ,mul_pos hδ margins.1,mul_pos hδ margins.2.1,
    mul_pos (sq_pos_of_pos hδ) hκ,?_⟩
  intro ι _ A μ h hμ hh
  obtain ⟨B,hB,price⟩ := exists_initial_physical_metric_price A g
  let η := h / B^2
  have hη : 0 < η := div_pos hh (sq_pos_of_pos hB)
  obtain ⟨Q,hQ,hQi,_,error,_⟩ := correct g₂.inner ⟨fun x ↦ ⟨g₂.symm x⟩,g₂.contMDiff⟩ close
    P smoothP immP 1 zero_le_one (η*μ^2) (mul_pos hη (sq_pos_of_pos hμ))
  let G := referenceGraph Q b δ
  have smoothG := contMDiff_referenceGraph hQ hb δ
  have smoothF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L ∘ G) :=
    L.toContinuousLinearMap.contMDiff.comp smoothG
  have fullGram (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      inducedMetric (I := 𝓘(ℝ,E n)) (L ∘ G) x v v = inducedMetric (I := 𝓘(ℝ,E n)) Q x v v +
        δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v v := by
    rw [inducedMetric_linear_isometry L (smoothG.mdifferentiableAt (by simp))]
    exact inducedMetric_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) δ v v
  refine ⟨L ∘ G,smoothF,smoothF.continuous.isClosedEmbedding
    (L.injective.comp (injective_referenceGraph Q embed.injective hδ.ne')),?_,?_,?_,?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry L (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (hQi x) δ)
  · intro x v
    rw [fullGram,mul_assoc]
    have nonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ,E n)) Q x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ,E n) Q x v) (mvfderiv 𝓘(ℝ,E n) Q x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_left (lower x v) (sq_nonneg δ)).trans (le_add_of_nonneg_left nonneg)
  · apply price _ μ η h hη.le hh.le (le_of_eq (div_mul_cancel₀ _ (sq_pos_of_pos hB).ne'))
    intro x v
    have gramNonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ,E n)) b x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ,E n) b x v) (mvfderiv 𝓘(ℝ,E n) b x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have order : g₂.inner x v v ≤ g.inner x v v := by
      rw [second,first]
      linarith [mul_nonneg (sq_nonneg δ) gramNonneg,mul_nonneg (sq_nonneg t) gramNonneg]
    have err := (error x v).trans
      (mul_le_mul_of_nonneg_left order (mul_nonneg hη.le (sq_nonneg μ)))
    rw [one_pow,one_mul,gramP x v,second x v v,first x v v] at err
    change |(g.inner x v v - inducedMetric (I := 𝓘(ℝ,E n)) (L ∘ G) x v v) / μ^2| ≤ η*g.inner x v v
    rw [fullGram,abs_div,abs_of_pos (sq_pos_of_pos hμ)]
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    rw [abs_le] at err ⊢
    constructor <;> linarith only [err.1,err.2]
  · have same : R ∘ (L ∘ G) = graphHeight k k ∘ G := funext fun x ↦ read (G x)
    rw [same]
    exact (heightMargins_referenceGraph Q margins hδ).1

/-- Restrict the embedding entrance to the two measurements used by the
fixed-scale quartic endpoint. -/
theorem absoluteEndpoint_finiteEntrance {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (R : E (criticalDim n) →L[ℝ] E (2*n+1)) (cb db : ℝ), 0 < cb ∧ 0 < db ∧
      ∀ {ι : Type v} [Fintype ι] (A : BufferedScalarAtlas ι n M) (μ h : ℝ), 0 < μ → 0 < h →
      ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
        (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h) ∧
        Draft.heightMargins (R ∘ F) (fun x y ↦ (riemannianEDist 𝓘(ℝ,E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨R,cb,db,κ,hcb,hdb,hκ,select⟩ := absoluteEndpoint_finiteEmbeddingEntrance.{u,v} hn g
  refine ⟨R,cb,db,hcb,hdb,?_⟩
  intro ι _ A μ h hμ hh
  obtain ⟨F,hF,_,_,_,residual,height⟩ := select A μ h hμ hh
  exact ⟨F,hF,residual,height⟩

/-- The block prices and initial amplitude can be committed before the
entrance map. At every sufficiently small scale the actual packet solves
on that map produce the fixed-scale quartic series realizing the metric. -/
theorem absoluteEndpoint_fixedScale_of_packets {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {ι : Type v} [Fintype ι]
    (g : Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ reserve : ℝ, 0 < reserve ∧ ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
      QuarticBlockPrices B comparison velocity ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
      ∀ (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r), (∀ r, 0 ≤ β r) →
        (∀ r, 2*β r ≤ blockExponent r/4096) → ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
        let cap := finiteExitCap A B analytic ρ hρ
        let h := installedQuarticAmplitude A B analytic ρ hρ
        let seed := installedQuarticAmplitude_spec A B analytic positive ρ hρ
        ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
          ∀ upper : ℝ, 0 < upper → ∃ δ : ℝ, 0 < δ ∧ δ ≤ upper ∧ δ ≤ 1 ∧
            ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ δ → ∀ (c : ι → E n) (hs : (s : ℝ) ≤ 1),
              QuarticReturnAvailable A c s hs B.block g F ((s : ℝ)*μ) β cap ρ →
              FixedScaleQuarticResult A B.block g F c s hs μ β cap ρ h seed.1 seed.2.1 := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨R,cb,db,hcb,hdb,select⟩ := absoluteEndpoint_finiteEntrance.{u,v} hn g
  obtain ⟨price,_,fixed⟩ := exists_fixed_scale_quartic_endpoint g g A hA
  obtain ⟨reserve,hr,_,_,blocks⟩ := fixed R hcb hdb
  refine ⟨reserve,hr,?_⟩
  intro comparison velocity
  obtain ⟨B,prices,use⟩ := blocks comparison velocity
  refine ⟨B,prices,?_⟩
  intro ρ hρ within analytic β positive hβ₀ hβ μ hμ hμ₁ cap h seed
  obtain ⟨F,hF,zeroOrder,height⟩ := select A μ h hμ seed.1
  refine ⟨F,hF,?_⟩
  intro upper hupper
  obtain ⟨δ,hδ,hupper',hδ₁,enter⟩ := exists_radius_physicalBlockEntrance A B.block g F hF μ h
    hμ seed.1 seed.2.1 cap ρ seed.2.2 (B.block 0).grade le_rfl zeroOrder upper hupper
  refine ⟨δ,hδ,hupper',hδ₁,?_⟩
  intro s hsδ c hs packets
  exact use ρ hρ within analytic β positive hβ₀ hβ F hF c s hs μ hμ hμ₁ h seed.1 seed.2.1
    (enter s hsδ c hs).entrance.1 seed.2.2 packets height

/-- The protected initial embedding and every later displacement belong to
the same recorded run. Only the prices of the four actual returned weights
are requested on reachable prefixes; no component decomposition is recovered
from those prices. The initial Gram floor is fixed before every block fee. -/
theorem absoluteEndpoint_recordedEntrance {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {ι : Type v} [Fintype ι]
    (g : Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ reserve κ : ℝ, 0 < reserve ∧ 0 < κ ∧ ∀ K fee : ℕ → Fin 4 → ℝ≥0,
      ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
          (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
          ∀ (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r), (∀ r, 0 ≤ β r) →
            (∀ r, 2*β r ≤ blockExponent r/4096) → ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
            let cap := finiteExitCap A B analytic ρ hρ
            let h := installedQuarticAmplitude A B analytic ρ hρ
            let seed := installedQuarticAmplitude_spec A B analytic positive ρ hρ
            ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
              IsClosedEmbedding F ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
              (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ,E n)) F x v v) ∧
              ∀ upper : ℝ, 0 < upper → ∃ δ : ℝ, 0 < δ ∧ δ ≤ upper ∧ δ ≤ 1 ∧
                ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ δ → ∀ (c : ι → E n) (hs : (s : ℝ) ≤ 1),
                  ReachablePricedQuarticWeights A c s hs B.block g F ((s : ℝ)*μ) K fee β cap ρ
                    (PhysicalIterationState.first h seed.1 seed.2.1) →
                  RecordedWeightResult A c s hs B.block g F K fee β cap ρ μ h seed.1 seed.2.1 := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨R,cb,db,κ,hcb,hdb,hκ,select⟩ := absoluteEndpoint_finiteEmbeddingEntrance.{u,v} hn g
  obtain ⟨price,_,fixed⟩ := exists_fixed_priced_weight_endpoint g g A hA
  obtain ⟨reserve,hr,_,_,blocks⟩ := fixed R hcb hdb
  refine ⟨reserve,κ,hr,hκ,?_⟩
  intro K fee
  obtain ⟨B,prices,use⟩ := blocks K fee
  refine ⟨B,prices,?_⟩
  intro ρ hρ within analytic β positive hβ₀ hβ μ hμ hμ₁ cap h seed
  obtain ⟨F,hF,closed,immersed,gram,zeroOrder,height⟩ := select A μ h hμ seed.1
  refine ⟨F,hF,closed,immersed,gram,?_⟩
  intro upper hupper
  obtain ⟨δ,hδ,hupper',hδ₁,enter⟩ := exists_radius_physicalBlockEntrance A B.block g F hF μ h
    hμ seed.1 seed.2.1 cap ρ seed.2.2 (B.block 0).grade le_rfl zeroOrder upper hupper
  refine ⟨δ,hδ,hupper',hδ₁,?_⟩
  intro s hsδ c hs weights
  exact use ρ hρ within analytic β positive hβ₀ hβ F hF c s hs μ hμ hμ₁ h seed.1 seed.2.1
    (enter s hsδ c hs).entrance.1 seed.2.2 weights height

/-- Run the recorded continuation at the terminal width of an already
installed metric start. The finite installation witness and the initial
block entrance come from that start at the chosen chart centers. -/
theorem absoluteEndpoint_run_of_installed_start {n : ℕ} (h₇ : 7 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {ι : Type v} [Fintype ι]
    {g : Draft.Metric n M} {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {height₀ : M → E ((n-2)*(n-1)/2)} {cb db reserve ρ : ℝ} {K fee : ℕ → Fin 4 → ℝ≥0}
    (evaluator : WaveformPricedEvaluator A B g g (criticalHeightReadout n h₇) (cb/2) (db/2) reserve K fee)
    (hρ : 0 < ρ) (within : ρ ≤ reserve) (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    {F : M → E (criticalDim n)} {e : {s : ℝ // 0 < s}} {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (installed : Coefficients.FlagStarRows.SmallPaths.EmbeddedMetricStart (g:=g) (h₇:=h₇)
      (blocks:=B) (analytic:=analytic) (hα:=positive) (guard:=ρ) (hg:=hρ) height₀ cb db F e μ) :
    let h := installedQuarticAmplitude A B analytic ρ hρ
    let seed := installedQuarticAmplitude_spec A B analytic positive ρ hρ
    ∃ I : FiniteInstallationTo g height₀ (criticalHeightReadout n h₇) F (cb/2) (db/4),
      2 ≤ I.K ∧ ∀ c : ι → E n, ∃ narrow : (e : ℝ) ≤ 1,
        ReachablePricedQuarticWeights A c e narrow B.block g F ((e : ℝ)*μ) K fee β
          (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h seed.1 seed.2.1) →
        RecordedWeightResult A c e narrow B.block g F K fee β
          (finiteExitCap A B analytic ρ hρ) ρ μ h seed.1 seed.2.1 := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h seed
  obtain ⟨smooth, _, height, ⟨I, length⟩, atCenters⟩ := installed
  refine ⟨I, length, ?_⟩
  intro c
  obtain ⟨narrow, _, entrance, _⟩ := atCenters c
  exact ⟨narrow, fun weights ↦ evaluator ρ hρ within analytic β positive hβ₀ hβ F smooth c e narrow
    μ hμ hμ₁ h seed.1 seed.2.1 entrance height weights⟩


/-- On the same normalized map the feedback Hessian of order k is a position
derivative of order k+2. The original second and third rows handle k=0,1. -/
private theorem native_feedback_hessian_of_position {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {ι : Type v} [Fintype ι]
    (A : BufferedScalarAtlas ι n M) (c : ι → E n) (e : {r : ℝ // 0 < r})
    (F : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    {h ε : ℝ} (hunit : h ≤ 1) (hε : 0 ≤ ε) {N G : ℕ} (enough : N+1 ≤ G)
    (low : NativeReferenceSecondThird A c e (1/2) F)
    (positiveRows : ∀ i, ∀ y ∈ A.observationSet c e i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) e) y‖ ≤ 1/2) :
    FeedbackReferenceTables A c e F h ε N := by
  intro a w ha small hw hw1 i y hy j hj
  have unit : w*a^ε ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hw1).trans
    (Real.rpow_le_one ha.le (small.trans hunit) hε)
  have factor : (w*a^ε)^(j-1) ≤ 1 := pow_le_one₀ (mul_nonneg hw.le (Real.rpow_nonneg ha.le _)) unit
  constructor
  · intro htwo
    rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet A c e F smooth i y hy (j+1) (by omega)]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans (positiveRows i y hy j (by omega) (by omega))
  · change (w*a^ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ
        (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) e))) y‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    apply (mul_le_of_le_one_left (norm_nonneg _) factor).trans
    rcases lt_or_ge j 2 with smaller | _
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact (low i y hy).1
      · exact (low i y hy).2
    · exact positiveRows i y hy (j+1) (by omega) (by omega)

end FiniteEntrance

/-- Choose the dimension before the manifold, metric, finite atlas and
arbitrary sequence of later feedback orders. Both the critical readout
and the priced native derivatives here belong to the same raw reference. -/
theorem absoluteEndpoint_reference_orders :
    ∃ n₀ : ℕ, n₀ = absoluteEndpointThreshold ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n), EndpointDimensionData n ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
        (g : Reference.Draft.Metric n M),
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
        ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (raw : M → E (criticalDim n)),
          (∀ i z, |A.cutoff i z| ≤ 1) ∧ ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ raw ∧
          IsClosedEmbedding raw ∧ (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) raw x)) ∧
          (∀ x v, (1/4 : ℝ)*g.inner x v v ≤ g.inner x v v -
            GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ,E n)) raw x v v) ∧
          ∃ (h7 : 7 ≤ n) (cb db : ℝ), Reference.Draft.heightMargins (Reference.criticalHeightReadout n h7 ∘ raw)
            (fun x y ↦ (riemannianEDist 𝓘(ℝ,E n) x y).toReal) cb db ∧
          ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
            QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
              (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
              (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
            (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3+returns r)) ∧
            ∀ (c : I → E n) (s : {r : ℝ // 0 < r}) (initial : ℕ → ℝ), (∀ r, 0 < initial r) →
              ∀ (ρ : ℝ) (hρ : 0 < ρ), ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧
                analytic 0 = initial 0 ∧ (∀ r, analytic r ≤ initial r) ∧
                installedQuarticAmplitude A B analytic ρ hρ = installedQuarticAmplitude A B initial ρ hρ ∧
                EndpointReferenceTable A B c s raw analytic ρ hρ := by
  refine ⟨absoluteEndpointThreshold,rfl,?_⟩
  intro n hn
  have dimensions := absoluteEndpointDimensionData hn
  refine ⟨dimensions,?_⟩
  intro M _ _ _ _ _ g
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h7 : 7 ≤ n := by have h := dimensions.source; omega
  obtain ⟨raw,smooth,closed,injective,short,cb,db,height,_⟩ :=
    Reference.exists_strictly_short_critical_embedding h7 g
  obtain ⟨I,A,hA⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  refine ⟨I,A,raw,hA,smooth,closed,injective,short,h7,cb,db,height,?_⟩
  intro returns K fee
  obtain ⟨B,prices,observed⟩ := exists_feedback_quartic_blocks A returns K fee
  exact ⟨B,prices,observed,fun c s initial hinit ρ hρ =>
    exists_refined_endpoint_reference_tail A B c s raw smooth initial hinit ρ hρ⟩

end Reference

end CriticalEmbedding.Endpoint

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)

local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e ratios p t cost => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B spray q pulse => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode q) pulse

variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (q : Parameter) (u : M → Amb)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t => Tread B spray q t

variable {«D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η B spray q u}
variable (place : Placed)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Scale) (pulseWidth : Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤bCount,ProjectionDoor (n := n) (st j).F (st (j+1)).F)

local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table" => Th time

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))

variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)

variable {atlas place width pulseWidth terminalWidth doors rawSmooth core copies}
open scoped NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable
  {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ → ℝ} {hα : ∀ r, 0 < analytic r}
  {guard : ℝ} {hg : 0 < guard} {L₀ α₀ : ℝ} {κ : Type*} [DecidableEq κ]
  (hA : ∀ i y, |atlas.cutoff i y| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
  (K fee : ℕ → Fin 4 → ℝ≥0) (requestedJ : ℕ)
  (ticket : ObservedQuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
    ∀ r, CorrectionSourceObservation atlas (blocks.block r)
      (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r)))

local notation "NativeSelectedEndpointData" =>
  let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  let j := max 1 (max requestedJ (need+1))
  let G := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
  NativeInstalledEndpointData (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed)
    (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg G L₀ α₀

variable (data : NativeSelectedEndpointData)
  (hμ : 0 < αt) (hμ₁ : αt ≤ 1) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
  (within : guard ≤ ((exists_uniform_waveform_priced_evaluator g g atlas hA).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose)

include ticket data within hμ hμ₁

/-- The refinement and the four-field continuation refer to the same native
terminal map and the same first amplitude. The reserve precedes the choice
of installed blocks and the numerically preordered derivative depth. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_continuation :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ I : FiniteInstallationTo g (fun x ↦ s • height x) (criticalHeightReadout n h₇) Fout (cb/2) (db/4),
      2 ≤ I.K ∧ ∀ c : «ι» → Model, ∃ narrow : (terminalWidth : ℝ) ≤ 1,
        UniformFeedbackPricedContinuation atlas blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n))
          g Fout αt c terminalWidth narrow K fee analytic (fun r ↦ (sampling r).β) hα guard hg L₀ α₀ := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd
  let h := installedQuarticAmplitude atlas blocks analytic guard hg
  let spec := installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
  let depth := nativeGridFeedbackDepth n
  let F := Fout
  obtain ⟨smooth,_,margin,⟨install,length⟩,entrances⟩ := data.embedded_start hd
  refine ⟨install,length,?_⟩
  intro c
  obtain ⟨narrow,refinement⟩ := data.feedback.2 c
  refine ⟨narrow,?_⟩
  let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  let j := max 1 (max requestedJ (need+1))
  let G := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
  have extra : allQuarticOrders blocks depth 0+1 ≤ G := by
    change quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)+1 ≤ G
    rw [(ticket.1.prices 1).1]
    change need+1 ≤ G
    have hj : need+1 ≤ j := (le_max_right requestedJ (need+1)).trans (le_max_right 1 _)
    exact (hj.trans (Nat.le_succ j)).trans (le_max_left _ _)
  have hessian : FeedbackReferenceTables atlas c terminalWidth F h (blocks.block 0).ε
      (allQuarticOrders blocks depth 0) :=
    Endpoint.native_feedback_hessian_of_position atlas c terminalWidth F smooth spec.2.1.le
      (blocks.block 0).ε_pos.le extra (data.firstTable c).1 (data.feedback.1 c)
  have prepared : FeedbackPricedSourcePreparation atlas blocks (allQuarticOrders blocks depth) g F αt
      c terminalWidth narrow K fee analytic (fun r ↦ (sampling r).β) hα guard hg L₀ α₀ := by
    obtain ⟨budget,under,atZero,same,reference,order⟩ :=
      refinement.at_quartic_order ((Nat.le_succ _).trans extra)
    have reader : EndpointCorrectionOrderReader atlas blocks (allQuarticOrders blocks depth)
        c terminalWidth narrow g F αt L₀ α₀ h budget guard hg := order
    obtain ⟨rowPrice,nonneg,measured⟩ := exists_measured_installed_reference_rows atlas blocks.block
      c terminalWidth F smooth spec.1.le spec.2.1.le
    refine ⟨budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,?_⟩
    intro weights
    obtain ⟨_,_,entered,_⟩ := entrances c
    have entered' : BlockEntrance (PhysicalIterationStandard atlas c terminalWidth narrow blocks.block g F
        ((terminalWidth : ℝ)*αt)) PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c terminalWidth)
        0 (finiteExitCap atlas blocks budget guard hg) guard 0 (PhysicalIterationState.first h spec.1 spec.2.1) := by
      refine ⟨entered.1,entered.2.1,entered.2.2.1,?_,entered.2.2.2.2⟩
      rw [finiteExitCap_congr_at atlas blocks budget analytic guard hg 0 atZero]
      exact entered.2.2.2.1
    have use := ((exists_uniform_waveform_priced_evaluator g g atlas hA).choose_spec.2
      (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose_spec.2.2.2
      K fee blocks ticket.1.prices (fun r c' e he i y hy ↦
        (ticket.2 r c' e he i y hy).lower_grade (by unfold quarticFeedbackOrder; omega))
    have recorded := use guard hg within budget (fun r ↦ (sampling r).β) (fun r ↦ (under r).1)
      (fun r ↦ (sampling r).beta_pos.le) (fun r ↦ (sampling r).fine_width) F smooth c terminalWidth narrow
      αt hμ hμ₁ h spec.1 spec.2.1 entered' margin weights
    obtain ⟨H,W,prices,moves,witness⟩ := RecordedWeightResult.packetSeries atlas c terminalWidth narrow
      blocks.block g F recorded
    refine ⟨H,W,?_,moves,witness⟩
    intro r
    exact ⟨reader.on_run (β:=fun r ↦ (sampling r).β) (hp:=spec.1) (hsmall:=spec.2.1) H r,
      reference.full_on_weight_run (hs:=narrow) (g:=g) (σ:=(terminalWidth : ℝ)*αt)
        (β:=fun r ↦ (sampling r).β) (hp:=spec.1) (hsmall:=spec.2.1) measured H r,prices r⟩
  exact uniformFeedbackPricedContinuation_of_preparation prepared hessian

local notation "NativePricedExitAt" saved:arg slopePos:arg slopeBound:arg outcome:arg =>
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    let h := installedQuarticAmplitude atlas blocks analytic guard hg
    let spec := installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
    let depth := nativeGridFeedbackDepth n
    let F := Fout
    ∃ I : FiniteInstallationTo g (fun x ↦ s • height x) (criticalHeightReadout n h₇) F (cb/2) (db/4),
      2 ≤ I.K ∧ ∀ c : «ι» → Model, ∃ narrow : (terminalWidth : ℝ) ≤ 1,
      ∃ (budget : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < budget r ∧ budget r ≤ analytic r) ∧
        budget 0 = analytic 0 ∧ installedQuarticAmplitude atlas blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
        EndpointReferenceTable atlas blocks c terminalWidth F budget guard hg ∧
        InstalledReferenceRows atlas blocks.block c terminalWidth F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
        EndpointCorrectionOrderReader atlas blocks (allQuarticOrders blocks depth) c terminalWidth narrow
          g F αt L₀ α₀ h budget guard hg ∧
        FeedbackReferenceTables atlas c terminalWidth F h (blocks.block 0).ε (allQuarticOrders blocks depth 0) ∧
        outcome
          (ReachedPaidFeedbackStages (κ:=κ) atlas blocks depth g F (saved).installedHeight.1 αt slopePos slopeBound
          c terminalWidth narrow K fee budget sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)
          (ReachedFeedbackComponents (κ:=κ) atlas blocks depth g F (saved).installedHeight.1 αt slopePos slopeBound
          c terminalWidth narrow K fee budget sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)
          (UniformFeedbackPhysicalSeries atlas blocks (allQuarticOrders blocks depth) g F αt c terminalWidth narrow
            K fee budget (fun r ↦ (sampling r).β) guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)

/-- The component and paid-stage producers may be evaluated at the very same
displayed budget, measured reference and original first amplitude. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_components :
    NativePricedExitAt data hμ hμ₁ (fun P C R : Prop ↦ (P → R) ∧ (C → R)) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd h spec depth F
  obtain ⟨I,length,ready⟩ := Endpoint.absoluteEndpoint_native_priced_continuation
    (K:=K) (fee:=fee) (data:=data) (ticket:=ticket) (requestedJ:=requestedJ) (hA:=hA)
    (hcb:=hcb) (hdb:=hdb) (within:=within) (hμ:=hμ) (hμ₁:=hμ₁) (sampling:=sampling) hd
  refine ⟨I,length,?_⟩
  intro c
  obtain ⟨narrow,installed⟩ := ready c
  obtain ⟨budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,hessian,run⟩ := installed
  refine ⟨narrow,budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,?_,?_,?_⟩
  · rw [← same]
    exact hessian
  · intro stages
    exact run (finiteFeedbackPricedQuarticProvider_of_paid_stages (κ:=κ) (sampling:=sampling) stages)
  · intro components
    exact run (finiteFeedbackPricedQuarticProvider_of_components (κ:=κ) (sampling:=sampling) components)

/-- Execute the paid stages on the tail exposed by the native installation. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_paid_stages :
    NativePricedExitAt data hμ hμ₁ (fun P _ R : Prop ↦ P → R) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd h spec depth F
  obtain ⟨I,length,ready⟩ := Endpoint.absoluteEndpoint_native_components (κ:=κ)
    (K:=K) (fee:=fee) (data:=data) (ticket:=ticket) (requestedJ:=requestedJ) (hA:=hA)
    (hcb:=hcb) (hdb:=hdb) (within:=within) (hμ:=hμ) (hμ₁:=hμ₁) (sampling:=sampling) hd
  refine ⟨I,length,?_⟩
  intro c
  obtain ⟨narrow,budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,hessian,run,_⟩ := ready c
  exact ⟨narrow,budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,hessian,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_continuation
#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_components
#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_paid_stages

omit data hμ hμ₁

/-- The final receipt of the grouped history is
`(native_installed_stage_data … ∧ spent) ∧ NativeInstalledEndpointData …`.
Read the slope bounds and the height of the same terminal map from that receipt.
The chart index is allowed to be the grouped atlas's own `Tg.ids`. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_selected_components
    {spent : Prop}
    (selected :
      (((terminalWidth : ℝ) ≤ 1 ∧ 0 < αt ∧ αt ≤ 1 ∧
          ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout ∧
          ∀ i, ∀ z ∈ tsupport (atlas.cutoff i), ‖chartHistoryTensor g αt Fout (atlas.chart i) z‖ ≤
            installedQuarticAmplitude atlas blocks analytic guard hg) ∧ spent) ∧ NativeSelectedEndpointData) :
    NativePricedExitAt (selected.2) (selected.1.1.2.1) (selected.1.1.2.2.1)
      (fun P C R : Prop ↦ (P → R) ∧ (C → R)) :=
  Endpoint.absoluteEndpoint_native_components (κ:=κ) (K:=K) (fee:=fee) (data:=selected.2)
    (ticket:=ticket) (requestedJ:=requestedJ) (hA:=hA) (hcb:=hcb) (hdb:=hdb) (within:=within)
    (hμ:=selected.1.1.2.1) (hμ₁:=selected.1.1.2.2.1) (sampling:=sampling)

omit ticket within

/-- Specialize the guard continuation of the grouped native history before
it elects blocks or allowances. Its remaining installation program is
returned for precisely these blocks, allowance and guard. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_guard
    (radius : ℝ) (hradius : 0 < radius)
    {remaining : (guard : ℝ) → 0 < guard → PhysicalTransferBlocks atlas → (mc : ℝ) → 0 < mc → Prop}
    (atGuard : ∀ guard : ℝ, ∀ hg : 0 < guard, guard ≤ radius →
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ blocks : PhysicalTransferBlocks atlas,
        (ObservedQuarticBlockPrices blocks comparison velocity ∧ ∀ r,
          CorrectionSourceObservation atlas (blocks.block r)
            (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
        ∃ mc : ℝ, ∃ mcPos : 0 < mc, WeightMetricAllowance g atlas mc ∧ remaining guard hg blocks mc mcPos) :
    let reserve := (exists_uniform_waveform_priced_evaluator g g atlas hA).choose_spec.2
      (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)
    let guard := min radius reserve.choose
    let hg := lt_min hradius reserve.choose_spec.1
    guard ≤ reserve.choose ∧ ∃ blocks : PhysicalTransferBlocks atlas,
      (ObservedQuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)) ∧ ∀ r,
          CorrectionSourceObservation atlas (blocks.block r)
            (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      ∃ mc : ℝ, ∃ mcPos : 0 < mc, WeightMetricAllowance g atlas mc ∧ remaining guard hg blocks mc mcPos := by
  intro reserve guard hg
  exact ⟨min_le_right _ _, atGuard guard hg (min_le_left _ _) _ _⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_selected_components
#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_guard

section GroupedInstallation

open SignedPencils SignedPencils.P03 SignedPencils.P04 Correction.IntegerCarriers
open GlobalEmbedding.Upgrade GlobalEmbedding.NormalPolar SignedPencilScratch
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "Rnormal" => Fin ((2*n-1)-n)

/-- The native blocks, concrete terminal installation and reached component
consumer bought by the four prices on an already elected atlas and guard. -/
def _root_.CriticalEmbedding.Endpoint.NativePricedComponentRun
    {idx : Type*} [Fintype idx] (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (chord gap L₀ α₀ guard : ℝ) (hg : 0 < guard)
    (labels : Type*) [DecidableEq labels] (velocity errorFee : ℕ → Fin 4 → ℝ≥0)
    (sampling : (r : ℕ) → PhysicalFeedbackParameters n r) : Prop :=
  ∃ blocks : PhysicalTransferBlocks ag,
      (ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice
        (Convergence.Checks.outputGrade (blockExponent (r+1))) (velocity r) (errorFee r)) (fun r ↦ quarticBlockVelocityPrice (velocity r)) ∧
        ∀ r, CorrectionSourceObservation ag (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
    ∃ (mc : ℝ) (mcPos : 0 < mc), WeightMetricAllowance g ag mc ∧ ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
      let analytic := weightInitialAllowance request mc
      let h := installedQuarticAmplitude ag blocks analytic guard hg
      let spec := installedQuarticAmplitude_spec ag blocks analytic (weightInitialAllowance_pos req mcPos) guard hg
      let depth := nativeGridFeedbackDepth n
      ∃ (F : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
        (e : Scale) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
        (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) F (chord/2) (gap/4)),
        2 ≤ I.K ∧ ∀ c : idx → Model, ∃ narrow : (e:ℝ) ≤ 1, ∃ (budget : ℕ → ℝ) (rowPrice : ℝ),
          (∀ r, 0 < budget r ∧ budget r ≤ analytic r) ∧ budget 0 = analytic 0 ∧
          installedQuarticAmplitude ag blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
          EndpointReferenceTable ag blocks c e F budget guard hg ∧
          InstalledReferenceRows ag blocks.block c e F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
          EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c e narrow g F μ L₀ α₀ h budget guard hg ∧
          FeedbackReferenceTables ag c e F h (blocks.block 0).ε (allQuarticOrders blocks depth 0) ∧
          (ReachedFeedbackComponents (κ:=labels) ag blocks depth g F smooth μ hμ hμ₁ c e narrow velocity errorFee budget
            sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice →
            UniformFeedbackPhysicalSeries ag blocks (allQuarticOrders blocks depth) g F μ c e narrow velocity errorFee budget
              (fun r ↦ (sampling r).β) guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)

local notation "GroupedNativeComponentExitBy" inventory:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg buy:arg =>
    ∃ (Tg : NativeCompactMarkAtlas (inventory).atlas n lowerₚ upperₚ)
      (ag : BufferedScalarAtlas Tg.ids n M) (unitCut : ∀ i y, |ag.cutoff i y| ≤ 1),
    ∃ (L₀ α₀ guard : ℝ) (hg : 0 < guard), 0 < L₀ ∧ 0 < α₀ ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
        (criticalHeightReadout n dimBound) (half_pos (bounds).1) (half_pos (bounds).2.1)).choose ∧
    buy (fun (K fee : ℕ → Fin 4 → ℝ≥0) ↦ Endpoint.NativePricedComponentRun ag g dimBound protectedHeight
      chord gap L₀ α₀ guard hg κ K fee sampling)

local notation "GroupedNativeComponentExitAt" inventory:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg =>
  GroupedNativeComponentExitBy inventory dimBound protectedHeight chord gap bounds
    (fun (run : (ℕ → Fin 4 → ℝ≥0) → (ℕ → Fin 4 → ℝ≥0) → Prop) ↦ run K fee)

local notation "GroupedNativeAllPrices" inventory:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg =>
  GroupedNativeComponentExitBy inventory dimBound protectedHeight chord gap bounds
    (fun (run : (ℕ → Fin 4 → ℝ≥0) → (ℕ → Fin 4 → ℝ≥0) → Prop) ↦ ∀ K fee, run K fee)

local notation "GroupedNativeComponentExit" inventory:arg bounds:arg =>
  GroupedNativeComponentExitAt inventory h₇ (fun x ↦ s • height x) cb db bounds

private theorem specialize_grouped_native_prices
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db)
    (late : GroupedNativeAllPrices «D» h₇ (fun x ↦ s • height x) cb db margins) :
    GroupedNativeComponentExit «D» margins := by
  obtain ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,buy⟩ := late
  exact ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,buy K fee⟩

include rawSmooth hh requestedJ in
/-- The grouped sectors supply their own unit cutoff and physical readers.
At a common reserve the grouped installation elects the priced blocks, then
realizes every requested allowance on a single terminal map. Its four
component weights enter the series at the displayed measured budget. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_prices
    (b : Module.Basis (Fin n) ℝ Model)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (rankWindow : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x=1})
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | χ i x=1} ∧ tsupport (χ i) ⊆ interior {x | ds i x=1})
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ upper : ℝ, 0 < upper ∧ ∀ ε ∈ Ioc 0 upper,
      WholePaymentFirsts «D» z m raw sf d ds C code ψ ε (solvedScalarFamily (nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) →
      SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε →
      GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields →
      BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm →
    GroupedNativeAllPrices «D» h₇ (fun x ↦ s • height x) cb db margins := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨upper,scoreFloor,posUpper,_,atMaterial⟩ :=
    Installation.GroupedTerminalMarkAtlas.exists_grouped_registered_window_with_physical_readers
      (Reg:=Register n) (Lab:=Fin (4*n)) (Donor:=Fin bCount) (Copy:=Fin 2)
      (S:=StressCoordinateModel n) (F:=CriticalEmbedding.E (criticalDim n))
      (q₁:=n) (m₁:=n) (s₁:=n) (v₁:=n) (d₁:=n) (p₁:=n)
      (D:=«D») (raw:=raw) (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (δ:=δ) (C:=C) (code:=code) (lo:=lowerₚ) (hi:=upperₚ) (f:=f) (hr:=rawSmooth)
      (bandOrdered:=orderₚ) (hlarge:=hlarge) (hN:=by change 2*n-1=n+(n-1); omega)
      (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
      (metric:=g) (hw:=rankWindow) (hf:=refSmooth) (hinj:=refImm)
  refine ⟨upper,posUpper,?_⟩
  intro ε hε firsts solved debits program
  obtain ⟨_,baseRows,centG,groups,Tg,H₀,_,_,anchors,_,terms,ag,pad,frame,unitCut,frameSmooth,geom,sectors,_⟩ :=
    atMaterial ε hε
  let names := (Fintype.equivFin (Fin bCount ⊕ (Unit ⊕ Rnormal))).symm
  let preordered := max requestedJ (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
  have installed := native_grouped_cell_book_and_funded_history_with_entrance
    (GReg:=Register n) (GLab:=Fin (4*n)) (GDon:=Fin bCount) (GCopy:=Fin 2)
    (GS:=StressCoordinateModel n) (GF:=CriticalEmbedding.E (criticalDim n))
    (q₁:=n) (m₁:=n) (s₁:=n) (v₁:=n) (d₁:=n) (p₁:=n)
    (names:=names) (refSmooth:=refSmooth) (refImm:=refImm) (Tg:=Tg) (ag:=ag)
    (jg:=(NativeStress.coordinateEquiv b).toLinearEquiv.symm)
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (hlarge:=hlarge) (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
    (H₀:=H₀) (primal:=fun _ ↦ b) (terms:=terms (fun _ ↦ b)) (baseRows:=baseRows) (centG:=centG) (anchors:=anchors)
    (chartDesc:=fun i ↦ (geom i).1)
    (sectors:=fun i x hx v ↦ by
      obtain ⟨j,hj,chart,_,_,inside⟩ := sectors i x hx v
      exact ⟨j,hj,chart,inside⟩)
    (ord:=fun _ ↦ names) (frame:=fun i ↦ frame i.val.1) (frameOn:=fun i ↦ frameSmooth i.val.1)
    (padM:=pad) (compactPad:=fun i ↦ (geom i).2.1) (inChartPad:=fun i ↦ (geom i).2.2.2.1)
    (seenPad:=fun i z hz ↦ interior_subset ((geom i).2.2.1 (Or.inl hz)))
    (requestedJ:=preordered) (gain:=1) (gainTol:=1) (hGain:=zero_lt_one) (unitCut:=unitCut)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd) (outer:=outer)
    (layer:=layer) (firsts:=firsts) (hn:=hn) (hz:=hz) (solved:=solved) (debits:=debits) (program:=program)
  obtain ⟨_,_,_,_,Lbook,aBook,rBase,_,haBook,hrBase,hrOne,lowBook,_,elect⟩ := installed
  obtain ⟨ep,V,B₁,_,_,_,_,_,sp,Bg,O,_,_,_,_,_,_,hΩ,equiv,_,r₀,_,pick⟩ := elect
  obtain ⟨q₀,_,p,_,_,_,_,_,nom,regOpen,ontoNom,_,_,_,_,_,_,_,_,_,atOrder⟩ :=
    pick (fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial)) Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨r₁,κ₁,cap₁,_,_,_,_,ids,patch,baseAt,subsetAt,_,_,bought,atCell⟩ := atOrder preordered
  obtain ⟨L₀,α₀,radius,hL₀,hα₀,hradius,_,_,atGuard⟩ := atCell
  let reserve := (exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos margins.1) (half_pos margins.2.1)
  let guard := min radius reserve.choose
  have hg : 0 < guard := lt_min hradius reserve.choose_spec.1
  refine ⟨Tg,ag,unitCut,L₀,α₀,guard,hg,hL₀,hα₀,min_le_right _ _,?_⟩
  intro K fee
  obtain ⟨within,blocks,ticket,mc,mcPos,metric,atRequest⟩ :=
    Endpoint.absoluteEndpoint_native_priced_guard (K:=K) (fee:=fee) (g:=g) (h₇:=h₇)
      (hA:=unitCut) (hcb:=margins.1) (hdb:=margins.2.1) radius hradius atGuard
  refine ⟨blocks,ticket,mc,mcPos,metric,?_⟩
  intro request req analytic h spec depth
  obtain ⟨UG,RG,charge,posCharge,minimum,_,atStrength⟩ := atRequest request req
  obtain ⟨ax,_,initialPrice,_,B₀,low,hl,stages,_,col,_,fund,_,hist,fees,bill,_,τ,_,_,t,_,maxA,maxPos,price,_,atAmplitude⟩ :=
    atStrength minimum le_rfl
  let A := maxA/2
  obtain ⟨η,_,u,pl,sg,atCeiling⟩ := atAmplitude A ⟨half_pos maxPos,half_lt_self maxPos⟩
  obtain ⟨base,_,_,_,widths,pulse,e,_,_,_,_,doors,oldCap,_,starts,selected⟩ := atCeiling 1 zero_lt_one
  obtain ⟨I,length,ready⟩ := Endpoint.absoluteEndpoint_native_selected_components (κ:=κ)
    (place:=pl) (seed:=seed) (spray:=sp) (q:=p) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (u:=u) (A:=A) (η:=η) (price:=price) (strength:=minimum) (ratios:=fun k ↦ prefixRatio t k.castSucc)
    (rp:=prefixRatio t (Fin.last bCount)) (rt:=totalRatio τ t)
    (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
    (atlas:=ag) (blocks:=blocks) (analytic:=analytic) (hα:=weightInitialAllowance_pos req mcPos)
    (guard:=guard) (hg:=hg) (L₀:=L₀) (α₀:=α₀)
    (K:=K) (fee:=fee) (requestedJ:=requestedJ) (hA:=unitCut) (hcb:=margins.1) (hdb:=margins.2.1)
    (sampling:=sampling) (ticket:=ticket) (within:=within) selected hdist
  refine ⟨_,selected.2.installedHeight.1,e,_,selected.1.1.2.1,selected.1.1.2.2.1,I,length,?_⟩
  intro c
  obtain ⟨narrow,budget,rowPrice,under,zero,same,nonneg,reference,measured,reader,hessian,_,run⟩ := ready c
  exact ⟨narrow,budget,rowPrice,under,zero,same,nonneg,reference,measured,reader,hessian,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_prices

include rawSmooth hh requestedJ in
/-- Specialize the tariffs of the actual grouped atlas to the supplied four-slot prices. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_components
    (b : Module.Basis (Fin n) ℝ Model)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (rankWindow : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x=1})
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | χ i x=1} ∧ tsupport (χ i) ⊆ interior {x | ds i x=1})
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ upper : ℝ, 0 < upper ∧ ∀ ε ∈ Ioc 0 upper,
      WholePaymentFirsts «D» z m raw sf d ds C code ψ ε (solvedScalarFamily (nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) →
      SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε →
      GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields →
      BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm →
    GroupedNativeComponentExit «D» margins := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨upper,positive,atMaterial⟩ := Endpoint.absoluteEndpoint_grouped_native_atlas_prices (κ:=κ)
    (requestedJ:=requestedJ) (sampling:=sampling) (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (g₀:=g₀) (g:=g) (lim:=lim) (weak:=weak) (fields:=fields)
    b hlarge sw choices K₀ O₀ dw sites rankWindow refSmooth refImm regular ranged hsf hds hd outer layer hn hz margins hdist
  refine ⟨upper,positive,?_⟩
  intro ε hε firsts solved debits program
  exact specialize_grouped_native_prices (K:=K) (fee:=fee) (κ:=κ) (sampling:=sampling) margins
    (atMaterial ε hε firsts solved debits program)

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_components

include hh requestedJ in
/-- The same integer candidate supplies the rank window and the copy-first
payment. Elect its pulse only after the grouped readers announce their upper
bound, and pass the resulting program and debit prices to that installation. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_prices
    (hlarge : exactNativeGroupThreshold ≤ n) (b : Module.Basis (Fin n) ℝ Model)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim refImm)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    GroupedNativeAllPrices «D» h₇ (fun x ↦ s • height x) cb db margins := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  have smoothRaw (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let baseCoords : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ ↦ 1),initialMasterChoices n)
  obtain ⟨ρ,_,sf,_,θ,hθ,sw,_,prog,tubes,_,core,outerSet,d,ds,dw,sites,copies,χ,inner,layer,_,
    code,_,_,pick⟩ := fiber
  obtain ⟨z,m,_,candidate,main,_,_,coupled,_,_⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have window := NativeMainlineWindow.basic «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ 1 C code main
  obtain ⟨upper,positive,install⟩ := Endpoint.absoluteEndpoint_grouped_native_atlas_prices (κ:=κ)
    (requestedJ:=requestedJ) (sampling:=sampling)
    (seed:=seed) (hh:=hh) (rawSmooth:=smoothRaw) (core:=core) (copies:=copies)
    (g₀:=g₀) (g:=g) (lim:=lim) (weak:=weak) (fields:=fields)
    (b:=b) (hlarge:=hlarge) (sw:=sw) (choices:=baseCoords) (K₀:=core) (O₀:=outerSet) (dw:=dw)
    (sites:=sites) (rankWindow:=window) (refSmooth:=refSmooth) (refImm:=refImm)
    (regular:=fun i ↦ (inner i).1) (ranged:=fun i ↦ (inner i).2) (hsf:=prog.switch_smooth)
    (hds:=sites.layout.selector_smooth) (hd:=sites.layout.donor_smooth) (outer:=sites.layout.selector_plateau)
    (layer:=layer) (hn:=hn) (hz:=hz) (margins:=margins) hdist
  have buy := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
    baseCoords dw lowerₚ upperₚ 1 sites tubes (library.1 θ hθ) code C candidate copies coupled
  obtain ⟨ε,hε,⟨solved,_,program,debits⟩,firsts⟩ := buy upper positive
  exact install ε ⟨hε.1,hε.2.le⟩ firsts solved debits program

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_prices

include hh requestedJ in
/-- Specialize the tariffs of the actual grouped atlas to the supplied four-slot prices. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_components
    (hlarge : exactNativeGroupThreshold ≤ n) (b : Module.Basis (Fin n) ℝ Model)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim refImm)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    GroupedNativeComponentExit «D» margins := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  apply specialize_grouped_native_prices (K:=K) (fee:=fee) (κ:=κ) (sampling:=sampling) margins
  exact Endpoint.absoluteEndpoint_buffered_fiber_atlas_prices (κ:=κ) (sampling:=sampling) (requestedJ:=requestedJ)
    (hh:=hh) (seed:=seed) (C:=C) (g:=g) (g₀:=g₀) (weight:=weight) (weak:=weak) (fields:=fields)
    hlarge b refSmooth refImm r Nmin f₀ hf₀ t old bank library w region fiber margins hdist

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_components

include requestedJ in
/-- On the original metric, the horizontal immersion gives the exact C¹
realization of the reserved metric. The resulting smooth approximation
supplies the material and its full-measure code region for the grouped run. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_prices
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (horizontal : Reference.Draft.horizontalStart n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos),
      GroupedNativeAllPrices inventory h7 (fun x ↦ scale • heightMap x) chord gap bounds := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hlarge : exactNativeGroupThreshold ≤ n := (le_max_left _ _).trans dimension
  have hg : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hg))
  obtain ⟨b₀,smoothHeight,_,scale,posScale,reserved,chord,gap,_,_,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg g (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let heightMap := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ heightMap :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ := Reference.exists_c1_reference_of_horizontalStart (by omega) reserved horizontal
  obtain ⟨P,a,_,_,smooth,imm,_,_,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,r,_,hpos,inventory,_,C,_,_,old,_,bank,_,library,w,t,_,_,atRegion⟩ := material
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  refine ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,?_⟩
  exact Endpoint.absoluteEndpoint_buffered_fiber_atlas_prices (κ:=κ)
    (sampling:=sampling) (requestedJ:=requestedJ) («D»:=inventory)
    (seed:=seed) (C:=C) (weight:=weight) (weak:=weak) (fields:=fields) (g:=g) (g₀:=reserved)
    (h₇:=h7) (height:=heightMap) (s:=scale) (dist:=distance) (cb:=chord) (db:=gap) (lim:=lim) (hh:=hh)
    (hlarge:=hlarge) (b:=_) (refSmooth:=smooth) (refImm:=imm) (r:=r) (Nmin:=fun _ ↦ 0)
    (f₀:=fun _ _ ↦ 0) (hf₀:=fun _ ↦ contMDiff_const) (t:=t) (old:=old) (bank:=bank)
    (library:=library) (w:=w) (region:=univ) (fiber:=atRegion univ room) (margins:=bounds) rfl

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_prices

include requestedJ in
/-- Specialize the tariffs of the actual grouped atlas to the supplied four-slot prices. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_components
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (horizontal : Reference.Draft.horizontalStart n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos),
      GroupedNativeComponentExitAt inventory h7 (fun x ↦ scale • heightMap x) chord gap bounds := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,late⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_prices (κ:=κ) (g:=g) (sampling:=sampling)
      (requestedJ:=requestedJ) dimension horizontal
  refine ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,?_⟩
  exact specialize_grouped_native_prices (K:=K) (fee:=fee) (κ:=κ) (sampling:=sampling)
    («D»:=inventory) (h₇:=h7) (height:=heightMap) (s:=scale) bounds late

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_components

end GroupedInstallation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths


