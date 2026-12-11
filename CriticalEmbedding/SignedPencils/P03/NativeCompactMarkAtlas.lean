import CriticalEmbedding.SignedPencils.P03.NativeHeldChartCoordinates
import CriticalEmbedding.SignedPencils.P03.NativeMovingTerminalRows
import Mathlib.Topology.Order.ProjIcc

/-!
# Finite compact chart cores for all original material marks

Use the closed interval of angle representatives and the original
closed pulse interval. A finite family of compact sets in the actual
material coordinate spaces covers every paid mark, including both
pulse endpoints and the cut in the angular coordinates. Each core
stays on its original plateau and inside the original local frame chart.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped Classical ContDiff Topology AtlasParameterInstances TensorProduct

abbrev NativeClosedAngleMark (n : ℕ) (M : Type*) (lo hi : ℝ) :=
  M × ((Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi)

variable {n : ℕ} {lo hi : ℝ} {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

local notation "Lifts" => NativeClosedAngleMark n M lo hi
local notation "Paid" => PaidMark n M lo hi
local notation "Coords" => HeldChartMark E (n/20)

def nativeClosedAngleMark_toPaid (a : Lifts) : Paid :=
  (a.1,(fun j => ((a.2.1 j : ℝ) : Real.Angle)),a.2.2)

theorem nativeClosedAngleMark_onto :
    Function.Surjective (nativeClosedAngleMark_toPaid (n := n) (M := M) (lo := lo) (hi := hi)) := by
  rintro ⟨x,θ,s⟩
  let v (j : Fin (n/20)) : Icc (-Real.pi) Real.pi :=
    ⟨(θ j).toReal,(θ j).neg_pi_lt_toReal.le,(θ j).toReal_le_pi⟩
  refine ⟨(x,v,s),?_⟩
  have hv : (fun j => ((v j : ℝ) : Real.Angle))=θ := funext fun j => Real.Angle.coe_toReal (θ j)
  change (x,(fun j => ((v j : ℝ) : Real.Angle)),s)=(x,θ,s)
  rw [hv]

def nativeLiftCoordinates (c : M) (a : Lifts) : Coords :=
  (extChartAt I c a.1,(fun j => (a.2.1 j : ℝ)),a.2.2.val)

theorem nativeLiftCoordinates_continuousAt (c : M) (a : Lifts) (hx : a.1∈(extChartAt I c).source) :
    ContinuousAt (nativeLiftCoordinates (I := I) (n := n) c) a := by
  have hm := ((continuousOn_extChartAt (I := I) c).continuousAt
    ((isOpen_extChartAt_source (I := I) c).mem_nhds hx)).comp continuousAt_fst
  have hv : Continuous (fun k : Lifts => fun i => (k.2.1 i : ℝ)) :=
    continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  exact hm.prodMk (hv.continuousAt.prodMk ((continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd)).continuousAt))

theorem nativeLiftCoordinates_injOn (c : M) :
    InjOn (nativeLiftCoordinates (n := n) (lo := lo) (hi := hi) (I := I) c)
      {a : Lifts | a.1∈(extChartAt I c).source} := by
  intro a ha b hb h
  have h₁ := congrArg (fun y : Coords => y.1) h
  have hex : a.1=b.1 := (extChartAt I c).injOn ha hb h₁
  apply Prod.ext hex
  apply Prod.ext
  · funext i
    apply Subtype.ext
    exact congrArg (fun y : Coords => y.2.1 i) h
  · apply Subtype.ext
    exact congrArg (fun y : Coords => y.2.2) h

/-- The total decoding map uses the original pulse wherever it is
admissible. A valid chart anchor provides the ordered pulse interval,
including when the two endpoints coincide. -/
def nativeLiftDecode (c : M) (s : Icc lo hi) (y : Coords) : Paid :=
  ((extChartAt I c).symm y.1,(fun i => (y.2.1 i : Real.Angle)),projIcc lo hi (s.2.1.trans s.2.2) y.2.2)

theorem nativeLiftDecode_coordinates (c : M) (s : Icc lo hi) (a : Lifts)
    (hx : a.1∈(extChartAt I c).source) :
    nativeLiftDecode (I := I) c s (nativeLiftCoordinates (I := I) c a)=nativeClosedAngleMark_toPaid a := by
  change ((extChartAt I c).symm (extChartAt I c a.1),(fun j => ((a.2.1 j : ℝ) : Real.Angle)),
    projIcc lo hi _ (a.2.2 : ℝ))=(a.1,(fun j => ((a.2.1 j : ℝ) : Real.Angle)),a.2.2)
  rw [(extChartAt I c).left_inv hx,projIcc_val]

/-- Flatten the mark only. The later measured second reading is free
chart data and contributes no dimension to this mark source. -/
theorem native_material_mark_dimension (hd : finrank ℝ E=n) :
    finrank ℝ (HeldChartMark E (n/20))=n+1+n/20 := by
  simp only [HeldChartMark,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    Module.finrank_self,hd]
  omega

/-- The compact cores lie in the full lift space and their images give
the actual bounded mark domains. Keeping the cores also records the
angle representatives at the cut and the exact old plateau. -/
structure NativeCompactMarkAtlas (A : FiniteJetAtlas I M) (n : ℕ) (lo hi : ℝ) where
  ids : Finset (NativeClosedAngleMark n M lo hi)
  center : ids → A.centers
  U : ids → Set (HeldChartMark E (n/20))
  openU : ∀ i, IsOpen (U i)
  core : ids → Set (NativeClosedAngleMark n M lo hi)
  closedCore : ∀ i, IsClosed (core i)
  anchor : ∀ i, i.val∈interior (core i)
  source : ∀ i x, x∈core i → x.1∈(extChartAt I (center i : M)).source
  plateau : ∀ i x, x∈core i → (A.bump (center i) : M → ℝ)=ᶠ[𝓝 x.1] 1
  contained : ∀ i x, x∈core i → nativeLiftCoordinates (I := I) (center i : M) x∈U i
  covering : ∀ x, ∃ i : ids, x∈interior (core i)

namespace NativeCompactMarkAtlas

variable {A : FiniteJetAtlas I M} («D» : NativeCompactMarkAtlas A n lo hi)

/-- The actual compact subset of the Euclidean mark space. -/
def K (i : «D».ids) : Set Coords := nativeLiftCoordinates (I := I) («D».center i : M) '' «D».core i

def decode (i : «D».ids) : Coords → Paid :=
  nativeLiftDecode (I := I) («D».center i : M) i.val.2.2

theorem compactK (i : «D».ids) : IsCompact («D».K i) :=
  («D».closedCore i).isCompact.image_of_continuousOn (fun a ha =>
    (nativeLiftCoordinates_continuousAt («D».center i : M) a («D».source i a ha)).continuousWithinAt)

theorem K_subset_U (i : «D».ids) : «D».K i⊆«D».U i := by
  rintro _ ⟨a,ha,rfl⟩
  exact «D».contained i a ha

theorem K_target (i : «D».ids) (y : Coords) (hy : y∈«D».K i) : y.1∈(extChartAt I («D».center i : M)).target := by
  obtain ⟨a,ha,rfl⟩ := hy
  exact (extChartAt I («D».center i : M)).map_source («D».source i a ha)

theorem K_pulse (i : «D».ids) (y : Coords) (hy : y∈«D».K i) : y.2.2∈Icc lo hi := by
  obtain ⟨a,_,rfl⟩ := hy
  exact a.2.2.property

theorem K_angles (i : «D».ids) (y : Coords) (hy : y∈«D».K i) :
    ∀ j, y.2.1 j∈Icc (-Real.pi) Real.pi := by
  obtain ⟨a,_,rfl⟩ := hy
  exact fun j => (a.2.1 j).property

theorem K_point (i : «D».ids) (y : Coords) (hy : y∈«D».K i) :
    let x := («D».decode i y).1
    x∈(extChartAt I («D».center i : M)).source ∧ extChartAt I («D».center i : M) x=y.1 ∧
      (A.bump («D».center i) : M → ℝ)=ᶠ[𝓝 x] 1 := by
  obtain ⟨a,ha,rfl⟩ := hy
  have he := nativeLiftDecode_coordinates («D».center i : M) i.val.2.2 a («D».source i a ha)
  let y := nativeLiftCoordinates (I := I) («D».center i : M) a
  change («D».decode i y).1∈(extChartAt I («D».center i : M)).source ∧
    extChartAt I («D».center i : M) («D».decode i y).1=y.1 ∧
    (A.bump («D».center i) : M → ℝ)=ᶠ[𝓝 («D».decode i y).1] 1
  change «D».decode i y=nativeClosedAngleMark_toPaid a at he
  rw [he]
  exact ⟨«D».source i a ha,rfl,«D».plateau i a ha⟩

theorem K_reconstruct (i : «D».ids) (y : Coords) (hy : y∈«D».K i) :
    ∃! a : Lifts, a∈«D».core i ∧ nativeLiftCoordinates (I := I) («D».center i : M) a=y := by
  obtain ⟨a,ha,rfl⟩ := hy
  refine ⟨a,⟨ha,rfl⟩,?_⟩
  intro b hb
  exact nativeLiftCoordinates_injOn («D».center i : M) («D».source i b hb.1) («D».source i a ha) hb.2

/-- Every original mark, including a pulse endpoint or an angle at its
cut, is decoded by some Euclidean compact core. -/
theorem cover (p : Paid) : ∃ i : «D».ids, ∃ y∈«D».K i, «D».decode i y=p := by
  obtain ⟨a,rfl⟩ := nativeClosedAngleMark_onto p
  obtain ⟨i,hi⟩ := «D».covering a
  have ha : a∈«D».core i := interior_subset hi
  exact ⟨i,_,⟨a,ha,rfl⟩,nativeLiftDecode_coordinates («D».center i : M) i.val.2.2 a («D».source i a ha)⟩

/-- The exact lifted angles and pulse are recovered at every core
point, before taking any torus quotient in the physical data. -/
theorem decode_values (i : «D».ids) (y : Coords) (hy : y∈«D».K i) :
    («D».decode i y).1=(extChartAt I («D».center i : M)).symm y.1 ∧
    («D».decode i y).2.1=(fun j => (y.2.1 j : Real.Angle)) ∧
    ((«D».decode i y).2.2 : ℝ)=y.2.2 := by
  refine ⟨rfl,rfl,?_⟩
  change (projIcc lo hi (i.val.2.2.2.1.trans i.val.2.2.2.2) y.2.2 : ℝ)=y.2.2
  rw [projIcc_of_mem (i.val.2.2.2.1.trans i.val.2.2.2.2) («D».K_pulse i y hy)]

/-- The total mark map is continuous on the original compact core,
including on its boundary. No inverse angular cut has to be continuous. -/
theorem decode_continuousOn (i : «D».ids) : ContinuousOn («D».decode i) («D».K i) := by
  let c : M := «D».center i
  let e := extChartAt I c
  have hm : ContinuousOn (fun y : Coords => e.symm y.1) («D».K i) :=
    (continuousOn_extChartAt_symm (I := I) c).comp continuous_fst.continuousOn (fun a ha => «D».K_target i a ha)
  have hv : Continuous (fun y : Coords => fun j => (y.2.1 j : Real.Angle)) :=
    continuous_pi fun j => Real.Angle.continuous_coe.comp ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
  have hs : Continuous (fun y : Coords => projIcc lo hi (i.val.2.2.2.1.trans i.val.2.2.2.2) y.2.2) :=
    continuous_projIcc.comp (continuous_snd.comp continuous_snd)
  exact hm.prodMk (hv.continuousOn.prodMk hs.continuousOn)

theorem compact_paid_image (i : «D».ids) : IsCompact («D».decode i '' «D».K i) :=
  («D».compactK i).image_of_continuousOn («D».decode_continuousOn i)

theorem covered_paid_images : (⋃ i : «D».ids, «D».decode i '' «D».K i)=univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨i,y,hy,hp⟩ := «D».cover p
  exact mem_iUnion.mpr ⟨i,y,hy,hp⟩

/-- Intersect a core with any original closed family of paid marks.
This keeps the same frame and open domain, while giving a compact cover
of the requested original family. -/
def restrictedK (i : «D».ids) (F : Set Paid) : Set Coords :=
  «D».K i ∩ «D».decode i ⁻¹' F

theorem compact_restrictedK (i : «D».ids) {F : Set Paid} (hF : IsClosed F) :
    IsCompact («D».restrictedK i F) := by
  let K := «D».K i
  let f : K → Paid := fun y => «D».decode i y.val
  have hc : Continuous f := continuousOn_iff_continuous_restrict.mp («D».decode_continuousOn i)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp («D».compactK i)
  have hpre : IsCompact (f ⁻¹' F) := (hF.preimage hc).isCompact
  have he : Subtype.val '' (f ⁻¹' F)=«D».restrictedK i F := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hy,hp⟩
      exact ⟨⟨y,hy⟩,hp,rfl⟩
  rw [← he]
  exact hpre.image continuous_subtype_val

theorem cover_restricted (F : Set Paid) (p : Paid) (hp : p∈F) :
    ∃ i : «D».ids, ∃ y∈«D».restrictedK i F, «D».decode i y=p := by
  obtain ⟨i,y,hy,hp'⟩ := «D».cover p
  refine ⟨i,y,⟨hy,?_⟩,hp'⟩
  change «D».decode i y∈F
  rwa [hp']

/-- Simultaneously recover any prescribed original material quantity
at a compact representative. In particular no chartwise choice of
coefficient, pulse, or raw stress is needed for this pullback. -/
theorem cover_reading {Y : Type*} (read : Paid → Y) (p : Paid) :
    ∃ (i : «D».ids) (y : Coords), y∈«D».K i ∧ y∈«D».U i ∧ «D».decode i y=p ∧
      read («D».decode i y)=read p := by
  obtain ⟨i,y,hy,hp⟩ := «D».cover p
  exact ⟨i,y,hy,«D».K_subset_U i hy,hp,congrArg read hp⟩

/-- Interior geometry of the actual smooth chart on each compact core.
The pulse remains unrestricted in this open Euclidean domain; the
closed pulse condition is asserted only on its compact subset. -/
def smoothDomain (i : «D».ids) : Set Coords :=
  «D».U i ∩ {y | y.1∈(extChartAt I («D».center i : M)).target}

theorem smoothDomain_open (i : «D».ids) : IsOpen («D».smoothDomain i) :=
  («D».openU i).inter ((isOpen_extChartAt_target (I := I) («D».center i : M)).preimage continuous_fst)

theorem K_subset_smoothDomain (i : «D».ids) : «D».K i⊆«D».smoothDomain i :=
  fun y hy => ⟨«D».K_subset_U i hy,«D».K_target i y hy⟩

/-- Adding all second readings above the compact core does not restrict
their directions or alter the coordinate source of the original mark. -/
theorem second_smoothDomain {V : Type*} [TopologicalSpace V] (i : «D».ids) :
    IsOpen («D».smoothDomain i ×ˢ (univ : Set V)) ∧
    «D».K i ×ˢ (univ : Set V) ⊆ «D».smoothDomain i ×ˢ (univ : Set V) := by
  exact ⟨(«D».smoothDomain_open i).prod isOpen_univ,fun y hy => ⟨«D».K_subset_smoothDomain i hy.1,hy.2⟩⟩

end NativeCompactMarkAtlas

/-- Around a single lifted mark, shrink inside the original chart,
the open unit plateau, and the actual requested coordinate neighborhood
at once. Nothing is required of the pulse or lifted angles at their
respective endpoints. -/
theorem native_lift_closed_core (A : FiniteJetAtlas I M) (a : Lifts) (c : A.centers)
    (hx : a.1∈(extChartAt I (c : M)).source)
    (hp : (A.bump c : M → ℝ)=ᶠ[𝓝 a.1] 1) (U : Set Coords) (hU : IsOpen U)
    (hy : nativeLiftCoordinates (I := I) (c : M) a∈U) :
    ∃ T : Set Lifts, a∈interior T ∧ IsClosed T ∧
      (∀ k∈T, k.1∈(extChartAt I (c : M)).source) ∧
      (∀ k∈T, (A.bump c : M → ℝ)=ᶠ[𝓝 k.1] 1) ∧
      ∀ k∈T, nativeLiftCoordinates (I := I) (c : M) k∈U := by
  let flat := {x : M | A.bump c x=1}
  have hf : flat∈𝓝 a.1 := hp
  have hf' : a.1∈interior flat := mem_interior_iff_mem_nhds.mpr hf
  let V := {k : Lifts | k.1∈(extChartAt I (c : M)).source} ∩
    {k : Lifts | k.1∈interior flat} ∩ nativeLiftCoordinates (I := I) (c : M) ⁻¹' U
  have h₁ : {k : Lifts | k.1∈(extChartAt I (c : M)).source}∈𝓝 a :=
    continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) (c : M)).mem_nhds hx)
  have h₂ : {k : Lifts | k.1∈interior flat}∈𝓝 a :=
    continuousAt_fst.preimage_mem_nhds (isOpen_interior.mem_nhds hf')
  have h₃ := (nativeLiftCoordinates_continuousAt (I := I) (c : M) a hx).preimage_mem_nhds (hU.mem_nhds hy)
  have hV : V∈𝓝 a := inter_mem (inter_mem h₁ h₂) h₃
  obtain ⟨T,hT,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hV
  exact ⟨T,mem_interior_iff_mem_nhds.mpr hT,hcl,
    fun k hk => (hsub hk).1.1,
    fun k hk => mem_interior_iff_mem_nhds.mp (hsub hk).1.2,
    fun k hk => (hsub hk).2⟩

/-- Compactness selects actual chart neighborhoods together with their
local data. The predicate may include the full smooth frame, all
original readings, a pivot and the smooth label/mask families.
Its original open set is kept intact. -/
theorem native_compact_mark_atlas_of_local (A : FiniteJetAtlas I M) (n : ℕ) (lo hi : ℝ)
    (P : A.centers → Set (HeldChartMark E (n/20)) → Prop)
    (hlocal : ∀ (a : NativeClosedAngleMark n M lo hi) (c : A.centers),
      a.1∈(extChartAt I (c : M)).source → (A.bump c : M → ℝ)=ᶠ[𝓝 a.1] 1 →
      ∃ U : Set (HeldChartMark E (n/20)), IsOpen U ∧ nativeLiftCoordinates (I := I) (c : M) a∈U ∧ P c U) :
    ∃ «D» : NativeCompactMarkAtlas A n lo hi, ∀ i : «D».ids, P («D».center i) («D».U i) := by
  classical
  let L := NativeClosedAngleMark n M lo hi
  choose center hsource hplateau using fun a : L => A.covers a.1
  choose U hopen hmark hP using fun a : L => hlocal a (center a) (hsource a) (hplateau a)
  choose K hanchor hclosed hsrc hflat hinside using fun a : L =>
    native_lift_closed_core A a (center a) (hsource a) (hplateau a) (U a) (hopen a) (hmark a)
  let W := fun a : L => interior (K a)
  have hc : (univ : Set L)⊆⋃a,W a := fun x _ => mem_iUnion.mpr ⟨x,hanchor x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W (fun _ => isOpen_interior) hc
  refine ⟨{ ids := s
            center := fun i => center i.val
            U := fun i => U i.val
            openU := fun i => hopen i.val
            core := fun i => K i.val
            closedCore := fun i => hclosed i.val
            anchor := fun i => hanchor i.val
            source := fun i => hsrc i.val
            plateau := fun i => hflat i.val
            contained := fun i => hinside i.val
            covering := ?_ },fun i => hP i.val⟩
  intro x
  obtain ⟨a,hm⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨ha,hx⟩ := mem_iUnion.mp hm
  exact ⟨⟨a,ha⟩,hx⟩

section HeldFrames

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _

private local instance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [T2Space M₀] [CompactSpace M₀]
    {n : ℕ} {pos : 0<n}

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _

variable («D» : NativeInventory I₀ M₀ n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M₀ → ℝ) (z : NativeInteger n pos Nmin) (b : Basis (Fin n) ℝ E₀)
    (m : MasterChoices n) (ρ sf : OldLine n → M₀ → ℝ) (θ : Fin 2 → M₀ → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M₀ → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M₀ → Type _)) (lo hi : ℝ)

local notation "ModelMark" => HeldChartMark E₀ (n/20)
local notation "FrameSource" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "OldPaid" => PaidMark n M₀ lo hi

/-- Retain the positive native interval and select a finite compact
mark atlas whose local smooth frames span the **actual** measured held
kernel. All source points in each local lifted chart use that one
frame, including a representative at either boundary. -/
theorem native_window_finite_measured_held_atlas
    (hr : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw j)) (hd : ∀ t, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d t))
    (hw : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ η>(0 : ℝ), ∀ ε∈Ioc 0 η, ∃ T : NativeCompactMarkAtlas «D».atlas n lo hi,
      ∃ J : T.ids → ModelMark → FrameSource →L[ℝ] PencilStressCoordinates n,
        (∀ i, ContDiffOn ℝ ∞ (J i) (T.U i)) ∧
        ∀ i (x : M₀) (hx : x∈(extChartAt I₀ (T.center i : M₀)).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
          let y : ModelMark := (extChartAt I₀ (T.center i : M₀) x,v,s.val)
          let p : OldPaid := (x,(fun k => (v k : Real.Angle)),s)
          let h := nativeHeldTangentChart (T.center i : M₀) x hx
          let B := nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε p (b.map h.symm.toLinearEquiv) (nativeMeasuredSlotOrder «D»)
          y∈T.U i → (J i y).range=B.ker ∧ Function.Injective (J i y) ∧ Function.Surjective B := by
  obtain ⟨η,hη,frame⟩ := native_window_same_measured_held_frame «D» raw z b m ρ θ d ds δ C code sf metric lo hi hr hd hw
  refine ⟨η,hη,?_⟩
  intro ε hε
  let P (c : «D».atlas.centers) (U : Set ModelMark) :=
    ∃ J : ModelMark → FrameSource →L[ℝ] PencilStressCoordinates n, ContDiffOn ℝ ∞ J U ∧
      ∀ (x : M₀) (hx : x∈(extChartAt I₀ (c : M₀)).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
        let y : ModelMark := (extChartAt I₀ (c : M₀) x,v,s.val)
        let p : OldPaid := (x,(fun j => (v j : Real.Angle)),s)
        let t := nativeHeldTangentChart (c : M₀) x hx
        let B := nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε p (b.map t.symm.toLinearEquiv) (nativeMeasuredSlotOrder «D»)
        y∈U → (J y).range=B.ker ∧ Function.Injective (J y) ∧ Function.Surjective B
  obtain ⟨T,hT⟩ := native_compact_mark_atlas_of_local «D».atlas n lo hi P (by
    intro a c hx _
    exact frame ε hε (c : M₀) a.1 hx (fun i => (a.2.1 i : ℝ)) a.2.2)
  choose J hs hrows using hT
  exact ⟨T,J,hs,hrows⟩

end HeldFrames

end CriticalEmbedding.SignedPencils.P03
