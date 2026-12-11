import CriticalEmbedding.SignedPencils.P03.NativeBufferedRotatedEpimorphism
import CriticalEmbedding.Coefficients.OriginalPacketRankWindows
import CriticalEmbedding.SignedPencils.P03.NativeExactRotationAtlas
import CriticalEmbedding.SignedPencils.P04.RegisteredPhysicalPaidMark
import CriticalEmbedding.Endpoint.CarriedTerminalPacket
import CriticalEmbedding.Convergence.ManifoldScalarSmoothing
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Mark sectors on a common physical chart
Angle and pulse windows over one base point use a common physical chart and normal frame.
A compact fibre selects the sectors before the finite physical atlas is chosen.
-/
noncomputable section
namespace CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
open Set Filter Topology Function IsManifold Metric Manifold
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation.FiniteInstallationFamily
open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.SharpBaseline
open CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open GlobalEmbedding.Offline GlobalEmbedding.NormalPolar CriticalEmbedding.Reference
open SignedPencilScratch
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace
local notation:max "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation:max "IM" k:arg => 𝓘(ℝ, Eu k)

private theorem finite_angle_patches_over_one_center
    {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] [CompactSpace V]
    (x₀ : X) (core : V → Set (X × V)) (anchor : ∀ v, (x₀,v) ∈ interior (core v)) :
    ∃ f : Finset V, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ v : V, ∃ j ∈ f, (x,v) ∈ interior (core j) := by
  classical
  let W : V → Set V := fun j => (fun v : V => (x₀,v)) ⁻¹' interior (core j)
  have oW (j : V) : IsOpen (W j) := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have cov : (Set.univ : Set V) ⊆ ⋃ j, W j := fun j _ => Set.mem_iUnion.mpr ⟨j,anchor j⟩
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover W oW cov
  let N : Set (X × V) := ⋃ j ∈ f, interior (core j)
  have oN : IsOpen N := isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_interior
  have fiber : ({x₀} : Set X) ×ˢ (Set.univ : Set V) ⊆ N := by
    rintro ⟨x,v⟩ ⟨hx,_⟩
    have h : x = x₀ := hx
    subst x
    obtain ⟨j,hj,hit⟩ : ∃ j ∈ f, v ∈ W j := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hf (Set.mem_univ v))
      obtain ⟨hif,hvi⟩ := mem_iUnion.mp hi
      exact ⟨i,hif,hvi⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hit⟩⟩
  obtain ⟨U,V',hU,_,hx,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ : IsCompact (Set.univ : Set V)) oN fiber
  refine ⟨f,U,hU,hx (Set.mem_singleton _),?_⟩
  intro x hxu v
  have h : (x,v) ∈ N := hUV ⟨hxu,hV (Set.mem_univ v)⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨hif,hvi⟩ := mem_iUnion.mp hi
  exact ⟨i,hif,hvi⟩

private theorem native_grouped_mark_atlas_of_local
    {n : ℕ} {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (A : FiniteJetAtlas I M) (lo hi : ℝ)
    (regular : M → A.centers → Set (HeldChartMark E (n/20)) → Prop)
    (localData : ∀ (x₀ : M) (v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi)
      (c : A.centers), x₀ ∈ (extChartAt I (c:M)).source → (A.bump c : M → ℝ) =ᶠ[𝓝 x₀] 1 →
      ∃ U : Set (HeldChartMark E (n/20)), IsOpen U ∧ nativeLiftCoordinates (I:=I) (c:M)
        ((x₀,v) : NativeClosedAngleMark n M lo hi) ∈ U ∧ regular x₀ c U) :
    ∃ (base : Finset M) (center : M → A.centers) (groups : M → Set M)
      (T : NativeCompactMarkAtlas A n lo hi),
      (∀ x₀, IsOpen (groups x₀) ∧ x₀ ∈ groups x₀) ∧ (∀ x, ∃ x₀ ∈ base, x ∈ groups x₀) ∧
      (∀ i : T.ids, i.val.1 ∈ base ∧ T.center i = center i.val.1 ∧ regular i.val.1 (T.center i) (T.U i)) ∧
      ∀ x₀ ∈ base, ∀ x ∈ groups x₀, ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ i : T.ids, i.val.1 = x₀ ∧ (x,v) ∈ interior (T.core i) := by
  classical
  let V := (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi
  choose center hsource hflat using fun x : M => A.covers x
  choose U oU inU data using fun (x : M) (v : V) => localData x v (center x) (hsource x) (hflat x)
  choose K anch closedK sourceK flatK rangeK using fun (x : M) (v : V) =>
    native_lift_closed_core A ((x,v) : NativeClosedAngleMark n M lo hi) (center x)
      (hsource x) (hflat x) (U x v) (oU x v) (inU x v)
  choose tags groups oGroups centerIn hit using fun x : M =>
    finite_angle_patches_over_one_center (V:=V) x (K x) (anch x)
  obtain ⟨base,cover⟩ := isCompact_univ.elim_finite_subcover groups oGroups
    (show (univ : Set M) ⊆ ⋃ x, groups x from fun x _ => mem_iUnion.mpr ⟨x,centerIn x⟩)
  have baseHit (x : M) : ∃ x₀ ∈ base, x ∈ groups x₀ := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_univ x))
    obtain ⟨hib,hxi⟩ := mem_iUnion.mp hi
    exact ⟨i,hib,hxi⟩
  let ids : Finset (NativeClosedAngleMark n M lo hi) := base.biUnion fun x => (tags x).image (fun v => (x,v))
  have add {x : M} {v : V} (hx : x ∈ base) (hv : v ∈ tags x) : (x,v) ∈ ids :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
  have fromBase (i : ↥ids) : i.val.1 ∈ base := by
    obtain ⟨x,hx,hp⟩ := Finset.mem_biUnion.mp i.property
    obtain ⟨v,_,h⟩ := Finset.mem_image.mp hp
    have eqx : x = i.val.1 := congrArg Prod.fst h
    exact eqx ▸ hx
  let T : NativeCompactMarkAtlas A n lo hi :=
    { ids := ids
      center := fun i => center i.val.1
      U := fun i => U i.val.1 i.val.2
      openU := fun i => oU i.val.1 i.val.2
      core := fun i => K i.val.1 i.val.2
      closedCore := fun i => closedK i.val.1 i.val.2
      anchor := fun i => anch i.val.1 i.val.2
      source := fun i => sourceK i.val.1 i.val.2
      plateau := fun i => flatK i.val.1 i.val.2
      contained := fun i => rangeK i.val.1 i.val.2
      covering := by
        rintro ⟨x,v⟩
        obtain ⟨x₀,hx₀,hx⟩ := baseHit x
        obtain ⟨j,hj,h⟩ := hit x₀ x hx v
        exact ⟨⟨(x₀,j),add hx₀ hj⟩,h⟩ }
  refine ⟨base,center,groups,T,fun x => ⟨oGroups x,centerIn x⟩,baseHit,
    fun i => ⟨fromBase i,rfl,data i.val.1 i.val.2⟩,?_⟩
  intro x₀ hx₀ x hx v
  obtain ⟨j,hj,h⟩ := hit x₀ x hx v
  exact ⟨⟨(x₀,j),add hx₀ hj⟩,rfl,h⟩

private theorem native_grouped_reader_buffers
    {«ι» : Type*} [Fintype «ι»] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M] [CompactSpace M] [IsManifold (IM n) ∞ M]
    (e : «ι» → OpenPartialHomeomorph M (Eu n)) (he : ∀ i, e i ∈ maximalAtlas (IM n) ∞ M)
    (patch : «ι» → Set M) (hop : ∀ i, IsOpen (patch i))
    (cover : ∀ x : M, ∃ i, x ∈ (e i).source ∩ patch i) :
    ∃ atlas : BufferedScalarAtlas «ι» n M, atlas.chart = e ∧
      (∀ i y, |atlas.cutoff i y| ≤ 1) ∧
      ∀ i : «ι», atlas.observationBody i ⊆ patch i := by
  classical
  let small (i : «ι») := (e i).restr (patch i)
  have src (i : «ι») : (small i).source = (e i).source ∩ patch i := (e i).restr_source' _ (hop i)
  have cov : (univ : Set M) ⊆ ⋃ i : «ι», (small i).source := by
    intro x _
    obtain ⟨i,hi⟩ := cover x
    exact mem_iUnion.mpr ⟨i,(src i).symm ▸ hi⟩
  obtain ⟨part,cut,r,hpart,hr,hcut⟩ := exists_finite_chart_buffers small
    (fun i => (small i).source) (fun i => (small i).open_source) cov (fun _ => Subset.rfl)
  have back (i : «ι») {v : Eu n} (hv : v ∈ (small i).target) : (e i).symm v ∈ (e i).source ∩ patch i := by
    have h := (small i).map_target hv
    rw [src i] at h
    exact h
  have inTarget (i : «ι») : tsupport (cut i) ⊆ (e i).target := by
    intro v hv
    have inner := (hcut i).2.2.1 hv
    have mapped := (e i).map_source (back i inner).1
    have same : e i ((e i).symm v) = v := (small i).right_inv inner
    simpa only [same] using mapped
  let atlas : BufferedScalarAtlas «ι» n M :=
    { chart := e
      smoothChart := he
      part := part
      subordinate := by
        intro i x hx
        have hin : x ∈ (small i).source := hpart i hx
        rw [src i] at hin
        exact hin.1
      cutoff := cut
      smoothCutoff := fun i => (hcut i).1
      compactCutoff := fun i => (hcut i).2.1
      supportCutoff := inTarget
      radius := r
      radius_pos := hr
      plateau := fun i => (hcut i).2.2.2.2 }
  refine ⟨atlas,rfl,?_,?_⟩
  · intro i y
    have h : cut i y ∈ Icc (0 : ℝ) 1 := (hcut i).2.2.2.1 y
    change |cut i y| ≤ 1
    simpa only [abs_of_nonneg h.1] using h.2
  · intro i v hv
    rcases hv with ⟨y,hy,rfl⟩
    exact (back i ((hcut i).2.2.1 hy)).2

section Election

set_option quotPrecheck false
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance groupedStressRelationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance groupedStressNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}
local notation "Vold" => (stressBundleCore I M).Fiber
private local instance groupedFiberNorm (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance groupedFiberSpace (x : M) : NormedSpace ℝ (Vold x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance groupedFiberFinite (x : M) : FiniteDimensional ℝ (Vold x) := Module.Finite.equiv (stressFiberEquiv I M x).symm
local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) := Fintype.ofFinite _
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable («D» : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
local notation "Marks" => HeldChartMark E (n/20)
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
variable (lo hi ε : ℝ)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (f : M → CriticalEmbedding.E N)

private theorem native_window_grouped_held_normal_atlas
    (sf : OldLine n → M → ℝ) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (raw j)) (hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (d j))
    (hw : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hV : finrank ℝ V=N-finrank ℝ E) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε∈Ioc 0 η,
    ∃ (base : Finset M) (center : M → «D».atlas.centers) (groups : M → Set M)
      (T : Atlas) (A : NativeHeldNormalAtlas (V:=V) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
      (∀ x₀, IsOpen (groups x₀) ∧ x₀ ∈ groups x₀) ∧ (∀ x, ∃ x₀ ∈ base, x ∈ groups x₀) ∧
      (∀ i : T.ids, i.val.1 ∈ base ∧ T.center i = center i.val.1 ∧ A.anchor i = i.val.1) ∧
      ∀ x₀ ∈ base, ∀ x ∈ groups x₀, ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ i : T.ids, i.val.1 = x₀ ∧ (x,v) ∈ interior (T.core i) := by
  classical
  obtain ⟨η,hη,frame⟩ := native_window_same_measured_held_frame «D» raw z b m ρ θ d ds δ C code
    sf metric lo hi hr hd hw
  refine ⟨η,hη,?_⟩
  intro ε hε
  let regular (x₀ : M) (c : «D».atlas.centers) (U : Set Marks) :=
    U ⊆ nativeOpenMarkDomain (I:=I) (n:=n) (c:M) ∧
    (∀ a∈U, (nativeOpenSlowPoint (I:=I) (n:=n) (c:M) a).1 ∈ nativePhysicalFrameWindow (I:=I) f x₀) ∧
    ∃ ν : Eu N →L[ℝ] V,
    ∃ coord : ∀ a : Marks, normalSpace (I:=I) f (nativeOpenSlowPoint (I:=I) (n:=n) (c:M) a).1 ≃L[ℝ] V,
    (∀ a∈U, ∀ w, coord a w=ν w.val) ∧
    ∃ J : Marks → Slots →L[ℝ] RawStress, ContDiffOn ℝ ∞ J U ∧
    ∀ (x : M) (hx : x∈(extChartAt I (c:M)).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
      let y : Marks := (extChartAt I (c:M) x,v,p.val)
      let mark : PaidMark n M lo hi := (x,(fun j => (v j : Real.Angle)),p)
      let a := nativeHeldTangentChart (c:M) x hx
      let B := nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε mark
        (b.map a.symm.toLinearEquiv) (nativeMeasuredSlotOrder «D»)
      y ∈ U → (J y).range=B.ker ∧ Function.Injective (J y) ∧ Function.Surjective B
  obtain ⟨base,center,groups,T,hgroups,hcover,hdata,withAngle⟩ :=
    native_grouped_mark_atlas_of_local «D».atlas lo hi regular (by
      intro x₀ v c hx _
      let y := nativeLiftCoordinates (I:=I) (c:M) ((x₀,v):NativeClosedAngleMark n M lo hi)
      have hy : y∈nativeOpenMarkDomain (I:=I) (n:=n) (c:M) := (extChartAt I (c:M)).map_source hx
      obtain ⟨U,hU,hyU,J,hJ,hrows⟩ := frame ε hε (c:M) x₀ hx (fun j => (v.1 j : ℝ)) v.2
      obtain ⟨W,hW,hyW,subW,ν,coord,hcoord⟩ := native_local_normal_reader (I:=I) (n:=n) (V:=V) f hf hinj hV (c:M) y hy
      let ft := fun a : Marks => (nativeOpenSlowPoint (I:=I) (n:=n) (c:M) a).1
      have atBase : ft y=x₀ := (extChartAt I (c:M)).left_inv hx
      let U₀ := nativeOpenMarkDomain (I:=I) (n:=n) (c:M) ∩ ft ⁻¹' nativePhysicalFrameWindow (I:=I) f x₀
      obtain ⟨hU₀,hy₀,_⟩ := native_physical_frame_mark_patch (I:=I) (n:=n) f hf hinj (c:M) y hy
      change IsOpen (nativeOpenMarkDomain (I:=I) (n:=n) (c:M) ∩ ft ⁻¹' nativePhysicalFrameWindow (I:=I) f (ft y)) at hU₀
      rw [atBase] at hU₀
      change y ∈ nativeOpenMarkDomain (I:=I) (n:=n) (c:M) ∩ ft ⁻¹' nativePhysicalFrameWindow (I:=I) f (ft y) at hy₀
      rw [atBase] at hy₀
      refine ⟨(U∩W)∩U₀,(hU.inter hW).inter hU₀,⟨⟨hyU,hyW⟩,hy₀⟩,?_,?_,ν,coord,?_,J,hJ.mono (fun _ h => h.1.1),?_⟩
      · exact fun _ h => subW h.1.2
      · exact fun _ h => h.2.2
      · exact fun a ha w => hcoord a ha.1.2 w
      · intro x hx' v' p y' mark a B hy'
        exact hrows x hx' v' p hy'.1.1)
  have hstruct (i : T.ids) := (hdata i).2.2
  choose ν coord hcoord J hJ hrows using fun i : T.ids => (hstruct i).2.2
  let A : NativeHeldNormalAtlas (V:=V) «D» raw z b m ρ θ d ds δ C code lo hi ε f T :=
    { frame := J
      frame_smooth := hJ
      full_kernel := by
        intro i a ha
        have ha' := native_finite_frame_on_core «D» raw z m ρ θ d ds b δ C code ε T J hrows i a ha
        simpa only [nativeAtlasHeld_on_core «D» raw z b m ρ θ d ds δ C code lo hi ε T i a ha,
          nativeAtlasMeasuredTable] using ha'
      contained := fun i => (hstruct i).1
      anchor := fun i => i.val.1
      foot_polar := fun i => (hstruct i).2.1
      reader := ν
      coord := coord
      coord_eq := hcoord }
  exact ⟨base,center,groups,T,A,hgroups,hcover,fun i => ⟨(hdata i).1,(hdata i).2.1,rfl⟩,withAngle⟩

variable (sf : OldLine n → M → ℝ) (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
variable {L : ℕ}
local notation "Col" => (Eu 4 →L[ℝ] Eu N)
local notation "Raw" => RealChartSpace (finrank ℝ (OldLine n → Col))
local notation "ISlow" => I.prod 𝓘(ℝ,ℝ)
variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}
local notation:max "Accepted" eps:arg T:arg i:arg => nativeExactRegisteredAt (Reg := Reg) (Lab := Lab) (Donor := Donor)
  (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁)
  (d₁ := d₁) (p₁ := p₁) «D» raw z b m ρ θ d ds δ C code lo hi eps sf T i

include hr in
/-- The reference rotation acts on each sector of the grouped atlas, including all
representatives of physical marks in the prescribed-energy field. -/
theorem exists_grouped_registered_window_with_inputs
    (hlarge : exactNativeGroupThreshold≤n) (hL : L=n-1) (hN : N=n+(n-1))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hw : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x)) :
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (base : Finset M) (center : M → «D».atlas.centers) (groups : M → Set M) (T : Atlas)
        (H : NativeHeldNormalAtlas (V := Eu L) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
      (∀ x₀, IsOpen (groups x₀) ∧ x₀∈groups x₀) ∧ (∀ x, ∃ x₀∈base, x∈groups x₀) ∧
      (∀ i : T.ids, i.val.1∈base ∧ T.center i=center i.val.1 ∧ H.anchor i=i.val.1) ∧
      (∀ x₀∈base, ∀ x∈groups x₀, ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ i : T.ids, i.val.1=x₀ ∧ (x,v)∈interior (T.core i)) ∧
      (∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (i : T.ids) (a : Marks)
          (ha : a ∈ T.K i),
        nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha (primal i)) ∧
      ∀ (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)
        (hnA : ∀ y j v, A j y v ∈ normalSpace (I := I) f y.1)
        (hΩ : ∀ q y j v, referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A q y j v ∈ normalSpace (I := I) f y.1)
        (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (R i))
        (hχ : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A i))
        (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2) = R i y^2),
      ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I := I) f x),
      (∀ i j, ContMDiffOn I 𝓘(ℝ,Eu N) ∞ (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ j)).val)
        (nativePhysicalFrameWindow (I := I) f (H.anchor i))) →
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j, χ j y=1) →
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j,3≤finrank ℝ (((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap.range)) →
      (∀ p : PaidMark n M lo hi, let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
        let y : M × ℝ := (p.1,p.2.2.val)
        let cols := fun j => ((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker)) →
      let G := fun (q : Raw) (i : T.ids) (a : Marks) => nativeFrameFourierRead z f R χ A hΩ (T.center i:M) (frame i) 0 (0,q,a)
      ∃ r>0, ∀ᵐ q : Raw, q∈Metric.closedBall (0 : Raw) r →
        (∀ i a, a∈T.K i → Accepted ε T i (primal i) (G q i a) a) ∧
          ∀ p : PaidMark n M lo hi, ∃ i a, a∈T.K i ∧ T.decode i a=p ∧ Accepted ε T i (primal i) (G q i a) a := by
  have hd : 6400*(2048+1)≤n := (le_max_left _ _).trans hlarge
  have hn : measuredSignedGroupThreshold 27206 (by norm_num)≤n := (le_max_right _ _).trans hlarge
  have hp : 1≤n/20 := by omega
  have hdim : finrank ℝ E=n := by simpa using finrank_eq_card_basis b
  have hnormal : finrank ℝ (Eu L)=N-finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨r,κ,hr',hκ,hterm⟩ := native_every_finite_terminal_atlas «D» raw z m ρ sf θ sw d ds b metric δ C code hd hr choices K₀ O₀ dw sites hw
  have hex := nativeExact_of_basic_window «D» raw z m ρ sf θ d ds b metric δ C code hw
  obtain ⟨s,hs,hfull⟩ := native_window_grouped_held_normal_atlas «D» raw z b m ρ θ d ds δ C code lo hi f sf metric hr sites.layout.donor_smooth hex hf hinj hnormal
  refine ⟨min r s,κ,lt_min hr' hs,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,terms⟩ := hterm ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  obtain ⟨base,center,groups,T,H,op,covers,anchors,sectors⟩ := hfull ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  refine ⟨floor,base,center,groups,T,H,op,covers,anchors,sectors,
    (fun primal i a ha => terms T i a ha (primal i)),?_⟩
  intro R χ A hnA hΩ hR hRs hχ hA henergy primal frame hframe plateau rank seed
  exact native_finite_exact_registered_rotation «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr f R χ A hnA hΩ
    27206 (by norm_num) hn (funded_direction_fee_bound pos) hp hL sw choices K₀ O₀ dw sites T H primal
    (fun i a ha => terms T i a ha (primal i)) hf hinj hR hRs hχ hA henergy frame hframe
    (fun i a _ => plateau (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
    (fun i a _ => rank (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
    (fun i a _ => seed (T.decode i a))

include hr in
/-- The registered window obtained from the same supplied finite inputs. -/
theorem exists_grouped_registered_window
    (hlarge : exactNativeGroupThreshold≤n) (hL : L=n-1) (hN : N=n+(n-1))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hw : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x)) :
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (base : Finset M) (center : M → «D».atlas.centers) (groups : M → Set M) (T : Atlas)
        (H : NativeHeldNormalAtlas (V := Eu L) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
      (∀ x₀, IsOpen (groups x₀) ∧ x₀∈groups x₀) ∧ (∀ x, ∃ x₀∈base, x∈groups x₀) ∧
      (∀ i : T.ids, i.val.1∈base ∧ T.center i=center i.val.1 ∧ H.anchor i=i.val.1) ∧
      (∀ x₀∈base, ∀ x∈groups x₀, ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ i : T.ids, i.val.1=x₀ ∧ (x,v)∈interior (T.core i)) ∧
      ∀ (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)
        (hnA : ∀ y j v, A j y v ∈ normalSpace (I := I) f y.1)
        (hΩ : ∀ q y j v, referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A q y j v ∈ normalSpace (I := I) f y.1)
        (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (R i))
        (hχ : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A i))
        (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2) = R i y^2),
      ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I := I) f x),
      (∀ i j, ContMDiffOn I 𝓘(ℝ,Eu N) ∞ (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ j)).val)
        (nativePhysicalFrameWindow (I := I) f (H.anchor i))) →
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j, χ j y=1) →
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j,3≤finrank ℝ (((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap.range)) →
      (∀ p : PaidMark n M lo hi, let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
        let y : M × ℝ := (p.1,p.2.2.val)
        let cols := fun j => ((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker)) →
      let G := fun (q : Raw) (i : T.ids) (a : Marks) => nativeFrameFourierRead z f R χ A hΩ (T.center i:M) (frame i) 0 (0,q,a)
      ∃ r>0, ∀ᵐ q : Raw, q∈Metric.closedBall (0 : Raw) r →
        (∀ i a, a∈T.K i → Accepted ε T i (primal i) (G q i a) a) ∧
          ∀ p : PaidMark n M lo hi, ∃ i a, a∈T.K i ∧ T.decode i a=p ∧ Accepted ε T i (primal i) (G q i a) a := by
  obtain ⟨η,κ,hη,hκ,atε⟩ := exists_grouped_registered_window_with_inputs
    (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy) (S:=S) (F:=F)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lo hi f sf hr hlarge hL hN sw choices K₀ O₀ dw sites metric hw hf hinj
  refine ⟨η,κ,hη,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,base,center,groups,T,H,op,covers,anchors,sectors,_terms,elect⟩ := atε ε hε
  exact ⟨floor,base,center,groups,T,H,op,covers,anchors,sectors,elect⟩

#print axioms exists_grouped_registered_window_with_inputs

/-- The elected first harmonic fills the entire original weak fiber on the
held kernel at this mark, and the measured ordinary and pulse rows are onto. -/
private theorem native_original_packet_onto_of_selected_core
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (Eu n) M₀]
    [IsManifold (IM n) ∞ M₀] [T2Space M₀] [CompactSpace M₀] [BoundarylessManifold (IM n) M₀]
    (D₀ : NativeInventory (IM n) M₀ n pos) (raw₀ : D₀.Inputs → M₀ → ℝ)
    (b₀ : Basis (Fin n) ℝ (Eu n)) (ρ₀ sf₀ : OldLine n → M₀ → ℝ)
    (θ₀ : Fin 2 → M₀ → ℝ) (d₀ ds₀ : RetainedSite n (D₀.beforePulse+1) → M₀ → ℝ)
    (code₀ : Fin ((D₀.beforePulse+1)*colors n) → ℝ)
    (hr₀ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw₀ j))
    (f₀ : M₀ → Eu N) (T : NativeCompactMarkAtlas D₀.atlas n lo hi) (i : T.ids)
    (a : HeldChartMark (Eu n) (n/20)) (ha : a∈T.K i) (primal : Basis (Fin n) ℝ (Eu n))
    (R χ : OldLine n → M₀ × ℝ → ℝ) (A : OldLine n → M₀ × ℝ → Col)
    (hΩ : ∀ q y l v, referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A q y l v
      ∈ normalSpace (I:=IM n) f₀ y.1)
    (frame : ∀ x : M₀, Eu L ≃ₗᵢ[ℝ] normalSpace (I:=IM n) f₀ x)
    (q : Raw) {h : ℕ} (names : Fin h ≃ Fin D₀.beforePulse ⊕ (Unit ⊕ Fin L))
    (term : nativeFiniteTerminalInputsAt D₀ raw₀ z m ρ₀ sf₀ θ₀ d₀ ds₀ b₀ δ C code₀ ε T i a ha primal)
    (accepted : nativeExactRegisteredAt (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy)
      (S:=S) (F:=F) (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      D₀ raw₀ z b₀ m ρ₀ θ₀ d₀ ds₀ δ C code₀ lo hi ε sf₀ T i primal
      (nativeFrameFourierRead z f₀ R χ A hΩ (T.center i:M₀) frame 0 (0,q,a)) a) :
    let p := T.decode i a
    let s := ((p.1,(p.2.2:ℝ)) : M₀ × ℝ)
    let col (l : OldLine n) :=
      ((referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A
        (originalSprayRawDecode (OldLine n) N q) s l).codRestrict _ (hΩ _ _ _)).toLinearMap
    Function.Surjective (NativeStress.completePacketOperator names (frame p.1)
      (NativeStress.nativeOriginalHeldOperator D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε p)
      (NativeStress.originalFourierResidual D₀ raw₀ z sf₀ ds₀ p.1 col p.2.1)) := by
  intro p s col
  let s₀ := nativeOpenSlowPoint (I:=IM n) (n:=n) (T.center i:M₀) a
  let colAt (w : M₀ × ℝ) (l : OldLine n) :=
    ((referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A
      (originalSprayRawDecode (OldLine n) N q) w l).codRestrict _ (hΩ _ _ _)).toLinearMap
  let G := nativeFrameFourierRead z f₀ R χ A hΩ (T.center i:M₀) frame 0 (0,q,a)
  have hs : s₀=s := nativeOpenSlowPoint_on_core D₀ T i a ha
  have measured := native_exact_columns_onto_of_measured_patch D₀ raw₀ z m ρ₀ sf₀ θ₀ d₀ ds₀
    b₀ lo hi ε δ C code₀ T i a ha primal term G accepted.1
  have physical := (native_exact_columns_original_surjective_iff D₀ raw₀ z m ρ₀ sf₀ θ₀ d₀ ds₀
    b₀ lo hi ε δ C code₀ hr₀ T i a ha primal (colAt s₀) (frame s₀.1).symm.toLinearEquiv).mp measured
  obtain ⟨_,_,_,hNative,_,_,_,_,_,_⟩ := term
  have onto : Function.Surjective ((NativeStress.originalFourierResidual D₀ raw₀ z sf₀ ds₀
      p.1 (colAt s) p.2.1).domRestrict
      (NativeStress.nativeOriginalHeldOperator D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε p).ker) := by
    rw [hs] at physical
    exact physical
  exact NativeStress.completePacketOperator_onto names (frame p.1) _ _ hNative.1.2.1 onto

#print axioms native_original_packet_onto_of_selected_core

open CriticalEmbedding.Coefficients.NativeStress in
/-- The actual paid and weak coordinate rows are smooth on the open mark chart. -/
private theorem grouped_packet_coordinate_field_smooth
    {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
    (J : Str ≃ₗ[ℝ] StressCoordinateModel n)
    (T : Atlas) (H₀ : NativeHeldNormalAtlas (V:=Eu L) «D» raw z b m ρ θ d ds δ C code lo hi ε f T)
    (i : T.ids) (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)
    (hΩ : ∀ q y l v, referenceNormalSprayGlobalFamily (I:=I) f Prod.fst R χ A q y l v ∈ normalSpace (I:=I) f y.1)
    (frame : ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I:=I) f x)
    (hframe : ∀ v, ContMDiffOn I 𝓘(ℝ,Eu N) ∞ (fun x => (frame x (EuclideanSpace.basisFun (Fin L) ℝ v)).val) (nativePhysicalFrameWindow (I:=I) f (H₀.anchor i)))
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ l y, 0<R l y) (hRs : ∀ l, ContMDiff ISlow 𝓘(ℝ) ∞ (R l))
    (hχ : ∀ l, ContMDiff ISlow 𝓘(ℝ) ∞ (χ l)) (hA : ∀ l, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A l))
    (hr₀ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw l)) (hd : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d l))
    (hsf : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds l))
    (hsol : ContMDiff I 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily
      (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (q : Raw) {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin L)) :
    let c := (T.center i : M)
    let Γ := nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
    let β := chartOptionalRow «D» raw z sf ds b c
    let G := fun a : Marks => nativeFrameFourierRead z f R χ A hΩ c frame 0 (0,q,a)
    let pay := fun k : Fin («D».beforePulse+1) => innerSL ℝ (EuclideanSpace.basisFun _ ℝ k)
    let weak := fun k : Fin L => innerSL ℝ (EuclideanSpace.basisFun _ ℝ k)
    let row := fun (k : Fin h) (a : Marks) => match names k with
      | .inl o => (pay o.castSucc).comp (Γ a)
      | .inr (.inl _) => (pay (Fin.last «D».beforePulse)).comp (Γ a)
      | .inr (.inr v) => ∑ l, weak v (G a l) • β l a
    ContDiffOn ℝ ∞ (fun a => (stackEuclidean (fun k => row k a)).comp J.toLinearMap.toContinuousLinearMap) (T.smoothDomain i) := by
  classical
  intro c Γ β G pay weak row
  have sub : T.smoothDomain i ⊆ (extChartAt I c).target ×ˢ univ := fun _ ha => ⟨ha.2,mem_univ _⟩
  have hp := (nativeIntegerHeldChart_smooth b c «D» raw z m ρ θ d ds δ C code ε hr₀ hd hsol).mono sub
  have hb (l : OldLine n) : ContDiffOn ℝ ∞ (β l) (T.smoothDomain i) := by
    have mask := ((installedOptionalMask_smooth «D» sf ds hsf hds l).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
    exact (mask.comp contDiff_fst.contDiffOn (fun a ha => (sub ha).1)).smul
      ((heldChartSquare_smooth b c _ (installedOptionalScalar_smooth «D» raw z hr₀ l)).comp contDiff_fst.contDiffOn (fun a ha => (sub ha).1))
  have hG : ContDiffOn ℝ ∞ G (T.smoothDomain i) :=
    (nativeFrameFourierRead_smooth z f R χ A hΩ c frame 0 (T.U i) (H₀.contained i) _
      (H₀.foot_polar i) hframe hf hinj hR hRs hχ hA).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun _ ha => ⟨mem_univ _,mem_univ _,ha.1⟩)
  have hrow (k : Fin h) : ContDiffOn ℝ ∞ (row k) (T.smoothDomain i) := by
    rcases ek : names k with o | (u | v)
    · simpa only [row,ek] using (contDiffOn_const (c:=pay o.castSucc)).clm_comp hp
    · simpa only [row,ek] using (contDiffOn_const (c:=pay (Fin.last «D».beforePulse))).clm_comp hp
    · simp only [row,ek]
      exact ContDiffOn.sum (s := Finset.univ) fun l _ => (((weak v).contDiff.comp_contDiffOn (contDiffOn_pi.mp hG l)).smul (hb l))
  exact (stackEuclidean_smooth row hrow).clm_comp (contDiffOn_const (c:=J.toLinearMap.toContinuousLinearMap))

open CriticalEmbedding.Coefficients.NativeStress in
/-- Read the full packet throughout the chart at every admissible pulse. -/
private theorem grouped_packet_coordinate_field_read
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (Eu n) M₀]
    [IsManifold (IM n) ∞ M₀] [T2Space M₀] [CompactSpace M₀] [BoundarylessManifold (IM n) M₀]
    (D₀ : NativeInventory (IM n) M₀ n pos) (raw₀ : D₀.Inputs → M₀ → ℝ)
    (b₀ : Basis (Fin n) ℝ (Eu n)) (ρ₀ sf₀ : OldLine n → M₀ → ℝ)
    (θ₀ : Fin 2 → M₀ → ℝ) (d₀ ds₀ : RetainedSite n (D₀.beforePulse+1) → M₀ → ℝ)
    (code₀ : Fin ((D₀.beforePulse+1)*colors n) → ℝ)
    (hr₀ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw₀ j))
    {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
    (J : Str ≃ₗ[ℝ] StressCoordinateModel n)
    (f₀ : M₀ → Eu N) (T : NativeCompactMarkAtlas D₀.atlas n lo hi) (i : T.ids)
    (R χ : OldLine n → M₀ × ℝ → ℝ) (A : OldLine n → M₀ × ℝ → Col)
    (hΩ : ∀ q y l v, referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A q y l v ∈ normalSpace (I:=IM n) f₀ y.1)
    (frame : ∀ x : M₀, Eu L ≃ₗᵢ[ℝ] normalSpace (I:=IM n) f₀ x)
    (hsol : ContMDiff (IM n) 𝓘(ℝ,Fin (D₀.beforePulse+1) → ℝ) ∞
      (solvedScalarFamily (CoupledQuint.measuring pos D₀.name (upperSiteLabel (p:=D₀.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds₀ (fun x k => restoredScalarList pos (fundedTorusAxis n) z m D₀.name ρ₀ θ₀ raw₀ k x) ε))
    (q : Raw) {h : ℕ} (names : Fin h ≃ Fin D₀.beforePulse ⊕ (Unit ⊕ Fin L))
    (a : HeldChartMark (Eu n) (n/20)) (ha : a∈T.smoothDomain i) (hpulse : a.2.2∈Icc lo hi) :
    let c := (T.center i : M₀)
    let Γ := nativeIntegerHeldChart b₀ c D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε
    let β := chartOptionalRow D₀ raw₀ z sf₀ ds₀ b₀ c
    let G := fun a' : HeldChartMark (Eu n) (n/20) => nativeFrameFourierRead z f₀ R χ A hΩ c frame 0 (0,q,a')
    let pay := fun k : Fin (D₀.beforePulse+1) => innerSL ℝ (EuclideanSpace.basisFun _ ℝ k)
    let weak := fun k : Fin L => innerSL ℝ (EuclideanSpace.basisFun _ ℝ k)
    let row := fun (k : Fin h) (a' : HeldChartMark (Eu n) (n/20)) => match names k with
      | .inl o => (pay o.castSucc).comp (Γ a')
      | .inr (.inl _) => (pay (Fin.last D₀.beforePulse)).comp (Γ a')
      | .inr (.inr v) => ∑ l, weak v (G a' l) • β l a'
    let p := T.decode i a
    let s := ((p.1,(p.2.2:ℝ)) : M₀ × ℝ)
    let col (l : OldLine n) :=
      ((referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A
        (originalSprayRawDecode (OldLine n) N q) s l).codRestrict _ (hΩ _ _ _)).toLinearMap
    let full := NativeStress.completePacketOperator names (frame p.1)
      (nativeOriginalHeldOperator D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε p)
      (originalFourierResidual D₀ raw₀ z sf₀ ds₀ p.1 col p.2.1)
    ∀ σ : Str, ∀ k : Fin h, ((stackEuclidean (fun l => row l a)).comp J.toLinearMap.toContinuousLinearMap) σ k =
      full (originalStressFrame b₀ c p.1 ((extChartAt (IM n) c).map_target ha.2) (J σ)) k := by
  classical
  intro c Γ β G pay weak row p s col full σ k
  let Q := J σ
  let hx : p.1∈(extChartAt (IM n) c).source := (extChartAt (IM n) c).map_target ha.2
  let qold := originalStressFrame b₀ c p.1 hx Q
  have atX : extChartAt (IM n) c p.1 = a.1 := (extChartAt (IM n) c).right_inv ha.2
  have back : (extChartAt (IM n) c).symm a.1 = p.1 := rfl
  have rad : (p.2.2:ℝ)=a.2.2 := by
    change (projIcc lo hi (hpulse.1.trans hpulse.2) a.2.2 : ℝ)=a.2.2
    rw [projIcc_of_mem (hpulse.1.trans hpulse.2) hpulse]
  have markEq : ((p.1,(fun j => (a.2.1 j : Real.Angle)),p.2.2) : PaidMark n M₀ lo hi)=p := rfl
  have paidAt (j : Fin (D₀.beforePulse+1)) :
      Γ a Q j = nativeOriginalHeldOperator D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε p qold j := by
    have hj := nativeIntegerHeldChart_original b₀ c D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε
      hr₀ hsol p.1 hx a.2.1 p.2.2 Q j
    simp only [atX,rad,markEq] at hj
    exact hj
  have optAt (l : OldLine n) : β l a Q = originalMaskedOptional D₀ raw₀ z sf₀ ds₀ p.1 l qold := by
    have sq := heldChartSquare_original b₀ c _ (installedOptionalScalar_smooth D₀ raw₀ z hr₀ l) p.1 hx Q
    change installedOptionalMask D₀ sf₀ ds₀ l ((extChartAt (IM n) c).symm a.1) * _ =
      installedOptionalMask D₀ sf₀ ds₀ l p.1 * _
    exact congrArg₂ (· * ·) (congrArg (installedOptionalMask D₀ sf₀ ds₀ l) back)
      (by rw [atX] at sq
          exact sq)
  let s₀ := nativeOpenSlowPoint (I:=IM n) (n:=n) c a
  let cp (w : M₀ × ℝ) (l : OldLine n) :=
    ((referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A
      (originalSprayRawDecode (OldLine n) N q) w l).codRestrict _ (hΩ _ _ _)).toLinearMap
  have hs : s₀=s := Prod.ext rfl rad.symm
  have velocity (l : OldLine n) : G a l = (frame p.1).symm (terminalFourierVector z col p.2.1 l) := by
    calc
      _ = (frame s.1).symm (cp s l (nativeFiniteAccelerationRows z a l 0)) :=
        congrArg (fun w : M₀ × ℝ => (frame w.1).symm (cp w l (nativeFiniteAccelerationRows z a l 0))) hs
      _ = _ := congrArg (frame p.1).symm (show col l (nativeFiniteAccelerationRows z a l 0) = terminalFourierVector z col p.2.1 l from rfl)
  have weakAt (v : Fin L) (l : OldLine n) :
      weak v (G a l) = inner ℝ (frame p.1 (EuclideanSpace.basisFun (Fin L) ℝ v))
        (terminalFourierVector z col p.2.1 l) := by
    rw [velocity]
    exact ((frame p.1).inner_map_map (EuclideanSpace.basisFun (Fin L) ℝ v)
      ((frame p.1).symm (terminalFourierVector z col p.2.1 l))).symm.trans (by
        rw [(frame p.1).apply_symm_apply])
  change stackEuclidean (fun l => row l a) Q k = full qold k
  obtain ⟨tag,rfl⟩ := names.symm.surjective k
  rcases tag with o | (⟨⟩ | v)
  · simpa only [stackEuclidean_apply,row,names.apply_symm_apply,pay,ContinuousLinearMap.comp_apply,
      innerSL_apply_apply,EuclideanSpace.basisFun_inner,full,NativeStress.completePacketOperator,LinearMap.pi_apply,
      LinearMap.comp_apply,LinearMap.proj_apply] using paidAt o.castSucc
  · simpa only [stackEuclidean_apply,row,names.apply_symm_apply,pay,ContinuousLinearMap.comp_apply,
      innerSL_apply_apply,EuclideanSpace.basisFun_inner,full,NativeStress.completePacketOperator,LinearMap.pi_apply,
      LinearMap.comp_apply,LinearMap.proj_apply] using paidAt (Fin.last D₀.beforePulse)
  · simp only [stackEuclidean_apply,row,names.apply_symm_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,full,NativeStress.completePacketOperator,LinearMap.pi_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,innerSL_apply_apply,originalFourierResidual,LinearMap.sum_apply,
      LinearMap.smulRight_apply,inner_sum,real_inner_smul_right,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [weakAt,optAt]
    exact mul_comm _ _

open CriticalEmbedding.Coefficients.NativeStress in
/-- The same paid packet is smooth on the open chart and onto on the compact core. -/
theorem grouped_full_packet_core_open
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (Eu n) M₀]
    [IsManifold (IM n) ∞ M₀] [T2Space M₀] [CompactSpace M₀] [BoundarylessManifold (IM n) M₀]
    (D₀ : NativeInventory (IM n) M₀ n pos) (raw₀ : D₀.Inputs → M₀ → ℝ)
    (b₀ : Basis (Fin n) ℝ (Eu n)) (ρ₀ sf₀ : OldLine n → M₀ → ℝ)
    (θ₀ : Fin 2 → M₀ → ℝ) (d₀ ds₀ : RetainedSite n (D₀.beforePulse+1) → M₀ → ℝ)
    (code₀ : Fin ((D₀.beforePulse+1)*colors n) → ℝ)
    {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
    (J : Str ≃ₗ[ℝ] StressCoordinateModel n)
    (f₀ : M₀ → Eu N) (T : NativeCompactMarkAtlas D₀.atlas n lo hi)
    (H₀ : NativeHeldNormalAtlas (V:=Eu L) D₀ raw₀ z b₀ m ρ₀ θ₀ d₀ ds₀ δ C code₀ lo hi ε f₀ T)
    (i : T.ids) (R χ : OldLine n → M₀ × ℝ → ℝ) (A : OldLine n → M₀ × ℝ → Col)
    (hΩ : ∀ q y l v, referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A q y l v
      ∈ normalSpace (I:=IM n) f₀ y.1)
    (frame : ∀ x : M₀, Eu L ≃ₗᵢ[ℝ] normalSpace (I:=IM n) f₀ x)
    (hframe : ∀ v, ContMDiffOn (IM n) 𝓘(ℝ,Eu N) ∞
      (fun x => (frame x (EuclideanSpace.basisFun (Fin L) ℝ v)).val)
      (nativePhysicalFrameWindow (I:=IM n) f₀ (H₀.anchor i)))
    (hf : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ f₀)
    (hinj : ∀ x, Function.Injective (mfderiv (IM n) 𝓘(ℝ,Eu N) f₀ x))
    (hR : ∀ l y, 0<R l y) (hRs : ∀ l, ContMDiff ((IM n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (R l))
    (hχ : ∀ l, ContMDiff ((IM n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (χ l))
    (hA : ∀ l, ContMDiff ((IM n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Col) ∞ (A l))
    (hr₀ : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw₀ l))
    (hd : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (d₀ l))
    (hsf : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf₀ l))
    (hds : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds₀ l))
    (hsol : ContMDiff (IM n) 𝓘(ℝ,Fin (D₀.beforePulse+1) → ℝ) ∞
      (solvedScalarFamily (CoupledQuint.measuring pos D₀.name
        (upperSiteLabel (p:=D₀.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n)))
        ds₀ (fun x k => restoredScalarList pos (fundedTorusAxis n) z m D₀.name ρ₀ θ₀ raw₀ k x) ε))
    (q : Raw) {h : ℕ} (names : Fin h ≃ Fin D₀.beforePulse ⊕ (Unit ⊕ Fin L))
    (primal : Basis (Fin n) ℝ (Eu n))
    (terms : ∀ a (ha : a∈T.K i), nativeFiniteTerminalInputsAt D₀ raw₀ z m ρ₀ sf₀ θ₀ d₀ ds₀
      b₀ δ C code₀ ε T i a ha primal)
    (accepted : ∀ a∈T.K i, nativeExactRegisteredAt (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy)
      (S:=S) (F:=F) (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      D₀ raw₀ z b₀ m ρ₀ θ₀ d₀ ds₀ δ C code₀ lo hi ε sf₀ T i primal
      (nativeFrameFourierRead z f₀ R χ A hΩ (T.center i:M₀) frame 0 (0,q,a)) a) :
    let c := (T.center i : M₀)
    let op := fun a : HeldChartMark (Eu n) (n/20) =>
      let p := T.decode i a
      let s := ((p.1,(p.2.2:ℝ)) : M₀ × ℝ)
      let col := fun l : OldLine n =>
        ((referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A
          (originalSprayRawDecode (OldLine n) N q) s l).codRestrict _ (hΩ _ _ _)).toLinearMap
      NativeStress.completePacketOperator names (frame p.1)
        (NativeStress.nativeOriginalHeldOperator D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε p)
        (NativeStress.originalFourierResidual D₀ raw₀ z sf₀ ds₀ p.1 col p.2.1)
    ∃ nominal : HeldChartMark (Eu n) (n/20) → Str →L[ℝ] Eu h,
      ContDiffOn ℝ ∞ nominal (T.smoothDomain i) ∧ (∀ a∈T.K i, Function.Surjective (nominal a)) ∧
      ∀ a (ha : a∈T.smoothDomain i) (_hp : a.2.2∈Icc lo hi) (σ : Str) (k : Fin h),
        nominal a σ k = op a (originalStressFrame b₀ c (T.decode i a).1
          ((extChartAt (IM n) c).map_target ha.2) (J σ)) k := by
  classical
  intro c op
  let Γ := nativeIntegerHeldChart b₀ c D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε
  let β := chartOptionalRow D₀ raw₀ z sf₀ ds₀ b₀ c
  let G := fun a : HeldChartMark (Eu n) (n/20) => nativeFrameFourierRead z f₀ R χ A hΩ c frame 0 (0,q,a)
  let pay := fun k : Fin (D₀.beforePulse+1) => innerSL ℝ (EuclideanSpace.basisFun _ ℝ k)
  let weak := fun k : Fin L => innerSL ℝ (EuclideanSpace.basisFun _ ℝ k)
  let row := fun (k : Fin h) (a : HeldChartMark (Eu n) (n/20)) => match names k with
    | .inl o => (pay o.castSucc).comp (Γ a)
    | .inr (.inl _) => (pay (Fin.last D₀.beforePulse)).comp (Γ a)
    | .inr (.inr v) => ∑ l, weak v (G a l) • β l a
  let nominal := fun a => (stackEuclidean (fun k => row k a)).comp J.toLinearMap.toContinuousLinearMap
  have each (a : HeldChartMark (Eu n) (n/20)) (ha : a∈T.smoothDomain i)
      (hpulse : a.2.2∈Icc lo hi) (σ : Str) (k : Fin h) :
      nominal a σ k = op a (originalStressFrame b₀ c (T.decode i a).1
        ((extChartAt (IM n) c).map_target ha.2) (J σ)) k :=
    grouped_packet_coordinate_field_read (z:=z) (m:=m) (δ:=δ) (C:=C) (lo:=lo) (hi:=hi) (ε:=ε)
      D₀ raw₀ b₀ ρ₀ sf₀ θ₀ d₀ ds₀ code₀ hr₀ J f₀ T i R χ A hΩ frame hsol q names a ha hpulse σ k
  refine ⟨nominal,?_,?_,each⟩
  · have sm := grouped_packet_coordinate_field_smooth
      («D»:=D₀) (raw:=raw₀) (z:=z) (b:=b₀) (m:=m) (ρ:=ρ₀) (θ:=θ₀)
      (d:=d₀) (ds:=ds₀) (δ:=δ) (C:=C) (code:=code₀) (lo:=lo) (hi:=hi) (ε:=ε) (f:=f₀) (sf:=sf₀)
      J T H₀ i R χ A hΩ frame hframe hf hinj hR hRs hχ hA hr₀ hd hsf hds hsol q names
    refine sm.congr ?_
    intro a _
    dsimp only [nominal]
    apply congrArg (fun u : Fin h → StressCoordinateModel n →L[ℝ] ℝ =>
      (stackEuclidean u).comp J.toLinearMap.toContinuousLinearMap)
    funext k
    rcases ek : names k with o | (u | v) <;> simp only [row,ek] <;> rfl
  · intro a ha v
    have fullOnto : Function.Surjective (op a) := native_original_packet_onto_of_selected_core
      (z:=z) (m:=m) (δ:=δ) (C:=C) (lo:=lo) (hi:=hi) (ε:=ε)
      (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy) (S:=S) (F:=F)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      D₀ raw₀ b₀ ρ₀ sf₀ θ₀ d₀ ds₀ code₀ hr₀ f₀ T i a ha primal R χ A hΩ frame q names
      (terms a ha) (accepted a ha)
    obtain ⟨w,hw⟩ := fullOnto ((EuclideanSpace.equiv (Fin h) ℝ) v)
    let e := originalStressFrame b₀ c (T.decode i a).1 (T.K_point i a ha).1
    let σ := J.symm (e.symm w)
    refine ⟨σ,(EuclideanSpace.equiv (Fin h) ℝ).injective ?_⟩
    funext k
    calc
      nominal a σ k = op a (e (J σ)) k := each a (T.K_subset_smoothDomain i ha) (T.K_pulse i a ha) σ k
      _ = op a w k := by simp only [σ,J.apply_symm_apply,e.apply_symm_apply]
      _ = _ := congrFun hw k

open CriticalEmbedding.Coefficients.NativeStress in
/-- On one compact sector, the fixed first-harmonic field gives a smooth
surjective operator in the supplied stress coordinates. Its component at
every original stress is the value of the same elected packet. -/
theorem grouped_full_packet_core
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (Eu n) M₀]
    [IsManifold (IM n) ∞ M₀] [T2Space M₀] [CompactSpace M₀] [BoundarylessManifold (IM n) M₀]
    (D₀ : NativeInventory (IM n) M₀ n pos) (raw₀ : D₀.Inputs → M₀ → ℝ)
    (b₀ : Basis (Fin n) ℝ (Eu n)) (ρ₀ sf₀ : OldLine n → M₀ → ℝ)
    (θ₀ : Fin 2 → M₀ → ℝ) (d₀ ds₀ : RetainedSite n (D₀.beforePulse+1) → M₀ → ℝ)
    (code₀ : Fin ((D₀.beforePulse+1)*colors n) → ℝ)
    {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
    (J : Str ≃ₗ[ℝ] StressCoordinateModel n)
    (f₀ : M₀ → Eu N) (T : NativeCompactMarkAtlas D₀.atlas n lo hi)
    (H₀ : NativeHeldNormalAtlas (V:=Eu L) D₀ raw₀ z b₀ m ρ₀ θ₀ d₀ ds₀ δ C code₀ lo hi ε f₀ T)
    (i : T.ids) (R χ : OldLine n → M₀ × ℝ → ℝ) (A : OldLine n → M₀ × ℝ → Col)
    (hΩ : ∀ q y l v, referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A q y l v
      ∈ normalSpace (I:=IM n) f₀ y.1)
    (frame : ∀ x : M₀, Eu L ≃ₗᵢ[ℝ] normalSpace (I:=IM n) f₀ x)
    (hframe : ∀ v, ContMDiffOn (IM n) 𝓘(ℝ,Eu N) ∞
      (fun x => (frame x (EuclideanSpace.basisFun (Fin L) ℝ v)).val)
      (nativePhysicalFrameWindow (I:=IM n) f₀ (H₀.anchor i)))
    (hf : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ f₀)
    (hinj : ∀ x, Function.Injective (mfderiv (IM n) 𝓘(ℝ,Eu N) f₀ x))
    (hR : ∀ l y, 0<R l y) (hRs : ∀ l, ContMDiff ((IM n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (R l))
    (hχ : ∀ l, ContMDiff ((IM n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (χ l))
    (hA : ∀ l, ContMDiff ((IM n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Col) ∞ (A l))
    (hr₀ : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw₀ l))
    (hd : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (d₀ l))
    (hsf : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf₀ l))
    (hds : ∀ l, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds₀ l))
    (hsol : ContMDiff (IM n) 𝓘(ℝ,Fin (D₀.beforePulse+1) → ℝ) ∞
      (solvedScalarFamily (CoupledQuint.measuring pos D₀.name
        (upperSiteLabel (p:=D₀.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n)))
        ds₀ (fun x k => restoredScalarList pos (fundedTorusAxis n) z m D₀.name ρ₀ θ₀ raw₀ k x) ε))
    (q : Raw) {h : ℕ} (names : Fin h ≃ Fin D₀.beforePulse ⊕ (Unit ⊕ Fin L))
    (primal : Basis (Fin n) ℝ (Eu n))
    (terms : ∀ a (ha : a∈T.K i), nativeFiniteTerminalInputsAt D₀ raw₀ z m ρ₀ sf₀ θ₀ d₀ ds₀
      b₀ δ C code₀ ε T i a ha primal)
    (accepted : ∀ a∈T.K i, nativeExactRegisteredAt (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy)
      (S:=S) (F:=F) (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      D₀ raw₀ z b₀ m ρ₀ θ₀ d₀ ds₀ δ C code₀ lo hi ε sf₀ T i primal
      (nativeFrameFourierRead z f₀ R χ A hΩ (T.center i:M₀) frame 0 (0,q,a)) a) :
    let c := (T.center i : M₀)
    let op := fun a : HeldChartMark (Eu n) (n/20) =>
      let p := T.decode i a
      let s := ((p.1,(p.2.2:ℝ)) : M₀ × ℝ)
      let col := fun l : OldLine n =>
        ((referenceNormalSprayGlobalFamily (I:=IM n) f₀ Prod.fst R χ A
          (originalSprayRawDecode (OldLine n) N q) s l).codRestrict _ (hΩ _ _ _)).toLinearMap
      NativeStress.completePacketOperator names (frame p.1)
        (NativeStress.nativeOriginalHeldOperator D₀ raw₀ z m ρ₀ θ₀ d₀ ds₀ δ C code₀ ε p)
        (NativeStress.originalFourierResidual D₀ raw₀ z sf₀ ds₀ p.1 col p.2.1)
    ∃ nominal : HeldChartMark (Eu n) (n/20) → Str →L[ℝ] Eu h,
      ContDiffOn ℝ ∞ nominal (T.K i) ∧ (∀ a∈T.K i, Function.Surjective (nominal a)) ∧
      ∀ a (ha : a∈T.K i) (σ : Str) (k : Fin h),
        nominal a σ k = op a (originalStressFrame b₀ c (T.decode i a).1 (T.K_point i a ha).1 (J σ)) k := by
  intro c op
  obtain ⟨nom,reg,onto,reads⟩ := grouped_full_packet_core_open
    (z:=z) (m:=m) (δ:=δ) (C:=C) (lo:=lo) (hi:=hi) (ε:=ε)
    (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy) (S:=S) (F:=F)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    D₀ raw₀ b₀ ρ₀ sf₀ θ₀ d₀ ds₀ code₀ J f₀ T H₀ i R χ A hΩ frame hframe
    hf hinj hR hRs hχ hA hr₀ hd hsf hds hsol q names primal terms accepted
  exact ⟨nom,reg.mono (T.K_subset_smoothDomain i),onto,
    fun a ha σ k => reads a (T.K_subset_smoothDomain i ha) (T.K_pulse i a ha) σ k⟩

#print axioms grouped_packet_coordinate_field_smooth
#print axioms grouped_packet_coordinate_field_read
#print axioms grouped_full_packet_core
#print axioms grouped_full_packet_core_open
end Election

section PhysicalReaders
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓘(ℝ,CriticalEmbedding.E n)) ∞ M] [BoundarylessManifold (𝓘(ℝ,CriticalEmbedding.E n)) M]

/-- Each funded cutoff can read every angle and pulse in its own physical chart and
normal frame. The outer compact set is chosen once per base point. -/
theorem grouped_reader_geometry_unit_cutoff (A : FiniteJetAtlas (IM n) M) {lo hi : ℝ}
    (bandOrdered : lo≤hi) (P : M → Eu N) (hP : ContMDiff (IM n) (IM N) ∞ P)
    (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM N) P x))
    (base : Finset M) (cent : M → A.centers) (groups : M → Set M) (T : NativeCompactMarkAtlas A n lo hi)
    (groupOpen : ∀ x₀, IsOpen (groups x₀)) (baseCover : ∀ x, ∃ x₀∈base, x∈groups x₀)
    (anchors : ∀ i:T.ids, i.val.1∈base ∧ T.center i=cent i.val.1)
    (withAngle : ∀ x₀∈base, ∀ x∈groups x₀, ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
      ∃ i:T.ids, i.val.1=x₀ ∧ (x,v)∈interior (T.core i))
    (physical : ∀ (i:T.ids) a, a∈T.U i → (nativeOpenSlowPoint (I:=IM n) (n:=n) (T.center i:M) a).1∈
      nativePhysicalFrameWindow (I:=IM n) P i.val.1) :
    ∃ (atlas : BufferedScalarAtlas T.ids n M) (pad : M → Set (Eu n))
      (frameAt : M → ∀ x, Eu (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x),
      (∀ i y, |atlas.cutoff i y| ≤ 1) ∧
      (∀ x₀ j, ContMDiffOn (IM n) (IM N) ∞
        (fun x => (frameAt x₀ x (EuclideanSpace.basisFun (Fin (N-n)) ℝ j)).val)
        (nativePhysicalFrameWindow (I:=IM n) P x₀)) ∧
      (∀ i:T.ids, atlas.chart i=(chartAt (Eu n) (T.center i:M)).restr (nativePhysicalFrameWindow (I:=IM n) P i.val.1) ∧
        IsCompact (pad i.val.1) ∧ tsupport (atlas.cutoff i) ∪ (Prod.fst '' T.K i) ⊆ interior (pad i.val.1) ∧
        pad i.val.1 ⊆ (atlas.chart i).target ∧ atlas.observationBody i ⊆ groups i.val.1) ∧
      ∀ (i:T.ids) x, x∈atlas.observationBody i → ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ j:T.ids, j.val.1=i.val.1 ∧ atlas.chart j=atlas.chart i ∧ frameAt j.val.1=frameAt i.val.1 ∧
          pad j.val.1=pad i.val.1 ∧ (x,v)∈interior (T.core j) := by
  classical
  let win (x₀ : M) := nativePhysicalFrameWindow (I:=IM n) P x₀
  choose op at₀ frameAt Aop hA hAt using fun x₀ : M => exists_registered_local_weak_frame P hP hiP x₀
  let e := fun i : T.ids => (chartAt (Eu n) (T.center i:M)).restr (win i.val.1)
  have he (i : T.ids) : e i ∈ maximalAtlas (IM n) ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (IM n)) (chart_mem_maximalAtlas (I:=IM n) (T.center i:M)) (op i.val.1)
  have inSource (i : T.ids) (a : NativeClosedAngleMark n M lo hi) (ha : a∈T.core i) : a.1 ∈ (e i).source := by
    have hraw := T.source i a ha
    have coord := T.contained i a ha
    have phys := physical i _ coord
    change (extChartAt (IM n) (T.center i:M)).symm (extChartAt (IM n) (T.center i:M) a.1) ∈ win i.val.1 at phys
    rw [(extChartAt (IM n) (T.center i:M)).left_inv hraw] at phys
    rw [show (e i).source = (chartAt (Eu n) (T.center i:M)).source ∩ win i.val.1 from
      (chartAt (Eu n) (T.center i:M)).restr_source' _ (op i.val.1)]
    exact ⟨by simpa only [extChartAt_source] using hraw,phys⟩
  let v₀ : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi :=
    ((fun _ => ⟨0,neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩),⟨lo,le_rfl,bandOrdered⟩)
  have readersCover (x : M) : ∃ i : T.ids, x∈(e i).source ∩ groups i.val.1 := by
    obtain ⟨x₀,hx₀,hx⟩ := baseCover x
    obtain ⟨i,hi,inside⟩ := withAngle x₀ hx₀ x hx v₀
    exact ⟨i,inSource i (x,v₀) (interior_subset inside),hi.symm ▸ hx⟩
  obtain ⟨atlas,readChart,unitCut,supported⟩ := native_grouped_reader_buffers e he
    (fun i => groups i.val.1) (fun i => groupOpen i.val.1) readersCover
  have projectionTarget (i : T.ids) : Prod.fst '' T.K i ⊆ (atlas.chart i).target := by
    rintro _ ⟨a,⟨u,hu,rfl⟩,rfl⟩
    rw [readChart]
    exact (e i).map_source (inSource i u hu)
  let chartAtBase (x₀:M) := (chartAt (Eu n) (cent x₀:M)).restr (win x₀)
  have reduced (i:T.ids) : atlas.chart i=chartAtBase i.val.1 := by
    rw [readChart]
    change (chartAt (Eu n) (T.center i:M)).restr (win i.val.1)=_
    rw [(anchors i).2]
  let seen (i:T.ids) := tsupport (atlas.cutoff i) ∪ (Prod.fst '' T.K i)
  have compactSeen (i:T.ids) : IsCompact (seen i) := (atlas.compactCutoff i).union ((T.compactK i).image continuous_fst)
  let shared (x₀:M) := ⋃ j : {i : T.ids // i.val.1=x₀}, seen j.val
  have comp (x₀:M) : IsCompact (shared x₀) := isCompact_iUnion fun j => compactSeen j.val
  have inside (x₀:M) : shared x₀ ⊆ (chartAtBase x₀).target := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have inc := union_subset (atlas.supportCutoff j.val) (projectionTarget j.val)
    have h' := inc hj
    rwa [reduced j.val,j.property] at h'
  choose pad compactPad padInside padTarget using fun x₀ : M =>
    exists_compact_between (comp x₀) (chartAtBase x₀).open_target (inside x₀)
  refine ⟨atlas,pad,frameAt,unitCut,?_,?_,?_⟩
  · intro x₀ j
    let v := EuclideanSpace.basisFun (Fin (N-n)) ℝ j
    apply ((hA x₀).clm_apply (contMDiffOn_const (c:=v))).congr
    intro x hx
    rw [hAt x₀ x hx]
    rfl
  · intro i
    refine ⟨congrFun readChart i,compactPad _,?_,?_,supported i⟩
    · exact fun y hy => padInside _ (mem_iUnion.mpr ⟨⟨i,rfl⟩,hy⟩)
    · rw [reduced i]
      exact padTarget _
  · intro i x hx v
    obtain ⟨j,hj,hin⟩ := withAngle i.val.1 (anchors i).1 x (supported i hx) v
    exact ⟨j,hj,(reduced j).trans ((congrArg chartAtBase hj).trans (reduced i).symm),
      congrArg frameAt hj,congrArg pad hj,hin⟩
/-- The physical reader geometry supplied by the same unit cutoff construction. -/
theorem grouped_reader_geometry (A : FiniteJetAtlas (IM n) M) {lo hi : ℝ}
    (bandOrdered : lo≤hi) (P : M → Eu N) (hP : ContMDiff (IM n) (IM N) ∞ P)
    (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM N) P x))
    (base : Finset M) (cent : M → A.centers) (groups : M → Set M) (T : NativeCompactMarkAtlas A n lo hi)
    (groupOpen : ∀ x₀, IsOpen (groups x₀)) (baseCover : ∀ x, ∃ x₀∈base, x∈groups x₀)
    (anchors : ∀ i:T.ids, i.val.1∈base ∧ T.center i=cent i.val.1)
    (withAngle : ∀ x₀∈base, ∀ x∈groups x₀, ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
      ∃ i:T.ids, i.val.1=x₀ ∧ (x,v)∈interior (T.core i))
    (physical : ∀ (i:T.ids) a, a∈T.U i → (nativeOpenSlowPoint (I:=IM n) (n:=n) (T.center i:M) a).1∈
      nativePhysicalFrameWindow (I:=IM n) P i.val.1) :
    ∃ (atlas : BufferedScalarAtlas T.ids n M) (pad : M → Set (Eu n))
      (frameAt : M → ∀ x, Eu (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x),
      (∀ x₀ j, ContMDiffOn (IM n) (IM N) ∞
        (fun x => (frameAt x₀ x (EuclideanSpace.basisFun (Fin (N-n)) ℝ j)).val)
        (nativePhysicalFrameWindow (I:=IM n) P x₀)) ∧
      (∀ i:T.ids, atlas.chart i=(chartAt (Eu n) (T.center i:M)).restr (nativePhysicalFrameWindow (I:=IM n) P i.val.1) ∧
        IsCompact (pad i.val.1) ∧ tsupport (atlas.cutoff i) ∪ (Prod.fst '' T.K i) ⊆ interior (pad i.val.1) ∧
        pad i.val.1 ⊆ (atlas.chart i).target ∧ atlas.observationBody i ⊆ groups i.val.1) ∧
      ∀ (i:T.ids) x, x∈atlas.observationBody i → ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ j:T.ids, j.val.1=i.val.1 ∧ atlas.chart j=atlas.chart i ∧ frameAt j.val.1=frameAt i.val.1 ∧
          pad j.val.1=pad i.val.1 ∧ (x,v)∈interior (T.core j) := by
  obtain ⟨atlas,pad,frameAt,_,smooth,geometry,sectors⟩ :=
    grouped_reader_geometry_unit_cutoff A bandOrdered P hP hiP base cent groups T
      groupOpen baseCover anchors withAngle physical
  exact ⟨atlas,pad,frameAt,smooth,geometry,sectors⟩

#print axioms grouped_reader_geometry_unit_cutoff
end PhysicalReaders

section RegisteredPhysicalReaders

set_option quotPrecheck false
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓘(ℝ,CriticalEmbedding.E n)) ∞ M] [BoundarylessManifold (𝓘(ℝ,CriticalEmbedding.E n)) M] {pos : 0<n}
local notation "I₀" => IM n
local notation "E₀" => Eu n

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] groupedStressRelationsClosed groupedStressNorm groupedFiberNorm groupedFiberSpace groupedFiberFinite
private local instance readerAngleCompact : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
private local instance readerPlaneFintype (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance readerFlagFintype (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ)
  (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (lo hi : ℝ) (f : M → CriticalEmbedding.E N)
variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}
local notation "Marks" => HeldChartMark E₀ (n/20)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
local notation "Col" => (Eu 4 →L[ℝ] Eu N)
local notation "Raw" => RealChartSpace (finrank ℝ (OldLine n → Col))
local notation "ISlow" => (IM n).prod 𝓘(ℝ,ℝ)
local notation:max "Accepted" eps:arg T:arg i:arg => nativeExactRegisteredAt (Reg := Reg) (Lab := Lab)
  (Donor := Donor) (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁)
  (d₁ := d₁) (p₁ := p₁) «D» raw z b m ρ θ d ds δ C code lo hi eps sf T i

/-- The elected sectors and their registered rotations use the same unit cutoffs, compact
reader pads, and physical normal frame over each base point. -/
theorem exists_grouped_registered_window_with_physical_readers
    (hr : ∀ j, ContMDiff I₀ 𝓘(ℝ) ∞ (raw j)) (bandOrdered : lo≤hi)
    (hlarge : exactNativeGroupThreshold≤n) (hN : N=n+(n-1))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I₀) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hw : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code)
    (hf : ContMDiff I₀ 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I₀ 𝓘(ℝ,Eu N) f x)) :
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (base : Finset M) (center : M → «D».atlas.centers) (groups : M → Set M) (T : Atlas)
        (H : NativeHeldNormalAtlas (V := Eu (N-n)) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
      (∀ x₀, IsOpen (groups x₀) ∧ x₀∈groups x₀) ∧ (∀ x, ∃ x₀∈base, x∈groups x₀) ∧
      (∀ i : T.ids, i.val.1∈base ∧ T.center i=center i.val.1 ∧ H.anchor i=i.val.1) ∧
      (∀ x₀∈base, ∀ x∈groups x₀, ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ i : T.ids, i.val.1=x₀ ∧ (x,v)∈interior (T.core i)) ∧
      (∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (i : T.ids) (a : Marks)
          (ha : a ∈ T.K i),
        nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha (primal i)) ∧
      ∃ (atlas : BufferedScalarAtlas T.ids n M) (pad : M → Set (Eu n))
        (frameAt : M → ∀ x, Eu (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=I₀) f x),
      (∀ i y, |atlas.cutoff i y| ≤ 1) ∧
      (∀ x₀ j, ContMDiffOn I₀ (IM N) ∞
        (fun x => (frameAt x₀ x (EuclideanSpace.basisFun (Fin (N-n)) ℝ j)).val)
        (nativePhysicalFrameWindow (I:=I₀) f x₀)) ∧
      (∀ i:T.ids, atlas.chart i=(chartAt (Eu n) (T.center i:M)).restr (nativePhysicalFrameWindow (I:=I₀) f i.val.1) ∧
        IsCompact (pad i.val.1) ∧ tsupport (atlas.cutoff i) ∪ (Prod.fst '' T.K i) ⊆ interior (pad i.val.1) ∧
        pad i.val.1 ⊆ (atlas.chart i).target ∧ atlas.observationBody i ⊆ groups i.val.1) ∧
      (∀ (i:T.ids) x, x∈atlas.observationBody i → ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ j:T.ids, j.val.1=i.val.1 ∧ atlas.chart j=atlas.chart i ∧ frameAt j.val.1=frameAt i.val.1 ∧
          pad j.val.1=pad i.val.1 ∧ (x,v)∈interior (T.core j)) ∧
      ∀ (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)
        (hnA : ∀ y j v, A j y v ∈ normalSpace (I := I₀) f y.1)
        (hΩ : ∀ q y j v, referenceNormalSprayGlobalFamily (I := I₀) f Prod.fst R χ A q y j v ∈ normalSpace (I := I₀) f y.1)
        (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (R i))
        (hχ : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff ISlow 𝓘(ℝ,Col) ∞ (A i))
        (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2) = R i y^2),
      ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)),
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j, χ j y=1) →
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j,3≤finrank ℝ (((A j y).codRestrict (normalSpace (I := I₀) f y.1) (hnA y j)).toLinearMap.range)) →
      (∀ p : PaidMark n M lo hi, let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
        let y : M × ℝ := (p.1,p.2.2.val)
        let cols := fun j => ((A j y).codRestrict (normalSpace (I := I₀) f y.1) (hnA y j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker)) →
      let G := fun (q : Raw) (i : T.ids) (a : Marks) => nativeFrameFourierRead z f R χ A hΩ (T.center i:M) (frameAt i.val.1) 0 (0,q,a)
      ∃ r>0, ∀ᵐ q : Raw, q∈Metric.closedBall (0 : Raw) r →
        (∀ i a, a∈T.K i → Accepted ε T i (primal i) (G q i a) a) ∧
          ∀ p : PaidMark n M lo hi, ∃ i a, a∈T.K i ∧ T.decode i a=p ∧ Accepted ε T i (primal i) (G q i a) a := by
  have hL : N-n=n-1 := by omega
  obtain ⟨η,κ,hη,hκ,atε⟩ := exists_grouped_registered_window_with_inputs
    (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy) (S:=S) (F:=F)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lo hi f sf hr hlarge hL hN sw choices K₀ O₀ dw sites metric hw hf hinj
  refine ⟨η,κ,hη,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,base,center,groups,T,H,op,cover,anchors,sectors,inputs,rotate⟩ := atε ε hε
  obtain ⟨atlas,pad,frameAt,cut,smooth,geometry,readers⟩ :=
    grouped_reader_geometry_unit_cutoff «D».atlas bandOrdered f hf hinj base center groups T
      (fun x₀ => (op x₀).1) cover (fun i => ⟨(anchors i).1,(anchors i).2.1⟩) sectors
      (fun i a ha => (anchors i).2.2 ▸ H.foot_polar i a ha)
  refine ⟨floor,base,center,groups,T,H,op,cover,anchors,sectors,inputs,
    atlas,pad,frameAt,cut,smooth,geometry,readers,?_⟩
  intro R χ A hnA hΩ hR hRs hχ hA henergy primal
  exact rotate R χ A hnA hΩ hR hRs hχ hA henergy primal (fun i => frameAt i.val.1) (fun i j => by
    rw [(anchors i).2.2]
    exact smooth i.val.1 j)

#print axioms exists_grouped_registered_window_with_physical_readers
end RegisteredPhysicalReaders

section GraphSeeds
variable {n d m k q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold (𝓘(ℝ,CriticalEmbedding.E n)) ∞ M]

/-- Sectors in the same group use one completed normal seed, built from their common
physical frame and the actual graph columns. -/
theorem grouped_graph_seeds (data : Recipe M m k) (P u : M → Eu d)
    (b : M → Eu (m+1)) (δ : ℝ) (hu : ContMDiff (IM n) (IM d) ∞ u)
    (hb : ContMDiff (IM n) (IM (m+1)) ∞ b) (hi : ∀ x, Function.Injective (mfderiv (IM n) (IM d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → Eu d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=IM n) P x)
    (weight : ∀ i x, |data.weight i x| ≤ 1) (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x)=1)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin (d-n)))
    (frame : M → ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x) :
    let F := referenceGraph u b δ
    let cols := actualGraphColumns data P u b δ hi door v hv
    ∃ seedAt : M → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
      ∀ x₀, recipeInitialColumns names F (seedAt x₀) cols.weak = cols ∧
        (∀ x j, (seedAt x₀ x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j))))).val =
          (graphRegisteredResidual data P u b δ hu hb hi door v hv x
            (frame x₀ x (EuclideanSpace.basisFun (Fin (d-n)) ℝ j))).val) ∧
        (∀ (U : Set M), ContMDiff (IM n) (IM d) ∞ P →
          (∀ x, Function.Injective (mfderiv (IM n) (IM d) P x)) →
          (∀ j, ContMDiffOn (IM n) (IM d) ∞
            (fun x => (frame x₀ x (EuclideanSpace.basisFun (Fin (d-n)) ℝ j)).val) U) →
          ∀ i, ContMDiffOn (IM n) (IM (d+(m+1))) ∞
            (fun x => (seedAt x₀ x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) U) ∧
        ∀ (st : State M (d+(m+1))) (carries : Carries (n:=n) F st) x j,
          recipeCarriedAxes F (seedAt x₀) st carries x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j)))) =
          st.G x (graphRegisteredResidual data P u b δ hu hb hi door v hv x
            (frame x₀ x (EuclideanSpace.basisFun (Fin (d-n)) ℝ j))).val := by
  classical
  intro F cols
  let incl := graphRegisteredResidual data P u b δ hu hb hi door v hv
  have valid := actualGraphColumns_valid data P u b δ hu hb hi door v hv weight unit
  have norm (x) : Orthonormal ℝ (fun h => initialRegisteredAxis cols h x) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i with
    | none =>
      cases j with
      | none => simpa [initialRegisteredAxis,cols] using valid.spare_inner x
      | some j =>
        rw [real_inner_comm]
        simpa [initialRegisteredAxis,cols] using valid.measured_spare j x
    | some i =>
      cases j with
      | none => simpa [initialRegisteredAxis,cols] using valid.measured_spare i x
      | some j => simpa [initialRegisteredAxis,cols] using valid.measured_inner i j x
  have mem (x h) : initialRegisteredAxis cols h x ∈ normalSpace (I:=IM n) F x := by
    cases h with
    | none => exact valid.spare_mem x
    | some i => exact valid.measured_mem i x
  choose seedAt meas pulse rest using fun x₀ : M => exists_registered_split_seed names F cols norm mem
    (fun x => (incl x).comp (frame x₀ x).toLinearIsometry)
  refine ⟨seedAt,?_⟩
  intro x₀
  refine ⟨congrArg₂ (fun f g => InitialColumns.mk f g cols.weak)
    (funext fun i => funext fun x => meas x₀ x i) (funext (pulse x₀)),rest x₀,?_,?_⟩
  · intro U hP hiP smooth i
    obtain ⟨z,rfl⟩ := names.symm.surjective i
    rcases z with i | (⟨⟩ | j)
    · exact (actualPrincipalGraphAxis_contMDiff u b δ hu hb hi i.castSucc).contMDiffOn.congr
        (fun x _ => meas x₀ x i)
    · exact (actualPrincipalGraphAxis_contMDiff u b δ hu hb hi (Fin.last m)).contMDiffOn.congr
        (fun x _ => pulse x₀ x)
    · let S := fun x => normalSpace (I:=IM n) P x
      let L := fun x => normalSpace (I:=IM n) u x
      let B := fun x => actualPolarOperator (L x).starProjection (S x).starProjection
      let ej := EuclideanSpace.basisFun (Fin (d-n)) ℝ j
      let inc := (graphLeft d (m+1)).toContinuousLinearMap
      have hp : ContMDiffOn (IM n) 𝓘(ℝ,Eu d →L[ℝ] Eu d) ∞ B U :=
        contMDiffOn_actualPolarOperator (IM n) _ _ U
          (smooth_immersion_normal_projection (I:=IM n) u hu hi).contMDiffOn
          (smooth_immersion_normal_projection (I:=IM n) P hP hiP).contMDiffOn (fun x _ => door x)
      apply (inc.contMDiff.comp_contMDiffOn (hp.clm_apply (smooth j))).congr
      intro x hx
      rw [rest x₀ x j]
      change (graphRegisteredResidual data P u b δ hu hb hi door v hv x (frame x₀ x ej)).val = _
      rw [graphRegisteredResidual_apply]
      change inc (actualNormalPolarEquiv (L x) (S x) (door x) (frame x₀ x ej)).val =
        inc (actualPolarOperator (L x).starProjection (S x).starProjection (frame x₀ x ej).val)
      rw [← actualNormalPolarEquiv_operator (L x) (S x) (door x)]
      simp [ContinuousLinearMap.comp_apply]
  · intro st carries x j
    change st.G x (seedAt x₀ x _).val = _
    rw [rest]
    rfl
end GraphSeeds

section GroupedFrames
open CriticalEmbedding.Endpoint CriticalEmbedding.Installation.TerminalShapeBudget

private theorem grouped_realized_frame_eq {n d m k q N : ℕ} {M Rest : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
    (hN : d+(m+1)=N) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ)
    (F : M → Eu (d+(m+1))) (cols : InitialColumns M (d+(m+1)) m k)
    (seedAt : M → ∀ x : M, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x)
    (weak : Fin k → M → Eu (d+(m+1)))
    (sameBank : ∀ b : M, recipeInitialColumns names F (seedAt b) weak = cols)
    (r : Fin m → FiniteInstallationFamily.Scale) (height : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (μp : ℝ) (term : FiniteInstallationFamily.Scale)
    (invAt : M → Eu n → M) (cAt : M → Eu n)
    (b₁ b₀ : M) (same : b₁=b₀) :
    let data := strengthRecipe base χ C
    let bank := fun b : M => recipeInitialColumns names F (seedAt b) weak
    let hist := fun b : M => realize (n:=n) data (bank b) F r height rp μp
    let actual := realize (n:=n) data cols F r height rp μp
    let pt := fun (b : M) (y : Eu n) => cAt b+(term:ℝ) • y
    ∀ (valid₁ : (bank b₁).Valid (n:=n) data F)
      (doors₁ : ∀ j≤m, ProjectionDoor (n:=n) (hist b₁ j).F (hist b₁ (j+1)).F)
      (valid₀ : (bank b₀).Valid (n:=n) data F)
      (doors₀ : ∀ j≤m, ProjectionDoor (n:=n) (hist b₀ j).F (hist b₀ (j+1)).F),
    let f₁ : OldFrame n N q := hN ▸ realizedRecipeFrame names base χ C F (seedAt b₁) weak
      r height rp μp (invAt b₁) (pt b₁) valid₁ doors₁
    let f₀ : OldFrame n N q := hN ▸ realizedRecipeFrame names base χ C F (seedAt b₀) weak
      r height rp μp (invAt b₀) (pt b₀) valid₀ doors₀
    f₁=f₀ ∧ f₁.reader C=f₀.reader C ∧ f₁.model C (pt b₁)=f₀.model C (pt b₀) ∧
    hist b₁=actual ∧
      (fun j y => terminalHistoryStrength data (bank b₁) (hist b₁ m) rp (invAt b₁) j (pt b₁ y)) =
      (fun j y => terminalHistoryStrength data cols (actual m) rp (invAt b₀) j (pt b₀ y)) := by
  subst b₁
  intro data bank hist actual pt valid₁ doors₁ valid₀ doors₀ f₁ f₀
  have hb : bank b₀ = cols := sameBank b₀
  have hs : hist b₀ = actual :=
    congrArg (fun cs => realize (n:=n) data cs F r height rp μp) hb
  refine ⟨rfl,rfl,rfl,hs,?_⟩
  rw [hs,hb]

/-- At every observation use a sector over the same base point. Its complete
realized frame, pulse strength and native origin are those of the original
reader, with the same history and graph seed. -/
theorem grouped_realized_frame_on_observation {n d m k q N : ℕ} {M Rest : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M] [T2Space M] [CompactSpace M]
    (A : FiniteJetAtlas (IM n) M) {lo hi : ℝ} (T : NativeCompactMarkAtlas A n lo hi)
    (atlas : BufferedScalarAtlas T.ids n M) (eAt : M → OpenPartialHomeomorph M (Eu n))
    (chartBase : ∀ i:T.ids, atlas.chart i=eAt i.val.1)
    (sectors : ∀ i:T.ids, ∀ x∈atlas.observationBody i,
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ j:T.ids, j.val.1=i.val.1 ∧ (x,v)∈interior (T.core j))
    (hN : d+(m+1)=N) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ)
    (F : M → Eu (d+(m+1))) (cols : InitialColumns M (d+(m+1)) m k)
    (seedAt : M → ∀ x : M, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x)
    (weak : Fin k → M → Eu (d+(m+1)))
    (sameBank : ∀ b, recipeInitialColumns names F (seedAt b) weak=cols)
    (r : Fin m → FiniteInstallationFamily.Scale) (height : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (μp : ℝ) (term : FiniteInstallationFamily.Scale)
    (cAt : M → Eu n) :
    let data := strengthRecipe base χ C
    let bank := fun i:T.ids => recipeInitialColumns names F (seedAt i.val.1) weak
    let hist := fun i:T.ids => realize (n:=n) data (bank i) F r height rp μp
    let actual := realize (n:=n) data cols F r height rp μp
    let inv := fun i:T.ids => ((atlas.chart i).symm : Eu n → M)
    let pt := fun (i:T.ids) (y : Eu n) => cAt i.val.1+(term:ℝ) • y
    ∀ (valid : ∀ i:T.ids, (bank i).Valid (n:=n) data F)
      (doors : ∀ i:T.ids, ∀ j≤m, ProjectionDoor (n:=n) (hist i j).F (hist i (j+1)).F),
    let frame := fun i:T.ids => (hN ▸ realizedRecipeFrame names base χ C F (seedAt i.val.1) weak
      r height rp μp (inv i) (pt i) (valid i) (doors i) : OldFrame n N q)
    let strength := fun (i:T.ids) a y => terminalHistoryStrength data cols (actual m) rp (inv i) a (pt i y)
    ∀ i:T.ids, ∀ x∈atlas.observationBody i,
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ j:T.ids, j.val.1=i.val.1 ∧ (x,v)∈interior (T.core j) ∧
          atlas.chart j=atlas.chart i ∧ pt j=pt i ∧ hist j=actual ∧ frame j=frame i ∧
          (frame j).reader C=(frame i).reader C ∧
          (frame j).model C (pt j)=(frame i).model C (pt i) ∧ strength j=strength i := by
  intro data bank hist actual inv pt valid doors frame strength i x hx v
  obtain ⟨j,baseEq,sector⟩ := sectors i x hx v
  let foot := fun b : M => ((eAt b).symm : Eu n → M)
  have footEq (l : T.ids) : inv l = foot l.val.1 :=
    congrArg (fun e : OpenPartialHomeomorph M (Eu n) => (e.symm : Eu n → M)) (chartBase l)
  have chartEq := (chartBase j).trans ((congrArg eAt baseEq).trans (chartBase i).symm)
  have pointEq : pt j=pt i := congrArg (fun b (y : Eu n) => cAt b+(term:ℝ) • y) baseEq
  obtain ⟨sameFrame,_,_,histEq,_⟩ := grouped_realized_frame_eq hN names base χ C F cols seedAt weak sameBank r height rp μp term foot cAt j.val.1 i.val.1 baseEq (valid j) (doors j) (valid i) (doors i)
  have frames : frame j=frame i := by
    dsimp only [frame]
    rw [footEq j,footEq i]
    exact sameFrame
  refine ⟨j,baseEq,sector,chartEq,pointEq,histEq,frames,congrArg (fun f => f.reader C) frames,?_,?_⟩
  · rw [frames,pointEq]
  · exact congrArg₂ (fun (f : Eu n → M) (p : Eu n → Eu n) => fun (a : Fin (m+1)) (y : Eu n) => terminalHistoryStrength data cols (actual m) rp f a (p y)) (congrArg (fun e : OpenPartialHomeomorph M (Eu n) => (e.symm : Eu n → M)) chartEq) pointEq

end GroupedFrames

section PhysicalMarkLift

private theorem native_real_phase_anchor {Z «ι» : Type*} [TopologicalSpace Z]
    (θ : «ι» → ℝ) (φ : Z → «ι» → ℝ) (x₀ : Z) (cts : ∀ j, ContinuousAt (fun x => φ x j) x₀)
    (realized : ∀ j, (θ j : Real.Angle) = (φ x₀ j : Real.Angle)) :
    let t := fun (x : Z) (j : «ι») => θ j + (φ x j - φ x₀ j)
    t x₀=θ ∧ ContinuousAt t x₀ ∧ ∀ x j, (t x j : Real.Angle) = (φ x j : Real.Angle) := by
  intro t
  refine ⟨funext (fun j => by simp [t]),?_,?_⟩
  · apply continuousAt_pi.mpr
    intro j
    exact continuousAt_const.add ((cts j).sub continuousAt_const)
  · intro x j
    simp only [t,Real.Angle.coe_add,Real.Angle.coe_sub,realized j]
    abel

/-- A continuous real lift of the original physical angle and pulse mark,
anchored at the already selected representative. The decoder is unchanged. -/
theorem native_physical_mark_local_lift
    {n : ℕ} {pos : 0 < n} {E H M X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [TopologicalSpace X] («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ)
    (center : M) (term : ℝ) (x₀ : X) (point : X → M) {lo hi : ℝ}
    (pulse : X → Icc lo hi) (seed : NativeClosedAngleMark n M lo hi)
    (hseed : nativeClosedAngleMark_toPaid seed =
      registeredPhysicalPaidMark «D» raw (point x₀) term (pulse x₀))
    (inChart : point x₀ ∈ (extChartAt I center).source)
    (hm : ContinuousAt point x₀) (hp : ContinuousAt pulse x₀)
    (ha : ∀ i, ContinuousAt
      (fun x => masterSlowMap (fundedTorusAxis n) raw (point x) i / term) x₀) :
    ∃ t : X → HeldChartMark E (n/20), ContinuousAt t x₀ ∧
      t x₀ = nativeLiftCoordinates (I := I) center seed ∧
      ∀ᶠ x in 𝓝 x₀, nativeLiftDecode (I := I) center seed.2.2 (t x) =
        registeredPhysicalPaidMark «D» raw (point x) term (pulse x) := by
  let φ := fun x i => masterSlowMap (fundedTorusAxis n) raw (point x) i / term
  let θ := fun x i => (seed.2.1 i : ℝ) + (φ x i - φ x₀ i)
  have hpt : seed.1 = point x₀ := congrArg (fun p : PaidMark n M lo hi => p.1) hseed
  have hp₀ : seed.2.2 = pulse x₀ :=
    congrArg (fun p : PaidMark n M lo hi => p.2.2) hseed
  have hθ : ∀ i, ((seed.2.1 i : ℝ) : Real.Angle) = (φ x₀ i : Real.Angle) :=
    fun i => congrArg (fun p : PaidMark n M lo hi => p.2.1 i) hseed
  obtain ⟨θ₀,tc,tr⟩ := native_real_phase_anchor (fun i => (seed.2.1 i : ℝ)) φ x₀ ha hθ
  let t : X → HeldChartMark E (n/20) :=
    fun x => (extChartAt I center (point x), θ x, (pulse x : ℝ))
  refine ⟨t, ?_, ?_, ?_⟩
  · have hc := ((continuousOn_extChartAt (I := I) center).continuousAt
      ((isOpen_extChartAt_source (I := I) center).mem_nhds inChart)).comp hm
    exact hc.prodMk (tc.prodMk (continuous_subtype_val.continuousAt.comp hp))
  · change (extChartAt I center (point x₀), θ x₀, (pulse x₀ : ℝ)) =
      (extChartAt I center seed.1, (fun i => (seed.2.1 i : ℝ)), (seed.2.2 : ℝ))
    rw [show θ x₀ = _ from θ₀, ← hpt, ← hp₀]
  · have inside : ∀ᶠ x in 𝓝 x₀, point x ∈ (extChartAt I center).source :=
      hm ((isOpen_extChartAt_source (I := I) center).mem_nhds inChart)
    filter_upwards [inside] with x hx
    change ((extChartAt I center).symm ((extChartAt I center) (point x)),
        (fun i => (θ x i : Real.Angle)), projIcc lo hi (seed.2.2.property.1.trans seed.2.2.property.2) (pulse x : ℝ)) =
      (point x, physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) term
        (point x), pulse x)
    rw [(extChartAt I center).left_inv hx, projIcc_val]
    exact congrArg (fun a : Fin (n/20) → Real.Angle => (point x,a,pulse x))
      (funext (tr x))

end PhysicalMarkLift

section ObservationMarks

/-- Every native outer-cutoff observation has a representative in a sector
over its own physical base. A local real lift stays in that sector's open
domain; it need not stay inside the closed interval of angle representatives. -/
theorem grouped_physical_mark_at_observation
    {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (IM n) ∞ M] [T2Space M] [CompactSpace M]
    («D» : NativeInventory (IM n) M n pos) (raw : «D».Inputs → M → ℝ) {lo hi : ℝ}
    (T : NativeCompactMarkAtlas «D».atlas n lo hi) (atlas : BufferedScalarAtlas T.ids n M)
    (eAt : M → OpenPartialHomeomorph M (Eu n)) (chartBase : ∀ i:T.ids, atlas.chart i=eAt i.val.1)
    (sectors : ∀ i:T.ids, ∀ x∈atlas.observationBody i,
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi,
        ∃ j:T.ids, j.val.1=i.val.1 ∧ (x,v)∈interior (T.core j))
    (cAt : M → Eu n) (s : {r : ℝ // 0<r}) (term : ℝ) (i : T.ids) (z : Eu n)
    (hz : z∈tsupport (atlas.nativeCutoffs (fun l => cAt l.val.1) s i)) :
    let c := fun l:T.ids => cAt l.val.1
    let point := ((atlas.nativeCharts c s i).symm : Eu n → M)
    ∀ (pulse : Eu n → Icc lo hi), ContinuousAt pulse z →
      (∀ k, ContinuousAt (fun y => masterSlowMap (fundedTorusAxis n) raw (point y) k/term) z) →
      ∃ (j : T.ids) (a : HeldChartMark (Eu n) (n/20))
        (t : Eu n → HeldChartMark (Eu n) (n/20)),
        j.val.1=i.val.1 ∧ atlas.chart j=atlas.chart i ∧
        atlas.nativeCharts c s j=atlas.nativeCharts c s i ∧ a∈T.K j ∧
        T.decode j a=registeredPhysicalPaidMark «D» raw (point z) term (pulse z) ∧
        ContinuousAt t z ∧ t z=a ∧
        ∀ᶠ y in 𝓝 z, t y∈T.smoothDomain j ∧
          T.decode j (t y)=registeredPhysicalPaidMark «D» raw (point y) term (pulse y) := by
  classical
  intro c point pulse hp phase
  have phys : c i+(s:ℝ) • z∈tsupport (atlas.cutoff i) := by
    change z∈tsupport (nativeOuterCutoff (atlas.cutoff i) (c i) s) at hz
    rw [nativeOuterCutoff_tsupport] at hz
    exact hz
  have observed : point z∈atlas.observationBody i := ⟨c i+(s:ℝ) • z,phys,rfl⟩
  have inTarget : z∈(atlas.nativeCharts c s i).target :=
    nativeOuterCutoff_support_in_chart (atlas.supportCutoff i) (c i) s hz
  have pointCont : ContinuousAt point z := (atlas.nativeCharts c s i).symm.continuousAt inTarget
  let mark := registeredPhysicalPaidMark «D» raw (point z) term (pulse z)
  obtain ⟨seed,rep⟩ := nativeClosedAngleMark_onto mark
  have foot : seed.1=point z := congrArg (fun p : PaidMark n M lo hi => p.1) rep
  obtain ⟨j,sameBase,sector⟩ := sectors i (point z) observed seed.2
  have inCore : seed∈T.core j := by
    change (seed.1,seed.2)∈T.core j
    rw [foot]
    exact interior_subset sector
  let a := nativeLiftCoordinates (I:=IM n) (T.center j:M) seed
  have inK : a∈T.K j := ⟨seed,inCore,rfl⟩
  have inChart : point z∈(extChartAt (IM n) (T.center j:M)).source := foot ▸ T.source j seed inCore
  have paid : T.decode j a=mark :=
    (nativeLiftDecode_coordinates (I:=IM n) (T.center j:M) j.val.2.2 seed (T.source j seed inCore)).trans rep
  obtain ⟨t,tc,at₀,decoded⟩ := native_physical_mark_local_lift «D» raw (T.center j:M) term z point
    pulse seed rep inChart pointCont hp phase
  have charts : atlas.chart j=atlas.chart i :=
    (chartBase j).trans ((congrArg eAt sameBase).trans (chartBase i).symm)
  have centers : c j=c i := congrArg cAt sameBase
  have nativeCharts : atlas.nativeCharts c s j=atlas.nativeCharts c s i := by
    change nativeChart (atlas.chart j) (c j) s=nativeChart (atlas.chart i) (c i) s
    rw [charts,centers]
  have lifted : ∀ᶠ y in 𝓝 z, t y∈T.smoothDomain j :=
    tc ((T.smoothDomain_open j).mem_nhds (by rw [at₀]; exact T.K_subset_smoothDomain j inK))
  have decoded' : ∀ᶠ y in 𝓝 z,
      T.decode j (t y)=registeredPhysicalPaidMark «D» raw (point y) term (pulse y) := decoded
  refine ⟨j,a,t,sameBase,charts,nativeCharts,inK,paid,tc,at₀,?_⟩
  filter_upwards [lifted,decoded'] with y hy eq
  exact ⟨hy,eq⟩

end ObservationMarks

end CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
end

