import CriticalEmbedding.Coefficients.RegularProjectedIncidence

/-! The local residual at a regular projector mark defines the full
projected discriminant. Compactness of the real marked space excludes
zeros outside the chosen chart at all nearby parameters. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

open Set Function Filter Module Manifold
open scoped Topology Classical ContDiff

section CompactFiber

variable {P Z K : Type*} [TopologicalSpace P] [TopologicalSpace Z] [TopologicalSpace K] [CompactSpace K]

/-- A closed incidence with compact marking localizes uniformly in the
original parameter once its fiber at the center has only the chosen mark. -/
theorem concentrate_unique_mark (R : Set (P×K)) (closedR : IsClosed R) (a : P) (k : K)
    (single : ∀ q,(a,q)∈R → q=k) {good : P×K → Prop} (near : ∀ᶠ y in 𝓝 (a,k),good y) :
    ∀ᶠ p in 𝓝 a,∀ q,(p,q)∈R → good (p,q) := by
  obtain ⟨U,inside,openU,center⟩ := mem_nhds_iff.mp near
  let bad := Prod.fst '' (R∩Uᶜ)
  have closed : IsClosed bad := isClosedMap_fst_of_compactSpace _ (closedR.inter openU.isClosed_compl)
  have out : a∈badᶜ := by
    rintro ⟨⟨p,q⟩,⟨hit,miss⟩,eq⟩
    change p=a at eq
    subst p
    apply miss
    rw [single q hit]
    exact center
  filter_upwards [closed.isOpen_compl.mem_nhds out] with p hp
  intro q hq
  apply inside
  by_contra miss
  exact hp ⟨(p,q),⟨hq,miss⟩,rfl⟩

/-- Descent from an implicit marked graph to the entire discriminant.
Every nearby marked zero is the one produced by the local section. -/
theorem descend_projected_germ {F : Type*} [Zero F] (R : Set (P×K)) (closedR : IsClosed R)
    (a : P) (k : K) (single : ∀ q,(a,q)∈R → q=k) (e : OpenPartialHomeomorph Z K) (covered : k∈e.target)
    (m : P → Z) (res : P → F)
    (graph : ∀ᶠ q in 𝓝 (a,e.symm k),(q.1,e q.2)∈R ↔ q.2=m q.1 ∧ res q.1=0)
    («section» : ∀ᶠ p in 𝓝 a,(p,e (m p))∈R ↔ res p=0) :
    ∀ᶠ p in 𝓝 a,((∃ q,(p,q)∈R) ↔ res p=0) ∧ ∀ q,(p,q)∈R → q=e (m p) := by
  have sndAt : ContinuousAt (Prod.snd : P×K → K) (a,k) := continuous_snd.continuousAt
  have inverseAt : ContinuousAt (fun y : P×K => e.symm y.2) (a,k) :=
    ContinuousAt.comp (f := Prod.snd) (g := fun q : K => e.symm q) (x := (a,k))
      (e.symm.continuousAt covered) sndAt
  have lift : ContinuousAt (fun y : P×K => (y.1,e.symm y.2)) (a,k) :=
    continuous_fst.continuousAt.prodMk inverseAt
  have window : ∀ᶠ y : P×K in 𝓝 (a,k), y.2∈e.target :=
    sndAt.tendsto (e.open_target.mem_nhds covered)
  have localGraph : ∀ᶠ y : P×K in 𝓝 (a,k),(y∈R → y.2=e (m y.1) ∧ res y.1=0) := by
    filter_upwards [window,lift.tendsto graph] with y hy eq
    intro hit
    have found := eq.mp (show (y.1,e (e.symm y.2))∈R by rw [e.right_inv hy]; exact hit)
    exact ⟨(e.right_inv hy).symm.trans (congrArg e found.1),found.2⟩
  have all : ∀ᶠ p in 𝓝 a,∀ q,(p,q)∈R → q=e (m p) ∧ res p=0 := by
    filter_upwards [concentrate_unique_mark R closedR a k single localGraph] with p hp
    exact fun q hit => hp q hit hit
  filter_upwards [all,«section»] with p hp hs
  refine ⟨⟨?_,fun h => ⟨e (m p),hs.mpr h⟩⟩,?_⟩
  · rintro ⟨q,hq⟩
    exact (hp q hq).2
  · intro q hq
    exact (hp q hq).1

end CompactFiber

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}
local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance projectiveDiscriminantChartCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi)
local notation "Root" => fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Model" => Equatorial.ProjectorModel n (n-1)

local notation "Marks" => Equatorial.ProjectiveMark (E := Nrm x) z.oldRows
local notation "Roots" => rootSet (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Reg" => Regular (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Disc" => discriminant (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "unique" => uniqueMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse

/-- The original record, with an arbitrary angular lift and nonzero left
normal, records the same equation as the compactly marked root set. -/
theorem mem_leftRecord_iff (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Par) (v : Ang) (l : Nrm x) (hl : l≠0) :
    (a,Equatorial.leftRecord z.oldRows (fun i => (v i : Real.Angle)) l hl)∈Roots ↔ Root a (v,l) := by
  rw [mem_rootSet_iff (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse]
  constructor
  · rintro ⟨q,hq,eq⟩
    have angles : (fun i => ((angleUnitRepresentative q).1 i : Real.Angle))=(fun i => (v i : Real.Angle)) :=
      congrArg (fun m : Marks => m.val.1) eq
    have line : Equatorial.lineMap (q.2:Nrm x)=Equatorial.lineMap l := congrArg (fun m : Marks => m.val.2.1) eq
    have sp : Submodule.span ℝ {(q.2:Nrm x)}=Submodule.span ℝ {l} := by
      exact (Equatorial.lineMap_range (q.2:Nrm x) (Equatorial.left_ne_zero q.2)).symm.trans
        ((congrArg (fun T : Nrm x →L[ℝ] Nrm x => T.range) line).trans (Equatorial.lineMap_range l hl))
    have mem : l∈Submodule.span ℝ {(q.2:Nrm x)} := by
      rw [sp]
      exact Submodule.subset_span (Set.mem_singleton l)
    obtain ⟨s,he⟩ := Submodule.mem_span_singleton.mp mem
    have nonzero : s≠0 := by intro zero; exact hl (by rw [← he,zero,zero_smul])
    have lifted : Root a (v,(q.2:Nrm x)) := (fixedSlowRoot_congr_lift (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
      hf hs v angles).mp hq
    have scaled : Root a (v,s•(q.2:Nrm x)) := (fixedSlowRoot.rescale_left (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse nonzero).mpr lifted
    simpa only [he] using scaled
  · intro hit
    obtain ⟨q,angles,scale⟩ := exists_angleUnitRepresentative (f := f) x v l hl
    have lift : Root a ((angleUnitRepresentative q).1,l) := (fixedSlowRoot_congr_lift (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
      hf hs (angleUnitRepresentative q).1 angles.symm).mp hit
    have unit : Root a (angleUnitRepresentative q) := by
      change Root a ((angleUnitRepresentative q).1,(angleUnitRepresentative q).2)
      rw [scale]
      exact (fixedSlowRoot.rescale_left (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
        (inv_ne_zero (norm_ne_zero_iff.mpr hl))).mpr lift
    refine ⟨q,unit,Subtype.ext ?_⟩
    change Equatorial.record z.oldRows (fun i => ((angleUnitRepresentative q).1 i : Real.Angle))
      (angleUnitRepresentative q).2=_
    rw [angles,scale]
    exact Equatorial.record_scale_left (n := n) (M := M) (f := f) x z.oldRows v ‖l‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr hl)) l hl

/-- A regular discriminant parameter admits a residual on the original
ambient parameter space. In the whole neighborhood every failed
compression has the same projected mark obtained from its implicit
smooth extension. The marked extension also exists off the zero set. -/
theorem original_discriminant_projector_with_frame (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Disc) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a.val.val i x).toLinearMap.range) :
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (k : Model)
        (G : RegularProjectionGerm (fun y : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
          seed D raw z sf ds b lo hi x pulse
          y.1 fr (Equatorial.normalizedMarkLift basis d₀.pivot y.2)) a.val.val k),
      (∃ U : Set Host,IsOpen U ∧ (extChartAt Iₘ x x,k.1,pulse.val)∈U ∧
        (∀ t,ContDiffOn ℝ ∞ (fr t) U) ∧ ∀ y∈U,LinearIndependent ℝ (fun t => fr t y) ∧
          Submodule.span ℝ (range fun t => fr t y)=(nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (code := code) b x D raw z m ρ θ d ds δ C ε y).toLinearMap.ker) ∧
      k∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source ∧
      Equatorial.chartMark z.oldRows basis d₀.pivot k=unique a ∧
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧
      (∀ᶠ p in 𝓝 a.val.val,
        (G.mark p∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source) ∧
        ((∃ v : Ang,¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
          seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)) ↔
          G.residual p=0) ∧
        ∀ q : Marks,(p,q)∈Roots → q=Equatorial.chartMark z.oldRows basis d₀.pivot (G.mark p)) ∧
      (∀ᶠ p in 𝓝 a.val,p∈Disc ↔ G.residual p.val=0) ∧
      ∃ O : Set Par, IsOpen O ∧ a.val.val∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
        ∀ p∈O,Surjective (fderiv ℝ G.residual p) ∧
          G.mark p∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source ∧
          ((∃ v : Ang,¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
          seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)) ↔
            G.residual p=0) ∧ ∀ q : Marks,(p,q)∈Roots → q=Equatorial.chartMark z.oldRows basis d₀.pivot (G.mark p) := by
  have dim := referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hiRef
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x) dim
  let k₀ := unique a
  obtain ⟨d₀,hd⟩ := Equatorial.originalProjectorChart_covers z.oldRows basis k₀
  let e := Equatorial.originalProjectorChart z.oldRows basis d₀
  let k := e.symm k₀
  have kSrc : k∈e.source := e.map_target hd
  have kEq : e k=k₀ := e.right_inv hd
  have equiv (p : Par) (v : Model) : (p,e v)∈Roots ↔ Root p (Equatorial.normalizedMarkLift basis d₀.pivot v) :=
    mem_leftRecord_iff (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse hf hs
      p v.1 (Equatorial.chartLeft basis d₀.pivot v.2) (Equatorial.chartLeft_ne basis d₀.pivot v.2)
  have root : Root a.val.val (Equatorial.normalizedMarkLift basis d₀.pivot k) := by
    apply (equiv a.val.val k).mp
    rw [kEq]
    exact uniqueMark_graph (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a
  obtain ⟨fr,G,held,normal,graph,onSection,Us,hUs,atUs,smM,smG,ongoing⟩ := NativeOptionalFramesOn.regular_projected_root_with_frame (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse hn κ frames basis d₀.pivot a.val.val k rank a.val.property root
  have closedRoots : IsClosed Roots := rootSet_closed (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse κ frames
  have all := descend_projected_germ Roots closedRoots a.val.val k₀
    (uniqueMark_unique (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a) e hd G.mark G.residual
    (graph.mono fun q hq => (equiv q.1 q.2).trans hq) (onSection.mono fun p hp => (equiv p _).trans hp)
  have markIn : G.mark a.val.val∈e.source := G.mark_at.symm ▸ kSrc
  have window : ∀ᶠ p in 𝓝 a.val.val,G.mark p∈e.source :=
    G.mark_smooth.continuousAt.tendsto (e.open_source.mem_nhds markIn)
  have uniform : ∀ᶠ p in 𝓝 a.val.val,
      G.mark p∈e.source ∧
      ((∃ v : Ang,¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
          seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)) ↔
        G.residual p=0) ∧ ∀ q : Marks,(p,q)∈Roots → q=e (G.mark p) := by
    filter_upwards [window,all] with p hw h
    exact ⟨hw,(rootSet_nonempty_iff (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse hf hs p).symm.trans h.1,h.2⟩
  refine ⟨basis,d₀,fr,k,G,held,kSrc,kEq,normal,uniform,?_,?_⟩
  · have forget : ContinuousAt (fun p : Reg => p.val) a.val := continuous_subtype_val.continuousAt
    filter_upwards [forget.tendsto all] with p hp
    constructor
    · intro inDisc
      let retained : Disc := ⟨p,inDisc⟩
      exact hp.1.mp ⟨unique retained,uniqueMark_graph (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (f := f) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse retained⟩
    · intro zero
      obtain ⟨q,hq⟩ := hp.1.mpr zero
      exact ⟨⟨(p,q),hq⟩,rfl⟩
  · obtain ⟨U,inside,op,atU⟩ := mem_nhds_iff.mp uniform
    exact ⟨Us∩U,hUs.inter op,⟨atUs,atU⟩,smM.mono inter_subset_left,smG.mono inter_subset_left,
      fun p hp => ⟨ongoing p hp.1,inside hp.2⟩⟩

theorem original_discriminant_projector_chart_open (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Disc) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a.val.val i x).toLinearMap.range) :
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (k : Model)
        (G : RegularProjectionGerm (fun y : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
          seed D raw z sf ds b lo hi x pulse
          y.1 fr (Equatorial.normalizedMarkLift basis d₀.pivot y.2)) a.val.val k),
      k∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source ∧
      Equatorial.chartMark z.oldRows basis d₀.pivot k=unique a ∧
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧
      (∀ᶠ p in 𝓝 a.val.val,
        (G.mark p∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source) ∧
        ((∃ v : Ang,¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
          seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)) ↔
          G.residual p=0) ∧
        ∀ q : Marks,(p,q)∈Roots → q=Equatorial.chartMark z.oldRows basis d₀.pivot (G.mark p)) ∧
      (∀ᶠ p in 𝓝 a.val,p∈Disc ↔ G.residual p.val=0) ∧
      ∃ O : Set Par, IsOpen O ∧ a.val.val∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
        ∀ p∈O,Surjective (fderiv ℝ G.residual p) ∧
          G.mark p∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source ∧
          ((∃ v : Ang,¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
          seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)) ↔
            G.residual p=0) ∧ ∀ q : Marks,(p,q)∈Roots → q=Equatorial.chartMark z.oldRows basis d₀.pivot (G.mark p) := by
  obtain ⟨basis,d₀,fr,k,G,_,data⟩ := original_discriminant_projector_with_frame (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse hn hiRef κ frames hf hs a rank
  exact ⟨basis,d₀,fr,k,G,data⟩

theorem original_discriminant_projector_chart (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Disc) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a.val.val i x).toLinearMap.range) :
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (k : Model)
        (G : RegularProjectionGerm (fun y : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
          seed D raw z sf ds b lo hi x pulse
          y.1 fr (Equatorial.normalizedMarkLift basis d₀.pivot y.2)) a.val.val k),
      k∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source ∧
      Equatorial.chartMark z.oldRows basis d₀.pivot k=unique a ∧
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧
      (∀ᶠ p in 𝓝 a.val.val,
        (G.mark p∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source) ∧
        ((∃ v : Ang,¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
          seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)) ↔
          G.residual p=0) ∧
        ∀ q : Marks,(p,q)∈Roots → q=Equatorial.chartMark z.oldRows basis d₀.pivot (G.mark p)) ∧
      (∀ᶠ p in 𝓝 a.val,p∈Disc ↔ G.residual p.val=0) := by
  obtain ⟨basis,d₀,fr,k,G,hk,hm,dim,all,localDisc,_⟩ := original_discriminant_projector_chart_open (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse hn hiRef κ frames hf hs a rank
  exact ⟨basis,d₀,fr,k,G,hk,hm,dim,all,localDisc⟩

#print axioms original_discriminant_projector_chart_open
#print axioms descend_projected_germ
#print axioms mem_leftRecord_iff
#print axioms original_discriminant_projector_chart

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

