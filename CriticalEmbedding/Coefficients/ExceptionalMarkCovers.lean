import CriticalEmbedding.Coefficients.OriginalProjectiveMarks

/-! Projecting the nominated root covers to the actual energy product, or
retaining their original first mark, gives the two absolute codimension
bounds on each finite projective chart. -/
noncomputable section
open Set Bundle Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "restoredBase₀" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds restoredBase₀ ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "root" => originalNominatedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c
local notation "direction" => originalNominatedDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c

/-- Countably many smooth Euclidean charts of the requested dimensions.
The image of every chart must actually lie in the indicated target. -/
def smoothImagesIn {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (src target : Set T) (fee : ℕ → Prop) : Prop :=
  ∃ a : Set (Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → T)),a.Countable ∧
    (∀ e∈a,fee e.1 ∧ IsOpen e.2.1 ∧ ContDiffOn ℝ ∞ e.2.2 e.2.1 ∧ e.2.2 '' e.2.1⊆target) ∧
    src⊆⋃ e∈a,e.2.2 '' e.2.1

theorem smoothImagesIn.mono {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {s t u v : Set T} {p q : ℕ → Prop} (h : smoothImagesIn s t p) (hs : u⊆s) (ht : t⊆v) (H : ∀ k,p k → q k) :
    smoothImagesIn u v q := by
  obtain ⟨a,ha,cover,includes⟩ := h
  exact ⟨a,ha,fun e he => ⟨H _ (cover e he).1,(cover e he).2.1,(cover e he).2.2.1,(cover e he).2.2.2.trans ht⟩,hs.trans includes⟩

theorem smoothImagesIn.iUnion {T I : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [Countable I]
    {s : I → Set T} {t : Set T} {fee : ℕ → Prop} (h : ∀ i,smoothImagesIn (s i) t fee) :
    smoothImagesIn (⋃ i,s i) t fee := by
  choose a ha hg hcover using h
  refine ⟨⋃ i,a i,Set.countable_iUnion ha,?_,?_⟩
  · intro e he
    obtain ⟨i,he⟩ := mem_iUnion.mp he
    exact hg i e he
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨e,he,mem⟩ := mem_iUnion₂.mp (hcover i hi)
    exact mem_iUnion₂.mpr ⟨e,mem_iUnion.mpr ⟨i,he⟩,mem⟩

private theorem project_chart_family {T Z A : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (s : Set Z) (t : Set T) (good : Set Z) (openGood : IsOpen good)
    [Countable A] (dim : A → ℕ) (D : ∀ i,Set (Fin (dim i) → ℝ)) (g : ∀ i,(Fin (dim i) → ℝ) → Z)
    (fee : ℕ → Prop) (cost : ∀ i,fee (dim i)) (op : ∀ i,IsOpen (D i)) (sm : ∀ i,ContDiffOn ℝ ∞ (g i) (D i))
    (cover : s⊆⋃ i,g i '' D i) (live : s⊆good) (pr : Z → T) (smooth : ContDiff ℝ ∞ pr)
    (land : ∀ i y,y∈g i '' D i → y∈good → pr y∈t) : smoothImagesIn (pr '' s) t fee := by
  let domains i := D i ∩ g i ⁻¹' good
  let entry (i : A) : Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → T) := ⟨dim i,domains i,pr ∘ g i⟩
  refine ⟨Set.range entry,Set.countable_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨cost i,(sm i).continuousOn.isOpen_inter_preimage (op i) openGood,
      smooth.comp_contDiffOn ((sm i).mono inter_subset_left),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact land i _ ⟨y,hy.1,rfl⟩ hy.2
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,y,hy,eq⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion₂.mpr ⟨entry i,mem_range_self i,y,⟨hy,by change g i y ∈ good; rw [eq]; exact live hx⟩,congrArg pr eq⟩

section Open

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def allFourRankThree (a : FourColumnFamily n V) : Prop := ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (a i)).range

theorem isOpen_allFourRankThree (n : ℕ) : IsOpen {a : FourColumnFamily n V | allFourRankThree a} := by
  let D := EuclideanSpace.basisFun (Fin 4) ℝ
  let b := Module.finBasis ℝ V
  let coord : EnergyColumnSpace V →L[ℝ] Matrix (Fin (Module.finrank ℝ V)) (Fin 4) ℝ :=
    ((LinearMap.toMatrix D.toBasis b).toLinearMap.comp energyColumnEquiv.symm.toLinearMap).toContinuousLinearMap
  have eq (a : FourColumnFamily n V) (i) : (coord (a i)).rank=Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (a i)).range := by
    change (LinearMap.toMatrix D.toBasis b ((energyColumnEquiv (V := V)).symm (a i))).rank=_
    rw [Matrix.rank_eq_finrank_range_toLin _ b D.toBasis,Matrix.toLin_toMatrix]
  rw [show {a : FourColumnFamily n V | allFourRankThree a} = ⋂ i,{a | 3≤(coord (a i)).rank} by ext a; simp [allFourRankThree,eq]]
  exact isOpen_iInter_of_finite fun i => openRealLowerRank _ (coord.continuous.comp (continuous_apply i)) 3

end Open

/-- Smooth marking families already in chart coordinates may be projected
both to the parameter and to the retained true first mark. The latter
image is supported entirely in the rank-three nonpolar first incidence. -/
theorem project_original_root_charts {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (R : OldLine n → ℝ) (base : X → P) (hbase : ContDiff ℝ ∞ base) (pol : P → Pol)
    (v : X → Ang) (l : X → Nrm x) (hv : ContDiff ℝ ∞ v) (hl : ContDiff ℝ ∞ l)
    (S : Set (HostCoeffs × X)) (live : ∀ t∈S,allFourRankThree t.1 ∧ l t.2≠0)
    (A : Type*) [Countable A] (dim : A → ℕ) (W : ∀ i,Set (Fin (dim i) → ℝ)) (g : ∀ i,(Fin (dim i) → ℝ) → HostCoeffs × X)
    (fee : ℕ → Prop) (bounds : ∀ i,fee (dim i) ∧ IsOpen (W i) ∧ ContDiffOn ℝ ∞ (g i) (W i) ∧
      ∀ t∈g i '' W i,(∀ j,‖t.1 j‖^2=(R j)^2) ∧ root (v t.2) (l t.2) (pol (base t.2)) t.1) (inside : S⊆⋃ i,g i '' W i) :
    let H (t : HostCoeffs × X) := (t.1,base t.2)
    let J (t : HostCoeffs × X) := (H t,v t.2,l t.2)
    let good : Set (HostCoeffs × P) := {y | allFourRankThree y.1 ∧ ∀ j,‖y.1 j‖^2=(R j)^2}
    smoothImagesIn (H '' S) good fee ∧ smoothImagesIn (J '' S)
      {y | y.1∈good ∧ y.2.2≠0 ∧ root y.2.1 y.2.2 (pol y.1.2) y.1.1} fee := by
  intro H J good
  let O : Set (HostCoeffs × X) := {t | allFourRankThree t.1} ∩ {t | l t.2≠0}
  have openO : IsOpen O := ((isOpen_allFourRankThree n).preimage continuous_fst).inter
    (isOpen_ne_fun (hl.continuous.comp continuous_snd) continuous_const)
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk (hbase.comp contDiff_snd)
  have hJ : ContDiff ℝ ∞ J := hH.prodMk ((hv.comp contDiff_snd).prodMk (hl.comp contDiff_snd))
  have project := project_chart_family S (good) O openO dim W g fee (fun i => (bounds i).1)
    (fun i => (bounds i).2.1) (fun i => (bounds i).2.2.1) inside live H hH
  constructor
  · exact project (fun i t ht hO => ⟨hO.1,((bounds i).2.2.2 t ht).1⟩)
  · apply project_chart_family S _ O openO dim W g fee (fun i => (bounds i).1)
      (fun i => (bounds i).2.1) (fun i => (bounds i).2.2.1) inside live J hJ
    intro i t ht hO
    exact ⟨⟨hO.1,((bounds i).2.2.2 t ht).1⟩,hO.2,((bounds i).2.2.2 t ht).2⟩

section Cases

abbrev RootChartCase (p h : ℕ) := (Fin h × Fin h) ⊕ (Fin h ⊕ (Fin h × Fin p))

def RootChartCoordinates {p h : ℕ} (c : RootChartCase p h) : Type :=
  match c with
  | .inl (j,k) => ((Fin p → ℝ) × PencilWitnessCoordinates j) × ((Fin p → ℝ) × PencilWitnessCoordinates k)
  | .inr (.inl j) => ((Fin p → ℝ) × (Fin p → ℝ)) × PencilWitnessCoordinates j
  | .inr (.inr (j,k)) => ((Fin p → ℝ) × PencilWitnessCoordinates j) × (PencilWitnessCoordinates k × PencilWitnessCoordinates j)

@[reducible] private local instance rootChartNorm {p h} (c : RootChartCase p h) : NormedAddCommGroup (RootChartCoordinates c) :=
  match c with
  | .inl (j,k) => inferInstanceAs (NormedAddCommGroup (((Fin p → ℝ) × PencilWitnessCoordinates j) × ((Fin p → ℝ) × PencilWitnessCoordinates k)))
  | .inr (.inl j) => inferInstanceAs (NormedAddCommGroup (((Fin p → ℝ) × (Fin p → ℝ)) × PencilWitnessCoordinates j))
  | .inr (.inr (j,k)) => inferInstanceAs (NormedAddCommGroup (((Fin p → ℝ) × PencilWitnessCoordinates j) × (PencilWitnessCoordinates k × PencilWitnessCoordinates j)))
@[reducible] private local instance rootChartNS {p h} (c : RootChartCase p h) : NormedSpace ℝ (RootChartCoordinates c) :=
  match c with
  | .inl (j,k) => inferInstanceAs (NormedSpace ℝ (((Fin p → ℝ) × PencilWitnessCoordinates j) × ((Fin p → ℝ) × PencilWitnessCoordinates k)))
  | .inr (.inl j) => inferInstanceAs (NormedSpace ℝ (((Fin p → ℝ) × (Fin p → ℝ)) × PencilWitnessCoordinates j))
  | .inr (.inr (j,k)) => inferInstanceAs (NormedSpace ℝ (((Fin p → ℝ) × PencilWitnessCoordinates j) × (PencilWitnessCoordinates k × PencilWitnessCoordinates j)))
private local instance rootChartFD {p h} (c : RootChartCase p h) : FiniteDimensional ℝ (RootChartCoordinates c) :=
  match c with
  | .inl (j,k) => inferInstanceAs (FiniteDimensional ℝ (((Fin p → ℝ) × PencilWitnessCoordinates j) × ((Fin p → ℝ) × PencilWitnessCoordinates k)))
  | .inr (.inl j) => inferInstanceAs (FiniteDimensional ℝ (((Fin p → ℝ) × (Fin p → ℝ)) × PencilWitnessCoordinates j))
  | .inr (.inr (j,k)) => inferInstanceAs (FiniteDimensional ℝ (((Fin p → ℝ) × PencilWitnessCoordinates j) × (PencilWitnessCoordinates k × PencilWitnessCoordinates j)))

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {p h : ℕ}

def firstRootChart (basis : Module.Basis (Fin h) ℝ V') (c : RootChartCase p h) :
    RootChartCoordinates c → (Fin p → ℝ) × V' :=
  match c with
  | .inl (j,_) => fun a => (a.1.1,projectiveLeftChart basis j a.1.2)
  | .inr (.inl j) => fun a => (a.1.1,projectiveLeftChart basis j a.2)
  | .inr (.inr (j,_)) => fun a => (a.1.1,projectiveLeftChart basis j a.1.2)

def secondRootChart (basis : Module.Basis (Fin h) ℝ V') (c : RootChartCase p h) :
    RootChartCoordinates c → (Fin p → ℝ) × V' :=
  match c with
  | .inl (_,k) => fun a => (a.2.1,projectiveLeftChart basis k a.2.2)
  | .inr (.inl j) => fun a => (a.1.2,projectiveLeftChart basis j a.2)
  | .inr (.inr (j,k)) => fun a => (normalizedPencilCoefficients k a.2.1,projectiveLeftVelocity basis j a.2.2)

theorem physical_rootChart_smooth (basis : Module.Basis (Fin h) ℝ V') (c : RootChartCase p h) :
    ContDiff ℝ ∞ (firstRootChart basis c) ∧ ContDiff ℝ ∞ (secondRootChart basis c) := by
  rcases c with ⟨j,k⟩ | (j | ⟨j,k⟩) <;>
    dsimp only [firstRootChart,secondRootChart,RootChartCoordinates,rootChartNorm,rootChartNS]
  · exact ⟨(contDiff_fst.comp contDiff_fst).prodMk ((projectiveLeftChart_smooth basis j).comp (contDiff_snd.comp contDiff_fst)),
      (contDiff_fst.comp contDiff_snd).prodMk ((projectiveLeftChart_smooth basis k).comp (contDiff_snd.comp contDiff_snd))⟩
  · exact ⟨(contDiff_fst.comp contDiff_fst).prodMk ((projectiveLeftChart_smooth basis j).comp contDiff_snd),
      (contDiff_snd.comp contDiff_fst).prodMk ((projectiveLeftChart_smooth basis j).comp contDiff_snd)⟩
  · exact ⟨(contDiff_fst.comp contDiff_fst).prodMk ((projectiveLeftChart_smooth basis j).comp (contDiff_snd.comp contDiff_fst)),
      ((contDiff_normalizedPencilCoefficients k).comp (contDiff_fst.comp contDiff_snd)).prodMk
        ((projectiveLeftVelocity_smooth basis j).comp (contDiff_snd.comp contDiff_snd))⟩

def markCase_isMixed (c : RootChartCase p h) : Bool := match c with | .inr (.inr _) => true | _ => false
def markCase_shared (c : RootChartCase p h) : Bool := match c with | .inr (.inl _) => true | _ => false

theorem rootChart_fee (hn : 100≤n) (c : RootChartCase (n/20) (n-1)) :
    Module.finrank ℝ (RootChartCoordinates c)+(n+6) ≤ (2*n-1)+(if markCase_shared c then 2*(n/20)+9 else 2*n-1) := by
  rcases c with ⟨j,k⟩ | (j | ⟨j,k⟩)
  · change Module.finrank ℝ (((Fin (n/20) → ℝ) × PencilWitnessCoordinates j) × ((Fin (n/20) → ℝ) × PencilWitnessCoordinates k))+(n+6) ≤ (2*n-1)+(2*n-1)
    simp only [Module.finrank_prod,Module.finrank_fin_fun,pencilWitnessCoordinates_finrank]
    omega
  · change Module.finrank ℝ (((Fin (n/20) → ℝ) × (Fin (n/20) → ℝ)) × PencilWitnessCoordinates j)+(n+6) ≤ (2*n-1)+(2*(n/20)+9)
    simp only [Module.finrank_prod,Module.finrank_fin_fun,pencilWitnessCoordinates_finrank]
    omega
  · change Module.finrank ℝ (((Fin (n/20) → ℝ) × PencilWitnessCoordinates j) × (PencilWitnessCoordinates k × PencilWitnessCoordinates j))+(n+6) ≤ (2*n-1)+(2*n-1)
    simp only [Module.finrank_prod,Module.finrank_fin_fun,pencilWitnessCoordinates_finrank]
    omega

end Cases

section Physical

attribute [local instance] rootChartNorm rootChartNS rootChartFD

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option Elab.async false

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Case" => RootChartCase (n/20) (n-1)

def originalMarkCaseSet (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pol : P →L[ℝ] Pol) (R : OldLine n → ℝ) (c₀ : Case) : Set (HostCoeffs × (P × RootChartCoordinates c₀)) :=
  let m₀ := firstRootChart basis c₀
  let m₁ := secondRootChart basis c₀
  if markCase_isMixed c₀ then
    {a | (∀ i,‖a.1 i‖^2=(R i)^2) ∧ allFourRankThree a.1 ∧ (m₀ a.2.2).2≠0 ∧ (m₁ a.2.2).1≠0 ∧
      root (m₀ a.2.2).1 (m₀ a.2.2).2 (pol a.2.1) a.1 ∧
      direction (m₀ a.2.2).1 (m₁ a.2.2).1 (m₀ a.2.2).2 (m₁ a.2.2).2 (pol a.2.1) a.1}
  else
    {a | (∀ i,‖a.1 i‖^2=(R i)^2) ∧ allFourRankThree a.1 ∧ (m₀ a.2.2).2≠0 ∧
      (if markCase_shared c₀ then (m₁ a.2.2).2=(m₀ a.2.2).2 ∧ AngleLift (m₀ a.2.2).1≠AngleLift (m₁ a.2.2).1
        else (m₁ a.2.2).2∉Submodule.span ℝ {(m₀ a.2.2).2}) ∧
      root (m₀ a.2.2).1 (m₀ a.2.2).2 (pol a.2.1) a.1 ∧ root (m₁ a.2.2).1 (m₁ a.2.2).2 (pol a.2.1) a.1}

def exceptionalParameterImages (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pol : P →L[ℝ] Pol) (R : OldLine n → ℝ) : Set (HostCoeffs × P) :=
  ⋃ j : Case,(fun t : HostCoeffs × (P × RootChartCoordinates j) => (t.1,t.2.1)) '' originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R j

def exceptionalFirstMarkImages (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pol : P →L[ℝ] Pol) (R : OldLine n → ℝ) : Set ((HostCoeffs × P) × Mark) :=
  ⋃ j : Case,(fun t : HostCoeffs × (P × RootChartCoordinates j) => ((t.1,t.2.1),firstRootChart basis j t.2.2)) '' originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R j

/-- In the parameter space the cover costs at least n+6 dimensions. In
the retained first incidence its codimension drops exactly by the first
incidence codimension n+1−p. The radius and the finite polynomial space
are common to all pivot charts and all three types of exceptional mark. -/
theorem original_exceptional_chart_covers
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pol : P →L[ℝ] Pol) (R : OldLine n → ℝ)
    (hn : 100≤n) (hR : ∀ i,0<R i) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    let full := Module.finrank ℝ HostCoeffs+Module.finrank ℝ P
    let cod := n+1-n/20
    let good : Set (HostCoeffs × P) := {y | allFourRankThree y.1 ∧ ∀ j,‖y.1 j‖^2=(R j)^2}
    let J : Set ((HostCoeffs × P) × Mark) := {y | y.1∈good ∧ y.2.2≠0 ∧ root y.2.1 y.2.2 (pol y.1.2) y.1.1}
    smoothImagesIn (exceptionalParameterImages (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R)
      good (fun k => k+Fintype.card (OldLine n)+(n+6)≤full) ∧
    smoothImagesIn (exceptionalFirstMarkImages (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R)
      J (fun k => k+(n+6-cod)+Fintype.card (OldLine n)+cod≤full) := by
  intro full cod good J
  let fee (k : ℕ) := k+Fintype.card (OldLine n)+(n+6)≤full
  have one (j : Case) :
      let H (t : HostCoeffs × (P × RootChartCoordinates j)) := (t.1,t.2.1)
      let P₀ (t : HostCoeffs × (P × RootChartCoordinates j)) := (H t,firstRootChart basis j t.2.2)
      smoothImagesIn (H '' originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R j) good fee ∧ smoothImagesIn (P₀ '' originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R j) J fee := by
    intro H P₀
    let X := P × RootChartCoordinates j
    let v₀ (t : X) := (firstRootChart basis j t.2).1
    let l₀ (t : X) := (firstRootChart basis j t.2).2
    let v₁ (t : X) := (secondRootChart basis j t.2).1
    let l₁ (t : X) := (secondRootChart basis j t.2).2
    let u (t : X) := pol t.1
    have marks := physical_rootChart_smooth basis j
    have hv₀ : ContDiff ℝ ∞ v₀ := contDiff_fst.comp (marks.1.comp contDiff_snd)
    have hv₁ : ContDiff ℝ ∞ v₁ := contDiff_fst.comp (marks.2.comp contDiff_snd)
    have hl₀ : ContDiff ℝ ∞ l₀ := contDiff_snd.comp (marks.1.comp contDiff_snd)
    have hl₁ : ContDiff ℝ ∞ l₁ := contDiff_snd.comp (marks.2.comp contDiff_snd)
    have hp : ContDiff ℝ ∞ (fun p : P => pol p) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P) (F := Pol) (n := ∞) pol
    have hu : ContDiff ℝ ∞ u := hp.comp (show ContDiff ℝ ∞ (fun t : X => t.1) from contDiff_fst)
    have dimX : Module.finrank ℝ X=Module.finrank ℝ P+Module.finrank ℝ (RootChartCoordinates j) := by rw [Module.finrank_prod]
    have pay := rootChart_fee hn j
    by_cases mixed : markCase_isMixed j=true
    · have notshared : markCase_shared j=false := by
        rcases j with ⟨j,k⟩ | (j | ⟨j,k⟩) <;> simp_all only [markCase_isMixed,markCase_shared,Bool.false_eq_true]
      rw [notshared] at pay
      simp only [Bool.false_eq_true,if_false] at pay
      obtain ⟨t,ht,dim,W,g,hdata,hcover⟩ := original_mixed_root_charts (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b metric hn R hR κ
        frames hf hsol v₀ v₁ l₀ l₁ u hv₀ hv₁ hl₀ hl₁ hu
      letI : Countable t := ht.to_subtype
      let S := originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R j
      have hset : S ⊆ ⋃ i,g i '' W i := by simpa only [S,originalMarkCaseSet,mixed,if_true,allFourRankThree] using hcover
      have live : ∀ y∈S,allFourRankThree y.1 ∧ l₀ y.2≠0 := by
        intro y hy
        simp only [S,originalMarkCaseSet,mixed,if_true,mem_setOf_eq] at hy
        exact ⟨hy.2.1,hy.2.2.1⟩
      refine project_original_root_charts (X := X) (P := P) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R Prod.fst contDiff_fst pol v₀ l₀ hv₀ hl₀ S live t dim W g fee ?_ hset
      intro i
      obtain ⟨price,hW,sm,image⟩ := hdata i
      refine ⟨?_,hW,sm,image⟩
      dsimp only [fee,full]
      omega
    · obtain ⟨t,ht,dim,W,g,hdata,hcover⟩ := original_two_root_charts (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b metric hn R hR κ
        frames hf hsol v₀ v₁ l₀ l₁ u hv₀ hv₁ hl₀ hl₁ hu (markCase_shared j)
      letI : Countable t := ht.to_subtype
      let S := originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R j
      have hset : S ⊆ ⋃ i,g i '' W i := by simpa only [S,originalMarkCaseSet,mixed,Bool.false_eq_true,if_false,allFourRankThree] using! hcover
      have live : ∀ y∈S,allFourRankThree y.1 ∧ l₀ y.2≠0 := by
        intro y hy
        simp only [S,originalMarkCaseSet,mixed,Bool.false_eq_true,if_false,mem_setOf_eq] at hy
        exact ⟨hy.2.1,hy.2.2.1⟩
      refine project_original_root_charts (X := X) (P := P) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R Prod.fst contDiff_fst pol v₀ l₀ hv₀ hl₀ S live t dim W g fee ?_ hset
      intro i
      obtain ⟨price,hW,sm,image⟩ := hdata i
      refine ⟨?_,hW,sm,image⟩
      dsimp only [fee,full]
      omega
  constructor
  · exact smoothImagesIn.iUnion fun j => (one j).1
  · apply smoothImagesIn.iUnion
    intro j
    apply (one j).2.mono subset_rfl subset_rfl
    intro k hk
    dsimp only [fee,full,cod] at hk ⊢
    omega

theorem record_scale_left (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (v : Ang) (r : ℝ) (hr : r≠0)
    (l : Nrm x) (hl : l≠0) : record A (AngleLift v) (r•l)=record A (AngleLift v) l := by
  unfold record
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · exact lineMap_scale r hr l hl
  · exact funext fun i => physicalAxis_scale l _ r hr hl (angular_column_nonzero A _ i)

/-- Every genuinely different pair of original projective roots enters
the finite coordinate diagrams. The retained representative has exactly
the same projector record as the initially nominated mark. -/
theorem original_two_roots_in_cover
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pol : P →L[ℝ] Pol) (R : OldLine n → ℝ)
    {a : HostCoeffs} {p : P} {v w : Ang} {l m' : Nrm x}
    (en : ∀ i,‖a i‖^2=(R i)^2) (rank : allFourRankThree a) (hl : l≠0) (hm : m'≠0)
    (first : root v l (pol p) a) (second : root w m' (pol p) a)
    (distinct : AngleLift v≠AngleLift w ∨ Submodule.span ℝ {l}≠Submodule.span ℝ {m'}) :
    (a,p)∈(exceptionalParameterImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ ∃ l₀,((a,p),v,l₀)∈(exceptionalFirstMarkImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ record z.oldRows (AngleLift v) l₀=record z.oldRows (AngleLift v) l := by
  obtain ⟨j,L,α,hα,eqL⟩ := exists_projectiveLeftChart basis hl
  have new₀ : root v (projectiveLeftChart basis j L) (pol p) a := by
    rw [eqL]
    exact (originalRoot_rescale (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
      (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c hα).mpr first
  have live : projectiveLeftChart basis j L≠0 := by rw [eqL]; exact smul_ne_zero hα hl
  have elected (c₀ : Case) (k : RootChartCoordinates c₀) (h : (a,p,k)∈originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R c₀)
      (one : firstRootChart basis c₀ k=(v,projectiveLeftChart basis j L)) :
      (a,p)∈(exceptionalParameterImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ ∃ l₀,((a,p),v,l₀)∈(exceptionalFirstMarkImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ record z.oldRows (AngleLift v) l₀=record z.oldRows (AngleLift v) l := by
    refine ⟨mem_iUnion.mpr ⟨c₀,(a,p,k),h,rfl⟩,projectiveLeftChart basis j L,
      mem_iUnion.mpr ⟨c₀,(a,p,k),h,congrArg (fun m => ((a,p),m)) one⟩,?_⟩
    rw [eqL,record_scale_left x z.oldRows v α hα l hl]
  by_cases independent : m'∈Submodule.span ℝ {l}
  · obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp independent
    have nr : r≠0 := fun h => hm (by rw [← hr,h,zero_smul])
    have lines : Submodule.span ℝ {l}=Submodule.span ℝ {m'} := by
      rw [← hr,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr nr)]
    have moved : AngleLift v≠AngleLift w := distinct.resolve_right (not_not.mpr lines)
    have orig : root w l (pol p) a := (originalRoot_rescale (n := n) (M := M) (f := f) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
      (code := code) D raw z m ρ sf θ d ds δ C ε x s c nr).mp (by rw [hr]; exact second)
    let case₀ : Case := Sum.inr (Sum.inl j)
    let k : RootChartCoordinates case₀ := ((v,w),L)
    refine elected case₀ k ?_ rfl
    refine ⟨en,rank,live,⟨rfl,moved⟩,new₀,?_⟩
    change root w (projectiveLeftChart basis j L) (pol p) a
    rw [eqL]
    exact (originalRoot_rescale (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
      (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c hα).mpr orig
  · obtain ⟨j',L',β,hβ,eq'⟩ := exists_projectiveLeftChart basis hm
    let case₀ : Case := Sum.inl (j,j')
    let k : RootChartCoordinates case₀ := ((v,L),(w,L'))
    refine elected case₀ k ?_ rfl
    refine ⟨en,rank,live,?_,new₀,?_⟩
    · change projectiveLeftChart basis j' L' ∉ Submodule.span ℝ {projectiveLeftChart basis j L}
      rw [eqL,eq',Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hα)]
      intro h
      have h' := (Submodule.span ℝ {l}).smul_mem β⁻¹ h
      exact independent (by simpa only [smul_smul,inv_mul_cancel₀ hβ,one_smul] using h')
    · change root w (projectiveLeftChart basis j' L') (pol p) a
      rw [eq']
      exact (originalRoot_rescale (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
        (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c hβ).mpr second

theorem original_singular_root_in_cover
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pol : P →L[ℝ] Pol) (R : OldLine n → ℝ)
    {a : HostCoeffs} {p : P} {v «ω» : Ang} {l dl : Nrm x}
    (en : ∀ i,‖a i‖^2=(R i)^2) (rank : allFourRankThree a) (hl : l≠0) (hit : root v l (pol p) a)
    (dir : direction v «ω» l dl (pol p) a) (nonradial : «ω»≠0 ∨ dl∉Submodule.span ℝ {l}) :
    (a,p)∈(exceptionalParameterImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ ∃ l₀,((a,p),v,l₀)∈(exceptionalFirstMarkImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ record z.oldRows (AngleLift v) l₀=record z.oldRows (AngleLift v) l := by
  by_cases zero : «ω»=0
  · subst «ω»
    have nd : dl∉Submodule.span ℝ {l} := nonradial.resolve_left (not_not.mpr rfl)
    have nz : dl≠0 := fun h => nd (by rw [h]; exact Submodule.zero_mem _)
    have diff : Submodule.span ℝ {l}≠Submodule.span ℝ {dl} :=
      fun eq => nd (by rw [eq]; exact Submodule.mem_span_singleton_self dl)
    exact original_two_roots_in_cover (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R en rank hl nz hit
      (originalDirection_pure_left (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
        (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c dir) (Or.inr diff)
  · obtain ⟨j,k,L,dL,«ω'»,left,speed,hleft,hspeed,eqL,eqV,newRoot,newDir⟩ :=
      originalDirection_projective_chart (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
        (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c basis hl zero hit dir
    let case₀ : Case := Sum.inr (Sum.inr (j,k))
    let coords : RootChartCoordinates case₀ := ((v,L),(«ω'»,dL))
    have member : (a,p,coords)∈originalMarkCaseSet (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R case₀ :=
      ⟨en,rank,by change projectiveLeftChart basis j L≠0; rw [eqL]; exact smul_ne_zero hleft hl,
        by change normalizedPencilCoefficients k «ω'»≠0; rw [eqV]; exact smul_ne_zero hspeed zero,newRoot,newDir⟩
    refine ⟨mem_iUnion.mpr ⟨case₀,(a,p,coords),member,rfl⟩,projectiveLeftChart basis j L,
      mem_iUnion.mpr ⟨case₀,(a,p,coords),member,rfl⟩,?_⟩
    rw [eqL,record_scale_left x z.oldRows v left hleft l hl]

/-- The given first root can be any root of an exceptional parameter.
If the originally nominated witness is a different projective mark, the
two-root diagram applies to this new pair. Otherwise both records agree.
Thus the bounds also cover the entire inverse image over the parameter. -/
theorem every_original_root_over_exceptional_in_cover
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (pol : P →L[ℝ] Pol) (R : OldLine n → ℝ)
    {a : HostCoeffs} {p : P}
    (en : ∀ i,‖a i‖^2=(R i)^2) (rank : allFourRankThree a)
    (bad : ∃ v l,l≠0 ∧ root v l (pol p) a ∧
      ((∃ w m',m'≠0 ∧ root w m' (pol p) a ∧
        (AngleLift v≠AngleLift w ∨ Submodule.span ℝ {l}≠Submodule.span ℝ {m'})) ∨
       ∃ «ω» dl,direction v «ω» l dl (pol p) a ∧ («ω»≠0 ∨ dl∉Submodule.span ℝ {l}))) :
    (a,p)∈(exceptionalParameterImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ ∀ w L,L≠0 → root w L (pol p) a →
      ∃ v₀ l₀,((a,p),v₀,l₀)∈(exceptionalFirstMarkImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ record z.oldRows (AngleLift v₀) l₀=record z.oldRows (AngleLift w) L := by
  obtain ⟨v,l,hl,first,hbad⟩ := bad
  have atFirst : (a,p)∈(exceptionalParameterImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ ∃ l₀,((a,p),v,l₀)∈(exceptionalFirstMarkImages (f := f) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R) ∧ record z.oldRows (AngleLift v) l₀=record z.oldRows (AngleLift v) l := by
    rcases hbad with ⟨w,m',hm,hroot,diff⟩ | ⟨«ω»,dl,dir,nonrad⟩
    · exact original_two_roots_in_cover (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R en rank hl hm first hroot diff
    · exact original_singular_root_in_cover (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R en rank hl first dir nonrad
  refine ⟨atFirst.1,?_⟩
  intro w L hL atL
  by_cases diff : AngleLift w≠AngleLift v ∨ Submodule.span ℝ {L}≠Submodule.span ℝ {l}
  · obtain ⟨L',member,eq⟩ := (original_two_roots_in_cover (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c basis pol R
        en rank hL hl atL first diff).2
    exact ⟨w,L',member,eq⟩
  push_neg at diff
  obtain ⟨l₀,member,eq⟩ := atFirst.2
  have hm : l∈Submodule.span ℝ {L} := by rw [diff.2]; exact Submodule.mem_span_singleton_self l
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  have nz : r≠0 := fun z => hl (by rw [← hr,z,zero_smul])
  refine ⟨v,l₀,member,eq.trans ?_⟩
  have sameAngle : AngleLift w = AngleLift v := diff.1
  refine (congrArg (fun t => record z.oldRows t l) sameAngle.symm).trans ?_
  rw [← hr]
  exact record_scale_left x z.oldRows w r nz L hL

end Physical

#print axioms every_original_root_over_exceptional_in_cover
#print axioms original_two_roots_in_cover
#print axioms original_singular_root_in_cover
#print axioms original_exceptional_chart_covers
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

