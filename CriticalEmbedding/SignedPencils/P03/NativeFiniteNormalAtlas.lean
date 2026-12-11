import CriticalEmbedding.SignedPencils.P03.NativePhysicalFrameWindow

/-! # A common finite atlas for the native held kernel and normal velocities -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

set_option quotPrecheck false

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin (D.beforePulse+1))

variable (lo hi ε : ℝ)
local notation "Atlas" => NativeCompactMarkAtlas D.atlas n lo hi


variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
variable (f : M → Eu N)

structure NativeHeldNormalAtlas (T : Atlas) where
  frame : T.ids → Marks → Slots →L[ℝ] RawStress
  frame_smooth : ∀ i, ContDiffOn ℝ ∞ (frame i) (T.U i)
  full_kernel : ∀ i a, a∈T.K i →
    let B := nativeAtlasHeld D raw z b m ρ θ d ds δ C code lo hi ε T i a
    (frame i a).range=B.ker ∧ Function.Injective (frame i a) ∧ Function.Surjective B
  contained : ∀ i, T.U i⊆nativeOpenMarkDomain (I := I) (n := n) (T.center i:M)
  anchor : T.ids → M
  foot_polar : ∀ (i : T.ids) a, a∈T.U i →
    (nativeOpenSlowPoint (I := I) (n := n) (T.center i:M) a).1∈nativePhysicalFrameWindow (I := I) f (anchor i)
  reader : T.ids → Eu N →L[ℝ] V
  coord : ∀ (i : T.ids) (a : Marks), normalSpace (I := I) f (nativeOpenSlowPoint (I := I) (n := n) (T.center i:M) a).1 ≃L[ℝ] V
  coord_eq : ∀ (i : T.ids) a, a∈T.U i → ∀ v, coord i a v=reader i v.val

/-- The native full-kernel frame and the immersion's normal reader are
chosen at each lifted mark before compactness chooses the common finite
set. Every chosen compact core lies in both neighborhoods. -/
theorem native_window_finite_held_normal_atlas
    (sf : OldLine n → M → ℝ) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (raw j)) (hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (d j))
    (hw : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hV : finrank ℝ V=N-finrank ℝ E) :
    ∃ η>0, ∀ ε∈Ioc 0 η, ∃ T : Atlas,
      Nonempty (NativeHeldNormalAtlas (V := V) D raw z b m ρ θ d ds δ C code lo hi ε f T) := by
  classical
  obtain ⟨η,hη,frame⟩ := native_window_same_measured_held_frame D raw z b m ρ θ d ds δ C code sf metric lo hi hr hd hw
  refine ⟨η,hη,?_⟩
  intro ε hε
  let P (c : D.atlas.centers) (U : Set Marks) :=
    U⊆nativeOpenMarkDomain (I := I) (n := n) (c:M) ∧ ∃ x₀ : M,
    (∀ a∈U, (nativeOpenSlowPoint (I := I) (n := n) (c:M) a).1∈nativePhysicalFrameWindow (I := I) f x₀) ∧
    ∃ ν : Eu N →L[ℝ] V,
    ∃ coord : ∀ a : Marks, normalSpace (I := I) f (nativeOpenSlowPoint (I := I) (n := n) (c:M) a).1 ≃L[ℝ] V,
    (∀ a∈U, ∀ v, coord a v=ν v.val) ∧
    ∃ J : Marks → Slots →L[ℝ] RawStress, ContDiffOn ℝ ∞ J U ∧
    ∀ (x : M) (hx : x∈(extChartAt I (c:M)).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      let y : Marks := (extChartAt I (c:M) x,v,s.val)
      let p : PaidMark n M lo hi := (x,(fun j => (v j : Real.Angle)),s)
      let t := nativeHeldTangentChart (c:M) x hx
      let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p (b.map t.symm.toLinearEquiv) (nativeMeasuredSlotOrder D)
      y∈U → (J y).range=B.ker ∧ Function.Injective (J y) ∧ Function.Surjective B
  obtain ⟨T,hT⟩ := native_compact_mark_atlas_of_local D.atlas n lo hi P (by
    intro a c hx _
    let y := nativeLiftCoordinates (I := I) (c:M) a
    have hy : y∈nativeOpenMarkDomain (I := I) (n := n) (c:M) := (extChartAt I (c:M)).map_source hx
    obtain ⟨U,hU,hyU,J,hJ,hrows⟩ := frame ε hε (c:M) a.1 hx (fun j => (a.2.1 j : ℝ)) a.2.2
    obtain ⟨W,hW,hyW,hwsub,ν,coord,hcoord⟩ := native_local_normal_reader (V := V) f hf hinj hV (c:M) y hy
    let foot := fun a' : Marks => (nativeOpenSlowPoint (I := I) (n := n) (c:M) a').1
    let x₀ := foot y
    let P₀ := nativeOpenMarkDomain (I := I) (n := n) (c:M) ∩ foot ⁻¹' nativePhysicalFrameWindow (I := I) f x₀
    obtain ⟨hP₀,hy₀,hpolar⟩ := native_physical_frame_mark_patch f hf hinj (c:M) y hy
    refine ⟨(U∩W)∩P₀,(hU.inter hW).inter hP₀,⟨⟨hyU,hyW⟩,hy₀⟩,
      (fun _ h => hwsub h.1.2),x₀,(fun a' h => hpolar a' h.2),
      ν,coord,(fun a' ha => hcoord a' ha.1.2),J,hJ.mono (fun _ h => h.1.1),?_⟩
    intro x hx' v s y' p t B hy'
    exact hrows x hx' v s hy'.1.1)
  have hdom (i : T.ids) := (hT i).1
  choose anchor hpolar ν coord hcoord J hJ hrows using fun i : T.ids => (hT i).2
  refine ⟨T,⟨{ frame := J, frame_smooth := hJ, full_kernel := ?_, contained := hdom,
               anchor := anchor, foot_polar := hpolar, reader := ν, coord := coord, coord_eq := hcoord }⟩⟩
  intro i y hy
  have h := native_finite_frame_on_core D raw z m ρ θ d ds b δ C code ε T J hrows i y hy
  simpa only [nativeAtlasHeld_on_core D raw z b m ρ θ d ds δ C code lo hi ε T i y hy,
    nativeAtlasMeasuredTable] using h

variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {q₁ m₁ s₁ v₁ d₁ p₁ b₁ e₁ J₁ l : ℕ}
local notation "ISlow" => I.prod 𝓘(ℝ,ℝ)
local notation "Cols" => (Eu 4 →L[ℝ] Eu N)
variable (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Cols)
    (hnA : ∀ y j v, A j y v∈normalSpace (I := I) f y.1)
    (hΩ : ∀ q y j v, referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A q y j v∈normalSpace (I := I) f y.1)

/-- The same finite atlas has the physical measured kernel, an honest
local normal reader, the complete native terminal estimates, and one
common almost-everywhere rotation on all its compact cores. -/
theorem native_basic_window_normal_registered_rotation
    (sf : OldLine n → M → ℝ) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hn₀ : 6400*(2048+1)≤n) (sw : Fin 2 → M → ℝ)
    (hr : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (raw j))
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η₀ : ℝ)
    (hsite : InstalledRewrittenSites (I := I) pos D.name raw v ρ sf θ sw K O d ds η₀)
    (hw : NativeBasicRankWindow D raw z m ρ sf θ d ds b metric lo hi δ C code)
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J₁:ℝ)≤c*Real.sqrt (n:ℝ))
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff ISlow 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff ISlow 𝓘(ℝ,Cols) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (hN : N=n+(n-1)) (hb : 1≤b₁) (hV : finrank ℝ V=n-1) (hl : l≤n/20) :
    ∃ r κ : ℝ, 0<r ∧ 0<κ ∧ ∀ ε∈Ioc 0 r,
      nativeTerminalScoreFloor D raw z m ρ sf θ d ds b metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ T : Atlas, Nonempty (NativeHeldNormalAtlas (V := V) D raw z b m ρ θ d ds δ C code lo hi ε f T) ∧
        (∀ (i : T.ids) y (hy : y∈T.K i) primal,
          nativeFiniteTerminalInputsAt D raw z m ρ sf θ d ds b δ C code ε T i y hy primal) ∧
        nativeFiniteRegisteredRotation (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy)
          (S := S) (F := F) (V := V) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁)
          (p₁ := p₁) (b₁ := b₁) (e₁ := e₁) D raw z b m ρ θ d ds δ C code lo hi ε
          f Prod.fst R χ A hnA hΩ T J₁ l := by
  obtain ⟨r,κ,hr₀,hκ,hterm⟩ := native_every_finite_terminal_atlas D raw z m ρ sf θ sw d ds
    b metric δ C code hn₀ hr v K O η₀ hsite hw
  have hdim : finrank ℝ E=n := by simpa using finrank_eq_card_basis b
  have hv' : finrank ℝ V=N-finrank ℝ E := by omega
  have hex := nativeExact_of_basic_window D raw z m ρ sf θ d ds b metric δ C code hw
  obtain ⟨η,hη,hframe⟩ := native_window_finite_held_normal_atlas D raw z b m ρ θ d ds δ C code lo hi f
    sf metric hr hsite.layout.donor_smooth hex hf hinj hv'
  refine ⟨min r η,κ,lt_min hr₀ hη,hκ,?_⟩
  intro ε hε
  have he₁ : ε∈Ioc 0 r := ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have he₂ : ε∈Ioc 0 η := ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  obtain ⟨T,⟨H⟩⟩ := hframe ε he₂
  obtain ⟨hfloor,hall⟩ := hterm ε he₁
  exact ⟨hfloor,T,⟨H⟩,hall T,
    native_registered_rotation_of_reference_frame (IY := ISlow) D raw z b m ρ θ d ds δ C code lo hi ε
      f Prod.fst R χ A hnA hΩ T H.frame H.frame_smooth H.full_kernel
      c hc hn hJ hf hinj contMDiff_fst hR hRs hχ hA henergy hb hV hl⟩

end Actual

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_window_finite_held_normal_atlas

#print axioms CriticalEmbedding.SignedPencils.P03.native_basic_window_normal_registered_rotation
