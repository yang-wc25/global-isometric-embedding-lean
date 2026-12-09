import CriticalEmbedding.SignedPencils.P03.NativeBufferedRotatedEpimorphism
import CriticalEmbedding.SignedPencils.P04.RegisteredLocalWeakFrame

/-!
# The buffered physical election in the original normal polar charts

Each finite native chart carries coordinates for the normal fiber of the
actual reference immersion. Its center is the one used in the held atlas.
The same buffered rotation gives the physical epimorphisms and the exact
group conclusions throughout that atlas, in the prescribed-energy window.
-/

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
open scoped BigOperators Classical ContDiff Topology TensorProduct InnerProductSpace AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _

open Function

open Filter

section Buffered

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Marks" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" x:arg => normalSpace (I := Iₘ) f x
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance (x : M) : FiniteDimensional ℝ (Old x) :=
  Module.Finite.equiv (stressFiberEquiv Iₘ M x).symm

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory Iₘ M n pos)
    {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Atlas" => NativeCompactMarkAtlas D.atlas n lo hi
local notation "Slab" => (M×Icc lo hi)
local notation "Paid" => PaidMark n M lo hi
local notation "Held" => NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε
local notation "Rows" T:arg i:arg => nativeAtlasHeld D raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Sols" => terminalSolvedScalars D raw z m ρ θ ds ε

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Lift" => (Fin (n/20) → ℝ)
local notation "Frame" => (Fin (2*n-1) → ℝ)
local notation "Holds" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε

local notation "Rad" => nativeRadiusCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code
local notation "ISlow" => Iₘ.prod 𝓘(ℝ,ℝ)
local notation "Col" => FourEnergy →L[ℝ] ReferenceAmbient n
local notation "Slow" => M × ℝ

local notation "Raw" => RealChartSpace (finrank ℝ Par)
local notation "L" => n-1
local notation "Jcost" => 13603*(Nat.sqrt n+1)
local notation "Erase" => (31*n+9)/10
local notation "AmbField" => nativePrescribedAmbient seed
local notation "FrameAt" => ((x : M) → Eu L ≃ₗᵢ[ℝ] Nrm x)

local notation "Polar" x:arg => nativePhysicalFrameWindow (I := Iₘ) f x
local notation "Reader" => (ReferenceAmbient n →L[ℝ] Eu L)
local notation "Writer" => (Eu L →L[ℝ] ReferenceAmbient n)

/-- The exact dimension of the old weak normal is the one used in
the native signed charts, even though the ambient model was indexed
by the larger number of coordinates. -/
theorem native_reference_polar_coordinates (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (x₀ : M) :
    ∃ (frame : FrameAt) (A : M → Writer),
      ContMDiffOn Iₘ 𝓘(ℝ,Writer) ∞ A (Polar x₀) ∧
      (∀ x∈Polar x₀, ∀ v,A x v=(frame x v).val) ∧
      ∀ j,ContMDiffOn Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞
        (fun x => (frame x (EuclideanSpace.basisFun (Fin L) ℝ j)).val) (Polar x₀) := by
  have size : (2*n-1)-n=n-1 := by omega
  have actual := (P04.exists_registered_local_weak_frame f hf hi x₀).2.2
  change ∃ frame : ∀ x, Eu ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
    ∃ A : M → Eu ((2*n-1)-n) →L[ℝ] ReferenceAmbient n,
      ContMDiffOn Iₘ 𝓘(ℝ,Eu ((2*n-1)-n) →L[ℝ] ReferenceAmbient n) ∞ A (Polar x₀) ∧
        ∀ x∈Polar x₀,A x=(Nrm x).subtypeL.comp (frame x).toContinuousLinearEquiv.toContinuousLinearMap at actual
  rw [size] at actual
  obtain ⟨frame,A,hA,eq⟩ := actual
  refine ⟨frame,A,hA,?_,?_⟩
  · intro x hx v
    rw [eq x hx]
    rfl
  · intro j
    let e := EuclideanSpace.basisFun (Fin L) ℝ j
    apply (hA.clm_apply (contMDiffOn_const (c := e))).congr
    intro x hx
    rw [eq x hx]
    rfl

/-- A unitary change of weak coordinates over the same physical point.
Both frames are total functions, with smoothness asserted on their own
projection windows. -/
def nativeWeakFrameChange (e d : FrameAt) (x : M) : Eu L ≃ₗᵢ[ℝ] Eu L :=
  (e x).trans (d x).symm

theorem nativeWeakFrameChange_apply (e d : FrameAt) (x : M) (v : Eu L) :
    d x (nativeWeakFrameChange e d x v)=e x v :=
  (d x).apply_symm_apply _

theorem nativeWeakFrameChange_symm (e d : FrameAt) (x : M) :
    (nativeWeakFrameChange e d x).symm=nativeWeakFrameChange d e x := rfl

theorem nativeWeakFrameChange_comp (e d g' : FrameAt) (x : M) (u : Eu L) :
    nativeWeakFrameChange d g' x (nativeWeakFrameChange e d x u)=nativeWeakFrameChange e g' x u := by
  change (g' x).symm (d x ((d x).symm (e x u)))=(g' x).symm (e x u)
  rw [(d x).apply_symm_apply]

/-- The actual matrix coefficient of the change of normal coordinates
is the ambient inner product of the two local physical weak axes. -/
theorem nativeWeakFrameChange_entry (e d : FrameAt) (x : M) (v w : Eu L) :
    inner ℝ w (nativeWeakFrameChange e d x v)=inner ℝ (d x w).val (e x v).val := by
  change inner ℝ w ((d x).symm (e x v))=inner ℝ (d x w) (e x v)
  rw [←(d x).inner_map_map w ((d x).symm (e x v)),(d x).apply_symm_apply]

/-- Entries of this transition matrix are smooth on the intersection
of the two original material windows. -/
theorem nativeWeakFrameChange_entry_smooth (e d : FrameAt) (A B : M → Writer)
    (U V : Set M) (hA : ContMDiffOn Iₘ 𝓘(ℝ,Writer) ∞ A U)
    (hB : ContMDiffOn Iₘ 𝓘(ℝ,Writer) ∞ B V)
    (ha : ∀ x∈U, ∀ u,A x u=(e x u).val) (hb : ∀ x∈V, ∀ u,B x u=(d x u).val)
    (v w : Eu L) :
    ContMDiffOn Iₘ 𝓘(ℝ,ℝ) ∞ (fun x => inner ℝ w (nativeWeakFrameChange e d x v)) (U∩V) := by
  have write : ContMDiffOn Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x => A x v) (U∩V) :=
    (hA.mono inter_subset_left).clm_apply contMDiffOn_const
  have read : ContMDiffOn Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x => B x w) (U∩V) :=
    (hB.mono inter_subset_right).clm_apply contMDiffOn_const
  apply (read.inner ℝ write).congr
  intro x hx
  rw [nativeWeakFrameChange_entry,ha x hx.1,hb x hx.2]

/-- At all finite native anchors simultaneously choose the actual
normal polar charts. The smooth matrix from one weak basis to another
is determined by the original immersion. -/
theorem native_buffered_polar_atlas (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (T : Atlas)
    (H : NativeHeldNormalAtlas (V := Eu L) D raw z b m ρ θ d ds δ C code lo hi ε f T) :
    ∃ (frame : T.ids → FrameAt) (A : T.ids → M → Writer),
      (∀ i,ContMDiffOn Iₘ 𝓘(ℝ,Writer) ∞ (A i) (Polar (H.anchor i))) ∧
      (∀ i x,x∈Polar (H.anchor i) → ∀ v,A i x v=(frame i x v).val) ∧
      (∀ i j,ContMDiffOn Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞
        (fun x => (frame i x (EuclideanSpace.basisFun (Fin L) ℝ j)).val) (Polar (H.anchor i))) ∧
      ∀ i i' v w, ContMDiffOn Iₘ 𝓘(ℝ,ℝ) ∞ (fun x => inner ℝ w (nativeWeakFrameChange (frame i) (frame i') x v))
        ((Polar (H.anchor i)) ∩ (Polar (H.anchor i'))) := by
  classical
  choose frame A hA hval haxis using fun i : T.ids => native_reference_polar_coordinates hf hi (H.anchor i)
  exact ⟨frame,A,hA,hval,haxis,fun i i' => nativeWeakFrameChange_entry_smooth (frame i) (frame i')
    (A i) (A i') _ _ (hA i) (hA i') (hval i) (hval i')⟩

local notation "Column" => nativeRotatedBufferedColumn seed
local notation "Decode" => originalSprayRawDecode (OldLine n) (2*n-1)

/-- Either of the two actual Fourier readings, in the chosen weak
coordinates. The two original raw variables act in their original order. -/
def nativeBufferedPolarRead (R χ : OldLine n → Slow → ℝ) (a : Par) (q : Raw)
    (s : Slow) (y : Marks) (frame : FrameAt) (k : Fin 2) (j : OldLine n) : Eu L :=
  (frame s.1).symm (Column R χ a (Decode q) s j (nativeFiniteAccelerationRows z y j k))

theorem nativeBufferedPolarRead_first (R χ : OldLine n → Slow → ℝ) (a : Par) (q : Raw)
    (c : M) (frame : FrameAt) (y : Marks) :
    let s := nativeOpenSlowPoint (I := Iₘ) c y
    nativeBufferedPolarRead seed z R χ a q s y frame 0=nativeBufferedExactRead seed z R χ a c frame q y := rfl

/-- Two angular lifts of the same torus point give exactly the same pair
in the same field after the weak coordinate change, for every raw rotation. -/
theorem nativeBufferedPolarRead_overlap (R χ : OldLine n → Slow → ℝ) (a : Par) (q : Raw)
    (T : Atlas) (i i' : T.ids) (y y' : Marks) (hy : y∈T.K i) (hy' : y'∈T.K i')
    (same : T.decode i y=T.decode i' y') (e d' : FrameAt) (k : Fin 2) (j : OldLine n) :
    let s := nativeFiniteSlowPoint D T i y
    let s' := nativeFiniteSlowPoint D T i' y'
    nativeWeakFrameChange e d' s.1 (nativeBufferedPolarRead seed z R χ a q s y e k j)=
      nativeBufferedPolarRead seed z R χ a q s' y' d' k j := by
  intro s s'
  have slow : s=s' := congrArg (fun p : Paid => (p.1,p.2.2.val)) same
  have eqRead := (native_finite_acceleration_overlap D z T i i' y y' hy hy' same j).2
  have readings := congrFun eqRead k
  change (d' s.1).symm (e s.1 ((e s.1).symm (Column R χ a (Decode q) s j
    (nativeFiniteAccelerationRows z y j k)))) =
    (d' s'.1).symm (Column R χ a (Decode q) s' j (nativeFiniteAccelerationRows z y' j k))
  rw [(e s.1).apply_symm_apply,slow,readings]

variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}

local notation "RawGood" eps:arg => nativeBufferedRegisteredAtRaw (Reg := Reg) (Lab := Lab)
  (Donor := Donor) (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁)
  (v₁ := v₁) (d₁ := d₁) (p₁ := p₁) seed D raw z m ρ sf θ d ds b lo hi eps δ C code
local notation "Phys" eps:arg => nativeBufferedPhysicalAtRaw seed D raw z m ρ sf θ d ds lo hi eps δ C code
local notation "NoCut" => (fun (_ : OldLine n) (_ : Slow) => (1:ℝ))

/-- On the prescribed-radius window the held atlas is fixed before the
radii, coefficient arrays, or weak frames are chosen. This order allows
the terminal carried recipe itself to pick its compatible weak axes. -/
def nativeBufferedPhysicalWindow (T : Atlas)
    (H : NativeHeldNormalAtlas (V := Eu L) D raw z b m ρ θ d ds δ C code lo hi ε f T) : Prop :=
  ∀ (O : Set Slow) (R₀ : OldLine n → Slow → ℝ), IsOpen O → Set.univ ×ˢ Icc lo hi ⊆ O →
    (∀ j,ContMDiffOn ISlow 𝓘(ℝ,ℝ) ∞ (R₀ j) O) → (∀ x s,s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) →
    ∃ R : OldLine n → Slow → ℝ, (∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j y,0<R j y) ∧
      (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s),∀ j,R j y=R₀ j y) ∧
      ∀ bound>0, ∃ (t : Finset Slab) (U : t → Set Slab) (a : t → Par),
        (univ : Set Slab)⊆⋃ j,U j ∧
        (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound) ∧
        (∀ i,(⋃ j,nativeBufferedMarkCore T i (U j))=T.K i) ∧
        (∀ i j,nativePrescribedSphereOnCore seed D raw z m ρ sf θ d ds lo hi ε δ C code
          R NoCut T i (nativeBufferedMarkCore T i (U j)) (a j)) ∧
        ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → FrameAt),
          (∀ i k,ContMDiffOn Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x =>
            (frame i x (EuclideanSpace.basisFun (Fin L) ℝ k)).val) (Polar (H.anchor i))) →
          ∃ r>0, (∀ᵐ q : Raw,q∈Metric.closedBall 0 r →
            RawGood ε R NoCut t U a T primal frame q ∧ Phys ε R NoCut t U a T q) ∧
            ∀ u>0,∀ prior : Par → Prop, (∀ᵐ q : Raw,prior (Decode q)) →
              ∃ q∈Metric.ball (0 : Raw) (min u r),prior (Decode q) ∧
                RawGood ε R NoCut t U a T primal frame q ∧ Phys ε R NoCut t U a T q

local notation "WindowAt" a:arg eps:arg => nativeBufferedPhysicalWindow (Reg := Reg) (Lab := Lab)
  (Donor := Donor) (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁)
  (v₁ := v₁) (d₁ := d₁) (p₁ := p₁) a D raw z m ρ sf θ d ds b lo hi eps δ C code

/-- The whole positive native window now has the rotated original
epimorphism on each buffer. The coupling threshold is uniform in the
later choices of radii, normal frames, small raw rotations and angles. -/
theorem native_basic_window_buffered_physical
    (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : exactNativeGroupThreshold≤n) (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n (D.beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := Iₘ) pos D.name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (paid : NativeBasicRankWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a₀ : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ e κ : ℝ,0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      nativeTerminalScoreFloor D raw z m ρ sf θ d ds b g δ C code ε κ ∧
      ∃ (T : Atlas) (H : NativeHeldNormalAtlas (V := Eu L) D raw z b m ρ θ d ds δ C code lo hi ε f T),
        WindowAt a₀ ε T H := by
  have hlarge : 6400*(2048+1)≤n := (le_max_left _ _).trans hn
  obtain ⟨η,_,hη,_,allTerms⟩ := native_every_finite_terminal_atlas D raw z m ρ sf θ sw d ds b g
    δ C code hlarge hr choices K₀ O₀ dw sites paid
  obtain ⟨a₀,e,κ,he,hκ,priorWindow⟩ := native_basic_window_buffered_exact_election
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (S := S) (F := F)
    (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
    D raw z m ρ sf θ d ds b g lo hi δ C code hf hiRef hn hr sw choices K₀ O₀ dw sites paid
  refine ⟨a₀,min e η,κ,lt_min he hη,hκ,?_⟩
  intro ε hε
  have hε₁ : ε∈Ioc 0 e := ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hε₂ : ε∈Ioc 0 η := ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  obtain ⟨floor,T,H,win⟩ := priorWindow ε hε₁
  have term := (allTerms ε hε₂).2 T
  refine ⟨floor,T,H,?_⟩
  intro O R₀ hO sub smooth positive
  obtain ⟨R,hRs,hRp,germ,buffers⟩ := win O R₀ hO sub smooth positive
  refine ⟨R,hRs,hRp,germ,?_⟩
  intro bound hbound
  obtain ⟨t,U,a,covers,small,allCores,pay,exactWindow⟩ := buffers bound hbound
  refine ⟨t,U,a,covers,small,allCores,pay,?_⟩
  intro primal frame hframe
  obtain ⟨s,hs,hselected,_⟩ := exactWindow primal frame hframe
  obtain ⟨r,hr',_,hall⟩ := ae_native_buffered_physical_after_exact a₀ D raw z m ρ sf θ d ds b
    lo hi ε δ C code R NoCut t U a T primal frame hr pay (fun i y hy => term i y hy (primal i)) s hs hselected
  refine ⟨r,hr',hall,?_⟩
  intro u hu prior priorAE
  obtain ⟨q,hq,hpr,good⟩ := choose_registered_raw_from_full_measure Decode _ hr' hall u hu prior priorAE
  exact ⟨q,hq,hpr,good⟩

/-- The terminal atlas and score floor can be fixed before the prescribed radii.
For the reference seed of the material election, the solved scalars, optional
frames and terminal fields at the chosen coupling supply its physical window. -/
theorem native_fixed_seed_buffered_physical
    (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : exactNativeGroupThreshold≤n) (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n (D.beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := Iₘ) pos D.name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (paid : NativeBasicRankWindow D raw z m ρ sf θ d ds b g lo hi δ C code) (ord : lo≤hi) :
    ∃ e κscore : ℝ, 0<e ∧ 0<κscore ∧ ∀ ε∈Ioc 0 e,
      nativeTerminalScoreFloor D raw z m ρ sf θ d ds b g δ C code ε κscore ∧
      ∃ (T : Atlas) (H : NativeHeldNormalAtlas (V := Eu L) D raw z b m ρ θ d ds δ C code lo hi ε f T),
        ∀ r κframe : ℝ, 0<r →
          ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε) →
          NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κframe →
          (∀ a∈Metric.closedBall (0 : Par) r, TerminalFieldsAt D raw z m ρ sf θ d ds lo hi δ C code seed a ε) →
          WindowAt seed ε T H := by
  obtain ⟨e,κscore,he,hκ,window⟩ := native_fixed_seed_buffered_exact_election
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (S := S) (F := F)
    (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
    seed D raw z m ρ sf θ d ds b g lo hi δ C code hf hiRef hn hr sw choices K₀ O₀ dw sites paid ord
  refine ⟨e,κscore,he,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,T,H,term,run⟩ := window ε hε
  refine ⟨floor,T,H,?_⟩
  intro r κframe hrpos solve frames fields O R₀ hO sub smooth positive
  obtain ⟨R,hRs,hRp,germ,buffers⟩ := run r κframe hrpos solve frames fields O R₀ hO sub smooth positive
  refine ⟨R,hRs,hRp,germ,?_⟩
  intro bound hb
  obtain ⟨t,U,a,cover,small,cores,pay,exactWindow⟩ := buffers bound hb
  refine ⟨t,U,a,cover,fun j => ⟨(small j).1,(small j).2.1,(small j).2.2.1⟩,cores,pay,?_⟩
  intro primal frame hframe
  obtain ⟨s,hs,hselected,_⟩ := exactWindow primal frame hframe
  obtain ⟨rad,hpos,_,hall⟩ := ae_native_buffered_physical_after_exact seed D raw z m ρ sf θ d ds b
    lo hi ε δ C code R NoCut t U a T primal frame hr pay (fun i y hy => term i y hy (primal i)) s hs hselected
  refine ⟨rad,hpos,hall,?_⟩
  intro u hu prior priorAE
  obtain ⟨q,hq,hprior,good⟩ := choose_registered_raw_from_full_measure Decode _ hpos hall u hu prior priorAE
  exact ⟨q,hq,hprior,good⟩

/-- Once a buffered physical window has been obtained, one may use its
own polar frames on all the marked normal fibers. This version chooses
the frames before the radii, so exactly the same frames serve every
prescribed positive energy and every resulting finite refinement. -/
theorem native_buffered_physical_in_polar_frames (T : Atlas)
    (H : NativeHeldNormalAtlas (V := Eu L) D raw z b m ρ θ d ds δ C code lo hi ε f T)
    (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (win : WindowAt seed ε T H) :
    ∃ (frame : T.ids → FrameAt) (A : T.ids → M → Writer),
      (∀ i,ContMDiffOn Iₘ 𝓘(ℝ,Writer) ∞ (A i) (Polar (H.anchor i))) ∧
      (∀ i x,x∈Polar (H.anchor i) → ∀ v,A i x v=(frame i x v).val) ∧
      (∀ i i' v w,ContMDiffOn Iₘ 𝓘(ℝ,ℝ) ∞ (fun x =>
        inner ℝ w (nativeWeakFrameChange (frame i) (frame i') x v)) ((Polar (H.anchor i)) ∩ (Polar (H.anchor i')))) ∧
      ∀ (O : Set Slow) (R₀ : OldLine n → Slow → ℝ), IsOpen O → Set.univ ×ˢ Icc lo hi ⊆ O →
        (∀ j,ContMDiffOn ISlow 𝓘(ℝ,ℝ) ∞ (R₀ j) O) → (∀ x s,s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) →
        ∀ bound>0, ∃ (R : OldLine n → Slow → ℝ) (t : Finset Slab) (U : t → Set Slab) (a : t → Par),
          (∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j x,0<R j x) ∧
          (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s),∀ j,R j y=R₀ j y) ∧
          (univ : Set Slab)⊆⋃ j,U j ∧
          (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound) ∧
          ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)),
            ∃ r>0,∀ᵐ q : Raw,q∈Metric.closedBall 0 r →
              RawGood ε R NoCut t U a T primal frame q ∧ Phys ε R NoCut t U a T q := by
  obtain ⟨frame,A,hA,heq,haxes,changes⟩ :=
    native_buffered_polar_atlas D raw z m ρ θ d ds b lo hi ε δ C code hf hiRef T H
  refine ⟨frame,A,hA,heq,changes,?_⟩
  intro O R₀ hO sub smooth positive bound hbound
  obtain ⟨R,hRs,hRp,germ,buffers⟩ := win O R₀ hO sub smooth positive
  obtain ⟨t,U,a,covers,small,_,_,elect⟩ := buffers bound hbound
  refine ⟨R,t,U,a,hRs,hRp,germ,covers,small,?_⟩
  intro primal
  obtain ⟨r,hr,hsel,_⟩ := elect primal frame haxes
  exact ⟨r,hr,hsel⟩

/-- Bind a carried weak basis in its original dimension notation. The
coordinate dimension in a carried terminal frame is the ambient dimension
minus the reference tangent dimension. The identification with the
signed model is applied before the choice of the common rotation. -/
theorem native_buffered_physical_window_aligned {ℓ : ℕ} (hℓ : ℓ=n-1)
    (T : Atlas) (H : NativeHeldNormalAtlas (V := Eu L) D raw z b m ρ θ d ds δ C code lo hi ε f T)
    (win : WindowAt seed ε T H) (primal : T.ids → Basis (Fin n) ℝ (Eu n))
    (frame : T.ids → ∀ x : M,Eu ℓ ≃ₗᵢ[ℝ] Nrm x)
    (haxes : ∀ i k,ContMDiffOn Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x =>
      (frame i x (EuclideanSpace.basisFun (Fin ℓ) ℝ k)).val) (Polar (H.anchor i)))
    (O : Set Slow) (R₀ : OldLine n → Slow → ℝ) (hO : IsOpen O) (sub : univ ×ˢ Icc lo hi⊆O)
    (smooth : ∀ j,ContMDiffOn ISlow 𝓘(ℝ,ℝ) ∞ (R₀ j) O)
    (positive : ∀ x s,s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) (bound : ℝ) (hbound : 0<bound) :
    ∃ (R : OldLine n → Slow → ℝ) (t : Finset Slab) (U : t → Set Slab) (a : t → Par),
      (∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j x,0<R j x) ∧
      (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s),∀ j,R j y=R₀ j y) ∧
      (univ : Set Slab)⊆⋃ j,U j ∧ (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound) ∧
      (∀ i,(⋃ j,nativeBufferedMarkCore T i (U j))=T.K i) ∧
      ∃ r>0,∀ᵐ q : Raw,q∈Metric.closedBall 0 r →
        Phys ε R NoCut t U a T q ∧
        ∀ i j y,y∈nativeBufferedMarkCore T i (U j) →
          let s := nativeOpenSlowPoint (I := Iₘ) (T.center i:M) y
          let Φ := Column R NoCut (a j) (Decode q)
          let G := fun k => (frame i s.1).symm (Φ s k (nativeFiniteAccelerationRows z y k 0))
          nativeExactRegisteredAt (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (S := S)
            (F := F) (L := ℓ) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁)
            (d₁ := d₁) (p₁ := p₁) D raw z b m ρ θ d ds δ C code lo hi ε sf T i (primal i) G y := by
  subst ℓ
  obtain ⟨R,hRs,hRp,germ,buffers⟩ := win O R₀ hO sub smooth positive
  obtain ⟨t,U,a,covers,small,allK,_,election⟩ := buffers bound hbound
  obtain ⟨r,hr,hgood,_⟩ := election primal frame haxes
  refine ⟨R,t,U,a,hRs,hRp,germ,covers,small,allK,r,hr,?_⟩
  filter_upwards [hgood] with q hq
  intro hball
  obtain ⟨groups,phys⟩ := hq hball
  refine ⟨phys,?_⟩
  intro i j y hy s Φ G
  exact groups.1 i j y hy

/-- At the paid pulse this is the prescribed radius from the input chart.
Equality on the common positive slab follows at its endpoints as well. -/
theorem native_buffered_paid_energy (R₀ R χ : OldLine n → Slow → ℝ)
    (germ : ∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s),∀ j,R j y=R₀ j y)
    (t : Finset Slab) (U : t → Set Slab) (a : t → Par) (T : Atlas) (q : Raw)
    (physical : Phys ε R χ t U a T q) (i : T.ids) (j : t) (y : Marks)
    (hy : y∈nativeBufferedMarkCore T i (U j)) (k : OldLine n) :
    let s := nativeFiniteSlowPoint D T i y
    CriticalEmbedding.Stress.Phase1.energySq (Column R χ (a j) (Decode q)) s k=R₀ k s^2 := by
  intro s
  let p := T.decode i y
  have hg : R k (p.1,p.2.2.val)=R₀ k (p.1,p.2.2.val) :=
    (germ p.1 p.2.2.val p.2.2.property).self_of_nhds k
  have hphys := (physical i j y hy).1
  exact (hphys.1 s k).trans (congrArg (fun r : ℝ => r^2) hg)

end Buffered
end CriticalEmbedding.SignedPencils.P03
