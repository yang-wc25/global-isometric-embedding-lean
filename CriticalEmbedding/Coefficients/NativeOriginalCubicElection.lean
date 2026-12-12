import CriticalEmbedding.Coefficients.NativeCubicLabelBudget
import CriticalEmbedding.SignedPencils.P03.RawCubicDirectionFibers

/-! # Four marked cubic directions on the original energy spray

Every Grassmann parameter below is the actual kernel slope of the
same raw rotations furnishing the marked angular velocities. At an
eligible four-frame center the local cubic election therefore applies
to the original integer rows and the actual normal compression. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem cubicSquareReader_eq {X J : Type*} [AddCommGroup X] [Module ℝ X] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (U : Submodule ℝ X) (u : J → U) (mask : J → ℝ) :
    CriticalEmbedding.SignedPencils.P03.heldCubicSquare W U u mask =
      (fun j => maskedFormSquare W (u j : X) (mask j)) := by
  funext j
  apply LinearMap.ext
  intro Q
  rfl

private theorem labelsOfErasure {X J : Type*} [AddCommGroup X] [Module ℝ X] [Fintype J]
    {W W₀ : Submodule ℝ (LinearMap.BilinForm ℝ X)} (same : W = W₀)
    (U : Submodule ℝ X) (u : J → U) (mask : J → ℝ) (k : ℕ)
    (erase : ∀ L : Finset J, k ≤ L.card → Submodule.span ℝ
      ((fun j => maskedFormSquare W₀ (u j : X) (mask j)) '' (L : Set J)) = ⊤) :
    ∀ L : Finset J, L.card = k → (∀ j ∈ L, mask j ≠ 0) →
      Submodule.span ℝ
        (CriticalEmbedding.SignedPencils.P03.heldCubicSquare W U u mask '' (L : Set J)) = ⊤ := by
  subst W₀
  intro L card _
  rw [cubicSquareReader_eq]
  exact erase L card.ge

private theorem fourSlotBounds {n : ℕ} (hn : 6400*(2048+1) ≤ n) :
    4*96 ≤ n ∧ 4*96+(n-4*96)=n ∧ 100000 ≤ n := by omega

private theorem restrictAvoidance {S : Type*} {N : Set S} {C : S → Type*}
    {rawOK readOK out : S → Prop} {bad : ∀ s, C s → Prop}
    {fail : ∀ s, rawOK s → Prop}
    (avoid : ∀ s∈N, ∀ c : C s, rawOK s → readOK s → bad s c → out s)
    (witness : ∀ s (h : rawOK s), fail s h → ∃ c, bad s c) :
    ∀ s∈N, ∀ h : rawOK s, readOK s → fail s h → out s := by
  intro s hs h hr hf
  exact (witness s h hf).elim fun c hc => avoid s hs c h hr hc

/-- The full span of any p labels determines the common register
intrinsically. This removes the choice of auxiliary subspace from
the geometric Schur input on later samples of the local election. -/
private theorem actualCommonSpan {X J : Type*} [AddCommGroup X] [Module ℝ X] [Fintype J]
    (U : Submodule ℝ X) (u : J → U) (β : J → X) (eq : ∀ j,(u j : X)=β j) (p : ℕ)
    (many : p≤Fintype.card J)
    (full : ∀ A : Finset J,A.card=p → Submodule.span ℝ (u '' (A : Set J))=⊤) :
    U=Submodule.span ℝ (Set.range β) := by
  have slots : p ≤ (Finset.univ : Finset J).card := by simpa using many
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq slots
  apply le_antisymm
  · intro x hx
    let v : U := ⟨x,hx⟩
    have hv : v∈Submodule.span ℝ (u '' (A : Set J)) := by rw [full A hA] <;> trivial
    let V := (Submodule.span ℝ (Set.range β)).comap U.subtype
    have incl : Submodule.span ℝ (u '' (A : Set J))≤V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change (u j : X) ∈ Submodule.span ℝ (Set.range β)
      exact Submodule.subset_span ⟨j,(eq j).symm⟩
    exact incl hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact eq j ▸ (u j).property

private theorem kernelAfterNormalCoordinates {X Y Z : Type*}
    [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [AddCommMonoid Z] [Module ℝ Z] (e : Y ≃ₗ[ℝ] Z) (L : X →ₗ[ℝ] Y) :
    (e.toLinearMap.comp L).ker = L.ker := by
  apply Submodule.ext
  intro x
  change e (L x) = 0 ↔ L x = 0
  exact ⟨fun h => e.injective (h.trans e.map_zero.symm),fun h => by rw [h,map_zero]⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds m ρ θ d g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section CubicPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Coordinates of the actual normal space at the new material point.
The identifying basis is needed only at that point in the incidence. -/
def MaterialKernelPatch.normalCoord (s : Point P)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Nrm (μ s.1).1.1 ≃ₗ[ℝ] NormalCoordinates :=
  (Module.finBasisOfFinrankEq ℝ (Nrm (μ s.1).1.1)
    (referenceHorizontalNormal_finrank (I := IM) (n := n) f (by simp [CriticalEmbedding.E]) (μ s.1).1.1 (imm _))).equivFun

/-- The offending operator in the four-direction election is the original
material compression expressed in an ordinary fixed normal coordinate space. -/
def MaterialKernelPatch.cubicCompression (q : Parameter) (s : Point P) (hs : s.1∈P.support)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Forms b P s →ₗ[ℝ] NormalCoordinates :=
  (P.normalCoord s imm).toLinearMap.comp (P.formCompression b (materialRawDecode (n := n) q) s hs)

theorem MaterialKernelPatch.cubicCompression_ker (q : Parameter) (s : Point P) (hs : s.1∈P.support)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    (P.cubicCompression b q s hs imm).ker=(P.formCompression b (materialRawDecode (n := n) q) s hs).ker := by
  exact kernelAfterNormalCoordinates (P.normalCoord s imm)
    (P.formCompression b (materialRawDecode (n := n) q) s hs)

theorem MaterialKernelPatch.cubic_operator_typed (s : Point P) :
    materialCubicForm (P.cubicOperator b s)=P.materialForm b s := by
  exact LinearMap.ext fun w => LinearMap.ext fun u => LinearMap.ext fun v => rfl

/-- Choosing the original n columns as the four blocks of 96 and their
complement gives the required Grassmann ordering of that very kernel. -/
def MaterialKernelPatch.cubicCoord (hn : 4*96≤n) (hK : Module.finrank ℝ (ModelKer P)=n) :
    (Slots → ℝ) ≃L[ℝ] ModelKer P := ContinuousLinearEquiv.ofFinrankEq (by
  rw [hK]
  simp [FourCompletionSlots,FourCubicIndex,Module.finrank_pi]
  <;> omega)

theorem MaterialKernelPatch.p03_kernel_graph (q : Parameter) (s : Point P)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (coord : (Slots → ℝ) ≃L[ℝ] ModelKer P) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    (originalGrassmannSection (Split P) coord (P.rawRead (q,s.1)).1).range.map
      (materialCubicRow (P.cubicOperator b s))=(P.cubicCompression b q s hs imm).ker := by
  intro hs
  rw [P.cubicCompression_ker b q s hs imm]
  exact P.ordered_form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2 coord

set_option maxHeartbeats 700000 in
/-- The actual pointwise register can be expressed in the exact algebraic
square functional used by the moving cubic incidence. -/
theorem MaterialKernelPatch.p03_labels (s : Point P) (h : P.registerData b s) :
    ∃ (U : Submodule ℝ Cov) (u : Label → U), (∀ j,(u j : Cov)=P.cubicBeta s j) ∧
      Module.finrank ℝ U≤n/20 ∧
      (∀ L : Finset Label,L.card=n/20 → Submodule.span ℝ (u '' (L : Set Label))=⊤) ∧
      (31*n+9)/10+n/20≤(Finset.univ.filter (fun j => P.cubicMask s j≠0)).card+1 ∧
      ∀ L : Finset Label,L.card=(31*n+9)/10 → (∀ j∈L,P.cubicMask s j≠0) →
        Submodule.span ℝ (heldCubicSquare (Forms b P s) U u (P.cubicMask s) '' (L : Set Label))=⊤ := by
  obtain ⟨U,u,eq,dim,full,budget,erasure,_⟩ := h
  have bound : Module.finrank ℝ U ≤ n/20 :=
    dim.elim (fun h => h.le) (fun h => h.le.trans (Nat.sub_le _ _))
  refine ⟨U,u,eq,bound,full,budget,?_⟩
  exact labelsOfErasure (congrArg LinearMap.range (P.cubic_operator_typed b s))
    U u (P.cubicMask s) ((31*n+9)/10) erasure

local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))
local notation "FourAxes" P:arg piv:arg D':arg => MarkedMaterialCubicAxes piv D' ChartSpace (Velocities P)

/-- At every represented raw sample the moving cubic failure predicate
of the signed-pencil theorem follows from its genuine geometric conditions.
All remaining coefficient, erasure, label and graph inputs are paid here. -/
theorem MaterialKernelPatch.actual_bad_sample (piv : Fin 4 → CubicWitnessPivot Cov ℝ)
    (planes : Fin 4 → Submodule ℝ Cov) (frame : (i : Fin 4) → Module.Basis (Fin 96) ℝ (planes i))
    (coord : (Slots → ℝ) ≃L[ℝ] ModelKer P) (q : Parameter) (s : FourAxes P piv planes)
    (hq : (q,s.1.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (labels : P.registerData b s.1) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1.1) hq
    let W := Forms b P s.1
    let C₀ := P.cubicCompression b q s.1 hs imm
    let dirs := movingCubicDirection piv planes s.2
    let bs := movingCubicRight piv planes frame s.2
    (∀ i,Submodule.span ℝ (Set.range (bs i))=rightAt W C₀ (dirs i)) →
    LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W.subtype.flip (dirs j.1)).flip (bs j.1 j.2)) →
    (∃ L : (i : Fin 4) → Module.Basis (Fin 96) ℝ (leftAt W C₀ (dirs i)),
      LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C₀.ker))) →
    (∀ i,Surjective (intrinsicTerminalSchur W (RegSpace P s.1) C₀ (dirs i))) →
    (∀ i,allPairsCubicFailure W C₀ (dirs i) (P.cubicBeta s.1) (P.cubicMask s.1)) →
    movingMaterialCubicFailureAt piv planes frame (Split P) coord (P.cubicOperator b) P.cubicBeta P.cubicMask
      (n/20) ((31*n+9)/10) (n/20) s (P.rawRead (q,s.1.1)).1 C₀ := by
  intro hs W C₀ dirs bs hr mixed left terminal bad
  obtain ⟨U,u,eq,dim,gen,budget,erase⟩ := P.p03_labels b s.1 labels
  have canonical := actualCommonSpan U u (P.cubicBeta s.1) eq (n/20) (by simp only [Fintype.card_fin]; omega) gen
  refine ⟨P.materialForm_injective b s.1 hs,P.p03_kernel_graph b q s.1 hq imm coord,hr,mixed,left,
    U,u,eq,dim,?_,gen,budget,erase,bad⟩
  rw [canonical]
  exact terminal

/-- Geometric conditions imposed on the four nominated directions of
one original compression. The square-erasure and common-register
conditions for the same mark follow from the paid physical window. -/
def MaterialKernelPatch.geometricFourFailure
    (piv : Fin 4 → CubicWitnessPivot Cov ℝ) (planes : Fin 4 → Submodule ℝ Cov)
    (frame : (i : Fin 4) → Module.Basis (Fin 96) ℝ (planes i))
    (q : Parameter) (s : FourAxes P piv planes) (hq : (q,s.1.1)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let W := Forms b P s.1
  let C₀ := P.cubicCompression b q s.1 (P.within_support (materialRawDecode (n := n) q,s.1.1) hq) imm
  let dirs := movingCubicDirection piv planes s.2
  let bs := movingCubicRight piv planes frame s.2
  (∀ i,Submodule.span ℝ (Set.range (bs i))=rightAt W C₀ (dirs i)) ∧
    LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W.subtype.flip (dirs j.1)).flip (bs j.1 j.2)) ∧
    (∃ L : (i : Fin 4) → Module.Basis (Fin 96) ℝ (leftAt W C₀ (dirs i)),
      LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C₀.ker))) ∧
    (∀ i,Surjective (intrinsicTerminalSchur W (RegSpace P s.1) C₀ (dirs i))) ∧
    ∀ i,allPairsCubicFailure W C₀ (dirs i) (P.cubicBeta s.1) (P.cubicMask s.1)

set_option maxHeartbeats 1500000 in
/-- Around an eligible original four-frame center the same original
rotation tuple is valid for every immersed direction test. Within each
such test there is a direction tuple outside all eligible failures at
all matching material marks of this neighborhood. -/
theorem MaterialKernelPatch.ae_original_four_directions
    (tail : 6400*(2048+1)≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (piv : Fin 4 → CubicWitnessPivot Cov ℝ) (planes : Fin 4 → Submodule ℝ Cov)
    (frame : (i : Fin 4) → Module.Basis (Fin 96) ℝ (planes i)) (pick : Fin 2 ↪ Fin 96)
    (p₀ : Parameter×ChartSpace) (h₀ : p₀∈P.rawSource) (a₀ : FourCubicAxes piv planes) :
    let s₀ : FourAxes P piv planes := ((p₀.2,(P.rawRead p₀).2),a₀)
    let hbase := P.within_support (materialRawDecode (n := n) p₀.1,p₀.2) h₀
    let W₀ := Forms b P s₀.1
    let C₀ := P.cubicCompression b p₀.1 s₀.1 hbase imm
    let dirs := movingCubicDirection piv planes a₀
    let bs := movingCubicRight piv planes frame a₀
    (∀ i,Submodule.span ℝ (Set.range (bs i))=rightAt W₀ C₀ (dirs i)) →
    LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W₀.subtype.flip (dirs j.1)).flip (bs j.1 j.2)) →
    ∃ N : Set (FourAxes P piv planes),IsOpen N ∧ s₀∈N ∧
      ∀ᵐ q : Parameter,∀ (O' : Set (Fin 4 → RealChartSpace (n-1-96*96)))
        (φ : (Fin 4 → RealChartSpace (n-1-96*96)) → Fin 4 → RealRowCoordinates Cov)
        (t : Fin 4 → RealChartSpace (n-1-96*96)),IsOpen O' → t∈O' →
        ContDiffAt ℝ ∞ φ t → Injective (fderiv ℝ φ t) →
        ∃ w∈O',∀ s∈N,∀ hq : (q,s.1.1)∈P.rawSource,(P.rawRead (q,s.1.1)).2=s.1.2 →
          P.geometricFourFailure b piv planes frame q s hq imm →
          (fun i => realRowCoordinates Cov (movingCubicDirection piv planes s.2 i))≠φ w := by
  intro s₀ hbase W₀ C₀ dirs bs span mixed
  let U := P.support ×ˢ (univ : Set (Velocities P))
  obtain ⟨hu,hT,hβ,hm,_⟩ := P.cubic_inputs b hf hflag hsite
  obtain ⟨ho,hF,epi⟩ := P.raw_submersion
  obtain ⟨dimX,dimW,_,dimK,graphdim,markdim⟩ := P.cubic_dimensions b g geom s₀.1 hbase (imm _)
  have size := fourSlotBounds tail
  let coord := P.cubicCoord size.1 dimK
  have graph := P.p03_kernel_graph b p₀.1 s₀.1 h₀ imm coord
  have hinj : Injective (materialCubicForm (P.cubicOperator b s₀.1)) := P.materialForm_injective b s₀.1 hbase
  obtain ⟨N,hn,hN,elect⟩ := ae_original_raw_avoids_moving_cubic_tuples piv planes frame pick (Split P) coord
    (n := n) (k := n-4*96) (p := Module.finrank ℝ Raw)
    (X := Cov) (M := ChartSpace) (V := Velocities P) (Z := ↥P.domain) (J := Label) (E := NormalCoordinates)
    dimX dimW size.2.1 size.2.2 markdim.le graphdim
    (P.cubicOperator b) P.cubicBeta P.cubicMask U hu hT hβ hm P.rawSource ho P.rawRead hF epi
    s₀ ⟨hbase,mem_univ _⟩ (P.rawRead p₀).1 C₀ hinj graph span mixed (n/20) ((31*n+9)/10) (n/20) le_rfl
  refine ⟨N,hn,hN,?_⟩
  filter_upwards [elect] with q hq
  intro O' φ t hO ht hφ iφ
  obtain ⟨w,hw,avoid⟩ := hq O' φ t hO ht hφ iφ
  refine ⟨w,hw,restrictAvoidance avoid ?_⟩
  intro s hraw fail
  let base := P.within_support (materialRawDecode (n := n) q,s.1.1) hraw
  have regs : P.registerData b s.1 := P.cubic_active_register b g tail hf hκ geom floor numeric sw K O η installed s.1 base
  exact ⟨P.cubicCompression b q s.1 base imm,
    P.actual_bad_sample b piv planes frame coord q s hraw imm regs
      fail.1 fail.2.1 fail.2.2.1 fail.2.2.2.1 fail.2.2.2.2⟩

end CubicPatchProofs

#print axioms MaterialKernelPatch.cubicCompression_ker
#print axioms MaterialKernelPatch.cubic_operator_typed
#print axioms MaterialKernelPatch.p03_labels
#print axioms MaterialKernelPatch.p03_kernel_graph
#print axioms MaterialKernelPatch.actual_bad_sample
#print axioms MaterialKernelPatch.ae_original_four_directions

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
