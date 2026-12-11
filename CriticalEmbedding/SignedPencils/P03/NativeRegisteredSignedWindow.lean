import CriticalEmbedding.SignedPencils.P03.NativeSignedIndexWindow
import CriticalEmbedding.SignedPencils.P03.RegisteredSignedMaterial

/-!
# Actual registered signed groups on the original native interval

The native coefficient window pays the label, deletion, whole-rank and
both inertia conditions on every plateau chart. The physical comparison
identifies its entire held table with the registered one. These two facts
remove the pointwise premises of the original registered raw election.
The final almost-everywhere statement retains one raw parameter for all
material marks; no intersection over an uncountable family of null sets
is taken.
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
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow SignedPencilScratch
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

section Actual

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    IsClosed (symmetricSquareRelations X : Set (X ⊗[ℝ] X)) := Submodule.closed_of_finiteDimensional _

private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    NormedAddCommGroup (SymmetricSquare X) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance nrswTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance nrswTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance nrswTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance nrswDualNorm (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
private local instance nrswDualSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
private local instance nrswDualFinDim (x : M) : FiniteDimensional ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (FiniteDimensional ℝ (StrongDual ℝ E))

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _

private local instance {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Cov" => StrongDual ℝ (Eu n)

variable {q r s v d k : ℕ} {S F Y Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q r s v d k

/-- Both signs belong to the same installed rows and the same full
physical shape operator. The surviving stress is universally quantified
after that operator and its surjectivity proof have been selected. -/
def RegisteredSignedGroupPair (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (β : OldLine n → Cov) (mask : OldLine n → ℝ) : Prop :=
  ∃ a : InstalledPencilRows j (A.full j) (terminalCovectorBasis A.primal) A.held A.residual,
    a.source=registeredStressCoordinates A.primal j ∧ a.target=A.split ∧ a.heldTensorEntries ∧
    ∃ hC : Function.Surjective (A.full j), ∀ τ : (A.full j).ker, τ≠0 →
      RegisteredSignedSheet A j a hC τ 1 β mask ∧ RegisteredSignedSheet A j a hC τ (-1) β mask

variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (donor ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (b₀ : Basis (Fin n) ℝ E) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {lo hi : ℝ} (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Paid" => PaidMark n M lo hi
local notation "maskAt" x:arg => (fun i => installedOptionalMask D sf ds i x)

/-- The registered terminal labels are forced by the original integer
characters and the two actual bases; no new covector election occurs. -/
def nativeRegisteredTerminalLabel (p : Paid) (c : D.atlas.centers)
    (hx : p.1∈(extChartAt I (c : M)).source) (primal : Basis (Fin n) ℝ (Eu n)) : OldLine n → Cov :=
  fun i => pencilBasisCoordinates (physicalCovectorBasis (materialChartBasis b₀ hx))
    (terminalCovectorBasis primal) (nativeTerminalCharacter D raw z p.1 i)

/-- Discharge all native label, rank and signed-index requirements for
the selected full registered operator at one material point. -/
theorem native_registered_signed_groups_at
    (ε : ℝ) (p : Paid) (c : D.atlas.centers) (hx : p.1∈(extChartAt I (c : M)).source)
    (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (hB : A.held=nativeMeasuredTable D raw z mc ρ θ donor ds δ C code ε p
      (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder D))
    (hinputs : nativeTerminalSignedInputs D raw z mc ρ sf θ donor ds b₀ δ C code ε p c hx)
    (hindices : nativeMeasuredSignedIndices D raw z mc ρ θ donor ds δ C code ε p
      (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder D)) :
    let β := nativeRegisteredTerminalLabel D raw z b₀ p c hx A.primal
    RegisteredMaterialGroupConclusion A j β (maskAt p.1)
      (13603*(Nat.sqrt n+1)) (n/20) ((31*n+9)/10) (n/20) →
      RegisteredSignedGroupPair A j β (maskAt p.1) := by
  intro β elected
  obtain ⟨bounds,hlo,hup,hlabel,hcount,hsquare⟩ := hinputs
  obtain ⟨_,_,_,hone,htwo,_,hwhole⟩ := bounds
  exact registered_signed_groups_from_local_coordinates A j (physicalCovectorBasis (materialChartBasis b₀ hx))
    (nativeMeasuredTable D raw z mc ρ θ donor ds δ C code ε p
      (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder D)) hB
    (nativeTerminalCharacter D raw z p.1) (maskAt p.1)
    (13603*(Nat.sqrt n+1)) (n/20) ((31*n+9)/10) (n/20)
    hlo hup hlabel hcount (fun L hL _ => hsquare L hL) hone htwo
    (fun w hw => (hwhole w hw).1) hindices elected

/-- Use every plateau of the original finite atlas on one common
positive interval. This form is needed when compact material patches
have already been chosen, so that their centres remain unchanged. -/
theorem nativeBasicRankWindow_signed_every_plateau (hn : 6400*(2048+1)≤n)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (hsites : InstalledRewrittenSites (I := I) pos D.name raw choices ρ sf θ sw K O donor ds η)
    (hw : NativeBasicRankWindow D raw z mc ρ sf θ donor ds b₀ metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∀ (p : Paid) (c : D.atlas.centers), D.atlas.bump c p.1=1 →
        ∀ hx : p.1∈(extChartAt I (c : M)).source,
          nativeTerminalSignedInputs D raw z mc ρ sf θ donor ds b₀ δ C code ε p c hx ∧
          nativeMeasuredSignedIndices D raw z mc ρ θ donor ds δ C code ε p
            (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder D) := by
  obtain ⟨a,ha,hbound⟩ := nativeBasicRankWindow_measured_pencil D raw z mc ρ sf θ donor ds δ C code
    b₀ metric hraw (nativeMeasuredSlotOrder D) hw
  have exactWindow := nativeExact_of_basic_window D raw z mc ρ sf θ donor ds b₀ metric δ C code hw
  obtain ⟨r,κ,hr,hκ,hfloor⟩ := NativeExactHeldWindow.original_optional_floor
    D raw z sf ds b₀ mc ρ θ donor metric lo hi δ C code exactWindow
  obtain ⟨t,ht,hindex⟩ := nativeBasicRankWindow_measured_indices D raw z mc ρ sf θ donor ds
    b₀ metric δ C code hw
  refine ⟨min a (min r t),κ,lt_min ha (lt_min hr ht),hκ,?_⟩
  intro ε hε
  have he₁ : ε∈Ioc 0 a := ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have he₂ : |ε|≤r := by
    rw [abs_of_pos hε.1]
    exact hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ : ε∈Ioc 0 t :=
    ⟨hε.1,hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have score := nativeTerminalScoreFloor_of_original D raw z mc ρ sf θ donor ds b₀ metric δ C code
    ε κ (hfloor ε he₂)
  refine ⟨score,?_⟩
  intro p c hc hx
  have bound := (hbound ε he₁ p).2 c hc hx
  have hfull := bound.2.2.2.2.2.1 RetainedBasicRegister.full
  obtain ⟨hl,hu,hspan⟩ := native_terminal_character_plane D raw z hraw p.1 (materialChartBasis b₀ hx) hfull
  have hcount := measured_active_character_budget (maskAt p.1) (native_oldLine_card (n := n))
    hn (retainedOldMaskLoss_squared pos)
    (native_installed_zero_mask_count D raw ρ sf θ sw donor ds choices K O η hsites p.1)
  refine ⟨⟨bound,hl,hu,hspan,hcount.2,?_⟩,hindex ε he₃ p (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder D)⟩
  exact nativeTerminalScoreFloor_erasure D raw z mc ρ sf θ donor ds b₀ metric δ C code
    ε κ hκ score p (materialChartBasis b₀ hx)

/-- On each actual material chart, the original native interval applies
to every registered table identified with the original one. The only
remaining election is the one already made using the original spray. -/
theorem nativeBasicRankWindow_registered_signed_groups (hn : 6400*(2048+1)≤n)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (hsites : InstalledRewrittenSites (I := I) pos D.name raw choices ρ sf θ sw K O donor ds η)
    (hw : NativeBasicRankWindow D raw z mc ρ sf θ donor ds b₀ metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∀ (p : Paid) (c : D.atlas.centers), D.atlas.bump c p.1=1 →
        ∀ (hx : p.1∈(extChartAt I (c : M)).source) (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)),
          A.held=nativeMeasuredTable D raw z mc ρ θ donor ds δ C code ε p
            (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder D) →
          let β := nativeRegisteredTerminalLabel D raw z b₀ p c hx A.primal
          RegisteredMaterialGroupConclusion A j β (maskAt p.1)
            (13603*(Nat.sqrt n+1)) (n/20) ((31*n+9)/10) (n/20) →
            RegisteredSignedGroupPair A j β (maskAt p.1) := by
  obtain ⟨a,κ,ha,hκ,hall⟩ := nativeBasicRankWindow_signed_every_plateau D raw z mc ρ sf θ sw donor ds
    b₀ metric δ C code hn hraw choices K O η hsites hw
  refine ⟨a,κ,ha,hκ,?_⟩
  intro ε hε
  refine ⟨(hall ε hε).1,?_⟩
  intro p c hc hx A j hB
  obtain ⟨hi,hs⟩ := (hall ε hε).2 p c hc hx
  exact native_registered_signed_groups_at D raw z mc ρ sf θ donor ds b₀ δ C code ε p c hx A j hB hi hs

/-- Preserve an already simultaneous raw election over a whole material
family. The measure is arbitrary: in the original energy construction it
is Lebesgue measure on the original finite rotation parameter. -/
theorem native_registered_atlas_groups_ae {T Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : ℝ) (K : Set T) (mark : T → Paid) (center : T → D.atlas.centers)
    (chart : ∀ a, (mark a).1∈(extChartAt I (center a : M)).source)
    (A : Ω → T → Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (hinputs : ∀ a∈K, nativeTerminalSignedInputs D raw z mc ρ sf θ donor ds b₀ δ C code
      ε (mark a) (center a) (chart a))
    (hindices : ∀ a∈K, nativeMeasuredSignedIndices D raw z mc ρ θ donor ds δ C code
      ε (mark a) (materialChartBasis b₀ (chart a)) (nativeMeasuredSlotOrder D))
    (hB : ∀ u a, a∈K → (A u a).held=nativeMeasuredTable D raw z mc ρ θ donor ds δ C code
      ε (mark a) (materialChartBasis b₀ (chart a)) (nativeMeasuredSlotOrder D))
    (helected : ∀ᵐ u∂μ, ∀ a∈K,
      RegisteredMaterialGroupConclusion (A u a) j
        (nativeRegisteredTerminalLabel D raw z b₀ (mark a) (center a) (chart a) (A u a).primal)
        (maskAt (mark a).1) (13603*(Nat.sqrt n+1)) (n/20) ((31*n+9)/10) (n/20)) :
    ∀ᵐ u∂μ, ∀ a∈K, RegisteredSignedGroupPair (A u a) j
      (nativeRegisteredTerminalLabel D raw z b₀ (mark a) (center a) (chart a) (A u a).primal)
      (maskAt (mark a).1) := by
  filter_upwards [helected] with u hu
  intro a ha
  exact native_registered_signed_groups_at D raw z mc ρ sf θ donor ds b₀ δ C code
    ε (mark a) (center a) (chart a) (A u a) j (hB u a ha) (hinputs a ha) (hindices a ha) (hu a ha)

/-- The numerical interval is chosen before all chart domains and before
the normal rotation parameter. On it an actual material-atlas election
implies both installed signs at every mark for that same parameter. -/
theorem nativeBasicRankWindow_registered_atlas_ae {T Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hn : 6400*(2048+1)≤n) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (hsites : InstalledRewrittenSites (I := I) pos D.name raw choices ρ sf θ sw K O donor ds η)
    (hw : NativeBasicRankWindow D raw z mc ρ sf θ donor ds b₀ metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∀ (L : Set T) (mark : T → Paid) (center : T → D.atlas.centers)
        (chart : ∀ t, (mark t).1∈(extChartAt I (center t : M)).source),
        (∀ t∈L, D.atlas.bump (center t) (mark t).1=1) →
        ∀ (A : Ω → T → Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)),
          (∀ u t, t∈L → (A u t).held=nativeMeasuredTable D raw z mc ρ θ donor ds δ C code
            ε (mark t) (materialChartBasis b₀ (chart t)) (nativeMeasuredSlotOrder D)) →
          (∀ᵐ u∂μ, ∀ t∈L, RegisteredMaterialGroupConclusion (A u t) j
            (nativeRegisteredTerminalLabel D raw z b₀ (mark t) (center t) (chart t) (A u t).primal)
            (maskAt (mark t).1) (13603*(Nat.sqrt n+1)) (n/20) ((31*n+9)/10) (n/20)) →
          ∀ᵐ u∂μ, ∀ t∈L, RegisteredSignedGroupPair (A u t) j
            (nativeRegisteredTerminalLabel D raw z b₀ (mark t) (center t) (chart t) (A u t).primal)
            (maskAt (mark t).1) := by
  obtain ⟨a,κ,ha,hκ,hall⟩ := nativeBasicRankWindow_signed_every_plateau D raw z mc ρ sf θ sw donor ds
    b₀ metric δ C code hn hraw choices K O η hsites hw
  refine ⟨a,κ,ha,hκ,?_⟩
  intro ε hε
  refine ⟨(hall ε hε).1,?_⟩
  intro L mark center chart plateau A j hB helected
  apply native_registered_atlas_groups_ae D raw z mc ρ sf θ donor ds b₀ δ C code μ ε L mark center chart A j
  · intro t ht
    exact ((hall ε hε).2 (mark t) (center t) (plateau t ht) (chart t)).1
  · intro t ht
    exact ((hall ε hε).2 (mark t) (center t) (plateau t ht) (chart t)).2
  · exact hB
  · exact helected

end Actual

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_registered_signed_groups_at
#print axioms CriticalEmbedding.SignedPencils.P03.nativeBasicRankWindow_signed_every_plateau
#print axioms CriticalEmbedding.SignedPencils.P03.nativeBasicRankWindow_registered_signed_groups
#print axioms CriticalEmbedding.SignedPencils.P03.nativeBasicRankWindow_registered_atlas_ae
