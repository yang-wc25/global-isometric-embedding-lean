import CriticalEmbedding.Coefficients.NativeElectedKernelPencil
import CriticalEmbedding.Coefficients.OriginalCompleteNormalPacket
import CriticalEmbedding.Coefficients.NativeElectedPulseMean
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Endpoint.NativePaymentValidity


/-! The ordinary donor amplitude is evaluated with its inner selector.
The optional mask and the solved phases keep the outer selector.
The reference pulse fields are the ones chosen before either graph. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open Installation.FiniteInstallationFamily
open CriticalEmbedding.Endpoint

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (r : OldLine n → M → ℝ) (ratios : Fin «D».beforePulse → ℝ) (rp rt strength : ℝ)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "energy₀" => materialReferencePulseEnergy «D» raw z m ρ θ ds ε weight weak fields strength
local notation "outer₀" => materialEnergyDebit «D» raw z m ρ sf θ d ds ε δ C code r ratios rp rt strength
  (fun _ => 1) energy₀
local notation "left₀" => (fun i : Fin «D».beforePulse => physicalDonorWeight σ target₀ strength (Fin.castSucc i))

/-- The debit of the installed inner donor recipe, with independent
prescribed material energies at all residual labels. -/
def electedInnerDebit :
    SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M :=
  {outer₀ with ordinaryWeight := left₀}
#print axioms electedInnerDebit
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

open Bundle Manifold Matrix CriticalEmbedding.Phase1
open scoped BigOperators InnerProductSpace Bundle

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

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Mark" => PaidMark n M lo hi
local notation "OldHeld" e':arg y:arg => nativeOriginalHeldOperator
  (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
  (code := code) «D» raw z m ρ θ d ds δ C e' y

def originalMaterialSigns (e' : ℝ) : Prop :=
  ∀ y : Mark,∀ Q : originalHeldForms (I := IM) y.1 (OldHeld e' y),Q≠0 →
    n/8≤sigPos Q.val.toQuadraticMap ∧ n/8≤sigNeg Q.val.toQuadraticMap
#print axioms originalMaterialSigns
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

/-! Definite planes for arbitrary nominated stresses of the actual
terminal frame. Its axes are chosen from the original normal splitting
before all graph histories and material chart contractions. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

private theorem signedFrameOfRank {X : Type*} {x y z : X} {A B C : Prop}
    (P Q : X → Prop) (rank : x = y ∧ A ∧ B ∧ C) (ambient : y = z)
    (pencil : P z) (planes : Q z) : P x ∧ A ∧ B ∧ Q x := by
  have e := (rank.1.trans ambient).symm
  exact ⟨(congrArg P e).mp pencil, rank.2.1, rank.2.2.1, (congrArg Q e).mp planes⟩

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance nativeElectedSignedFramesCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
section FrameFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

private abbrev frameModelNorm : NormedAddCommGroup (SymmetricSquare Model) :=
  squareNorm (V := Model)
private abbrev frameModelSpace : NormedSpace ℝ (SymmetricSquare Model) := inferInstance
private abbrev frameModelFinite : FiniteDimensional ℝ (SymmetricSquare Model) := inferInstance
end FrameFiberNorms
attribute [local instance] frameModelNorm frameModelSpace frameModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open _root_.CriticalEmbedding.Endpoint SignedPencils.P04
open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

section SignPlanes

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open CriticalEmbedding.NewBatch01 GlobalEmbedding.Upgrade FundedInertia

private local instance signedFormAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Signed planes in the true cotangent fiber, on either side of each
nonzero stress in the residual kernel. This uses the inertia already
elected on the original physical held map. -/
theorem materialKernel_sign_planes {lo hi : ℝ}
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
    (signs : originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε)
    (k : PaidMark n M lo hi) :
    let K := materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B q k
    ∀ t : K,t≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ V : Submodule ℝ (TangentSpace IM k.1 →L[ℝ] ℝ),Module.finrank ℝ V=n/9 ∧
        ∀ u∈V,u≠0 → 0<sign*originalSquare (I := IM) k.1 u t.val := by
  intro K t nonzero sign hsign
  let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
  have held : t.val∈G.ker := by
    obtain ⟨v,_,hv⟩ := t.property
    change v.val = t.val at hv
    exact (congrArg (fun w => w ∈ G.ker) hv).mp v.property
  let v : G.ker := ⟨t.val,held⟩
  let Q := originalHeldFormsEquiv k.1 G v
  have hQ : Q≠0 := by
    intro zero
    have hv : v=0 := (originalHeldFormsEquiv k.1 G).map_eq_zero_iff.mp zero
    have hv₀ : v.val = 0 := congrArg (fun w : G.ker => w.val) hv
    exact nonzero (Subtype.ext hv₀)
  obtain ⟨hp,hn⟩ := signs k Q hQ
  have size : n/9 ≤ n/8 := by omega
  have index : n/9 ≤ signedInertiaIndex Q.val.toQuadraticMap sign := by
    rcases hsign with rfl | rfl
    · rw [signedInertiaIndex_one_eq_sigPos]
      exact size.trans hp
    · rw [signedInertiaIndex_neg_one_eq_sigNeg]
      exact size.trans hn
  obtain ⟨V,dim,good⟩ := exists_definite_testPlane_of_index Q.val.toQuadraticMap sign index
  refine ⟨V,dim,?_⟩
  intro u hu ne
  have same : Q.val.toQuadraticMap u=originalSquare (I := IM) k.1 u t.val :=
    originalHeldForms_diagonal k.1 G v u
  exact (congrArg (fun a : ℝ => 0 < sign * a) same).mp (good u hu ne)

end SignPlanes

section Complete

local notation "Rows" => Fin («D».beforePulse+1)

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

local notation "data₁" => _root_.CriticalEmbedding.Endpoint.innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := _root_.CriticalEmbedding.Endpoint.innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
  let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => NativeStress.ElectedRows.PacketColumns.realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "time₁" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulse₁ x))
local notation "Amb" => ReferenceAmbient n

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i (Prod.fst v))
variable (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "rot₀" => materialRawDecode (n := n) parameter
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rot₀ time₁ chartPoint
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength

/-- Choose the local horizontal frame and every measured and spare axis
from the actual graph. The physical kernel and both original signed
planes then work for every later terminal scale and chart point. -/
theorem exists_signed_placed_frame (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (signs : originalMaterialSigns «D» raw z m ρ θ d ds δ C code
      (lo := materialPulseLower 4) (hi := materialPulseUpper 4) ε) (x₀ : M) :
    let patch := {x : M | ‖(Nrm x).starProjection-(Nrm x₀).starProjection‖<1}
    let names := NativeStress.completeOutputOrder «D».beforePulse ((2*n-1)-n)
    IsOpen patch ∧ x₀∈patch ∧
    ∃ basis : ∀ x,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
    ∃ observer : M → CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] Amb,
      ContMDiffOn IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] Amb) ∞ observer patch ∧
      (∀ x∈patch,observer x=(Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap) ∧
    ∃ S : ∀ x,CriticalEmbedding.E ((«D».beforePulse+1)+((2*n-1)-n)) →ₗᵢ[ℝ] normalSpace (I := IM) graph₀ x,
      _root_.CriticalEmbedding.Endpoint.recipeInitialColumns names graph₀ S (graphCols).weak=graphCols ∧
      ∀ (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y∈(extChartAt IM c).target),
        let inv := (extChartAt IM c).symm
        let point := fun v : Model => center+(s:ℝ) • v
        let r := point y
        let x := inv r
        let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
        let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
        let T := chartFourier inv
        let H := materialChartDebit debit inv
        let L := fun v : Model => splitAt (inv v)
        let packet := NativeStress.ElectedRows.PacketColumns.carriedMainPacket T H L id
        let carry := _root_.CriticalEmbedding.Endpoint.recipeCarriedAxes graph₀ S endState endCarry
        let pulseVector := fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
        let F := _root_.CriticalEmbedding.Endpoint.recipeTerminalFrame names data₁ fraction inv point (fun u => carry (inv (point u))) pulseVector
        let full := installedFrameContraction b hx (fun v w =>
          F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w))
        ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField b ord₄ imm parameter mark full.ker ∧
        Surjective full ∧ Module.finrank ℝ full.ker=n ∧
          ∀ t : full.ker,t≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
          ∃ V : Submodule ℝ (TangentSpace IM x →L[ℝ] ℝ),Module.finrank ℝ V=n/9 ∧
            ∀ u∈V,u≠0 → 0<sign*originalSquare (I := IM) x u t.val := by
  intro patch names
  obtain ⟨openPatch,atCenter,basis,observer,smooth,obs,S,same,horizontal⟩ :=
    NativeStress.exists_inner_complete_frame (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
      («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ)
      (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight) (u := u)
      (height := height) (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door)
      (weak := weak) (hw := mem₄) (hw₁ := bound₄) (hunit := unit₄) names href imm x₀
  refine ⟨openPatch,atCenter,basis,observer,smooth,obs,S,same,?_⟩
  intro c center s y hy inv point r x hx mark T H L packet carry pulseVector F full
  have rank := electedFrame_rank (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
    («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (fields := fields)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    (Radii := Radii) (baseField := baseField) (spray := spray) (parameter := parameter)
    (ord := ord) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio)
    hf hsolved hs rangeσ marked b metric imm rad geom (fun k => (rot.2.1 k).2) c center s y hy
  exact signedFrameOfRank
    (ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField b ord₄ imm parameter mark)
    (fun K : Submodule ℝ (Old x) =>
      ∀ t : K,t≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
        ∃ V : Submodule ℝ (TangentSpace IM x →L[ℝ] ℝ),Module.finrank ℝ V=n/9 ∧
          ∀ u∈V,u≠0 → 0<sign*originalSquare (I := IM) x u t.val)
    rank
    (electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField
      (materialPulseInterval 4).2.1 spray rot₀ pulse₁ x (angles₀ s x))
    (OriginalFourRotation.pencil_at «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField b ord₄ imm
      parameter rot mark)
    (materialKernel_sign_planes «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      materialRad baseField rot₀ signs mark)

end Complete

#print axioms signedFrameOfRank
#print axioms materialKernel_sign_planes
#print axioms exists_signed_placed_frame

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
