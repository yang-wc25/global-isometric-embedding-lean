import CriticalEmbedding.Endpoint.NativeInstalledRowErrors

/-! The six prices used by the physical terminal window are independent
of all pulse and terminal widths. The material phases come directly
from the registered integer characters and the two original banks. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint
open Function Set Filter Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.NativeCircleJets
open Installation.TerminalShapeBudget Installation.FirstJetClass Installation.PolarGap Installation.DonorGramJets
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 CriticalEmbedding.NewBatch06 Correction.Phase1
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private abbrev OldWidth := {r : ℝ // 0<r}

section Prices

variable {n m N : ℕ} {Ord Res Ax Mode Site : Type*}

/-- Unit widths give exactly the same totals and row charges as the
physical widths since none of the six totals uses a radius field. -/
def explicitWindowPrices
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ) :
    HistoryPrices :=
  let one : OldWidth := ⟨1,zero_lt_one⟩
  let main := nativeMainPrices H one mask slots C proj J N m
  let tang := nativeTangentPrices (n:=n) one cov inversePrice
  { main := ⟨max main.total 0,le_max_right _ _⟩
    tangent := ⟨max tang.total 0,le_max_right _ _⟩
    oldFirst := ⟨max C 0,le_max_right _ _⟩
    columnPositive := ⟨max C 0,le_max_right _ _⟩
    mainError := ⟨max (∑ i : Label H × Fin N,
      (coef i.1*main.mask i.1*main.accel i.1)*((2:ℝ)^J*main.transport i.1)) 0,le_max_right _ _⟩
    donorError := ⟨max ((2:ℝ)^J*C) 0,le_max_right _ _⟩ }

theorem explicitWindowPrices_covers {Reg : Type*}
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ)
    (r : OldWidth) (w : Window Reg (Label H) (Fin m) (Fin 2) n N N)
    (hmain : w.mainPrices=nativeMainPrices H r mask slots C proj J N m)
    (htan : w.tangentPrices=nativeTangentPrices (n:=n) r cov inversePrice)
    (hold : w.oldPrice=C) (hcol : ∀ j,w.columnPrice j=C)
    (hcoef : ∀ i,w.coeffPrice i=coef i.1*w.mainPrices.mask i.1*w.mainPrices.accel i.1)
    (herr : ∀ i,w.mainError i=(2:ℝ)^J*w.mainPrices.transport i.1)
    (hdonor : ∀ j,w.donorError j=(2:ℝ)^J*C) :
    (explicitWindowPrices H J m N mask coef proj C inversePrice slots cov).Covers w := by
  unfold HistoryPrices.Covers
  simp only [hcoef,herr,hmain,htan,hold,hcol,hdonor]
  exact ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _,fun _ => le_max_left _ _,
    le_max_left _ _,fun _ => le_max_left _ _⟩

end Prices

open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation.ElectedHarmonics Stress Matrix
open scoped AtlasParameterInstances

private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos) {Ord : Type*} {Nmin : Fin 2 → ℕ}
local notation "Ax" => Fin («D».beforePulse+1)
open Coefficients.DirectedMasterFunding

variable {Q Ax' Site' : Type*}

/-- The original slow scalar on a funded label. Every occurrence of the
same old row or bank character has the same material phase. -/
def fundedMaterialPhase (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ)
    (inv : Eu n → M) (H : SlowDebit.FourPartData Q (OldLabel n) Ax' (PublicMode n) Site' (Eu n)) :
    Label H → Eu n → ℝ :=
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw (.inl j))
  Sum.elim (fun j => G (.inl (.inl j.val)) ∘ inv)
    (fun j => CoupledQuint.bankPotential G j.2.2.1.val.1
      (CoupledQuint.publicCoefficient (j.2.2.1.val.2,j.2.2.2)) ∘ inv)

theorem fundedMaterialPhase_smooth (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i,ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (H : SlowDebit.FourPartData Q (OldLabel n) Ax' (PublicMode n) Site' (Eu n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (inside : U⊆e.target) :
    ∀ i,ContDiffOn ℝ ∞ (fundedMaterialPhase «D» z raw e.symm H i) U := by
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw (.inl j))
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => smooth (.inl j))
  have pull (g : M → ℝ) (reg : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (g ∘ (e.symm : Eu n → M)) U :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside
  intro i
  cases i with
  | inl j => exact pull _ (hg _)
  | inr j => exact pull _ (linearMaterialPotential_smooth _ _ (fun k => hg (.inr (j.2.2.1.val.1,k))))

/-- Registering the actual Fourier coefficients preserves precisely
these phases, for every placement and every material pulse reading. -/
theorem carried_phase_fundedMaterialPhase {N : ℕ} {W : Eu n → Type*}
    [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M)
    (source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (H : SlowDebit.FourPartData Q (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) Site' (Eu n))
    (L : ∀ x,WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) :
    (carriedMainPacket (registeredTerminalFourier «D» source z raw inv) H L id).phase=
      fundedMaterialPhase «D» z raw inv H := by
  let T := registeredTerminalFourier «D» source z raw inv
  funext i
  rw [carriedMainPacket_phase]
  have read : materialPhase T H i=T.read (baseRow T H i) := by
    funext x
    change T.read (baseRow T H i) x / 1=_
    rw [div_one]
  rw [show materialPhase (registeredTerminalFourier «D» source z raw inv) H i=T.read (baseRow T H i) from read]
  cases i with
  | inl j => exact registeredTerminalFourier_old «D» source z raw inv j.val
  | inr j => exact registeredTerminalFourier_public «D» source z raw inv j.2.2.1.val.1 (j.2.2.1.val.2,j.2.2.2)

#print axioms explicitWindowPrices_covers
#print axioms carried_phase_fundedMaterialPhase

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
