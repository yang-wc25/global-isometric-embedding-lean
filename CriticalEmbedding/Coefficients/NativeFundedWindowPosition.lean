import CriticalEmbedding.Coefficients.NativeInvoiceGluing
import CriticalEmbedding.Coefficients.NativeCriticalGraphColumns

/-! The registered working window observes the global three-part
terminal map. Its center offset is evaluated from the difference
of the two actual maps, whether or not the center lies in the
observation window. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 200000

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper
open Continuation NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget.InstalledPacket Installation.ElectedHarmonics Stress
open Convergence Convergence.Smoothing
open scoped Classical ContDiff BigOperators Topology AtlasParameterInstances

open Endpoint Endpoint.InvoicePrimitives CriticalEmbedding.Reference

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IW" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

attribute [local instance] Coefficients.FlagStarRows.rewrittenPlaneFintype
  Coefficients.FlagStarRows.rewrittenFlagFintype

open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.NewBatch09 Installation.TerminalShapeBudget Installation.DonorGramJets
open Installation.NativeAccelerationJets
open scoped InnerProductSpace

section JetLift

variable {n N d : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

private theorem position_actual_lift (w : Window Reg Lab Donor Copy n d N)
    (y : Eu n) (ξ : StrongDual ℝ (Eu n)) :
    (jetWithNativeTangentLift w).lift (w.point y) ((InnerProductSpace.toDual ℝ (Eu n)).symm ξ) =
      dualTangentLift (fderiv ℝ w.old y) ξ := by
  change freeGramRightInverse (fderiv ℝ w.old (undoTerminalPoint w (w.point y))) _ = _
  rw [undoTerminalPoint_left]; rfl

private abbrev chartPositionRead {M : Type*} [TopologicalSpace M]
    (w : Window Reg Lab Donor Copy n d N) (e : OpenPartialHomeomorph M (Eu n))
    (F Fnew : M → Eu N) : Prop :=
  w.old=nativePosition (F ∘ (e.symm : Eu n → M)) w.center w.scale ∧
    (∀ y∈w.domain, (Fnew-F) (e.symm (w.point y))=(w.scale:ℝ) • w.Z y) ∧
    EqOn (nativePosition (Fnew ∘ (e.symm : Eu n → M)) w.center w.scale)
      (fun y => (w.old+w.Z) y-(w.scale:ℝ)⁻¹ • (Fnew-F) (e.symm w.center)) w.domain

private theorem chartPositionOfParts {M : Type*} [TopologicalSpace M]
    (w : Window Reg Lab Donor Copy n d N) (e : OpenPartialHomeomorph M (Eu n))
    (Fpre main strong tangent : M → Eu N)
    (old : w.old = nativePosition (Fpre ∘ (e.symm : Eu n → M)) w.center w.scale)
    (hm : ∀ y ∈ w.domain, main (e.symm (w.point y)) =
      ((w.scale : ℝ) * w.μ) • w.main.position w.center w.scale y)
    (hs : ∀ y ∈ w.domain, strong (e.symm (w.point y)) =
      ((w.scale : ℝ) * w.μ / (2*w.C)) • packetPosition Finset.univ w.b w.donorColumn y)
    (ht : ∀ y ∈ w.domain, tangent (e.symm (w.point y)) =
      ((w.scale : ℝ) * w.μ^2) • w.tangent.position w.center w.scale y) :
    chartPositionRead w e Fpre (Fpre + (main + strong + tangent)) := by
  let U := main + strong + tangent
  have subF : Fpre + U - Fpre = U := by abel
  unfold chartPositionRead
  rw [subF]
  have atPoint (y : Eu n) (hy : y ∈ w.domain) :
      U (e.symm (w.point y)) = (w.scale : ℝ) • w.Z y := by
    change main _ + strong _ + tangent _ =
      (w.scale : ℝ) • (w.μ • w.main.position w.center w.scale y +
        (w.μ/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn y +
        w.μ^2 • w.tangent.position w.center w.scale y)
    rw [hm y hy, hs y hy, ht y hy]
    simp only [smul_add, smul_smul, mul_div_assoc]
  refine ⟨old, atPoint, ?_⟩
  intro y hy
  have horig := congrFun old.symm y
  change (w.scale : ℝ)⁻¹ • (Fpre (e.symm (w.point y)) - Fpre (e.symm w.center)) =
    w.old y at horig
  change (w.scale : ℝ)⁻¹ •
    ((Fpre (e.symm (w.point y)) + U (e.symm (w.point y))) -
     (Fpre (e.symm w.center) + U (e.symm w.center))) =
    (w.old y + w.Z y) - (w.scale : ℝ)⁻¹ • U (e.symm w.center)
  rw [atPoint y hy, ← horig]
  simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ w.scale.property.ne', one_smul]
  abel

end JetLift

section OriginalWindow

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site Donor Copy M : Type*} [Fintype Reg]
  [Fintype Donor] [Fintype Copy] [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IW n) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem positionReadSmooth (T : TerminalFourierData Reg Res Mode M W)
    (slow : ContMDiff (IW n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow) (row : Reg → ℤ) :
    ContMDiff (IW n) 𝓘(ℝ,ℝ) ∞ (T.read row) := by
  change ContMDiff (IW n) 𝓘(ℝ,ℝ) ∞ (fun x => ∑ i : Reg, (row i : ℝ) * T.slow x i)
  apply ContMDiff.sum
  intro i _
  exact (show ContMDiff (IW n) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (row i : ℝ)) from contMDiff_const).mul
    ((contMDiff_pi_module_iff.mp slow) i)

private theorem funded_position_phase_smooth (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (slow : ContMDiff (IW n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow) (o : MainPacket.Event (physicalTerminalLabels «D») N) :
    ContMDiff (IW n) 𝓘(ℝ,ℝ) ∞ (terminalEventAngle (n:=n) T «D» L receive o) := by
  intro x
  let pin := fun _ : Eu n => x
  let p := terminalCarriedChart T «D» L receive pin
  let row := p.eventRow o
  have f : terminalEventAngle (n:=n) T «D» L receive o=T.read row := by
    funext y
    let q := terminalCarriedChart T «D» L receive (fun _ : Eu n => y)
    have same (i : physicalTerminalLabels «D») : q.row i=p.row i := by cases i <;> rfl
    have eq : q.eventRow o=p.eventRow o := by
      cases o <;> simp only [MainPacket.eventRow,MainPacket.atomRow,same]
    change q.slow 0 (q.eventRow o) = T.read row y
    rw [eq]
    exact div_one (T.read row y)
  rw [f]
  exact positionReadSmooth T slow row x

-- Form the chart pullback with its fibre still abstract. In particular,
-- the two occurrences of the pulled-back inner product use the same instance.
private abbrev positionBare (T : TerminalFourierData Reg Res Mode M W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (receive : Ax → Fin (m+1)) (payer : Donor → Fin m)
    (phase strength : Fin (m+1) → M → ℝ) (F : M → Eu N) (pull : Eu n → M)
    (base : Window Reg (physicalTerminalLabels H) Donor Copy n N N) :
    Window Reg (physicalTerminalLabels H) Donor Copy n N N :=
  receiptCarriedWindow (terminalFourierChartData T pull) (terminalDebitChartData H pull)
    (fun y => L (pull y)) receive payer (fun i => phase i ∘ pull)
    (fun i => strength i ∘ pull) (F ∘ pull) base

end OriginalWindow

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ε : ℝ) {W : M → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
local notation "Site" => RetainedSite n («D».beforePulse+1)

local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Axis" => Fin («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

variable {«D» raw z m ε}
variable (H : SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) (RetainedSite n («D».beforePulse+1)) M)
  (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M W)
  (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (L : ∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Target)
  (phase strength : Axis → M → ℝ) (pieces : Group → Fin 2 → M → ℝ) (F : M → Target)
  (e : OpenPartialHomeomorph M Model)
local notation "pay" => nativeFundedMaterials (N := criticalDim n) «D» H z m raw rawSmooth ε pieces T L phase strength
local notation "inv" => (e.symm : Model → M)
local notation "ChartPlan" => nativeInvoicePlan (N := criticalDim n) «D» z m raw inv ε pieces (terminalDebitChartData H inv)
local notation "Local" => Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2)
  n (criticalDim n) (criticalDim n)
variable (baseWindow : Local) (payScale : (ChartPlan).Entry → ℝ) (payWidth : (ChartPlan).Entry → Installation.TerminalMetricBudget.Scale)
local notation "start" => withRegisteredNativeInvoice (N := criticalDim n) «D» H z m raw ε pieces inv baseWindow payScale payWidth
local notation "Qlast" => (fun x : M => fundedTerminalWeakReader (L x))
local notation "Alast" => (fun i x => fundedTerminalNamedAxis (L x) i)
local notation "endMap" s:arg μ:arg C:arg => terminalInstalledMap T H Qlast Alast pay F s μ C

/-- The paid terminal program has the same main packet, copy partition,
donor columns, covectors and old map as its literal native window.
This pointwise identity is uniform in the reference fibres. In particular
it applies to the finite-dimensional normal spaces of the reference map. -/
theorem funded_window_position
    (he : e∈IsManifold.maximalAtlas IM ∞ M) (U : Set Model) (opened : IsOpen U) (target : U⊆e.target)
    (hF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x))
    (slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ T.slow)
    (ph : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (phase i))
    (s : Installation.TerminalMetricBudget.Scale) (μ C₀ : ℝ) (sr : baseWindow.scale=s) (mu : baseWindow.μ=μ) (co : baseWindow.C=C₀)
    (op : IsOpen baseWindow.domain) (domain : MapsTo baseWindow.point baseWindow.domain U) :
    let pull := (e.symm : Model → M)
    let registered : Local := withRegisteredNativeInvoice (N:=criticalDim n) «D» H z m raw ε pieces pull baseWindow payScale payWidth
    let bare : Local := positionBare (n := n) (N := criticalDim n) (m := «D».beforePulse)
      (W := W) T H L id id phase strength F pull registered
    let w : Local := jetWithNativeTangentLift bare
    chartPositionRead w e F (endMap s μ C₀) := by
  intro pull registered bare w
  have matRead : (pay).Reads w e U :=
    native_funded_materials_read (N := criticalDim n) «D» H z m raw rawSmooth ε pieces T L
      phase strength slow ph e he U target F baseWindow payScale payWidth
  have phaseOK (o) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((pay).phase o) := funded_position_phase_smooth T H L id slow o
  have lift : ∀ y∈w.domain,∀ ξ : StrongDual ℝ Model,
      w.lift (w.point y) ((InnerProductSpace.toDual ℝ Model).symm ξ)=dualTangentLift (fderiv ℝ w.old y) ξ :=
    fun y _ ξ => position_actual_lift bare y ξ
  have same : w.old=nativePosition (F ∘ inv) w.center w.scale := rfl
  obtain ⟨strong,tangent⟩ := terminalReceiverPositions_native_read (pay) F w e he U opened target op domain
    hF inj phaseOK (fun _ _ => rfl) lift matRead
  have hs : w.scale=s := sr
  have hm : w.μ=μ := mu
  have hc : w.C=C₀ := co
  apply chartPositionOfParts w e F (terminalMainPhysical T H Qlast Alast s μ)
    (terminalStrongPosition (pay) s μ C₀) (terminalTangentPosition (pay) F s μ) same
  · intro y _
    rw [←hs,←hm]
    exact terminalMainPhysical_native_read T H Qlast Alast (inv) w.center w.scale w.μ y
      (fun i _ => fundedTerminalNamedAxis_norm _ i)
  · intro y hy
    rw [←hs,←hm,←hc]
    exact strong hy
  · intro y hy
    rw [←hs,←hm]
    exact tangent hy

#print axioms funded_window_position
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
