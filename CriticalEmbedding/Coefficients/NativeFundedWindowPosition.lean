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


private theorem positionOfCarriedMaterials
    (T : TerminalFourierData Reg Res Mode M W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (receive : Ax → Fin (m+1)) (payer : Donor → Fin m)
    (phase strength : Fin (m+1) → M → ℝ) (F : M → Eu N)
    (e : OpenPartialHomeomorph M (Eu n))
    (base : Window Reg (physicalTerminalLabels H) Donor Copy n N N)
    (mat : TerminalReceiverMaterials (physicalTerminalLabels H) Donor Copy M n N N)
    (he : e∈IsManifold.maximalAtlas (IW n) ∞ M) (U : Set (Eu n)) (opened : IsOpen U) (target : U⊆e.target)
    (hF : ContMDiff (IW n) (IW N) ∞ F) (inj : ∀ x,Injective (mfderiv (IW n) (IW N) F x))
    (phaseOK : ∀ o,ContMDiff (IW n) 𝓘(ℝ,ℝ) ∞ (mat.phase o))
    (s : Installation.TerminalMetricBudget.Scale) (μ C₀ : ℝ) (sr : base.scale=s) (mu : base.μ=μ) (co : base.C=C₀)
    (op : IsOpen base.domain) (domain : MapsTo base.point base.domain U) :
    let pull := (e.symm : Eu n → M)
    let bare := positionBare T H L receive payer phase strength F pull base
    let w := jetWithNativeTangentLift bare
    mat.Reads w e U →
    chartPositionRead w e F (terminalInstalledMap T H (fun x => fundedTerminalWeakReader (L x))
      (fun i x => fundedTerminalNamedAxis (L x) (receive i)) mat F s μ C₀) := by
  intro pull bare w matRead
  have lift : ∀ y∈w.domain,∀ ξ : StrongDual ℝ (Eu n),
      w.lift (w.point y) ((InnerProductSpace.toDual ℝ (Eu n)).symm ξ)=dualTangentLift (fderiv ℝ w.old y) ξ :=
    fun y _ ξ => position_actual_lift bare y ξ
  have same : w.old=nativePosition (F ∘ pull) w.center w.scale := rfl
  obtain ⟨strong,tangent⟩ := terminalReceiverPositions_native_read mat F w e he U opened target op domain
    hF inj phaseOK (fun _ _ => rfl) lift matRead
  have hs : w.scale=s := sr
  have hm : w.μ=μ := mu
  have hc : w.C=C₀ := co
  let Q := fun x => fundedTerminalWeakReader (L x)
  let axes := fun i x => fundedTerminalNamedAxis (L x) (receive i)
  refine chartPositionOfParts w e F (terminalMainPhysical T H Q axes s μ)
    (terminalStrongPosition mat s μ C₀) (terminalTangentPosition mat F s μ) same ?_ ?_ ?_
  · intro y _
    rw [←hs,←hm]
    exact terminalMainPhysical_native_read T H Q axes pull w.center w.scale w.μ y
      (fun i _ => fundedTerminalNamedAxis_norm _ (receive i))
  · intro y hy
    rw [←hs,←hm,←hc]
    exact strong hy
  · intro y hy
    rw [←hs,←hm]
    exact tangent hy

end OriginalWindow

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [IsManifold (IW n) ∞ M] [BoundarylessManifold (IW n) M] [CompactSpace M] {pos : 0<n}
  {«D» : NativeInventory (IW n) M n pos} {Nmin : Fin 2 → ℕ}
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The actual three-part installed map reads the registered chart window,
including its old position, displacement and the offset at the center. -/
theorem funded_window_position
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n} {ε : ℝ}
    (H : SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M W)
    (rawSmooth : ∀ i,ContMDiff (IW n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (L : ∀ x : M,WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase strength : Fin («D».beforePulse+1) → M → ℝ)
    (pieces : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n)) → Fin 2 → M → ℝ)
    (F : M → Eu N) (e : OpenPartialHomeomorph M (Eu n))
    (baseWindow : Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) n N N)
    (payScale : (nativeInvoicePlan (N:=N) «D» z m raw (e.symm : Eu n → M) ε pieces
      (terminalDebitChartData H (e.symm : Eu n → M))).Entry → ℝ)
    (payWidth : (nativeInvoicePlan (N:=N) «D» z m raw (e.symm : Eu n → M) ε pieces
      (terminalDebitChartData H (e.symm : Eu n → M))).Entry → Installation.TerminalMetricBudget.Scale)
    (he : e∈IsManifold.maximalAtlas (IW n) ∞ M) (U : Set (Eu n)) (opened : IsOpen U) (target : U⊆e.target)
    (hF : ContMDiff (IW n) (IW N) ∞ F) (inj : ∀ x,Injective (mfderiv (IW n) (IW N) F x))
    (slow : ContMDiff (IW n) 𝓘(ℝ,Register n → ℝ) ∞ T.slow)
    (ph : ∀ i,ContMDiff (IW n) 𝓘(ℝ,ℝ) ∞ (phase i))
    (s : Installation.TerminalMetricBudget.Scale) (μ C₀ : ℝ) (sr : baseWindow.scale=s) (mu : baseWindow.μ=μ) (co : baseWindow.C=C₀)
    (op : IsOpen baseWindow.domain) (domain : MapsTo baseWindow.point baseWindow.domain U) :
    let pull := (e.symm : Eu n → M)
    let registered := withRegisteredNativeInvoice (N:=N) «D» H z m raw ε pieces pull baseWindow payScale payWidth
    let bare := positionBare T H L id id phase strength F pull registered
    let w := jetWithNativeTangentLift bare
    let mat := nativeFundedMaterials (N:=N) «D» H z m raw rawSmooth ε pieces T L phase strength
    chartPositionRead w e F (terminalInstalledMap T H (fun x => fundedTerminalWeakReader (L x))
      (fun i x => fundedTerminalNamedAxis (L x) i) mat F s μ C₀) := by
  intro pull registered bare w mat
  exact positionOfCarriedMaterials T H L id id phase strength F e registered mat he U opened target hF inj
    (funded_position_phase_smooth T H L id slow) s μ C₀ sr mu co op domain
    (native_funded_materials_read (N:=N) «D» H z m raw rawSmooth ε pieces T L
      phase strength slow ph e he U target F baseWindow payScale payWidth)

#print axioms funded_window_position
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
