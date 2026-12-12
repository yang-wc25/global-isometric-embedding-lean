import CriticalEmbedding.Coefficients.NativeOriginalInstalledCorrection
import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail

/-! Apply the later analytic refinement at the particular terminal
map and material scale of the full held window receipt. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline

section PaymentReduction
open scoped BigOperators Classical
local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
universe uExtendedOrd uExtendedFiber

private abbrev PaymentFiber (B : Type) :=
  PiLp 2 (fun _ : PUnit.{uExtendedFiber+1} => B)

private def paymentFiberEquiv {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    PaymentFiber.{uExtendedFiber} B ≃ₗᵢ[ℝ] B where
  toFun x := x PUnit.unit
  invFun b := WithLp.toLp 2 (fun _ => b)
  left_inv x := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique] <;> rfl

private def paymentRead {k : ℕ} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    WithLp 2 (Eu k × PaymentFiber.{uExtendedFiber} B) →ₗᵢ[ℝ] WithLp 2 (Eu k × B) :=
  (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (Eu k))
    (paymentFiberEquiv.{uExtendedFiber} (B := B))).toLinearIsometry

/-- Reparametrizing the weak fibre by an isometry preserves its projection. -/
private theorem paymentProjection {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B] {k N : ℕ} (L : WithLp 2 (Eu k × B) →ₗᵢ[ℝ] Eu N) :
    let Q := (terminalWeakReader L).toContinuousLinearMap
    let R := (terminalWeakReader (L.comp paymentRead.{uExtendedFiber})).toContinuousLinearMap
    R.comp R.adjoint = Q.comp Q.adjoint := by
  intro Q R
  let e := paymentFiberEquiv.{uExtendedFiber} (B := B)
  apply ContinuousLinearMap.ext
  intro x
  change Q (e ((Q.comp (e : PaymentFiber.{uExtendedFiber} B →L[ℝ] B)).adjoint x)) =
    Q (Q.adjoint x)
  rw [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm] <;>
    exact congrArg Q (e.apply_symm_apply (Q.adjoint x))

private def paymentFourier {Reg Res Mode X : Type} {W : X → Type}
    (T : TerminalFourierData Reg Res Mode X W) :
    TerminalFourierData Reg Res Mode X (fun x => PaymentFiber.{uExtendedFiber} (W x)) :=
  ⟨T.slow,T.primaryU,T.primaryV,T.residualRow,
    fun i x j => WithLp.toLp 2 (fun _ => T.cosAccel i x j),
    fun i x j => WithLp.toLp 2 (fun _ => T.sinAccel i x j)⟩

private def paymentDebit {Ord Res Axis Mode Site X : Type}
    (debit : SlowDebit.FourPartData Ord Res Axis Mode Site X) :
    SlowDebit.FourPartData (ULift.{uExtendedOrd} Ord) Res Axis Mode Site X :=
  ⟨debit.ordinary.map ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩,
    debit.residual,debit.axes,debit.modes,debit.sites,
    debit.ordinaryRatio ∘ ULift.down,debit.pulseRatio,debit.terminalRatio,debit.masterAmplitude,
    debit.ordinaryWeight ∘ ULift.down,debit.ordinaryPhase ∘ ULift.down,
    debit.pulseAmplitude,debit.pulseEnergy,debit.pulsePhase,debit.residualMask,
    debit.residualEnergy,debit.residualPhase,debit.cutoff,debit.code,debit.primaryU,debit.primaryV⟩

private theorem paymentPacketEq.{uOrd,uFiber} {n N m : ℕ} {Reg Ord Res Axis Mode Site : Type} [Fintype Reg]
    {W : Eu n → Type} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [∀ x, CompleteSpace (W x)] (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Axis Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Axis → Fin (m+1)) :
    carriedMainPacket (paymentFourier.{uFiber} T) (paymentDebit.{uOrd} data)
      (fun x => (L x).comp paymentRead.{uFiber}) receive = carriedMainPacket T data L receive := by
  unfold carriedMainPacket Installation.TerminalMetricBudget.InstalledPacket.packet
  congr 1
  all_goals first
    | rfl
    | (funext i; cases i <;> rfl)
    | (funext i x; cases i <;> first | rfl | exact paymentProjection.{uFiber} (L x))

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Src" => Eu n
local notation "Groups" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- Restrict a polymorphic payment statement to the finite installation.
The lifted ordinary labels are absent from the event table. A single copy of
the weak fibre keeps every actual acceleration and projection. -/
theorem finiteInstallationPaymentFirsts {Nmin : Fin 2 → ℕ}
    {z : NativeInteger n pos Nmin} {choices : MasterChoices n}
    {raw : «D».Inputs → M → ℝ} {sf : OldLine n → M → ℝ} {cut η : Site → M → ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
    {ψ : Groups → Fin 2 → M → ℝ} {ε : ℝ} {Φ : M → Ax → ℝ}
    (h : WholePaymentFirsts.{_,uExtendedOrd,uExtendedFiber} «D» z choices raw sf cut η C code ψ ε Φ) :
    WholePaymentFirsts.{_,0,0} «D» z choices raw sf cut η C code ψ ε Φ := by
  classical
  unfold WholePaymentFirsts
  intro G V N Ord W nw iw cw T debit L strength e chart inv data F old pairs recvs physical initial price width v y hy target evt c
  let W' (x : Src) := PaymentFiber.{uExtendedFiber} (W x)
  let T' := paymentFourier.{uExtendedFiber} T
  let debit' := paymentDebit.{uExtendedOrd} debit
  let L' (x : Src) : WithLp 2 (Eu («D».beforePulse+1) × W' x) →ₗᵢ[ℝ] Eu N :=
    (L x).comp paymentRead.{uExtendedFiber}
  let data' := nativeSiteMenu «D» (withNativeResidualMasks «D» debit' sf η inv) cut inv C V
  let F' := registeredTerminalFourier «D» T' z raw inv
  have mainEq : carriedMainPacket F' data' L' id = carriedMainPacket F data L id :=
    paymentPacketEq.{uExtendedOrd,uExtendedFiber} F data L id
  -- The price and width fields do not enter the first-derivative identity.
  -- The projected funding plans agree on each actual pair and receiver.
  have paid := h T' debit' L' strength e chart physical initial
    (fun _ => 0) (fun _ => initial.scale) y hy target evt c
  dsimp only [carriedTerminalWindow] at paid
  rw [mainEq] at paid
  rcases evt with ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,ch⟩ | ⟨⟨i,hi⟩,ch⟩
  · cases i <;> cases j <;> exact paid
  · cases i <;> exact paid

end PaymentReduction

private theorem analytic_total_ratio {m : ℕ} {τ A : ℝ} {t : Fin m → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ j, t j ∈ Ioc (0:ℝ) 1) (hA : A ∈ Ioc (0:ℝ) 1) :
    0 < A * totalRatio τ t ∧ A * totalRatio τ t ≤ 1 := by
  have pos : 0 < ∏ j, t j := Finset.prod_pos fun j _ => (ht j).1
  have unit : (∏ j, t j) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
  exact ⟨mul_pos hA.1 (mul_pos hτ.1 pos),
    (mul_le_of_le_one_right hA.1.le ((mul_le_of_le_one_right hτ.1.le unit).trans hτ.2)).trans hA.2⟩

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) analyticHistoryFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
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
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev analyticHistoryRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (analyticHistoryRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev analyticHistoryWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => analyticHistoryWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "ordinaryRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initialGraphₚ prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "paidColumnsₚ" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width ordinaryRatesₚ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paidColumnsₚ physical width ordinaryRatesₚ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
private abbrev analyticHistoryChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => analyticHistoryChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev analyticHistoryFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "firstGradeₚ" => analyticHistoryFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (And.left entrySpec) (And.left (And.right entrySpec))
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => analyticHistoryWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

/-- Analytic data for the very map and scale of this concrete
terminal history. The center may still be selected afterwards. -/
def OriginalMeasuredAnalyticAt (L α : ℝ) : Prop :=
  ∀ c : «ι» → Model,∃ small : (terminalWidth:ℝ)≤1,
    OriginalAnalyticRefinement atlas blocks g Fout c terminalWidth small αt L α guard hg analytic

/-- One chart can reuse the measured entrance independently of the
chosen origins without buying a different raw file or width. -/
theorem original_measured_analytic_at (L α : ℝ)
    (entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg))
    (full : OriginalInstalledFirstTable (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
        (blocks.block 1).grade (blocks.block 0).ε entry)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (hp : 0<αt) (unit : αt≤1)
    (receipt : ∀ (F : M → Target) (c : «ι» → Model) (e : Installation.FiniteInstallationFamily.Scale) (small : (e:ℝ)≤1)
      (μ : ℝ),0<μ → μ≤1 → ContMDiff IM 𝓘(ℝ,Target) ∞ F →
      BlockEntrance (PhysicalIterationStandard atlas c e small blocks.block g F ((e:ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c e) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ →
      NativeReferenceSecondThird atlas c e (1/2) F →
      (∀ i j,2≤j → j≤(blocks.block 1).grade → ∀ y∈atlas.observationSet c e i,
        (entry^(blocks.block 0).ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c e F i)) y‖≤1/2) →
      OriginalAnalyticRefinement atlas blocks g F c e small μ L α guard hg analytic) :
    OriginalMeasuredAnalyticAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) L α := by
  intro c
  obtain ⟨small,_,first,_,_,_⟩ := entrance c
  exact ⟨small,receipt _ c terminalWidth small αt hp unit smooth first (full c).1 (full c).2⟩

/-- The chart costs precede the selected ratios, scalar amplitude and
horizontal map. Its held pulse, terminal map and window starts agree
in the reference, Gram and localized component accounts. -/
def OriginalAnalyticComponentHistory (L α : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (entry/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε entry ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L α ∧
        ∃ err : ℝ,FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (entry/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- Enhance the same chosen passive material starts at every cap.
The analytic receipt acts directly on the displayed last map. -/
theorem OriginalCorrectionComponentHistory.measured_refinement {shapeOrder G : ℕ}
    {charge fund upper lower stages column bill held τ A fee η : ℝ}
    {hist : «ι» → HistoryPrices} {fees : «ι» → FundedShapeCaps} {t : Fin (bCount+1) → ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u}
    (L α : ℝ)
    (source : OriginalCorrectionComponentHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) U shapeOrder G charge fund upper lower stages column bill hist fees
      held τ t A fee η u pl)
    (hτ : τ∈Ioc (0:ℝ) 1) (ht : ∀ j,t j∈Ioc (0:ℝ) 1) (hA : A∈Ioc (0:ℝ) 1)
    (receipt : ∀ (F : M → Target) (c : «ι» → Model) (e : Installation.FiniteInstallationFamily.Scale) (small : (e:ℝ)≤1)
      (μ : ℝ),0<μ → μ≤1 → ContMDiff IM 𝓘(ℝ,Target) ∞ F →
      BlockEntrance (PhysicalIterationStandard atlas c e small blocks.block g F ((e:ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c e) 0
        (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ →
      NativeReferenceSecondThird atlas c e (1/2) F →
      (∀ i j,2≤j → j≤(blocks.block 1).grade → ∀ y∈atlas.observationSet c e i,
        (entry^(blocks.block 0).ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c e F i)) y‖≤1/2) →
      OriginalAnalyticRefinement atlas blocks g F c e small μ L α guard hg analytic) :
    OriginalAnalyticComponentHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) U L α shapeOrder G charge fund upper lower stages column bill hist fees
      held τ t A fee η u pl := by
  obtain ⟨pos,unit⟩ := analytic_total_ratio hτ ht hA
  intro bound hb
  obtain ⟨base,hit,unitBase,tables,width,p,e,paid,doors,entrance,heightData,firstTable,components⟩ :=
    source bound hb
  refine ⟨base,hit,unitBase,tables,width,p,e,paid,doors,entrance,heightData,firstTable,?_,components⟩
  exact original_measured_analytic_at (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
    (hα:=hα) (guard:=guard) (hg:=hg) L α entrance firstTable heightData.1 pos unit receipt

theorem elect_original_analytic_component_history (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalAnalyticComponentHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) collar L α shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,radius,hL,hα,hr,one,buyClass⟩ := prepaid_measured_analytic_refinement atlas unitCutoff g
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨family,pricesAt,observe⟩ := exists_physicalBlockFamily atlas comparison velocity
  let chosen := physicalTransferBlocksOfExitFamily atlas family (fun r => (pricesAt r).1) observe
  have priced : QuarticBlockPrices chosen comparison velocity := pricesAt
  have monoGrade r : (chosen.block r).grade≤(chosen.block (r+1)).grade := by
    rw [(priced r).1,(priced (r+1)).1]
    exact physicalOutputGrade_mono r
  obtain ⟨mc,mcPos,metric,refineAt⟩ := buyClass room positive within chosen monoGrade observe
  refine ⟨chosen,priced,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨collar,charge,hcharge,minimum,hmin,buyHeld⟩ :=
    elect_original_installed_component_history (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
      (analytic:=initial) (hα:=hp) (guard:=room) (hg:=positive) shapeOrder
      refSmooth refImm regular ranged hsf hds hd outer layer (finiteInstallationPaymentFirsts «D» (@firsts)) hn hz solved prices
      mc metric (min_le_right _ _)
  refine ⟨collar,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨upper,lower,low,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,atRates⟩ := buyHeld held large
  refine ⟨upper,lower,low,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall,fee,hfee,run⟩ :=
    atRates ratioCap ratioPos (min amplitudeCap 1) (lt_min ampPos zero_lt_one)
  refine ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall.trans (min_le_left _ _),fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,data⟩ := run A hA
  refine ⟨η,hη,u,pl,?_⟩
  exact OriginalCorrectionComponentHistory.measured_refinement (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) L α data hτ ht ⟨hA.1,hA.2.le.trans (ampSmall.trans (min_le_right _ _))⟩
    (refineAt initial hp (min_le_right _ _))

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
