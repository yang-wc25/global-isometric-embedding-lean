import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeElectedShapeJetWindow
import CriticalEmbedding.Coefficients.NativeReachedPacketObservation

/-! The actual terminal stress jet on a purchased room of the
original polar atlas. Its model and row derivative are compared in the
same stress coordinates. -/

noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

private theorem measuredJetDistance {X Y : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup Y] (x : X) (u v : Y)
    {r : ℝ} (price : ‖u - v‖ ≤ r) : Dist.dist (x,u) (x,v) ≤ r := by
  change max (Dist.dist x x) (Dist.dist u v) ≤ r
  rw [dist_self, dist_eq_norm u v]
  exact max_le ((norm_nonneg _).trans price) price

private theorem measuredPullPrice {A X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : A → X → Y) {a d : A} (e : a = d) (x : X) (v : X →L[ℝ] Y) {r : ℝ}
    (h : ‖fderiv ℝ (F d) x - v‖ ≤ r) : ‖fderiv ℝ (F a) x - v‖ ≤ r := by
  subst d
  exact h

private theorem measuredPullValue {A T X Y : Type*}
    (F : A → T → Y) {a d : A} (e : a = d) (y : T)
    (read : T → X) (out : X → Y) {t p : T} (back : t = p)
    (germ : F d y = out (read p)) {w : X} (hw : read t = w) :
    F a y = out w :=
  (congrArg (fun k => F k y) e).trans
    (germ.trans (congrArg out ((congrArg read back.symm).trans hw)))

private theorem measuredAngularDerivative
    {X A Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × A × ℝ → Y) (U : Set X) (u : X) (a : A) (t : ℝ) (H : A → Y)
    (ho : IsOpen U) (hu : u ∈ U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set (A × ℝ))))
    (read : ∀ v, F (u,v,t) = H v) :
    fderiv ℝ H a = (fderiv ℝ F (u,a,t)).comp
      ((ContinuousLinearMap.inr ℝ X (A × ℝ)).comp (ContinuousLinearMap.inl ℝ A ℝ)) := by
  have hpt : (u,a,t) ∈ U ×ˢ (univ : Set (A × ℝ)) := ⟨hu,mem_univ _⟩
  have h : DifferentiableAt ℝ F (u,a,t) :=
    (hF.contDiffAt ((ho.prod isOpen_univ).mem_nhds hpt)).differentiableAt (by simp)
  have ins := (hasFDerivAt_const (𝕜 := ℝ) u a).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) t a))
  rw [← show (fun v => F (u,v,t)) = H from funext read]
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun (h.hasFDerivAt.comp a ins).fderiv v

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
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev shapeJetRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (shapeJetRawDecode (n := n) q) pulse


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

private abbrev shapeJetWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => shapeJetWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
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
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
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
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev shapeJetChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => shapeJetChartPull atlas i
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
private abbrev shapeJetAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (ratio oldCap : ℝ) (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    t := ratio, eOld := oldCap, center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => shapeJetAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)
open SignedPencils.P04 Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation "actualFrame" a:arg i:arg pointFn:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) pointFn
local notation "critValid" => Iff.mpr (critical_history_valid «D» h₇ innerData columns u height s) valid
local notation "critDoors" => Iff.mpr (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp) doors
open Correction.Phase1
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame

/-- The installed critical map is recorded as its centered native
position in the same chart and with the same physical reference frame. -/
def OriginalPolarShapeJetAt (i : «ι») (a : M) (center : Model) (start : Local) (radius : ℝ) : Prop :=
  let w₀ := funded i center start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i (w.point)
  let nativeF := nativePosition (Fout ∘ (pull i)) center terminalWidth
  let shape := physicalMaterialShapeRow material w.μ nativeF (terminalCarrierFrame w frame)
    (terminalHeldStrength frame w.C)
  let model := terminalModelShape material w frame
  ∀ y∈V,DifferentiableAt ℝ shape y ∧ DifferentiableAt ℝ model y ∧
    Dist.dist (physicalShapeJetAt shape y) (physicalShapeJetAt model y)<radius/2 ∧
    ∀ target : Shape × (Model →L[ℝ] Shape),Dist.dist (physicalShapeJetAt model y) target≤radius/4 →
      Dist.dist (physicalShapeJetAt shape y) target<3*radius/4

include hh in
/-- Spend the elected room of the original numerical table, using
the positivity, named rows and centering of the selected material
program. The normal operator is evaluated at the actual terminal map. -/
theorem funded_measured_jet_in_room {i : «ι»} (a : M) (center : Model) (start : Local) (j : ℕ)
    (price : ShapePrices) (radius tiny late : ℝ)
    (room : ElectedShapeChartRoom («D»:=«D») (spray:=spray) (q:=shapeJetRawDecode (n:=n) q) (seed:=seed)
      (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (h:=qFrame)
      material (atlas.chart i) rawSmooth j (coreAt a) (roomAt a) charge radius strength price tiny late)
    (smoothPre : ContMDiff IM 𝓘(ℝ,Target) ∞ pre) (injPre : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) pre x))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (small : αt≤tiny) (error : cap+τ+αt≤late) :
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    V⊆w₀.domain →
    Nonempty (ShapeInputs j (coreAt a) (roomAt a) (fun _ => charge) price w (actualFrame a i (w.point))) →
    OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) material i a center start radius := by
  intro w₀ V w inside inputs
  obtain ⟨given⟩ := inputs
  have parts := contMDiff_pi_module_iff.mp solve.2.1
  have phases (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using! parts (Fin.last bCount)
    · simpa only [Fin.lastCases_castSucc] using! parts j.castSucc
  have affine : Continuous (fun z : Model => center+(terminalWidth:ℝ) • z) :=
    (show ContDiff ℝ ∞ (fun z : Model => center+(terminalWidth:ℝ) • z) from
      contDiff_const.add (contDiff_id.const_smul (terminalWidth:ℝ))).continuous
  have os : IsOpen (prepared i center start).domain := (U.patch_open i).preimage affine
  have maps : MapsTo (prepared i center start).point (prepared i center start).domain (atlas.chart i).target :=
    fun _ hz => U.patch_target i hz
  exact room ratios rp rt time lastLift paidPhase paidStrength ψ pre (prepared i center start)
    (fun _ => fund) (fun _ => pulseWidth) V V (actualFrame a i (w.point)) A rfl rfl small error given
    smoothPre injPre phases os maps inside


section ExactOriginalModel

local notation "originalTarget" => CriticalEmbedding.E ((2*n-1)+(bCount+1))
local notation "originalCarry" => realize_carries innerData columns initial width α pulseWidth αp valid doors (bCount+1)
local notation "originalSplit" => HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields))))) width α pulseWidth αp doors
local notation "originalPulse" => fun x : M =>
  pulseK innerData columns prior (x,(pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x)

/-- A finite-index transport acts on both the old frame and the actual
packet before the reader is applied. The equality is of whole functions. -/
private theorem carried_recipe_model_index
    {n₁ m₁ k₁ q₁ a₁ b₁ : ℕ} {M₁ Rest₁ Reg Res Ord Mode Site₁ : Type*}
    [Fintype Reg] {W : CriticalEmbedding.E n₁ → Type*}
    [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (h : a₁=b₁) (names₁ : Fin q₁≃Fin m₁⊕(Unit⊕Rest₁))
    (data₁ : Recipe M₁ m₁ k₁) (cutoff : Fin m₁→M₁→ℝ)
    (inv : CriticalEmbedding.E n₁→M₁) (point : CriticalEmbedding.E n₁→CriticalEmbedding.E n₁)
    (axes : CriticalEmbedding.E n₁→CriticalEmbedding.E q₁→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (pulse : M₁→CriticalEmbedding.E a₁)
    (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n₁) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m₁+1)) Mode Site₁ (CriticalEmbedding.E n₁))
    (L : ∀ x,WithLp 2 (CriticalEmbedding.E (m₁+1)×W x)→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (strength₁ : ℝ) (center : CriticalEmbedding.E n₁) (scale : Installation.FiniteInstallationFamily.Scale) :
    let J₀ := blockIndexIsometry h
    let F := recipeTerminalFrame names₁ data₁ cutoff inv point axes pulse
    let F' := recipeTerminalFrame names₁ data₁ cutoff inv point
      (fun y => J₀.toLinearIsometry.comp (axes y)) (fun x => J₀ (pulse x))
    let packet := fundedCarriedMainPacket T H L id
    let packet' := fundedCarriedMainPacket T H (fun x => J₀.toLinearIsometry.comp (L x)) id
    (fun y => F'.model strength₁ point y+
      readTensor (F'.reader strength₁ y) (packetAcceleration packet' center scale y)) =
      (fun y => F.model strength₁ point y+
        readTensor (F.reader strength₁ y) (packetAcceleration packet center scale y)) := by
  subst b₁
  rfl

/-- The original-coordinate full model uses the same seed, installed
ordinary stages, incoming pulse, Fourier table and material parameter. -/
def originalPolarTerminalModel (i : «ι») (a : M) (center : Model) : Model→Shape :=
  let inv := pull i
  let point := fun y : Model => center+(terminalWidth:ℝ) • y
  let frame := recipeTerminalFrame names innerData fraction inv point
    (fun y => recipeCarriedAxes initial (seeds.original a) (st (bCount+1)) originalCarry (inv (point y)))
    originalPulse
  let packet := fundedCarriedMainPacket (terminalFourierChartData table inv)
    (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
  fun y => terminalTensorStressRead material
    (frame.model strength point y+readTensor (frame.reader strength y)
      (packetAcceleration packet center terminalWidth y))

local notation "originalModel" i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) material i a center

include hh in
/-- The paid critical-coordinate model is exactly the original full model.
No restriction to the kernel, individual rows or a single base point is used. -/
theorem funded_terminal_model_original (i : «ι») (a : M) (center : Model) (start : Local)
    (V K : Set Model) :
    let w := workingShapeWindow (funded i center start) V K
    terminalModelShape material w (actualFrame a i (w.point))=originalModel i a center := by
  intro w
  have cost_eq : w.C=strength := rfl
  have center_eq : w.center=center := rfl
  have scale_eq : w.scale=terminalWidth := rfl
  have point_eq : w.point=(fun y : Model => center+(terminalWidth:ℝ) • y) := rfl
  have main_eq : w.main=fundedCarriedMainPacket (terminalFourierChartData table (pull i))
      (terminalDebitChartData H₁ (pull i))
      (fun v => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp (originalSplit ((pull i) v))) id := rfl
  have frame_eq := measured_polar_frame_eq «D» raw z m ρ θ ds χ ε strength weight weak fields
    u height s h₇ place.smooth hh place.immersive place.door rooms names seeds
    width α pulseWidth αp doors a (pull i) w.point
  change (fun y => terminalTensorStressRead material
    ((actualFrame a i (w.point)).model w.C w.point y+
      readTensor ((actualFrame a i (w.point)).reader w.C y)
        (packetAcceleration w.main w.center w.scale y)))=originalModel i a center
  rw [frame_eq]
  simp only [cost_eq,center_eq,scale_eq,point_eq,main_eq]
  have exact_tensor := carried_recipe_model_index (inventory_target_size «D»)
    names innerData fraction (pull i) (fun y : Model => center+(terminalWidth:ℝ) • y)
    (fun y => recipeCarriedAxes initial (seeds.original a) (st (bCount+1)) originalCarry
      ((pull i) (center+(terminalWidth:ℝ) • y)))
    originalPulse (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun v => originalSplit ((pull i) v)) strength center terminalWidth
  have exact_read := congrArg
    (fun F : Model→HeldShapeTensor n qFrame => fun y => terminalTensorStressRead material (F y)) exact_tensor
  simpa only [originalPolarTerminalModel,inventoryGraphCoordinates_index «D» h₇] using! exact_read

include hh in
/-- Equality survives ordinary differentiation on every point of the native
chart, with no differentiability premise or pointwise substitution. -/
theorem funded_terminal_model_full_jet (i : «ι») (a : M) (center : Model) (start : Local)
    (V K : Set Model) :
    let w := workingShapeWindow (funded i center start) V K
    physicalShapeJetAt (terminalModelShape material w (actualFrame a i (w.point))) =
      physicalShapeJetAt (originalModel i a center) := by
  intro w
  exact congrArg (fun model : Model→Shape => physicalShapeJetAt model)
    (funded_terminal_model_original (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) material i a center start V K)


section FullOriginalOperator

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "Shape₀" => Fibre→L[ℝ] CriticalEmbedding.E qFrame
local notation "Paid₀" => CriticalEmbedding.E (bCount+1)
local notation "Phi₀" => masterSlowMap (fundedTorusAxis n) raw
local notation:max "model₀" i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) tensor i a center

/-- The fast part is the angular derivative of the original packet, read
through the actual frame at the same material point. -/
def originalPolarFastOperator (basis₀ : Module.Basis (Fin n) ℝ Model) (c a : M)
    (center y : Model) : Model→L[ℝ] Shape₀ :=
  let inv := (extChartAt IM c).symm
  let x := inv (center+(terminalWidth:ℝ) • y)
  let carrier := completeObservationMap names (Nrm x) (seeds.basis a x)
  let u₀ := (extChartAt IM c) x
  let angle := centeredMaterialAngle Phi₀ (terminalWidth:ℝ) x
  let phase := Phi₀ ∘ inv
  let packet := originalHistoryPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    radius₁ B spray q c innerData columns initial prior valid carry pulseWidth
  let join := joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
    (chartMaterialStressFrame tensor basis₀ c).symm.toContinuousLinearMap
  let angular := join.comp ((fderiv ℝ (packet u₀) angle).comp (fderiv ℝ phase u₀))
  (ContinuousLinearMap.compL ℝ Fibre (Paid₀×Amb) (CriticalEmbedding.E qFrame) carrier).comp angular

local notation "fast₀" basis₀:arg c:arg a:arg center:arg y:arg =>
  originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=terminalWidth) tensor basis₀ c a center y

local notation "fullAt₀" basis₀:arg c:arg a:arg center:arg y:arg hy:arg P:arg V:arg L:arg =>
  ElectedFullOperatorAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s)
    (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door)
    (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp) (gap:=doors)
    (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor basis₀ c center terminalWidth y hy P V L

include hh in
/-- The already proved whole-operator estimate supplies the product jet
distance for the actual critical model, with its value fixed exactly. -/
theorem funded_terminal_model_operator_distance (basis₀ : Module.Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (center : Model) (start : Local) (V K : Set Model) (y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target) (P valuePrice framePrice : ℝ)
    (full : fullAt₀ basis₀ c a center y hy P valuePrice framePrice) :
    let w := workingShapeWindow (funded i center start) V K
    Dist.dist (physicalShapeJetAt (terminalModelShape tensor w (actualFrame a i (w.point))) y)
      (model₀ i a center y,fast₀ basis₀ c a center y) ≤
      completePacketOutputBound bCount ((2*n-1)-n) *
        (P*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
          (terminalWidth:ℝ)*framePrice*valuePrice) := by
  intro w
  have model_eq := funded_terminal_model_original (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor i a center start V K
  rw [model_eq]
  have inv_eq : (pull i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun e : PartialEquiv M Model => (e.symm : Model→M)) chart
  have bound : ‖fderiv ℝ (model₀ i a center) y-fast₀ basis₀ c a center y‖ ≤
      completePacketOutputBound bCount ((2*n-1)-n) *
        (P*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
          (terminalWidth:ℝ)*framePrice*valuePrice) := by
    let modelFor (inv : Model → M) : Model → Shape₀ :=
      let point := fun y : Model => center+(terminalWidth:ℝ) • y
      let frame := recipeTerminalFrame names innerData fraction inv point
        (fun y => recipeCarriedAxes initial (seeds.original a) (st (bCount+1)) originalCarry (inv (point y)))
        originalPulse
      let packet := fundedCarriedMainPacket (terminalFourierChartData table inv)
        (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
      fun y => terminalTensorStressRead tensor
        (frame.model strength point y+readTensor (frame.reader strength y)
          (packetAcceleration packet center terminalWidth y))
    exact measuredPullPrice modelFor inv_eq y (fast₀ basis₀ c a center y) full
  exact measuredJetDistance (model₀ i a center y)
    (fderiv ℝ (model₀ i a center) y) (fast₀ basis₀ c a center y) bound

include hh in
/-- Consume the genuine installed-to-model comparison and the full fast
operator at one observation. The installation error remains the previously
purchased cap plus ratio plus terminal amplitude. -/
theorem OriginalPolarShapeJetAt.frozen_target
    (basis₀ : Module.Basis (Fin n) ℝ Model) (i : «ι») (c a : M)
    (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (center : Model) (start : Local) (radius : ℝ)
    (real : OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      tensor i a center start radius)
    (y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (P valuePrice framePrice : ℝ)
    (full : fullAt₀ basis₀ c a center y hy P valuePrice framePrice)
    (modelCost : completePacketOutputBound bCount ((2*n-1)-n) *
      (P*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
        (terminalWidth:ℝ)*framePrice*valuePrice)≤radius/4) :
    let w₀ := funded i center start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let frame := actualFrame a i (w.point)
    let shape := physicalMaterialShapeRow tensor w.μ
      (nativePosition (Fout ∘ (pull i)) center terminalWidth)
      (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
    y∈V →
      DifferentiableAt ℝ shape y ∧
      Dist.dist (physicalShapeJetAt shape y) (model₀ i a center y,fast₀ basis₀ c a center y)<3*radius/4 := by
  intro w₀ V w frame shape inside
  have actual := real y inside
  have model_distance := funded_terminal_model_operator_distance (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart center start V V y hy P valuePrice framePrice full
  exact ⟨actual.1,actual.2.2.2 _ (model_distance.trans modelCost)⟩


include hh in
/-- The original polar cover supplies the complete target estimate at every
material point. The same point and the same chosen frame are then used by
the actual installed comparison; no model-distance premise is accepted. -/
theorem funded_polar_complete_target
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : TransposeFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (x : M) :
    ∃ a∈rooms.centers,∀ center : «ι»→Model,∃ y : Model,
      let i := rooms.chart a
      let e := extChartAt IM (chart i)
      let validCutoff : tsupport (atlas.cutoff i)⊆e.target := by
        change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target
        rw [← charts i]
        exact atlas.supportCutoff i
      let rates := fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
        smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
        (originalCutoffBody_compact atlas chart i validCutoff)
        (originalCutoffBody_source atlas chart i validCutoff)
      let fee := completePacketOutputBound bCount ((2*n-1)-n) *
        (rates.1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
          (terminalWidth:ℝ)*(seeds.framePrice href immRef chart charts a)*rates.2)
      ∃ hy : center i+(terminalWidth:ℝ) • y∈e.target,
        center i+(terminalWidth:ℝ) • y=atlas.chart i x ∧ e.symm (center i+(terminalWidth:ℝ) • y)=x ∧
        atlas.chart i x∈roomBase a ∧
        ∀ start : Local,
          let w₀ := funded i (center i) start
          let V := w₀.point ⁻¹' roomBase a
          let w := workingShapeWindow w₀ V V
          let frame := actualFrame a i (w.point)
          let shape := physicalMaterialShapeRow tensor w.μ
            (nativePosition (Fout ∘ (pull i)) (center i) terminalWidth)
            (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
          Dist.dist (physicalShapeJetAt (terminalModelShape tensor w frame) y)
            (model₀ i a (center i) y,fast₀ basis₀ (chart i) a (center i) y)≤fee ∧
          ∀ radius : ℝ,
            OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
              (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
              tensor i a (center i) start radius →
            fee≤radius/4 →
            DifferentiableAt ℝ shape y ∧
              Dist.dist (physicalShapeJetAt shape y)
                (model₀ i a (center i) y,fast₀ basis₀ (chart i) a (center i) y)<3*radius/4 := by
  obtain ⟨a,member,supply⟩ := funded_polar_material_operator_price
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=height) (h₀:=s) (h₇:=h₇)
    (hu:=place.smooth) (heightSmooth:=hh) (hi:=place.immersive) (door:=place.door)
    (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp) (polarGap:=doors)
    (names:=names) (rooms:=rooms) (seeds:=seeds)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor href rawSmooth solve.2.1 hs rangeχ marked basis₀ g immRef rad geom rot hd hflag hsite
    smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro center
  obtain ⟨y,hy,value,physicalReading,inside,reads,operator⟩ := supply center terminalWidth
  refine ⟨y,hy,value,physicalReading,inside,?_⟩
  intro start
  let i := rooms.chart a
  let w₀ := funded i (center i) start
  let V := w₀.point ⁻¹' roomBase a
  have native_inside : y∈V := by
    change center i+(terminalWidth:ℝ) • y∈roomBase a
    rw [value]
    exact inside
  have distance := funded_terminal_model_operator_distance (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) (center i) start V V y hy _ _ _ operator
  refine ⟨distance,?_⟩
  intro radius real modelCost
  exact OriginalPolarShapeJetAt.frozen_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) (center i) start radius real y hy _ _ _ operator modelCost native_inside


include hh rawSmooth in
/-- The frozen value and fast derivative are the complete free material
packet at the actual angular lift and incoming pulse phase. This identity
precedes any periodic reduction or choice of an early signed cell. -/
theorem original_polar_frozen_packet
    (basis₀ : Module.Basis (Fin n) ℝ Model) (i : «ι») (c a : M)
    (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : TransposeFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h)) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let u₀ := (extChartAt IM c) x
    let angle := centeredMaterialAngle Phi₀ (terminalWidth:ℝ) x
    let pulse := (pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x
    let point := (u₀,angle,pulse)
    let free := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q c
    let join := joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
      (chartMaterialStressFrame tensor basis₀ c).symm.toContinuousLinearMap
    let carrier := completeObservationMap names (Nrm x) (seeds.basis a x)
    let insert := (ContinuousLinearMap.inr ℝ Model ((Fin (n/20)→ℝ)×ℝ)).comp
      (ContinuousLinearMap.inl ℝ (Fin (n/20)→ℝ) ℝ)
    let chartSpeed := fderiv ℝ (Phi₀ ∘ (extChartAt IM c).symm) u₀
    model₀ i a center y=carrier.comp (join (free point)) ∧
      fast₀ basis₀ c a center y=
        (ContinuousLinearMap.compL ℝ Fibre (Paid₀×Amb) (CriticalEmbedding.E qFrame) carrier).comp
          (join.comp ((fderiv ℝ free point).comp (insert.comp chartSpeed))) := by
  intro x u₀ angle pulse point free join carrier insert chartSpeed
  have hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
  have at_inv : (extChartAt IM c).symm u₀=x := (extChartAt IM c).left_inv hx
  have at_center : u₀=center+(terminalWidth:ℝ) • y := (extChartAt IM c).right_inv hy
  let history := originalHistoryPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    radius₁ B spray q c innerData columns initial prior valid carry pulseWidth
  let observed := centeredShapeObservation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    radius₁ B spray q c innerData columns initial prior valid carry pulseWidth tensor (terminalWidth:ℝ) x
  have packetAt (β : Fin (n/20)→ℝ) : free (u₀,β,pulse)=history u₀ β := by
    have exactValue := freeMaterialPacket_on_history basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q c
      innerData columns initial prior valid carry pulseWidth rfl u₀ β
    exact (congrArg (fun v : M =>
      free (u₀,β,(pulseWidth:ℝ)⁻¹ * Recipe.pulsePhase innerData v)) at_inv.symm).trans exactValue
  constructor
  · have original := elected_model_observation_germ_with_frame
      («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s)
      (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door)
      (weak:=weak) (fields:=fields) (radii:=width) (slopes:=α) (rp:=pulseWidth) (up:=αp) (gap:=doors)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (same:=seeds.original_columns a) (horizontal:=seeds.horizontal_read a)
      (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
      (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
      tensor rawSmooth solve.2.1 hs rangeχ marked basis₀ g immRef rad geom rot c center terminalWidth y hy
    have inv_eq : (pull i)=((extChartAt IM c).symm : Model→M) :=
      congrArg (fun e : PartialEquiv M Model => (e.symm : Model→M)) chart
    let modelFor (inv : Model → M) : Model → Shape₀ :=
      let point := fun y : Model => center+(terminalWidth:ℝ) • y
      let frame := recipeTerminalFrame names innerData fraction inv point
        (fun y => recipeCarriedAxes initial (seeds.original a) (st (bCount+1)) originalCarry (inv (point y)))
        originalPulse
      let packet := fundedCarriedMainPacket (terminalFourierChartData table inv)
        (terminalDebitChartData H₁ inv) (fun v => originalSplit (inv v)) id
      fun y => terminalTensorStressRead tensor
        (frame.model strength point y+readTensor (frame.reader strength y)
          (packetAcceleration packet center terminalWidth y))
    have centered : observed u₀=join (history u₀ angle) := by
      change join (history u₀ (angle+(terminalWidth:ℝ)⁻¹ •
        ((Phi₀ ∘ (extChartAt IM c).symm) u₀-Phi₀ x)))=_
      rw [Function.comp_apply,at_inv,sub_self,smul_zero,add_zero]
    exact measuredPullValue modelFor inv_eq y observed
      (fun Z : Fibre→L[ℝ] (Paid₀×Amb) => carrier.comp Z) at_center original.2.1
      (centered.trans (congrArg join (packetAt angle).symm))
  · have regular := freeMaterialPacket_smooth basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q c
      smoothWeight rawSmooth hd hflag hsite solve.2.1
    have angularDerivative : fderiv ℝ (history u₀) angle=(fderiv ℝ free point).comp insert :=
      measuredAngularDerivative free (extChartAt IM c).target u₀ angle pulse (history u₀)
        (isOpen_extChartAt_target (I := IM) c) ((extChartAt IM c).map_source hx) regular packetAt
    change (ContinuousLinearMap.compL ℝ Fibre (Paid₀×Amb) (CriticalEmbedding.E qFrame) carrier).comp
      (join.comp ((fderiv ℝ (history u₀) angle).comp chartSpeed))=_
    rw [angularDerivative] <;> rfl

end FullOriginalOperator

end ExactOriginalModel

#print axioms measuredJetDistance
#print axioms measuredAngularDerivative
#print axioms funded_measured_jet_in_room
#print axioms funded_terminal_model_original
#print axioms funded_terminal_model_full_jet
#print axioms funded_terminal_model_operator_distance
#print axioms OriginalPolarShapeJetAt.frozen_target
#print axioms funded_polar_complete_target
#print axioms original_polar_frozen_packet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
