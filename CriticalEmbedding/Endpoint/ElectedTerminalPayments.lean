import CriticalEmbedding.Endpoint.FundedPairInvoices
import CriticalEmbedding.Coefficients.NativeTerminalElection

/-!
# A paid terminal window from the original material election

The dimension threshold precedes the geometry. One early horizontal
immersion supplies the normal seed and coefficient ball. A single raw
draw serves the subsequent code region, integer restoration, signed
measuring inverse, stable stress kernels and physical funding tests.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Bundle Set Function Filter Manifold Matrix MeasureTheory GlobalEmbedding.Paper
open Coefficients Coefficients.Continuation Coefficients.FlagStarRows Coefficients.DenseRewrittenFunding
open Coefficients.DenseFundedCharacters Coefficients.FundedInertia
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.SharpBaseline
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.PhysicalRegister
open Incidence.ActualCopies Incidence.DetectorElection
open Installation Installation.TerminalMetricBudget Installation.ElectedHarmonics Stress
open Coefficients.DirectedMasterFunding Incidence.BaselineBlocks Installation.MasterSeparationWindow
open Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
open Convergence Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

universe u uOrd uFiber

local notation "Src" n:arg => CriticalEmbedding.E n
local notation "IM" n:arg => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance] Coefficients.FlagStarRows.rewrittenPlaneFintype
  Coefficients.FlagStarRows.rewrittenFlagFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

/-- Both entries are closed natural numbers. The second includes the
two previously fixed deletion constants 35, and the first preserves
the signed-pencil, measured Schur, sparse and reference inventories. -/
def absoluteTerminalPaymentThreshold : ℕ :=
  max absoluteMeasuredEndpointThreshold nativeBasicRankThreshold

theorem absoluteTerminalPayment_tails {n : ℕ} (hn : absoluteTerminalPaymentThreshold≤n) :
    absoluteMeasuredEndpointThreshold≤n ∧ nativeBasicRankThreshold≤n :=
  ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩

theorem absoluteTerminalPayment_dimensions {n : ℕ} (hn : absoluteTerminalPaymentThreshold≤n) :
    EndpointDimensionData n := absoluteMeasuredEndpoint_dimension (absoluteTerminalPayment_tails hn).1

theorem absoluteTerminalPayment_connected_iff {n : ℕ} (hn : absoluteTerminalPaymentThreshold≤n) :
    PrescribedMetricAt.{u} n ↔ PrescribedMetricAtConnected.{u} n :=
  absoluteMeasuredEndpoint_connected_iff (absoluteTerminalPayment_tails hn).1

section Native

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {pos : 0<n} {f : M → ReferenceAmbient n}
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Groups" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- The derivative of the same optional-row frame at each angular
direction of the real torus. The stress kernel and moving normal
reader refer to the very same material point and coupling. -/
def PaidAngularFrames {Nmin : Fin 2 → ℕ} (seed : UnitReferenceSeed (E:=Src n) f) (r : ℝ)
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : Site → M → ℝ)
    (b : Module.Basis (Fin n) ℝ (Src n)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) : Prop :=
  ∀ (c x : M) (hx : x∈(extChartAt (IM n) c).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
    let y : HeldChartMark (Src n) (n/20) := (extChartAt (IM n) c x,v,p.val)
    let H := nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
    ∃ U : Set (HeldChartMark (Src n) (n/20)), IsOpen U ∧ y∈U ∧ U⊆(extChartAt (IM n) c).target ×ˢ univ ∧
      ∃ frame : Fin (2*n-1) → HeldChartMark (Src n) (n/20) → StressCoordinateModel n,
        (∀ i, ContDiffOn ℝ ∞ (frame i) U) ∧
        (∀ s∈U, LinearIndependent ℝ (fun i => frame i s) ∧ Submodule.span ℝ (range fun i => frame i s)=(H s).ker) ∧
        ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
          MixedFrameAtParameter seed a z.oldRows x y (frameOptionalRow «D» raw z sf ds b c frame)

/-- The full finite native chart price and its signed inverse coexist
with the terminal and incidence conclusions on the same positive
interval. Each order has a finite price on one already fixed atlas. -/
def ElectedPaymentWindow {Nmin : Fin 2 → ℕ} (seed : UnitReferenceSeed (E:=Src n) f) (r : ℝ)
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : Site → M → ℝ)
    (b : Module.Basis (Fin n) ℝ (Src n))
    (metric : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) : Prop :=
  let A := nativeMeasuring «D»
  let base (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
  let R := typeSites (fun j => tsupport (ds j)) upperSiteLabel (fundedReceiver «D».name)
  ∃ ψ : (j : Groups) → SmoothPartitionOfUnity (Fin 2) (IM n) M (R j.1),
    (∀ j, (ψ j).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name j)) ∧
    ∃ (centers : Finset M) (K : ↥centers → Set M) (a κ : ℝ), 0<a ∧ 0<κ ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c⊆(extChartAt (IM n) (c:M)).source) ∧
      (∀ x : M, ∃ c, x∈interior (K c)) ∧
      (∀ j : ℕ, ∃ L : ℝ, 0<L ∧ ∀ ε : ℝ, |ε|≤a → ∀ c : ↥centers, ∀ s : {u : ℝ // 0<u}, (s:ℝ)≤1 →
        let e := extChartAt (IM n) (c:M)
        Installation.WeightedJetBound j s (e '' K c) (solvedScalarFamily A ds base ε ∘ e.symm) L) ∧
      (∀ ε : ℝ, |ε|≤a →
        let Φ := solvedScalarFamily A ds base ε
        ContMDiff (IM n) 𝓘(ℝ,Ax → ℝ) ∞ Φ ∧
        ∀ x, couplingOperator (A.operator ds) (ε,x) (Φ x)=base x) ∧
      ∀ ε∈Ioc 0 a,
        let Φ := solvedScalarFamily A ds base ε
        WholePaymentFirsts.{u,uOrd,uFiber} «D» z m raw sf d ds C code (fun j c u => ψ j c u) ε Φ ∧
        NativeMainlineGeometry «D» raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
        (∀ mark : PaidMark n M lo hi,
          NativeExactHeldAt «D» raw z m ρ θ d ds b metric δ C code ε mark ∧
          NativeBasicRankAt «D» raw b mark.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark) ∧
          RewrittenPrefix.PlateauDirections «D».atlas b mark.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark)) ∧
        (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
          TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed a ε) ∧
        PaidAngularFrames «D» seed r raw z m ρ sf θ d ds b lo hi δ C code ε

/-- Synchronize the actual kernel frames, original coefficient floors
and physical invoices without changing the restored integer rows. The
two-sided derivative estimates use the original finite chart data from
the mainline window. -/
theorem electedPaymentWindow_of_native {Nmin : Fin 2 → ℕ} (seed : UnitReferenceSeed (E:=Src n) f) (r : ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Src n))
    (metric : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (K O : Site → Set M) (d ds : Site → M → ℝ)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor lo hi δ : ℝ)
    (sites : InstalledRewrittenSites (I:=IM n) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) w ρ sf θ sw K O d ds floor)
    (tubes : NestedBankTubes (intrinsicBankLoss (I:=IM n) pos (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)))
      (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (cand : NativeFourierCandidate «D» 35 f₀ t b metric ρ sf θ sw d ds lo hi C code z m)
    (copies : ClosedCopyPrograms «D».name K d ds)
    (main : NativeMainlineWindow «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) z m ρ sf θ d ds b metric lo hi δ C code)
    (mix : TerminalMixedWindow «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) z m ρ sf θ d ds b metric lo hi δ C code seed r) :
    ElectedPaymentWindow.{u,uOrd,uFiber} «D» seed r (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) z m ρ sf θ d ds b metric lo hi δ C code := by
  obtain ⟨ψ,sub,e₁,h₁,payment⟩ := elected_all_terminal_payments.{u,uOrd,uFiber} «D» z m 35 f₀ hf t b metric ρ sf θ sw K O d ds w
    floor lo hi δ sites tubes hθ code C cand copies
  obtain ⟨κ,hκ,primary⟩ := main
  obtain ⟨c,Kc,e₂,_,h₂,_,compact,inside,cover,jet,solve,shell⟩ := primary
  obtain ⟨e₃,_,h₃,_,mixed⟩ := mix
  let a := min e₁ (min e₂ e₃)
  have ha : 0<a := lt_min h₁ (lt_min h₂ h₃)
  have payLe : a≤e₁ := min_le_left _ _
  have mainLe : a≤e₂ := (min_le_right _ _).trans (min_le_left _ _)
  have mixLe : a≤e₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ψ,sub,c,Kc,a,κ,ha,hκ,compact,inside,cover,?_,?_,?_⟩
  · intro j
    obtain ⟨L,posL,bound⟩ := jet j
    exact ⟨L,posL,fun ε he => bound ε (he.trans mainLe)⟩
  · intro ε he
    exact ⟨(solve ε (he.trans mainLe)).1,(solve ε (he.trans mainLe)).2.1⟩
  · intro ε he
    have pp := shell ε ⟨he.1,he.2.trans mainLe⟩
    have mm := mixed ε ⟨he.1,he.2.trans mixLe⟩
    exact ⟨payment ε ⟨he.1,he.2.trans payLe⟩,pp.2,
      fun mark => ⟨pp.1.1.1.2.2.2 mark,pp.1.2 mark,pp.1.1.2 mark⟩,mm.2.1,mm.2.2⟩

/-- Any later strictly positive fit limit can tighten this same
interval. The early normal ball, measuring inverse and material
parameter do not need another election. -/
theorem ElectedPaymentWindow.choose {Nmin : Fin 2 → ℕ} (seed : UnitReferenceSeed (E:=Src n) f) (r : ℝ)
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : Site → M → ℝ)
    (b : Module.Basis (Fin n) ℝ (Src n))
    (metric : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (full : ElectedPaymentWindow.{u,uOrd,uFiber} «D» seed r raw z m ρ sf θ d ds b metric lo hi δ C code)
    (upper : ℝ) (hu : 0<upper) :
    let base (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    let R := typeSites (fun j => tsupport (ds j)) upperSiteLabel (fundedReceiver «D».name)
    ∃ ε∈Ioo 0 upper, ∃ κ>0, ∃ ψ : (j : Groups) → SmoothPartitionOfUnity (Fin 2) (IM n) M (R j.1),
      (∀ j, (ψ j).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name j)) ∧
      WholePaymentFirsts.{u,uOrd,uFiber} «D» z m raw sf d ds C code (fun j c u => ψ j c u) ε (solvedScalarFamily (nativeMeasuring «D») ds base ε) ∧
      NativeMainlineGeometry «D» raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
        TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed a ε) ∧
      PaidAngularFrames «D» seed r raw z m ρ sf θ d ds b lo hi δ C code ε := by
  intro base R
  obtain ⟨ψ,sub,_,_,a,κ,ha,hκ,_,_,_,_,_,paid⟩ := full
  let ε := min a upper/2
  have posE : 0<ε := half_pos (lt_min ha hu)
  have less : ε<min a upper := half_lt_self (lt_min ha hu)
  obtain ⟨all,geo,_,fields,frame⟩ := paid ε ⟨posE,less.le.trans (min_le_left _ _)⟩
  exact ⟨ε,⟨posE,less.trans_le (min_le_right _ _)⟩,κ,hκ,ψ,sub,@all,geo,fields,frame⟩


/-- Read a material four-part debit through the specified chart. The chart
changes the arguments of scalar fields. Names, masks, ratios, group
codes and finite index sets keep their original values. -/
def chartTerminalDebit {O R Axis₁ Mode Site₁ X Y : Type*}
    (H : SlowDebit.FourPartData O R Axis₁ Mode Site₁ X) (inv : Y → X) :
    SlowDebit.FourPartData O R Axis₁ Mode Site₁ Y where
  ordinary := H.ordinary
  residual := H.residual
  axes := H.axes
  modes := H.modes
  sites := H.sites
  ordinaryRatio := H.ordinaryRatio
  pulseRatio := H.pulseRatio
  terminalRatio := H.terminalRatio
  masterAmplitude := H.masterAmplitude
  ordinaryWeight i := H.ordinaryWeight i ∘ inv
  ordinaryPhase i := H.ordinaryPhase i ∘ inv
  pulseAmplitude := H.pulseAmplitude ∘ inv
  pulseEnergy := H.pulseEnergy ∘ inv
  pulsePhase := H.pulsePhase ∘ inv
  residualMask i := H.residualMask i ∘ inv
  residualEnergy i := H.residualEnergy i ∘ inv
  residualPhase i := H.residualPhase i ∘ inv
  cutoff j := H.cutoff j ∘ inv
  code := H.code
  primaryU i := H.primaryU i ∘ inv
  primaryV i := H.primaryV i ∘ inv

/-- Weak Fourier columns for the same normal parameter and arbitrary
physical pulse. The two acceleration slots are the actual D21 outputs. -/
def paidNativeFourier {Nmin : Fin 2 → ℕ} {Pulse : Type*}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (seed : UnitReferenceSeed (E:=Src n) f) (point : Src n → M) (pulse : Src n → Pulse)
    (a : NormalCoefficientParameters n) :=
  let T := nativeFourierTable «D» raw z seed point
  let P := terminalSpray seed point pulse a
  {T with cosAccel := fun j x => pairCos (P j x), sinAccel := fun j x => pairSin (P j x)}

/-- The actual D21 integer table is fixed by the receiver invoice
construction at the level of data, including both acceleration arrays. -/
theorem registered_paidNativeFourier {Nmin : Fin 2 → ℕ} {Pulse : Type*}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E:=Src n) f)
    (point : Src n → M) (pulse : Src n → Pulse) (a : NormalCoefficientParameters n) :
    registeredTerminalFourier «D» (paidNativeFourier «D» raw z seed point pulse a) z raw point =
      paidNativeFourier «D» raw z seed point pulse a := rfl

/-- The old masks, receiver sites and master detector of the original
debit are fixed as well; no independent table identity is an input. -/
theorem charted_nativeSlowDebit_fixed {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : Site → M → ℝ)
    (ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ord : Fin «D».beforePulse → ℝ) (rp rt : ℝ) (weights : Fin «D».beforePulse → M → ℝ)
    (pulseAmp pulseEnergy : M → ℝ) (inv : Src n → M) :
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord rp rt weights pulseAmp pulseEnergy
    let H' := chartTerminalDebit H inv
    nativeSiteMenu «D» (withNativeResidualMasks «D» H' sf ds inv) d inv C
      (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)) = H' := rfl

/-- Invoke every payment on the restored debit and the physical normal
slice appearing in H5. Each paid index is read through the very
ordinary-or-pulse component used by the terminal Hessian family. -/
theorem WholePaymentFirsts.native_window {N : ℕ} {Nmin' : Fin 2 → ℕ} {f : M → ReferenceAmbient n}
    (seed : UnitReferenceSeed (E:=Src n) f) (a : NormalCoefficientParameters n)
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin') (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : Site → M → ℝ)
    (ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ψ : Groups → Fin 2 → M → ℝ) (strength : ℝ) {lo hi : ℝ} (pulse : M → Icc lo hi)
    (ord : Fin «D».beforePulse → ℝ) (rp rt : ℝ) (pulseAmp pulseEnergy : M → ℝ)
    (e : OpenPartialHomeomorph M (Src n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (L : ∀ x : Src n, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × normalSpace (I:=IM n) f (e.symm x)) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (physical : Src n → CriticalEmbedding.E N) :
    let inv := (e.symm : Src n → M)
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let base (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds base ε
    let weight (i : Ax) := physicalDonorWeight ds (retainedTerminalTarget «D») strength i
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord rp rt (fun i => weight i.castSucc) pulseAmp pulseEnergy
    let H' := chartTerminalDebit H inv
    let T := paidNativeFourier «D» raw z seed inv (pulse ∘ inv) a
    let old := registeredResidualPairs «D» z G inv H'.residual
    let pairs := registeredMasterPairs (four:=H') «D» m G inv (fun i j => ψ (i,.inr j)) old
    let recvs := fundedReceiverPlan (N:=N) (four:=H') «D» G inv ε ψ
    WholePaymentFirsts.{u,0,0} «D» z m raw sf d ds C code ψ ε Φ →
    ∀ (initial : Window (Register n) (InstalledPacket.Label H') (Fin «D».beforePulse) (Fin 2) n N N)
      (price : (attachFundedReceivers «D» pairs recvs).Entry → ℝ)
      (width : (attachFundedReceivers «D» pairs recvs).Entry → Installation.TerminalMetricBudget.Scale),
      let v := carriedTerminalWindow T H' L id id (fun i => (fun x => Φ x i) ∘ inv)
        (fun i => weight i ∘ inv) physical {initial with plan:=attachFundedReceivers «D» pairs recvs,amplitudePrice:=price,amplitudeWidth:=width}
      ∀ y∈v.domain, v.point y∈e.target → ∀ evt c,
        v.plan.partition evt c (v.point y)*v.main.amplitude v.receiverSize evt (v.point y)≠0 →
        (v.plan.scheme evt c).Firsts (fun i => v.donorFirst i (v.point y))
          (v.main.firstLeft v.receiverFirst evt (v.point y)) (v.main.firstRight v.receiverFirst evt (v.point y))
          (v.main.angularFirst evt (v.point y)) (v.plan.shiftFirst evt c (v.point y))
          (v.plan.baseFirst evt c (v.point y)) (v.plan.stepFirst evt c (v.point y)) := by
  intro inv G base Φ weight H H' T old pairs recvs full initial price width
  exact full T H' L (fun i => weight i ∘ inv) e he physical initial price width

end Native

section Election

open Incidence.DetectorElection

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {pos : 0<n} {f : M → ReferenceAmbient n}
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)

/-- One originally elected code vector is used in every later open
integer neighborhood. The site cutoffs and receiver banks are those
of the initial real coefficient tuple. The integer rows, final directed
shifts and transverse frame refer to its restoration in that neighborhood. -/
def ElectedTerminalFiber (seed : UnitReferenceSeed (E:=Src n) f) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Src n))
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
    MaterialFlagProgram (I:=IM n) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I:=IM n) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I:=IM n) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ (K O : Site → Set M) (cut ds : Site → M → ℝ) (floor : ℝ),
      InstalledRewrittenSites (I:=IM n) pos «D».name raw base ρ sf θ sw K O cut ds floor ∧
      ClosedCopyPrograms «D».name K cut ds ∧ ∃ code∈region,
      DetectsScalarRows (IM n) (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel cut) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base∈J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          ElectedPaymentWindow.{u,uOrd,uFiber} «D» seed r raw z m ρ sf θ cut ds b g lo hi δ C code ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw cut ds lo hi C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ cut ds b g lo hi δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ cut ds b g lo hi δ C code seed r ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧ RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

theorem electedTerminalFiber_of_native (seed : UnitReferenceSeed (E:=Src n) f) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Src n))
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (library : BankCutoffLibrary (I:=IM n) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeTerminalFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C) :
    ElectedTerminalFiber.{u,uOrd,uFiber} «D» seed r Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,flags,tubes,good,K,O,d,ds,floor,sites,copies,code,hcode,detect,ints⟩ := full
  unfold ElectedTerminalFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,flags,tubes,good,K,O,d,ds,floor,sites,copies,code,hcode,detect,?_⟩
  intro δ hδ J openJ has
  obtain ⟨z,m,mem,cand,main,mixed,initial,prefixOK⟩ := ints δ hδ J openJ has
  have all := electedPaymentWindow_of_native.{u,uOrd,uFiber} «D» seed r z m f₀ hf t b g ρ sf θ sw K O d ds base floor lo hi δ
    sites tubes (library.1 θ hθ) code C cand copies main mixed
  exact ⟨z,m,mem,all,cand,main,mixed,initial,prefixOK⟩

/-- The original early normal ball and actual metric survive the
coefficient election. Every later positive-measure code region receives
the entire physical payment field. The raw jet tuple is chosen once,
before the region and the later integer neighborhood. -/
def HasPaidTerminalElection (f : M → ReferenceAmbient n)
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (U : M → Set M) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) : Prop :=
  let hd : Module.finrank ℝ (Src n)=n := by simp [CriticalEmbedding.E]
  ∃ seed : UnitReferenceSeed (E:=Src n) f, ∃ r : ℝ, 0<r ∧
  ∃ hpos : 0<n, ∃ inv : NativeInventory (IM n) M n hpos,
    (∀ c, tsupport (inv.atlas.bump c : M → ℝ)⊆U c) ∧
    let b := (Module.finBasis ℝ (Src n)).reindex (finCongr hd)
    let f₀ : inv.Inputs → M → ℝ := fun _ _ => 0
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v≠0 → 13≤supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I:=IM n) bank ∧
    ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
    ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters inv.atlas inv.Inputs)) → ℝ,
      NativeRewrittenSeed inv 35 Nmin f₀ t b old bank w ∧
      NativeBasicSeed inv (affineGlobalField inv.atlas f₀ (inv.jetCoordinates t)) b ∧
      ∀ region : Set (Fin ((inv.beforePulse+1)*colors n) → ℝ), 0<volume region →
        ElectedTerminalFiber.{u,uOrd,uFiber} inv seed r Nmin f₀ t b g old bank w region lo hi C

theorem absolute_elected_terminal_payments (hn : absoluteTerminalPaymentThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) :
    HasPaidTerminalElection.{u,uOrd,uFiber} f g U Nmin lo hi := by
  obtain ⟨seed,r,hr,hpos,inv,cover,C,hC,dist,old,ho,bank,hb,library,w,t,rewritten,basic,fibers⟩ :=
    exists_native_terminal (absoluteTerminalPayment_tails hn).2 f hf hiF g U hU Nmin lo hi hl
  unfold HasPaidTerminalElection
  intro hd
  refine ⟨seed,r,hr,hpos,inv,cover,C,hC,dist,old,ho,bank,hb,library,w,t,rewritten,basic,?_⟩
  intro region has
  exact electedTerminalFiber_of_native inv seed r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t _ g
    old bank library w region lo hi C (fibers region has)

/-- On a supplied horizontal start, apply the election to that start's
unscaled 2n−1 dimensional immersion. The fixed scalar threshold also
gives the critical target inventory for the same dimension. -/
theorem absolute_horizontal_terminal_payments (hn : absoluteTerminalPaymentThreshold≤n)
    (hstart : Reference.Draft.horizontalStart n M)
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Src n) (TangentSpace (IM n) : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) :
    EndpointDimensionData n ∧ ∃ f : M → ReferenceAmbient n, ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f ∧
      (∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x)) ∧ HasPaidTerminalElection.{u,uOrd,uFiber} f g U Nmin lo hi := by
  obtain ⟨f,hf,inj⟩ := hstart
  exact ⟨absoluteTerminalPayment_dimensions hn,f,hf,inj,absolute_elected_terminal_payments hn f hf inj g U hU Nmin lo hi hl⟩

end Election

end CriticalEmbedding.Endpoint
