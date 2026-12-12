import CriticalEmbedding.Coefficients.NativeElectedInnerDebit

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

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- On every positive coupling in the original paid interval the
actual held pencil has both sign bounds at all material, angle and
pulse marks. The output retains the original geometry at that same
coupling. -/
theorem original_material_signature_window
    (window : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a κ : ℝ,0<a ∧ 0<κ ∧ ∀ e'∈Ioc 0 a,
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code e' κ ∧
      originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) e' := by
  let foot : Mark → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := IM) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := IM) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver «D».name
  let det := restoredMasterCode z «D».name recv (rowCode code)
  let A := CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
  let angles (a l i) (mark : Mark) := publicAngle axis z.elementary a l i mark.2.1
  let pub := publicScalar axis z raw
  let orig := originalPublicHarmonic (I := IM) foot angles pub
  let diag := paidPulse (n := n) (Fin.last «D».beforePulse) (lo := lo) (hi := hi) (M := M)
  have same : NativeStress.pullbackHarmonics (I := IM) b foot continuous_fst orig =
      publicHarmonic (I := IM) (n := n) (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
        foot σ angles pub :=
    funext fun w => funext fun a => funext fun l => (publicHarmonic_is_pullback (I := IM) (n := n) foot angles pub b continuous_fst g w a l).symm
  refine Exists.elim window ?_
  intro κ hk
  refine Exists.elim hk.2 ?_
  intro t cover
  refine Exists.elim cover ?_
  intro K interval
  refine Exists.elim interval ?_
  intro a bound
  refine Exists.elim bound ?_
  intro ρ₀ cert
  refine ⟨a,κ,cert.1,hk.1,?_⟩
  intro e' he
  have combined := cert.2.2.2.2.2.2.2 e' he
  refine ⟨combined.2,?_⟩
  have signEq := congrArg (fun H =>
    HeldStressInertia (I := IM) (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
      foot σ (coupledPhysicalHeld (I := IM) (n := n)
        (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
        foot σ A ds d base recv diag δ C det H) (n/8) e') same
  have held := originalHeld_signature (I := IM) (n := n) g b foot continuous_fst A ds d base recv diag
    δ C det orig e' (signEq.mpr combined.1.1.1.2.2.1)
  intro y
  exact originalHeldForms_inertia (I := IM) y.1 (OldHeld e' y) (n/8) (held y)

#print axioms originalMaterialSigns
#print axioms original_material_signature_window
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

/-! Joint election of the signed physical kernel and its named graph
response. The measuring solution, signed planes, four-direction spray
and prescribed-metric response are taken at one positive coupling. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private theorem signedGraphMeet {P : ℝ → Prop} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (prove : ∀ e ∈ Ioc 0 a, |e| ≤ c → P e) :
    ∃ u > (0:ℝ), ∀ e ∈ Ioc 0 u, P e := by
  refine ⟨min a c,lt_min ha hc,?_⟩
  intro e he
  apply prove e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  rw [abs_of_pos he.1]
  exact he.2.trans (min_le_right _ _)

private theorem signedGraphCoupling {signed₀ joint : ℝ → Prop}
    (solve : ∃ a > (0:ℝ), ∀ e ∈ Ioc 0 a, signed₀ e)
    (pick : ∀ upper > (0:ℝ), ∃ e ∈ Ioo 0 upper, joint e) :
    ∀ upper > (0:ℝ), ∃ e ∈ Ioo 0 upper, signed₀ e ∧ joint e := by
  obtain ⟨a,ha,works⟩ := solve
  intro upper hu
  obtain ⟨e,he,ok⟩ := pick (min upper a) (lt_min hu ha)
  exact ⟨e,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,
    works e ⟨he.1,he.2.le.trans (min_le_right _ _)⟩,ok⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (le_of_lt (And.left (And.right (materialPulseInterval 4))))
open Endpoint Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x

/-- Both real indices and the actual measuring equation at one positive
coupling, including smoothness of that very solution. -/
def SignedSolvedAt (e : ℝ) : Prop :=
  originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lowerₚ) (hi := upperₚ) e ∧
  ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ e) ∧
  ∀ x,couplingOperator ((layout₀).operator ds) (e,x) (solvedScalarFamily layout₀ ds base₀ e x)=base₀ x

theorem NativeMainlineWindow.signed_solve_window
    (main : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code) :
    ∃ a > (0 : ℝ), ∀ e ∈ Ioc 0 a, SignedSolvedAt «D» raw z m ρ θ d ds δ C code e := by
  obtain ⟨a,κ,ha,_,sign⟩ := original_material_signature_window b «D» raw z m ρ sf θ d ds δ C code g main
  obtain ⟨_,_,pay⟩ := main
  obtain ⟨_,_,c,_,hc,_,_,_,_,_,solve,_⟩ := pay
  refine signedGraphMeet ha hc ?_
  intro e he hbound
  have fe := solve e hbound
  exact ⟨(sign e he).2,fe.1,fe.2.1⟩

def NamedSignedGraphFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧
    ∃ χ : Site → M → ℝ,
      (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1) ∧
      (∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1}) ∧
      (∀ J : Finset Site,(⋂ i∈J,tsupport (χ i))=∅ ↔ (⋂ i∈J,tsupport (d i))=∅) ∧
    ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (code := code) «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm ∧
            GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

/-- A single choice in the existing numerical neighborhood suffices.
The same cutoff arrays, character, master choices, physical code and
rotation supplier are kept through the signed and solve windows. -/
theorem NamedRespondingFiber.signed (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedRespondingFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedSignedGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm := by
  delta NamedSignedGraphFiber
  intro raw base
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,choose⟩ := fiber
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,?_⟩
  intro δ positive J opened member
  obtain ⟨z,m,inJ,candidate,main,mixed,rotation,coupled,initial,stalls⟩ := choose δ positive J opened member
  refine ⟨z,m,inJ,candidate,main,mixed,rotation,?_,initial,stalls⟩
  exact signedGraphCoupling
    (NativeMainlineWindow.signed_solve_window b «D» raw z m ρ sf θ d ds δ C code g main)
    coupled

def SignedGraphMaterialData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NamedSignedGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields g₀ h₇ height s dist cb db lim imm

/-- The passage to the signed measuring interval takes place after the
same raw parameter and for every positive-volume region of codes. -/
theorem RespondingMaterialData.signed {P : M → Amb} {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RespondingMaterialData P imm g U Nmin g₀ h₇ height s dist cb db lim) :
    SignedGraphMaterialData P imm g U Nmin g₀ h₇ height s dist cb db lim := by
  delta SignedGraphMaterialData
  intro hd
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,choose⟩ := material
  refine ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,?_⟩
  intro region hreg
  exact NamedRespondingFiber.signed (n := n) (M := M) (pos := pos) (f := P)
    (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)) («D» := «D») (seed := seed) (C := C) (g := g) (g₀ := g₀)
    (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
    (weight := w) (weak := weak) (fields := fields)
    imm r Nmin (fun _ _ => 0) t old bank num region (choose region hreg)

#print axioms signedGraphMeet
#print axioms signedGraphCoupling
#print axioms SignedSolvedAt
#print axioms NativeMainlineWindow.signed_solve_window
#print axioms NamedSignedGraphFiber
#print axioms NamedRespondingFiber.signed
#print axioms SignedGraphMaterialData
#print axioms RespondingMaterialData.signed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
