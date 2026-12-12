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

end

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 120000


noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Groups

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance groupHeldAdd : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)
def signedCubicGroups (hC : Surjective C) (τ : C.ker) (sign : ℝ) (S : Set X) (β : J → X)
    (mask : J → ℝ) (n : ℕ) : Prop :=
  ∃ (Q : ExactSignedProjectiveSheet W C τ sign S 96) (I : Type u) (_ : Countable I)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U I),
    Q.d=n/9-1-96*96 ∧
    ∃ v : Fin (n/(17*96)) → SignedGroupMark W C τ sign (Z.goodPart S) β mask 96,
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 96 => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 2 => (v z.1).reading hC z.2)
end Groups
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance regularSheetFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

/-- The marked vectors still carry their full original cubic columns
and independent readings. The stored parameter of each vector connects
those algebraic witnesses to the genuine differential on the common
analytic sheet. -/
structure RegularSignedGroupFamily (hC : Surjective C) (τ : C.ker) (sign : ℝ)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (β : J → X) (mask : J → ℝ) (n : ℕ) where
  sheet : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) 96
  dim : sheet.d=n/9-1-96*96
  analytic : AnalyticOnNhd ℝ sheet.φ sheet.U
  projective : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (sheet.φ y))
  registered : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W P C (sheet.φ y))
  Index : Type u
  countable : Countable Index
  bad : IntrinsicCubicBadCharts W C β mask sheet.φ sheet.U Index
  mark : Fin (n/(17*96)) → SignedGroupMark W C τ sign (bad.goodPart (univ∩(«D»:Set X)∩{u | pivot.read u=1})) β mask 96
  parameter : Fin (n/(17*96)) → Fin sheet.d → ℝ
  inside : ∀ j,parameter j ∈ sheet.U
  at_parameter : ∀ j,sheet.φ (parameter j)=(mark j).u
  left_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 96 => (mark i.1).leftVector i.2)
  weak_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 2 => (mark i.1).reading hC i.2)

variable {W C}

theorem RegularSignedGroupFamily.to_signed {hC : Surjective C} {τ : C.ker} {sign : ℝ}
    {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) :
    signedCubicGroups W C hC τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) β mask n :=
  ⟨F.sheet,F.Index,F.countable,F.bad,F.dim,F.mark,F.left_independent,F.weak_independent⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
set_option synthInstance.maxSize 4096

private local instance schurCompactAngle : CompactSpace Real.Angle := by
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
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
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
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance schurTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)
open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section KernelFiber
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basisArg:arg patchData:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
private local instance schurFormAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local notation "RegSpace" patchData:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta (P := patchData) s))
/-- A signed family for all nonzero stresses on one original material
patch, with the actual physical reading order and signs. -/
def MaterialKernelPatch.signedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      signedCubicGroups W C₀ sur τ sign (Set.univ∩(A:Set Cov)∩{x | (originalMaterialPivot (X := Cov) j).read x=1})
        (P.cubicBeta s) (P.cubicMask s) n

/-- Keep the original sheet parameter and both Schur differentials of every group. -/
def MaterialKernelPatch.regularSignedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      Nonempty (RegularSignedGroupFamily W C₀ sur τ sign A (RegSpace P s) (originalMaterialPivot (X := Cov) j)
        (P.cubicBeta s) (P.cubicMask s) n)

theorem MaterialKernelPatch.signed_groups_of_regular
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : Point P)
    (h : (q,s.1)∈P.rawSource) (groups : P.regularSignedGroupFiber b imm q s h) :
    P.signedGroupFiber b imm q s h := by
  obtain ⟨sur,all⟩ := groups
  refine ⟨sur,?_⟩
  intro τ hτ sign hs
  obtain ⟨A,j,dimA,⟨family⟩⟩ := all τ hτ sign hs
  exact ⟨A,j,dimA,family.to_signed⟩

end KernelFiber

section Elected

/-- One finite material atlas and its countably many chart patches
cover every original mark for this rotation. On every admitted patch
all nonzero original compressed stresses receive both signed groups. -/
def OriginalSignedGroupRotation (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → Patch ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      (chart j i).signedGroupFiber b imm q (x,((chart j i).rawRead (q,x)).2) h

/-- The same marked covering condition, with the exact coordinates of
all finite groups on their common regular signed sheet. -/
def OriginalRegularSignedGroupRotation (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → Patch ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      (chart j i).regularSignedGroupFiber b imm q (x,((chart j i).rawRead (q,x)).2) h

theorem OriginalRegularSignedGroupRotation.to_signed (ord : lo≤hi)
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    OriginalSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨centers,U,μ,L,count,P,charts,cover,atMark⟩ := groups
  refine ⟨centers,U,μ,L,count,P,charts,cover,?_⟩
  intro j i x hx
  exact (P j i).signed_groups_of_regular b imm q _ hx (atMark j i x hx)

end Elected
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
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
open scoped AtlasParameterInstances

section
open MeasureTheory
open scoped MeasureTheory

private theorem schurForgetRegularity {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [Zero X] (ν : Measure X) {regular signed₀ retain : X → Prop}
    (pick : ∀ test : X → Prop, (∀ᵐ p ∂ν, test p) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ regular q ∧ retain q)
    (forget : ∀ q, regular q → signed₀ q) :
    ∀ test : X → Prop, (∀ᵐ p ∂ν, test p) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ signed₀ q ∧ retain q := by
  intro test pass U op hU
  obtain ⟨q,hq,ok,groups,old⟩ := pick test pass U op hU
  exact ⟨q,hq,ok,forget q groups,old⟩

private theorem schurSelectBoth {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [Zero X] (ν : Measure X) (retain : X → Prop) {regular : X → Prop}
    (select : ∀ test : X → Prop, (∀ᵐ p ∂ν, test p) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ retain q ∧ regular q) :
    ∀ test : X → Prop, (∀ᵐ p ∂ν, test p) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ regular q ∧ retain q := by
  intro test pass U op hU
  obtain ⟨q,hq,ok,old,groups⟩ := select test pass U op hU
  exact ⟨q,hq,ok,groups,old⟩

private theorem schurKeepSites {Flag : Type*} {Switch : Type*} {Patch : Type*} {Mask : Type*}
    {old : Set Flag} {bank : Set Switch}
    {program : Flag → Flag → Prop} {tubes : Switch → Switch → Prop}
    {rows : Flag → Switch → Switch → Prop}
    {sites : Flag → Flag → Switch → Switch → Patch → Patch → Mask → Mask → ℝ → Prop}
    {copies : Patch → Mask → Mask → Prop}
    {source target : Flag → Flag → Switch → Switch → Mask → Mask → Prop}
    («given» : ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      program ρ sf ∧ tubes θ sw ∧ rows ρ θ sw ∧
      ∃ K O d ds η, sites ρ sf θ sw K O d ds η ∧ copies K d ds ∧ source ρ sf θ sw d ds)
    (extend₀ : ∀ ρ sf θ sw, program ρ sf → ∀ K O d ds η, sites ρ sf θ sw K O d ds η →
      source ρ sf θ sw d ds → target ρ sf θ sw d ds) :
    ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      program ρ sf ∧ tubes θ sw ∧ rows ρ θ sw ∧
      ∃ K O d ds η, sites ρ sf θ sw K O d ds η ∧ copies K d ds ∧ target ρ sf θ sw d ds := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,hp,ht,hr,K,O,d,ds,η,hs,hc,rest⟩ := «given»
  exact ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,hp,ht,hr,K,O,d,ds,η,hs,hc,
    extend₀ ρ sf θ sw hp K O d ds η hs rest⟩

-- Shrink the range of the original selector only once. This keeps its
-- signs, geometry and prices at the exact coupling chosen in that range.
private theorem schurKeepCandidate {Z : Type*} {Choices : Type*}
    {member candidate main₀ mixed directions tests : Z → Choices → Prop}
    {solved geometry rotated priced upgraded : Z → Choices → ℝ → Prop}
    (selected : ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ directions z m ∧
      (∀ upper > (0:ℝ), ∃ e ∈ Ioo 0 upper, solved z m e ∧ geometry z m e ∧
        rotated z m e ∧ priced z m e) ∧ tests z m)
    (extendAt : ∀ z m, main₀ z m → ∀ upper > (0:ℝ), ∃ cap > (0:ℝ), cap ≤ upper ∧
      ∀ e ∈ Ioo 0 cap, solved z m e → rotated z m e → upgraded z m e) :
    ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ directions z m ∧
      (∀ upper > (0:ℝ), ∃ e ∈ Ioo 0 upper, solved z m e ∧ geometry z m e ∧
        upgraded z m e ∧ priced z m e) ∧ tests z m := by
  obtain ⟨z,m,hz,hc,hm,hx,hd,select,ht⟩ := selected
  refine ⟨z,m,hz,hc,hm,hx,hd,?_,ht⟩
  intro upper positive
  obtain ⟨cap,hcap,small,improve⟩ := extendAt z m hm upper positive
  obtain ⟨e,he,sol,geom,rot,prices⟩ := select cap hcap
  exact ⟨e,⟨he.1,he.2.trans_le small⟩,sol,geom,improve e he sol rot,prices⟩

private theorem schurMapRegions {OldSet : Type*} {BankSet : Type*} {Numbers : Type*}
    {Jet : Type*} {Region : Type*} {oldOK : OldSet → Prop} {bankOK library₀ : BankSet → Prop}
    {rewritten : OldSet → BankSet → Numbers → Jet → Prop} {basic₀ : Jet → Prop}
    {positive : Region → Prop} {source target : OldSet → BankSet → Numbers → Jet → Region → Prop}
    («given» : ∃ old, oldOK old ∧ ∃ bank, bankOK bank ∧ library₀ bank ∧
      ∃ w t, rewritten old bank w t ∧ basic₀ t ∧
        ∀ region, positive region → source old bank w t region)
    (liftFiber : ∀ old bank w t region, source old bank w t region → target old bank w t region) :
    ∃ old, oldOK old ∧ ∃ bank, bankOK bank ∧ library₀ bank ∧
      ∃ w t, rewritten old bank w t ∧ basic₀ t ∧
        ∀ region, positive region → target old bank w t region := by
  obtain ⟨old,ho,bank,hb,lib,w,t,hs,hr,every⟩ := «given»
  exact ⟨old,ho,bank,hb,lib,w,t,hs,hr,
    fun region hp => liftFiber old bank w t region (every region hp)⟩

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:max q:max y:max i:max => materialSpray (n := n) (M := M) (lo := lowerₚ) (hi := upperₚ) (f := f) radius₁ B (materialRawDecode (n := n) q) y i

open Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n)
  (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:max ratios:max p:max t:max cost:max =>
  electedInnerDebit (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    «D» raw z m ρ sf θ d ds e δ C χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:max spray:max q:max pulse:max =>
  SliceCoordinates.electedFourierTable (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code)
    «D» raw z m ρ sf θ d ds ε δ C seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

private def rotatedGroupMean (regular : Bool) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧
      (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
      (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε
          y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : _root_.CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativePhysicalSprayAt
        (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds ε δ C orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ q : Parameter,extra q) → ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ →
          ∃ q∈Vᵣ,extra q ∧ (if regular then
            OriginalRegularSignedGroupRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds ε δ C orderₚ radius₁ B imm q
            else OriginalSignedGroupRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds ε δ C orderₚ radius₁ B imm q) ∧
            OriginalFourRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds δ C ε orderₚ radius₁ B imm q ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
            ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ) (pulse : M → Time),
              let H := Hdebit ε ratios p t cost
              let T := Tread B spray q pulse
              T.RowSeparation H ∧ T.install H=H ∧
              ∀ A x (v w : TangentSpace IM x),T.meanValue H A x v w=H.family (n := n) A x v w

def RotatedSignedOriginalMean (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  rotatedGroupMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields false imm

def RotatedRegularOriginalMean (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  rotatedGroupMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields true imm

theorem RotatedRegularOriginalMean.to_signed (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (mean : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    RotatedSignedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm := by
  obtain ⟨E,V,B,op,slab,smooth,norm,compare,spray,pick⟩ := mean
  refine ⟨E,V,B,op,slab,smooth,norm,compare,spray,?_⟩
  refine schurForgetRegularity (X := Parameter) volume pick ?_
  intro q groups
  exact OriginalRegularSignedGroupRotation.to_signed (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lowerₚ) (hi := upperₚ) (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
    orderₚ radius₁ B imm q groups


private def namedGroupGraphFiber (regular : Bool) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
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
          NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
            «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (lo := lowerₚ) (hi := upperₚ) (f := f) b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            rotatedGroupMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields regular imm ∧
            GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

def NamedSchurGraphFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  namedGroupGraphFiber «D» false seed r Nmin f₀ t b g old bank w region C weight weak fields
    g₀ h₇ height s dist cb db lim imm

def NamedRegularSchurGraphFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  namedGroupGraphFiber «D» true seed r Nmin f₀ t b g old bank w region C weight weak fields
    g₀ h₇ height s dist cb db lim imm


theorem NamedRegularSchurGraphFiber.to_signed
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (num : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedRegularSchurGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedSchurGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm := by
  delta NamedRegularSchurGraphFiber at fiber
  delta namedGroupGraphFiber at fiber
  delta NamedSchurGraphFiber
  delta namedGroupGraphFiber
  intro raw base
  refine schurKeepSites (Flag := OldLine n → M → ℝ) (Switch := Fin 2 → M → ℝ)
    (old := old) (bank := bank) (Patch := Site → Set M)
    (Mask := Site → M → ℝ) fiber ?_
  intro ρ sf θ sw _ _ _ d ds _ _ rest
  obtain ⟨χ,reg,inside,nerve,code,mem,detect,choose⟩ := rest
  refine ⟨χ,reg,inside,nerve,code,mem,detect,?_⟩
  intro δ hδ J op atJ
  refine schurKeepCandidate (Z := NativeInteger n pos Nmin) (Choices := MasterChoices n)
    (choose δ hδ J op atJ) ?_
  intro z m _ upper positive
  refine ⟨upper,positive,le_rfl,?_⟩
  intro ε _ _ mean
  exact RotatedRegularOriginalMean.to_signed (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
    seed χ weight weak fields imm mean


private def groupGraphMaterialData (regular : Bool) (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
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
          namedGroupGraphFiber «D» regular seed r Nmin f₀ t b g old bank w region C weight weak fields g₀ h₇ height s dist cb db lim imm

def SchurGraphMaterialData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) : Prop :=
  groupGraphMaterialData false f imm g U Nmin g₀ h₇ height s dist cb db lim

def RegularSchurGraphMaterialData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) : Prop :=
  groupGraphMaterialData true f imm g U Nmin g₀ h₇ height s dist cb db lim


#print axioms schurForgetRegularity
#print axioms schurSelectBoth
#print axioms schurKeepSites
#print axioms schurKeepCandidate
#print axioms schurMapRegions
#print axioms signedCubicGroups
#print axioms RegularSignedGroupFamily
#print axioms RegularSignedGroupFamily.to_signed
#print axioms MaterialKernelPatch.signedGroupFiber
#print axioms MaterialKernelPatch.regularSignedGroupFiber
#print axioms MaterialKernelPatch.signed_groups_of_regular
#print axioms OriginalSignedGroupRotation
#print axioms OriginalRegularSignedGroupRotation
#print axioms OriginalRegularSignedGroupRotation.to_signed
#print axioms RotatedSignedOriginalMean
#print axioms RotatedRegularOriginalMean
#print axioms RotatedRegularOriginalMean.to_signed
#print axioms NamedSchurGraphFiber
#print axioms NamedRegularSchurGraphFiber
#print axioms NamedRegularSchurGraphFiber.to_signed
#print axioms SchurGraphMaterialData
#print axioms RegularSchurGraphMaterialData

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
