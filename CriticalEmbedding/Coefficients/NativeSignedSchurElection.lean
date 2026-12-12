import CriticalEmbedding.Coefficients.NativeElectedSchurGroups
import CriticalEmbedding.Coefficients.NativeSignedGraphElection

/-! # Signed Schur groups in the responding graph election

One coupling and one raw rotation preserve the original solved
equation, metric prices and Fourier mean together with every signed
high-node group. The optional floor is bought before choosing that
coupling by restricting its freely prescribed upper bound.
-/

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

/-- Both events attached to this mean supplier are imposed in the same
draw of its actual rotation. All later pulse functions retain that draw. -/
theorem RotatedOriginalMean.with_regular_groups (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    {κ k : ℝ} (hκ : 0<κ) (geom : NativeMainlineGeometry (I := IM) (n := n) (M := M)
      (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ε k)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lowerₚ upperₚ δ C code ε κ)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (supplier : RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := supplier
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  let keep := fun q : Parameter =>
      OriginalFourRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds δ C ε orderₚ radius₁ B imm q ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
      ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ) (pulse : M → Time),
        let H := Hdebit ε ratios p t cost
        let T := Tread B spray q pulse
        T.RowSeparation H ∧ T.install H=H ∧
        ∀ A x (v w : TangentSpace IM x),T.meanValue H A x v w=H.family (n := n) A x v w
  refine schurSelectBoth (X := Parameter) volume keep ?_
  exact elect_original_regular_groups_on_same_spray (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lowerₚ) (hi := upperₚ) (f := f) (κ := κ) (κframe := k)
    b «D» raw z m ρ sf θ d ds ε δ C code g
    orderₚ radius₁ B V slab smooth norm (fun _ => contMDiff_const) (fun _ _ => zero_lt_one) spray
    large href imm hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 hκ geom floor solved.1
    base sw K O η sites keep pick

theorem RotatedOriginalMean.with_schur_groups (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    {κ k : ℝ} (hκ : 0<κ) (geom : NativeMainlineGeometry (I := IM) (n := n) (M := M)
      (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ε k)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lowerₚ upperₚ δ C code ε κ)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (supplier : RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    RotatedSignedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm := by
  have out := RotatedOriginalMean.with_regular_groups (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (f := f) (κ := κ) (k := k) b «D» raw z m ρ sf θ d ds ε δ C code seed g
    χ weight weak fields large href imm hf hflag base sw K O η sites hκ geom floor solved supplier
  exact RotatedRegularOriginalMean.to_signed (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (f := f) b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm out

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

/-- The same character and master choice satisfy the signed Schur
election for each requested coupling upper bound. -/
theorem NamedSignedGraphFiber.with_regular_groups (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (num : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedSignedGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedRegularSchurGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm := by
  delta NamedSignedGraphFiber at fiber
  delta NamedRegularSchurGraphFiber
  delta namedGroupGraphFiber
  intro raw base
  refine schurKeepSites (Flag := OldLine n → M → ℝ) (Switch := Fin 2 → M → ℝ)
    (old := old) (bank := bank) (Patch := Site → Set M)
    (Mask := Site → M → ℝ) fiber ?_
  intro ρ sf θ sw prog K O d ds η sites rest
  obtain ⟨χ,reg,inside,nerve,code,inCode,detect,choose⟩ := rest
  refine ⟨χ,reg,inside,nerve,code,inCode,detect,?_⟩
  intro δ hδ J opened member
  have hf (i : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i) :=
    (hf₀ i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i)
  refine schurKeepCandidate (Z := NativeInteger n pos Nmin) (Choices := MasterChoices n)
    (choose δ hδ J opened member) ?_
  intro z m main upper positive
  obtain ⟨a,kframe,κ,ha,_,hκ,paid⟩ :=
    NativeMainlineWindow.original_floor_and_geometry (I := IM) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code main
  refine ⟨min upper a,lt_min positive ha,min_le_left _ _,?_⟩
  intro ε he signs mean
  obtain ⟨geom,floor,_⟩ := paid ε ⟨he.1,he.2.le.trans (min_le_right _ _)⟩
  exact RotatedOriginalMean.with_regular_groups (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (f := f) (κ := κ) (k := kframe) b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
    large href imm hf prog.switch_smooth base sw K O η sites hκ geom floor signs mean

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

theorem NamedSignedGraphFiber.with_schur_groups (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (num : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedSignedGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedSchurGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm := by
  have regular := NamedSignedGraphFiber.with_regular_groups (n := n) (M := M) (pos := pos) (f := f)
    (b := b) («D» := «D») (seed := seed) (C := C)
    (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := weight) (weak := weak) (fields := fields)
    large href imm r Nmin f₀ hf₀ t old bank num region fiber
  exact NamedRegularSchurGraphFiber.to_signed (n := n) (M := M) (pos := pos) (f := f)
    (b := b) («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := weight) (weak := weak) (fields := fields) imm r Nmin f₀ t old bank num region regular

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

/-- The inventory, cutoff menus, raw table, integer numbers and
positive code-region choices all remain those of the actual source. -/
theorem SignedGraphMaterialData.with_regular_groups (large : physicalSchurThreshold≤n)
    {f : M → Amb} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : SignedGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    RegularSchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  delta RegularSchurGraphMaterialData
  delta groupGraphMaterialData
  intro hd
  obtain ⟨seed,w,weak,fields,r,hr,hpos,«D»,hD,C,minor,support,selected⟩ := material
  refine ⟨seed,w,weak,fields,r,hr,hpos,«D»,hD,C,minor,support,?_⟩
  refine schurMapRegions (OldSet := Set (OldLine n → M → ℝ)) (BankSet := Set (Fin 2 → M → ℝ))
    (Numbers := CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (Jet := Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (Region := Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) selected ?_
  intro old bank num t region fiber
  exact NamedSignedGraphFiber.with_regular_groups (n := n) (M := M) (pos := hpos) (f := f)
    (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
    («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := w) (weak := weak) (fields := fields) large href imm r Nmin
    (fun _ _ => 0) (fun _ => contMDiff_const) t old bank num region fiber

theorem RespondingMaterialData.with_regular_groups (large : physicalSchurThreshold≤n)
    {f : M → Amb} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RespondingMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    RegularSchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim :=
  SignedGraphMaterialData.with_regular_groups (n := n) (M := M) (f := f) (imm := imm) (U := U)
    (Nmin := Nmin) (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s)
    (dist := dist) (cb := cb) (db := db) (lim := lim) large href
    (RespondingMaterialData.signed (n := n) (M := M) (P := f) (imm := imm) (U := U) (Nmin := Nmin)
      (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist)
      (cb := cb) (db := db) (lim := lim) material)

/-- The inventory, cutoff menus, raw table, integer numbers and
positive code-region choices all remain those of the actual source. -/
theorem SignedGraphMaterialData.with_schur_groups (large : physicalSchurThreshold≤n)
    {f : M → Amb} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : SignedGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    SchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  delta SchurGraphMaterialData
  delta groupGraphMaterialData
  intro hd
  obtain ⟨seed,w,weak,fields,r,hr,hpos,«D»,hD,C,minor,support,selected⟩ := material
  refine ⟨seed,w,weak,fields,r,hr,hpos,«D»,hD,C,minor,support,?_⟩
  refine schurMapRegions (OldSet := Set (OldLine n → M → ℝ)) (BankSet := Set (Fin 2 → M → ℝ))
    (Numbers := CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (Jet := Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (Region := Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) selected ?_
  intro old bank num t region fiber
  exact NamedSignedGraphFiber.with_schur_groups (n := n) (M := M) (pos := hpos) (f := f)
    (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
    («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := w) (weak := weak) (fields := fields) large href imm r Nmin
    (fun _ _ => 0) (fun _ => contMDiff_const) t old bank num region fiber

theorem RespondingMaterialData.with_schur_groups (large : physicalSchurThreshold≤n)
    {f : M → Amb} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RespondingMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    SchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim :=
  SignedGraphMaterialData.with_schur_groups (n := n) (M := M) (f := f) (imm := imm) (U := U)
    (Nmin := Nmin) (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s)
    (dist := dist) (cb := cb) (db := db) (lim := lim) large href
    (RespondingMaterialData.signed (n := n) (M := M) (P := f) (imm := imm) (U := U) (Nmin := Nmin)
      (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist)
      (cb := cb) (db := db) (lim := lim) material)

#print axioms schurForgetRegularity
#print axioms schurSelectBoth
#print axioms schurKeepSites
#print axioms schurKeepCandidate
#print axioms schurMapRegions
#print axioms RotatedSignedOriginalMean
#print axioms RotatedRegularOriginalMean
#print axioms RotatedRegularOriginalMean.to_signed
#print axioms RotatedOriginalMean.with_regular_groups
#print axioms RotatedOriginalMean.with_schur_groups
#print axioms NamedSchurGraphFiber
#print axioms NamedRegularSchurGraphFiber
#print axioms NamedSignedGraphFiber.with_regular_groups
#print axioms NamedRegularSchurGraphFiber.to_signed
#print axioms NamedSignedGraphFiber.with_schur_groups
#print axioms SchurGraphMaterialData
#print axioms RegularSchurGraphMaterialData
#print axioms SignedGraphMaterialData.with_regular_groups
#print axioms RespondingMaterialData.with_regular_groups
#print axioms SignedGraphMaterialData.with_schur_groups
#print axioms RespondingMaterialData.with_schur_groups

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
