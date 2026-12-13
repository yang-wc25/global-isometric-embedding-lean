import CriticalEmbedding.Coefficients.NativeElectedSliceRegularity
import CriticalEmbedding.Coefficients.NativeRegularGroupGeometry
import CriticalEmbedding.Coefficients.NativeSignedSolveWindow
import CriticalEmbedding.Coefficients.NativeSignedGraphElection

/-! # Signed Schur groups in the responding graph election

One coupling and one raw rotation preserve the original solved
equation, metric prices and Fourier mean together with every signed
high-node group. The optional floor is bought before choosing that
coupling by restricting its freely prescribed upper bound.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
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
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => (𝓘(ℝ,CriticalEmbedding.E n)).prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i


open Endpoint
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := materialPulseLower 4) (hi := materialPulseUpper 4) «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse

private def rotatedGroupMean (regular : Bool) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)), IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ q : Parameter,extra q) → ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ →
          ∃ q∈Vᵣ,extra q ∧ (if regular then
            OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
            else OriginalSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q) ∧
            OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
            ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ) (pulse : M → Time),
              let H := Hdebit ε ratios p t cost
              let T := Tread B spray q pulse
              T.RowSeparation H ∧ T.install H=H ∧
              ∀ A x (v w : TangentSpace IM x),T.meanValue H A x v w=H.family A x v w

def RotatedSignedOriginalMean (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  rotatedGroupMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields false imm

def RotatedRegularOriginalMean (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  rotatedGroupMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields true imm

theorem RotatedRegularOriginalMean.to_signed (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (mean : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    RotatedSignedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm := by
  obtain ⟨E,V,B,op,slab,smooth,norm,compare,spray,pick⟩ := mean
  refine ⟨E,V,B,op,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU zero
  obtain ⟨q,hq,hx,groups,rest⟩ := pick extra ae U openU zero
  exact ⟨q,hq,hx,OriginalRegularSignedGroupRotation.to_signed b «D» raw z m ρ sf θ d ds ε δ C code
    orderₚ radius₁ B imm q groups,rest⟩

/-- Both events attached to this mean supplier are imposed in the same
draw of its actual rotation. All later pulse functions retain that draw. -/
theorem RotatedOriginalMean.with_regular_groups (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    {κ k : ℝ} (hκ : 0<κ) (geom : NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ε k)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lowerₚ upperₚ δ C code ε κ)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (supplier : RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := supplier
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU zero
  let keep := fun q : Parameter =>
    OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
    (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
    ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ) (pulse : M → Time),
      let H := Hdebit ε ratios p t cost
      let T := Tread B spray q pulse
      T.RowSeparation H ∧ T.install H=H ∧
      ∀ A x (v w : TangentSpace IM x),T.meanValue H A x v w=H.family A x v w
  obtain ⟨q,hq,hx,old,groups⟩ := elect_original_regular_groups_on_same_spray b «D» raw z m ρ sf θ d ds ε δ C code g
    orderₚ radius₁ B V slab smooth norm (fun _ => contMDiff_const) (fun _ _ => zero_lt_one) spray
    large href imm hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 hκ geom floor solved.1
    base sw K O η sites keep pick extra ae U openU zero
  exact ⟨q,hq,hx,groups,old⟩

theorem RotatedOriginalMean.with_schur_groups (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    {κ k : ℝ} (hκ : 0<κ) (geom : NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ε k)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lowerₚ upperₚ δ C code ε κ)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (supplier : RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    RotatedSignedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm := by
  have out := RotatedOriginalMean.with_regular_groups b «D» raw z m ρ sf θ d ds ε δ C code seed g
    χ weight weak fields large href imm hf hflag base sw K O η sites hκ geom floor solved supplier
  exact RotatedRegularOriginalMean.to_signed b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm out

private def namedGroupGraphFiber (regular : Bool) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → ReferenceAmbient n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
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
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm ∧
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
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → ReferenceAmbient n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  namedGroupGraphFiber «D» false seed r Nmin f₀ t b g old bank w region C weight weak fields
    g₀ h₇ height s dist cb db lim imm

def NamedRegularSchurGraphFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → ReferenceAmbient n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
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
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,choose⟩ := fiber
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,?_⟩
  intro δ hδ J opened member
  obtain ⟨z,m,inJ,candidate,main,mixed,rot,chooseε,initial,stalls⟩ := choose δ hδ J opened member
  refine ⟨z,m,inJ,candidate,main,mixed,rot,?_,initial,stalls⟩
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  have hf (i) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i) := (hf₀ i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i)
  obtain ⟨a,kframe,κ,ha,_,hκ,paid⟩ := NativeMainlineWindow.original_floor_and_geometry «D» raw z m ρ sf θ d ds
    b g lowerₚ upperₚ δ C code main
  intro upper positive
  obtain ⟨ε,he,signs,buffer,mean,prices⟩ := chooseε (min upper a) (lt_min positive ha)
  obtain ⟨geom,floor,_⟩ := paid ε ⟨he.1,he.2.le.trans (min_le_right _ _)⟩
  refine ⟨ε,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,signs,buffer,?_,prices⟩
  exact RotatedOriginalMean.with_regular_groups b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
    large href imm hf prog.switch_smooth _ sw K O η sites hκ geom floor signs mean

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
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,χ,reg,inside,nerve,
    code,mem,detect,fiber⟩ := fiber
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,χ,reg,inside,nerve,
    code,mem,detect,?_⟩
  intro δ hδ J op atJ
  obtain ⟨z,m,inJ,candidate,main,mixed,rot,choose,rest⟩ := fiber δ hδ J op atJ
  refine ⟨z,m,inJ,candidate,main,mixed,rot,?_,rest⟩
  intro upper positive
  obtain ⟨ε,he,signs,geom,mean,prices⟩ := choose upper positive
  exact ⟨ε,he,signs,geom,RotatedRegularOriginalMean.to_signed b «D» _ z m ρ sf θ d ds ε δ C code
    seed χ weight weak fields imm mean,prices⟩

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
  have regular := NamedSignedGraphFiber.with_regular_groups (b := b) («D» := «D») (seed := seed) (C := C)
    (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := weight) (weak := weak) (fields := fields)
    large href imm r Nmin f₀ hf₀ t old bank num region fiber
  exact NamedRegularSchurGraphFiber.to_signed (b := b) («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := weight) (weak := weak) (fields := fields) imm r Nmin f₀ t old bank num region regular

private def groupGraphMaterialData (regular : Bool) (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → ReferenceAmbient n) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n),∃ fields : ReferencePulseFields (f := f) weight weak,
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
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → ReferenceAmbient n) : Prop :=
  groupGraphMaterialData false f imm g U Nmin g₀ h₇ height s dist cb db lim

def RegularSchurGraphMaterialData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → ReferenceAmbient n) : Prop :=
  groupGraphMaterialData true f imm g U Nmin g₀ h₇ height s dist cb db lim

/-- The inventory, cutoff menus, raw table, integer numbers and
positive code-region choices all remain those of the actual source. -/
theorem SignedGraphMaterialData.with_regular_groups (large : physicalSchurThreshold≤n)
    {f : M → (ReferenceAmbient n)} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : SignedGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    RegularSchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  unfold RegularSchurGraphMaterialData groupGraphMaterialData
  intro hd
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,choose⟩ := material
  refine ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,?_⟩
  intro region hreg
  exact NamedSignedGraphFiber.with_regular_groups (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)) («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := w) (weak := weak) (fields := fields) large href imm r Nmin
    (fun _ _ => 0) (fun _ => contMDiff_const) t old bank num region (choose region hreg)

theorem RespondingMaterialData.with_regular_groups (large : physicalSchurThreshold≤n)
    {f : M → (ReferenceAmbient n)} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RespondingMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    RegularSchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim :=
  SignedGraphMaterialData.with_regular_groups (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s)
    (dist := dist) (cb := cb) (db := db) (lim := lim) large href (RespondingMaterialData.signed
      (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist)
      (cb := cb) (db := db) (lim := lim) material)

/-- The inventory, cutoff menus, raw table, integer numbers and
positive code-region choices all remain those of the actual source. -/
theorem SignedGraphMaterialData.with_schur_groups (large : physicalSchurThreshold≤n)
    {f : M → (ReferenceAmbient n)} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : SignedGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    SchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  unfold SchurGraphMaterialData groupGraphMaterialData
  intro hd
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,choose⟩ := material
  refine ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,?_⟩
  intro region hreg
  exact NamedSignedGraphFiber.with_schur_groups (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)) («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (weight := w) (weak := weak) (fields := fields) large href imm r Nmin
    (fun _ _ => 0) (fun _ => contMDiff_const) t old bank num region (choose region hreg)

theorem RespondingMaterialData.with_schur_groups (large : physicalSchurThreshold≤n)
    {f : M → (ReferenceAmbient n)} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RespondingMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    SchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim :=
  SignedGraphMaterialData.with_schur_groups (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s)
    (dist := dist) (cb := cb) (db := db) (lim := lim) large href (RespondingMaterialData.signed
      (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist)
      (cb := cb) (db := db) (lim := lim) material)

#print axioms RotatedOriginalMean.with_schur_groups
#print axioms RotatedOriginalMean.with_regular_groups
#print axioms RotatedRegularOriginalMean
#print axioms NamedRegularSchurGraphFiber
#print axioms NamedSignedGraphFiber.with_schur_groups
#print axioms RespondingMaterialData.with_schur_groups
#print axioms RespondingMaterialData.with_regular_groups
#print axioms NamedRegularSchurGraphFiber.to_signed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
