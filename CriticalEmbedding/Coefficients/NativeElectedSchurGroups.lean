import CriticalEmbedding.Coefficients.NativeRegularGroupGeometry
import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection

noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section ElectedParameters

private theorem elected_common_bounds {u a b c e : ℝ}
    (he : e ∈ Ioo 0 (min u (min a (min b c)))) :
    e ∈ Ioo 0 u ∧ |e| ≤ a ∧ e ∈ Ioc 0 b ∧ |e| ≤ c ∧ e ∈ Ioc 0 c := by
  have h := he.2.le.trans (min_le_right _ _)
  have tail := h.trans (min_le_right _ _)
  rw [abs_of_pos he.1]
  exact ⟨⟨he.1, he.2.trans_le (min_le_left _ _)⟩, h.trans (min_le_left _ _),
    ⟨he.1, tail.trans (min_le_left _ _)⟩, tail.trans (min_le_right _ _),
    he.1, tail.trans (min_le_right _ _)⟩

private theorem elected_retain_rotation {X : Type*} {U : Set X}
    {test rotation details : X → Prop}
    (draw : ∃ q ∈ U, test q ∧ rotation q ∧ details q) :
    ∃ q ∈ U, test q ∧ rotation q := by
  obtain ⟨q,hq,pass,rot,_⟩ := draw
  exact ⟨q,hq,pass,rot⟩

end ElectedParameters

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds ε δ C f

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section Elected

local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "D₄" => (n-1-96*96)
local notation "RawDim" => finrank ℝ Raw
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "OriginalSigns" => originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε

open RewrittenPrefix MaterialDirection

private local instance electedGroupFormAdd {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Choose the physical coupling and then the single rotation satisfying both
the four-direction and high-Schur incidence tests. Every compression at every
original mark has an actual selected direction on each signed sheet for every
nonzero compressed stress. The full and basic complex ranks and the radical
fees are read in this same compression chart. -/
theorem elect_original_signed_regular_directions
    (hn : max nativeComplexDirectionThreshold physicalSchurThreshold ≤ n)
    (ord : lo ≤ hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧
    ∃ e ∈ Ioo 0 upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e) ∧
      (∀ k : Marks,Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C e k)) ∧
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0 < radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k, 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
            ∀ R : Set Parameter, IsOpen R → 0∈R → ∃ q∈R, extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q ∧
              OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds e δ C code ord radius B imm q ∧
              OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  have hc04 : nativeComplexDirectionThreshold ≤ n := (le_max_left _ _).trans hn
  have hSchur : physicalSchurThreshold ≤ n := (le_max_right _ _).trans hn
  have tail := (physicalSchurThreshold_spec hSchur).1
  have basic := NativeMainlineWindow.basic (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code full
  have exactHeld := NativeBasicRankWindow.exact_held (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨t₀,κ₀,ht₀,hκ₀,optional⟩ :=
    NativeExactHeldWindow.original_optional_floor (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds b m ρ θ d g lo hi δ C code exactHeld
  obtain ⟨t₁,_,ht₁,_,signed⟩ :=
    original_material_signature_window b «D» raw z m ρ sf θ d ds δ C code g full
  obtain ⟨_,_,pay⟩ := full
  obtain ⟨_,_,t₂,_,ht₂,_,_,_,_,_,solve,works⟩ := pay
  let limit := min upper (min t₀ (min t₁ t₂))
  have hlim : 0 < limit := lt_min hu (lt_min ht₀ (lt_min ht₁ ht₂))
  obtain ⟨slack,e,he,κ,E,hκ,geom,fields⟩ :=
    elect_original_regular_cubic_sheets («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (b := b) (g := g) (seed := seed) hc04 ord href imm hf
      hflag hsite hinner full numeric sw K O η installed limit hlim
  obtain ⟨inside,h₀,h₁,habs,h₂⟩ := elected_common_bounds (u := upper) (a := t₀) (b := t₁) (c := t₂) he
  have floor := optional e h₀
  have solSmooth := (solve e habs).1
  have signs := (signed e h₁).2
  have paid := works e h₂
  have heldOnto (k : Marks) : Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C e k) :=
    ((paid.1.1.1.2.2.2 k).1).1
  refine ⟨slack,e,inside,κ,E,hκ,geom,solSmooth,heldOnto,?_⟩
  intro radius rad hr
  obtain ⟨V,B,op,slab,sm,norm,compare,spray,draw⟩ := fields radius rad hr
  refine ⟨V,B,op,slab,sm,norm,compare,spray,?_⟩
  intro extra good R hR zero
  let keep := fun q : Parameter => OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q
  have selector : ∀ test : Parameter → Prop, (∀ᵐ q : Parameter, test q) →
      ∀ S : Set Parameter, IsOpen S → 0∈S → ∃ q∈S, test q ∧ keep q := by
    intro test ht S hopen base
    exact elected_retain_rotation (draw test ht S hopen base)
  obtain ⟨q,hq,pass,rotation,groups⟩ := elect_original_regular_groups_on_same_spray
    b «D» raw z m ρ sf θ d ds e δ C code g ord radius B V slab sm norm rad hr spray hSchur
    href imm hf hflag hsite hinner solSmooth hκ₀ geom floor signs numeric sw K O η installed
    keep selector extra good R hR zero
  refine ⟨q,hq,pass,rotation,groups,?_⟩
  refine OriginalRegularSignedGroupRotation.complex_charts_at_rotation b «D» raw z m ρ sf θ d ds
    e δ C code g ord radius B imm q ((by decide : 17*96 ≤ 1000000000000).trans tail) geom ?_ groups
  intro k
  exact NativeStress.original_complex_direction_bounds «D» b _ _
    (NativeStress.native_original_products «D» raw hf z m ρ θ d ds δ C code e k) (paid.1.1.2 k)

end Elected

#print axioms elect_original_signed_regular_directions

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
