import CriticalEmbedding.Coefficients.NativeSignedSchurHistory
import CriticalEmbedding.Coefficients.NativeMovingSignedFloors

/-! Local selection around a first rotation while preserving all requirements of the original metric history. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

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
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option maxRecDepth 8192
set_option quotPrecheck false

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i


open Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (maximal : ∀ i,chart i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
  (K : «ι» → Set (CriticalEmbedding.E n))
  (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target)

section Persistent

open TopologicalSpace

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X] (ν : Measure X)

/-- Every open neighborhood of this point contains a subset of positive outer
measure satisfying the same material requirements. -/
def PersistentMaterialPoint (keep : X → Prop) (p : X) : Prop :=
  ∀ V : Set X,IsOpen V → p∈V → ν (V ∩ {x | keep x})≠0

/-- Countability of the original parameter topology suffices for arbitrary
predicates on the full material data. -/
theorem ae_persistent_material_point (keep : X → Prop) :
    ∀ᵐ p ∂ν,keep p → PersistentMaterialPoint ν keep p := by
  classical
  let A := {x | keep x}
  let J := ↥(countableBasis X)
  letI : Countable J := (countable_countableBasis X).to_subtype
  have each (j : J) : ∀ᵐ p ∂ν,p∈A → p∈j.val → ν (j.val ∩ A)≠0 := by
    by_cases hz : ν (j.val ∩ A)=0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p avoid
      exact fun ha hj => (avoid ⟨hj,ha⟩).elim
    · exact Filter.Eventually.of_forall fun _ _ _ => hz
  filter_upwards [ae_all_iff.mpr each] with p every
  intro hp V opened memV zero
  obtain ⟨U,basis,member,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open memV opened
  exact every ⟨U,basis⟩ hp member (measure_mono_null (fun _ h => ⟨sub h.1,h.2⟩) zero)

/-- A later conull test can be specified on the particular window selected
after the material point. Its witnesses retain the initial requirements. -/
theorem PersistentMaterialPoint.choose_inside {keep : X → Prop} {p : X}
    (persistent : PersistentMaterialPoint ν keep p) (V : Set X) (op : IsOpen V) (memV : p∈V)
    (late : X → Prop) (pass : ∀ᵐ x ∂ν,x∈V → late x) : ∃ x∈V,keep x ∧ late x := by
  by_contra empty
  apply persistent V op memV
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [pass] with x hx
  exact fun mem => empty ⟨x,mem.1,mem.2,hx mem.1⟩

/-- The first physical selector need only accept windows centered at the
origin. The second window may be centered at the actual first rotation. -/
theorem elect_persistent_material_point {keep early : X → Prop} {U : Set X}
    (first : ∀ test : X → Prop,(∀ᵐ p ∂ν,test p) → ∃ p∈U,test p ∧ keep p)
    (he : ∀ᵐ p ∂ν,early p) :
    ∃ p∈U,early p ∧ keep p ∧ PersistentMaterialPoint ν (fun x => x∈U ∧ early x ∧ keep x) p := by
  let joint (x : X) := x∈U ∧ early x ∧ keep x
  obtain ⟨p,hp,ok,accepted⟩ := first
    (fun p => early p ∧ (joint p → PersistentMaterialPoint ν joint p))
    (he.and (ae_persistent_material_point ν joint))
  exact ⟨p,hp,ok.1,accepted,ok.2 ⟨hp,ok.1,accepted⟩⟩

private theorem choose_persistent_inter
    {keep early : X → Prop} {U : Set X} {q : X}
    (persistent : PersistentMaterialPoint ν
      (fun x => x ∈ U ∧ early x ∧ keep x) q)
    (W : Set X) (oW : IsOpen W) (qW : q ∈ W) :
    ∀ N : Set X, IsOpen N → q ∈ N → ∀ late : X → Prop,
      (∀ᵐ p ∂ν, p ∈ N → late p) →
      ∃ p ∈ N, p ∈ W ∧ p ∈ U ∧ early p ∧ late p ∧ keep p := by
  intro N oN qN late pass
  have localPass : ∀ᵐ p ∂ν, p ∈ N ∩ W → late p :=
    pass.mono fun _ hp h => hp h.1
  obtain ⟨p,hp,kept,ok⟩ :=
    PersistentMaterialPoint.choose_inside ν persistent (N ∩ W)
      (oN.inter oW) ⟨qN,qW⟩ late localPass
  exact ⟨p,hp.1,hp.2,kept.1,kept.2.1,ok,kept.2.2⟩

end Persistent

local notation:max "History" cols:arg spr:arg p₀:arg => FixedRotationGraphProgram
  (B := cols) (hh := hh) (seed := seed) (spray := spr) (q := p₀) (chart := chart) (K := K)
  (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
  (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields)

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation
  (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lowerₚ) (hi := upperₚ) b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q

local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) b «D» raw z m ρ sf θ d ds δ C ε orderₚ radius₁ B imm q

local notation "UnitRotation" B:arg q:arg => (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1)

local notation "Full" B:arg spray:arg imm:arg q:arg => (Regular B q imm ∧ Rotation B q imm ∧
  UnitRotation B q ∧ History B spray q)

local notation "SignedAtlas" B:arg imm:arg q:arg sign:arg r:arg κ:arg => MovingSignedFloorAtlas (f := f) (lo := lowerₚ) (hi := upperₚ) b «D» raw z m
  ρ sf θ d ds ε δ C code g orderₚ radius₁ B imm q sign r κ

private theorem stressMarkRotationOfRegular (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (regular : Regular B q imm) :
    StressMarkRotation b «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B imm q :=
  regular

include maximal compact within in
/-- Parameter windows used to construct the Gaussian charts can be selected
after the first regular Schur rotation. Once the window is fixed, a second
rotation in it satisfies the original metric history and all joint tests
that hold almost everywhere on that window. The two rotations use the same
field, spray, prescribed energy and coupling. -/
theorem elected_persistent_regular_history
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (room : 17*96≤n)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (rotations : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
      ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : _root_.CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativePhysicalSprayAt
        (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds ε δ C orderₚ radius₁ B,
        ∀ (early : Parameter → Prop),(∀ᵐ p : Parameter,early p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,early q ∧ Full B spray imm q ∧
          ∃ r κ : ℝ,0<r ∧ 0<κ ∧ (∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedAtlas B imm q sign r κ) ∧
            ∀ N : Set Parameter,IsOpen N → q∈N → ∀ late : Parameter → Prop,(∀ᵐ p : Parameter,p∈N → late p) →
              ∃ p∈N,p∈Metric.ball q r ∧ p∈U ∧ early p ∧ late p ∧ Full B spray imm p := by
  obtain ⟨E,V,B,opened,slab,sm,norm,compare,spray,pick⟩ :=
    elected_regular_schur_history (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
      (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
      (seed := seed) (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist)
      (cb := cb) (db := db) (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields)
      (hh := hh) (chart := chart) (maximal := maximal) (K := K) (compact := compact) (within := within)
      imm rotations prices
  refine ⟨E,V,B,opened,slab,sm,norm,compare,spray,?_⟩
  intro early hEarly U openU origin
  let keep : Parameter → Prop := fun p => Full B spray imm p
  have first (test : Parameter → Prop) (htest : ∀ᵐ p : Parameter, test p) :
      ∃ p∈U, test p ∧ keep p := pick test htest U openU origin
  obtain ⟨q,inU,earlyQ,kept,persistent⟩ :=
    elect_persistent_material_point (volume : Measure Parameter)
      (keep := keep) (early := early) (U := U) first hEarly
  obtain ⟨r,κ,hr,hκ,floors⟩ :=
    OriginalRegularSignedGroupRotation.moving_signed_floor_atlas_both
      (f := f) (lo := lowerₚ) (hi := upperₚ)
      b «D» raw z m ρ sf θ d ds ε δ C code g
      (materialPulseInterval 4).2.1 radius₁ B spray imm q room hf hflag hsite
        (stressMarkRotationOfRegular b «D» raw z m ρ sf θ d ds ε δ C code (f := f) B imm q kept.1)
  refine ⟨q,inU,earlyQ,kept,r,κ,hr,hκ,floors,?_⟩
  exact choose_persistent_inter (volume : Measure Parameter)
    (keep := keep) (early := early) (U := U) (q := q)
    persistent (Metric.ball q r) Metric.isOpen_ball (Metric.mem_ball_self hr)

#print axioms PersistentMaterialPoint
#print axioms ae_persistent_material_point
#print axioms PersistentMaterialPoint.choose_inside
#print axioms elect_persistent_material_point
#print axioms elected_persistent_regular_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
