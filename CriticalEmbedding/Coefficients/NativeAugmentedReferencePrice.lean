import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection
import CriticalEmbedding.Coefficients.NativeKernelJetWindows
import Mathlib.Analysis.Normed.Operator.Prod
import CriticalEmbedding.Coefficients.NativeNormalCoefficientVariation
import CriticalEmbedding.Coefficients.NativeTransportedTranspose
import CriticalEmbedding.Coefficients.NativeSmallPathOpen

/-! A global uniform price for the complete original transpose.
Adding the tangent projection of the reference immersion to the
ambient output gives a surjection between fixed spaces at every
original mark. On a physical weak reader the added part vanishes. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000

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
open Installation.FiniteInstallationFamily
open scoped AtlasParameterInstances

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
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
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
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "ProbeSpace" => (Probe «D».atlas → ℝ)
local notation "Rows" => (Fin («D».beforePulse+1) → ℝ)
local notation "Marks" => PaidMark n M lo₄ hi₄
local notation "Slow" => M×Icc lo₄ hi₄
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo₄) (hi := hi₄) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "sol" => nativeWindowSolution «D» raw z m ρ θ ds ε

def heldInProbes (k : Marks) : ProbeSpace →L[ℝ] Rows :=
  (Hold k).comp (ProbeRetraction.original «D» k.1)

include b in
theorem heldInProbes_continuous (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) :
    Continuous (heldInProbes (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      («D» := «D») (code := code) raw z m ρ θ d ds ε δ C) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin («D».beforePulse+1) => ℝ)).toContinuousLinearMap
  let h (c : M) : HeldChartMark Model (n/20) → StressCoordinateModel n →L[ℝ]
      EuclideanSpace ℝ (Fin («D».beforePulse+1)) :=
    nativeIntegerHeldChart (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
  let chart (c : M) (y : HeldChartMark Model (n/20)) : ProbeSpace →L[ℝ] Rows :=
    e.comp ((h c y).comp (displayed b «D» c y.1))
  apply ProbeRetraction.continuous_of_chart (I := IM) _ chart
  · intro c a p
    let v : HeldChartMark Model (n/20) := (extChartAt IM c c,a,p.val)
    have inside := (extChartAt IM c).map_source (mem_extChartAt_source (I := IM) c)
    have om : IsOpen ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) :=
      (isOpen_extChartAt_target (I := IM) c).prod isOpen_univ
    have hm : ContDiffAt ℝ ∞ (h c) v :=
      (nativeIntegerHeldChart_smooth (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε hf hd hs).contDiffAt
        (om.mem_nhds (show v∈(extChartAt IM c).target ×ˢ univ from ⟨inside,mem_univ _⟩))
    have read : ContDiffAt ℝ ∞ (fun t : HeldChartMark Model (n/20) => displayed b «D» c t.1) v :=
      ContDiffAt.fun_comp (g := displayed b «D» c) (f := fun t : HeldChartMark Model (n/20) => t.1)
        v (displayed_smoothAt b «D» c v.1 inside) contDiffAt_fst
    have out : ContDiffAt ℝ ∞ (fun _ : HeldChartMark Model (n/20) => e) v := contDiffAt_const
    exact (out.clm_comp (hm.clm_comp read)).continuousAt
  · intro c x hx a p
    apply ContinuousLinearMap.ext
    intro v
    funext i
    let Q := displayed b «D» c (extChartAt IM c x) v
    have eq := nativeIntegerHeldChart_original (I := IM) (M := M) (n := n) (pos := pos)
      (Nmin := Nmin) («D» := «D») (code := code) (lo := lo₄) (hi := hi₄)
      b c raw z m ρ θ d ds δ C ε hf hs x hx a p Q i
    have basisEq : originalStressFrame (I := IM) b c x hx Q = ProbeRetraction.original «D» x v :=
      displayed_original b «D» c x hx v
    rw [basisEq] at eq
    exact eq

/-- The elected material family at every free pulse, before evaluating
a pulse phase or a terminal angle. -/
def rotatedReferenceField {f : M → Amb}
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (q : Fin (Module.finrank ℝ Raw) → ℝ) (p : Slow) (i : OldLine n) : EnergyColumnSpace Amb :=
  let ξ : Raw := frameRawDecode (n := n) q
  let col : FourEnergy →L[ℝ] Amb :=
    frameSpray (n := n) (M := M) (f := f) (lo := lo₄) (hi := hi₄)
      radius B ξ p ((SliceCoordinates.sprayLabel n).symm i)
  (SliceCoordinates.columnCoordinates (V := Amb)) col

variable (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

local notation "decode" => frameRawDecode (n := n) q
local notation "mat" => frameSpray (f := f) (lo := lo₄) (hi := hi₄) radius B decode

local notation "field" => rotatedReferenceField (f := f) radius B q
local notation "weak" => slowResidual «D» raw z sf ds (f := f) field
local notation "HP" => heldInProbes (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  («D» := «D») (code := code) raw z m ρ θ d ds ε δ C
local notation "WP" => shadow «D» f weak

include spray in
theorem rotatedReferenceField_continuous : Continuous field := by
  have hc : Continuous (physicalPulseCoordinate width) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div_const _
  let back (p : Slow) := (p.1,physicalPulseCoordinate width p.2)
  have hback : Continuous back := continuous_fst.prodMk (hc.comp continuous_snd)
  have hΩ := spray.choose_spec.1.continuous.comp ((continuous_const (y := decode)).prodMk hback)
  apply continuous_pi
  intro i
  have one := (SliceCoordinates.columnCoordinates (V:=Amb)).continuous.comp ((continuous_apply ((ℓ).symm i)).comp hΩ)
  apply one.congr
  intro p
  have move : SliceCoordinates.sprayPulse lo₄ hi₄ (le_of_lt width) (physicalPulseCoordinate width p.2)=p.2 :=
    sprayPulse_physicalPulseCoordinate width p.2
  exact congrArg (fun t : Icc lo₄ hi₄ =>
    SliceCoordinates.columnCoordinates (mat (p.1,t) ((ℓ).symm i))) move

local notation "Aug" => (ProbeSpace×Amb →L[ℝ] Rows×Amb)

/-- The extra independent input accounts for precisely the reference
tangent summand. The first input is the same collection of true stress
probes used in the original rank election. -/
def augmentedReferenceMap (k : Marks) : Aug :=
  let P := (Nrm k.1).starProjection
  let base := ContinuousLinearMap.fst ℝ ProbeSpace Amb
  let extra := ContinuousLinearMap.snd ℝ ProbeSpace Amb
  ((HP k).comp base).prod (((WP k).comp base)+((ContinuousLinearMap.id ℝ Amb-P).comp extra))

local notation "AugRead" => augmentedReferenceMap (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C radius B q

include b spray in
theorem augmentedReferenceMap_continuous (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) : Continuous AugRead := by
  have hp := heldInProbes_continuous b «D» raw z m ρ θ d ds ε δ C code hf hd hs
  have comp := rotatedReferenceField_continuous «D» raw z m ρ sf θ d ds ε δ C code radius B spray q
  have hw := slowResidual_shadow_continuous b «D» raw z sf ds field comp href imm hf hflag hsite
  have hn := (smooth_immersion_normal_projection (I := IM) f href imm).continuous.comp (continuous_fst (β := Angles×Icc lo₄ hi₄))
  have left := hp.clm_comp (continuous_const (y := ContinuousLinearMap.fst ℝ ProbeSpace Amb))
  have right := (hw.clm_comp (continuous_const (y := ContinuousLinearMap.fst ℝ ProbeSpace Amb))).add
    (((continuous_const (y := ContinuousLinearMap.id ℝ Amb)).sub hn).clm_comp
      (continuous_const (y := ContinuousLinearMap.snd ℝ ProbeSpace Amb)))
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := ProbeSpace×Amb) (F := Rows) (G := Amb) ℝ).continuous.comp
    (left.prodMk right)

variable (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
  (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B imm q)
  (weight : Fin 4 → M → ℝ) (rad : ℝ)
  (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)

include rot geom in
theorem augmentedReferenceMap_onto (k : Marks) : Surjective (AugRead k) := by
  rintro ⟨a,y⟩
  let N := Nrm k.1
  have held : ExactHeldMap n (Hold k).toLinearMap := ((geom.choose_spec.2.2.1 k).1).1
  obtain ⟨Q₀,h₀⟩ := held.1 a
  have onto : Surjective ((weak k).comp (Hold k).ker.subtypeL) := (rot.2.1 k).2
  obtain ⟨w,hw⟩ := onto (N.orthogonalProjectionOnto y-weak k Q₀)
  let Q := Q₀+w.val
  have paid : Hold k Q=a := by rw [show Q=Q₀+w.val from rfl,map_add,w.property,add_zero]; exact h₀
  have res : weak k Q=N.orthogonalProjectionOnto y := by
    change weak k w.val=N.orthogonalProjectionOnto y-weak k Q₀ at hw
    change weak k (Q₀+w.val)=_
    rw [map_add,hw]
    abel
  refine ⟨(originalProbes «D».atlas k.1 Q,y),?_⟩
  apply Prod.ext
  · change Hold k (ProbeRetraction.original «D» k.1 (originalProbes «D».atlas k.1 Q))=a
    rw [original_left,paid]
  · change WP k (originalProbes «D».atlas k.1 Q)+(y-N.starProjection y)=y
    rw [shadow_probes,res]
    change N.starProjection y+(y-N.starProjection y)=y
    abel

include spray imm rot geom in
/-- One constant for the entire original material manifold, torus and
closed pulse interval. It bounds all paid and all weak covectors through
their actual combined value on the original stress probes. -/
theorem augmentedReference_price (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) :
    ∃ C₀ : ℝ,0<C₀ ∧ ∀ k : Marks,∀ (T : Rows×Amb →L[ℝ] ℝ),‖T‖ ≤ C₀*‖T.comp (AugRead k)‖ := by
  let op (p : Unit×Marks) := AugRead p.2
  have cont : Continuous op := (augmentedReferenceMap_continuous b «D» raw z m ρ sf θ d ds ε δ C code
    radius B spray q href imm hf hd hflag hsite hs).comp continuous_snd
  have epi (k : Marks) : Surjective (op ((),k)) := augmentedReferenceMap_onto
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g)
    (radius:=radius) (B:=B) (q:=q) (imm:=imm) (rot:=rot) (weight:=weight) (rad:=rad) (geom:=geom) k
  obtain ⟨L,pos,hL⟩ := Stress.exists_uniform_preimage_bound_of_compact_marks op () (fun _ => cont.continuousAt) epi
  have atBase := mem_of_mem_nhds hL
  refine ⟨L,pos,?_⟩
  intro k T
  apply T.opNorm_le_bound (mul_nonneg pos.le (norm_nonneg _))
  intro t
  obtain ⟨v,hv,hn⟩ := atBase k t
  calc ‖T t‖ = ‖(T.comp (AugRead k)) v‖ := congrArg (fun z => ‖T z‖) hv.symm
       _ ≤ ‖T.comp (AugRead k)‖*‖v‖ := (T.comp (AugRead k)).le_opNorm v
       _ ≤ _ := (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring)

private theorem referenceColumnCoordinates {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (T : FourEnergy →L[ℝ] V) :
    energyColumnOperator (SliceCoordinates.columnCoordinates T) = T := by
  apply ContinuousLinearMap.ext
  intro t
  exact LinearMap.congr_fun (energyColumnEquiv.symm_apply_apply T.toLinearMap) t

local notation:max "sliceAt₄" p:arg => SliceCoordinates.electedSliceColumn
  (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo₄) (hi := hi₄)
  («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
  (le_of_lt width) radius B spray decode (fun y => physicalPulseCoordinate width (p y))

private theorem physicalFreeColumns (p : M → Icc lo₄ hi₄) (x : M) (i : OldLine n) :
    (Nrm x).orthogonalProjectionOnto.comp (energyColumnOperator (field (x,p x) i)) =
      sliceAt₄ p i x := by
  have time : SliceCoordinates.sprayPulse lo₄ hi₄ (le_of_lt width)
      (physicalPulseCoordinate width (p x)) = p x := sprayPulse_physicalPulseCoordinate width (p x)
  let A := mat (x,p x) ((ℓ).symm i)
  have agrees (t : FourEnergy) : A t = (sliceAt₄ p i x t : Amb) := by
    dsimp only [A]
    rw [← time]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  change (Nrm x).orthogonalProjectionOnto
    (energyColumnOperator (SliceCoordinates.columnCoordinates A) v) = _
  rw [referenceColumnCoordinates,agrees]
  exact (Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self (sliceAt₄ p i x v)

/-- The raw-and-spray residual used in the compact price is exactly
the residual on every original stress at a later, varying physical
pulse. No derivative of the pulse occurs in this identification. -/
theorem referenceResidual_on_pulse (p : M → Icc lo₄ hi₄) (x : M) (angle : Angles) :
    weak (x,angle,p x)=(originalFourierResidual (I := IM) «D» raw z sf ds x (fun i => (sliceAt₄ p i x).toLinearMap)
      angle).toContinuousLinearMap := by
  have same := physicalFreeColumns «D» raw z m ρ sf θ d ds ε δ C code radius B spray q p x
  change (originalFourierResidual (I := IM) «D» raw z sf ds x
    (fun i => ((Nrm x).orthogonalProjectionOnto.comp (energyColumnOperator (field (x,p x) i))).toLinearMap)
    angle).toContinuousLinearMap=_
  simp only [same]

/-- The same Euclidean paid read, defined here before the later transpose estimates. -/
abbrev referencePaidReader {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (e : Fin h → ℝ) : EuclideanSpace ℝ (Fin (m₀+1)) →L[ℝ] ℝ :=
  (paidNormalCovector names e).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m₀+1) => ℝ)).toContinuousLinearMap

abbrev referenceWeakReader (x : M) {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) : Amb →L[ℝ] ℝ :=
  (weakNormalCovector names basis e).toContinuousLinearMap.comp (Nrm x).orthogonalProjectionOnto

theorem referenceWeakReader_on_normal (x : M) {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (v : Nrm x) :
    referenceWeakReader (f := f) x names basis e (v:Amb) = weakNormalCovector names basis e v := by
  change weakNormalCovector names basis e ((Nrm x).orthogonalProjectionOnto v)=_
  rw [(Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self v]

include imm rot geom in
/-- The two physical covector norms are bounded simultaneously, for
every later pulse map, every mark and every pointwise orthonormal frame.
The norm on the right only uses the actual finite probes of the
original polar row on the reference manifold. -/
theorem physical_reference_reader_price (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ (p : M → Icc lo₄ hi₄) (x : M) (a : Angles)
      (r h : ℕ) (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
      (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (L : Old x →L[ℝ] ℝ),
      let k : Marks := (x,a,p x)
      let R := originalFourierResidual (I := IM) «D» raw z sf ds x (fun i => (sliceAt₄ p i x).toLinearMap) a
      (∀ Q,∑ j,e j*NativeStress.packetStratumRows names basis (Hold k).toLinearMap R Q j=L Q) →
        max ‖referencePaidReader names e‖ ‖referenceWeakReader (f := f) x names basis e‖ ≤
          L₀*‖L.comp (ProbeRetraction.original «D» x)‖ := by
  obtain ⟨L₀,pos,estimate⟩ := augmentedReference_price
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g)
    (radius:=radius) (B:=B) (q:=q) (imm:=imm) (rot:=rot) (weight:=weight) (rad:=rad) (geom:=geom) (spray:=spray)
    href hf hd hflag hsite hs
  refine ⟨L₀,pos,?_⟩
  intro p x a r h names basis e L k R read
  let J := (paidNormalCovector names e).toContinuousLinearMap
  let T := referenceWeakReader (f := f) x names basis e
  let pair : Rows×Amb →L[ℝ] ℝ := J.comp (ContinuousLinearMap.fst ℝ _ _)+T.comp (ContinuousLinearMap.snd ℝ _ _)
  let pullL := L.comp (ProbeRetraction.original «D» x)
  have same := referenceResidual_on_pulse «D» raw z m ρ sf θ d ds ε δ C code radius B spray q p x a
  have evaluation (v : ProbeSpace×Amb) : pair (AugRead k v)=pullL v.1 := by
    let Q := ProbeRetraction.original «D» x v.1
    change J (Hold k Q) + T ((weak k Q : Amb) + (v.2-(Nrm x).starProjection v.2))=L Q
    have zero : T (v.2-(Nrm x).starProjection v.2)=0 := by
      change weakNormalCovector names basis e ((Nrm x).orthogonalProjectionOnto (v.2-(Nrm x).starProjection v.2))=0
      have proj : (Nrm x).orthogonalProjectionOnto (v.2-(Nrm x).starProjection v.2) = 0 := by
        rw [map_sub]
        change (Nrm x).orthogonalProjectionOnto v.2 -
          (Nrm x).orthogonalProjectionOnto (((Nrm x).orthogonalProjectionOnto v.2 : Nrm x) : Amb) = 0
        rw [(Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self _,sub_self]
      rw [proj,map_zero]
    rw [map_add,zero,add_zero]
    change J (Hold k Q)+referenceWeakReader (f := f) x names basis e (weak k Q : Amb)=_
    have valEq : weak k Q = R Q := DFunLike.congr_fun same Q
    rw [referenceWeakReader_on_normal,valEq]
    exact (completeNormalCoefficient_split names basis (Hold k).toLinearMap R e Q).symm.trans (read Q)
  have cap : ‖pair.comp (AugRead k)‖≤‖pullL‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖pair (AugRead k v)‖≤_
    rw [evaluation]
    exact (pullL.le_opNorm v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
  have cover : ‖pair‖≤L₀*‖pullL‖ := (estimate k pair).trans (mul_le_mul_of_nonneg_left cap pos.le)
  have hJ : ‖J‖≤‖pair‖ := by
    apply J.opNorm_le_bound (norm_nonneg _)
    intro v
    simpa [pair,Prod.norm_def] using pair.le_opNorm (v,(0:Amb))
  have hT : ‖T‖≤‖pair‖ := by
    apply T.opNorm_le_bound (norm_nonneg _)
    intro v
    simpa [pair,Prod.norm_def] using pair.le_opNorm ((0:Rows),v)
  let toPi := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin («D».beforePulse+1) => ℝ)).toContinuousLinearMap
  have coord : ‖toPi‖≤1 := by
    apply toPi.opNorm_le_bound zero_le_one
    intro y
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr (fun i => PiLp.norm_apply_le y i)
  have euclid : ‖referencePaidReader names e‖≤‖J‖ :=
    (J.opNorm_comp_le toPi).trans ((mul_le_mul_of_nonneg_left coord (norm_nonneg J)).trans_eq (mul_one _))
  exact (max_le (euclid.trans hJ) hT).trans cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
