import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Coefficients.NativeFullPacketSlowPrice

/-! The original full terminal shape and the smooth paid-plus-ambient packet
in the same material chart. The input is the fixed model tensor throughout
the chart. The actual pulse varies with the once chosen incoming history. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.PhysicalRegister Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

private theorem centeredRead_contDiffOn
    {E A V Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (U : Set E) (φ : E → A) (ψ : E → ℝ) (a a₀ : A) (σ τ : ℝ)
    (F : E × A × ℝ → V) (O : E → A → V) (J : V →L[ℝ] Z)
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set (A × ℝ))))
    (read : ∀ u v, F (u,v,τ * ψ u) = O u v) :
    ContDiffOn ℝ ∞ (fun u => J (O u (a + σ • (φ u - a₀)))) U := by
  have arg : ContDiffOn ℝ ∞ (fun u : E => (u,a + σ • (φ u - a₀),τ * ψ u)) U :=
    contDiffOn_id.prodMk ((contDiffOn_const.add (contDiffOn_const.smul
      (hφ.sub contDiffOn_const))).prodMk (contDiffOn_const.mul hψ))
  have good := hF.comp arg (fun _ h => ⟨h,mem_univ _⟩)
  refine (J.contDiff.comp_contDiffOn good).congr ?_
  intro u _
  exact congrArg J (read u (a + σ • (φ u - a₀))).symm

private theorem centeredPacketPoint {m : ℕ} {U X V Z : Type*}
    (p q : U) (v w : V) (a b : X)
    (L : U → CriticalEmbedding.E (m+1)) (D₀ : U → Z)
    (P : X → V → Fin (m+1) → ℝ) (R : X → V → Z)
    (baseEq : p = q) (stressEq : v = w) (phaseEq : a = b)
    (paid : ∀ i,L q i = P a w i) (residual : D₀ q = R a w) :
    (L p,D₀ p) = ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (P b v),R b v) := by
  subst p
  subst v
  subst b
  apply Prod.ext
  · exact PiLp.ext fun i => paid i
  · exact residual

private theorem centeredNamedRead {m h r N : ℕ} {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup V] [Module ℝ V]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (e : X → V) (J : X →L[ℝ] CriticalEmbedding.E h)
    (O : X →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N))
    (named : ∀ x,J x = (EuclideanSpace.equiv (Fin h) ℝ).symm
      (packetStratumRows names frame G R (e x)))
    (value : ∀ x,O x = ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G (e x)),(R (e x)).val)) :
    J = (completeObservationMap names W frame).comp O ∧ J.ker = O.ker := by
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change J x = completeObservationMap names W frame (O x)
    rw [named x,value x,completeObservationMap_on_packet]
  · apply Submodule.ext
    intro x
    have member : J x = 0 ↔ e x ∈ (packetStratumRows names frame G R).ker := by
      rw [named x]
      exact map_eq_zero_iff _ (EuclideanSpace.equiv (Fin h) ℝ).symm.injective
    change J x = 0 ↔ O x = 0
    rw [member,packetStratumRows_ker,value x,Prod.ext_iff]
    change G (e x) = 0 ∧ R (e x) = 0 ↔
      (EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G (e x)) = 0 ∧ (R (e x)).val = 0
    constructor
    · rintro ⟨hg,hr⟩
      rw [hg,hr,map_zero]
      exact ⟨rfl,rfl⟩
    · rintro ⟨hg,hr⟩
      exact ⟨(map_eq_zero_iff _ (EuclideanSpace.equiv (Fin (m+1)) ℝ).symm.injective).mp hg,
        Subtype.ext hr⟩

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
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw

local notation "Free" => (M×ℝ)
local notation "Host" => HeldChartMark Model (n/20)
local notation "Y" => StressCoordinateModel n
local notation "Paid" => EuclideanSpace ℝ (Fin («D».beforePulse+1))


variable (w : Fin 4 → M → ℝ) (hw : ∀ i x,|w i x|≤1)
  (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ) (c : M)

local notation "chart" => extChartAt IM c
local notation "decode" => frameRawDecode (n := n) q
local notation "packet" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
local notation "H" => nativeIntegerHeldChart (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
local notation "Res" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode
local notation "Rows" => (Fin («D».beforePulse+1) → ℝ)
local notation "sol" => nativeWindowSolution «D» raw z m ρ θ ds ε
local notation "Vel" => (Fin (n/20) → ℝ)
local notation "Val" => ((Y →L[ℝ] Paid)×(Y →L[ℝ] Amb))


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
variable {N₀ : ℕ} (data : Recipe M «D».beforePulse 4) (cols : InitialColumns M N₀ «D».beforePulse 4)
  (F₀ : M → CriticalEmbedding.E N₀) (st : State M N₀) (valid : cols.Valid (n := n) data F₀)
  (carry : Carries (n := n) F₀ st) (rp : Installation.FiniteInstallationFamily.Scale)

local notation "O₀" => originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
  data cols F₀ st valid carry rp
local notation "pulse" => incomingPulseMark data cols F₀ st valid carry rp
local notation "time" => fun x => physicalPulseCoordinate width (pulse x)
local notation "Obs" => (Paid×Amb)
local notation "angles" s:arg y:arg => physicalTorusPhase Φ s y

section PairMap
variable {X L P₀ W₀ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]

/-- Read both physical components on the same fixed tensor coordinates. -/
def joinPacketOperators (e : L →L[ℝ] X) :
    ((X →L[ℝ] P₀)×(X →L[ℝ] W₀)) →L[ℝ] L →L[ℝ] (P₀×W₀) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (v.1.prod v.2).comp e
      map_add' := by intro a b; ext q <;> rfl
      map_smul' := by intro t v; ext q <;> rfl }

end PairMap

variable (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "E₀" => chartMaterialStressFrame j b c

/-- A principal lift is used at the anchor only. Near it the angle is
the actual material increment and the original incoming pulse is free. -/
def centeredShapeObservation (s : ℝ) (anchor : M) (u : Model) : Fibre →L[ℝ] Obs :=
  let φ := Φ ∘ (extChartAt IM c).symm
  let a := centeredMaterialAngle Φ s anchor
  (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap) (O₀ u (a+s⁻¹ • (φ u-Φ anchor)))

local notation "observed" => centeredShapeObservation b «D» raw z m ρ sf θ d ds ε δ C code
  radius B spray q c data cols F₀ st valid carry rp j

/-- The packet is smooth on the original material chart despite the
choice of a principal lift at the anchor. All dependence on the height
map in this assertion occurs through the actual measured pulse. -/
theorem centeredShapeObservation_smooth (s : ℝ) (anchor : M)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) : ContDiffOn ℝ ∞ (observed s anchor) (extChartAt IM c).target := by
  let ψ := data.pulsePhase ∘ (extChartAt IM c).symm
  let φ := Φ ∘ (extChartAt IM c).symm
  let free : Host → Val := freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
    data.weight valid.weight_abs radius B spray q c
  have material : ContDiffOn ℝ ∞ φ (extChartAt IM c).target :=
    ((masterSlowMap_smooth axis raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have phase : ContDiffOn ℝ ∞ ψ (extChartAt IM c).target :=
    (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have smooth : ContDiffOn ℝ ∞ free ((extChartAt IM c).target ×ˢ (univ : Set (Vel × ℝ))) :=
    freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
      radius B spray q c hw hf hd hflag hsite hs
  have read (u : Model) (a : Vel) : free (u,a,(rp:ℝ)⁻¹ * ψ u) = O₀ u a :=
    freeMaterialPacket_on_history b «D» raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
      radius B spray q c data cols F₀ st valid carry rp rfl u a
  exact centeredRead_contDiffOn (E := Model) (A := Vel) (V := Val) (Z := Fibre →L[ℝ] Obs)
    (extChartAt IM c).target φ ψ (centeredMaterialAngle Φ s anchor) (Φ anchor) s⁻¹ (rp:ℝ)⁻¹ free O₀
    (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap)
    material phase smooth read

/-- The unrestricted ambient expression is on the true normal image at
every point, and its input is the same tensor read by the terminal chart. -/
theorem centeredShapeObservation_original (s : ℝ) (anchor y : M)
    (hy : y∈(extChartAt IM c).source) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (T : Fibre) :
    let present := (originalChartTensorEquiv j hy).symm T
    let mark : PaidMark n M lo₄ hi₄ := (y,angles s y,pulse y)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let col := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode time
    let R := originalFourierResidual «D» raw z sf ds y (fun l => (col l y).toLinearMap) (angles s y)
    observed s anchor (chart y) T = ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm (G present),(R present).val) := by
  intro present mark G col R
  let angleAt (x : M) := centeredMaterialAngle Φ s anchor+s⁻¹ • (Φ x-Φ anchor)
  let a := angleAt y
  let Q := (E₀).symm T
  have agree : present=originalStressFrame b c y hy Q := chartMaterialStressFrame_inverse j b hy T
  have sameAngle : (fun i => (a i : Real.Angle))=angles s y :=
    centeredMaterialAngle_reduces Φ s anchor y
  have paid (i : Fin («D».beforePulse+1)) :=
    nativeIntegerHeldChart_original (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b c «D» raw z m ρ θ d ds δ C ε hf hs y hy a (pulse y) Q i
  have res := rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode
    time b c hf y hy a 0 Q
  have materialPoint : (extChartAt IM c).symm (chart y)=y := (extChartAt IM c).left_inv hy
  exact centeredPacketPoint (m := «D».beforePulse) (U := M) (X := Angles) (V := Old y) (Z := Amb)
    ((extChartAt IM c).symm (chart y)) y present (originalStressFrame b c y hy Q)
    (fun i => (a i : Real.Angle)) (angles s y)
    (fun x => H (chart y,angleAt x,(pulse x).val) Q)
    (fun x => Res time b c (chart y,angleAt x,0) Q)
    (fun α t => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
      ((y,α,pulse y) : PaidMark n M lo₄ hi₄) t)
    (fun α t => (originalFourierResidual «D» raw z sf ds y
      (fun l => (col l y).toLinearMap) α t).val)
    materialPoint agree sameAngle paid res

/-- At each mark, all named terminal components are obtained by one
actual normal projection of the smooth ambient observation. -/
theorem centeredShapeObservation_named (s : ℝ) (anchor y : M)
    (hy : y∈(extChartAt IM c).source) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm y) :
    let mark : PaidMark n M lo₄ hi₄ := (y,angles s y,pulse y)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let col := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode time
    let R := originalFourierResidual «D» raw z sf ds y (fun l => (col l y).toLinearMap) (angles s y)
    let V := chartNamedShape j hy (packetStratumRows names frame G R)
    V=(completeObservationMap names (Nrm y) frame).comp (observed s anchor (chart y)) ∧
      V.ker=(observed s anchor (chart y)).ker := by
  intro mark G col R V
  exact centeredNamedRead (N := 2*n-1) (X := Fibre) (V := Old y) names (Nrm y) frame G R
    (fun T => (originalChartTensorEquiv j hy).symm T) V (observed s anchor (chart y))
    (fun _ => rfl)
    (centeredShapeObservation_original b «D» raw z m ρ sf θ d ds ε δ C code
      radius B spray q c data cols F₀ st valid carry rp j s anchor y hy hf hs)

#print axioms centeredRead_contDiffOn
#print axioms centeredPacketPoint
#print axioms centeredNamedRead
#print axioms centeredShapeObservation_smooth
#print axioms centeredShapeObservation_original
#print axioms centeredShapeObservation_named

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
