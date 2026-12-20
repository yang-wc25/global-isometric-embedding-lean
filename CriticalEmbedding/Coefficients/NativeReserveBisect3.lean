import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData
import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology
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

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section CLMWitness
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

variable {Mod E₀ V K I : Type*}
  [NormedAddCommGroup Mod] [NormedSpace ℝ Mod] [FiniteDimensional ℝ Mod]
  [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V] [Module ℝ V] [Fintype I] [DecidableEq I]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ (Mod →L[ℝ] ℝ)))

private local instance clmReserveFormsGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

structure CLMReserveWitness
    (C : W →ₗ[ℝ] E₀) (cot : (Mod →L[ℝ] ℝ) ≃ₗ[ℝ] V) (nat : C.ker → K)
    (polar : V → V → K → ℝ) (squareRead : V → K → ℝ)
    (plane : Submodule ℝ (Mod →L[ℝ] ℝ)) (p : (Mod →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (u : Mod →L[ℝ] ℝ) (τ : C.ker) (sign : ℝ) (r₀ : Fin 2 → Mod →L[ℝ] ℝ)
    (selected : Fin 96 → C.ker)
    (tables : (Mod →L[ℝ] ℝ) → (Fin 2 → Mod →L[ℝ] ℝ) →
      (Fin 2 → CubicKernelCoordinates (Module.Dual ℝ C.ker)) →
      ((Fin 2 → ℝ) →ₗ[ℝ] Matrix I (Fin 2) ℝ) × ((Fin 2 → ℝ) →ₗ[ℝ] Matrix I (Fin 2) ℝ))
    (test : ↥(plane ⊓ p.ker : Submodule ℝ (Mod →L[ℝ] ℝ)) → Prop → Prop) where
  ψ : ℝ × ℝ → ↥(plane ⊓ p.ker : Submodule ℝ (Mod →L[ℝ] ℝ))
  r : ℝ × ℝ → Fin 2 → Mod →L[ℝ] ℝ
  l : ℝ × ℝ → Fin 2 → CubicKernelCoordinates (Module.Dual ℝ C.ker)
  d₂ : Fin 2 → ℝ
  hd₂ : d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1
  center : ∀ t, u + (ψ (0, t) : Mod →L[ℝ] ℝ) = u ∧ r (0, t) = r₀
  a₀ : Fin 96 → ℝ
  c₀ : Fin 96 → ℝ
  c₁ : Fin 96 → ℝ
  gainRadius : ℝ
  gain : ℝ
  ind : LinearIndependent ℝ ![a₀, c₀]
  hgr : 0 < gainRadius
  hg : 0 < gain
  low : ∀ t : ℝ, |t| ≤ gainRadius → ∀ v : Fin 2 → ℝ, ‖v‖ = 1 →
    gain ≤ ‖∑ i, v i • ![a₀, c₀ + t • c₁] i‖
  hl : ∀ t : ℝ,
    let ref := fun i => originalOpeningRiesz W C (selected i)
    l (0, t) = ![∑ i, a₀ i • ref i, ∑ i, (c₀ + t • c₁) i • ref i]
  hball : ∀ y ∈ Metric.ball ((0, 0) : ℝ × ℝ) gainRadius,
    ContDiffAt ℝ ∞ ψ y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
      (∀ i, cot (r y i) ∈ (rightAt W C (u + (ψ y : Mod →L[ℝ] ℝ))).map cot.toLinearMap) ∧
      ∀ i η, polar (cot (u + (ψ y : Mod →L[ℝ] ℝ))) η (nat ((originalOpeningRiesz W C).symm (l y i))) = 0
  hres : ∀ α : ℝ, 0 < α →
    OriginalOpeningReserve
      (fun y => (tables (u + (ψ y : Mod →L[ℝ] ℝ)) (r y) (l y)).1)
      (fun y => (tables (u + (ψ y : Mod →L[ℝ] ℝ)) (r y) (l y)).2)
      ![Pi.single 0 (1 : ℝ), d₂]
      (fun y => test (ψ y)
        (u + (ψ y : Mod →L[ℝ] ℝ) ∈ plane ∧ p (u + (ψ y : Mod →L[ℝ] ℝ)) = 1 ∧
          0 < sign * squareRead (cot (u + (ψ y : Mod →L[ℝ] ℝ))) (nat τ) ∧
          finrank ℝ ((rightAt W C (u + (ψ y : Mod →L[ℝ] ℝ))).map cot.toLinearMap) = 2 ∧
          (∀ i, cot (r y i) ∈ (rightAt W C (u + (ψ y : Mod →L[ℝ] ℝ))).map cot.toLinearMap) ∧
          (∀ η, η ∈ (rightAt W C (u + (ψ y : Mod →L[ℝ] ℝ))).map cot.toLinearMap ↔
            ∀ Q : K, polar (cot (u + (ψ y : Mod →L[ℝ] ℝ))) η Q = 0) ∧
          (∀ i η, polar (cot (u + (ψ y : Mod →L[ℝ] ℝ))) η (nat ((originalOpeningRiesz W C).symm (l y i))) = 0) ∧
          Surjective (intrinsicTerminalSchur W (plane ⊓ p.ker : Submodule ℝ (Mod →L[ℝ] ℝ)) C (u + (ψ y : Mod →L[ℝ] ℝ)))))
      (min α gainRadius)

end CLMWitness

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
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

set_option quotPrecheck false

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
open scoped Manifold
local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.openedReadTables originalOpeningRiesz
  cubicKernelCoordinatesEquiv OriginalOpeningReserve
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray materialCubicForm

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program
set_option maxHeartbeats 250000

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)

theorem bisect3_clm_witness
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (test : ↥Tang → Prop → Prop)
    (hW : ∀ (u : Cov) (r₀ : Fin 2 → Cov) (l₀ : Fin 96 → CubicKernelCoordinates (C₀).ker)
      (k : M × ℝ) (K : Submodule ℝ (Old k.1))
      (τ' : (C_at w hx).ker)
      (nat : (C_at w hx).ker ≃ₗ[ℝ] ↥K)
      (cot : Cov ≃ₗ[ℝ] (TangentSpace IM k.1 →L[ℝ] ℝ))
      (tab : Cov → (Fin 2 → Cov) → (Fin 2 → CubicKernelCoordinates (Module.Dual ℝ (C_at w hx).ker)) →
        ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ) × ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ)),
      CLMReserveWitness (I := Fin n) (Mod := Model) (E₀ := Fin (n - 1) → ℝ)
        (V := TangentSpace IM k.1 →L[ℝ] ℝ) (K := ↥K)
        (W_at w) (C_at w hx) cot nat
        (fun v₁ v₂ t => packetPolarRow (n := n) (M := M) k.1 v₁ v₂ t.val)
        (fun v₁ t => originalSquare (I := IM) k.1 v₁ t.val)
        plane pivot.read u τ' sign r₀
        (fun i => P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
          ((cubicKernelCoordinatesEquiv (C₀).ker).symm (l₀ i)))
        tab test) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  rcases hW (L.u j w) (L.right j w) (L.left j w)
    (sprayMark ord (μ w.1.2))
    (chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B
      (materialRawDecode (n := n) w.1.1) (sprayMark ord (μ w.1.2)))
    (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
    (P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm)
    (P.cotangentReindex (MarkAt w.1.1 w.1.2) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx))
    (P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)) with
    ⟨ψ, r, l, d₂, hd₂, center, a₀, c₀, c₁, gainRadius, gain, ind, hgr, hg, low, hl, hball, hres⟩
  exact ⟨ψ, r, l, d₂, hd₂, center, a₀, c₀, c₁, gainRadius, gain, ind, hgr, hg, low, ⟨hl, hball⟩, hres⟩

end Program
end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
