import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumWindow
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData

/-!
# Separation in the opened physical weak frame

The weak covectors on the right kernel are recovered from the elected
basis evaluations. We use the two actual weak rows of the fixed group,
including their values at the center of the opening.
-/

noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter
open scoped Classical ContDiff BigOperators Topology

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

private theorem contDiffAt_add_submodule_val {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) (u : X) (ψ : ℝ × ℝ → ↥S) (hψ : ContDiffAt ℝ ∞ ψ (0, 0)) :
    ContDiffAt ℝ ∞ (fun y => u + (ψ y : X)) (0, 0) :=
  (contDiffAt_const (c := u)).add (S.subtypeL.contDiff.contDiffAt.comp (0, 0) hψ)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite
  ordinarySpectrumSprayTorusChart ordinaryFormAddGroup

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

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

-- Reuse the canonical norm and keep the original tensor equivalence opaque.
-- The physical equalities below are supplied by the native reading lemmas.
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex intrinsicTerminalSchur

section Program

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

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation "Two" => (Fin 2 → ℝ)

/-- The actual weak component of the complete packet separates the whole
ordinary right space at this direction. -/
def MaterialKernelPatch.weakRightSeparated (P : OrdinaryPatch ord radius B μ) (b : Module.Basis (Fin n) ℝ Model)
    (p : Parameter) (x : ChartSpace)
    (hx : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (u : Cov) : Prop :=
  let s := (x,Prod.snd (P.rawRead (p,x)))
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  ∃ sur : Surjective (P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm),
    Injective (fun v : rightAt (Forms b P s) (P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm) u =>
      P.physicalWeakReading b p s hs imm sur u v)

/-- Independence of the two finite weak readings detects every vector
in the two-dimensional right space, in the physical normal frame. -/
theorem MaterialKernelPatch.weakRightSeparated_of_basis
    (P : OrdinaryPatch ord radius B μ) (b : Module.Basis (Fin n) ℝ Model) (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (sur : Surjective (P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm))
    (u : Cov) (r : Fin 2 → Cov)
    (rank : finrank ℝ (rightAt (Forms b P ((x,Prod.snd (P.rawRead (p,x))))) (P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm) u)=2)
    (right : ∀ i,r i∈rightAt (Forms b P ((x,Prod.snd (P.rawRead (p,x))))) (P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm) u)
    (ind : LinearIndependent ℝ (fun i => P.weakBasisValues b p x u (r i))) :
    P.weakRightSeparated b p x hx imm u := by
  classical
  let s := (x,Prod.snd (P.rawRead (p,x)))
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  let cmp := P.cubicCompression b p ((x,Prod.snd (P.rawRead (p,x)))) (P.within_support (materialRawDecode (n := n) p,x) hx) imm
  let K := rightAt (Forms b P s) cmp u
  let eval : K →ₗ[ℝ] (Fin (finrank ℝ P.domain) → ℝ) := LinearMap.pi fun h =>
    ((P.cubicOperator b s (finBasis ℝ P.domain h) u).toLinearMap).comp K.subtype
  let pair : Fin 2 → K := fun i => ⟨r i,right i⟩
  have unique : Injective eval := OrdinarySpectrumWindow.injective_of_two_independent_images eval pair rank ind
  refine ⟨sur,?_⟩
  intro v v' same
  have rawSame : weakReading (Forms b P s) cmp sur u v=weakReading (Forms b P s) cmp sur u v' := by
    apply LinearMap.ext
    intro a
    obtain ⟨b',rfl⟩ := (P.normalCoord s imm).surjective a
    exact DFunLike.congr_fun same b'
  let probe := weakBasisRead (finBasis ℝ P.domain) (cmp.comp (P.formEquiv b s hs).toLinearMap)
  apply unique
  exact (P.weakBasisValues_read b p x hx imm sur u v).symm.trans
    ((congrArg probe rawSame).trans (P.weakBasisValues_read b p x hx imm sur u v'))

/-- The two original indices of this group form an independent subfamily.
This remains true near the center of the same continued pencil. -/
theorem MaterialKernelPatch.RawSignedProgram.opened_weak_basis_germ
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (j : G)
    (ξ : ℝ×ℝ → Cov) (r : ℝ×ℝ → Fin 2 → Cov)
    (u₀ : ξ (0,0)=L.u j w) (r₀ : r (0,0)=L.right j w)
    (su : ContinuousAt ξ (0,0)) (sr : ∀ i,ContinuousAt (fun y => r y i) (0,0)) :
    ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),LinearIndependent ℝ
      (fun i : Fin 2 => P.weakBasisValues b w.1.1 w.1.2 (ξ y) (r y i)) := by
  let read := fun (y : ℝ×ℝ) (i : Fin 2) => P.weakBasisValues b w.1.1 w.1.2 (ξ y) (r y i)
  have reg : ContinuousAt read (0,0) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro h
    exact ((P.cubicOperator b (mark₀ w) (finBasis ℝ P.domain h)).continuous.continuousAt.comp su).clm_apply (sr i)
  have rows := (L.physical w hw).choose_spec
  have eq : read (0,0)=fun i : Fin 2 => L.weakValues w (j,i) := by
    funext i
    change P.weakBasisValues b w.1.1 w.1.2 (ξ (0,0)) (r (0,0) i)=_
    have read₀ := (rows.2.2.1 (j,i)).symm
    exact (congrArg₂ (P.weakBasisValues b w.1.1 w.1.2) u₀ (congrFun r₀ i)).trans read₀
  have picked : LinearIndependent ℝ (fun i : Fin 2 => L.weakValues w (j,i)) :=
    rows.2.1.comp (fun i : Fin 2 => (j,i)) (fun _ _ h => congrArg Prod.snd h)
  have independent : LinearIndependent ℝ (read (0,0)) := Eq.mpr
    (congrArg (fun v => LinearIndependent ℝ v) eq) picked
  exact reg.tendsto.eventually (isOpen_setOfPred_linearIndependent.mem_nhds independent)

/-- ContDiffAt version of `opened_weak_basis_germ` that avoids crossing
`ContinuousLinearMap.topologicalSpace` vs `PseudoMetricSpace` at callers. -/
theorem MaterialKernelPatch.RawSignedProgram.opened_weak_basis_germ_of_contDiffAt
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (j : G)
    (ψ : ℝ×ℝ → ↥Tang) (r : ℝ×ℝ → Fin 2 → Cov)
    (u₀ : L.u j w + (ψ (0,0) : Cov) = L.u j w) (r₀ : r (0,0) = L.right j w)
    (sψ : ContDiffAt ℝ ∞ ψ (0,0)) (sr : ∀ i, ContDiffAt ℝ ∞ (fun y => r y i) (0,0)) :
    ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ), LinearIndependent ℝ
      (fun i : Fin 2 => P.weakBasisValues b w.1.1 w.1.2 (L.u j w + (ψ y : Cov)) (r y i)) := by
  let ξ (y : ℝ×ℝ) : Cov := L.u j w + (ψ y : Cov)
  have sξ : ContDiffAt ℝ ∞ ξ (0,0) :=
    contDiffAt_add_submodule_val Tang (L.u j w) ψ sψ
  let read := fun (y : ℝ×ℝ) (i : Fin 2) => P.weakBasisValues b w.1.1 w.1.2 (ξ y) (r y i)
  have reg : ContinuousAt read (0,0) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro h
    have hcd : ContDiffAt ℝ ∞ (fun y => P.cubicOperator b (mark₀ w) (finBasis ℝ P.domain h) (ξ y) (r y i)) (0,0) :=
      ((P.cubicOperator b (mark₀ w) (finBasis ℝ P.domain h)).contDiff.contDiffAt.comp (0,0) sξ).clm_apply (sr i)
    exact hcd.continuousAt
  have rows := (L.physical w hw).choose_spec
  have eq : read (0,0) = fun i : Fin 2 => L.weakValues w (j,i) := by
    funext i
    change P.weakBasisValues b w.1.1 w.1.2 (ξ (0,0)) (r (0,0) i) = _
    have read₀ := (rows.2.2.1 (j,i)).symm
    exact (congrArg₂ (P.weakBasisValues b w.1.1 w.1.2) u₀ (congrFun r₀ i)).trans read₀
  have picked : LinearIndependent ℝ (fun i : Fin 2 => L.weakValues w (j,i)) :=
    rows.2.1.comp (fun i : Fin 2 => (j,i)) (fun _ _ h => congrArg Prod.snd h)
  have independent : LinearIndependent ℝ (read (0,0)) := Eq.mpr
    (congrArg (fun v => LinearIndependent ℝ v) eq) picked
  exact reg.tendsto.eventually (isOpen_setOfPred_linearIndependent.mem_nhds independent)

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.weakRightSeparated
#print axioms MaterialKernelPatch.weakRightSeparated_of_basis
#print axioms MaterialKernelPatch.RawSignedProgram.opened_weak_basis_germ
#print axioms MaterialKernelPatch.RawSignedProgram.opened_weak_basis_germ_of_contDiffAt

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
