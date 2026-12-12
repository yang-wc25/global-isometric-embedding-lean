import CriticalEmbedding.Coefficients.NativePhysicalGaussianPhase
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates
import CriticalEmbedding.Coefficients.NativePaidCubicMinors
import CriticalEmbedding.SignedPencils.P04.SecondMaterialCubicElection

/-! The four independent structured target matrices for the angular derivative
of the actual complete packet, jointly with its material first values. -/

noncomputable section
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section StructuredEntries
open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

private theorem structured_of_cubic_entries {P V I G : Type*} [Fintype I] [Fintype G]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (bare : P → CubicGroupObservation V G) (shift : G × Fin 2 → Fin 2 → CubicRankMatrix)
    (X : G → Fin 2 → Matrix I (Fin 96) ℝ) (F : P → G → Fin 2 → Matrix I (Fin 96) ℝ)
    (q : P) (sm : ContDiff ℝ ∞ bare)
    (der : HasFDerivAt bare (fderiv ℝ bare q) q) (onto : Surjective (fderiv ℝ bare q))
    (entry : ∀ p i ν σ c a,(((0:V),shift)+bare p).2 (i,σ) ν c a = ((X i ν).transpose * F p i σ) c a) :
    let observe (p : P) := ((bare p).1,fun i : G =>
      physicalCubicTarget (columnsOfRealImag (X i 0) (X i 1)) (columnsOfRealImag (F p i 0) (F p i 1)))
    ContDiff ℝ ∞ observe ∧ Surjective (fderiv ℝ observe q) := by
  intro observe
  let full (p : P) : CubicGroupObservation V G := ((0:V),shift)+bare p
  have ident : observe=(cubicValueAndStructured V G) ∘ full := by
    funext p
    refine Prod.ext ?_ ?_
    · change (bare p).1=0+(bare p).1
      exact (zero_add _).symm
    · funext i
      symm
      change cubicStructuredReading (fun ν σ => (full p).2 (i,σ) ν) =
        physicalCubicTarget (columnsOfRealImag (X i 0) (X i 1)) (columnsOfRealImag (F p i 0) (F p i 1))
      apply cubicStructuredReading_physical
      have tab : (fun ν σ => (full p).2 (i,σ) ν) =
          ![![(X i 0).transpose*F p i 0,(X i 0).transpose*F p i 1],
            ![(X i 1).transpose*F p i 0,(X i 1).transpose*F p i 1]] := by
        funext ν σ
        fin_cases ν <;> fin_cases σ
        · exact Matrix.ext (entry p i 0 0)
        · exact Matrix.ext (entry p i 0 1)
        · exact Matrix.ext (entry p i 1 0)
        · exact Matrix.ext (entry p i 1 1)
      rw [tab,contractionReadings_physical]
  have sf : ContDiff ℝ ∞ full := contDiff_const.add sm
  have df : HasFDerivAt full (fderiv ℝ bare q) q :=
    der.const_add ((0:V),shift)
  rw [ident]
  refine ⟨(cubicValueAndStructured V G).contDiff.comp sf,cubicValueAndStructured_fderiv full q df.differentiableAt ?_⟩
  rw [df.fderiv]
  exact onto

end StructuredEntries

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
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
open AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Endpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := IM) f
open scoped Manifold

local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
open SignedPencils.P04 CriticalEmbedding.ThirdBatch06 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise

local notation "Hold" => nativeOriginalHeldOperator (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "axis" => fundedTorusAxis n

section MaterialPatchProofs

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × (Fin (n/20) → Real.Angle)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj
local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Vary the original raw array with the groups and their physical
left and right lifts frozen at the elected value. The values and all
independent real coordinates of the actual cubic tables have a joint
surjective differential. -/
theorem MaterialKernelPatch.physical_cubic_structured_submersion (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (width : lo<hi) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (regular : MaterialPairRegular z (f := f) ord radius B q)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (onto : Surjective (C₀ q s hs imm)) (gonto : Surjective (Hold (Kmark s)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ s.1).1.1)
    (τ : (C₀ q s hs imm).ker) (sign : ℝ) (S : Set Cov) {N : ℕ}
    (group : Fin N → SignedGroupMark (Forms s) (C₀ q s hs imm) τ sign S (P.cubicBeta s) (P.cubicMask s) 96)
    (free : LinearIndependent ℝ (fun i : Fin N × Fin 2 => (group i.1).reading onto i.2))
    (coords : Module.Basis (Fin n) ℝ (TangentSpace IM (μ s.1).1.1)) :
    let v := μ s.1
    let x := v.1.1
    let A := materialMarkColumn (f := f) ord radius B v
    let H := materialPairRead z (f := f) ord radius B v
    let F := packetStratumRows names basis (Hold (x,v.2,(Kmark s).2.2))
      (originalFourierResidual «D» raw z sf ds x (fun l => (A q l).toLinearMap) v.2)
    let Y := fun i j => P.heldTensor b s hs ((group i).leftVector j).val
    let ξ := fun i => P.cotangentReindex s hs (group i).u
    let η := fun i ν => P.cotangentReindex s hs ((group i).rightPair ν).val
    let direction := fun i ν c => originalStressTangent x (Y i c) (η i ν)
    ∃ e : Fin N × Fin 2 → Fin h → ℝ,
      (∀ i t,∑ j,e i j*F t j=packetPolarRow (n := n) (M := M) x (ξ i.1) (η i.1 i.2) t) ∧
      (∀ i,weakNormalCovector names basis (e i)=
        P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2)) ∧
      let X := fun i ν => positionColumns coords (direction i ν)
      let fcols := fun p i σ => covectorColumns coords (fun j =>
        physicalFastCovector «D» raw z sf d ds δ C code x (Y i j) v.2 (A p) names basis (e (i,σ)))
      let observe := fun p => ((fun j : Label => H p j 0),fun i : Fin N =>
        physicalCubicTarget (columnsOfRealImag (X i 0) (X i 1)) (columnsOfRealImag (fcols p i 0) (fcols p i 1)))
      ContDiff ℝ ∞ observe ∧ Surjective (fderiv ℝ observe q) := by
  intro v x A H F Y ξ η direction
  let Λ := fun i : Fin N × Fin 2 => P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2)
  have lift (i : Fin N × Fin 2) : ∃ e : Fin h → ℝ,
      (∀ t,∑ j,e j*F t j=packetPolarRow (n := n) (M := M) x (ξ i.1) (η i.1 i.2) t) ∧ weakNormalCovector names basis e=Λ i := by
    obtain ⟨e,⟨rep,weak⟩,_⟩ := P.signed_weak_vector b width q s hs imm onto gonto spray names basis
      (group i.1).u ((group i.1).rightPair i.2)
    refine ⟨e,?_,weak⟩
    have hc : A q = fun l =>
        SliceCoordinates.electedSliceColumn (f := f) «D» raw z m ρ sf θ d ds ε δ C code
          ord radius B spray (materialRawDecode (n := n) q)
          (fun _ => physicalPulseCoordinate width (Kmark s).2.2) l x :=
      funext (fun l => materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
        width radius B spray v q l)
    intro t
    simp only [F,hc]
    exact rep t
  choose e polar weak using lift
  refine ⟨e,polar,weak,?_⟩
  intro X fcols observe
  let col (i : Fin N) (j : Label) := P.cubicMask s j • markedCubicColumn
    (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((group i).leftVector k))
    (fun ν => ((group i).rightPair ν : Cov)) (P.cubicBeta s j)
  let offset : Fin N × Fin 2 → Fin 2 → CubicRankMatrix := fun i ν c a =>
    paidNormalCovector names (e i) (fastHeldRows «D» raw z d δ C code x (Y i.1 a) v.2
      (mvfderiv IM (masterSlowMap axis raw) x (direction i.1 ν c)))
  let bare (p : Parameter) : CubicGroupObservation (Label → Nrm x) (Fin N) :=
    ((fun j : Label => H p j 0),maskedCubicReadings Λ col (fun j => H p j 1))
  let full := fun p : Parameter => ((0 : Label → Nrm x),offset)+bare p
  have entry (p : Parameter) (i : Fin N) (ν σ : Fin 2) (c a : Fin 96) :
      (full p).2 (i,σ) ν c a = ((X i ν).transpose * fcols p i σ) c a := by
    refine Eq.trans ?_ (position_covector_matrix coords (direction i ν)
      (fun j => physicalFastCovector «D» raw z sf d ds δ C code x (Y i j) v.2 (A p) names basis (e (i,σ))) c a).symm
    let row (l : OldLine n) := installedOptionalMask «D» sf ds l x * Λ (i,σ) (fastFourierColumn z (A p) v.2 l) *
      originalSquare (I := IM) x (terminalCovector «D» raw z x l) (Y i a) * terminalCovector «D» raw z x l (direction i ν c)
    have eq : maskedCubicReadings Λ col (fun j => H p j 1) (i,σ) ν c a=∑ l,row l := by
      rw [←(ℓ).sum_comp row]
      simpa only [row,A,materialMarkColumn_velocity] using
        (P.physical_cubic_readings b hf q s hs imm onto τ sign S group (fun j => H p j 1) (i,σ) ν c a)
    change offset (i,σ) ν c a+maskedCubicReadings Λ col (fun j => H p j 1) (i,σ) ν c a=_
    rw [eq]
    simp only [physicalFastCovector,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul,weak,
      offset,row]
    exact congrArg (fun t => paidNormalCovector names (e (i,σ)) t + ∑ l, row l)
      (physicalHeldCovectors_apply «D» raw z d δ C code hf x (Y i a) v.2 (direction i ν c)).symm
  have Hsmooth := materialPairRead_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray v
  have component (i : Fin 2) : ContDiff ℝ ∞ (fun p : Parameter => fun j : Label => H p j i) :=
    contDiff_pi.mpr fun j => (contDiff_pi.mp (contDiff_pi.mp Hsmooth j)) i
  have sb : ContDiff ℝ ∞ bare := (component 0).prodMk ((maskedCubicReadings Λ col).contDiff.comp (component 1))
  have db := P.signed_cubic_raw_derivative b imm q s hs regular onto τ sign S group free
  exact structured_of_cubic_entries bare offset X fcols q sb db.1 db.2 entry

end MaterialPatchProofs

#print axioms MaterialKernelPatch.physical_cubic_structured_submersion
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
