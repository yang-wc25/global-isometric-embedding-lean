import CriticalEmbedding.Coefficients.NativePhysicalGaussianPhase
import CriticalEmbedding.SignedPencils.P04.StructuredCubicSubmersion

/-! The four independent structured targets for the angular derivative
of the actual complete packet, jointly with its material first values. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module Matrix
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
open CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Classical ContDiff BigOperators Matrix.Norms.Elementwise

section StructuredEntries

/-- The first index of the contraction is the tangent direction. The
second one is the component of the covector in the chosen pair. -/
private theorem structuredReadingOfEntries {I : Type*} [Fintype I]
    (R : RawPhysicalCubic) (X F : Fin 2 → Matrix I (Fin 96) ℝ)
    (entry : ∀ ν σ c a, R ν σ c a = ((X ν).transpose * F σ) c a) :
    cubicStructuredReading R =
      physicalCubicTarget (columnsOfRealImag (X 0) (X 1)) (columnsOfRealImag (F 0) (F 1)) := by
  have tab : R =
      ![![(X 0).transpose * F 0, (X 0).transpose * F 1],
        ![(X 1).transpose * F 0, (X 1).transpose * F 1]] := by
    funext ν σ
    fin_cases ν <;> fin_cases σ
    · exact Matrix.ext (entry 0 0)
    · exact Matrix.ext (entry 0 1)
    · exact Matrix.ext (entry 1 0)
    · exact Matrix.ext (entry 1 1)
  exact cubicStructuredReading_physical R _ _
    ((congrArg contractionReadings tab).trans (contractionReadings_physical (X 0) (X 1) (F 0) (F 1)))

/-- A constant paid contribution changes none of the derivatives. Apply
the surjective linear reading after adjoining it to the weak tables. -/
private theorem structuredPairSubmersion {P E J I G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype J] [Fintype I] [Fintype G]
    (H : P → J → Fin 2 → E) (read : (J → E) →L[ℝ] (G × Fin 2 → Fin 2 → CubicRankMatrix))
    (offset : G × Fin 2 → Fin 2 → CubicRankMatrix)
    (X : G → Fin 2 → Matrix I (Fin 96) ℝ) (F : P → G → Fin 2 → Matrix I (Fin 96) ℝ)
    (q : P) (smooth : ContDiff ℝ ∞ H)
    (regular : let bare := fun p => ((fun j => H p j 0), read (fun j => H p j 1))
      HasFDerivAt bare (fderiv ℝ bare q) q ∧ Surjective (fderiv ℝ bare q))
    (entry : ∀ p i ν σ c a,
      offset (i,σ) ν c a + read (fun j => H p j 1) (i,σ) ν c a =
        ((X i ν).transpose * F p i σ) c a) :
    let observe := fun p => ((fun j => H p j 0), fun i : G =>
      physicalCubicTarget (columnsOfRealImag (X i 0) (X i 1)) (columnsOfRealImag (F p i 0) (F p i 1)))
    ContDiff ℝ ∞ observe ∧ Surjective (fderiv ℝ observe q) := by
  intro observe
  let bare (p : P) : CubicGroupObservation (J → E) G :=
    ((fun j => H p j 0), read (fun j => H p j 1))
  let full (p : P) : CubicGroupObservation (J → E) G := ((0 : J → E),offset) + bare p
  have component (k : Fin 2) : ContDiff ℝ ∞ (fun p j => H p j k) :=
    contDiff_pi.mpr fun j => (contDiff_apply ℝ _ k).comp ((contDiff_apply ℝ _ j).comp smooth)
  have sm : ContDiff ℝ ∞ bare := (component 0).prodMk (read.contDiff.comp (component 1))
  have sf : ContDiff ℝ ∞ full := contDiff_const.add sm
  have db : HasFDerivAt bare (fderiv ℝ bare q) q := regular.1
  have df : HasFDerivAt full (fderiv ℝ bare q) q := db.const_add ((0 : J → E),offset)
  have onto : Surjective (fderiv ℝ full q) := by
    rw [df.fderiv]
    exact regular.2
  have ident : observe = cubicValueAndStructured (J → E) G ∘ full := by
    funext p
    refine Prod.ext (zero_add (bare p).1).symm ?_
    funext i
    exact (structuredReadingOfEntries (fun ν σ => (full p).2 (i,σ) ν)
      (X i) (F p i) (entry p i)).symm
  rw [ident]
  exact ⟨(cubicValueAndStructured (J → E) G).contDiff.comp sf,
    cubicValueAndStructured_fderiv full q df.differentiableAt onto⟩

/-- Reindex the masked contribution, using both the transpose solution
and the velocity of the very same material column. -/
private theorem structuredMaskedSum {I J W : Type*} [Fintype I] [Fintype J]
    [AddCommGroup W] [Module ℝ W] (labels : J ≃ I)
    (actual elected : Module.Dual ℝ W) (weak : actual = elected)
    (velocity : I → W) (values : J → W) (agree : ∀ j, velocity (labels j) = values j)
    (mask square tangent : I → ℝ) (entry : ℝ)
    (column : entry = ∑ j, mask (labels j) * elected (values j) * square (labels j) * tangent (labels j)) :
    entry = ∑ l, mask l * actual (velocity l) * square l * tangent l := by
  let row := fun l => mask l * actual (velocity l) * square l * tangent l
  refine column.trans (Eq.trans ?_ (labels.sum_comp row))
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [row,weak,agree]

end StructuredEntries

open Bundle Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open NativeStress Stress FlagStarRows Continuation Incidence Incidence.OldRows
  Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister
  Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence.OldClassification Incidence.BaselineBlocks FundedInertia
open CriticalEmbedding.NewBatch01 GlobalEmbedding.Upgrade
open scoped Manifold Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

-- Confine the quotient instances to the construction of the two fiber instances.
section FiberInstances
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance structuredRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance structuredSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance structuredFiberNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance structuredFiberSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
end FiberInstances

attribute [local instance] structuredFiberNorm structuredFiberSpace

private local instance structuredAngleCompact : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (lo := lo) (hi := hi) «D» raw z m ρ θ d ds δ C code ε
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance structuredTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

/-- Evaluate the covector before specializing the material point and the
two stress indices of a group. -/
private theorem structuredFastEntry (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (x : M) (Q : Old x) (a : Torus (n/20)) (columns : OldLine n → FourEnergy →L[ℝ] Nrm x)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (w : TangentSpace IM x) :
    physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis e w =
      paidNormalCovector names e (fastHeldRows «D» raw z d δ C code x Q a
        (mvfderiv IM (masterSlowMap axis raw) x w)) +
      ∑ l, installedOptionalMask «D» sf ds l x * weakNormalCovector names basis e
        (fastFourierColumn z columns a l) * originalSquare (I := IM) x
        (terminalCovector «D» raw z x l) Q * terminalCovector «D» raw z x l w := by
  simp only [physicalFastCovector, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    physicalHeldCovectors_apply «D» raw z d δ C code hf]

section MaterialPatchProofs

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation:max "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation:max "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj
local notation:max "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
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
    (coords : Basis (Fin n) ℝ (TangentSpace IM (μ s.1).1.1)) :
    let v := μ s.1
    let x := v.1.1
    let A := materialMarkColumn (f := f) ord radius B v
    let H := materialPairRead z (f := f) ord radius B v
    let F := completePacketOperator names basis (Hold (Kmark s)).toLinearMap
      (originalFourierResidual «D» raw z sf ds x (fun l => (A q l).toLinearMap) v.2)
    let Y := fun i j => P.heldTensor b s hs ((group i).leftVector j).val
    let ξ := fun i => P.cotangentReindex s hs (group i).u
    let η := fun i ν => P.cotangentReindex s hs ((group i).rightPair ν).val
    let direction := fun i ν c => originalStressTangent x (Y i c) (η i ν)
    ∃ e : Fin N × Fin 2 → Fin h → ℝ,
      (∀ i t,∑ j,e i j*F t j=originalPolarRow x (ξ i.1) (η i.1 i.2) t) ∧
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
  let packet := fun cols : OldLine n → FourEnergy →L[ℝ] Nrm x =>
    completePacketOperator names basis (Hold (Kmark s)).toLinearMap
      (originalFourierResidual «D» raw z sf ds x (fun l => (cols l).toLinearMap) v.2)
  have packet_eq := congrArg packet (funext (materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
    width radius B spray v q))
  have lift (i : Fin N × Fin 2) : ∃ e : Fin h → ℝ,
      (∀ t,∑ j,e j*F t j=originalPolarRow x (ξ i.1) (η i.1 i.2) t) ∧ weakNormalCovector names basis e=Λ i := by
    obtain ⟨e,⟨rep,weak⟩,_⟩ := P.signed_weak_vector b width q s hs imm onto gonto spray names basis
      (group i.1).u ((group i.1).rightPair i.2)
    refine ⟨e,fun t => ?_,weak⟩
    exact (congrArg (fun L : Old x →ₗ[ℝ] (Fin h → ℝ) => ∑ j, e j * L t j) packet_eq).trans (rep t)
  choose e polar weak using lift
  refine ⟨e,polar,weak,?_⟩
  intro X fcols observe
  let col (i : Fin N) (j : Label) : Fin 2 → CubicRankMatrix := P.cubicMask s j • markedCubicColumn
    (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((group i).leftVector k))
    (fun ν => ((group i).rightPair ν : Cov)) (P.cubicBeta s j)
  let offset : Fin N × Fin 2 → Fin 2 → CubicRankMatrix := fun i ν c a =>
    paidNormalCovector names (e i) (fastHeldRows «D» raw z d δ C code x (Y i.1 a) v.2
      (mvfderiv IM (masterSlowMap axis raw) x (direction i.1 ν c)))
  refine structuredPairSubmersion H (maskedCubicReadings Λ col) offset X fcols q
    (materialPairRead_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray v)
    (P.signed_cubic_raw_derivative b imm q s hs regular onto τ sign S group free) ?_
  intro p i ν σ c a
  let w := direction i ν c
  let cov := fun j => physicalFastCovector «D» raw z sf d ds δ C code x (Y i j) v.2 (A p) names basis (e (i,σ))
  refine Eq.trans ?_ (position_covector_matrix coords (direction i ν) cov c a).symm
  refine Eq.trans ?_ (structuredFastEntry «D» raw z sf d ds δ C code (f := f)
    hf x (Y i a) v.2 (A p) names basis (e (i,σ)) w).symm
  refine congrArg (fun t : ℝ => offset (i,σ) ν c a + t) ?_
  exact structuredMaskedSum (sprayLabel n)
    (weakNormalCovector names basis (e (i,σ))) (Λ (i,σ)) (weak (i,σ))
    (fastFourierColumn z (A p) v.2) (fun j => H p j 1)
    (materialMarkColumn_velocity z (f := f) ord radius B v p)
    (fun l => installedOptionalMask «D» sf ds l x)
    (fun l => originalSquare (I := IM) x (terminalCovector «D» raw z x l) (Y i a))
    (fun l => terminalCovector «D» raw z x l w)
    (maskedCubicReadings Λ col (fun j => H p j 1) (i,σ) ν c a)
    (P.physical_cubic_readings b hf q s hs imm onto τ sign S group (fun j => H p j 1) (i,σ) ν c a)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.physical_cubic_structured_submersion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
