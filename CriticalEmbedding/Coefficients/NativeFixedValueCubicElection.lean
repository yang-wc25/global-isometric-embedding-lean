import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns
import CriticalEmbedding.SignedPencils.P04.PhysicalCubicElection

/-! Selection of successful real contraction minors in the original
raw rotations, on the exact fiber of all the first marked values. -/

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
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb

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
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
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

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd y))) : M×ℝ)
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

theorem materialPairRead_smooth (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (v : UnitMark) : ContDiff ℝ ∞ (materialPairRead z (f := f) ord radius B v) := by
  obtain ⟨_,smooth,_⟩ := spray
  have pars : ContMDiff 𝓘(ℝ,Parameter) (ModelWithCorners.prod 𝓘(ℝ,Raw) (ModelWithCorners.prod IM (𝓡∂ 1))) ∞
      (fun p => (materialRawDecode (n := n) p,v.1)) :=
    (materialRawDecode (n := n)).contDiff.contMDiff.prodMk contMDiff_const
  have all : ContDiff ℝ ∞ (fun p : Parameter => (Ωat B radius ord) (materialRawDecode (n := n) p) v.1) :=
    (smooth.comp pars).contDiff
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact (Nrm v.1.1).orthogonalProjectionOnto.contDiff.comp
    (((contDiff_apply ℝ _ i).comp all).clm_apply (contDiff_const (c := sprayTwoReads z v i j)))

def materialMarkColumn (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (v : UnitMark) (q : Parameter) (l : OldLine n) : FourEnergy →L[ℝ] Nrm v.1.1 :=
  (Nrm v.1.1).orthogonalProjectionOnto.comp ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 ((ℓ).symm l))

private theorem election_column_sum {I J W : Type*} [Fintype I]
    [AddCommGroup W] [Module ℝ W] (names : J ≃ I) (weight : I → ℝ)
    (u v : I → W) (same : ∀ j, u (names j) = v (names j)) :
    (∑ l, weight l • u l) = ∑ l, weight l • v l := by
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨j,rfl⟩ := names.surjective l
  rw [same]

theorem materialMarkColumn_residual_eq (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (v : UnitMark) (p q : Parameter)
    (eq : ∀ i,materialPairRead z (f := f) ord radius B v p i 0=materialPairRead z (f := f) ord radius B v q i 0) :
    let col := materialMarkColumn (f := f) ord radius B v
    originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col p l).toLinearMap) v.2=
      originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col q l).toLinearMap) v.2 := by
  intro col
  apply LinearMap.ext
  intro Q
  rw [originalFourierResidual_apply,originalFourierResidual_apply]
  refine election_column_sum (ℓ)
    (fun l => installedOptionalMask «D» sf ds l v.1.1 *
      originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 l) Q)
    (terminalFourierVector z (fun l => (col p l).toLinearMap) v.2)
    (terminalFourierVector z (fun l => (col q l).toLinearMap) v.2) ?_
  intro j
  simp only [col,terminalFourierVector,materialMarkColumn,sprayTwoReads,Equiv.symm_apply_apply]
  exact eq j

private theorem shifted_election_derivative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X → Y) (dF : X →L[ℝ] Y) (q : X) (c : Y) (h : HasFDerivAt F dF q) :
    HasFDerivAt (fun t => c + F (q+t)) dF 0 := by
  have shift : HasFDerivAt (fun t : X => q+t) (ContinuousLinearMap.id ℝ X) 0 :=
    (hasFDerivAt_id (0 : X)).const_add q
  have h0 : HasFDerivAt F dF (q+0) := by simpa only [add_zero] using h
  exact (h0.comp 0 shift).const_add c

private theorem translated_cubic_tables {X V G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Fintype G]
    (bare : X → V × (G × Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ))
    (q : X) (sm : ContDiff ℝ ∞ bare) (hb : HasFDerivAt bare (fderiv ℝ bare q) q)
    (onto : Surjective (fderiv ℝ bare q))
    (offset : G × Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ) {U : Set X} (hU : U ∈ 𝓝 q) :
    ∃ p ∈ U, (bare p).1 = (bare q).1 ∧ ∀ i : G,
      let w := contractionReadings (fun ν σ => (offset + (bare p).2) (i,σ) ν)
      (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0 := by
  let obs := fun t : X => ((0 : V),offset) + bare (q+t)
  have shift : HasFDerivAt (fun t : X => q+t) (ContinuousLinearMap.id ℝ X) 0 :=
    (hasFDerivAt_id (0 : X)).const_add q
  have hd : HasFDerivAt obs (fderiv ℝ bare q) 0 :=
    shifted_election_derivative bare (fderiv ℝ bare q) q ((0 : V),offset) hb
  have hs : ContDiff ℝ ∞ obs := contDiff_const.add (sm.comp (contDiff_const.add contDiff_id))
  have room : (fun t : X => q+t) ⁻¹' U ∈ 𝓝 0 :=
    (show Tendsto (fun t : X => q+t) (𝓝 0) (𝓝 q) by
      simpa only [add_zero] using shift.continuousAt.tendsto) hU
  have sur : Surjective (fderiv ℝ obs 0) := by rw [hd.fderiv]; exact onto
  obtain ⟨t,ht,first,tests⟩ :=
    exists_simultaneous_physical_tables_at_fixed_values obs hs.contDiffAt sur room
  refine ⟨q+t,ht,?_,tests⟩
  change (0 : V) + (bare (q+t)).1 = 0 + (bare (q+0)).1 at first
  simpa only [zero_add,add_zero] using first

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × (Fin (n/20) → Real.Angle)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "Table" => (Fin 2 → Matrix (Fin 96) (Fin 96) ℝ)
local notation "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- For each fixed original mark and its entire signed set of groups,
one arbitrarily close global rotation leaves every first value
unchanged and opens the two tested minors in every group. -/
theorem MaterialKernelPatch.fixed_value_cubic_minors
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (regular : MaterialPairRegular z (f := f) ord radius B q)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (onto : Surjective (C₀ q s hs imm)) (τ : (C₀ q s hs imm).ker) (sign : ℝ) (S : Set Cov) {N : ℕ}
    (g : Fin N → SignedGroupMark (Forms s) (C₀ q s hs imm) τ sign S (P.cubicBeta s) (P.cubicMask s) 96)
    (free : LinearIndependent ℝ (fun i : Fin N × Fin 2 => (g i.1).reading onto i.2))
    (offset : Fin N × Fin 2 → Table) (U : Set Parameter) (hU : U∈𝓝 q) :
    let v := μ s.1
    let H := materialPairRead z (f := f) ord radius B v
    let Λ := fun i : Fin N × Fin 2 => P.physicalWeakReading b q s hs imm onto (g i.1).u ((g i.1).rightPair i.2)
    let col := fun i j => P.cubicMask s j • markedCubicColumn
      (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((g i).leftVector k))
      (fun ν => ((g i).rightPair ν : Cov)) (P.cubicBeta s j)
    ∃ p∈U,(∀ j,H p j 0=H q j 0) ∧
      (let A := materialMarkColumn (f := f) ord radius B v
       originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (A p l).toLinearMap) v.2=
         originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (A q l).toLinearMap) v.2) ∧
      ∀ i : Fin N,let target := offset + maskedCubicReadings Λ col (fun j => H p j 1)
        let w := contractionReadings (fun ν σ => target (i,σ) ν)
        (w.2.map Complex.re).det≠0 ∧ (physicalEvaluationMinor w).det≠0 := by
  intro v H Λ col
  let bare (p : Parameter) := ((fun i : Label => H p i 0),maskedCubicReadings Λ col (fun i => H p i 1))
  have db := P.signed_cubic_raw_derivative b imm q s hs regular onto τ sign S g free
  have hBare : HasFDerivAt bare (fderiv ℝ bare q) q := db.1
  have smH := materialPairRead_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray v
  have hs0 (j : Fin 2) : ContDiff ℝ ∞ (fun p : Parameter => fun i : Label => H p i j) :=
    contDiff_pi.mpr fun i => (contDiff_pi.mp (contDiff_pi.mp smH i)) j
  have sm : ContDiff ℝ ∞ bare := (hs0 0).prodMk ((maskedCubicReadings Λ col).contDiff.comp (hs0 1))
  obtain ⟨p,hp,first,tests⟩ := translated_cubic_tables bare q sm hBare db.2 offset hU
  have fixed (j : Label) : H p j 0 = H q j 0 := congrFun first j
  exact ⟨p,hp,fixed,materialMarkColumn_residual_eq «D» raw z sf ds ord radius B v p q fixed,tests⟩

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
