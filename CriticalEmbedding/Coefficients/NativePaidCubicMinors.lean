import CriticalEmbedding.Coefficients.NativeFixedValueCubicElection

/-! Successful contraction minors for the fast derivative of the
complete physical row operator with its paid master contribution. -/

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

local notation "Hold" => nativeOriginalHeldOperator (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "axis" => fundedTorusAxis n

theorem materialMarkColumn_elected (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (v : UnitMark) (q : Parameter) (l : OldLine n) :
    materialMarkColumn (f := f) width.le radius B v q l =
      SliceCoordinates.electedSliceColumn (f := f) «D» raw z m ρ sf θ d ds ε δ C code width.le radius B spray (materialRawDecode (n := n) q)
        (fun _ => physicalPulseCoordinate width (sprayPulse lo hi width.le v.1.2)) l v.1.1 := by
  have time : physicalPulseCoordinate width (sprayPulse lo hi width.le v.1.2)=v.1.2 := by
    apply Subtype.ext
    change (lo+(hi-lo)*(v.1.2:ℝ)-lo)/(hi-lo)=(v.1.2:ℝ)
    field_simp [(sub_pos.mpr width).ne'] <;> ring
  rw [time]
  apply ContinuousLinearMap.ext
  intro y
  exact (Nrm v.1.1).orthogonalProjectionOnto_mem_subspace_eq_self
    (SliceCoordinates.electedSliceColumn (f := f) «D» raw z m ρ sf θ d ds ε δ C code width.le radius B spray
      (materialRawDecode (n := n) q) (fun _ => v.1.2) l v.1.1 y)

theorem materialMarkColumn_velocity (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (v : UnitMark) (q : Parameter) (j : Label) :
    fastFourierColumn z (materialMarkColumn (f := f) ord radius B v q) v.2 (ℓ j)=
      materialPairRead z (f := f) ord radius B v q j 1 := by
  simp only [fastFourierColumn,materialMarkColumn,materialPairRead,sprayTwoReads,Equiv.symm_apply_apply] <;> rfl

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
local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- At a fixed original mark and tested stress, the same raw rotation
opens the minors of the complete fast derivative itself. The weak
coefficients are the physical transpose solutions for this rotation,
and the paid rows see the same tangent stress in the material torus. -/
theorem MaterialKernelPatch.paid_fast_cubic_minors (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (width : lo<hi) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (regular : MaterialPairRegular z (f := f) ord radius B q)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (onto : Surjective (C₀ q s hs imm)) (gonto : Surjective (Hold (Kmark s)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ s.1).1.1)
    (τ : (C₀ q s hs imm).ker) (sign : ℝ) (S : Set Cov) {N : ℕ}
    (group : Fin N → SignedGroupMark (Forms s) (C₀ q s hs imm) τ sign S (P.cubicBeta s) (P.cubicMask s) 96)
    (free : LinearIndependent ℝ (fun i : Fin N × Fin 2 => (group i.1).reading onto i.2))
    (U : Set Parameter) (hU : U∈𝓝 q) :
    let v := μ s.1
    let x := v.1.1
    let A := materialMarkColumn (f := f) ord radius B v
    let F := fun p a => packetStratumRows names basis (Hold (x,a,(Kmark s).2.2))
      (originalFourierResidual «D» raw z sf ds x (fun l => (A p l).toLinearMap) a)
    let Y := fun i k => P.heldTensor b s hs ((group i).leftVector k).val
    let ξ := fun i => P.cotangentReindex s hs (group i).u
    let η := fun i ν => P.cotangentReindex s hs ((group i).rightPair ν).val
    let direction := fun i ν c => originalStressTangent x (Y i c) (η i ν)
    ∃ p∈U,F p v.2=F q v.2 ∧
      ∃ (e : Fin N × Fin 2 → Fin h → ℝ) (J : Fin N × Fin 2 → Table),
        (∀ i t,∑ j,e i j*F p v.2 t j=packetPolarRow (n := n) (M := M) x (ξ i.1) (η i.1 i.2) t) ∧
        (∀ i,weakNormalCovector names basis (e i)=
          P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2)) ∧
        (∀ i ν c a,let speed := mvfderiv IM (masterSlowMap axis raw) x (direction i.1 ν c)
          HasDerivAt (fun t => ∑ j,e i j * F p (torusLine v.2 speed t) (Y i.1 a) j) (J i ν c a) 0) ∧
        ∀ i : Fin N,let w := contractionReadings (fun ν σ => J (i,σ) ν)
          (w.2.map Complex.re).det≠0 ∧ (physicalEvaluationMinor w).det≠0 := by
  intro v x A F Y ξ η direction
  let Λ := fun i : Fin N × Fin 2 => P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2)
  have lift (i : Fin N × Fin 2) : ∃ e : Fin h → ℝ,
      (∀ t,∑ j,e j*F q v.2 t j=packetPolarRow (n := n) (M := M) x (ξ i.1) (η i.1 i.2) t) ∧ weakNormalCovector names basis e=Λ i := by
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
  choose e rep weak using lift
  let offset : Fin N × Fin 2 → Table := fun i ν c a =>
    paidNormalCovector names (e i) (fastHeldRows «D» raw z d δ C code x (Y i.1 a) v.2
      (mvfderiv IM (masterSlowMap axis raw) x (direction i.1 ν c)))
  let col (i : Fin N) (j : Label) := P.cubicMask s j • markedCubicColumn
    (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((group i).leftVector k))
    (fun a => ((group i).rightPair a : Cov)) (P.cubicBeta s j)
  obtain ⟨p,hp,_,same,tests⟩ := P.fixed_value_cubic_minors b imm q s hs regular spray onto τ sign S group free offset U hU
  have full : F p v.2=F q v.2 := congrArg (packetStratumRows names basis (Hold (Kmark s))) same
  let V' := fun j => materialPairRead z (f := f) ord radius B v p j 1
  let J : Fin N × Fin 2 → Table := offset + maskedCubicReadings Λ col V'
  refine ⟨p,hp,full,e,J,?_,weak,?_,tests⟩
  · intro i t
    rw [full]
    exact rep i t
  · intro i ν c a
    let k := direction i.1 ν c
    let row (l : OldLine n) := installedOptionalMask «D» sf ds l x * Λ i (fastFourierColumn z (A p) v.2 l) *
      originalSquare (I := IM) x (terminalCovector «D» raw z x l) (Y i.1 a) * terminalCovector «D» raw z x l k
    have obs := original_fast_normal_read «D» raw z m ρ sf θ d ds ε δ C code hf ord x (Kmark s).2.2
      k v.2 (Y i.1 a) (A p) names basis (e i)
    rw [weak] at obs
    have entry := P.physical_cubic_readings b hf q s hs imm onto τ sign S group V' i ν c a
    have sum : maskedCubicReadings Λ col V' i ν c a=∑ l,row l := by
      rw [←(ℓ).sum_comp row]
      simpa only [row,A,materialMarkColumn_velocity] using entry
    change HasDerivAt _ (offset i ν c a+maskedCubicReadings Λ col V' i ν c a) 0
    rw [sum]
    exact obs

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
