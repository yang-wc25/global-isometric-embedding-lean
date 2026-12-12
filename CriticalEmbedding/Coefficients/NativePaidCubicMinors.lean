import CriticalEmbedding.ThirdBatch06.ContractionCoordinates
import CriticalEmbedding.Coefficients.OriginalCompleteNormalPacket
import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns
import CriticalEmbedding.Coefficients.NativeFixedValueCubicElection

/-! Successful contraction minors for the fast derivative of the
complete physical row operator with its paid master contribution. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem recoverNormalizedPulse {l h : ℝ} (width : l < h) (t : ℝ) :
    (l + (h - l) * t - l) / (h - l) = t := by
  field_simp [(sub_pos.mpr width).ne'] <;> ring

section PaidEntries
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

/-- Relabel the physical weak term in the derivative and add the paid term
without changing either the curve or its parameter. -/
private theorem paid_derivative_of_columns {I J W : Type*} [Fintype I] [Fintype J]
    [AddCommGroup W] [Module ℝ W]
    (names : J ≃ I) (actual elected : Module.Dual ℝ W) (same : actual = elected)
    (velocity : I → W) (read : J → W) (agree : ∀ j, velocity (names j) = read j)
    (mask square tangent : I → ℝ) (curve : ℝ → ℝ) (offset entry : ℝ)
    (column : entry = ∑ j, mask (names j) * elected (read j) * square (names j) * tangent (names j))
    (obs : HasDerivAt curve (offset + ∑ l, mask l * actual (velocity l) * square l * tangent l) 0) :
    HasDerivAt curve (offset + entry) 0 := by
  let row := fun l => mask l * actual (velocity l) * square l * tangent l
  have total : entry = ∑ l, row l := by
    rw [← names.sum_comp row]
    simpa only [row,same,agree] using column
  rw [total]
  exact obs

local notation "EntryTable" => (Fin 2 → Matrix (Fin 96) (Fin 96) ℝ)

/-- Use the unique transpose lifts at the reference point for every
prescribed offset. The chosen residual agrees at that point, so the
complete packet and every row representation persist. -/
private theorem paid_tables_of_lifts {X R V G W : Type*} [AddCommGroup V] [Module ℝ V] {h : ℕ}
    (q : X) (U : Set X) (residual : X → R) (base : R) (matchBase : residual q = base)
    (packet : R → V →ₗ[ℝ] (Fin h → ℝ)) (polar : G × Fin 2 → V → ℝ)
    (weak : (Fin h → ℝ) → W) (target : G × Fin 2 → W)
    (lift : ∀ i, ∃! e : Fin h → ℝ,
      (∀ t, ∑ j, e j * packet base t j = polar i t) ∧ weak e = target i)
    (offset : (G × Fin 2 → Fin h → ℝ) → G × Fin 2 → EntryTable)
    (response : X → G × Fin 2 → EntryTable)
    (curve : X → (G × Fin 2 → Fin h → ℝ) → G × Fin 2 → Fin 2 → Fin 96 → Fin 96 → ℝ → ℝ)
    (fixed : X → Prop)
    (elect : ∀ B : G × Fin 2 → EntryTable, ∃ p ∈ U, fixed p ∧ residual p = residual q ∧
      ∀ i : G, let w := contractionReadings (fun ν σ => (B + response p) (i,σ) ν)
        (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0)
    (price : ∀ p (e : G × Fin 2 → Fin h → ℝ), (∀ i, weak (e i) = target i) → ∀ i ν c a,
      HasDerivAt (curve p e i ν c a) (offset e i ν c a + response p i ν c a) 0) :
    ∃ p ∈ U, packet (residual p) = packet (residual q) ∧
      ∃ (e : G × Fin 2 → Fin h → ℝ) (J : G × Fin 2 → EntryTable),
        (∀ i t, ∑ j, e i j * packet (residual p) t j = polar i t) ∧
        (∀ i, weak (e i) = target i) ∧
        (∀ i ν c a, HasDerivAt (curve p e i ν c a) (J i ν c a) 0) ∧
        ∀ i : G, let w := contractionReadings (fun ν σ => J (i,σ) ν)
          (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0 := by
  let e := fun i => Classical.choose (lift i).exists
  have rep := fun i => Classical.choose_spec (lift i).exists
  have selected : ∀ i, weak (e i) = target i := fun i => (rep i).2
  obtain ⟨p,hp,_,same,tests⟩ := elect (offset e)
  refine ⟨p,hp,congrArg packet same,e,offset e + response p,?_,selected,price p e selected,tests⟩
  intro i t
  rw [same,matchBase]
  exact (rep i).1 t

end PaidEntries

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
private local instance columnNormalComplete (x : M) : CompleteSpace (Nrm x) :=
  FiniteDimensional.complete ℝ _
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)


open SignedPencils.P04 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd y))) : M×ℝ)
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

theorem materialMarkColumn_elected (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (v : UnitMark) (q : Parameter) (l : OldLine n) :
    materialMarkColumn (f := f) width.le radius B v q l =
      SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code width.le radius B spray (materialRawDecode q)
        (fun _ => physicalPulseCoordinate width (sprayPulse lo hi width.le v.1.2)) l v.1.1 := by
  have time : physicalPulseCoordinate width (sprayPulse lo hi width.le v.1.2)=v.1.2 := by
    apply Subtype.ext
    change (lo+(hi-lo)*(v.1.2:ℝ)-lo)/(hi-lo)=(v.1.2:ℝ)
    exact recoverNormalizedPulse width _
  rw [time]
  apply ContinuousLinearMap.ext
  intro y
  exact (Nrm v.1.1).orthogonalProjectionOnto_mem_subspace_eq_self
    (SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code width.le radius B spray
      (materialRawDecode q) (fun _ => v.1.2) l v.1.1 y)

theorem materialMarkColumn_velocity (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (v : UnitMark) (q : Parameter) (j : Label) :
    fastFourierColumn z (materialMarkColumn (f := f) ord radius B v q) v.2 (ℓ j)=
      materialPairRead z (f := f) ord radius B v q j 1 := by
  simp only [fastFourierColumn,materialMarkColumn,materialPairRead,sprayTwoReads,Equiv.symm_apply_apply] <;> rfl

section MaterialPatchProofs

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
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
    let F := fun p a => completePacketOperator names basis (Hold (x,a,(Kmark s).2.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds x (fun l => (A p l).toLinearMap) a)
    let Y := fun i k => P.heldTensor b s hs ((group i).leftVector k).val
    let ξ := fun i => P.cotangentReindex s hs (group i).u
    let η := fun i ν => P.cotangentReindex s hs ((group i).rightPair ν).val
    let direction := fun i ν c => originalStressTangent x (Y i c) (η i ν)
    ∃ p∈U,F p v.2=F q v.2 ∧
      ∃ (e : Fin N × Fin 2 → Fin h → ℝ) (J : Fin N × Fin 2 → Table),
        (∀ i t,∑ j,e i j*F p v.2 t j=originalPolarRow x (ξ i.1) (η i.1 i.2) t) ∧
        (∀ i,weakNormalCovector names basis (e i)=
          P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2)) ∧
        (∀ i ν c a,let speed := mvfderiv IM (masterSlowMap axis raw) x (direction i.1 ν c)
          HasDerivAt (fun t => ∑ j,e i j * F p (torusLine v.2 speed t) (Y i.1 a) j) (J i ν c a) 0) ∧
        ∀ i : Fin N,let w := contractionReadings (fun ν σ => J (i,σ) ν)
          (w.2.map Complex.re).det≠0 ∧ (physicalEvaluationMinor w).det≠0 := by
  intro v x A F Y ξ η direction
  let Λ := fun i : Fin N × Fin 2 => P.physicalWeakReading b q s hs imm onto (group i.1).u ((group i.1).rightPair i.2)
  let elected := fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
    width.le radius B spray (materialRawDecode (n := n) q)
    (fun _ => physicalPulseCoordinate width (sprayPulse lo hi width.le v.1.2)) l x
  let residual := fun cols : OldLine n → FourEnergy →L[ℝ] Nrm x =>
    originalFourierResidual «D» raw z sf ds x (fun l => (cols l).toLinearMap) v.2
  let speed := fun i ν c => mvfderiv IM (masterSlowMap axis raw) x (direction i ν c)
  let offset (e : Fin N × Fin 2 → Fin h → ℝ) : Fin N × Fin 2 → Table := fun i ν c a =>
    paidNormalCovector names (e i) (fastHeldRows «D» raw z d δ C code x (Y i.1 a) v.2 (speed i.1 ν c))
  let col (i : Fin N) (j : Label) := P.cubicMask s j • markedCubicColumn
    (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((group i).leftVector k))
    (fun a => ((group i).rightPair a : Cov)) (P.cubicBeta s j)
  let H := materialPairRead z (f := f) ord radius B v
  let V' := fun p j => H p j 1
  exact paid_tables_of_lifts q U (fun p => residual (A p)) (residual elected)
    (congrArg residual (funext (materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
      width radius B spray v q)))
    (completePacketOperator names basis (Hold (Kmark s)).toLinearMap)
    (fun i => originalPolarRow x (ξ i.1) (η i.1 i.2)) (weakNormalCovector names basis) Λ
    (fun i => P.signed_weak_vector b width q s hs imm onto gonto spray names basis
      (group i.1).u ((group i.1).rightPair i.2))
    offset (fun p => maskedCubicReadings Λ col (V' p))
    (fun p e i ν c a t => ∑ j, e i j * F p (torusLine v.2 (speed i.1 ν c) t) (Y i.1 a) j)
    (fun p => ∀ j, H p j 0 = H q j 0)
    (fun B₀ => P.fixed_value_cubic_minors b imm q s hs regular spray onto τ sign S group free B₀ U hU)
    (fun p e weak i ν c a => paid_derivative_of_columns (ℓ)
      (weakNormalCovector names basis (e i)) (Λ i) (weak i)
      (fastFourierColumn z (A p) v.2) (V' p) (materialMarkColumn_velocity z (f := f) ord radius B v p)
      (fun l => installedOptionalMask «D» sf ds l x)
      (fun l => originalSquare (I := IM) x (terminalCovector «D» raw z x l) (Y i.1 a))
      (fun l => terminalCovector «D» raw z x l (direction i.1 ν c))
      (fun t => ∑ j, e i j * F p (torusLine v.2 (speed i.1 ν c) t) (Y i.1 a) j)
      (offset e i ν c a) (maskedCubicReadings Λ col (V' p) i ν c a)
      (P.physical_cubic_readings b hf q s hs imm onto τ sign S group (V' p) i ν c a)
      (original_fast_normal_read «D» raw z m ρ sf θ d ds ε δ C code hf ord x (Kmark s).2.2
        (direction i.1 ν c) v.2 (Y i.1 a) (A p) names basis (e i)))

end MaterialPatchProofs
#print axioms materialMarkColumn_elected
#print axioms materialMarkColumn_velocity
#print axioms MaterialKernelPatch.paid_fast_cubic_minors

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
