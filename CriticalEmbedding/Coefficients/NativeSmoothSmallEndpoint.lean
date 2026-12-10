import CriticalEmbedding.Coefficients.ExceptionalMarkCovers
import CriticalEmbedding.Coefficients.CompactProjectiveRoots
import CriticalEmbedding.Incidence.GoodCopyPartition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth small coefficients on the closed pulse interval

The input is one continuous family of initial matrices on the entire slow slab.
A finite smooth partition approximates it in the fixed reference ambient space.
Projection and radial normalization take place at the same material point. The
open rank tests and the bounded solves use the original held kernel at every
angle, including both endpoint pulses (manuscript lines 1549–1561).
-/

noncomputable section
open Bundle Matrix Set Function Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle TensorProduct

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.BaselineBlocks Incidence.FundedBaseline Incidence.SharpBaseline Incidence.DetectorElection
  Continuation DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Equatorial NativeStress HeldHomotopy KernelTransport ProbeRetraction EnlargedEndpoint Stress
open scoped AtlasParameterInstances

section Approximation

variable {V H X F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [TopologicalSpace X] [ChartedSpace H X]
  [T2Space X] [SigmaCompactSpace X] [IsManifold I ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite averages of constant ambient arrays approximate a continuous map on
any compact part of the slow manifold. Smoothness holds across the boundary. -/
theorem smoothOnCompact (K : Set X) (compact : IsCompact K) (A : X → F) (cont : Continuous A)
    {r : ℝ} (radius : 0<r) :
    ∃ B : X → F, ContMDiff I 𝓘(ℝ,F) ∞ B ∧ ∀ x∈K, ‖B x-A x‖<r := by
  classical
  let U (x : X) := A ⁻¹' Metric.ball (A x) (r/2)
  have cover : K ⊆ ⋃ x,U x := fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos radius)⟩
  have op (x : X) : IsOpen (U x) := Metric.isOpen_ball.preimage cont
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover U op cover
  have fills : K ⊆ ⋃ i : s,U i.val := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨χ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I compact.isClosed (fun i : s => U i.val) (fun i => op i.val) fills
  let B (x : X) := ∑ i : s,χ i x • A i.val
  refine ⟨B,ContMDiff.sum (fun i _ => (χ i).contMDiff.smul contMDiff_const),?_⟩
  intro x hx
  have one : ∑ i : s,χ i x=1 := by simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
  have dif : B x-A x=∑ i : s,χ i x • (A i.val-A x) := by
    simp only [B,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,one,one_smul]
  have each (i : s) : ‖χ i x • (A i.val-A x)‖≤χ i x * (r/2) := by
    by_cases zero : χ i x=0
    · simp [zero]
    have inside := sub i (subset_tsupport (χ i) zero)
    have small : dist (A x) (A i.val)<r/2 := inside
    rw [dist_comm,dist_eq_norm] at small
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (χ.nonneg i x)]
    exact mul_le_mul_of_nonneg_left small.le (χ.nonneg i x)
  calc
    ‖B x-A x‖ = ‖∑ i : s,χ i x • (A i.val-A x)‖ := congrArg norm dif
    _ ≤ ∑ i : s,‖χ i x • (A i.val-A x)‖ := norm_sum_le _ _
    _ ≤ ∑ i : s,χ i x * (r/2) := Finset.sum_le_sum (fun i _ => each i)
    _ = r/2 := by rw [← Finset.sum_mul,one,one_mul]
    _ < r := half_lt_self radius

end Approximation

section Normalization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Ordered Hilbert four-column coordinates of an ambient continuous operator. -/
def columnCoordinates : (FourEnergy →L[ℝ] V) →L[ℝ] EnergyColumnSpace V :=
  (energyColumnEquiv.toLinearMap.comp LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

@[simp] theorem columnCoordinates_eval (B : FourEnergy →L[ℝ] V) :
    columnCoordinates B=fourEnergyColumns B.toLinearMap := rfl

@[simp] theorem operator_coordinates (B : FourEnergy →L[ℝ] V) : energyColumnOperator (columnCoordinates B)=B := by
  apply ContinuousLinearMap.ext
  intro v
  exact energyColumnOperator_apply B.toLinearMap v

@[simp] theorem coordinates_operator (a : EnergyColumnSpace V) : columnCoordinates (energyColumnOperator a)=a :=
  energyColumnEquiv.apply_symm_apply a

/-- Apply the actual ambient normal projection to each of the four harmonics. -/
def projectColumns (P : V →L[ℝ] V) (a : EnergyColumnSpace V) :=
  columnCoordinates (P.comp (energyColumnOperator a))

/-- Normalize in the Hilbert norm on all four columns together. -/
def normalizeColumns (r : ℝ) (P : V →L[ℝ] V) (a : EnergyColumnSpace V) :=
  (r/‖projectColumns P a‖) • projectColumns P a

theorem projectColumns_smooth : ContDiff ℝ ∞ (fun z : (V →L[ℝ] V) × EnergyColumnSpace V => projectColumns z.1 z.2) := by
    have op : ContDiff ℝ ∞ (fun a : EnergyColumnSpace V => energyColumnOperator a) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := EnergyColumnSpace V)
        (F := FourEnergy →L[ℝ] V) (n := ∞) energyColumnOperator
    have coords : ContDiff ℝ ∞ (fun B : FourEnergy →L[ℝ] V => columnCoordinates B) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := FourEnergy →L[ℝ] V)
        (F := EnergyColumnSpace V) (n := ∞) columnCoordinates
    have proj : ContDiff ℝ ∞ (fun z : (V →L[ℝ] V) × EnergyColumnSpace V =>
        z.1.comp (energyColumnOperator z.2)) :=
      contDiff_fst.clm_comp (op.comp contDiff_snd)
    exact coords.comp proj

theorem normalizeColumns_smoothAt (r : ℝ) (P : V →L[ℝ] V) (a : EnergyColumnSpace V) (h : projectColumns P a ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ((V →L[ℝ] V) × EnergyColumnSpace V) => normalizeColumns z.1 z.2.1 z.2.2) (r,P,a) := by
  let z := (r,P,a)
  have col := (projectColumns_smooth (V := V)).contDiffAt.comp z contDiffAt_snd
  have nm := (contDiffAt_norm ℝ h).comp z col
  exact (contDiffAt_fst.div nm (norm_ne_zero_iff.mpr h)).smul col

theorem normalized_norm (r : ℝ) (hr : 0≤r) (P : V →L[ℝ] V) (a : EnergyColumnSpace V) (hn : projectColumns P a≠0) :
    ‖normalizeColumns r P a‖=r := by
  rw [normalizeColumns,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]

theorem projectColumns_fixed (N : Submodule ℝ V) (a : EnergyColumnSpace V) (h : ∀ v,energyColumnOperator a v∈N) :
    projectColumns N.starProjection a=a := by
  have eq : N.starProjection.comp (energyColumnOperator a)=energyColumnOperator a := by
    apply ContinuousLinearMap.ext
    intro v
    exact N.starProjection_eq_self_iff.mpr (h v)
  rw [projectColumns,eq,coordinates_operator]

theorem normalizeColumns_fixed (N : Submodule ℝ V) (a : EnergyColumnSpace V) {r : ℝ} (hr : 0<r)
    (h : ∀ v,energyColumnOperator a v∈N) (norm : ‖a‖=r) : normalizeColumns r N.starProjection a=a := by
  rw [normalizeColumns,projectColumns_fixed N a h,norm,div_self hr.ne',one_smul]

theorem normalizeColumns_normal (N : Submodule ℝ V) (a : EnergyColumnSpace V) (r : ℝ) (v : FourEnergy) :
    energyColumnOperator (normalizeColumns r N.starProjection a) v∈N := by
  rw [normalizeColumns,map_smul,ContinuousLinearMap.smul_apply]
  apply N.smul_mem
  rw [projectColumns,operator_coordinates,ContinuousLinearMap.comp_apply]
  exact N.starProjection_apply_mem _

end Normalization

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Array" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (f : M → ReferenceAmbient n)

local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "G" => Probe D.atlas → ℝ
local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "Proj" => FrozenNormal.heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g
local notation "KP" => kernelProbe (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε

/-- Read the original optional scalar on the fixed probe representation. -/
def probeRow (i : OldLine n) (k : Marks) : G →L[ℝ] ℝ :=
  (originalMaskedOptional D raw z sf ds k.1 i).comp (ProbeRetraction.original D k.1)

include b in
theorem continuous_probeRow (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (i : OldLine n) :
    Continuous (probeRow D raw z sf ds (lo := lo) (hi := hi) i) := by
  let chart (c : M) (y : HeldChartMark Model (n/20)) := (chartOptionalRow D raw z sf ds b c i y).comp (displayed b D c y.1)
  apply continuous_of_chart (I := IM) _ chart
  · intro c v s
    let y : HeldChartMark Model (n/20) := (extChartAt IM c c,v,s.val)
    have hy := (extChartAt IM c).map_source (mem_extChartAt_source (I := IM) c)
    have near := (isOpen_extChartAt_target (I := IM) c).mem_nhds hy
    have mask := (((installedOptionalMask_smooth D sf ds hflag hsite i).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := IM) c)).contDiffOn.contDiffAt near).comp y contDiffAt_fst
    have row := ((heldChartSquare_smooth b c _ (installedOptionalScalar_smooth D raw z hf i)).contDiffAt near).comp y contDiffAt_fst
    exact ((mask.smul row).clm_comp ((displayed_smoothAt b D c _ hy).comp y contDiffAt_fst)).continuousAt
  · intro c x hx v s
    apply ContinuousLinearMap.ext
    intro u
    let y : HeldChartMark Model (n/20) := (extChartAt IM c x,v,s.val)
    change chartOptionalRow D raw z sf ds b c i y (displayed b D c (extChartAt IM c x) u)=_
    change _=originalMaskedOptional D raw z sf ds x i (ProbeRetraction.original D x u)
    rw [← displayed_original b D c x hx u]
    simp only [chartOptionalRow,originalMaskedOptional,ContinuousLinearMap.smul_apply,y,(extChartAt IM c).left_inv hx]
    rw [heldChartSquare_original (I := IM) b c _ (installedOptionalScalar_smooth D raw z hf i) x hx
      (displayed b D c (extChartAt IM c x) u)]

/-- The actual Fourier compression of a slow ambient coefficient array.
The target projection is the original normal projection at this material point. -/
def weak (a : Array) (k : Marks) : (Hold k).ker →L[ℝ] Nrm k.1 :=
  (originalFourierResidual D raw z sf ds k.1 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp
    (energyColumnOperator (a i))).toLinearMap) k.2.1).toContinuousLinearMap.comp (Hold k).ker.subtypeL

def ambientRead (a : Array) (k : Marks) : G →L[ℝ] Amb :=
  ∑ i : OldLine n,(probeRow D raw z sf ds i k).smulRight ((energyColumnOperator (a i)) (integerEnergyValue z.oldRows k.2.1 i))

include b in
theorem ambientRead_continuous (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    Continuous (fun t : Array × Marks => ambientRead D raw z sf ds t.1 t.2) := by
  apply continuous_finset_sum
  intro i _
  have hrow : Continuous (fun t : Array × Marks => probeRow D raw z sf ds i t.2) :=
    (continuous_probeRow b D raw z sf ds hf hflag hsite (lo := lo) (hi := hi) i).comp continuous_snd
  have col : Continuous (fun t : Array × Marks => energyColumnOperator (t.1 i)) :=
    energyColumnOperator.continuous.comp ((continuous_apply i).comp continuous_fst)
  have phase : Continuous (fun t : Array × Marks => integerEnergyValue z.oldRows t.2.2.1 i) :=
    (angular_column_continuous z.oldRows i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact ((ContinuousLinearMap.smulRightL ℝ G Amb).continuous.comp hrow).clm_apply (col.clm_apply phase)

local notation "Wk" => weak D raw z m ρ sf θ d ds ε δ C code f
local notation "Read" => ambientRead D raw z sf ds

theorem ambientRead_weak (a : Array) (k : Marks) (Q : (Hold k).ker) :
    (Nrm k.1).orthogonalProjectionOnto (Read a k (originalProbes D.atlas k.1 Q))=Wk a k Q := by
  change (Nrm k.1).orthogonalProjectionOnto (Read a k (originalProbes D.atlas k.1 Q)) =
    originalFourierResidual D raw z sf ds k.1 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp
      (energyColumnOperator (a i))).toLinearMap) k.2.1 Q
  simp only [ambientRead,probeRow,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,original_left,map_sum,map_smul,originalFourierResidual,
    LinearMap.sum_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,terminalFourierVector,integerEnergyValue]

/-- Initial values supplied by a continuous choice of good small paths. Each
value is in its original normal space. No differentiability enters this data. -/
structure Bare (R : OldLine n → M × ℝ → ℝ) (A : Slo → Array) : Prop where
  continuous : Continuous A
  normal : ∀ y i v, energyColumnOperator (A y i) v∈Nrm y.1
  energy : ∀ y i, ‖A y i‖=R i (y.1,y.2.val)
  rank : ∀ y,allFourRankThree (A y)
  onto : ∀ k : Marks,Surjective (Wk (A (k.1,k.2.2)) k)

local notation "BareAt" => Bare D raw z m ρ sf θ d ds ε δ C code f

/-- Include the actual normal coefficients in the one reference ambient space.
The ambient norm is the same Hilbert four-column energy. -/
def includeNormal (P : ∀ y : Slo,OldLine n → FourEnergy →L[ℝ] Nrm y.1) (y : Slo) : Array :=
  fun i => columnCoordinates ((Nrm y.1).subtypeL.comp (P y i))

theorem includeNormal_energy (P : ∀ y : Slo,OldLine n → FourEnergy →L[ℝ] Nrm y.1) (y : Slo) (i : OldLine n) :
    ‖includeNormal f P y i‖=‖columnCoordinates (P y i)‖ := by
  have sq : ‖includeNormal f P y i‖^2=‖columnCoordinates (P y i)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 _ (includeNormal f P y i),
      PiLp.norm_sq_eq_of_L2 _ (columnCoordinates (P y i))]
    exact Finset.sum_congr rfl fun _ _ => rfl
  nlinarith [norm_nonneg (includeNormal f P y i),norm_nonneg (columnCoordinates (P y i))]

theorem includeNormal_rank (P : ∀ y : Slo,OldLine n → FourEnergy →L[ℝ] Nrm y.1) (y : Slo) (i : OldLine n) :
    Module.finrank ℝ (energyColumnEquiv.symm (includeNormal f P y i)).range = Module.finrank ℝ (P y i).toLinearMap.range := by
  let T := (P y i).toLinearMap
  let e := (Nrm y.1).subtype
  have form : energyColumnEquiv.symm (includeNormal f P y i)=e.comp T := energyColumnEquiv.symm_apply_apply _
  rw [form,LinearMap.range_comp]
  exact (T.range.equivMapOfInjective e Subtype.val_injective).finrank_eq.symm

/-- Input in the actual fibers: intrinsic third rank, prescribed radius and
surjectivity on the held domain. Continuity is measured after the canonical
inclusion into the fixed reference ambient space. -/
theorem bare_of_normal_family (R : OldLine n → M × ℝ → ℝ)
    (P : ∀ y : Slo,OldLine n → FourEnergy →L[ℝ] Nrm y.1) (hc : Continuous (includeNormal f P))
    (energy : ∀ y i,‖columnCoordinates (P y i)‖=R i (y.1,y.2.val))
    (rank : ∀ y i,3≤Module.finrank ℝ (P y i).toLinearMap.range)
    (onto : ∀ k : Marks,Surjective ((originalFourierResidual D raw z sf ds k.1
      (fun i => (P (k.1,k.2.2) i).toLinearMap) k.2.1).domRestrict (Hold k).ker)) :
    BareAt R (includeNormal f P) := by
  refine ⟨hc,?_,fun y i => (includeNormal_energy f P y i).trans (energy y i),?_,?_⟩
  · intro y i v
    change energyColumnOperator (columnCoordinates ((Nrm y.1).subtypeL.comp (P y i))) v∈Nrm y.1
    rw [operator_coordinates]
    exact (P y i v).property
  · intro y i
    rw [includeNormal_rank]
    exact rank y i
  · intro k
    let y : Slo := (k.1,k.2.2)
    have eq (i : OldLine n) : (Nrm k.1).orthogonalProjectionOnto.comp
        (energyColumnOperator (includeNormal f P y i))=P y i := by
      apply ContinuousLinearMap.ext
      intro v
      change (Nrm k.1).orthogonalProjectionOnto (energyColumnOperator
        (columnCoordinates ((Nrm k.1).subtypeL.comp (P y i))) v)=_
      rw [operator_coordinates]
      exact (Nrm k.1).orthogonalProjectionOnto_mem_subspace_eq_self (P y i v)
    intro v
    obtain ⟨Q,hQ⟩ := onto k v
    refine ⟨Q,?_⟩
    change originalFourierResidual D raw z sf ds k.1 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp
      (energyColumnOperator (includeNormal f P y i))).toLinearMap) k.2.1 Q=v
    simpa only [eq] using! hQ

/-- Perturb in a fixed ambient array space before projecting and normalizing. -/
def normalized (R : OldLine n → M × ℝ → ℝ) (A : Slo → Array) (u : Array) (y : Slo) : Array :=
  fun i => normalizeColumns (R i (y.1,y.2.val)) (Nrm y.1).starProjection (A y i+u i)

variable (R : OldLine n → M × ℝ → ℝ)
  (A : M × Icc lo hi → FourColumnFamily n (ReferenceAmbient n))
local notation "N" => normalized f R A

include b in
/-- One positive ambient radius simultaneously preserves all ranks, and bounds
the cost of solving every weak equation in the current held kernel. A different
ambient error can be used at each slow point. -/
theorem bare_uniform_window (hA : BareAt R A)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ∀ i,Continuous (R i)) (posR : ∀ y : Slo,∀ i,0<R i (y.1,y.2.val))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ sol) (paid : ∀ k : Marks, Surjective (Hold k)) :
    ∃ r L : ℝ,0<r ∧ 0<L ∧ ∀ u : Array,‖u‖<r →
      (∀ y : Slo, (∀ i,projectColumns (Nrm y.1).starProjection (A y i+u i)≠0) ∧ allFourRankThree (N u y)) ∧
      ∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (Hold k).ker,
        (Q:Old k.1)=Proj k (ProbeRetraction.original D k.1 t) ∧ Wk (N u (k.1,k.2.2)) k Q=v := by
  let P (y : Slo) := (Nrm y.1).starProjection
  have proj := (smooth_immersion_normal_projection (I := IM) f href imm).continuous
  have project (y : Slo) (i : OldLine n) : projectColumns (P y) (A y i)=A y i :=
    projectColumns_fixed _ _ (hA.normal y i)
  have nz (y : Slo) (i : OldLine n) : projectColumns (P y) (A y i+(0:Array) i)≠0 := by
    rw [Pi.zero_apply,add_zero,project]
    exact norm_ne_zero_iff.mp ((hA.energy y i).trans_ne (posR y i).ne')
  have fixed (y : Slo) : N 0 y=A y := by
    funext i
    change normalizeColumns _ _ (A y i+0)=_
    rw [add_zero]
    exact normalizeColumns_fixed _ _ (posR y i) (hA.normal y i) (hA.energy y i)
  let pre (i : OldLine n) (t : Array × Slo) := (P t.2,A t.2 i+t.1 i)
  have cp (i : OldLine n) : Continuous (pre i) :=
    ((proj.comp continuous_fst).comp continuous_snd).prodMk
      ((((continuous_apply i).comp hA.continuous).comp continuous_snd).add ((continuous_apply i).comp continuous_fst))
  have live (y : Slo) (i : OldLine n) : ∀ᶠ t : Array × Slo in 𝓝 (0,y),projectColumns (P t.2) (A t.2 i+t.1 i)≠0 :=
    (isOpen_ne_fun (projectColumns_smooth.continuous.comp (cp i)) continuous_const).mem_nhds (nz y i)
  have ca (y : Slo) : ContinuousAt (fun t : Array × Slo => N t.1 t.2) (0,y) := by
    apply continuousAt_pi.mpr
    intro i
    have hr : Continuous (fun t : Array × Slo => R i (t.2.1,t.2.2.val)) :=
      (rad i).comp ((continuous_fst.comp continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    let inp (t : Array × Slo) := (R i (t.2.1,t.2.2.val),pre i t)
    have hin : ContinuousAt inp (0,y) := (hr.prodMk (cp i)).continuousAt
    exact (normalizeColumns_smoothAt (V := Amb) (R i (y.1,y.2.val)) (P y)
      (A y i+(0:Array) i) (nz y i)).continuousAt.comp (f := inp) hin
  have rank : ∀ᶠ u in 𝓝 (0:Array),∀ y : Slo,
      (∀ i,projectColumns (P y) (A y i+u i)≠0) ∧ allFourRankThree (N u y) := by
    apply compact_mark_eventually (0 : Array) (fun t : Array × Slo =>
      (∀ i,projectColumns (P t.2) (A t.2 i+t.1 i) ≠ 0) ∧ allFourRankThree (N t.1 t.2))
    intro y
    have current : allFourRankThree (N 0 y) := (fixed y).symm ▸ hA.rank y
    exact (Filter.eventually_all.mpr (live y)).and ((ca y) ((isOpen_allFourRankThree n).mem_nhds current))
  let slow (k : Marks) : Slo := (k.1,k.2.2)
  have cslow : Continuous slow := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  let S (v : Array × Marks) := stack (Nrm v.2.1) (Read (N v.1 (slow v.2)) v.2) (KP v.2)
  have cprobes := kernelProbe_continuous b D raw z m ρ θ d ds δ C code ε g hf hinner hs paid
  have cr := ambientRead_continuous b D raw z sf ds (lo := lo) (hi := hi) hf hflag hsite
  have cS (k : Marks) : ContinuousAt S (0,k) := by
    let slowInput (q : Array × Marks) := (q.1,slow q.2)
    have slowCont : Continuous slowInput := continuous_fst.prodMk (cslow.comp continuous_snd)
    have nc : ContinuousAt (fun t : Array × Slo => N t.1 t.2) (slowInput (0,k)) := ca (slow k)
    have sc : ContinuousAt slowInput (0,k) := slowCont.continuousAt
    have composite := nc.comp (f := slowInput) sc
    have cn : ContinuousAt (fun q : Array × Marks => N q.1 (slow q.2)) (0,k) := composite
    let readInput (q : Array × Marks) := (N q.1 (slow q.2),q.2)
    have readCont : ContinuousAt readInput (0,k) := cn.prodMk continuousAt_snd
    have cre : ContinuousAt (fun q : Array × Marks => Read (N q.1 (slow q.2)) q.2) (0,k) :=
      cr.continuousAt.comp (f := readInput) readCont
    have cproj : Continuous (fun q : Array × Marks => (Nrm q.2.1).starProjection) := proj.comp (continuous_fst.comp continuous_snd)
    have maps := cre.clm_comp (cprobes.comp continuous_snd).continuousAt
    exact (cproj.continuousAt.clm_comp (maps.clm_comp continuousAt_const)).add
      ((continuousAt_const.sub cproj.continuousAt).clm_comp continuousAt_const)
  have onto (k : Marks) : Surjective (S (0,k)) := by
    apply stack_onto
    intro v
    obtain ⟨Q,hit⟩ := hA.onto k v
    refine ⟨originalProbes D.atlas k.1 Q,?_⟩
    change (Nrm k.1).orthogonalProjectionOnto (Read (N 0 (slow k)) k (KP k (originalProbes D.atlas k.1 Q)))=v
    rw [fixed,kernelProbe_fixes D raw z m ρ θ d ds δ C code ε g k Q,ambientRead_weak]
    exact hit
  obtain ⟨L,hL,solve⟩ := exists_uniform_preimage_bound_of_compact_marks S 0 cS onto
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (rank.and solve)
  refine ⟨r,L,hr,hL,?_⟩
  intro u hu
  have ok := ball (by simpa only [Metric.mem_ball,dist_zero_right] using hu)
  refine ⟨ok.1,?_⟩
  intro k v
  obtain ⟨t,hit,bound⟩ := ok.2 k (v:Amb)
  let q := Proj k (ProbeRetraction.original D k.1 t.1)
  let Q : (Hold k).ker := ⟨q,(FrozenNormal.heldProjection_spec D raw z m ρ θ d ds δ C code ε g k (paid k) _).1⟩
  have pre := unstack (Nrm k.1) (Read (N u (slow k)) k) (KP k) v t hit
  exact ⟨t.1,(norm_fst_le t).trans bound,Q,rfl,(ambientRead_weak D raw z m ρ sf θ d ds ε δ C code f (N u (slow k)) k Q).symm.trans pre⟩

/-- Clamp only the continuous input to the closed slab; the eventual smooth
field is defined on an open neighborhood of both ends in the real pulse line. -/
def clampPulse {lo hi : ℝ} (ord : lo≤hi) (s : ℝ) : Icc lo hi :=
  ⟨max lo (min s hi),le_max_left _ _,max_le ord (min_le_right _ _)⟩

theorem clampPulse_continuous {lo hi : ℝ} (ord : lo≤hi) : Continuous (clampPulse ord) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem clampPulse_on {lo hi : ℝ} (ord : lo≤hi) (s : Icc lo hi) : clampPulse ord s.val=s := by
  apply Subtype.ext
  exact (congrArg (max lo) (min_eq_left s.property.2)).trans (max_eq_right s.property.1)

include b in
/-- A smooth section in the same energy spheres on a neighborhood of the slab.
Its rank-three matrices and bounded weak solves persist at every angle and both
pulse ends. The relative approximation tolerance is freely chosen. -/
theorem smooth_small_endpoint (ord : lo≤hi) (hA : BareAt R A)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (R i)) (posR : ∀ y : Slo,∀ i,0<R i (y.1,y.2.val))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ sol) (paid : ∀ k : Marks,Surjective (Hold k))
    {η : ℝ} (eta : 0<η) :
    ∃ (O : Set (M × ℝ)) (B : M × ℝ → Array) (L : ℝ),IsOpen O ∧ (univ:Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧
      ContMDiffOn IS 𝓘(ℝ,Array) ∞ B O ∧
      (∀ y∈O,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=R i y) ∧
      (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
      (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧ ∃ Q : (Hold k).ker,
        (Q:Old k.1)=Proj k (ProbeRetraction.original D k.1 t) ∧ Wk (B (k.1,k.2.2.val)) k Q=v) := by
  obtain ⟨r,L,hr,hL,window⟩ := bare_uniform_window b D raw z m ρ sf θ d ds ε δ C code g f R A hA href imm
    (fun i => (rad i).continuous) posR hf hflag hsite hinner hs paid
  let slab : Set (M×ℝ) := (univ : Set M) ×ˢ Icc lo hi
  let retract (y : M×ℝ) : Slo := (y.1,clampPulse ord y.2)
  have cont : Continuous retract := continuous_fst.prodMk ((clampPulse_continuous ord).comp continuous_snd)
  have fix (y : Slo) : retract (y.1,y.2.val)=y := Prod.ext rfl (clampPulse_on ord y.2)
  let P (y : M×ℝ) := (Nrm y.1).starProjection
  have hP : ContMDiff IS 𝓘(ℝ,Amb →L[ℝ] Amb) ∞ P := (smooth_immersion_normal_projection (I := IM) f href imm).comp contMDiff_fst
  have near : ∀ᶠ u in 𝓝 (0:Array),∀ y : Slo,‖N u y-A y‖<η := by
    apply compact_mark_eventually (0 : Array) (fun t : Array × Slo => ‖N t.1 t.2 - A t.2‖ < η)
    intro y
    have hnorm : ContinuousAt (fun t : Array × Slo => N t.1 t.2) (0,y) := by
      apply continuousAt_pi.mpr
      intro i
      have proj : Continuous (fun t : Array × Slo => (Nrm t.2.1).starProjection) :=
        (smooth_immersion_normal_projection (I := IM) f href imm).continuous.comp (continuous_fst.comp continuous_snd)
      have arg : Continuous (fun t : Array × Slo => A t.2 i+t.1 i) :=
        (((continuous_apply i).comp hA.continuous).comp continuous_snd).add ((continuous_apply i).comp continuous_fst)
      have cr : Continuous (fun t : Array × Slo => R i (t.2.1,t.2.2.val)) := ((rad i).continuous).comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
      have nz := ((window 0 (by simpa using hr)).1 y).1 i
      let inp (t : Array × Slo) :=
        (R i (t.2.1,t.2.2.val),(Nrm t.2.1).starProjection,A t.2 i+t.1 i)
      have hin : ContinuousAt inp (0,y) := (cr.prodMk (proj.prodMk arg)).continuousAt
      exact (normalizeColumns_smoothAt (V := Amb) (R i (y.1,y.2.val)) (Nrm y.1).starProjection
        (A y i+(0:Array) i) nz).continuousAt.comp (f := inp) hin
    have fixed : N 0 y=A y := by
      funext i
      change normalizeColumns _ _ (A y i+0)=_
      rw [add_zero]
      exact normalizeColumns_fixed _ _ (posR y i) (hA.normal y i) (hA.energy y i)
    apply ((hnorm.sub (hA.continuous.comp continuous_snd).continuousAt).norm).eventually_lt continuousAt_const
    change ‖N 0 y - A y‖ < η
    rw [fixed, sub_self, norm_zero]
    exact eta
  obtain ⟨s,hs₀,ball⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨T,hT,close⟩ := smoothOnCompact (I := IS) slab (isCompact_univ.prod isCompact_Icc) (fun y => A (retract y))
    (hA.continuous.comp cont) (lt_min hr hs₀)
  let u (y : Slo) := T (y.1,y.2.val)-A y
  have small (y : Slo) : ‖u y‖<min r s := by simpa only [u,fix] using close (y.1,y.2.val) ⟨mem_univ _,y.2.property⟩
  have win (y : Slo) := window (u y) ((small y).trans_le (min_le_left _ _))
  let B (y : M×ℝ) : Array := fun i => normalizeColumns (R i y) (P y) (T y i)
  have add (y : Slo) (i : OldLine n) : A y i+u y i=T (y.1,y.2.val) i := by
    change A y i+(T (y.1,y.2.val) i-A y i)=_
    abel
  have onSlab (y : Slo) : N (u y) y=B (y.1,y.2.val) := by funext i; simp only [normalized,B,P,add]
  let O : Set (M × ℝ) := ⋂ i : OldLine n, {y | projectColumns (P y) (T y i)≠0 ∧ 0<R i y}
  have op : IsOpen O := isOpen_iInter_of_finite fun i =>
    (isOpen_ne_fun (projectColumns_smooth.continuous.comp (hP.continuous.prodMk ((continuous_apply i).comp hT.continuous))) continuous_const).inter
      (isOpen_lt continuous_const (rad i).continuous)
  have sub : slab ⊆ O := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    let y : Slo := (x,⟨t,ht⟩)
    refine mem_iInter.mpr (fun i => ⟨?_,posR y i⟩)
    have nz := ((win y).1 y).1 i
    rwa [add y i] at nz
  refine ⟨O,B,L,op,sub,hL,?_,?_,?_,?_⟩
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have present := (mem_iInter.mp hy i).1
    have ev := (contMDiff_pi_module_iff.mp hT i).contMDiffAt (x := y)
    have mat := (hP.contMDiffAt (x := y)).prodMk_space ev
    have input := ((rad i).contMDiffAt (x := y)).prodMk_space mat
    have normAt := (normalizeColumns_smoothAt (V := Amb) (R i y) (P y) (T y i) present).contMDiffAt
    have composed := normAt.comp y (f := fun x => (R i x, P x, T x i)) input
    exact composed
  · intro y hy i
    obtain ⟨nz,pos'⟩ := mem_iInter.mp hy i
    exact ⟨normalizeColumns_normal (Nrm y.1) (T y i) (R i y),
      normalized_norm (R i y) pos'.le (P y) (T y i) nz⟩
  · intro y
    rw [← onSlab y]
    exact ⟨ball (by simpa only [Metric.mem_ball,dist_zero_right] using (small y).trans_le (min_le_right _ _)) y,((win y).1 y).2⟩
  · intro k v
    rw [← onSlab (k.1,k.2.2)]
    exact (win (k.1,k.2.2)).2 k v

#print axioms bare_of_normal_family
#print axioms smoothOnCompact
#print axioms bare_uniform_window
#print axioms smooth_small_endpoint

end CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint

