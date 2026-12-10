import CriticalEmbedding.Coefficients.ExceptionalMarkCovers
import CriticalEmbedding.Coefficients.NativeSmoothSmallEndpoint
import CriticalEmbedding.Coefficients.GlobalPolynomialEndpoint
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic.Module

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

/-- Apply the actual ambient normal projection to each of the four harmonics. -/
def projectColumns (P : V →L[ℝ] V) (a : EnergyColumnSpace V) :=
  columnCoordinates (P.comp (energyColumnOperator a))

/-- Normalize in the Hilbert norm on all four columns together. -/
def normalizeColumns (r : ℝ) (P : V →L[ℝ] V) (a : EnergyColumnSpace V) :=
  (r/‖projectColumns P a‖) • projectColumns P a

theorem projectColumns_smooth : ContDiff ℝ ∞ (fun z : (V →L[ℝ] V) × EnergyColumnSpace V => projectColumns z.1 z.2) :=
  columnCoordinates.contDiff.comp (contDiff_fst.clm_comp (energyColumnOperator.contDiff.comp contDiff_snd))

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
    simp only [PiLp.norm_sq_eq_of_L2] <;> rfl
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
    exact (normalizeColumns_smoothAt _ _ _ (nz y i)).continuousAt.comp (hr.prodMk (cp i)).continuousAt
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
    have cn : ContinuousAt (fun q : Array × Marks => N q.1 (slow q.2)) (0,k) :=
      (ca (slow k)).comp (continuous_fst.prodMk (cslow.comp continuous_snd)).continuousAt
    have cre := cr.continuousAt.comp (cn.prodMk continuousAt_snd)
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
      exact (normalizeColumns_smoothAt _ _ _ nz).continuousAt.comp
        (cr.prodMk (proj.prodMk arg)).continuousAt
    have fixed : N 0 y=A y := by
      funext i
      change normalizeColumns _ _ (A y i+0)=_
      rw [add_zero]
      exact normalizeColumns_fixed _ _ (posR y i) (hA.normal y i) (hA.energy y i)
    apply ((hnorm.sub (hA.continuous.comp continuous_snd).continuousAt).norm).eventually_lt continuousAt_const
    simpa only [fixed,sub_self,norm_zero] using eta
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
  have on (y : Slo) : N (u y) y=B (y.1,y.2.val) := by funext i; simp only [normalized,B,P,add]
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
    exact (normalizeColumns_smoothAt _ _ _ present).contMDiffAt.comp y (((rad i).contMDiffAt).prodMk_space mat)
  · intro y hy i
    obtain ⟨nz,pos'⟩ := mem_iInter.mp hy i
    exact ⟨normalizeColumns_normal _ _ _,normalized_norm _ pos'.le _ _ nz⟩
  · intro y
    rw [← on y]
    exact ⟨ball (by simpa only [Metric.mem_ball,dist_zero_right] using (small y).trans_le (min_le_right _ _)) y,((win y).1 y).2⟩
  · intro k v
    rw [← on (k.1,k.2.2)]
    exact (win (k.1,k.2.2)).2 k v

#print axioms bare_of_normal_family
#print axioms smoothOnCompact
#print axioms bare_uniform_window
#print axioms smooth_small_endpoint

end CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint


end

/-! # Ambient path coordinates for prescribed-energy coefficients

The two endpoint conditions cut out a fixed space of continuous path
variables. At one slow point, projection and positive radial normalization
realize a path in the true coefficient spheres and polynomial fiber. Straight
interpolation to the canonical lift is a strong deformation retraction. The
physical Fourier operator is preserved along this interpolation.
-/

noncomputable section
open Set Function Filter Bundle Manifold GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress

variable {ι F U : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

local notation "I₁" => unitInterval
local notation "Values" => (ι → F) × U
local notation "Paths" => C(I₁,Values)

/-- The stored ambient paths are independent of the slow point. Their final
perturbations vanish, and the initial polynomial perturbation vanishes. -/
abbrev Variables (ι F U : Type*) [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U] := {h : C(unitInterval,(ι → F) × U) // h 1=0 ∧ (h 0).2=0}


local notation "Vars" => Variables ι F U

/-- Data at one slow point in fixed ambient coordinates. Projections onto the
actual coefficient and polynomial fibers may be any linear retractions. -/
structure Endpoint (ι F U : Type*) [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  project : ι → F →L[ℝ] F
  polyProject : U →L[ℝ] U
  value : ι → F
  poly : U
  radius : ι → ℝ
  pos : ∀ i,0<radius i
  norm_value : ∀ i,‖value i‖=radius i
  fixes : ∀ i,project i (value i)=value i
  fixesPoly : polyProject poly=poly
  idem : ∀ i v,project i (project i v)=project i v
  idemPoly : ∀ v,polyProject (polyProject v)=polyProject v

namespace Endpoint

variable (e : Endpoint ι F U)

def vector (t : I₁) (h : Vars) (i : ι) := e.value i+e.project i ((h.val t).1 i)

def polynomial (t : I₁) (h : Vars) := (t:ℝ) • e.poly+e.polyProject ((h.val t).2)

def realize (t : I₁) (h : Vars) : Values :=
  (fun i => (e.radius i/‖e.vector t h i‖) • e.vector t h i,e.polynomial t h)

def Admissible (good : Set Values) (h : Vars) : Prop :=
  ∀ t : I₁,(∀ i,e.vector t h i≠0) ∧ e.realize t h∈good

/-- The entire projected path in the true energy spheres, including its small
initial point and prescribed enlarged endpoint. -/
def Genuine (good : Set Values) (p : Paths) : Prop :=
  p 1=(e.value,e.poly) ∧ (p 0).2=0 ∧ ∀ t,
    (∀ i,e.project i ((p t).1 i)=(p t).1 i ∧ ‖(p t).1 i‖=e.radius i) ∧
      e.polyProject (p t).2=(p t).2 ∧ p t∈good

variable (good : Set ((ι → F) × U))
local notation "Raw" => {h : Vars // e.Admissible good h}
local notation "TruePath" => {p : Paths // e.Genuine good p}

private theorem eval_vars : Continuous (fun z : Vars × I₁ => z.1.val z.2) :=
  continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

private theorem vector_continuous (i : ι) : Continuous (fun z : Vars × I₁ => e.vector z.2 z.1 i) :=
  continuous_const.add ((e.project i).continuous.comp (((continuous_apply i).comp continuous_fst).comp eval_vars))

private theorem polynomial_continuous : Continuous (fun z : Vars × I₁ => e.polynomial z.2 z.1) :=
  ((continuous_subtype_val.comp continuous_snd).smul continuous_const).add (e.polyProject.continuous.comp (continuous_snd.comp eval_vars))

private theorem realize_at (h : Vars) (t : I₁) (nz : ∀ i,e.vector t h i≠0) :
    ContinuousAt (fun z : Vars × I₁ => e.realize z.2 z.1) (h,t) := by
  apply ContinuousAt.prodMk _ (polynomial_continuous e).continuousAt
  apply continuousAt_pi.mpr
  intro i
  have hv := (vector_continuous e i).continuousAt (x := (h,t))
  exact (continuousAt_const.div hv.norm (norm_ne_zero_iff.mpr (nz i))).smul hv

/-- Fixed-base openness uniformly in the path time, for any open condition
on the two physical coefficient arrays. -/
theorem isOpen_admissible (op : IsOpen good) : IsOpen {h : Vars | e.Admissible good h} := by
  rw [isOpen_iff_mem_nhds]
  intro h hh
  apply compact_mark_eventually h (fun z : Vars × I₁ =>
    (∀ i, e.vector z.2 z.1 i ≠ 0) ∧ e.realize z.2 z.1 ∈ good)
  intro t
  have nz := (hh t).1
  have allN : ∀ᶠ z : Vars × I₁ in 𝓝 (h,t), ∀ i,e.vector z.2 z.1 i≠0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (isOpen_ne_fun (vector_continuous e i) continuous_const).mem_nhds (nz i)
  exact allN.and ((realize_at e h t nz) (op.mem_nhds (hh t).2))

private theorem realized_continuous : Continuous (fun z : Raw × I₁ => e.realize z.2 z.1.val) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let arg (w : Raw × I₁) : Vars × I₁ := (w.1.val,w.2)
  have harg : Continuous arg := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact ContinuousAt.comp (f := arg) (g := fun w : Vars × I₁ => e.realize w.2 w.1) (x := z)
    (realize_at e z.1.val z.2 (z.1.property z.2).1) harg.continuousAt

private theorem final_vector (h : Vars) (i : ι) : e.vector 1 h i=e.value i := by
  simp only [vector,h.property.1,Prod.fst_zero,Pi.zero_apply,map_zero,add_zero]

private theorem realized_genuine (r : Raw) :
    e.Genuine good ⟨fun t => e.realize t r.val,(realized_continuous e good).comp (continuous_const.prodMk continuous_id)⟩ := by
  constructor
  · apply Prod.ext
    · funext i
      change (e.radius i/‖e.vector 1 r.val i‖) • e.vector 1 r.val i = e.value i
      rw [final_vector,e.norm_value,div_self (e.pos i).ne',one_smul]
    · simp only [realize,polynomial,r.val.property.1,Prod.snd_zero,map_zero,show ((1:I₁):ℝ)=1 from rfl,one_smul,add_zero]
  constructor
  · simp only [realize,polynomial,r.val.property.2,map_zero,show ((0:I₁):ℝ)=0 from rfl,zero_smul,add_zero]
  intro t
  refine ⟨fun i => ⟨?_,?_⟩,?_,(r.property t).2⟩
  · change e.project i ((e.radius i / ‖e.vector t r.val i‖) • e.vector t r.val i) =
      (e.radius i / ‖e.vector t r.val i‖) • e.vector t r.val i
    rw [map_smul,vector,map_add,e.fixes,e.idem]
  · change ‖(e.radius i/‖e.vector t r.val i‖) • e.vector t r.val i‖=e.radius i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (e.pos i).le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((r.property t).1 i))]
  · change e.polyProject (e.polynomial t r.val)=e.polynomial t r.val
    rw [polynomial,map_add,map_smul,e.fixesPoly,e.idemPoly]

/-- Projection to the genuine family of paths. -/
def toGenuine : C(Raw,TruePath) where
  toFun r := ⟨⟨fun t => e.realize t r.val,(realized_continuous e good).comp (continuous_const.prodMk continuous_id)⟩,
    realized_genuine e good r⟩
  continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry _ (realized_continuous e good)).subtype_mk _

/-- Canonical lift of a genuine path into the fixed ambient coordinates. -/
def correction (t : I₁) (p : Values) : Values := (p.1-e.value,p.2-(t:ℝ) • e.poly)

private theorem corr_cont : Continuous (fun z : I₁ × Values => e.correction z.1 z.2) :=
  ((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
    ((continuous_snd.comp continuous_snd).sub ((continuous_subtype_val.comp continuous_fst).smul continuous_const))

private def liftVariables (p : TruePath) : Vars := by
  let h : Paths := ⟨fun t => e.correction t (p.val t),(corr_cont e).comp (continuous_id.prodMk p.val.continuous)⟩
  refine ⟨h,?_,?_⟩
  · apply Prod.ext
    · change (p.val 1).1-e.value=0
      rw [p.property.1,sub_self]
    · change (p.val 1).2-((1:I₁):ℝ) • e.poly=0
      rw [p.property.1,show ((1:I₁):ℝ)=1 from rfl,one_smul,sub_self]
  · change (p.val 0).2-((0:I₁):ℝ) • e.poly=0
    rw [p.property.2.1,show ((0:I₁):ℝ)=0 from rfl,zero_smul,sub_self]

private theorem lift_values (p : TruePath) (t : I₁) :
    (∀ i,e.vector t (liftVariables e good p) i=(p.val t).1 i) ∧
    e.polynomial t (liftVariables e good p)=(p.val t).2 := by
  constructor
  · intro i
    change e.value i+e.project i ((p.val t).1 i-e.value i)=(p.val t).1 i
    rw [map_sub,((p.property.2.2 t).1 i).1,e.fixes]
    abel
  · change (t:ℝ) • e.poly+e.polyProject ((p.val t).2-(t:ℝ) • e.poly)=(p.val t).2
    rw [map_sub,map_smul,(p.property.2.2 t).2.1,e.fixesPoly]
    abel

private theorem realize_lift (p : TruePath) (t : I₁) : e.realize t (liftVariables e good p)=p.val t := by
  apply Prod.ext
  · funext i
    change (e.radius i/‖e.vector t (liftVariables e good p) i‖) • e.vector t (liftVariables e good p) i=_
    rw [(lift_values e good p t).1 i,((p.property.2.2 t).1 i).2,div_self (e.pos i).ne',one_smul]
  · exact (lift_values e good p t).2

private theorem lift_continuous : Continuous (liftVariables e good) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (corr_cont e).comp (continuous_snd.prodMk (continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))

def fromGenuine : C(TruePath,Raw) where
  toFun p := ⟨liftVariables e good p,fun t => ⟨fun i => by
    rw [(lift_values e good p t).1 i]
    apply norm_ne_zero_iff.mp
    exact ((p.property.2.2 t).1 i).2.trans_ne (e.pos i).ne',
    (realize_lift e good p t).symm ▸ (p.property.2.2 t).2.2⟩⟩
  continuous_toFun := (lift_continuous e good).subtype_mk _

@[simp] theorem to_from (p : TruePath) : toGenuine e good (fromGenuine e good p)=p :=
  Subtype.ext (ContinuousMap.ext (realize_lift e good p))

/-- Straight-line interpolation of the ambient perturbations. The first
endpoint is the canonical lift, the last one is the supplied ambient path. -/
def blend (τ : I₁) (p q : Vars) : Vars := by
  let r : Paths := ⟨fun t => (1-(τ:ℝ)) • p.val t+(τ:ℝ) • q.val t,
    (continuous_const.smul p.val.continuous).add (continuous_const.smul q.val.continuous)⟩
  refine ⟨r,?_,?_⟩
  · change (1-(τ:ℝ)) • p.val 1+(τ:ℝ) • q.val 1=0
    rw [p.property.1,q.property.1,smul_zero,smul_zero,add_zero]
  · change (1-(τ:ℝ)) • (p.val 0).2+(τ:ℝ) • (q.val 0).2=0
    rw [p.property.2,q.property.2,smul_zero,smul_zero,add_zero]

private theorem blend_cont : Continuous (fun x : I₁ × (Vars × Vars) => blend x.1 x.2.1 x.2.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  let t : (I₁ × (Vars × Vars)) × I₁ → ℝ := fun z => z.1.1.val
  have scal : Continuous t := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have p : Continuous (fun z : (I₁ × (Vars × Vars)) × I₁ => z.1.2.1.val z.2) :=
    (eval_vars (ι := ι) (F := F) (U := U)).comp
      (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)
  have q : Continuous (fun z : (I₁ × (Vars × Vars)) × I₁ => z.1.2.2.val z.2) :=
    (eval_vars (ι := ι) (F := F) (U := U)).comp
      (((continuous_snd.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)
  exact ((continuous_const.sub scal).smul p).add (scal.smul q)

private theorem blend_vector (τ : I₁) (p q : Vars) (t : I₁) (i : ι) :
    e.vector t (blend τ p q) i=(1-(τ:ℝ)) • e.vector t p i+(τ:ℝ) • e.vector t q i := by
  change e.value i+e.project i ((1-(τ:ℝ)) • (p.val t).1 i+(τ:ℝ) • (q.val t).1 i)=_
  simp only [map_add,map_smul,vector,smul_add]
  module

private theorem blend_polynomial (τ : I₁) (p q : Vars) (t : I₁) :
    e.polynomial t (blend τ p q)=(1-(τ:ℝ)) • e.polynomial t p+(τ:ℝ) • e.polynomial t q := by
  change (t:ℝ) • e.poly+e.polyProject ((1-(τ:ℝ)) • (p.val t).2+(τ:ℝ) • (q.val t).2)=_
  simp only [map_add,map_smul,polynomial,smul_add]
  module

private theorem factor_pos (τ : I₁) (r : ℝ) (hr : 0<r) : 0<(1-(τ:ℝ))*r+(τ:ℝ) := by
  by_cases e : (τ:ℝ)=0
  · simpa only [e,sub_zero,one_mul,add_zero] using hr
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr τ.property.2) hr.le) (lt_of_le_of_ne τ.property.1 (Ne.symm e))

private def canonical (h : Raw) : Vars := (fromGenuine e good (toGenuine e good h)).val

private theorem blend_ray (τ : I₁) (h : Raw) (t : I₁) (i : ι) :
    let v := e.vector t h.val i
    let d := (1-(τ:ℝ))*(e.radius i/‖v‖)+(τ:ℝ)
    0<d ∧ e.vector t (blend τ (canonical e good h) h.val) i=d • v := by
  intro v d
  refine ⟨factor_pos τ _ (div_pos (e.pos i) (norm_pos_iff.mpr ((h.property t).1 i))),?_⟩
  rw [blend_vector,(lift_values e good (toGenuine e good h) t).1 i]
  change (1-(τ:ℝ)) • ((e.radius i/‖v‖) • v)+(τ:ℝ) • v=d • v
  rw [smul_smul,← add_smul]

private theorem normalize_ray (v : F) (c R : ℝ) (hc : 0<c) (hv : v≠0) :
    (R/‖c • v‖) • (c • v)=(R/‖v‖) • v := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul]
  congr 1
  field_simp [hc.ne',norm_ne_zero_iff.mpr hv]

/-- Throughout the retraction, evaluation in the actual coefficient and
polynomial fibers agrees exactly with evaluation of the supplied path. -/
theorem realize_blend (τ : I₁) (h : Raw) (t : I₁) :
    e.realize t (blend τ (canonical e good h) h.val)=e.realize t h.val := by
  apply Prod.ext
  · funext i
    obtain ⟨hd,hv⟩ := blend_ray e good τ h t i
    change (e.radius i/‖e.vector t (blend τ (canonical e good h) h.val) i‖) • e.vector t (blend τ (canonical e good h) h.val) i=_
    rw [hv]
    exact normalize_ray _ _ _ hd ((h.property t).1 i)
  · change e.polynomial t (blend τ (canonical e good h) h.val)=e.polynomial t h.val
    rw [blend_polynomial,(lift_values e good (toGenuine e good h) t).2]
    change (1-(τ:ℝ)) • e.polynomial t h.val+(τ:ℝ) • e.polynomial t h.val=_
    rw [← add_smul,sub_add_cancel,one_smul]

def deform (τ : I₁) (h : Raw) : Raw :=
  ⟨blend τ (canonical e good h) h.val,fun t => ⟨fun i => by
    obtain ⟨hd,hv⟩ := blend_ray e good τ h t i
    rw [hv]
    exact smul_ne_zero hd.ne' ((h.property t).1 i),(realize_blend e good τ h t).symm ▸ (h.property t).2⟩⟩

private theorem deform_cont : Continuous (fun z : I₁ × Raw => deform e good z.1 z.2) := by
  apply Continuous.subtype_mk
  have hcan : Continuous (canonical e good) := continuous_subtype_val.comp ((fromGenuine e good).continuous.comp (toGenuine e good).continuous)
  exact blend_cont.comp (continuous_fst.prodMk ((hcan.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_snd)))

theorem deform_zero (h : Raw) : deform e good 0 h=fromGenuine e good (toGenuine e good h) := by
  apply Subtype.ext
  apply Subtype.ext
  ext t : 1
  change (1-((0:I₁):ℝ)) • (canonical e good h).val t+((0:I₁):ℝ) • h.val.val t=_
  rw [show ((0:I₁):ℝ)=0 from rfl,sub_zero,one_smul,zero_smul,add_zero]

theorem deform_one (h : Raw) : deform e good 1 h=h := by
  apply Subtype.ext
  apply Subtype.ext
  ext t : 1
  change (1-((1:I₁):ℝ)) • (canonical e good h).val t+((1:I₁):ℝ) • h.val.val t=_
  rw [show ((1:I₁):ℝ)=1 from rfl,sub_self,zero_smul,one_smul,zero_add]

theorem deform_fixes (τ : I₁) (p : TruePath) : deform e good τ (fromGenuine e good p)=fromGenuine e good p := by
  apply Subtype.ext
  apply Subtype.ext
  ext t : 1
  change (1-(τ:ℝ)) • (fromGenuine e good (toGenuine e good (fromGenuine e good p))).val.val t+
    (τ:ℝ) • (fromGenuine e good p).val.val t=_
  rw [to_from,← add_smul,sub_add_cancel,one_smul]

/-- Equivalence with the true paths from a small good coefficient to the chosen
enlarged endpoint; by `deform_fixes` the homotopy fixes each canonical lift. -/
def fiberEquiv : ContinuousMap.HomotopyEquiv Raw TruePath where
  toFun := toGenuine e good
  invFun := fromGenuine e good
  left_inv := ⟨{
    toFun := fun z => deform e good z.1 z.2
    continuous_toFun := deform_cont e good
    map_zero_left := deform_zero e good
    map_one_left := deform_one e good }⟩
  right_inv := ⟨{
    toFun := fun z => z.2
    continuous_toFun := continuous_snd
    map_zero_left := fun p => (to_from e good p).symm
    map_one_left := fun _ => rfl }⟩

end Endpoint

section Material

open Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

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
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Wk" => weak D raw z m ρ sf θ d ds ε δ C code f

/-- The probe coordinates give a linear retraction for every polynomial
coefficient, recovering its value on every original stress. -/
def compressPoly (x : M) (A : G →L[ℝ] Amb) : Old x →L[ℝ] Nrm x :=
  (Nrm x).orthogonalProjectionOnto.comp (A.comp (originalProbes D.atlas x))

def liftPoly (x : M) (u : Old x →L[ℝ] Nrm x) : G →L[ℝ] Amb :=
  (Nrm x).subtypeL.comp (u.comp (ProbeRetraction.original D x))

@[simp] theorem compress_liftPoly (x : M) (u : Old x →L[ℝ] Nrm x) : compressPoly D x (liftPoly D x u)=u := by
  apply ContinuousLinearMap.ext
  intro v
  change (Nrm x).orthogonalProjectionOnto (u (ProbeRetraction.original D x (originalProbes D.atlas x v)) : Amb)=u v
  rw [original_left,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Implement the endomorphism of the fixed polynomial-coordinate space.
The source-coordinate retraction need not be orthogonal. -/
def polyProjector {J : Type*} [Fintype J] (x : M) : (J → G →L[ℝ] Amb) →L[ℝ] (J → G →L[ℝ] Amb) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a j => liftPoly D x (compressPoly D (f := f) x (a j))
    map_add' := by
      intro a b
      funext j
      apply ContinuousLinearMap.ext
      intro v
      simp [liftPoly,compressPoly,map_add]
    map_smul' := by
      intro c a
      funext j
      apply ContinuousLinearMap.ext
      intro v
      simp [liftPoly,compressPoly,map_smul] }

private def normalProjector (x : M) : EC →L[ℝ] EC :=
  columnCoordinates.comp (((ContinuousLinearMap.compL ℝ FourEnergy Amb Amb) (Nrm x).starProjection).comp energyColumnOperator)

private theorem normalProjector_idem (x : M) (A : EC) : normalProjector (f := f) x (normalProjector (f := f) x A)=normalProjector (f := f) x A := by
  apply projectColumns_fixed
  intro v
  change energyColumnOperator (columnCoordinates ((Nrm x).starProjection.comp (energyColumnOperator A))) v∈Nrm x
  rw [operator_coordinates]
  exact (Nrm x).starProjection_apply_mem _

variable {J : Type*} [Fintype J] (a : J → Frequency (n/20) →₀ ℂ)
local notation "Pol" => (J → G →L[ℝ] Amb)

/-- Good ambient states are tested by the genuine weak Fourier-plus-polynomial
operator on the whole original angular torus of the same slow point. -/
def materialGood (y : Slo) : Set (Arr × Pol) :=
  {v | allFourRankThree v.1 ∧ ∀ θ₀ : Angles,Surjective (indexedOperator (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) D raw z sf ds m ρ θ d δ C ε a y.1 y.2
    (fun i => ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (v.1 i))).toLinearMap)
    (fun j => compressPoly D y.1 (v.2 j)) θ₀)}

local notation "Good" => materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C

variable (e : GlobalPolynomialEndpoint.UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b D raw z sf ds seed m ρ θ d δ C ε)
  («λ₀» : ℝ) (R : OldLine n → M × Icc lo hi → ℝ) (hR : ∀ i y,0<R i y)

/-- Exact endpoint whose polynomial coefficients and physical stress source
are those of the already elected global finite Fourier polynomial. -/
def materialEndpoint (y : Slo) : Endpoint (OldLine n) EC (e.samples → G →L[ℝ] Amb) where
  project := fun _ => normalProjector (f := f) y.1
  polyProject := polyProjector D (f := f) y.1
  value := fun i => R i y • columnCoordinates (seed.columns y.1)
  poly := fun j => liftPoly D y.1 (e.coefficientsAt «λ₀» y.1 y.2 j)
  radius := fun i => R i y
  pos := fun i => hR i y
  norm_value := by
    intro i
    have same : ‖columnCoordinates (seed.columns y.1)‖^2=1 :=
      (energyColumn_norm_sq (seed.columns y.1).toLinearMap).trans (seed.energy y.1)
    have norm : ‖columnCoordinates (seed.columns y.1)‖=1 := by nlinarith [norm_nonneg (columnCoordinates (seed.columns y.1))]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hR i y),norm,mul_one]
  fixes := by
    intro i
    rw [map_smul]
    apply congrArg (fun v : EC => R i y • v)
    apply projectColumns_fixed
    intro v
    rw [operator_coordinates]
    exact seed.normal y.1 v
  fixesPoly := by
    funext j
    change liftPoly D y.1 (compressPoly D y.1 (liftPoly D y.1 _))=_
    rw [compress_liftPoly]
  idem := fun _ => normalProjector_idem _
  idemPoly := by
    intro v
    funext j
    change liftPoly D y.1 (compressPoly D y.1 (liftPoly D y.1 (compressPoly D y.1 (v j))))=_
    rw [compress_liftPoly]

local notation "Ept" => materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
  (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
  (lo := lo) (hi := hi) (f := f) (seed := seed) (e := e) («λ₀» := «λ₀»)

local notation "UnitEpt" => Ept (fun _ _ => 1) (fun _ _ => zero_lt_one)

theorem materialEndpoint_good (hl : e.threshold≤«λ₀») (y : Slo) : ((UnitEpt y).value,(UnitEpt y).poly) ∈ Good e.fourier y := by
  constructor
  · intro i
    change 3≤Module.finrank ℝ (energyColumnEquiv.symm ((1:ℝ) • columnCoordinates (seed.columns y.1))).range
    rw [one_smul]
    rw [columnCoordinates_eval,show energyColumnEquiv.symm (fourEnergyColumns (seed.columns y.1).toLinearMap)=(seed.columns y.1).toLinearMap from
      energyColumnEquiv.symm_apply_apply _]
    exact seed.rank y.1
  · intro angle
    have first : (Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (columnCoordinates (seed.columns y.1)))=seed.normalColumn y.1 := by
      rw [operator_coordinates]
      apply ContinuousLinearMap.ext
      intro v
      exact (Nrm y.1).orthogonalProjectionOnto_mem_subspace_eq_self (seed.normalColumn y.1 v)
    change Surjective (indexedOperator (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z sf ds m ρ θ d δ C ε e.fourier y.1 y.2
      (fun _ => ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator ((1:ℝ) • columnCoordinates (seed.columns y.1)))).toLinearMap)
      (fun j => compressPoly D y.1 (liftPoly D y.1 (e.coefficientsAt «λ₀» y.1 y.2 j))) angle)
    simpa only [one_smul,first,compress_liftPoly] using! e.endpoint_onto «λ₀» hl y.1 y.2 angle

/-- Strong deformation retraction over the chosen original slow point. Both
members of this equivalence use the same threshold, Fourier coefficients and
all original angles. -/
def materialPathEquiv (y : Slo) : ContinuousMap.HomotopyEquiv
    {h : Variables (OldLine n) EC (e.samples → G →L[ℝ] Amb) // (Ept R hR y).Admissible (Good e.fourier y) h}
    {p : C(I₁,Arr × (e.samples → G →L[ℝ] Amb)) // (Ept R hR y).Genuine (Good e.fourier y) p} :=
  Endpoint.fiberEquiv (Ept R hR y) (Good e.fourier y)

/-- Elect one endpoint and use its threshold on the entire slow base. Its
unit-radius value is good at each mark, and every prescribed positive radius
family uses the same polynomial coordinates in the path equivalences. -/
theorem choose_material_path_equivalences
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 11≤n) (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hcut : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hfRef : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ∃ endpoint : GlobalPolynomialEndpoint.UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
        (code := code) (f := f) b D raw z sf ds seed m ρ θ d δ C ε,
        let atPoint (radius : OldLine n → Slo → ℝ) (hr : ∀ i y, 0<radius i y) (y : Slo) :=
          materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
            (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
            (f := f) (seed := seed) (e := endpoint) («λ₀» := endpoint.threshold) radius hr y
        let good (y : Slo) := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C endpoint.fourier y
        (∀ y : Slo, let unit := atPoint (fun _ _ => 1) (fun _ _ => zero_lt_one) y
          (unit.value,unit.poly) ∈ good y) ∧
        Nonempty (∀ (radius : OldLine n → Slo → ℝ) (hr : ∀ i y, 0<radius i y) (y : Slo),
          ContinuousMap.HomotopyEquiv
            {h : Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb) // (atPoint radius hr y).Admissible (good y) h}
            {p : C(I₁,Arr × (endpoint.samples → G →L[ℝ] Amb)) // (atPoint radius hr y).Genuine (good y) p}) := by
  obtain ⟨ε,hε,κ,hκ,geometry,_,mixed,kernel,⟨endpoint⟩⟩ :=
    GlobalPolynomialEndpoint.choose_mixed_uniform_endpoint b D raw z sf ds seed m ρ θ d δ C code g
      hn hf hflag hsite hcut hfRef hinj full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,mixed,kernel,endpoint,?_⟩
  intro atPoint good
  constructor
  · intro y
    exact materialEndpoint_good (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
      (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
      (f := f) (seed := seed) (e := endpoint) («λ₀» := endpoint.threshold) le_rfl y
  · exact ⟨fun radius hr y => materialPathEquiv (b := b) (D := D) (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
      (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) («λ₀» := endpoint.threshold)
      (R := radius) (hR := hr) y⟩

/-- A continuous choice of admissible ambient paths now supplies the exact
small data needed for smoothing. The polynomial is literally zero at time
zero; there is one matrix per label, shared by all angles. -/
theorem bare_of_path_section (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i,Continuous (R i))
    (radEq : ∀ i (y : Slo), R i y=radius i (y.1,y.2.val)) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (h : Slo → Variables (OldLine n) EC (e.samples → G →L[ℝ] Amb)) (cont : Continuous h)
    (section' : ∀ y,(Ept R hR y).Admissible (Good e.fourier y) (h y)) :
    ∃ A : Slo → Arr,SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
      (code := code) D raw z m ρ sf θ d ds ε δ C f radius A := by
  let p (y : Slo) := Endpoint.toGenuine (Ept R hR y) (Good e.fourier y) ⟨h y,section' y⟩
  let A (y : Slo) : Arr := ((p y).val 0).1
  refine ⟨A,⟨?_,?_,?_,?_,?_⟩⟩
  · apply continuous_pi
    intro i
    let c (y : Slo) := (h y).val 0
    have ch : Continuous c := (continuous_eval_const (0:I₁)).comp (continuous_subtype_val.comp cont)
    have hproj := (smooth_immersion_normal_projection (I := IM) f href imm).continuous.comp (continuous_fst (β := Icc lo hi))
    have hin : Continuous (fun y : Slo => projectColumns (Nrm y.1).starProjection ((c y).1 i)) :=
      projectColumns_smooth.continuous.comp (hproj.prodMk (((continuous_apply i).comp continuous_fst).comp ch))
    let v (y : Slo) := R i y • columnCoordinates (seed.columns y.1)+projectColumns (Nrm y.1).starProjection ((c y).1 i)
    have hv : Continuous v := ((rad i).smul ((columnCoordinates.continuous.comp seed.smooth.continuous).comp continuous_fst)).add hin
    have hn (y : Slo) : ‖v y‖≠0 := norm_ne_zero_iff.mpr ((section' y 0).1 i)
    exact ((rad i).div hv.norm hn).smul hv
  · intro y i v
    have fix := (((p y).property.2.2 0).1 i).1
    change projectColumns (Nrm y.1).starProjection (A y i)=A y i at fix
    rw [← fix,projectColumns,operator_coordinates]
    exact (Nrm y.1).starProjection_apply_mem _
  · intro y i
    exact (((p y).property.2.2 0).1 i).2.trans (radEq i y)
  · intro y
    exact (((p y).property.2.2 0).2.2).1
  · intro k
    let y : Slo := (k.1,k.2.2)
    have onto := (((p y).property.2.2 0).2.2).2 k.2.1
    have zpoly := (p y).property.2.1
    change Surjective (indexedOperator (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z sf ds m ρ θ d δ C ε e.fourier y.1 y.2
      (fun i => ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (A y i))).toLinearMap)
      (fun j => compressPoly D y.1 (((p y).val 0).2 j)) k.2.1) at onto
    rw [zpoly] at onto
    intro v
    obtain ⟨Q,hQ⟩ := onto v
    refine ⟨Q,?_⟩
    change originalFourierResidual D raw z sf ds y.1
      (fun i => ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (A y i))).toLinearMap) k.2.1 Q.val=v
    rw [indexedOperator_apply] at hQ
    simpa [angularPolynomialValue,compressPoly] using hQ

/-- A continuous admissible section for the elected endpoint supplies the bare
coefficient family to be smoothed. One such family works for every requested
accuracy, with bounded solves on the same original held kernels. -/
theorem smooth_small_endpoint_of_path_section
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (ord : lo≤hi) (radius : OldLine n → M × ℝ → ℝ)
    (rad : ∀ i, ContMDiff ((𝓘(ℝ,CriticalEmbedding.E n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (radius i))
    (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (paid : ∀ k : PaidMark n M lo hi, Surjective (originalIntegerHeld (I := IM) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε k))
    (h : Slo → Variables (OldLine n) EC (e.samples → G →L[ℝ] Amb)) (cont : Continuous h)
    (section' : ∀ y : Slo,
      (materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
        (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (f := f)
        (seed := seed) (e := e) («λ₀» := e.threshold) (fun i (w : Slo) => radius i (w.1,w.2.val)) positive y).Admissible
        (Good e.fourier y) (h y)) :
    ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
      (code := code) D raw z m ρ sf θ d ds ε δ C f radius A ∧
      ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
        IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧
        ContMDiffOn ((𝓘(ℝ,CriticalEmbedding.E n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Arr) ∞ B O ∧
        (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
        (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
        (∀ (k : PaidMark n M lo hi) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧
          ∃ Q : (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε k).ker,
          (Q : Old k.1)=heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g k (ProbeRetraction.original D k.1 t) ∧
          Wk (B (k.1,k.2.2.val)) k Q=v) := by
  let restricted (i : OldLine n) (y : Slo) := radius i (y.1,y.2.val)
  have restricted_cont (i : OldLine n) : Continuous (restricted i) :=
    (rad i).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨A,hA⟩ := bare_of_path_section (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
    (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (e := e) («λ₀» := e.threshold) (R := restricted)
    (hR := positive) radius restricted_cont (fun _ _ => rfl) href imm h cont section'
  refine ⟨A,hA,?_⟩
  intro η hη
  exact SmallEndpoint.smooth_small_endpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
    (code := code) b D raw z m ρ sf θ d ds ε δ C g f radius A ord hA href imm rad (fun y i => positive i y)
    hf hflag hsite hinner hs paid hη

/-- Elect a smooth measuring solution and its polynomial endpoint before the
radius and path section are given. Each admissible continuous section then
supplies a single bare family and its smooth approximations at all accuracies. -/
theorem choose_smooth_small_endpoint_of_path_section
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 11≤n) (ord : lo≤hi)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hcut : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ∃ endpoint : GlobalPolynomialEndpoint.UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) b D raw z sf ds seed m ρ θ d δ C ε,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
        let proj := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g
        ∀ (radius : OldLine n → M × ℝ → ℝ)
          (rad : ∀ i, ContMDiff ((𝓘(ℝ,CriticalEmbedding.E n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val))
          (h : Slo → Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
          Continuous h → (∀ y : Slo,
            (materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
              (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (f := f)
              (seed := seed) (e := endpoint) («λ₀» := endpoint.threshold)
              (fun i (w : Slo) => radius i (w.1,w.2.val)) positive y).Admissible (good y) (h y)) →
          ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds ε δ C f radius A ∧
            ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
              IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧
              ContMDiffOn ((𝓘(ℝ,CriticalEmbedding.E n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Arr) ∞ B O ∧
              (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
              (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
              (∀ (k : PaidMark n M lo hi) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                (Q : Old k.1)=proj k (ProbeRetraction.original D k.1 t) ∧
                (weak D raw z m ρ sf θ d ds ε δ C code f) (B (k.1,k.2.2.val)) k Q=v) := by
  obtain ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,paid,⟨endpoint⟩⟩ :=
    GlobalPolynomialEndpoint.choose_mixed_uniform_endpoint_with_smooth_solution
      b D raw z sf ds seed m ρ θ d δ C code g hn hf hflag hsite hcut href imm full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,mixed,kernel,endpoint,?_⟩
  intro good held proj radius rad positive h cont admissible
  exact smooth_small_endpoint_of_path_section (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
    (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) g ord radius rad positive href imm
    hf hflag hsite hcut hs paid h cont admissible

end Material

#print axioms Endpoint.fiberEquiv
#print axioms materialEndpoint_good
#print axioms materialPathEquiv
#print axioms choose_material_path_equivalences
#print axioms bare_of_path_section
#print axioms smooth_small_endpoint_of_path_section
#print axioms choose_smooth_small_endpoint_of_path_section

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

