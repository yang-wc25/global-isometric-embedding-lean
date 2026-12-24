import CriticalEmbedding.Coefficients.NativeElectionRadialRoomTrace
import CriticalEmbedding.Feedback.Neon2TwoPartitionJointStrata

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 1: Arbitrary-Halo Room & Lattice Count (`enlarged_cluster_grid_count_any_halo`) -/

/-! ## Section 3: Self-Contained Material-Center Determinant Conversion & Mixed Test Pricing -/

section MaterialCenterPricing

private theorem twoPartition_graph_to_material_grid_det_price
    {n q : ℕ} {S : Type} {F Idx : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker) (window : Set (S →L[ℝ] CriticalEmbedding.E q))
    (compact : IsCompact window) (pivots : ∀ B ∈ window, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ B ∈ window, ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l => rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee * |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let rows := fun (B : S →L[ℝ] CriticalEmbedding.E q) (i : Idx) =>
    rankQKernelGraph base B (registeredRows i)
  have reg : ContinuousOn (fun B => ‖rows B‖) window := by
    apply ContinuousOn.norm
    apply continuousOn_pi.mpr
    intro l B hB
    have inv := ((pivots B hB).contDiffAt_map_inverse (n := ∞)).comp B
      (rankQBlockA_contDiff base).contDiffAt
    have smooth : ContDiffAt ℝ ∞ (rankQKernelGraph base) B := by
      unfold rankQKernelGraph
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp (inv.clm_comp (rankQBlockN_contDiff base).contDiffAt))
    exact (smooth.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨bound, hbound⟩ := compact.bddAbove_image reg
  let boundPos := max 0 bound
  let A := fun (v : Idx → F) =>
    (fun i k => (basis.coord k).toContinuousLinearMap (v i) : Matrix Idx Idx ℝ)
  let T : Matrix Idx Idx ℝ := fun k l => dual.repr (registeredDual l) k
  have continuousPrice : Continuous (fun v : Idx → F => |(A v).det * T.det|) := by
    apply Continuous.abs
    apply Continuous.mul _ continuous_const
    simp only [A, Matrix.det_apply']
    fun_prop
  obtain ⟨price, cap⟩ := (isCompact_closedBall (0 : Idx → F) boundPos).bddAbove_image
    continuousPrice.continuousOn
  refine ⟨max 1 price, le_max_left _ _, ?_⟩
  intro B hB frame ξ
  have orth : base.rangeᗮ = ⊥ := by simp [show base.range = ⊤ from LinearMap.range_eq_top.mpr onto]
  have inKernel (l : Idx) : rows B l ∈ B.ker := by
    apply (rankQKernelGraph_mem_ker_iff base B (pivots B hB) (registeredRows l)).mpr
    apply Subtype.ext
    have vanishes := orth.le (rankQSchur base B (registeredRows l)).property
    simpa using vanishes
  let coords := fun l => frame ⟨rows B l, inKernel l⟩
  have actualNorm : ‖rows B‖ ≤ boundPos := (hbound ⟨B, hB, rfl⟩).trans (le_max_right _ _)
  have close : coords ∈ Metric.closedBall (0 : Idx → F) boundPos := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left 0 bound)]
    intro l
    change ‖frame ⟨rows B l, inKernel l⟩‖ ≤ _
    rw [frame.norm_map]
    exact (norm_le_pi_norm (rows B) l).trans actualNorm
  let cols := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have repr (l : Idx) : rows B l = ∑ k, A coords l k • (frame.symm (basis k) : S) := by
    have exp := congrArg cols (basis.sum_repr (coords l)).symm
    have ret : cols (coords l) = rows B l :=
      congrArg (fun x : B.ker => (x : S)) (frame.symm_apply_apply ⟨rows B l, inKernel l⟩)
    rw [ret, map_sum] at exp
    simpa only [A, map_smul] using exp
  have dualRepr (l : Idx) : registeredDual l = ∑ k, T k l • dual k := (dual.sum_repr _).symm
  have det := nativeRegisteredPencilMatrix_change j dual registeredDual
    (fun l => (frame.symm (basis l) : S)) (rows B) (A coords) T repr dualRepr ξ
  rw [materialGridCenterMatrix_registered]
  change |(nativeRegisteredPencilMatrix j registeredDual (rows B) ξ).det| ≤ _
  rw [det, abs_mul]
  exact mul_le_mul_of_nonneg_right ((cap ⟨coords, close, rfl⟩).trans (le_max_right _ _)) (abs_nonneg _)

private theorem twoPartition_graph_tube_det_price
    {n q : ℕ} {S : Type} {F Idx : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker)
    (nominal shell : Set (S →L[ℝ] CriticalEmbedding.E q)) (small : nominal ⊆ shell)
    (compact : IsCompact shell) (radius : ℝ) (positive : 0 < radius)
    (pivots : ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a radius, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a (radius / 2),
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l => rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee * |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  have compactNominal : IsCompact (closure nominal) :=
    compact.of_isClosed_subset isClosed_closure (closure_minimal small compact.isClosed)
  let balls := fun a : nominal => Metric.ball a.val (radius / 2)
  have covers : closure nominal ⊆ ⋃ a : nominal, balls a := by
    intro y hy
    obtain ⟨a, ha, nearby⟩ := Metric.mem_closure_iff.mp hy (radius / 2) (half_pos positive)
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, by simpa only [balls, Metric.mem_ball, dist_comm] using nearby⟩
  obtain ⟨centers, covered⟩ := compactNominal.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) covers
  have pay (a : nominal) := twoPartition_graph_to_material_grid_det_price j dual registeredDual basis
    base onto registeredRows (Metric.closedBall a.val radius) (isCompact_closedBall _ _)
    (pivots a.val a.property)
  choose cost one convertRows using pay
  let fee := 1 + ∑ a ∈ centers, cost a
  have nonnegative : 0 ≤ ∑ a ∈ centers, cost a := Finset.sum_nonneg fun a _ => zero_le_one.trans (one a)
  refine ⟨fee, by dsimp only [fee]; linarith only [nonnegative], ?_⟩
  intro a ha B hB frame ξ
  obtain ⟨c, hc, ac⟩ := mem_iUnion₂.mp (covered (subset_closure ha))
  have full : B ∈ Metric.closedBall c.val radius := by
    change dist B c.val ≤ radius
    have d₁ : dist B a ≤ radius / 2 := hB
    have d₂ : dist a c.val < radius / 2 := ac
    linarith only [dist_triangle B a c.val, d₁, d₂]
  have cap : cost c ≤ fee := by
    have sub := Finset.single_le_sum (s := centers) (f := cost) (fun p _ => zero_le_one.trans (one p)) hc
    dsimp only [fee]
    linarith only [sub]
  exact (convertRows c B full frame ξ).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _))

private theorem twoPartition_registered_material_center_price
    {n : ℕ} {M : Type u} {S : Type} {A F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p - n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ (E n)}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k + 1) × CriticalEmbedding.E p)}
    {angular : A → E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k + 1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B - outputOrbitShape (i.shape packet) z‖ ≤ r / 2 →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l => rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee * |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z => C z.val) '' T.window cell
  let shell := C '' Z
  have contains : image ⊆ shell := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  have compact : IsCompact shell :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N := CriticalEmbedding.E h))).image_of_continuousOn
      boundedNominals
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a r) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z, hz, rfl⟩ := ha
    obtain ⟨_, _, _, _, _, _, pivot⟩ := windows cell
    exact (pivot (z.val, (B, jet z.val)) ⟨z, hz, by simp [T.positive.le],
      by simpa only [Metric.mem_closedBall, dist_eq_norm, C] using close, by simp [jet, T.positive.le]⟩).1
  obtain ⟨fee, one, bound⟩ := twoPartition_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact r T.positive guards
  exact ⟨fee, one, fun z hz B close => bound (C z.val) ⟨z, hz, rfl⟩ B
    (by simpa only [Metric.mem_closedBall, dist_eq_norm, C] using close)⟩

private theorem twoPartition_nominal_onto_of_live_kernel
    {S : Type} {F Idx : Type*} {h : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype Idx]
    {base B : S →L[ℝ] CriticalEmbedding.E h}
    (nominal : Basis Idx ℝ base.ker) (fixed : Basis Idx ℝ F) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (onto : Function.Surjective B) : Function.Surjective base := by
  have nullity : Module.finrank ℝ base.ker = Module.finrank ℝ B.ker :=
    (Module.finrank_eq_card_basis nominal).trans
      ((Module.finrank_eq_card_basis fixed).symm.trans frame.toLinearEquiv.finrank_eq.symm)
  have nominalRank := base.toLinearMap.finrank_range_add_finrank_ker
  have liveRank := B.toLinearMap.finrank_range_add_finrank_ker
  have full : B.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [full, finrank_top] at liveRank
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

private theorem twoPartition_four_occurrences_mass {Letter : Type*} [DecidableEq Letter]
    (sign : Fin 4 → Fin 3) (letters : Fin 4 → Letter) :
    let word := quarticOccurrenceWord sign letters
    (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 := by
  classical
  intro word
  let term := fun (a : Letter) (i : Fin 4) =>
    if letters i = a then (quarticOccurrenceSign (sign i) : ℝ) else 0
  have evaluate (a : Letter) : (word a : ℝ) = ∑ i : Fin 4, term a i := by
    simp only [word, quarticOccurrenceWord, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Int.cast_sum, term]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have each (i : Fin 4) : ∑ a ∈ word.support, |term a i| ≤ 1 := by
    have one : |(quarticOccurrenceSign (sign i) : ℝ)| ≤ 1 := by
      generalize sign i = sg
      fin_cases sg <;> norm_num [quarticOccurrenceSign]
    have value (a : Letter) : |term a i| =
        if letters i = a then |(quarticOccurrenceSign (sign i) : ℝ)| else 0 := by
      by_cases same : letters i = a <;> simp [term, same]
    simp_rw [value]
    by_cases present : letters i ∈ word.support
    · simpa [present] using one
    · simp [present]
  calc
    _ ≤ ∑ a ∈ word.support, ∑ i : Fin 4, |term a i| := by
      apply Finset.sum_le_sum
      intro a _
      rw [evaluate]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4, ∑ a ∈ word.support, |term a i| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => each i
    _ = 4 := by norm_num

/-- Half-radius restriction of `OriginalTerminalTemplates` (namespace-local copy avoiding duplicate
declaration conflicts with `CriticalEmbedding.lean`). -/
def twoPartitionHalfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (positive : 0 < r) :
    OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) (r / 2) where
  rooms := book.rooms
  cover := book.cover
  margin := fun i side room => (half_le_self positive.le).trans (book.margin i side room)
  template := fun i side room =>
    (book.template i side room).smaller (r / 2) (half_pos positive) (half_le_self positive.le)

/-- Physical sheet frequency reading from the full cubature node (namespace-local copy). -/
def twoPartitionMomentFrequency
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    {i : L} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) radius xm}
    {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : E n)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1)
    (node : radialMomentBody arity) : StrongDual ℝ (E n) :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark, reading.frozen.action) z₀
  (1 + radius * (u.2 + 1 / 2)) • reading.live.directionAt (book := cbk) jet radius u.1

theorem twoPartitionMomentFrequency_measurable
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    {i : L} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) radius xm}
    {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : E n) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1) :
    Measurable (twoPartitionMomentFrequency reading z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

/-- Isometric trivialization of the live kernel at a window point (namespace-local copy). -/
def twoPartitionActualKernelCoords
    {n h : ℕ} {M : Type u} {S : Type} {K : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F₁ : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ₁ : ℝ}
    {N₁ : NormalMeanChart S h F₁ e σ₁} {y : E n}
    {ν : K → ∀ k, Measure (NativeMarkSource 96 k)}
    {sets : K → ∀ k, Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom ν sets N₁ y) (z₀ : E n) (hz : z₀ ∈ P.window) :
    (N₁.row z₀).ker ≃ₗᵢ[ℝ] E n :=
  let dim : Module.finrank ℝ (N₁.row z₀).ker = n :=
    (P.menu z₀ hz).coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  ((stdOrthonormalBasis ℝ (N₁.row z₀).ker).reindex (finCongr dim)).repr

/-- Material-center determinant sublevel bound on a pair of original Haar sheets (namespace-local
replica of `registered_material_moment_word_cost`, avoiding importing `CriticalEmbedding.lean`). -/
theorem twoPartition_registered_material_moment_word_cost
    {n : ℕ} {M : Type u} {L : Type v} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    let Idx := Σ i : L, Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h : ℝ,
        0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := (r / 2) * h ^ par.β
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i₁ i₂ : L} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => nativeSamplingUnitBall k)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => nativeSamplingUnitBall k)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (transport : StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
        ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (fine : Letter → Bool),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 → ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let wave := fun t : Bool => if t then h ^ (blockExponent stage + 2 * par.β) else h ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ (E n),
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀, openThreshold, order, dimension, po, pd, positive, registeredDual, rows, charged⟩ :=
    OriginalTerminalTemplates.registered_room_pair_cost
      (book := twoPartitionHalfRadius cbk rp) (anchors := bank)
      (fun i side room => (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r / 2) (half_pos rp) (half_le_self rp.le))
      (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _)
      (half_pos rp) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁ - outputOrbitShape (u.2.2.1.val.shape (fun p =>
            nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
              B spray parameter (fun a x => (fields.2.1 a x).2) (chart u.1) j₀ (Prod.fst p))) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l => rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee, hfee, works⟩ := twoPartition_registered_material_center_price (templ u)
        (windows _ _ _) u.2.2.2 full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz => hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee, hfee, fun w hw B₁ close _ => works w hw B₁ close⟩
    · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
        (full (twoPartition_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1 + ∑ u : Idx, cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s := Finset.univ) (f := cost)
      (fun v _ => zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ => zero_le_one.trans (one u))
  refine ⟨ε₀, openThreshold, order, dimension, po, pd, positive, ?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee, hfee, paid⟩ := charged inverseBound (conversion * gain) hi (mul_nonneg nn hg)
  refine ⟨fee, hfee, ?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine _mass a ha b hb _distinct
    wave coeff raw₁ raw₂ angle₁ angle₂ f₁ f₂ frame shift
  let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
  let ρ₀ := h ^ (2 * par.β)
  have hCoeffFloor (l : Letter) (hl : l ∈ word.support) : ρ₀ ≤ |coeff l| := by
    have hml : (1 : ℝ) ≤ |(word l : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hl)
    dsimp only [coeff, wave, ρ₀]
    cases fine l
    · have hdiv : h ^ (blockExponent stage + 2 * par.β) / h ^ (blockExponent stage) = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      simp only [Bool.false_eq_true, ↓reduceIte, hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hml
    · simp only [↓reduceIte, div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact (Real.rpow_le_one hp.le hs (by linarith only [par.beta_pos])).trans hml
  have paidPair := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (hCoeffFloor a ha) (hCoeffFloor b hb)
  let event : Set ((nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
      (originalCutoffBody atlas chart i₁)) a => nativeSamplingUnitBall a) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
    (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
      (originalCutoffBody atlas chart i₂)) a => nativeSamplingUnitBall a) (R₂.packet.sheet k) (R₂.packet.arity k))) :=
    {u |
      let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + ((1 + radius * (u₁.2 + 1 / 2)) * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
          ((1 + radius * (u₂.2 + 1 / 2)) * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1))).det| ≤
        (conversion * gain) * ρ₀ ^ n * h ^ par.η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have hPowEq : (conversion * gain) * ρ₀ ^ n * h ^ par.η = (conversion * gain) * h ^ par.detLoss := by
    dsimp only [ρ₀, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
    congr 2 <;> ring
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have sameEv : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    simp only [event, Set.mem_preimage, Set.mem_setOf_eq, Prod.map_apply, f₁, f₂, smul_smul,
      mul_comm (coeff a), mul_comm (coeff b), hPowEq, key₁, key₂, Function.comp_apply]
  have original : ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
      {x | |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} ≤
      ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
        (fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)) := by
    rw [sameEv]
    exact proj.trans (mul_le_mul_of_nonneg_left paidPair
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark, A.live.action), A.live.inCore, A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁ - (A.live.nominalJetPair (twoPartitionHalfRadius cbk rp)).1‖ ≤ r / 2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow
    (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi fun i =>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i)))).1
  letI : IsFiniteMeasure (radialMomentHaar arity₁) := finite arity₁
  letI : IsFiniteMeasure (radialMomentHaar arity₂) := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift + coeff a • f₁ draw.1 + coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain * h ^ par.detLoss at bad
  calc
    _ ≤ cost idx * |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion * (gain * h ^ par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

/-- Pairwise mixed-test pricing for arbitrary letter type `Letter` (namespace-local replica of
`OriginalTerminalTemplates.Anchors.charged_mixed_test_price`). -/
theorem twoPartition_charged_mixed_test_price
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀ ^ (par.η / 2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a, OriginalSpatialSiteRoom (h := qFrame) site (own a) j₀ met
        (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => nativeSamplingUnitBall k))
        ((r / 2) * h₀ ^ par.β) (anchor a))
      (trace : ∀ a, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R a) true)
      (sheet : ∀ a, Fin (R a).packet.count) (arity : ∀ a, Fin (R a).packet.count → ℕ)
      (shape : ∀ a, (R a).packet.arity = fun j => arity a j + 1) (fine : Letter → Bool)
      (centers : Letter → E n) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a => (R a).packet.window) halo
      let ref := fun a k => (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k => if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) => chartRead a k
          (twoPartitionMomentFrequency ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) (arity k) (shape k) t)
        else fun _ => 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := twoPartitionActualKernelCoords (R a).packet (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ (E n),
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift + coeff a • freq a a t.1 + coeff b • freq a b t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal *
                (radialOtherSheetMass (arity b) (sheet b)).toReal) *
                (fee * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  obtain ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, purchase⟩ :=
    twoPartition_registered_material_moment_word_cost rp bank dual basis windows smoothShape spatial
  refine ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, ?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee, costPos, paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee, costPos, ?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine
    centers halo coord zone ref idv chartRead freq sg letters tested word wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a, ha, b, hb, distinct, va, ?_⟩
  intro frame
  refine ⟨?_, ?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq, whereRead, ↓reduceIte] using
        (chartRead a k).continuous.measurable.comp
          (twoPartitionMomentFrequency_measurable
            ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq, whereRead, ↓reduceIte] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) => (0 : StrongDual ℝ (E n))))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      simp only [distinct, ↓reduceIte]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ (E n))).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (twoPartition_four_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq, if_pos va, if_pos vb, chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply,
      twoPartitionMomentFrequency, map_smul] using raw

/-- Half-`β` feedback parameter sharing the same `η` and `stage` (`β' = par.β / 2`), used to
purchase radial rooms at sampling radius `(r / 2) * h ^ (par.β / 2)` so Band-1's transport ratio
`(d₁ / w₁) / gap ≈ h ^ (par.β / 2) → 0` while every ordinary and mixed LLL failure bound stays
strictly tighter than at `par.β`. -/
def halfBetaFeedbackPar {n stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    PhysicalFeedbackParameters n stage where
  β := par.β / 2
  η := par.η
  beta_pos := half_pos par.beta_pos
  eta_pos := par.eta_pos
  fine_width := by have := par.fine_width; linarith only [this, par.beta_pos]
  determinant_loss := by
    have := par.determinant_loss
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [this, hn, par.beta_pos]

/-- Half-`β` sampling-radius (`(r / 2) * h ^ (par.β / 2)`) companion to
`twoPartition_registered_material_moment_word_cost`, keeping the exact two-band determinant
threshold `gain * h ^ par.detLoss` and the same (or tighter) LLL pair cost. -/
theorem twoPartition_registered_material_moment_word_cost_halfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    let Idx := Σ i : L, Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h : ℝ,
        0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := (r / 2) * h ^ (par.β / 2)
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i₁ i₂ : L} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => nativeSamplingUnitBall k)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => nativeSamplingUnitBall k)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (transport : StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
        ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (fine : Letter → Bool),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 → ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let wave := fun t : Bool => if t then h ^ (blockExponent stage + 2 * par.β) else h ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ (E n),
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀, openThreshold, order, dimension, po, pd, positive, registeredDual, rows, charged⟩ :=
    OriginalTerminalTemplates.registered_room_pair_cost
      (book := twoPartitionHalfRadius cbk rp) (anchors := bank)
      (fun i side room => (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r / 2) (half_pos rp) (half_le_self rp.le))
      (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _)
      (half_pos rp) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁ - outputOrbitShape (u.2.2.1.val.shape (fun p =>
            nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
              B spray parameter (fun a x => (fields.2.1 a x).2) (chart u.1) j₀ (Prod.fst p))) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l => rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee, hfee, works⟩ := twoPartition_registered_material_center_price (templ u)
        (windows _ _ _) u.2.2.2 full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz => hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee, hfee, fun w hw B₁ close _ => works w hw B₁ close⟩
    · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
        (full (twoPartition_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1 + ∑ u : Idx, cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s := Finset.univ) (f := cost)
      (fun v _ => zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ => zero_le_one.trans (one u))
  refine ⟨ε₀, openThreshold, order, dimension, po, pd, positive, ?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee, hfee, paid⟩ := charged inverseBound (conversion * gain) hi (mul_nonneg nn hg)
  refine ⟨fee, hfee, ?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine _mass a ha b hb _distinct
    wave coeff raw₁ raw₂ angle₁ angle₂ f₁ f₂ frame shift
  let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
  let ρ₀ := h ^ (2 * par.β)
  have hCoeffFloor (l : Letter) (hl : l ∈ word.support) : ρ₀ ≤ |coeff l| := by
    have hml : (1 : ℝ) ≤ |(word l : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hl)
    dsimp only [coeff, wave, ρ₀]
    cases fine l
    · have hdiv : h ^ (blockExponent stage + 2 * par.β) / h ^ (blockExponent stage) = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      simp only [Bool.false_eq_true, ↓reduceIte, hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hml
    · simp only [↓reduceIte, div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact (Real.rpow_le_one hp.le hs (by linarith only [par.beta_pos])).trans hml
  have paidPair := paid stage (halfBetaFeedbackPar par) h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂
    transport hTransport shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (hCoeffFloor a ha) (hCoeffFloor b hb)
  have hPaidMono : fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * (halfBetaFeedbackPar par).η -
      2 * (dimension : ℝ) * (halfBetaFeedbackPar par).β) ≤
      fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β) := by
    apply mul_le_mul_of_nonneg_left _ hfee.le
    apply Real.rpow_le_rpow_of_exponent_ge hp hs
    have hdimNN : (0 : ℝ) ≤ (dimension : ℝ) := Nat.cast_nonneg dimension
    change min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β ≤
      min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * (par.β / 2)
    nlinarith only [hdimNN, par.beta_pos]
  let event : Set ((nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
      (originalCutoffBody atlas chart i₁)) a => nativeSamplingUnitBall a) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
    (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
      (originalCutoffBody atlas chart i₂)) a => nativeSamplingUnitBall a) (R₂.packet.sheet k) (R₂.packet.arity k))) :=
    {u |
      let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + ((1 + radius * (u₁.2 + 1 / 2)) * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
          ((1 + radius * (u₂.2 + 1 / 2)) * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1))).det| ≤
        (conversion * gain) * ρ₀ ^ n * h ^ (halfBetaFeedbackPar par).η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have hPowEq : (conversion * gain) * ρ₀ ^ n * h ^ (halfBetaFeedbackPar par).η =
      (conversion * gain) * h ^ par.detLoss := by
    dsimp only [ρ₀, halfBetaFeedbackPar, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
    congr 2 <;> ring
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have sameEv : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    simp only [event, Set.mem_preimage, Set.mem_setOf_eq, Prod.map_apply, f₁, f₂, smul_smul,
      mul_comm (coeff a), mul_comm (coeff b), hPowEq, key₁, key₂, Function.comp_apply]
  have original : ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
      {x | |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} ≤
      ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
        (fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)) := by
    rw [sameEv]
    exact proj.trans (mul_le_mul_of_nonneg_left (paidPair.trans hPaidMono)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark, A.live.action), A.live.inCore, A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁ - (A.live.nominalJetPair (twoPartitionHalfRadius cbk rp)).1‖ ≤ r / 2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow
    (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi fun i =>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i)))).1
  letI : IsFiniteMeasure (radialMomentHaar arity₁) := finite arity₁
  letI : IsFiniteMeasure (radialMomentHaar arity₂) := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift + coeff a • f₁ draw.1 + coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain * h ^ par.detLoss at bad
  calc
    _ ≤ cost idx * |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion * (gain * h ^ par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

/-- Half-`β` sampling-radius (`(r / 2) * h₀ ^ (par.β / 2)`) companion to
`twoPartition_charged_mixed_test_price`. -/
theorem twoPartition_charged_mixed_test_price_halfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀ ^ (par.η / 2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a, OriginalSpatialSiteRoom (h := qFrame) site (own a) j₀ met
        (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => nativeSamplingUnitBall k))
        ((r / 2) * h₀ ^ (par.β / 2)) (anchor a))
      (trace : ∀ a, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R a) true)
      (sheet : ∀ a, Fin (R a).packet.count) (arity : ∀ a, Fin (R a).packet.count → ℕ)
      (shape : ∀ a, (R a).packet.arity = fun j => arity a j + 1) (fine : Letter → Bool)
      (centers : Letter → E n) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a => (R a).packet.window) halo
      let ref := fun a k => (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k => if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) => chartRead a k
          (twoPartitionMomentFrequency ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) (arity k) (shape k) t)
        else fun _ => 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := twoPartitionActualKernelCoords (R a).packet (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ (E n),
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift + coeff a • freq a a t.1 + coeff b • freq a b t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal *
                (radialOtherSheetMass (arity b) (sheet b)).toReal) *
                (fee * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  obtain ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, purchase⟩ :=
    twoPartition_registered_material_moment_word_cost_halfRadius rp bank dual basis windows smoothShape spatial
  refine ⟨ε₀, opened, order, dimension, orderPos, dimensionPos, positive, ?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee, costPos, paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee, costPos, ?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine
    centers halo coord zone ref idv chartRead freq sg letters tested word wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a, ha, b, hb, distinct, va, ?_⟩
  intro frame
  refine ⟨?_, ?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq, whereRead, ↓reduceIte] using
        (chartRead a k).continuous.measurable.comp
          (twoPartitionMomentFrequency_measurable
            ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq, whereRead, ↓reduceIte] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) => (0 : StrongDual ℝ (E n))))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      simp only [distinct, ↓reduceIte]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ (E n))).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (twoPartition_four_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq, if_pos va, if_pos vb, chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply,
      twoPartitionMomentFrequency, map_smul] using raw

end MaterialCenterPricing


end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
