import CriticalEmbedding.Feedback.RegisteredPaidAngularCover

/-! At the owner center the reader is not a separate entry in the budget.
The right slot of the restricted physical metric represents every signed
test on the actual kernel.  Normalize this slot by the available physical
unit stress, not by a post-selected basis price. -/
noncomputable section
open Set Function Metric Filter Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace ENNReal NNReal
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {n k : ℕ}

private theorem registered_reader_norm
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : U →L[ℝ] W) {K : ℝ} (hk : 0 < K) (one : ∀ x, ‖x‖ ≤ 1 → ‖L x‖ ≤ K) :
    ‖L‖ ≤ K := by
  apply L.opNorm_le_bound hk.le
  intro x
  by_cases eq : x = 0
  · simp [eq]
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr eq
  have bound := one (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_le_iff₀ pos] at bound
  exact bound.trans_eq (mul_comm _ _)

/-- The test is on physical covectors with the chosen true normalization:
for every nonzero kernel vector it may exhibit any positive rescaling to
one of the already tested stresses. No symmetry of the chart metric. -/
theorem registered_physical_signed_floor
    {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    (N : NormalMeanChart S k F e σ) (y : N.domain)
    (met : S ≃L[ℝ] StrongDual ℝ S) (fixed : N.metric y.val = met)
    {s d : ℕ} (H : Fin s → StrongDual ℝ S)
    (frame : (N.row y.val).ker ≃ₗᵢ[ℝ] E d) (U price : ℝ) (pos : 0 < U) (paid : 0 < price)
    (test : ∀ v : S, v ∈ (N.row y.val).ker → v ≠ 0 →
      ∃ a > (0:ℝ), ‖a • v‖ ≤ U ∧ ∃ j, price ≤ H j (a • v)) :
    ∀ u : E d, ‖u‖ = 1 → ∃ j, price / ((1 + ‖met.toContinuousLinearMap‖)*U) ≤
      inner ℝ (frame (N.projectMean y.val y.property (H j))) u := by
  let W := (N.row y.val).ker
  let A : W →L[ℝ] StrongDual ℝ W :=
    (met.toContinuousLinearMap.bilinearComp W.subtypeL W.subtypeL).flip
  have injective : Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    by_contra ne
    have nz : v.val ≠ 0 := fun eq => ne (Subtype.ext eq)
    have van : met v.val v.val = 0 := congrArg (fun φ : StrongDual ℝ W => φ v) zero
    rw [←fixed] at van
    exact (N.positive _ y.property _ nz).ne' van
  have rank : Module.finrank ℝ W = Module.finrank ℝ (StrongDual ℝ W) :=
    (InnerProductSpace.toDual ℝ W).toLinearEquiv.finrank_eq
  have onto : Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp injective
  intro u unit
  let φ : StrongDual ℝ W := (InnerProductSpace.toDual ℝ (E d) u).comp
    frame.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨v,hv⟩ := onto φ
  have read (w : W) : met w.val v.val = inner ℝ (frame w) u :=
    (congrArg (fun ψ : StrongDual ℝ W => ψ w) hv).trans (real_inner_comm (frame w) u)
  let w := frame.symm u
  have hit : met w.val v.val = 1 := by
    rw [read,show frame w = u from frame.apply_symm_apply u,real_inner_self_eq_norm_sq,unit,one_pow]
  have nonzero : v.val ≠ 0 := by
    intro zero
    rw [zero,map_zero] at hit
    exact zero_ne_one hit
  obtain ⟨a,ha,cap,j,good⟩ := test v.val v.property nonzero
  have wn : ‖w.val‖ = 1 := (frame.symm.norm_map u).trans unit
  have scaled : met w.val (a • v.val) = a := by rw [map_smul,smul_eq_mul,hit,mul_one]
  have cost : 0 < 1 + ‖met.toContinuousLinearMap‖ := by positivity
  have small : a ≤ (1 + ‖met.toContinuousLinearMap‖)*U := by
    have wp : ‖met w.val‖ ≤ 1 + ‖met.toContinuousLinearMap‖ := by
      have h := met.toContinuousLinearMap.le_opNorm w.val
      rw [wn,mul_one] at h
      exact h.trans (le_add_of_nonneg_left zero_le_one)
    calc
      a = ‖met w.val (a • v.val)‖ := by rw [scaled,Real.norm_eq_abs,abs_of_pos ha]
      _ ≤ ‖met w.val‖*‖a • v.val‖ := (met w.val).le_opNorm _
      _ ≤ _ := mul_le_mul wp cap (norm_nonneg _) cost.le
  rw [map_smul,smul_eq_mul] at good
  have hp : 0 < H j v.val := pos_of_mul_pos_right (paid.trans_le good) ha.le
  refine ⟨j,?_⟩
  have paired := N.projectMean_pair_kernel y.property (H j) v
  rw [fixed] at paired
  rw [←read,paired,div_le_iff₀ (mul_pos cost pos),mul_comm]
  exact good.trans (mul_le_mul_of_nonneg_right small hp.le)

/-- Pay both center hypotheses of the measured template on a single fibre.
The graph here is only the auxiliary center reader. The consumer still
builds its regular chart on the whole paid room, not just the singleton. -/
theorem registered_true_template_center
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < met q q)
    (fee bound U M₀ physical : ℝ) (hu : 0 < U) (hp : 0 < physical) :
    let γ := physical / ((1 + ‖met.toContinuousLinearMap‖)*U)
    0 < γ ∧ ∃ B > (0:ℝ), ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
      [IsManifold 𝓘(ℝ,E n) ∞ M] {F : M → E (criticalDim n)}
      {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} (N : NormalMeanChart S k F e σ) (y : N.domain),
      N.metric y.val = met → ‖N.row y.val‖ ≤ fee →
      (∃ A : E k →L[ℝ] S, (N.row y.val).comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound) →
      ∀ {s m : ℕ} (slots : Fin m ≃ Fin s) (H : Fin s → StrongDual ℝ S),
      (∀ j, ‖H j‖ ≤ M₀) →
      (∀ v : S, v ∈ (N.row y.val).ker → v ≠ 0 →
        ∃ a > (0:ℝ), ‖a • v‖ ≤ U ∧ ∃ j, physical ≤ H j (a • v)) →
      ∃ (old : KernelAtlasChart N.row (N.row y.val).ker y.val)
        (_ : y.val ∈ old.domain) (c : ℕ) (reader : (N.row y.val).ker ≃L[ℝ] E c),
      let raw₀ := fun _ : Fin m ↦
        ((fun j ↦ H (slots j)),nativeMeanGraphRead N old reader y.val,(1:ℝ),(1:ℝ))
      ‖raw₀‖ ≤ B ∧ ∀ i : Fin m, ∀ u : E c, ‖u‖ = 1 →
        let p := raw₀ i
        ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u := by
  intro γ
  obtain ⟨K,hK,η,hη,_,priced⟩ :=
    registered_projected_column_tolerance (V:=E k) met positive fee bound 1 0 1 le_rfl one_pos
  let B := max 1 (max M₀ K)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨div_pos hp (mul_pos (by positivity) hu),B,zero_lt_one.trans_le hb,?_⟩
  intro M _ _ _ _ F e σ N y fixed row right s m slots H boundH test
  have single : ({y.val} : Set (E n)) ⊆ N.domain := singleton_subset_iff.mpr y.property
  have center : y.val ∈ ({y.val} : Set (E n)) := mem_singleton _
  obtain ⟨old,_,projected,_,inside⟩ :=
    freshRadial_kernel_room N {y.val} single center (by
      intro z hz
      have e₀ : z = y.val := hz
      subst z
      rw [sub_self,norm_zero]
      norm_num)
  let frame := (stdOrthonormalBasis ℝ (N.row y.val).ker).repr
  let read := nativeMeanGraphRead N old frame.toContinuousLinearEquiv y.val
  have exactRead (h : StrongDual ℝ S) :
      read h = frame (N.projectMean y.val y.property h) := by
    change frame (old.coordinates (N.projectMean y.val y.property h : S)) = _
    rw [projected,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have base := (priced (N.row y.val) (N.row y.val) row row right right
    (by rw [sub_self,norm_zero]; exact hη.le)).2
  have price : ‖read‖ ≤ K := by
    refine registered_reader_norm read hK ?_
    intro h hh
    rw [exactRead,frame.norm_map]
    change ‖metricKernelProjection (N.metric y.val) (N.row y.val) ((N.metric y.val).symm h)‖ ≤ K
    rw [fixed]
    exact (base h h hh (by rw [sub_self,norm_zero,zero_mul])).1
  refine ⟨old,inside center,_,frame.toContinuousLinearEquiv,?_⟩
  intro raw₀
  constructor
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hb)).2 ?_
    intro i
    change ‖((fun j ↦ H (slots j)),read,(1:ℝ),(1:ℝ))‖ ≤ B
    simp only [Prod.norm_def,norm_one]
    refine max_le ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hb)).2 ?_)
      (max_le (price.trans ((le_max_right _ _).trans (le_max_right _ _))) (max_le hb hb))
    intro j
    exact (boundH (slots j)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro i u unit p
    obtain ⟨a,lower⟩ := registered_physical_signed_floor N y met fixed H frame U physical hu hp test u unit
    obtain ⟨j,rfl⟩ := slots.surjective a
    refine ⟨j,?_⟩
    change γ ≤ inner ℝ (read (H (slots j))) u
    rw [exactRead]
    exact lower

#print axioms registered_physical_signed_floor
#print axioms registered_true_template_center
end CriticalEmbedding.Endpoint
end
