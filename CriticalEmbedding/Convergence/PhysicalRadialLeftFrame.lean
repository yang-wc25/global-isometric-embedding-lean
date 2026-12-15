import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! Recover the physical left rows from the measured position table.  The
selected normal chart identifies the right pair but does not expose a
separate equality of its left pair.  No choice of gauge for those two rows
is needed: the first table together with the annihilator forces it. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ComplexOrder InnerProductSpace

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- The same two coefficients recover the value of every dual functional
on any vector missed by the pencil. -/
private theorem simultaneous_left_coordinates
    {K V : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (symbol : V →ₗ[ℝ] StrongDual ℝ K) (q : Fin 2 → K)
    (independent : LinearIndependent ℝ q)
    (miss : ∀ v i, symbol v (q i) = 0)
    (square : finrank ℝ V = finrank ℝ K) (corank : finrank ℝ symbol.ker = 2)
    (d : K) (killed : ∀ v, symbol v d = 0) :
    ∃ a : Fin 2 → ℝ, ∀ f : StrongDual ℝ K, f d = ∑ i, a i * f (q i) := by
  let atPair : StrongDual ℝ K →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi (fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (q i)).toLinearMap)
  let combine := Fintype.linearCombination ℝ q
  let extract := combine.leftInverse
  have recover (i : Fin 2) : extract (q i) = Pi.single i 1 := by
    have eq := LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr independent.fintypeLinearCombination_injective) (Pi.single i (1:ℝ))
    simpa only [extract,combine,Fintype.linearCombination_apply_single,one_smul] using eq
  let dual (i : Fin 2) : StrongDual ℝ K :=
    (ContinuousLinearMap.proj i).comp extract.toContinuousLinearMap
  let extend (v : Fin 2 → ℝ) : StrongDual ℝ K := ∑ i, v i • dual i
  have exactPair (v : Fin 2 → ℝ) (i : Fin 2) : extend v (q i) = v i := by
    simp [extend,dual,ContinuousLinearMap.sum_apply,recover,Pi.single_apply]
  have onto : Function.Surjective atPair := fun v ↦ ⟨extend v,funext (exactPair v)⟩
  have included : symbol.range ≤ atPair.ker := by
    rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i ↦ miss v i)
  have dim : finrank ℝ atPair.range = 2 := by simp [LinearMap.range_eq_top.mpr onto]
  have dualDim : finrank ℝ K = finrank ℝ (StrongDual ℝ K) :=
    (InnerProductSpace.toDual ℝ K).toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  have eq : symbol.range = atPair.ker := by
    apply Submodule.eq_of_le_of_finrank_eq included
    have h₁ := symbol.finrank_range_add_finrank_ker
    have h₂ := atPair.finrank_range_add_finrank_ker
    omega
  refine ⟨fun i ↦ dual i d,?_⟩
  intro f
  let v := fun i ↦ f (q i)
  have inRange : f - extend v ∈ symbol.range := by
    rw [eq]
    apply LinearMap.mem_ker.mpr
    funext i
    change (f - extend v) (q i) = 0
    rw [ContinuousLinearMap.sub_apply,exactPair]
    exact sub_self _
  obtain ⟨w,hw⟩ := inRange
  have zero : (f - extend v) d = 0 := hw ▸ killed w
  rw [ContinuousLinearMap.sub_apply] at zero
  rw [sub_eq_zero.mp zero]
  simp [extend,v,ContinuousLinearMap.sum_apply,mul_comm]

variable {S V W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]

/-- Equality of the first complex table suffices.  We do not infer equality
of arbitrary stresses outside the two-dimensional ordinary annihilator. -/
theorem measured_left_unique
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (met : S ≃L[ℝ] StrongDual ℝ S)
    (basis : Basis ι₀ ℝ V) (row : S →L[ℝ] W) (jet : V →L[ℝ] S →L[ℝ] W)
    (ξ : StrongDual ℝ V) (right : Fin 2 → StrongDual ℝ V) (left : Fin 2 → S)
    (H : Matrix ι₀ ι₀ ℂ) (physical : NativePhysicalSampleAt j met basis row jet ξ right left H)
    (square : finrank ℝ (StrongDual ℝ V) = finrank ℝ row.ker)
    (corank : finrank ℝ (mixedStressPencil j row ξ).ker = 2)
    (candidate : Fin 2 → S)
    (miss : ∀ i, candidate i ∈ row.ker ∧ ∀ β : StrongDual ℝ V, mixedStressCovector j ξ β (candidate i) = 0)
    (same : (nativePhysicalPair j met basis row jet ξ right candidate).1 =
      (nativePhysicalPair j met basis row jet ξ right left).1) :
    candidate = left := by
  let col := nativePhysicalPair j met basis row jet ξ right left
  let x (u : Fin 2) (k : ι₀) : S →ₗ[ℝ] ℝ :=
    (basis.coord k).comp (contractionKernelCovectorOperator j.toLinearMap (right u)).toLinearMap
  have read (f : Fin 2 → S) (k : ι₀) (i : Fin 2) :
      (nativePhysicalPair j met basis row jet ξ right f).1 k i =
        Complex.mk (x 0 k (f i)) (x 1 k (f i)) := by
    simp only [nativePhysicalPair,openedRightTable,physicalRightColumns,
      Fintype.linearCombination_apply_single,one_smul,fullShapeJetTable,fullShapeJetTableFor]
    rfl
  have sep (a : Fin 2 → ℝ) (hz : ∀ u k, ∑ i, a i * x u k (left i) = 0) :
      ∀ i, a i = 0 := by
    let v : Fin 2 → ℂ := fun i ↦ (a i : ℂ)
    have xv : col.1 *ᵥ v = 0 := by
      funext k
      apply Complex.ext
      · simpa [Matrix.mulVec,dotProduct,v,col,read,Complex.re_sum,mul_comm] using hz 0 k
      · simpa [Matrix.mulVec,dotProduct,v,col,read,Complex.im_sum,mul_comm] using hz 1 k
    have gram : (phaseRowGram col.1 col.2).PosDef := physical.2.2.2.2.2.2.1
    have cancel : (phaseRowGram col.1 col.2) *ᵥ v = 0 := by
      rw [phaseRowGram_eq_weighted H col.1 col.2 physical.2.2.1 physical.2.2.2.1,
        ←Matrix.mulVec_mulVec,xv,Matrix.mulVec_zero]
    have eq : v = 0 := gram.mulVec_injective (cancel.trans (Matrix.mulVec_zero _).symm)
    exact fun i ↦ Complex.ofReal_eq_zero.mp (congrFun eq i)
  let q : Fin 2 → row.ker := fun i ↦ ⟨left i,(physical.2.1 i).1⟩
  have independent : LinearIndependent ℝ left := by
    apply Fintype.linearIndependent_iff.mpr
    intro a rel
    exact sep a fun u k ↦ by
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (x u k) rel
  have ind : LinearIndependent ℝ q := LinearIndependent.of_comp row.ker.subtype independent
  let symbol := mixedStressPencil j row ξ
  have vanish (β : StrongDual ℝ V) (i : Fin 2) : symbol β (q i) = 0 := (physical.2.1 i).2 β
  funext i
  let d : row.ker := (⟨candidate i,(miss i).1⟩ : row.ker) - q i
  have kill (β : StrongDual ℝ V) : symbol β d = 0 := by
    change symbol β ((⟨candidate i,(miss i).1⟩ : row.ker) - q i) = 0
    rw [map_sub,vanish,sub_zero]
    exact (miss i).2 β
  obtain ⟨a,coords⟩ := simultaneous_left_coordinates symbol q ind vanish square corank d kill
  have zero : ∀ i, a i = 0 := by
    apply sep a
    intro u k
    let f : StrongDual ℝ row.ker := ((x u k).comp row.ker.subtype).toContinuousLinearMap
    have e := congrFun (congrFun same k) i
    rw [read,read] at e
    change (∑ t, a t * f (q t)) = 0
    rw [←coords]
    change x u k (candidate i - left i) = 0
    rw [map_sub]
    fin_cases u
    · exact sub_eq_zero.mpr (congrArg Complex.re e)
    · exact sub_eq_zero.mpr (congrArg Complex.im e)
  have dd := coords (InnerProductSpace.toDual ℝ row.ker d)
  have dz : d = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    change (InnerProductSpace.toDual ℝ row.ker d) d = 0
    rw [dd]
    simp only [zero,zero_mul,Finset.sum_const_zero]
  exact sub_eq_zero.mp (show candidate i - left i = 0 from congrArg Subtype.val dz)
#print axioms measured_left_unique

/-- Apply the uniqueness to radial scaling.  Even when the angular menu
retains only its measured table, the norm price uses the same reciprocal
gain as the original two rows, with no extra conditioning factor. -/
theorem radial_left_frame
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (met : S ≃L[ℝ] StrongDual ℝ S)
    (basis : Basis ι₀ ℝ V) (row : S →L[ℝ] W) (jet : V →L[ℝ] S →L[ℝ] W)
    (ξ : StrongDual ℝ V) (right : Fin 2 → StrongDual ℝ V) (left : Fin 2 → S)
    (H : Matrix ι₀ ι₀ ℂ) (physical : NativePhysicalSampleAt j met basis row jet ξ right left H)
    (α : ℝ) (ha : 0 < α) (c : ℝ) (hc : c ≠ 0)
    (square : finrank ℝ (StrongDual ℝ V) = finrank ℝ row.ker)
    (corank : finrank ℝ (mixedStressPencil j row (α • ξ)).ker = 2)
    (freshRight : Fin 2 → StrongDual ℝ V) (freshLeft : Fin 2 → S)
    (freshH : Matrix ι₀ ι₀ ℂ)
    (fresh : NativePhysicalSampleAt j met basis row jet (α • ξ) freshRight freshLeft freshH)
    (sameRight : freshRight = fun i ↦ c • right i)
    (sameX : (nativePhysicalPair j met basis row jet (α • ξ) freshRight freshLeft).1 =
      (nativePhysicalPair j met basis row jet ξ right left).1) :
    freshLeft = (fun i ↦ c⁻¹ • left i) ∧ ∀ i, ‖freshLeft i‖ = |c⁻¹| * ‖left i‖ := by
  subst freshRight
  have base := (native_sample_radial j met basis row jet ξ right left H physical α c ha hc).1
  have table := congrArg Prod.fst (native_pair_radial j met basis row jet ξ right left α c hc)
  have eq := measured_left_unique j met basis row jet (α • ξ) (fun i ↦ c • right i)
    (fun i ↦ c⁻¹ • left i) (α • H) base square corank freshLeft fresh.2.1 (sameX.trans table.symm)
  exact ⟨eq,fun i ↦ by rw [eq]; exact (norm_smul (c⁻¹) (left i)).trans (by rw [Real.norm_eq_abs])⟩
#print axioms radial_left_frame


/-- A bound chosen from the aperture alone, before the sample and its
radial coordinate. The multiplier is the reciprocal of radialGroundGain/α. -/
theorem radial_left_price {n : ℕ} {r α C₀ : ℝ} (unit : 1 ≤ α) (cap : α ≤ 1+r)
    {left freshLeft : Fin 2 → S}
    (frames : freshLeft = fun i ↦ (Real.sqrt (Real.sqrt (α^n))/α/α)⁻¹ • left i)
    (paid : ∀ i, ‖left i‖ ≤ C₀) : ∀ i, ‖freshLeft i‖ ≤ (1+r)^2*C₀ := by
  have pos := zero_lt_one.trans_le unit
  let w := Real.sqrt (Real.sqrt (α^n))
  have wide : 1 ≤ w := by
    have hn : 1 ≤ α^n := one_le_pow₀ unit
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hn)
  have wp := zero_lt_one.trans_le wide
  have price : |(w/α/α)⁻¹| ≤ (1+r)^2 := by
    rw [abs_of_pos (by positivity),show (w/α/α)⁻¹ = α^2/w by field_simp <;> ring]
    exact (div_le_self (sq_nonneg _) wide).trans (pow_le_pow_left₀ pos.le cap 2)
  intro i
  rw [frames,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul price (paid i) (norm_nonneg _) (sq_nonneg _)
#print axioms radial_left_price

/-- At the dimensions used by the endpoint one does not even pay an
aperture loss: the fourth root of the radial volume dominates α². -/
theorem radial_left_contractive {n : ℕ} (dim : 8 ≤ n) {α : ℝ} (unit : 1 ≤ α)
    {left freshLeft : Fin 2 → S}
    (frames : freshLeft = fun i ↦ (Real.sqrt (Real.sqrt (α^n))/α/α)⁻¹ • left i) :
    ∀ i, ‖freshLeft i‖ ≤ ‖left i‖ := by
  have pos := zero_lt_one.trans_le unit
  have base : ((α^2)^2)^2 ≤ α^n := by
    rw [show ((α^2)^2)^2 = α^8 by ring]
    exact pow_le_pow_right₀ unit dim
  have wide := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt base)
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)] at wide
  have enough : 1 ≤ Real.sqrt (Real.sqrt (α^n))/α/α := by
    apply (le_div_iff₀ pos).mpr
    apply (le_div_iff₀ pos).mpr
    rwa [one_mul,←pow_two]
  intro i
  rw [frames,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le enough))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ enough)
#print axioms radial_left_contractive

/-- The same universal weighted rectangle is consumed on both measured
columns. The bound is uniform before the radial coordinate is selected. -/
theorem radial_left_rectangles {n : ℕ} {r α C₀ : ℝ} (unit : 1 ≤ α) (cap : α ≤ 1+r)
    {left freshLeft : Fin 2 → S}
    (frames : freshLeft = fun i ↦ (Real.sqrt (Real.sqrt (α^n))/α/α)⁻¹ • left i)
    (paid : ∀ i, ‖left i‖ ≤ C₀)
    {N p : ℕ} (g : Fin 2 → V → ℂ) {gain mass d : ℝ}
    (budget : 0 ≤ gain) (live : 0 ≤ mass) (width : 0 ≤ d)
    (cost : ∀ i, ∀ a ≤ p, ∀ l ≤ N, ∀ y : V,
      ‖y‖^a*‖iteratedFDeriv ℝ l (g i) y‖ ≤ gain*mass*‖freshLeft i‖*d) :
    ∀ i, ∀ a ≤ p, ∀ l ≤ N, ∀ y : V,
      ‖y‖^a*‖iteratedFDeriv ℝ l (g i) y‖ ≤ (gain*((1+r)^2*C₀))*mass*d := by
  have price := radial_left_price unit cap frames paid
  intro i a ha l hl y
  refine (cost i a ha l hl y).trans ?_
  calc
    _ ≤ gain*mass*((1+r)^2*C₀)*d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (price i) (mul_nonneg budget live)) width
    _ = _ := by ring
#print axioms radial_left_rectangles

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
