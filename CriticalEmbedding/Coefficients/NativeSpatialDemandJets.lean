import CriticalEmbedding.Coefficients.NativeTransportedDemands
import CriticalEmbedding.Coefficients.NativePaidRowDemandJets
import CriticalEmbedding.Coefficients.NativeSpatialOperatorPrice
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Spatial derivatives of the full mean readers, followed by the actual
normal frame and partition weight. Both pieces of the same demand are
bounded on the given scale, including at order zero. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Installation
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- The explicit spatial Leibniz sum for a later varying demand. The scale
comes from the complete row; no derivative of the demand is hidden in
the earlier constant. -/
def spatialMeanReaderFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*
    ((i.factorial:ℝ)*price*(spatialRowJetScale row x order)^i)*‖iteratedFDeriv ℝ (k-i) demand x‖

private theorem spatial_reader_apply_price {X A S B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (row : X→A) (reader : A→StrongDual ℝ S→L[ℝ] B) (demand : X→StrongDual ℝ S)
    {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ reader U) (sd : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i reader (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (fun z => reader (row z) (demand z)) x‖≤
      spatialMeanReaderFee row demand x order k price := by
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row oΩ oU sr.continuousOn
  have hv : x∈V := ⟨hx,hr⟩
  have sub : V⊆Ω := fun _ h => h.1
  have map : MapsTo row V U := fun _ h => h.2
  have comp := so.comp (sr.mono sub) map
  have product := norm_iteratedFDerivWithin_clm_apply comp (sd.mono sub) ov.uniqueDiffOn hv
    (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at product
  apply product.trans
  apply Finset.sum_le_sum
  intro i hi
  have ik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
  have bound := spatial_operator_comp_price row reader oΩ oU sr so x hx hr order i (ik.trans hk)
    price (fun t ht => fees t (ht.trans ik))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) (norm_nonneg _)

/-- An operator and its full stress covector can both move with the spatial
coordinate. The operator-lifting map has norm at most one. -/
private theorem spatial_variable_demand_price {X A S B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (row : X→A) (op : A→B→L[ℝ] S) (demand : X→StrongDual ℝ S)
    {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ op U) (sd : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i op (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (op (row z))) x‖≤
      spatialMeanReaderFee row demand x order k price := by
  let lift := (ContinuousLinearMap.compL ℝ B S ℝ).flip
  have nl : ‖lift‖≤1 := by
    rw [show ‖lift‖=‖ContinuousLinearMap.compL ℝ B S ℝ‖ from ContinuousLinearMap.opNorm_flip _]
    exact ContinuousLinearMap.norm_compL_le ℝ B S ℝ
  have lifted : ContDiffOn ℝ ∞ (lift ∘ op) U := lift.contDiff.comp_contDiffOn so
  have sc := so.contDiffAt (oU.mem_nhds hr)
  apply spatial_reader_apply_price row (lift ∘ op) demand oΩ oU sr lifted sd x hx hr order k hk price
  intro i hi
  have b₁ := lift.norm_iteratedFDeriv_comp_left sc (by simp : (i:ℕ∞ω)≤∞)
  calc
    _ ≤ ‖lift‖*‖iteratedFDeriv ℝ i op (row x)‖ := b₁
    _ ≤ 1*‖iteratedFDeriv ℝ i op (row x)‖ := mul_le_mul_of_nonneg_right nl (norm_nonneg _)
    _ ≤ price := by simpa only [one_mul] using fees i hi

/-- After a spatial chart and its forcing have been chosen, the earlier
operator price gives all spatial derivatives. The row needs to be onto
at the center alone. Its jets and those of the actual forcing enter the
displayed factorial and Leibniz costs. -/
theorem FullMeanReaderJetPrice.spatial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (opened : IsOpen Ω) (smoothRow : ContDiffOn ℝ ∞ row Ω) (smoothDemand : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (order : ℕ) (price : ℝ)
    (inversePrice : FullMetricRowJetPrice metric order price (row x))
    (readerPrice : FullMeanReaderJetPrice metric order price (row x)) (k : ℕ) (hk : k≤order) :
    let scale := spatialRowJetScale row x order
    let fee := spatialMeanReaderFee row demand x order k price
    ‖iteratedFDeriv ℝ k (fun z => metricRowRightInverse metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricRowCoefficient metric (row z) (demand z)) x‖≤fee ∧
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (metricKernelProjection metric (row z))) x‖≤fee := by
  intro scale fee
  let A := S₁→L[ℝ] N₁
  let U := {F : A | Surjective F}
  have oU : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have hr : row x∈U := inversePrice.1
  let R : A→N₁→L[ℝ] S₁ := metricRowRightInverse metric
  let P : A→S₁→L[ℝ] S₁ := metricKernelProjection metric
  have rs : ContDiffOn ℝ ∞ R U := fun F hF =>
    (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  have ps : ContDiffOn ℝ ∞ P U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  have rb (i : ℕ) (hi : i≤k) := inversePrice.2.2.2 i (hi.trans hk)
  have pb (i : ℕ) (hi : i≤k) := readerPrice.2.1 i (hi.trans hk)
  exact ⟨spatial_operator_comp_price row R opened oU smoothRow rs x hx hr order k hk price rb,
    spatial_operator_comp_price row P opened oU smoothRow ps x hx hr order k hk price pb,
    spatial_variable_demand_price row R demand opened oU smoothRow rs smoothDemand x hx hr order k hk price rb,
    spatial_variable_demand_price row P demand opened oU smoothRow ps smoothDemand x hx hr order k hk price pb⟩

/-- The actual normal mean coefficient carries the factor `-1/2`. -/
theorem FullMeanReaderJetPrice.spatial_normal_mean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)) x‖≤
      (1/2:ℝ)*spatialMeanReaderFee row demand x J k K := by
  let coef := fun z => metricRowCoefficient metric (row z) (demand z)
  have bound := (FullMeanReaderJetPrice.spatial metric positive row demand opened sr sd x hx J K hR hP k hk).2.2.1
  have rs := (metricRowRightInverse_smooth metric positive (row x) hR.1).comp x
    (sr.contDiffAt (opened.mem_nhds hx))
  have sc : ContDiffAt ℝ ∞ coef x := (sd.contDiffAt (opened.mem_nhds hx)).clm_comp rs
  have d : ContDiffAt ℝ k coef x := sc.of_le (by simp)
  change ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • coef z) x‖≤_
  rw [iteratedFDeriv_const_smul_apply' (a:=(-1/2:ℝ)) d,norm_smul]
  have half : ‖(-1/2:ℝ)‖=1/2 := by norm_num
  rw [half]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

/-- The complete position price includes all derivatives of the normal
frame and all derivatives of the true coefficient. Riesz conversion is
an isometry and adds no factor. -/
def spatialNormalPositionFee {X A S N Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (row : X→A) (demand : X→StrongDual ℝ S) (frame : X→N→L[ℝ] Y)
    (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i frame x‖*
    ((1/2:ℝ)*spatialMeanReaderFee row demand x order (k-i) price)

/-- The normal position built with the earlier inverse price and the
original moving frame and forcing. Each derivative splits over these same
quantities at the same material point. -/
theorem FullMeanReaderJetPrice.spatial_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    ‖iteratedFDeriv ℝ k pos x‖≤spatialNormalPositionFee row demand frame x J k K := by
  intro pos
  let sharp : StrongDual ℝ N₁ ≃ₗᵢ[ℝ] N₁ := (InnerProductSpace.toDual ℝ N₁).symm
  let coef := fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have oU : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened oU sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have inverseSmooth : ContDiffOn ℝ ∞
      (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) U :=
    fun F hF => (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  have rs : ContDiffOn ℝ ∞ (fun z => metricRowRightInverse metric (row z)) V :=
    inverseSmooth.comp (sr.mono sub) (fun _ h => h.2)
  have cs : ContDiffOn ℝ ∞ coef V := ((sd.mono sub).clm_comp rs).const_smul _
  have vs : ContDiffOn ℝ ∞ (sharp ∘ coef) V :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn cs
  have applied := norm_iteratedFDerivWithin_clm_apply (sf.mono sub) vs ov.uniqueDiffOn hv
    (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at applied
  apply applied.trans
  apply Finset.sum_le_sum
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv,
    sharp.norm_iteratedFDeriv_comp_left coef x (k-i)]
  have paid := FullMeanReaderJetPrice.spatial_normal_mean metric positive row demand opened sr sd
    x hx J K hR hP (k-i) ((Nat.sub_le _ _).trans hk)
  exact mul_le_mul_of_nonneg_left paid (mul_nonneg (by positivity) (norm_nonneg _))

/-- The weighted derivative sampled in a normal mean chart uses one
additional ordinary derivative of exactly that position. -/
theorem FullMeanReaderJetPrice.weighted_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (width : ℝ) (nonneg : 0≤width) (k : ℕ) (hk : k+1≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    width^k*‖iteratedFDeriv ℝ k (fderiv ℝ pos) x‖≤
      width^k*spatialNormalPositionFee row demand frame x J (k+1) K := by
  intro pos
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (FullMeanReaderJetPrice.spatial_normal_position metric positive
    row demand frame opened sr sd sf x hx J K hR hP (k+1) hk) (pow_nonneg nonneg _)

/-- Row and kernel parts of the original varying forcing in the spatial
coordinate. Their sum is the original forcing on every stress, so the
row part has a direct bound by its kernel complement and the full input. -/
theorem FullMeanReaderJetPrice.spatial_demand_parts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialMeanReaderFee row demand x J k K
    iteratedFDeriv ℝ k a x+iteratedFDeriv ℝ k b x=iteratedFDeriv ℝ k demand x ∧
    ‖iteratedFDeriv ℝ k a x‖≤‖iteratedFDeriv ℝ k demand x‖+fee ∧
      ‖iteratedFDeriv ℝ k b x‖≤fee := by
  intro a b fee
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have openedV : IsOpen V := isOpen_spatial_operator_domain row opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have smooth := fullDemandParts_smoothOn metric positive row demand (sr.mono sub)
    (sd.mono sub) (fun _ h => h.2)
  have eq : a=demand-b := funext fun z => eq_sub_iff_add_eq.mpr (fullDemandParts_sum metric (row z) (demand z))
  have dz : ContDiffAt ℝ k demand x := (sd.contDiffAt (opened.mem_nhds hx)).of_le (by simp)
  have bz : ContDiffAt ℝ k b x := (smooth.2.contDiffAt (openedV.mem_nhds hv)).of_le (by simp)
  have identity : iteratedFDeriv ℝ k a x=iteratedFDeriv ℝ k demand x-iteratedFDeriv ℝ k b x := by
    rw [eq,iteratedFDeriv_sub_apply dz bz]
  have bound := (FullMeanReaderJetPrice.spatial metric positive row demand opened sr sd x hx J K hR hP k hk).2.2.2
  refine ⟨eq_sub_iff_add_eq.mp identity,?_,bound⟩
  rw [identity]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl bound)

/-- The two full demands of a spatially weighted chart are priced with
the same previously bought K. All derivatives of its actual local weight
are retained in the product rule. -/
def spatialWeightedDemandFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (weight : X→ℝ) (x : X)
    (J k : ℕ) (K : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i weight x‖*
    (‖iteratedFDeriv ℝ (k-i) demand x‖+spatialMeanReaderFee row demand x J (k-i) K)

theorem FullMeanReaderJetPrice.weighted_spatial_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (weight : X→ℝ)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sw : ContDiffOn ℝ ∞ weight Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialWeightedDemandFee row demand weight x J k K
    ‖iteratedFDeriv ℝ k (fun z => weight z • a z) x‖≤fee ∧
      ‖iteratedFDeriv ℝ k (fun z => weight z • b z) x‖≤fee := by
  intro a b fee
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have smooth := fullDemandParts_smoothOn metric positive row demand (sr.mono sub) (sd.mono sub) (fun _ h => h.2)
  have both (l : ℕ) (hl : l≤k) := FullMeanReaderJetPrice.spatial_demand_parts
    metric positive row demand opened sr sd x hx J K hR hP l (hl.trans hk)
  have buy (part : X→StrongDual ℝ S₁) (sp : ContDiffOn ℝ ∞ part V)
      (prior : ∀ l≤k,‖iteratedFDeriv ℝ l part x‖≤
        ‖iteratedFDeriv ℝ l demand x‖+spatialMeanReaderFee row demand x J l K) :
      ‖iteratedFDeriv ℝ k (fun z => weight z • part z) x‖≤fee := by
    have pr := norm_iteratedFDerivWithin_smul_le (sw.mono sub) sp ov.uniqueDiffOn hv
      (by simp : (k:ℕ∞ω)≤∞)
    rw [iteratedFDerivWithin_of_isOpen k ov hv] at pr
    apply pr.trans
    apply Finset.sum_le_sum
    intro i _
    rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
    exact mul_le_mul_of_nonneg_left (prior (k-i) (Nat.sub_le _ _)) (mul_nonneg (by positivity) (norm_nonneg _))
  exact ⟨buy a smooth.1 (fun l hl => (both l hl).2.1),
    buy b smooth.2 (fun l hl => (both l hl).2.2.trans (le_add_of_nonneg_left (norm_nonneg _)))⟩

private theorem demand_binomial_sum (a b : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * a^i * b^(k-i)) = (a+b)^k := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Bound the two product rules on already rescaled fields. The outer sum retains
the order assigned to the weight and the order left for the moving row. -/
private theorem bounded_spatial_demand_fee {X A S : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (row : X → A) (demand : X → StrongDual ℝ S)
    (weight : X → ℝ) (x : X) (J k : ℕ) (hk : k ≤ J) {K R «D» W : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hD : 0 ≤ «D») (hW : 0 ≤ W)
    (rj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l row x‖ ≤ R)
    (dj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l demand x‖ ≤ «D»)
    (wj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l weight x‖ ≤ W) :
    let H := 1 + ((J : ℝ)+1)*R
    spatialWeightedDemandFee row demand weight x J k K ≤
      W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J) := by
  intro H
  have hH : 1 ≤ H := by
    dsimp [H]
    apply le_add_of_nonneg_right
    positivity
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hS : 0 ≤ spatialRowJetScale row x J :=
    zero_le_one.trans (le_max_left _ _)
  have scale : spatialRowJetScale row x J ≤ H := by
    apply max_le hH
    calc
      _ ≤ ∑ _i ∈ Finset.range (J+1), R := Finset.sum_le_sum fun i hi =>
        rj i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = ((J:ℝ)+1)*R := by simp [nsmul_eq_mul]
      _ ≤ H := le_add_of_nonneg_left zero_le_one
  have inner (l : ℕ) (hl : l ≤ J) :
      spatialMeanReaderFee row demand x J l K ≤ K*(J.factorial:ℝ)*«D»*(H+1)^l := by
    unfold spatialMeanReaderFee
    calc
      _ ≤ ∑ i ∈ Finset.range (l+1), (l.choose i:ℝ) * ((J.factorial:ℝ)*K*H^i) * «D» := by
        apply Finset.sum_le_sum
        intro i hi
        have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hl
        have fac : (i.factorial:ℝ) ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_le ij
        have coeff := mul_le_mul (mul_le_mul_of_nonneg_right fac hK)
          (pow_le_pow_left₀ hS scale i) (pow_nonneg hS i)
          (mul_nonneg (Nat.cast_nonneg _) hK)
        exact mul_le_mul (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _))
          (dj (l-i) ((Nat.sub_le l i).trans hl)) (norm_nonneg _) (by positivity)
      _ = K*(J.factorial:ℝ)*«D»*(∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)*H^i*(1:ℝ)^(l-i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [one_pow]
        ring
      _ = _ := by rw [demand_binomial_sum]
  unfold spatialWeightedDemandFee
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*W*(«D»+K*(J.factorial:ℝ)*«D»*(H+1)^(k-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
      have lj := (Nat.sub_le k i).trans hk
      have fee_nonneg : 0 ≤ spatialMeanReaderFee row demand x J (k-i) K := by
        unfold spatialMeanReaderFee
        exact Finset.sum_nonneg fun _ _ => by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left (wj i ij) (Nat.cast_nonneg _))
        (add_le_add (dj (k-i) lj) (inner (k-i) lj))
        (add_nonneg (norm_nonneg _) fee_nonneg) (mul_nonneg (Nat.cast_nonneg _) hW)
    _ = W*«D»*((∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(1:ℝ)^(k-i)) +
        K*(J.factorial:ℝ)*(∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(H+1)^(k-i))) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, one_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = W*«D»*((2:ℝ)^k + K*(J.factorial:ℝ)*(2+H)^k) := by
      rw [demand_binomial_sum, demand_binomial_sum, show (1:ℝ)+1=2 by norm_num,
        show 1+(H+1)=2+H by ring]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW hD)
      apply add_le_add (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 2+H) hk)
        (mul_nonneg hK (Nat.cast_nonneg _))

/-- Multiplication by a variable chart weight preserves the exact demand
split in every derivative. Only the row at the observation point has to be
surjective. Openness supplies the neighborhood used in differentiating. -/
theorem weighted_demand_derivatives_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁, Q≠0 → 0<metric Q Q)
    (row : X → S₁ →L[ℝ] N₁) (demand : X → StrongDual ℝ S₁) (weight : X → ℝ)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω)
    (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (x : X) (hx : x∈Ω) (onto : Surjective (row x)) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x +
      iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x =
        iteratedFDeriv ℝ k (fun z => weight z • demand z) x := by
  let U := {F : S₁ →L[ℝ] N₁ | Surjective F}
  let V := Ω ∩ row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target sr.continuousOn
  have hv : x∈V := ⟨hx,onto⟩
  have sub : V⊆Ω := fun _ h => h.1
  have pieces := fullDemandParts_smoothOn metric positive row demand (sr.mono sub)
    (sd.mono sub) (fun _ h => h.2)
  let a (z : X) := weight z • fullRowDemand metric (row z) (demand z)
  let b (z : X) := weight z • fullKernelDemand metric (row z) (demand z)
  have sa : ContDiffAt ℝ k a x := (((sw.mono sub).smul pieces.1).contDiffAt (ov.mem_nhds hv)).of_le (by simp)
  have sb : ContDiffAt ℝ k b x := (((sw.mono sub).smul pieces.2).contDiffAt (ov.mem_nhds hv)).of_le (by simp)
  have add : a+b = fun z => weight z • demand z := by
    funext z
    change weight z • fullRowDemand metric (row z) (demand z) +
      weight z • fullKernelDemand metric (row z) (demand z) = weight z • demand z
    rw [← smul_add,fullDemandParts_sum]
  exact (iteratedFDeriv_add_apply sa sb).symm.trans (congrArg (fun f : X → StrongDual ℝ S₁ => iteratedFDeriv ℝ k f x) add)

/-- The two complete demands satisfy a common bound at every original observation
point. The input weight is multiplied into each demand exactly once. Dilation
preserves the row at the center and hence the previously purchased operator price. -/
theorem FullMeanReaderJetPrice.dilated_weighted_demand_parts_of_onto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁, Q≠0 → 0<metric Q Q)
    (row : X → S₁ →L[ℝ] N₁) (demand : X → StrongDual ℝ S₁) (weight : X → ℝ)
    {Ω B : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω)
    (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R «D» W : ℝ}
    (rj : WeightedJetBound J v B row R) (dj : WeightedJetBound J v B demand «D»)
    (wj : WeightedJetBound J v B weight W) (x : X) (hx : x∈Ω) (obs : x∈B) (K : ℝ)
    (onto : Surjective (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k ≤ J) :
    let H := 1 + ((J:ℝ)+1)*R
    let fee := W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J)
    iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x +
      iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x =
      iteratedFDeriv ℝ k (fun z => weight z • demand z) x ∧
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x‖ ≤ fee ∧
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x‖ ≤ fee := by
  intro H fee
  refine ⟨weighted_demand_derivatives_sum metric positive row demand weight opened sr sd sw x hx onto k,?_⟩
  have hR := FullMeanReaderJetPrice.metric_row_price metric positive J K (row x) onto hP
  let φ := fun t : X => x+(v:ℝ) • t
  have φsmooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have mid : φ 0 = x := by simp [φ]
  have mem : (0:X) ∈ φ ⁻¹' Ω := by
    change φ 0 ∈ Ω
    rwa [mid]
  have r0 : FullMetricRowJetPrice metric J K ((row ∘ φ) 0) := by simpa only [comp_apply, mid] using hR
  have p0 : FullMeanReaderJetPrice metric J K ((row ∘ φ) 0) := by simpa only [comp_apply, mid] using hP
  have old := FullMeanReaderJetPrice.weighted_spatial_demand_parts metric positive
    (row ∘ φ) (demand ∘ φ) (weight ∘ φ) (opened.preimage φsmooth.continuous)
    (sr.comp φsmooth.contDiffOn (fun _ h => h)) (sd.comp φsmooth.contDiffOn (fun _ h => h))
    (sw.comp φsmooth.contDiffOn (fun _ h => h)) 0 mem J K r0 p0 k hk
  have estimated := bounded_spatial_demand_fee (row ∘ φ) (demand ∘ φ) (weight ∘ φ) 0 J k hk
    ((norm_nonneg _).trans hP.1) rj.1 dj.1 wj.1 (bounded_material_dilated_jet row obs rj)
    (bounded_material_dilated_jet demand obs dj) (bounded_material_dilated_jet weight obs wj)
  have pRow := norm_material_dilated_jet
    (fun z => weight z • fullRowDemand metric (row z) (demand z)) x v k
  have pKernel := norm_material_dilated_jet
    (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x v k
  exact ⟨pRow.symm.trans_le (old.1.trans estimated), pKernel.symm.trans_le (old.2.trans estimated)⟩

/-- Recover the original pair of prices on the prescribed dilation. -/
theorem FullMeanReaderJetPrice.dilated_weighted_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁, Q≠0 → 0<metric Q Q)
    (row : X → S₁ →L[ℝ] N₁) (demand : X → StrongDual ℝ S₁) (weight : X → ℝ)
    {Ω B : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω)
    (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R «D» W : ℝ}
    (rj : WeightedJetBound J v B row R) (dj : WeightedJetBound J v B demand «D»)
    (wj : WeightedJetBound J v B weight W) (x : X) (hx : x∈Ω) (obs : x∈B) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k ≤ J) :
    let H := 1 + ((J:ℝ)+1)*R
    let fee := W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J)
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x‖ ≤ fee ∧
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x‖ ≤ fee := by
  exact (FullMeanReaderJetPrice.dilated_weighted_demand_parts_of_onto metric positive row demand weight
    opened sr sd sw v J rj dj wj x hx obs K hR.1 hP k hk).2

#print axioms FullMeanReaderJetPrice.spatial
#print axioms FullMeanReaderJetPrice.spatial_normal_mean
#print axioms FullMeanReaderJetPrice.spatial_normal_position
#print axioms FullMeanReaderJetPrice.weighted_normal_position
#print axioms FullMeanReaderJetPrice.spatial_demand_parts
#print axioms FullMeanReaderJetPrice.weighted_spatial_demand_parts
#print axioms weighted_demand_derivatives_sum
#print axioms FullMeanReaderJetPrice.dilated_weighted_demand_parts_of_onto
#print axioms FullMeanReaderJetPrice.dilated_weighted_demand_parts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
