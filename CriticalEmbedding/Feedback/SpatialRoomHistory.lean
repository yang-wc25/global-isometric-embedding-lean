import CriticalEmbedding.Feedback.MaterialHistoryGrid
import CriticalEmbedding.Feedback.SpatialMaterialTariff
import CriticalEmbedding.Feedback.SpatialRoomTariff
import CriticalEmbedding.Feedback.SpatialBumpPalette

/-! Allocate the enlarged rooms on the actual historical rule. The
reserve k, early sampling parameters and past rows used for the mesh,
the mean, the primary and both raw charges are the same. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

local notation "Pos" => {v : ℝ // 0 < v}

variable {Test : Type*} [Fintype Test] {n q : ℕ}
  {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

/-- The preselected transition budget is at least two, including
in the zero-dimensional case. Thus the charged width comparison
supplies the coarse scale used in the whole-room packing argument. -/
private theorem coarse_mesh_below_flight (n : ℕ) (B : ℝ≥0) {mesh w : ℝ}
    (positive : 0 ≤ mesh)
    (paid : ((max 2 B:ℝ≥0):ℝ)*2*((n:ℝ)+1)*mesh ≤ 4*w) :
    (B:ℝ)*2*((n:ℝ)+1)*mesh ≤ 4*w ∧ mesh ≤ w := by
  have enough : (2:ℝ) ≤ ((max 2 B:ℝ≥0):ℝ) := by
    simpa only [NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr (le_max_left (2:ℝ≥0) B)
  have above : (B:ℝ) ≤ ((max 2 B:ℝ≥0):ℝ) := NNReal.coe_le_coe.mpr (le_max_right _ _)
  have grow : (4:ℝ) ≤ ((max 2 B:ℝ≥0):ℝ)*2*((n:ℝ)+1) := by
    have base : (4:ℝ) ≤ ((max 2 B:ℝ≥0):ℝ)*2 := by linarith only [enough]
    exact base.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine ⟨?_,(mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<4)).mp
    ((mul_le_mul_of_nonneg_right grow positive).trans paid)⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right above (by norm_num)) (by positivity)) positive).trans paid

/-- All numerical inputs come from the five earlier columns and k.
The allowance additionally retains half the prescribed strict margin.
The receiver for the quadratic solve uses its original first mean.
The remaining stages can use any prepaid finite number of families. -/
theorem exists_expanded_material_history (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) (sample : SamplingPrices Test) :
    ∃ orders : ℕ → SamplingOrders,
    let P := fun r ↦ earlySampling (q:=q) j dual basis ag geometry r (loss r)
    (∀ r, (9/8:ℝ) < ((orders r).space:ℝ)*(P r).β ∧
      (9/8:ℝ) < (((orders r).angle+1:ℕ):ℝ)*(P r).β) ∧
    ∀ (original : HistoryTariff Test) (extra margin : HistoryCharge Pos)
      (source cont : HistoryCharge ℝ) (grid angular radius B K : HistoryCharge ℝ≥0)
      (cubic fourth overlap sheets : HistoryCharge ℕ),
    let gate := fun (r : ℕ) (past : Fin r → StageQuote) (k : ℕ) ↦
      materialRadialGridEntry (P r) (orders r).space (orders r).angle
        (grid r past k) (cont r past k) (angular r past k) (radius r past k) 1
    ∃ rule : HistoryTariff Test,
      (∀ r past k plan,
        let offer := rule r past k
        let chosen := ModeEntry (q:=q) j dual basis ag geometry collar orders loss
          (fun _ ↦ offer) minimum raw metric r plan
        let p := (original r past k).forPhysicalBumps ag geometry collar
          (overlap r past k) (sheets r past k)
        let normal := source r past k
        let request := p.materialRequest ag geometry collar r normal
        let price := request.reserve n r k (raw r) metric
        let cost := sampledSeed ag geometry r (loss r) price
        let families := materialFamilyCount (cubic r past k) (fourth r past k)
        let split := request.forFamilies n r k (loss r) (raw r) metric families
        let base := split.forRadialMesh n r (max 2 (B r past k))
        let R := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
        let table := spatialFeedbackPrices (q:=q) j dual basis ag geometry r (samplingGrade r)
          (plan.inverse r) (plan.seed r)
        chosen →
        (offer.allowance:ℝ) ≤ (offer.roomLimit ag geometry r (max 1 (K r past k)):ℝ) ∧
        (offer = {base with source := max base.source normal.toNNReal, allowance := offer.allowance}) ∧
        (overlap r past k)*(sheets r past k) ≤ offer.multiplicity ∧
        (Fintype.card idx*2^n)*(collar.roomFactor*
          (collar.exists_bump_tags.choose*(overlap r past k)*(sheets r past k))) ≤ offer.multiplicity ∧
        (Fintype.card idx*2^n)*((1+receiverNeighbors ag)^2*(collar.roomFactor*
          (collar.exists_bump_tags.choose*(overlap r past k)*(sheets r past k)))) ≤ offer.multiplicity ∧
        split.CoveredBy offer ∧
        ChargedSamplingPrice (q:=q) j dual basis ag geometry collar (orders r) (loss r) r plan base ∧
        (quotedPrimary ag collar.observerGeometry r p).1 ≤ (plan.primaryK r:ℝ) ∧
        (quotedPrimary ag collar.observerGeometry r p).2 ≤ (plan.primaryFee r:ℝ) ∧
        MeanReserve n r k (raw r) metric cost ∧
        (cost.mean 0).loss = 0 ∧ normal ≤ ((cost.mean 0).coefficient:ℝ) ∧
        ((firstMeanOrder n r+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0 ∧
        2*(1:ℝ)+1 ≤ (cost.meanError 0:ℝ) ∧
        samplingAt (q:=q) j dual basis ag geometry plan r = P r ∧
        pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis ag geometry r (samplingGrade r) R cost = P r ∧
        (∀ i : Fin 3, (cost.meanMovement i:ℝ)+(families i:ℝ) ≤ ((table i).1.toNNReal:ℝ) ∧
          (cost.meanError i:ℝ)+(families i:ℝ) ≤ ((table i).2.toNNReal:ℝ)) ∧
        ∀ h : ℝ, 0 < h → h ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r →
          h ≤ (extra r past k:ℝ) ∧ h ≤ (margin r past k:ℝ)/2 ∧ h ≤ gate r past k ∧
          h ≤ (receiverCap ag r:ℝ) ∧
          h ≤ commonMaterialGridCap (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis (plan.inverse r)
            (plan.kernel r) (plan.seed r) ag geometry r (samplingGrade r) ∧
          ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*(P r).β →
            Real.sqrt (h^y) ≤ Real.sqrt (h^blockExponent r) ∧
            (B r past k:ℝ)*2*((n:ℝ)+1)*Real.sqrt (h^blockExponent r) ≤ 4*(33*h^(y/2-y/640)/128) ∧
            Real.sqrt (h^blockExponent r) ≤ 33*h^(y/2-y/640)/128) ∧
      ∀ (required : HistoryFloor) (bad : SpatialGridPriceBook → ℕ → Prop),
        let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
        let paid := HistoryModeEntry (q:=q) j dual basis ag geometry collar
          orders loss minimum raw metric rule required
        (∀ plan : SpatialGridPriceBook, (∀ i, allowed i plan) → (∀ i, paid i plan) → ∃ i, bad plan i) →
        HistoryModePrefix (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
          rule required bad := by
  obtain ⟨orders,early,chooseRule⟩ := exists_material_grid_history (q:=q)
    j dual basis ag geometry collar loss minimum raw metric sample
  refine ⟨orders,?_⟩
  intro P
  refine ⟨early,?_⟩
  intro original extra margin source cont grid angular radius B K cubic fourth overlap sheets gate
  let tagged : HistoryTariff Test := fun r past k ↦
    (original r past k).forPhysicalBumps ag geometry collar (overlap r past k) (sheets r past k)
  let base : HistoryTariff Test := fun r past k ↦
    (tagged r past k).materialBase ag geometry collar r k (loss r) (raw r) metric
      (source r past k) (max 2 (B r past k)) (cubic r past k) (fourth r past k)
  let enlarged : HistoryTariff Test := fun r past k ↦
    (base r past k).forExpandedRooms ag geometry r (max 1 (K r past k))
  let aux : HistoryCharge Pos := fun r past k ↦
    ⟨min (min (extra r past k:ℝ) ((margin r past k:ℝ)/2)) (receiverCap ag r:ℝ),
      lt_min (lt_min (extra r past k).2 (half_pos (margin r past k).2)) (receiverCap ag r).2⟩
  obtain ⟨rule,selected,checked,test⟩ := chooseRule enlarged aux source cont grid angular radius
  refine ⟨rule,?_,test⟩
  intro r past k plan offer chosen p normal request price cost families split actual R table entry
  have vote := selected r past k
  have tight : (offer.allowance:ℝ) ≤ ((enlarged r past k).allowance:ℝ) :=
    vote.2.trans_le (min_le_left _ _)
  obtain ⟨same,lower,prepaid⟩ := SamplingPrices.expanded_allowance ag geometry
    (base r past k) offer r normal (max 1 (K r past k)) vote.1 tight
  have preserved := congrArg SamplingPrices.multiplicity same
  have mult : offer.multiplicity = p.multiplicity := preserved
  have both := SamplingPrices.bump_price ag geometry collar (original r past k)
    (overlap r past k) (sheets r past k)
  obtain ⟨cover,routed,primary,fee,reserve,paid,prices,mesh⟩ :=
    SamplingEntry.material_payments (q:=q) j dual basis ag geometry collar entry.1
      p k normal (max 2 (B r past k)) (cubic r past k) (fourth r past k) same lower
  obtain ⟨zero,high,motion,error⟩ := SamplingPrices.material_source ag geometry collar p r k
    (loss r) (raw r) metric normal
  obtain ⟨agreed,_,_,_,_,caps⟩ := checked r past k plan entry
  refine ⟨prepaid,same,both.1.trans_eq mult.symm,both.2.1.trans_eq mult.symm,
    both.2.2.trans_eq mult.symm,cover,routed,
    primary,fee,reserve,zero,high,motion,error,agreed,paid.trans agreed,prices,?_⟩
  intro h hp small
  obtain ⟨_,bound,gridPaid⟩ := caps h hp small
  obtain ⟨common,bands⟩ := mesh h hp small
  have inner := bound.trans (min_le_left _ _)
  refine ⟨inner.trans (min_le_left _ _),inner.trans (min_le_right _ _),gridPaid,
    bound.trans (min_le_right _ _),common,?_⟩
  intro y hy
  obtain ⟨fine,flight⟩ := bands y (by rw [agreed]; exact hy)
  exact ⟨fine,coarse_mesh_below_flight n (B r past k) (Real.sqrt_nonneg _) flight⟩

#print axioms exists_expanded_material_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
