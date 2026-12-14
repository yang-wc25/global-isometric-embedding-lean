import CriticalEmbedding.Feedback.PrimaryHermiteBudget
import CriticalEmbedding.Feedback.SpatialSamplingTariff

/-! Spend the extra row of the original Hermite rectangles in the
sampling book itself. The same fourth-stage inventory must pay for
the four actual letter counts and the second-mean loss together. -/

noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped NNReal BigOperators ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test M idx S F J : Type*} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

private theorem reserve_head (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let K := registeredPrimaryReserve ids N J ℓ
    let reserve := registeredPrimaryReserve ids N J (ℓ+1)
    J + (ℓ+1) ≤ need ∧ need + K ≤ reserve := by
  intro need K reserve
  let order := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J
  have step (j : ℕ) : order j + 1 ≤ order (j+1) := by
    have nextOrder := ((registered_primary_orders ids (registeredPrimarySectionSlots ids)
      N J (j+1)).2.2 0 (Nat.succ_pos j)).2.2.2
    simpa only [Nat.sub_zero,Nat.add_sub_cancel,order] using nextOrder
  have depth (j : ℕ) : J + j ≤ order j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (Nat.succ_le_succ ih).trans (step j)
  refine ⟨depth (ℓ+1),?_⟩
  let rect := registeredPrimaryRectangles ids N J (ℓ+1)
  have mem : (need,need+1) ∈ rect 0 :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have head : need ≤ (rect 0).sup Prod.fst := Finset.le_sup (f:=Prod.fst) mem
  have tail (i : Fin (ℓ+1)) : rect i.succ = registeredPrimaryRectangles ids N J ℓ i := by
    dsimp only [rect,registeredPrimaryRectangles,Fin.val_succ]
    rw [show ℓ+1-(i.val+1) = ℓ-i.val by omega]
  change need + K ≤ ∑ i, (rect i).sup Prod.fst
  rw [Fin.sum_univ_succ]
  simp only [tail]
  exact Nat.add_le_add_right head K

private theorem four_counts_and_mean
    (k m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) :
    let P := nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=idx) (q:=q) (M:=M)
      j dual basis k m rates costs (nativeGridCountRate idx n)
    ((costs.mean 1).loss:ℝ)*P.β < P.η ∧
    (4*(costs.primaryCount.loss:ℝ) + ((costs.mean 1).loss:ℝ)) * (P.β+P.η) ≤ 1/160 := by
  intro P
  have strict := original_prepaid_second_mean_loss (Key₁:=Key) (Atlas₁:=idx)
    (codim₁:=q) (Manifold₁:=M) j dual basis k m rates costs (nativeGridCountRate idx n)
  refine ⟨strict.1,?_⟩
  let depth := nativeGridFeedbackDepth n k
  let count := nativeGridCountRate idx n
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=idx) (q:=q) (M:=M)
    j dual basis m depth rates costs count
  let fees := nativeGridParameterLoss (κ:=ℕ⊕ℕ) («ι»:=idx) (q:=q) (M:=M)
    j dual basis k m rates costs count
  have folded (N : ℕ) (mask U V W : ForcingSeedRate) :
      W.loss ≤ (foldedPhysicalSeedRate j N 1 mask U V W 2).loss := by
    let Q := quarticGramSeedRate N U V W 2
    have gram : W.loss ≤ (seedGramRate N U W).loss :=
      le_add_of_nonneg_left (show 0 ≤ (0:ℝ≥0)+U.loss from bot_le)
    have inGram : W.loss ≤ Q.loss := by
      change W.loss ≤ max (max (seedGramRate N U W).loss (seedGramRate N W U).loss)
        (seedGramRate N V V).loss
      exact gram.trans ((le_max_left _ _).trans (le_max_left _ _))
    change W.loss ≤ (0 + mask.loss) + max Q.loss Q.loss
    rw [zero_add,max_self]
    exact inGram.trans (le_add_of_nonneg_left bot_le)
  let word₁ := (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=idx) (q:=q) (M:=M)
    j dual basis (rates 1) (quarticFeedbackBase m depth 1) depth (costs.det 1)).2
  let rest₁ := mixedActiveSeedRate 3 costs.primaryCount (ForcingSeedRate.fixed count)
    ((ForcingSeedRate.fixed (costs.chart 1)).times ((book.1 1).positiveRate.times word₁))
  have third : book.2 2 = (costs.mean 1).plus rest₁ := rfl
  have carried : (costs.mean 1).loss ≤ (book.2 2).loss := by
    rw [third]
    change (costs.mean 1).loss ≤ max (costs.mean 1).loss rest₁.loss
    exact le_max_left _ _
  have source : (costs.mean 1).loss ≤ (book.1 2).loss := by
    have stage : book.1 2 = foldedPhysicalSeedRate j
        (quarticFeedbackSourceOrder m depth 2) 1 (costs.mask 2)
        (book.2 0) (book.2 1) (book.2 2) 2 :=
      prepaidGridBook_stage (κ:=ℕ⊕ℕ) («ι»:=idx) (q:=q) (M:=M)
        j dual basis m depth rates costs count 2
    rw [stage]
    exact carried.trans (folded (quarticFeedbackSourceOrder m depth 2) (costs.mask 2)
      (book.2 0) (book.2 1) (book.2 2))
  have paid := physicalSamplingParameters_fee n k Finset.univ fees (Finset.mem_univ (2 : Fin 3))
  change (4*(costs.primaryCount.loss:ℝ) + ((book.1 2).loss:ℝ)) * (P.β+P.η) ≤ 1/160 at paid
  exact (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (NNReal.coe_le_coe.mpr source))
    (add_nonneg P.beta_pos.le P.eta_pos.le)).trans paid

/-- The same rates and loss inventory used by the installed kernel.
This keeps all spectral tests, including when their exponents differ. -/
theorem SamplingEntry.hermite_inventory
    (entry : SamplingEntry (q:=q) j dual basis ag geometry collar orders loss price minimum rawFee metric r plan)
    (t : Test) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n
      (fun _ : Unit ↦ (loss r).dimension t) (fun _ ↦ (loss r).exponent t)) : ℝ)
    ((loss r).secondLoss:ℝ)*P.β < P.η ∧
      (4*C+((loss r).secondLoss:ℝ))*(P.β+P.η) ≤ 1/160 := by
  intro P C
  obtain ⟨k,_,_,_,_,same,_⟩ := entry
  let m := samplingGrade r
  let rates := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
  let costs := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  have paid := four_counts_and_mean (q:=q) (idx:=idx) (M:=M) j dual basis r m rates costs
  have amount : ((costs.mean 1).loss:ℝ) = ((loss r).secondLoss:ℝ) := by
    change (((plan.seed r).mean 1).loss:ℝ) = _
    rw [same]
    rfl
  have test : C ≤ (costs.primaryCount.loss:ℝ) := by
    change C ≤ ((plan.seed r).primaryCount.loss:ℝ)
    rw [same]
    change C ≤ (↑((n:ℝ≥0)*2+finiteSpectralCalibration n (loss r).dimension (loss r).exponent) : ℝ)
    unfold C
    apply NNReal.coe_le_coe.mpr
    refine add_le_add le_rfl ?_
    simpa only [finiteSpectralCalibration,Fintype.sum_unique] using
      spectralCalibration_le_finite n (loss r).dimension (loss r).exponent t
  change ((costs.mean 1).loss:ℝ)*P.β < P.η ∧
    (4*(costs.primaryCount.loss:ℝ)+((costs.mean 1).loss:ℝ))*(P.β+P.η) ≤ 1/160 at paid
  rw [amount] at paid
  exact ⟨paid.1,(mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left test (by norm_num : (0:ℝ) ≤ 4)) le_rfl)
    (add_nonneg P.beta_pos.le P.eta_pos.le)).trans paid.2⟩

#print axioms SamplingEntry.hermite_inventory

/-- Spend the reserve one level above the visited table. This price is
computed from the finite request before either exponent is determined. -/
def SamplingLosses.forHermite (original : SamplingLosses Test)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (n r : ℕ) : SamplingLosses Test :=
  let g := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0+3
  let visits := 2*nativeGridFeedbackDepth n r+1
  { original with secondLoss := max original.secondLoss
    (registeredPrimaryReserve ids 7 g (visits+1) : ℝ≥0) }

private theorem hermite_of_inventory
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (g visits : ℕ)
    (o : SamplingOrders) (p : SamplingLosses Test) (P : PhysicalFeedbackParameters n r) (t : Test)
    (bought : (registeredPrimaryReserve ids 7 g (visits+1):ℝ) ≤ (p.secondLoss:ℝ))
    (degrees : o.Covers p P)
    (gain : (p.secondLoss:ℝ)*P.β < P.η)
    (joint : (4*(↑((n:ℝ≥0)*2 + finiteSpectralCalibration n
      (fun _ : Unit ↦ p.dimension t) (fun _ ↦ p.exponent t)) : ℝ)+(p.secondLoss:ℝ))*
       (P.β+P.η) ≤ 1/160) :
    ∀ a material degree : ℕ, (9/8:ℝ) < ((a+1:ℕ):ℝ)*P.β →
      o.space ≤ material → o.angle ≤ degree →
      RegisteredHermiteBudget ids 7 g visits P (p.dimension t) (p.exponent t) a material degree := by
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 g (visits+1)
  let K := registeredPrimaryReserve ids 7 g visits
  let C := (↑((n:ℝ≥0)*2+finiteSpectralCalibration n
      (fun _ : Unit ↦ p.dimension t) (fun _ ↦ p.exponent t)) : ℝ)
  change (4*C+(p.secondLoss:ℝ))*(P.β+P.η) ≤ 1/160 at joint
  have pos : 0 ≤ C := NNReal.coe_nonneg _
  obtain ⟨depth,pad⟩ := reserve_head ids 7 g visits
  change g + (visits+1) ≤ need at depth
  change need + K ≤ registeredPrimaryReserve ids 7 g (visits+1) at pad
  have nfit : (need:ℝ) ≤ p.secondLoss :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans pad)).trans bought
  have kfit : (K:ℝ) ≤ p.secondLoss :=
    (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans pad)).trans bought
  have cap : (need:ℝ)*P.β ≤ 1/160 := by
    apply le_trans _ joint
    exact mul_le_mul (nfit.trans (le_add_of_nonneg_left (by positivity)))
      (le_add_of_nonneg_right P.eta_pos.le) P.beta_pos.le (by positivity)
  have enough (d : ℕ) (large : (9/8:ℝ) < ((d+1:ℕ):ℝ)*P.β) : need+1 ≤ d := by
    have one : (1:ℝ) ≤ need := by exact_mod_cast (show 1 ≤ need by omega)
    have spare : ((need+1:ℕ):ℝ)*P.β ≤ 1/80 := by
      rw [Nat.cast_add,Nat.cast_one,add_mul]
      linarith only [cap,mul_le_mul_of_nonneg_right one P.beta_pos.le]
    have diff := (spare.trans_lt (by norm_num : (1/80:ℝ) < 9/8)).trans large
    have lt := lt_of_mul_lt_mul_right diff P.beta_pos.le
    exact Nat.le_of_lt_succ (show need+1 < d+1 by exact_mod_cast lt)
  obtain ⟨_,_,_,_,angle,space,_⟩ := degrees
  have angles : (9/8:ℝ) < ((o.angle+1:ℕ):ℝ)*P.β :=
    ((by norm_num : (9/8:ℝ) ≤ 1+1/8).trans (le_max_left _ _)).trans_lt angle
  have grid : (9/8:ℝ) < (o.space:ℝ)*P.β :=
    ((by norm_num : (9/8:ℝ) ≤ 1+1/8).trans (le_max_left _ _)).trans_lt space
  intro a material degree high jets angular
  have extra : need+1 ≤ o.space := by
    have diff := (cap.trans_lt (by norm_num : (1/160:ℝ) < 9/8)).trans grid
    have lt := lt_of_mul_lt_mul_right diff P.beta_pos.le
    exact Nat.succ_le_of_lt (show need < o.space by exact_mod_cast lt)
  refine ⟨(Nat.le_succ need).trans (enough a high),(enough o.angle angles).trans angular,
    extra.trans jets,?_,(mul_le_mul_of_nonneg_right kfit P.beta_pos.le).trans_lt gain,?_⟩
  · intro i
    have step := (registered_primary_rectangles_fit ids 7 g visits).2 i
    exact ⟨step.2.2.1.trans step.1,step.2.2.2.1.trans step.1⟩
  · intro s hs
    have sfit : (s:ℝ) ≤ p.secondLoss :=
      (Nat.cast_le.mpr (hs.trans ((Nat.le_add_left _ _).trans depth))).trans nfit
    change (K:ℝ)*P.β + (s:ℝ)*P.η + 4*C*(P.β+P.η) ≤ 1/160
    linarith only [joint,mul_le_mul_of_nonneg_right kfit P.beta_pos.le,
      mul_le_mul_of_nonneg_right sfit P.eta_pos.le]

/-- The precise order, number of sections and seven moments required by
the renewed grid. The conclusion also holds for larger material and
angular orders, when the same physical sampling requires those. -/
theorem SamplingEntry.renewed_hermite
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (t : Test)
    (entry : SamplingEntry (q:=q) j dual basis ag geometry collar orders
      (fun l ↦ (loss l).forHermite ids n l) price minimum rawFee metric r plan) :
    let g := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0+3
    let visits := 2*nativeGridFeedbackDepth n r+1
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    RegisteredHermiteBudget ids 7 g visits P ((loss r).dimension t) ((loss r).exponent t)
      (orders r).angle (orders r).space (orders r).angle ∧
    ∀ a material degree : ℕ, (9/8:ℝ) < ((a+1:ℕ):ℝ)*P.β →
      (orders r).space ≤ material → (orders r).angle ≤ degree →
      RegisteredHermiteBudget ids 7 g visits P ((loss r).dimension t) ((loss r).exponent t)
        a material degree := by
  intro g visits P
  let p := (loss r).forHermite ids n r
  have charge : (registeredPrimaryReserve ids 7 g (visits+1):ℝ) ≤ (p.secondLoss:ℝ) := by
    have reserve : (registeredPrimaryReserve ids 7 g (visits+1):ℝ≥0) ≤ p.secondLoss :=
      le_max_right _ _
    simpa only [NNReal.coe_natCast] using NNReal.coe_le_coe.mpr reserve
  have inventory := SamplingEntry.hermite_inventory (q:=q) j dual basis ag geometry collar entry t
  obtain ⟨_,_,_,_,_,_,_,_,degrees,_⟩ := entry
  have actual := hermite_of_inventory ids g visits (orders r) p P t charge degrees
    inventory.1 inventory.2
  obtain ⟨_,_,_,_,angular,_,_⟩ := degrees
  have strong : (9/8:ℝ) < (((orders r).angle+1:ℕ):ℝ)*P.β :=
    ((by norm_num : (9/8:ℝ) ≤ 1+1/8).trans (le_max_left _ _)).trans_lt angular
  exact ⟨actual _ _ _ strong le_rfl le_rfl,actual⟩

#print axioms SamplingEntry.renewed_hermite
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
