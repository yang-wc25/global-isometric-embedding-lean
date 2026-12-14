import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # The fine harmonic growth fits the returned word order

All slots use the full inverse depth. For the cubic reader the actual
incoming loss includes both ordered products with the quadratic table.
The count term or the preassigned second mean then pays the extra depth.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096


theorem history_fine_loss_arithmetic
    (m d : ℕ) (i : Fin 2) (count src mean : ℝ≥0)
    (cubic : i = 1 →
      let p := count + ((quarticFeedbackOrder m d : ℕ):ℝ≥0)
      src = p + (2*count + ((p+p)+((quarticFeedbackBase m d 0+2:ℕ):ℝ≥0))))
    (reserve : i = 1 → ((8*(quarticFeedbackBase m d 0+3):ℕ):ℝ≥0) ≤ mean)
    {s : ℕ} (steps : s ≤ 2*d+2) :
    count + (src + ((s+1:ℕ):ℝ≥0)) ≤
      max mean (((i.val+2:ℕ):ℝ≥0)*count + (src + ((quarticFeedbackBase m d i.castSucc+2:ℕ):ℝ≥0))) := by
  have work : ((s:ℝ)+1) ≤ 2*(d:ℝ)+3 := by exact_mod_cast (show s+1 ≤ 2*d+3 by omega)
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with h | h
  · apply le_trans _ (le_max_right _ _)
    subst i
    change _ ≤ ((2:ℕ):ℝ≥0)*count + (src+((quarticFeedbackBase m d 0+2:ℕ):ℝ≥0))
    rw [(quarticFeedbackBase_values m d).1]
    apply NNReal.coe_le_coe.mp
    push_cast
    linarith only [work,count.property,Nat.cast_nonneg (α:=ℝ) m]
  · have receipt := cubic h
    have allowance := reserve h
    subst i
    change _ ≤ max mean (((3:ℕ):ℝ≥0)*count + (src + ((quarticFeedbackBase m d 1+2:ℕ):ℝ≥0)))
    by_cases many : (d:ℝ) ≤ 2*(count:ℝ)
    · apply le_trans _ (le_max_right _ _)
      rw [(quarticFeedbackBase_values m d).2.1]
      apply NNReal.coe_le_coe.mp
      push_cast
      linarith only [work,many,Nat.cast_nonneg (α:=ℝ) m]
    · apply le_trans _ (le_max_left _ _)
      dsimp only [quarticFeedbackOrder] at receipt
      rw [receipt,(quarticFeedbackBase_values m d).1]
      rw [(quarticFeedbackBase_values m d).1] at allowance
      apply NNReal.coe_le_coe.mp
      have high := NNReal.coe_le_coe.mpr allowance
      push_cast at high ⊢
      linarith only [high,work,lt_of_not_ge many,Nat.cast_nonneg (α:=ℝ) m]

#print axioms history_fine_loss_arithmetic

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (raw t).buffered)
local notation "cutsₛ" => (nativeGridCountRate «ι» n)
local notation:max "pricesₛ" K:arg => (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m)
local notation:max "bookₛ" K:arg => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis atlas win r m raw K)


theorem history_fine_return_loss
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss = cost.primaryCount.loss + ((quarticFeedbackOrder m depthₛ:ℕ):ℝ≥0))
    (reserve : ((8*(quarticFeedbackBase m depthₛ 0+3):ℕ):ℝ≥0) ≤ (cost.mean 1).loss)
    (t : Fin 2) {s : ℕ} (steps : s ≤ 2*depthₛ+2) :
    let quote := pricesₛ cost
    let word := (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (ratesₛ t.castSucc) (quarticFeedbackBase m depthₛ t.castSucc) depthₛ (quote.det t.castSucc)).2
    let src := ((bookₛ cost).1 t.castSucc).positiveRate
    let many := mixedActiveSeedRate (t.val+2) quote.primaryCount (ForcingSeedRate.fixed cutsₛ) (src.times word)
    quote.primaryCount.loss + (src.loss + ((s+1:ℕ):ℝ≥0)) ≤ max (cost.mean t).loss many.loss := by
  intro quote word src many
  have w : word.loss = ((quarticFeedbackBase m depthₛ t.castSucc+2:ℕ):ℝ≥0) :=
    (prepaidGridReturn_spec (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (ratesₛ t.castSucc) (quarticFeedbackBase m depthₛ t.castSucc)
      depthₛ (quote.det t.castSucc)).2
  change _ ≤ max (cost.mean t).loss
    (0+((t.val+2:ℕ):ℝ≥0)*quote.primaryCount.loss+(src.loss+word.loss))
  rw [zero_add,w]
  refine history_fine_loss_arithmetic m depthₛ t quote.primaryCount.loss src.loss
    (cost.mean t).loss ?_ (by intro h; rw [h]; exact reserve) steps
  intro ht
  subst t
  let C := quote.primaryCount.loss
  let p := quote.primary.loss
  let g := quarticFeedbackBase m depthₛ 0
  let slot := (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (ratesₛ 0) g depthₛ (quote.det 0)).2
  have power : slot.loss = ((g+2:ℕ):ℝ≥0) :=
    (prepaidGridReturn_spec (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (ratesₛ 0) g depthₛ (quote.det 0)).2
  have previous : ((bookₛ cost).2 1).loss = 2*C+((p+p)+((g+2:ℕ):ℝ≥0)) := by
    change max (cost.mean 0).loss
      ((0+((2:ℕ):ℝ≥0)*C)+(0+((0+0+max (0+p+p) (0+p+p))+slot.loss))) = _
    have nn (x : ℝ≥0) : max 0 x = x := max_eq_right bot_le
    simp only [zero,power,max_self,zero_add,nn,show ((2:ℕ):ℝ≥0) = (2:ℝ≥0) by norm_num]
  change src.loss =
    (C+((quarticFeedbackOrder m depthₛ:ℕ):ℝ≥0)) + (2*C +
      (((C+((quarticFeedbackOrder m depthₛ:ℕ):ℝ≥0))+(C+((quarticFeedbackOrder m depthₛ:ℕ):ℝ≥0))) +
        ((g+2:ℕ):ℝ≥0)))
  have hp : C+((quarticFeedbackOrder m depthₛ:ℕ):ℝ≥0) = p := initial.symm
  rw [hp,← previous]
  let old := ((bookₛ cost).2 1).loss
  change 0+0+max (max (0+p+old) (0+old+p)) (max (0+p+old) (0+old+p)) = p+old
  simp only [zero_add,add_comm old p,max_self]

#print axioms history_fine_return_loss

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
