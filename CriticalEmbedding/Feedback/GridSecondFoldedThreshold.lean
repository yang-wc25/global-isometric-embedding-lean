import CriticalEmbedding.Feedback.GridSecondReturnPrice

/-!
# A folded coefficient above a fixed threshold

Buy the threshold before the physical state. The scale of the first
field remains its actual run exponent. A large signed sum on the
chosen cell forces a large folded coefficient there. That word need
not be the previously witnessed nonzero real entry.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Reg" => (ℕ ⊕ ℕ)
local notation "Pos" => {a : ℝ // 0 < a}

section Threshold

variable [Fintype L] [T2Space M]

/-- Include the original demand allowance. The atlas, count coefficient
and proposed bound are fixed before the amplitude and any grid. -/
def gridSecondFoldedEntry (atlas : BufferedScalarAtlas L n M)
    (r : ℕ) (ε : Pos) (cost : NativeGridSeedCosts) (A : ℝ≥0) : Pos :=
  let N := (Fintype.card L * 2^n : ℕ)
  let scale := atlas.activeTaylorPrice^2 * (N:ℝ)
  let C := (1+2*(cost.primaryCount.coefficient:ℝ))^2
  let value := demandValueAllowance atlas r ε
  let entry := fixedSourceThreshold (4*C*(A:ℝ)*scale) (blockExponent r/20000) value
  have nn : 0 ≤ scale := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have budget : 0 ≤ 4*C*(A:ℝ)*scale :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) A.property) nn
  have gap : 0 < blockExponent r/20000 := div_pos (blockExponent_pos r) (by norm_num)
  ⟨min (demandValueEntry atlas r ε:ℝ) entry,
    lt_min (demandValueEntry atlas r ε).property (fixedSourceThreshold_spec budget gap value.property).1⟩

theorem gridSecondFoldedEntry_spec (atlas : BufferedScalarAtlas L n M)
    (r : ℕ) (ε : Pos) (cost : NativeGridSeedCosts) (A : ℝ≥0)
    {h : ℝ} (hp : 0 < h) (small : h ≤ (gridSecondFoldedEntry atlas r ε cost A:ℝ)) :
    let N := (Fintype.card L * 2^n : ℕ)
    let scale := atlas.activeTaylorPrice^2 * (N:ℝ)
    let C := (1+2*(cost.primaryCount.coefficient:ℝ))^2
    h ≤ (demandValueEntry atlas r ε:ℝ) ∧
      h^(blockExponent r/20000)*(4*C*(A:ℝ)*scale) ≤ (demandValueAllowance atlas r ε:ℝ) := by
  intro N scale C
  let value := demandValueAllowance atlas r ε
  change h ≤ min (demandValueEntry atlas r ε:ℝ)
    (fixedSourceThreshold (4*C*(A:ℝ)*scale) (blockExponent r/20000) value) at small
  have nn : 0 ≤ scale := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have budget : 0 ≤ 4*C*(A:ℝ)*scale :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) A.property) nn
  have gap : 0 < blockExponent r/20000 := div_pos (blockExponent_pos r) (by norm_num)
  refine ⟨small.trans (min_le_left _ _),?_⟩
  simpa only [one_mul,pow_one] using (fixedSourceThreshold_spec budget gap value.property).2.2
    h 1 hp (small.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl _ budget le_rfl

end Threshold

private theorem paid_second_sum {e h β price scale C A q w : ℝ}
    (ep : 0 < e) (hp : 0 < h) (unit : h ≤ 1) (fine : 2*β ≤ e/4096)
    (nn : 0 ≤ C) (an : 0 ≤ A) (qn : 0 ≤ q) (wp : |w| ≤ 1)
    (sp : 0 < scale) (paid : h^(e/20000)*(4*C*A*scale) ≤ price) :
    |w|*((C*(A*q))*h^(9/8-β+e/5760)) ≤ (price*h^(9/8:ℝ)/scale)*q/4 := by
  have decay : h^(9/8-β+e/5760) ≤ h^(9/8:ℝ)*h^(e/20000) := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [ep,fine])
  calc
    _ ≤ C*(A*q)*h^(9/8-β+e/5760) := mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg nn (mul_nonneg an qn)) (Real.rpow_nonneg hp.le _)) wp
    _ ≤ C*(A*q)*(h^(9/8:ℝ)*h^(e/20000)) :=
      mul_le_mul_of_nonneg_left decay (mul_nonneg nn (mul_nonneg an qn))
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      apply (le_div_iff₀ sp).mpr
      calc
        _ = (h^(e/20000)*(4*C*A*scale))*h^(9/8:ℝ)*q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg hp.le _)) qn

section Cell

variable {Cut : Type*} [Fintype Cut] {site : MixedPhysicalSite Reg L n M}
  {U : MixedPhysicalWeight Reg n M} (G : RegisteredGridSpectrum site U U U 0 Cut)

/-- The previously detected nonzero real reading and the large
coefficient are two separate conclusions. Both labels occur on this
cell and their primary bodies contain the same physical point. -/
def GridSecondFoldedAt (cover : MixedPrimaryCover site U) (c : Cut) (y v : X)
    (B limit : ℝ) : Prop :=
  let j := G.origin c
  let x := (site.chart j).symm y
  let w := G.partition c x
  let row := site.forcing U U U 0 j v v y
  let term := fun l ↦
    (materialIntegerPhase l (site.phase j) (site.wavelength j) y * foldedIntegerSource row l).re
  let bodies := fun l : Reg →₀ ℤ ↦
    (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 2 ∧
      ∀ k ∈ l.support, ∃ i, cover.primary i = k ∧
        x ∈ (site.chart (cover.source i)).symm '' cover.body i
  B/4 < |w * row.1 0| ∨
    (B/4 < |w * ∑ l ∈ G.labels c, term l| ∧
      (∃ m ∈ G.labels c, m ≠ 0 ∧ foldedIntegerSource row m ≠ 0 ∧ bodies m ∧
        ∃ a : Fin G.count, mixedGridCell G.labels a = c ∧ mixedGridLabel G.labels a = m ∧
          G.entry a j y v v = w * term m ∧ G.entry a j y v v ≠ 0) ∧
      ∃ l ∈ G.labels c, l ≠ 0 ∧ foldedIntegerSource row l ≠ 0 ∧ bodies l ∧
        limit < ‖foldedIntegerSource row l‖)

/-- Test the complete sum at p = 9/8 minus the actual beta. The
strict bound contradicts a uniform estimate on all live coefficients. -/
theorem RegisteredGridSpectrum.second_folded_of_price
    (cover : MixedPrimaryCover site U) (r : ℕ) (cost : NativeGridSeedCosts)
    (A : ℝ≥0) (β : ℝ) (fine : 2*β ≤ blockExponent r/4096)
    (c : Cut) (y v : X) (price scale : ℝ) (sp : 0 < scale)
    (paid : site.amplitude^(blockExponent r/20000)*
      (4*(1+2*(cost.primaryCount.coefficient:ℝ))^2*(A:ℝ)*scale) ≤ price)
    (source : GridSecondPaidAt G cover r cost c y v
      ((price*site.amplitude^(9/8:ℝ)/scale)*‖v‖^2)) :
    GridSecondFoldedAt G cover c y v ((price*site.amplitude^(9/8:ℝ)/scale)*‖v‖^2)
      ((A:ℝ)*‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640)) := by
  unfold GridSecondFoldedAt
  intro j x w row term bodies
  rcases source with mean | ⟨sum,_,force,m,selected,nz,live,mass,here,entry⟩
  · exact Or.inl mean
  refine Or.inr ⟨sum,⟨m,selected,nz,live,⟨mass,here⟩,entry⟩,?_⟩
  let active := (G.labels c).filter fun l ↦ foldedIntegerSource row l ≠ 0
  let limit := (A:ℝ)*‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640)
  have found : ∃ l ∈ active, limit < ‖foldedIntegerSource row l‖ := by
    by_contra none
    have every (l) (hl : l ∈ active) : ‖foldedIntegerSource row l‖ ≤ limit :=
      le_of_not_gt fun large ↦ none ⟨l,hl,large⟩
    have loud := force (9/8-β) ((A:ℝ)*‖v‖^2) (mul_nonneg A.property (sq_nonneg _)) every
    have unit : |w| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ w from G.partition.nonneg c x)]
      exact G.partition.le_one c x
    exact (not_lt_of_ge (paid_second_sum (blockExponent_pos r) site.positive site.small
      fine (sq_nonneg _) A.property (sq_nonneg ‖v‖) unit sp paid)) loud
  obtain ⟨l,hl,large⟩ := found
  obtain ⟨member,seen⟩ := Finset.mem_filter.mp hl
  have signed : l ∈ selectedReturnWordSet (G.palette c) ((0 : Fin 3).val+2)
      (G.body c) (site.forcing U U U 0 j) := member
  have word := cover.second_active_word U U j y v l seen
  obtain ⟨inside,size⟩ := integerPrimaryWords_support_mass word
  refine ⟨l,member,(selectedReturnWordSet_spec signed).1,seen,⟨?_,?_⟩,large⟩
  · simpa only [Nat.cast_ofNat] using size
  intro k hk
  obtain ⟨i,hi,key⟩ := Finset.mem_image.mp (inside hk)
  exact ⟨i,key,(Finset.mem_filter.mp hi).2⟩

end Cell

section History

variable {J S F : Type*} {q : ℕ} [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [T2Space M] [CompactSpace M]

/-- The same state, price, atlas and run beta feed the actual history
spectrum. Both the cutoff and the proposed coefficient bound are fixed
before the state, the failing point, the partition and the first draw. -/
theorem GridSecondForcingAt.history_second_folded
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas L n M)
    (windows : FeedbackMaterialWindows atlas Reg)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (ε : Pos) (A : ℝ≥0) :
    let par := pricedGridParameters (κ:=Reg) (q:=q) stress dual basis atlas windows.geometry r m rates cost
    let price := (demandValueAllowance atlas r ε:ℝ)
    let entry := (gridSecondFoldedEntry atlas r ε cost A:ℝ)
    ∀ (centers : L → X) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
      (b : TransferBlock) (g : Reference.Draft.Metric n M)
      (Fstar : M → CriticalEmbedding.E (criticalDim n))
      (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
      (μ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
      (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
      (state : PhysicalIterationState (n:=n) (M:=M)), state.amplitude ≤ entry →
    let site := physicalMixedSite atlas windows.geometry centers s hs b g Fstar smooth μ mp unit
      r β positive fine state windows.phase windows.wavelength
    let B := price*state.amplitude^(9/8:ℝ)
    ∀ (i : L) (z : X),
      GridSecondForcingAt atlas centers s site.demand i z B →
    ∀ (origin : L → X) (mesh : {a : ℝ // 0 < a}) (box : Finset (Fin n → ℤ))
      (enough : ∀ j x, x ∈ tsupport (atlas.part j) →
        gridCardinalStencil (nativeChart (site.chart j) (origin j) mesh x) ⊆ box),
    let x := (site.chart i).symm z
    let N := (Fintype.card L * 2^n : ℕ)
    let under := B / (atlas.activeTaylorPrice^2 * (N:ℝ))
    let P := physicalGridPartition atlas centers s origin mesh box enough
    ∃ c : (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ))),
      let j := c.val.1
      let e := site.chart j
      let y := e x
      let w := P c x
      0 < w ∧ (∀ d, P d x ≤ w) ∧ 1 ≤ (N:ℝ) * w ∧ e.symm y = x ∧
      y ∈ physicalGridSourceBody atlas centers s origin mesh j c.val.2 ∧
      Metric.ball y atlas.radius ⊆ site.obs j ∧
      ∃ v : X, v ≠ 0 ∧ under * ‖v‖^2 < |w * quarticPacketComponent e v v site.demand.val y| ∧
        ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U),
          cover.countRate ≤ cost.primaryCount.coefficient →
          (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(par.β+par.η) →
          let G := historyMixedSpectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
          (under * ‖v‖^2)/2 < |w *
            quarticPacketComponent e v v (quarticSecondForcing site.demand U.weight) y| ∨
            GridSecondFoldedAt G cover c y v (under * ‖v‖^2)
              ((A:ℝ)*‖v‖^2*state.amplitude^(9/8-β+blockExponent r/640)) := by
  intro par price entry centers s hs b g Fstar smooth μ mp unit β positive fine state small site B
    i z failed origin mesh box enough x N under P
  have nonneg : 0 ≤ B := mul_nonneg (demandValueAllowance atlas r ε).property.le
    (Real.rpow_nonneg state.positive.le _)
  have budget := (gridSecondFoldedEntry_spec atlas r ε cost A state.positive small).2
  obtain ⟨c,pos,mx,paid,same,body,ball,v,nz,loud,split⟩ :=
    GridSecondForcingAt.history_second_price (q:=q) stress dual basis atlas windows r m rates cost
      centers s hs b g Fstar smooth μ mp unit β positive fine state i z B nonneg failed
      origin mesh box enough
  refine ⟨c,?_⟩
  intro j e y w
  refine ⟨pos,mx,paid,same,body,ball,v,nz,loud,?_⟩
  intro U cover many loss G
  rcases split U cover many loss with rest | source
  · exact Or.inl rest
  have count : 0 < (N:ℝ) := by
    apply lt_of_not_ge
    intro off
    exact (not_le_of_gt zero_lt_one) (paid.trans (mul_nonpos_of_nonpos_of_nonneg off pos.le))
  have sp : 0 < atlas.activeTaylorPrice^2 * (N:ℝ) :=
    mul_pos (pow_pos (zero_lt_one.trans_le atlas.one_le_activeTaylorPrice) 2) count
  exact Or.inr (G.second_folded_of_price cover r cost A β fine c y v price _ sp budget source)

end History

#print axioms gridSecondFoldedEntry
#print axioms gridSecondFoldedEntry_spec
#print axioms GridSecondFoldedAt
#print axioms RegisteredGridSpectrum.second_folded_of_price
#print axioms GridSecondForcingAt.history_second_folded

end CriticalEmbedding.Convergence
end
