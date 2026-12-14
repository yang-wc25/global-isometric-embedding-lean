import CriticalEmbedding.Feedback.GridSecondFoldedThreshold

/-!
# A real principal value over the second return threshold

The large coefficient found by its complex norm need not have a large
real part in the given phase. Instead, sum the actual weighted real terms
over the same active labels. A large term has a large physical grid entry
at the owner, and therefore a large folded coefficient at that very point.
-/

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Reg" => (ℕ ⊕ ℕ)

private theorem large_weighted_member {Label : Type*} (labels active : Finset Label)
    (term : Label → ℝ) (w : ℝ) (sub : active ⊆ labels)
    (off : ∀ l ∈ labels, l ∉ active → term l = 0)
    {limit B : ℝ} (cap : (active.card:ℝ)*limit ≤ B)
    (heavy : B < |w * ∑ l ∈ labels, term l|) :
    ∃ l ∈ active, limit < |w * term l| := by
  have keep : (∑ l ∈ active, term l) = ∑ l ∈ labels, term l := Finset.sum_subset sub off
  rw [← keep,Finset.mul_sum] at heavy
  by_contra none
  apply (not_le_of_gt heavy)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ active, limit :=
      Finset.sum_le_sum fun l hl ↦ le_of_not_gt fun large ↦ none ⟨l,hl,large⟩
    _ = (active.card:ℝ)*limit := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ B := cap

/-- The observed count times the entry threshold fits one fourth of the
weighted demand price, uniformly over the permitted run exponents. -/
theorem grid_second_price_times_card {e h β price scale C A q count : ℝ}
    (ep : 0 < e) (hp : 0 < h) (unit : h ≤ 1) (fine : 2*β ≤ e/4096)
    (nn : 0 ≤ C) (an : 0 ≤ A) (qn : 0 ≤ q)
    (sp : 0 < scale) (paid : h^(e/20000)*(4*C*A*scale) ≤ price)
    (size : count ≤ C*h^(-(e/720))) :
    count*(A*q*h^(9/8-β+e/640)) ≤ (price*h^(9/8:ℝ)/scale)*q/4 := by
  have decay : h^(-(e/720))*h^(9/8-β+e/640) ≤ h^(9/8:ℝ)*h^(e/20000) := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [ep,fine])
  calc
    _ ≤ C*h^(-(e/720))*(A*q*h^(9/8-β+e/640)) := mul_le_mul_of_nonneg_right size
      (mul_nonneg (mul_nonneg an qn) (Real.rpow_nonneg hp.le _))
    _ = C*(A*q)*(h^(-(e/720))*h^(9/8-β+e/640)) := by ring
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

/-- Any actual mode reading that slot has this diagonal real part.
This equality does not require a bound on the carrier. -/
theorem RegisteredGridSpectrum.second_diagonal_read
    (data : QuarticComponentData n L G.count) (a : Fin G.count) (read : G.reads data a)
    (j : L) (y v : X) (target : y ∈ (site.chart j).target) :
    (data.carrier j a y * data.principal j a v v y).re = G.entry a j y v v := by
  rw [read j y target v v]
  ring

/-- In the oscillatory case the old live entry remains a witness.
The second label is chosen by its actual weighted real contribution.
Both readings are made on the given diagonal and in the same chart. -/
def GridSecondEntryAt (cover : MixedPrimaryCover site U) (c : Cut) (y v : X)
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
        limit < ‖foldedIntegerSource row l‖ ∧
        ∃ a : Fin G.count, mixedGridCell G.labels a = c ∧ mixedGridLabel G.labels a = l ∧
          G.entry a j y v v = w * term l ∧ limit < |G.entry a j y v v| ∧
          ∀ data : QuarticComponentData n L G.count, G.reads data a →
            limit < |(data.carrier j a y * data.principal j a v v y).re|)

/-- Use the actual cardinal bound on the active coefficients in the
complete signed sum. The weight is included before picking the label. -/
theorem RegisteredGridSpectrum.second_entry_of_price
    (cover : MixedPrimaryCover site U) (r : ℕ) (cost : NativeGridSeedCosts)
    (A : ℝ≥0) (β : ℝ) (fine : 2*β ≤ blockExponent r/4096)
    (c : Cut) (y v : X) (target : y ∈ (site.chart (G.origin c)).target)
    (price scale : ℝ) (sp : 0 < scale)
    (paid : site.amplitude^(blockExponent r/20000)*
      (4*(1+2*(cost.primaryCount.coefficient:ℝ))^2*(A:ℝ)*scale) ≤ price)
    (source : GridSecondPaidAt G cover r cost c y v
      ((price*site.amplitude^(9/8:ℝ)/scale)*‖v‖^2)) :
    GridSecondEntryAt G cover c y v ((price*site.amplitude^(9/8:ℝ)/scale)*‖v‖^2)
      ((A:ℝ)*‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640)) := by
  unfold GridSecondEntryAt
  intro j x w row term bodies
  rcases source with mean | ⟨sum,count,_,m,selected,nz,live,mass,here,entry⟩
  · exact Or.inl mean
  refine Or.inr ⟨sum,⟨m,selected,nz,live,⟨mass,here⟩,entry⟩,?_⟩
  let active := (G.labels c).filter fun l ↦ foldedIntegerSource row l ≠ 0
  let limit := (A:ℝ)*‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640)
  have off : ∀ l ∈ G.labels c, l ∉ active → term l = 0 := by
    intro l member missing
    have gone : foldedIntegerSource row l = 0 := by
      by_contra seen
      exact missing (Finset.mem_filter.mpr ⟨member,seen⟩)
    simp only [term,gone,mul_zero,Complex.zero_re]
  have cap := grid_second_price_times_card (blockExponent_pos r) site.positive site.small fine
    (sq_nonneg _) A.property (sq_nonneg ‖v‖) sp paid count
  obtain ⟨l,hl,large⟩ := large_weighted_member (G.labels c) active term w
    (Finset.filter_subset _ _) off cap sum
  obtain ⟨member,seen⟩ := Finset.mem_filter.mp hl
  have signed : l ∈ selectedReturnWordSet (G.palette c) ((0 : Fin 3).val+2)
      (G.body c) (site.forcing U U U 0 j) := member
  have bound : |w * term l| ≤ ‖foldedIntegerSource row l‖ := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w from G.partition.nonneg c x)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (G.partition.le_one c x)).trans ?_
    unfold term
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,materialIntegerPhase_unit,one_mul]
  have word := cover.second_active_word U U j y v l seen
  obtain ⟨inside,size⟩ := integerPrimaryWords_support_mass word
  obtain ⟨a,cell,label,read⟩ := G.selected_owner_entry c y v target l member
  have loud : limit < |G.entry a j y v v| := large.trans_eq (congrArg abs read.symm)
  refine ⟨l,member,(selectedReturnWordSet_spec signed).1,seen,⟨?_,?_⟩,large.trans_le bound,
    a,cell,label,read,loud,?_⟩
  · simpa only [Nat.cast_ofNat] using size
  · intro k hk
    obtain ⟨i,hi,key⟩ := Finset.mem_image.mp (inside hk)
    exact ⟨i,key,(Finset.mem_filter.mp hi).2⟩
  intro data realized
  rw [G.second_diagonal_read data a realized j y v target]
  exact loud

end Cell

section History

variable {J S F : Type*} {q : ℕ} [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [T2Space M] [CompactSpace M]

/-- The maximal cell comes before the primary draw and its actual
cover. Its positive partition weight places the point in the owner
chart, so the real reading uses the unchanged chart direction. -/
theorem GridSecondForcingAt.history_second_entry
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas L n M)
    (windows : FeedbackMaterialWindows atlas Reg)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (ε : {a : ℝ // 0 < a}) (A : ℝ≥0) :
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
            GridSecondEntryAt G cover c y v (under * ‖v‖^2)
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
  have owns : x ∈ e.source := (G.carries c x pos.ne').1
  exact Or.inr (G.second_entry_of_price cover r cost A β fine c y v (e.map_source owns)
    price _ sp budget source)

end History

#print axioms grid_second_price_times_card
#print axioms RegisteredGridSpectrum.second_diagonal_read
#print axioms GridSecondEntryAt
#print axioms RegisteredGridSpectrum.second_entry_of_price
#print axioms GridSecondForcingAt.history_second_entry

end CriticalEmbedding.Convergence
end
