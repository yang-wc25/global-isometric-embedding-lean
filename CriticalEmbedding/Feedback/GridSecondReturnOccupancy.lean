import CriticalEmbedding.Feedback.GridSecondReturnValue

/-!
# Occupied primary bodies at a failed second return

For the oscillatory term of the chosen cell, test the actual two
velocities at the chosen point. Only the words with nonzero folded
coefficient there need to be counted. All signed summands are retained
and the constant alternative requires no active primary.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback.PhysicalBand

variable {n : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n

section Point

variable {κ Cut : Type*} [DecidableEq κ] [Fintype Cut]
  {site : MixedPhysicalSite κ L n M} {U V Z : MixedPhysicalWeight κ n M}
local notation "Row" => κ →₀ ℤ

/-- A live diagonal word belongs to the primary alphabet at this
observation. The two signs in the folded coefficient are both tested. -/
theorem MixedPrimaryCover.second_active_word (cover : MixedPrimaryCover site U)
    (V Z : MixedPhysicalWeight κ n M) (j : L) (y v : X) (m : Row)
    (live : foldedIntegerSource (site.forcing U V Z 0 j v v y) m ≠ 0) :
    m ∈ integerPrimaryWords
      (integerObservedPrimaries site.chart cover.source cover.body cover.primary j y) 2 := by
  let P := integerObservedPrimaries site.chart cover.source cover.body cover.primary j y
  let k := U.carriers (site.phase j) (site.wavelength j)
  have velocity : IntegerVelocityWordsAt k P 1 (site.chart j) y v :=
    integerPrimaryVelocity_of_placements k site.chart cover.source cover.body cover.primary
      j y v cover.realBody cover.imagBody cover.label
  have table : IntegerTableOn P 2 (site.forcing U V Z 0 j v v y) :=
    (physicalGram_integerTableOn k k P 1 1 (site.chart j) y v v velocity velocity).neg
  change m ∈ integerPrimaryWords P 2
  by_contra absent
  have opposite : -m ∉ integerPrimaryWords P 2 := fun yes ↦
    absent (by simpa using integerPrimaryWords_neg yes)
  obtain ⟨p,q⟩ := table m absent
  obtain ⟨r,s⟩ := table (-m) opposite
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 live
  simp [p,q,r,s] at present

private theorem occupied_sum_bound (S : Finset Row) (phase source : Row → ℂ)
    (unit : ∀ m, ‖phase m‖ = 1) (w : ℝ)
    {C : ℝ} (cap : ((S.filter fun m ↦ source m ≠ 0).card:ℝ) ≤ C)
    {bound : ℝ} (nonneg : 0 ≤ bound) (paid : ∀ m ∈ S, source m ≠ 0 → ‖source m‖ ≤ bound) :
    |w * ∑ m ∈ S, (phase m * source m).re| ≤ |w| * (C*bound) := by
  let active := S.filter fun m ↦ source m ≠ 0
  have keep : (∑ m ∈ active, (phase m * source m).re) =
      ∑ m ∈ S, (phase m * source m).re := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm off
    have gone : source m = 0 := by
      by_contra seen
      exact off (Finset.mem_filter.mpr ⟨hm,seen⟩)
    rw [gone,mul_zero,Complex.zero_re]
  rw [abs_mul,← keep]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg w)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ active, bound := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      obtain ⟨inside,seen⟩ := Finset.mem_filter.mp hm
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul,unit,one_mul]
      exact paid m inside seen
    _ = (active.card:ℝ)*bound := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C*bound := mul_le_mul_of_nonneg_right cap nonneg

variable (G : RegisteredGridSpectrum site U V Z 0 Cut)

/-- Keep the complete sum on the original grid and the original live
entry. The count and the test against any uniform coefficient bound use
only the cover of the same primary draw. -/
def GridSecondOccupancyAt (cover : MixedPrimaryCover site U) (c : Cut) (y v : X) (B : ℝ) : Prop :=
  let j := G.origin c
  let x := (site.chart j).symm y
  let w := G.partition c x
  let row := site.forcing U V Z 0 j v v y
  let term := fun m ↦
    (materialIntegerPhase m (site.phase j) (site.wavelength j) y * foldedIntegerSource row m).re
  let active := (G.labels c).filter fun m ↦ foldedIntegerSource row m ≠ 0
  let alphabet := integerObservedPrimaries site.chart cover.source cover.body cover.primary j y
  let C := (1+2*(cover.countRate:ℝ))^2 * site.amplitude^(-(2*(cover.loss:ℝ)))
  B/4 < |w * row.1 0| ∨
    (B/4 < |w * ∑ m ∈ G.labels c, term m| ∧
      (active.card:ℝ) ≤ C ∧
      (∀ m ∈ active, m ∈ integerPrimaryWords alphabet 2 ∧
        (∑ k ∈ m.support, |(m k:ℝ)|) ≤ 2 ∧
        ∀ k ∈ m.support, ∃ i, cover.primary i = k ∧
          x ∈ (site.chart (cover.source i)).symm '' cover.body i) ∧
      (∀ bound : ℝ, 0 ≤ bound → (∀ m ∈ active, ‖foldedIntegerSource row m‖ ≤ bound) →
        B/4 < |w| * (C*bound)) ∧
      ∃ m ∈ G.labels c, m ∈ active ∧ m ≠ 0 ∧ foldedIntegerSource row m ≠ 0 ∧
        ∃ a : Fin G.count, mixedGridCell G.labels a = c ∧ mixedGridLabel G.labels a = m ∧
          G.entry a j y v v = w * term m ∧ G.entry a j y v v ≠ 0)

/-- Use the overlap bound at the supplied point. The proof never
chooses another witness on the closed mask. -/
theorem RegisteredGridSpectrum.second_return_occupancy
    (cover : MixedPrimaryCover site U) (c : Cut) (y v : X) (B : ℝ)
    (obs : y ∈ site.obs (G.origin c)) (source : GridSecondReturnAt G c y v B) :
    GridSecondOccupancyAt G cover c y v B := by
  unfold GridSecondOccupancyAt
  intro j x w row term active alphabet C
  rcases source with mean | ⟨sum,m,member,nz,live,entry⟩
  · exact Or.inl mean
  have words : active ⊆ integerPrimaryWords alphabet 2 := by
    intro l hl
    exact cover.second_active_word V Z j y v l (Finset.mem_filter.mp hl).2
  have count : (alphabet.card:ℝ) ≤ (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ)) := by
    apply le_trans _ (cover.count j y obs)
    exact_mod_cast integerObservedPrimaries_card site.chart cover.source cover.body cover.primary j y
  have cap : (active.card:ℝ) ≤ C := by
    have price := integerWords_count_of_overlap alphabet 2 site.positive site.small
      cover.countRate.2 cover.loss.2 count
    have sub : (active.card:ℝ) ≤ ((integerPrimaryWords alphabet 2).card:ℝ) := by
      exact_mod_cast Finset.card_le_card words
    exact sub.trans (by simpa only [Nat.cast_ofNat] using price)
  refine Or.inr ⟨sum,cap,?_,?_,m,member,Finset.mem_filter.mpr ⟨member,live⟩,nz,live,entry⟩
  · intro l hl
    have word := words hl
    obtain ⟨support,mass⟩ := integerPrimaryWords_support_mass word
    refine ⟨word,by simpa only [Nat.cast_ofNat] using mass,?_⟩
    intro k hk
    obtain ⟨i,hi,key⟩ := Finset.mem_image.mp (support hk)
    exact ⟨i,key,(Finset.mem_filter.mp hi).2⟩
  intro bound nonneg paid
  apply lt_of_lt_of_le sum
  exact occupied_sum_bound (G.labels c)
    (fun l ↦ materialIntegerPhase l (site.phase j) (site.wavelength j) y)
    (foldedIntegerSource row) (fun l ↦ materialIntegerPhase_unit l _ _ _) w cap nonneg
    (fun l hl seen ↦ paid l (Finset.mem_filter.mpr ⟨hl,seen⟩))

end Point

section History

variable [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "Reg" => (ℕ ⊕ ℕ)

/-- The grid direction precedes the primary draw. Its original observation
ball gives the pointwise overlap estimate for that very draw. -/
theorem GridSecondForcingAt.history_second_occupancy
    (site : MixedPhysicalSite Reg L n M) (i : L) (z : X)
    {B : ℝ} (nonneg : 0 ≤ B)
    (failed : GridSecondForcingAt site.atlas site.center site.scale site.demand i z B)
    (origin : L → X) (mesh : {s : ℝ // 0 < s}) (box : Finset (Fin n → ℤ))
    (enough : ∀ j x, x ∈ tsupport (site.atlas.part j) →
      gridCardinalStencil (nativeChart (site.chart j) (origin j) mesh x) ⊆ box) :
    let x := (site.chart i).symm z
    let N := (Fintype.card L * 2^n : ℕ)
    let under := B / (site.atlas.activeTaylorPrice^2 * (N:ℝ))
    let P := physicalGridPartition site.atlas site.center site.scale origin mesh box enough
    ∃ c : (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ))),
      let j := c.val.1
      let e := site.chart j
      let y := e x
      let w := P c x
      0 < w ∧ (∀ d, P d x ≤ w) ∧ 1 ≤ (N:ℝ) * w ∧ e.symm y = x ∧
      y ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh j c.val.2 ∧
      Metric.ball y site.atlas.radius ⊆ site.obs j ∧
      ∃ v : X, v ≠ 0 ∧ under * ‖v‖^2 < |w * quarticPacketComponent e v v site.demand.val y| ∧
        ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U),
          let G := historyMixedSpectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
          (under * ‖v‖^2)/2 < |w *
            quarticPacketComponent e v v (quarticSecondForcing site.demand U.weight) y| ∨
            GridSecondOccupancyAt G cover c y v (under * ‖v‖^2) := by
  intro x N under P
  obtain ⟨c,pos,mx,paid,same,body,ball,v,nz,loud,split⟩ :=
    GridSecondForcingAt.history_second_return site i z nonneg failed origin mesh box enough
  refine ⟨c,?_⟩
  intro j e y w
  refine ⟨pos,mx,paid,same,body,ball,v,nz,loud,?_⟩
  intro U cover G
  rcases split U cover with rest | source
  · exact Or.inl rest
  have obs : y ∈ site.obs j := ball (Metric.mem_ball_self site.atlas.radius_pos)
  exact Or.inr (G.second_return_occupancy cover c y v _ obs source)

end History

#print axioms MixedPrimaryCover.second_active_word
#print axioms GridSecondOccupancyAt
#print axioms RegisteredGridSpectrum.second_return_occupancy
#print axioms GridSecondForcingAt.history_second_occupancy

end CriticalEmbedding.Convergence
end
