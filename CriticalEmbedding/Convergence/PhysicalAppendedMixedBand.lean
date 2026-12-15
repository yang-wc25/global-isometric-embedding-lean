import CriticalEmbedding.Convergence.PhysicalAppendedJointPalette
import CriticalEmbedding.Convergence.PhysicalAppendedExitWidth

/-! The fastest surviving wavelength of each actual joint word.
The pair estimate is the native integer estimate from FourthLattice;
the range is derived here from the live selector and occupied menus.
A paid determinant is a genuine remaining input. -/
noncomputable section
open Set Function Filter Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence

/-- Choose the first letter among the genuinely fastest surviving modes.
This allows the third, independent wavelength along with the two old ones. -/
theorem fourth_site_fastest_pair {Key : Type*} [DecidableEq Key]
    (word : Key →₀ ℤ) (wave : Key → ℝ) {h e γ : ℝ}
    (hp : 0 < h) (multiple : 1 < word.support.card)
    (band : ∀ a ∈ word.support, h^(e + 2*γ) ≤ wave a ∧ wave a ≤ h^e)
    (mass : (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4) :
    ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
      let coeff := fun i ↦ (word i : ℝ) * (wave a / wave i)
      1 ≤ |coeff a| ∧ ∀ i ∈ word.support,
        wave a ≤ wave i ∧ h^(2*γ) ≤ |coeff i| ∧ |coeff i| ≤ 4 := by
  classical
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp multiple
  obtain ⟨a,ha,first⟩ := Finset.exists_min_image word.support wave ⟨u,hu⟩
  have second : ∃ b ∈ word.support, a ≠ b := by
    by_cases eq : a = u
    · exact ⟨v,hv,by rw [eq]; exact ne⟩
    · exact ⟨u,hu,eq⟩
  obtain ⟨b,hb,ab⟩ := second
  have lower (i) (hi : i ∈ word.support) : 1 ≤ |(word i : ℝ)| := by
    have nz := Finsupp.mem_support_iff.mp hi
    rcases lt_or_gt_of_ne nz with neg | pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      exact_mod_cast (show 1 ≤ -(word i) by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show 1 ≤ word i by omega)
  have pos (i) (hi : i ∈ word.support) : 0 < wave i :=
    (Real.rpow_pos_of_pos hp _).trans_le (band i hi).1
  refine ⟨a,ha,b,hb,ab,?_⟩
  intro coeff
  refine ⟨by simpa only [coeff,div_self (pos a ha).ne',mul_one] using lower a ha,?_⟩
  intro i hi
  have ratio : h^(2*γ) ≤ wave a / wave i := by
    apply (le_div_iff₀ (pos i hi)).mpr
    calc
      _ ≤ h^(2*γ) * h^e := mul_le_mul_of_nonneg_left (band i hi).2 (Real.rpow_nonneg hp.le _)
      _ = h^(e+2*γ) := by rw [mul_comm,Real.rpow_add hp]
      _ ≤ _ := (band a ha).1
  have upper : |(word i:ℝ)| ≤ 4 := (Finset.single_le_sum (f:=fun j ↦ |(word j:ℝ)|)
    (fun _ _ ↦ abs_nonneg _) hi).trans mass
  have nonneg := (Real.rpow_nonneg hp.le _).trans ratio
  simp only [coeff,abs_mul,abs_of_nonneg nonneg]
  exact ⟨first i hi,ratio.trans (le_mul_of_one_le_left nonneg (lower i hi)),
    (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (pos i hi)).2 (first i hi))).trans upper⟩

/-- The new determinant floor is still within the smoothing reserve.
The angular contraction and sublevel exponent are the original ones. -/
theorem fourth_site_determinant_budget (n r : ℕ) (K : ℝ) (hk : 0 ≤ K)
    {h : ℝ} (hp : 0 < h) :
    let P := physicalSamplingParameters n r K hk
    let «D» := P.η + 4 * fourthExitSlope r
    (h^(2*fourthExitSlope r))^2 * h^P.η = h^«D» ∧ «D» ≤ physicalFeedbackMargin r / 4 := by
  intro P «D»
  constructor
  · rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    dsimp only [«D»]
    congr 1
    push_cast
    ring
  · have fee : P.η ≤ blockExponent r / 8192 := (feedbackSamplingEta_spec n r hk).2.1
    dsimp only [«D»,fourthExitSlope,physicalFeedbackMargin]
    linarith only [fee,blockExponent_pos r]

#print axioms fourth_site_fastest_pair
#print axioms fourth_site_determinant_budget
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem mixed_fast_band (n stage : ℕ) (K : ℝ) (hk : 0 ≤ K)
    {h C Δ w : ℝ} (hp : 0 < h) (small : h ≤ 1) (cp : 0 < C) :
    let P := physicalSamplingParameters n stage K hk
    let e := blockExponent stage
    let σ := fourthExitSlope stage
    let δ := h^(e+2*σ)
    let μ := P.η+4*σ
    h^μ ≤ C*Δ →
    δ ≤ w → w ≤ h^e →
      δ ≤ w ∧ w ≤ 1 ∧ 0 < Δ ∧ δ^(1/2:ℝ) ≤ C*Δ ∧
      w/(Real.sqrt w*Δ) ≤ C*h^(physicalFeedbackGain stage) := by
  intro P e σ δ μ paid band fine
  have floor : μ ≤ physicalFeedbackMargin stage / 4 :=
    (fourth_site_determinant_budget n stage K hk hp).2
  have pos : 0 < Δ := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hp _).trans_le paid) cp.le
  have ep : 0 < e := blockExponent_pos stage
  have sp : 0 < σ := (fourthExitSlope_spec stage).1
  have margin : physicalFeedbackMargin stage ≤ e/2 := by
    unfold physicalFeedbackMargin
    change (32/10000)*e ≤ e/2
    linarith
  have half : μ ≤ (e+2*σ)*(1/2) := by
    linarith only [floor,margin,ep,sp]
  have gap : physicalFeedbackGain stage + μ ≤ e*(1/2) := by
    unfold physicalFeedbackGain
    linarith only [floor,margin]
  have root : 0 < w := (Real.rpow_pos_of_pos hp _).trans_le band
  refine ⟨band,fine.trans (Real.rpow_le_one hp.le small ep.le),pos,?_,?_⟩
  · dsimp only [δ]
    rw [←Real.rpow_mul hp.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hp small half).trans paid
  have reduced : Real.sqrt w ≤ C*h^(physicalFeedbackGain stage)*Δ := by
    calc
      _ ≤ Real.sqrt (h^e) := Real.sqrt_le_sqrt fine
      _ = h^(e*(1/2)) := by rw [Real.sqrt_eq_rpow, ←Real.rpow_mul hp.le]
      _ ≤ h^(physicalFeedbackGain stage + μ) := Real.rpow_le_rpow_of_exponent_ge hp small gap
      _ = h^(physicalFeedbackGain stage)*h^μ := Real.rpow_add hp _ _
      _ ≤ h^(physicalFeedbackGain stage)*(C*Δ) :=
        mul_le_mul_of_nonneg_left paid (Real.rpow_nonneg hp.le _)
      _ = _ := by ring
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr root) pos)).mpr
  calc
    w = Real.sqrt w * Real.sqrt w := (Real.mul_self_sqrt root.le).symm
    _ ≤ Real.sqrt w * (C*h^(physicalFeedbackGain stage)*Δ) :=
      mul_le_mul_of_nonneg_left reduced (Real.sqrt_nonneg _)
    _ = _ := by ring
#print axioms mixed_fast_band

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Row" => (Key →₀ ℤ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
  {law : ∀ i, Measure (angle i)} {count : I → ℕ}
  (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))

/-- Actual occupied letters, not all of the ambient countable key space:
old carrier clocks use the two purchased powers; no fallback branch of
the new clock is used by a live secondary letter. -/
theorem selected_clock_palette {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (pos : 0 < h) (small : h ≤ 1) (later : Key → ℝ)
    (U A : Weight) (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (layout : A.weight.count = Fintype.card (selectedSiteLayout atoms))
    (paid : ∀ i : Fin U.weight.count,
      later (.inl i.val) = h^(blockExponent stage) ∨
      later (.inl i.val) = h^(blockExponent stage+2*par.β))
    (B : Set M) :
    let e := blockExponent stage
    let σ := fourthExitSlope stage
    let d := Real.sqrt (h^(e+2*σ))
    let wave := selectedSiteWaves atoms d (later ∘ Sum.swap) ∘ Sum.swap
    ∀ l ∈ U.occupiedLetters B ∪ (secondary A).occupiedLetters B,
      h^(e+2*σ) ≤ wave l ∧ wave l ≤ h^e ∧
      ∀ k : ℕ, l = .inr k → k < Fintype.card (selectedSiteLayout atoms) ∧
        wave l = d^2 := by
  intro e σ d wave l active
  have low : h^(e+2*σ) ≤ h^(e+2*par.β) := fourthExitSlope_width par pos small
  have high : h^(e+2*par.β) ≤ h^e := Real.rpow_le_rpow_of_exponent_ge pos small
    (by linarith only [par.beta_pos])
  rcases Finset.mem_union.mp active with primary|fresh
  · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp primary
    rw [old a] at ha
    have eq : l = .inl a.val := by
      by_contra miss
      exact (Finsupp.mem_support_iff.mp ha) (by
        simp [Finsupp.single_apply,miss,Ne.symm miss])
    subst l
    have trueClock : wave (.inl a.val) = later (.inl a.val) := rfl
    rw [trueClock]
    refine ⟨?_,?_,fun k bad => by cases bad⟩
    · rcases paid a with one|two
      · exact (low.trans high).trans_eq one.symm
      · exact low.trans_eq two.symm
    · rcases paid a with one|two
      · exact one.le
      · exact two.trans_le high
  · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp fresh
    change l ∈ (Finsupp.single (.inr a.val : Key) (1 : ℤ)).support at ha
    have eq : l = .inr a.val := by
      by_contra miss
      exact (Finsupp.mem_support_iff.mp ha) (by
        simp [Finsupp.single_apply,miss,Ne.symm miss])
    subst l
    have within : a.val < Fintype.card (selectedSiteLayout atoms) := by
      rw [← layout]
      exact a.isLt
    have trueClock : wave (.inr a.val) = d^2 := by
      change (if a.val < Fintype.card (selectedSiteLayout atoms) then d^2 else later (.inr a.val)) = d^2
      exact if_pos within
    have exactD : d^2 = h^(e+2*σ) := Real.sq_sqrt (Real.rpow_nonneg pos.le _)
    refine ⟨(trueClock.trans exactD).symm.le,(trueClock.trans exactD).trans_le (low.trans high),?_⟩
    intro k same
    cases same
    exact ⟨within,trueClock⟩
#print axioms selected_clock_palette

/-- The same word returned by the fourth spectrum, with its true
four-letter mass.  The third correction does not introduce any letter:
the three local uses certificates preserve the test set itself. -/
theorem selected_fourth_fastest {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (pos : 0 < h) (small : h ≤ 1) (later : Key → ℝ)
    (site : Site) (U V Z A C : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (layout : A.weight.count = Fintype.card (selectedSiteLayout atoms))
    (paid : ∀ i : Fin U.weight.count,
      later (.inl i.val) = h^(blockExponent stage) ∨
      later (.inl i.val) = h^(blockExponent stage+2*par.β))
    (first : U.hasLetterOrder 1) (second : V.hasLetterOrder 2)
    (quad : site.uses V (site.forcing U U U 0))
    (cubic : site.uses Z (site.forcing U V U 1))
    (reply : site.uses C (site.forcing U (secondary A) U 1))
    (B : Set M) (b : L) (O : Set X) (P : Finset Key)
    (sub : P ⊆ occupiedFeedbackPalette U (V.appendModes (secondary A)) (Z.appendModes C) 2 B)
    (m : Row)
    (selected : m ∈ selectedReturnWordSet P 4 O
      (site.forcing U (V.appendModes (secondary A)) (Z.appendModes C) 2 b))
    (plural : 1 < m.support.card) :
    let σ := fourthExitSlope stage
    let d := Real.sqrt (h^(blockExponent stage+2*σ))
    let wave := selectedSiteWaves atoms d (later ∘ Sum.swap) ∘ Sum.swap
    ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧
      let coeff := fun i ↦ (m i : ℝ) * (wave a / wave i)
      1 ≤ |coeff a| ∧ ∀ i ∈ m.support,
        wave a ≤ wave i ∧ h^(2*σ) ≤ |coeff i| ∧ |coeff i| ≤ 4 := by
  intro σ d wave
  obtain ⟨_,letters,mass,_⟩ := selectedReturnWordSet_spec selected
  rw [local_appended_palette site U V Z A C first second quad cubic reply B] at sub
  refine fourth_site_fastest_pair (e:=blockExponent stage) (γ:=σ) m wave pos plural ?_ ?_
  · intro i hi
    have price := selected_clock_palette atoms par pos small later U A old layout paid B i
      (sub (letters hi))
    exact ⟨price.1,price.2.1⟩
  · simpa only [Nat.cast_ofNat] using mass
#print axioms selected_fourth_fastest

variable {Cut S F : Type*} {q : ℕ} [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every actual U × W row contains an addressed new slot.  The old
phase is unchanged; a row clock chosen fastest must be exactly d²,
even in the case of tied rates. No claim about the determinant is used. -/
theorem selected_cubic_clocks (base : Site) (phase : Key → M → ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (later : Key → ℝ) (U A : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (zu : U.weight.mean = 0) (zw : A.weight.mean = 0)
    (layout : A.weight.count = Fintype.card (selectedSiteLayout atoms))
    (paid : ∀ i : Fin U.weight.count,
      later (.inl i.val) = base.amplitude^(blockExponent stage) ∨
      later (.inl i.val) = base.amplitude^(blockExponent stage+2*par.β))
    (room : Cut → Set M) :
    let site := base.fourthExit stage
    let d := Real.sqrt (base.amplitude^(blockExponent stage+2*fourthExitSlope stage))
    let wave := selectedSiteWaves atoms d (later ∘ Sum.swap) ∘ Sum.swap
    let live := site.withMaterialPhases phase wave
    ∀ G : RegisteredGridSpectrum live U (secondary A) U 1 Cut,
      (∀ c, G.palette c ⊆ U.occupiedLetters (room c) ∪ (secondary A).occupiedLetters (room c)) →
      ∀ a : Fin G.count, let m := mixedGridLabel G.labels a
        ∃ j : Fin (Fintype.card (selectedSiteLayout atoms)),
          (Sum.inr j.val : Key) ∈ m.support ∧ wave (.inr j.val) = d^2 ∧
          site.δ = d^2 ∧ ∀ i ∈ m.support, site.δ ≤ wave i := by
  intro site d wave live G palette a m
  let t := mixedGridCell G.labels a
  have selected : m ∈ selectedReturnWordSet (G.palette t) 3 (G.body t)
      (live.forcing U (secondary A) U 1 (G.origin t)) := (mixedGridIndex G.labels a).2.property
  have sub := (selectedReturnWordSet_spec selected).2.1
  have price := selected_clock_palette atoms par base.positive base.small later U A old layout paid
    (room t)
  obtain ⟨i,j,o,p,_,one,spec⟩ := selected_two_colour live U A old zu zw (G.origin t)
    (G.palette t) (G.body t) m selected
  have nz : p ≠ 0 := by
    intro bad
    simp [bad] at one
  have hit : (Sum.inr j : Key) ∈ m.support := by
    rw [spec]
    exact Finsupp.mem_support_iff.mpr (by simp [nz])
  obtain ⟨actual,tick⟩ := (price (.inr j) (palette t (sub hit))).2.2 j rfl
  refine ⟨⟨j,actual⟩,hit,tick,(Real.sq_sqrt (Real.rpow_nonneg base.positive.le _)).symm,?_⟩
  exact fun l hl => (price l (palette t (sub hl))).1
#print axioms selected_cubic_clocks

/-- Feed precisely the band used in selected_split_cubic. The data's
word exponent must actually represent a fastest active wavelength;
the price is the mixed determinant floor h^(η+4σ), not h^η. -/
theorem selected_cubic_band (base : Site) (phase : Key → M → ℝ)
    (stage : ℕ) (K : ℝ) (hk : 0 ≤ K)
    (later : Key → ℝ) (U A : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (zu : U.weight.mean = 0) (zw : A.weight.mean = 0)
    (layout : A.weight.count = Fintype.card (selectedSiteLayout atoms))
    (room : Cut → Set M) (geometry : Cut → Row → MixedIntegerWord Key L S F n q)
    (c : MixedStageRates) (pos : 0 < (c.determinant:ℝ)) (rate : c.gap = physicalFeedbackGain stage) :
    let par := physicalSamplingParameters n stage K hk
    let site := base.fourthExit stage
    let d := Real.sqrt (base.amplitude^(blockExponent stage+2*fourthExitSlope stage))
    let wave := selectedSiteWaves atoms d (later ∘ Sum.swap) ∘ Sum.swap
    let live := site.withMaterialPhases phase wave
    (∀ i : Fin U.weight.count,
      later (.inl i.val) = base.amplitude^(blockExponent stage) ∨
      later (.inl i.val) = base.amplitude^(blockExponent stage+2*par.β)) →
    ∀ G : RegisteredGridSpectrum live U (secondary A) U 1 Cut,
      (∀ t, G.palette t ⊆ U.occupiedLetters (room t) ∪ (secondary A).occupiedLetters (room t)) →
      let node := mixedGridWord live G.labels G.origin geometry
      (∀ a : Fin G.count, ∃ i ∈ (node a).label.support,
        site.amplitude^(node a).exponent = wave i ∧
          ∀ l ∈ (node a).label.support, wave i ≤ wave l) →
      (∀ a, site.amplitude^(par.η+4*fourthExitSlope stage) ≤
        (c.determinant:ℝ)*(node a).determinant) →
      ∀ a, let w := site.amplitude^(node a).exponent
        site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (node a).determinant ∧
        site.δ^(1/2:ℝ) ≤ (c.determinant:ℝ)*(node a).determinant ∧
        w/(Real.sqrt w*(node a).determinant) ≤ (c.determinant:ℝ)*site.amplitude^c.gap := by
  intro par site d wave live paid G palette node fastest floor a w
  obtain ⟨j,active,tick,target,first⟩ :=
    selected_cubic_clocks atoms base phase par later U A old zu zw layout paid room G palette a
  obtain ⟨l,member,clock,minimal⟩ := fastest a
  have same : w = site.δ :=
    le_antisymm (clock.trans_le ((minimal _ active).trans_eq (tick.trans target.symm)))
      ((first _ member).trans_eq clock.symm)
  have fine : site.δ ≤ site.amplitude^(blockExponent stage) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (by change blockExponent stage ≤ blockExponent stage+2*fourthExitSlope stage
          linarith only [(fourthExitSlope_spec stage).1])
  rw [rate]
  exact mixed_fast_band n stage K hk site.positive site.small pos (floor a) same.ge
    (same.trans_le fine)
#print axioms selected_cubic_band
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
