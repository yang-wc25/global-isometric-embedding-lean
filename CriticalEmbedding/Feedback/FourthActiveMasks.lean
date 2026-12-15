import CriticalEmbedding.Feedback.FourthSelectedReturn
import CriticalEmbedding.Convergence.PhysicalFoldedCellSeeds

/-! A full-order complement to whole-cell FTC. The only labels charged
at an observer are those whose *actual closed word body* reaches it.
No derivative reserve or comparison of grid and band widths is needed. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 240000
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
open FourthPolarization
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "R" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "book" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n)
local notation "rates" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q (nativeGridCountRate «ι» n) P
local notation "cap" => prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q
local notation "order" => quarticFeedbackSourceOrder m d
local notation "grade" => quarticFeedbackBase m d
local notation "coarse" => (blockExponent r)
local notation "fine" => (blockExponent r+2*(P).β)
local notation "coarseRadius" => Real.sqrt (site.amplitude^coarse)

variable (box : Finset (Fin n → ℤ))
local notation "Cuts" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
variable (U : (MixedPhysicalWeight κ n M))
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "stageₓ" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := Cuts) (q := q)
    j β basis L (R i) (rates i) (grade i) d U V Z i cover)
local notation "retₓ" => MaterialGridReturn j β basis site phase wave r m rawRates rawCost box U cover
local notation "velₓ" => (fun (W : Weight) (i old : Fin 3) ↦ ∀ y : ℝ, (y = coarse ∨ y = fine) →
  ∀ a z, z ∈ (L).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (L).observedVelocityWindow W a (order i) w ((book).2 old) τ old.val z)

private theorem paid_quartic_active_count
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ) :
    4*(cover.loss:ℝ)+(rates 2).seedLoss ≤ coarse/160 ∧ (P).β ≤ coarse/8192 := by
  let inventory := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R Q (nativeGridCountRate «ι» n)
  let total := feedbackLossTotal Finset.univ inventory
  have tt : 0 ≤ total := feedbackLossTotal_nonneg _ _
  have pos : 0 ≤ τ := add_nonneg (P).beta_pos.le (P).eta_pos.le
  have pay := (mul_le_mul_of_nonneg_right
    (feedbackLossTotal_term Finset.univ inventory (Finset.mem_univ 2)) pos).trans
      (physicalSamplingParameters_stage_total_fee n r total tt)
  change (((2+2:ℕ):ℝ)*(rawCost.primaryCount.loss:ℝ)+(((book).1 2).loss:ℝ))*τ ≤ coarse/160 at pay
  rw [show ((2+2:ℕ):ℝ) = 4 by norm_num] at pay
  refine ⟨?_,(physicalSamplingParameters_separated n r total tt).le.trans
    (feedbackSamplingEta_spec n r tt).2.1⟩
  change 4*(cover.loss:ℝ)+(((book).1 2).loss:ℝ)*τ ≤ coarse/160
  linarith only [pay,loss]

private theorem sum_on_active_labels (a : «ι») (z : X) (hz : z ∈ (L).obs a)
    (C : ℝ) (cp : 0 ≤ C) (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (charged : Finset Row)
    (paid : charged ⊆ integerPrimaryWords
      (integerObservedPrimaries (L).chart cover.source cover.body cover.primary a z) 4) :
    (∑ _ ∈ charged, C*site.amplitude^(coarse/40-6*(P).β)) ≤
      (1+2*(rawCost.primaryCount.coefficient:ℝ))^4 * C * site.amplitude^(coarse/64) := by
  let palette := integerObservedPrimaries (L).chart cover.source cover.body cover.primary a z
  let count : ℝ := rawCost.primaryCount.coefficient
  have pos : 0 ≤ count := rawCost.primaryCount.coefficient.2
  have bound : (palette.card:ℝ) ≤ count*site.amplitude^(-(cover.loss:ℝ)) := by
    have c : (cover.countRate:ℝ) ≤ count := by exact_mod_cast many
    have original : (palette.card:ℝ) ≤
        ((activeIntegerPacketModes (L).chart cover.source cover.body a z).card:ℝ) := by
      exact_mod_cast integerObservedPrimaries_card (L).chart cover.source cover.body cover.primary a z
    exact (original.trans (cover.count a z hz)).trans
      (mul_le_mul_of_nonneg_right c (Real.rpow_nonneg site.positive.le _))
  have sizes : (charged.card:ℝ) ≤ (1+2*count)^4 * site.amplitude^(-(4*(cover.loss:ℝ))) := by
    have c : (charged.card:ℝ) ≤ ((integerPrimaryWords palette 4).card:ℝ) := by
      exact_mod_cast Finset.card_le_card paid
    apply c.trans
    have full := integerWords_count_of_overlap palette 4 site.positive site.small pos cover.loss.2 bound
    simp only [Nat.cast_ofNat] at full
    exact full
  obtain ⟨paidLoss,beta⟩ := paid_quartic_active_count (q:=q) j β basis site phase wave r m rawRates rawCost U cover loss
  have seed : 0 ≤ (rates 2).seedLoss := mul_nonneg ((book).1 2).loss.2 (add_nonneg (P).beta_pos.le (P).eta_pos.le)
  have exp : coarse/64 ≤ -(4*(cover.loss:ℝ)) + (coarse/40-6*(P).β) := by
    linarith only [paidLoss,beta,seed,blockExponent_pos r]
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right sizes (mul_nonneg cp (Real.rpow_nonneg site.positive.le _))).trans ?_
  have bound' := Real.rpow_le_rpow_of_exponent_ge site.positive site.small exp
  rw [Real.rpow_add site.positive] at bound'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound' (mul_nonneg (by positivity : 0 ≤ (1+2*count)^4) cp))
  exact le_of_eq (by ring)

/-- The input remains the full, unnormalised pair at the selected radius.
The open chart is taken in its entirety; hence later sampling and domain
restrictions do not require extending a possibly nonsmooth representative. -/
private theorem purchase_active_cell
    (e : OpenPartialHomeomorph M X) (K : Set X) (closed : IsClosed K) (source_in : K ⊆ e.target)
    (rows : Row → (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (zero : ∀ i, ∀ y ∈ e.target, y ∉ K → (rows i).1 y = 0 ∧ (rows i).2 y = 0)
    (live : Finset Row) (H : ℕ) (g v price : ℝ) (gp : 0 < g)
    (vp : 0 < v) (pp : 0 ≤ price)
    (source : ∀ z ∈ K, ∃ O : Set X, ∃ p : Row → ℝ, IsOpen O ∧ z ∈ O ∧
      (∀ i, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ v → IntegerReturnInput O {z} K ρ H (p i) (g⁻¹ • rows i)) ∧
      (∑ i ∈ live, p i) ≤ price) :
    ∀ i ∈ live, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ v →
      IntegerReturnInput e.target e.target K ρ H (price*g) (rows i) := by
  intro i hi ρ low upper
  have normed : IntegerReturnInput e.target e.target K ρ H price (g⁻¹ • rows i) := by
    have zeros (y) (hy : y ∈ e.target) (off : y ∉ K) :
        (g⁻¹ • rows i).1 y = 0 ∧ (g⁻¹ • rows i).2 y = 0 := by
      obtain ⟨fst,snd⟩ := zero i y hy off
      change g⁻¹ • (rows i).1 y = 0 ∧ g⁻¹ • (rows i).2 y = 0
      simp only [fst,snd,smul_zero,and_self]
    refine integerReturnInput_of_singleton_windows _ _ _ _ e.open_target closed source_in zeros ρ price H ?_
    intro z hz
    by_cases h : z ∈ K
    · obtain ⟨O,p,op,hit,single,total⟩ := source z h
      have nonneg (l : Row) (_ : l ∈ live) : 0 ≤ p l := by
        have use₀ := ((single l v vp.le le_rfl).2.2.2 0 (Nat.zero_le _) z rfl).1
        exact (mul_nonneg (pow_nonneg vp.le 0)
          (norm_nonneg (iteratedFDeriv ℝ 0 (g⁻¹ • rows l).1 z))).trans use₀
      have cost := (Finset.single_le_sum nonneg hi).trans total
      obtain ⟨sr,si,cut,prices⟩ := single i ρ low upper
      refine ⟨O,op,hit,sr,si,cut,?_⟩
      intro k hk y hy
      exact ⟨(prices k hk y hy).1.trans cost,(prices k hk y hy).2.trans cost⟩
    · let O := e.target ∩ Kᶜ
      have op : IsOpen O := e.open_target.inter closed.isOpen_compl
      have hit : z ∈ O := ⟨hz,h⟩
      have r : EqOn (g⁻¹ • rows i).1 (0 : X → StrongDual ℝ S) O :=
        fun y hy ↦ (zeros y hy.1 hy.2).1
      have q : EqOn (g⁻¹ • rows i).2 (0 : X → StrongDual ℝ S) O :=
        fun y hy ↦ (zeros y hy.1 hy.2).2
      refine ⟨O,op,hit,contDiffOn_const.congr r,contDiffOn_const.congr q,
          fun y hy out ↦ zeros y hy.1 out,?_⟩
      intro k _ y hy
      obtain rfl : y = z := hy
      rw [((r.eventuallyEq_of_mem (op.mem_nhds hit)).iteratedFDeriv ℝ k).eq_of_nhds,
          ((q.eventuallyEq_of_mem (op.mem_nhds hit)).iteratedFDeriv ℝ k).eq_of_nhds,
          iteratedFDeriv_zero]
      simpa using pp
  apply normed.rescale e.open_target (Set.Subset.refl _) gp.le
  intro y _
  change (rows i).1 y = g • (g⁻¹ • (rows i).1 y) ∧ (rows i).2 y = g • (g⁻¹ • (rows i).2 y)
  simp [smul_smul,gp.ne']

/-- Full-order seed at the *actual* radius of each selected fourth word.
Every label gets a joint price valid on the entire chart, but for sums
we charge only physical closed supports, not all words ever seen in a cell. -/
theorem MaterialGridReturn.active_at_full_order
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (hs : retₓ s) (ht : retₓ t)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (primary : velₓ U 2 0) (origins : «ι» → X) (mesh : Pos) (number : Fin n → ℤ)
    (a : «ι») (ms : (mesh:ℝ) ≤ 1) (fit : coarseRadius ≤ (mesh:ℝ)) :
    let B := s.output j β basis
    let C := t.output j β basis
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
    let ob := (L).chart a
    let K₀ := physicalGridSourceBody site.atlas site.center site.scale origins mesh a number
    let k := fun W : Weight ↦ W.carriers ((L).phase a) ((L).wavelength a)
    let χ := physicalGridMask site.atlas site.center site.scale origins mesh a number ∘ (ob.symm : X → M)
    let rows := fun label ↦ quarticFoldedSourceRows j (k U) (k B) (k C) ob ob label 2 χ
    let cell := fourierCellPrimaryPalette L U cover a (nativeGridPaletteWindow L origins mesh a number)
    let live := selectedReturnWordSet cell 4 K₀ ((L).forcing U B C 2 a)
    let B₀ := 1 + foldedOperator j L (order 2) * rate.coefficient
    let price := B₀ * site.amplitude^(coarse/40-6*(P).β)
    0 < price*A₀ ∧
    (∀ label ∈ live, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (w:ℝ) →
       IntegerReturnInput ob.target ob.target K₀ ρ (order 2) (price*A₀) (rows label)) ∧
    ∀ z : X, ∀ charged : Finset Row, (∀ i ∈ charged, z ∈ mixedWordBody ob.target (rows i)) →
      (∑ _ ∈ charged, price*A₀) ≤
        (1+2*(rawCost.primaryCount.coefficient:ℝ))^4 * B₀ * site.amplitude^(coarse/64)*A₀ := by
  intro B C w A₀ rate ob K₀ k χ rows cell live B₀ price
  have f : 0 ≤ foldedOperator j L (order 2) := by
    letI : NormedAddCommGroup (E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
    letI : NormedAddCommGroup (ChartForm (E n)) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (ChartForm (E n)) := inferInstance
    exact mul_nonneg (mul_nonneg (by positivity) (carrierObservationCutoffPrice site.atlas (order 2)).2)
      (norm_nonneg (integerFeedbackStressRead j))
  have pos : 0 < B₀ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg f rate.coefficient.2)
  have paid : 0 < price := mul_pos pos (Real.rpow_pos_of_pos site.positive _)
  have gp : 0 < A₀ := mul_pos
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive _) _) (Real.rpow_pos_of_pos site.positive _)
  have zeros : ∀ i, ∀ y ∈ ob.target, y ∉ K₀ → (rows i).1 y = 0 ∧ (rows i).2 y = 0 := by
    intro i y hy out
    have h : χ y = 0 := by
      by_contra nonzero
      exact out ⟨ob.symm y,subset_tsupport _ nonzero,ob.right_inv hy⟩
    simp only [rows,quarticFoldedSourceRows,h,zero_smul,smul_zero,and_self]
  have spec := physicalGridSourceBody_spec site.atlas site.center site.scale origins mesh a number site.smallScale
  have target : K₀ ⊆ ob.target := spec.2.2
  refine ⟨mul_pos paid gp,?_,?_⟩
  · apply purchase_active_cell ob K₀ spec.1.isClosed target rows zeros live (order 2) A₀ w price gp w.2 paid.le
    intro z hz
    obtain ⟨O,p,op,hit,_,_,each,_,total⟩ :=
      MaterialGridReturn.joint_at_coarse_width j β basis site phase wave r m rawRates rawCost
        box U cover s t hs ht width small many loss primary origins mesh number a z ms fit hz
    exact ⟨O,p,op,hit,each,total.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg site.positive.le _))⟩
  intro z charged active
  by_cases empty : charged = ∅
  · rw [empty,Finset.sum_empty]
    have hp := site.positive
    positivity
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have hz : z ∈ K₀ := mixedWordBody_subset (rows i) spec.1.isClosed (zeros i) (active i hi)
  obtain ⟨O,_,op,hit,_,_,_,off,_⟩ :=
    MaterialGridReturn.joint_at_coarse_width j β basis site phase wave r m rawRates rawCost box
      U cover s t hs ht width small many loss primary origins mesh number a z ms fit hz
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right
    (sum_on_active_labels (q:=q) j β basis site phase wave r m rawRates rawCost U cover a z
      (spec.2.1 hz) B₀ pos.le many loss charged ?_) gp.le
  intro l hl
  by_contra miss
  have often : ∃ᶠ y in 𝓝 z, y ∈ ob.target ∧
      ((rows l).1 y ≠ 0 ∨ (rows l).2 y ≠ 0) :=
    mem_closure_iff_frequently.mp (active l hl)
  obtain ⟨y,⟨_,nz⟩,hy⟩ := (often.and_eventually (op.mem_nhds hit)).exists
  exact nz.elim (fun bad ↦ bad (off l miss y hy).1) (fun bad ↦ bad (off l miss y hy).2)

#print axioms MaterialGridReturn.active_at_full_order

/-- The exact active family and unchanged seeds of the native consumer,
not a separately priced family selected after the solve. This implication
does not construct the third inverse itself. -/
theorem MaterialGridReturn.native_active_source
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (fourth : stageₓ 2 (s.output j β basis) (t.output j β basis))
    (width : site.exponent = fine)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (b : «ι») (z : X) (hz : z ∈ (L).obs b) :
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let active := activeIntegerPacketModes (L).chart (fun a ↦ (fourth.words a).source)
      (fun a ↦ (fourth.words a).body) b z
    let coeff := (nativeGridCountRate «ι» n:ℝ)*(1+2*(cover.countRate:ℝ))^4*((rates 2).seed:ℝ)
    A₀⁻¹ * (∑ i ∈ active, (fourth.words i).seed) ≤ coeff*site.amplitude^(coarse/64) := by
  intro A₀ active coeff
  have input := fourth.seedSum j β basis b z hz (fun _ ↦ s.uses_source j β basis) (fun _ ↦ t.uses_source j β basis)
  have hp := site.positive
  have fee := paid_quartic_active_count (q:=q) j β basis site phase wave r m rawRates rawCost U cover loss
  have pos : 0 ≤ coeff := by unfold coeff; positivity
  have invoice :
      (∑ i ∈ active, (fourth.words i).seed) ≤ coeff *
      site.amplitude^(-(4*(cover.loss:ℝ)+(rates 2).seedLoss)) *
      (L).δ^(-3:ℝ) := by
    change _ ≤ coeff * site.amplitude^(-(0+((2+2:ℕ):ℝ)*(cover.loss:ℝ)+(rates 2).seedLoss))
      * (L).δ^(-3*((2:ℕ):ℝ)/2) at input
    rw [zero_add,show ((2+2:ℕ):ℝ) = 4 by norm_num,show -3*((2:ℕ):ℝ)/2 = -3 by norm_num] at input
    exact input
  have amp : A₀⁻¹ = site.amplitude^(-(coarse*(-3:ℝ)+(-(coarse/32)))) := by
    unfold A₀
    rw [← Real.rpow_mul hp.le,← Real.rpow_add hp,Real.rpow_neg hp.le]
  have delta : (L).δ^(-3:ℝ) = site.amplitude^(fine*(-3:ℝ)) := by
    rw [show (L).δ = site.amplitude^fine from congrArg (fun y : ℝ ↦ site.amplitude^y) width,
      ← Real.rpow_mul hp.le]
  rw [amp]
  rw [delta] at invoice
  apply (mul_le_mul_of_nonneg_left invoice (Real.rpow_nonneg hp.le _)).trans
  rw [mul_assoc coeff,mul_left_comm _ coeff,← Real.rpow_add hp,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp site.small
    (by linarith only [fee.1,fee.2,blockExponent_pos r])) pos

#print axioms MaterialGridReturn.native_active_source
end CriticalEmbedding.Convergence
