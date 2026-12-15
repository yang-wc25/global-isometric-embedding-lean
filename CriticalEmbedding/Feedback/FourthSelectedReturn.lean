import CriticalEmbedding.Feedback.FourthJointSpectrum
import CriticalEmbedding.Convergence.PhysicalSelectedGridStages

/-! Merge the purchased zero mode and all signed harmonics on the same
material chart, with the same two physical return receipts. -/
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

private theorem signed_label_asymmetry {m : Row} (nz : m ≠ 0) : m ≠ -m := by
  intro same
  apply nz
  ext i
  have slot := DFunLike.congr_fun same i
  change m i = -(m i) at slot
  change m i = 0
  omega

private theorem has_single_orientation {P₀ : Finset κ} {k₀ : ℕ} {O₀ : Set X}
    {f : X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)}
    (words : ∀ y ∈ O₀, ∀ u v, IntegerTableOn P₀ k₀ (f u v y)) :
    ∀ m ∈ selectedReturnWordSet P₀ k₀ O₀ f, -m ∉ selectedReturnWordSet P₀ k₀ O₀ f := by
  intro m hm hneg
  obtain ⟨nz,_,_,y,hy,a,b,active⟩ := selectedReturnWordSet_spec hm
  obtain ⟨rep,_,unique⟩ := selectedReturnWordSet_complete words hy a b nz active
  have refl := unique m ⟨hm,Or.inl rfl⟩
  have other := unique (-m) ⟨hneg,Or.inr (neg_neg m).symm⟩
  exact signed_label_asymmetry nz (refl.trans other.symm)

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

/-- Same stage and velocity input as normalized_fourth_tensor_at_coarse_width;
only the grid-mask address and its two width checks are added. One price
family works across both quadratures, all label sections, and every narrower
word radius. It is a pointwise family, not a sum of suprema over a cell. -/
theorem MaterialGridReturn.joint_at_coarse_width
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (hs : retₓ s) (ht : retₓ t)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (primary : velₓ U 2 0) (origins : «ι» → X) (mesh : Pos) (number : Fin n → ℤ)
    (a : «ι») (z : X) (ms : (mesh:ℝ) ≤ 1) (fit : coarseRadius ≤ (mesh:ℝ))
    (hz : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh a number) :
    let B := s.output j β basis
    let C := t.output j β basis
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
    let ob := (L).chart a
    let K₀ := physicalGridSourceBody site.atlas site.center site.scale origins mesh a number
    let palette := integerObservedPrimaries (L).chart cover.source cover.body cover.primary a z
    let k := fun W : Weight ↦ W.carriers ((L).phase a) ((L).wavelength a)
    let χ := physicalGridMask site.atlas site.center site.scale origins mesh a number ∘ (ob.symm : X → M)
    let rows := fun label ↦ quarticFoldedSourceRows j (k U) (k B) (k C) ob ob label 2 χ
    let cell := fourierCellPrimaryPalette L U cover a (nativeGridPaletteWindow L origins mesh a number)
    let live := selectedReturnWordSet cell 4 K₀ ((L).forcing U B C 2 a)
    ∃ O : Set X, ∃ price : Row → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ob.target ∧
      ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField ob (mixedFourthZeroTensor L U B C).val)
        ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) ∧
      (∀ label, ∀ radius : ℝ, 0 ≤ radius → radius ≤ (w:ℝ) →
          IntegerReturnInput O {z} K₀ radius (order 2) (price label) (A₀⁻¹ • rows label)) ∧
      (∀ label, label ∉ integerPrimaryWords palette 4 →
        ∀ y ∈ O, (rows label).1 y = 0 ∧ (rows label).2 y = 0) ∧
      (∑ label ∈ live, price label) ≤
          (foldedOperator j L (order 2) * rate.coefficient)*site.amplitude^(coarse/40-6*(P).β) := by
  intro B C w A₀ rate ob K₀ palette k χ rows cell live
  have obs : z ∈ (L).obs a :=
    (physicalGridSourceBody_spec site.atlas site.center site.scale origins mesh a number site.smallScale).2.1 hz
  have readB : velₓ B 2 1 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (0 : Fin 2) 2 s hs width small (by decide) (fun bad ↦ by change 1 ≤ (0:ℕ) at bad; omega) many loss
  have readC : velₓ C 2 2 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (1 : Fin 2) 2 t ht width small (by decide) (fun _ ↦ s.uses_source j β basis) many loss
  have costs := paid_fourth_losses (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R Q (fun i : Fin 2 ↦ (book).2 i.succ) (fun _ ↦ le_rfl)
  obtain ⟨O₀,op₀,hit₀,_,jet⟩ :=
    MaterialGridReturn.normalized_fourth_tensor_at_coarse_width j β basis site phase wave r m rawRates rawCost
      box U cover s t hs ht width small many loss primary a z obs
  obtain ⟨O,p,op,hit,aim,_,paid,off,bill⟩ :=
    selected_joint_at_gain j β basis s t a z (order 2) w ((book).2 0) ((book).2 1) ((book).2 2)
      (add_nonneg (P).beta_pos.le (P).eta_pos.le)
      (show (L).δ = site.amplitude^fine from congrArg (fun y : ℝ ↦ site.amplitude^y) width)
      costs.2.1 costs.2.2 origins mesh number ms fit hz (primary coarse (Or.inl rfl) a z obs)
      (readB coarse (Or.inl rfl) a z obs) (readC coarse (Or.inl rfl) a z obs)
  refine ⟨O ∩ O₀,p,op.inter op₀,⟨hit,hit₀⟩,fun _ h ↦ aim h.1,?_,?_,?_,bill live ?_⟩
  · exact ⟨jet.smooth.mono Set.inter_subset_right,jet.budget.1.mono Set.inter_subset_right,jet.budget.2⟩
  · intro label radius rp rv
    obtain ⟨re,im,cut,bounds⟩ := paid label radius rp rv
    exact ⟨re.mono Set.inter_subset_left,im.mono Set.inter_subset_left,fun y hy ↦ cut y hy.1,bounds⟩
  · exact fun label no y hy ↦ off label no y hy.1

  · have buff := nativeGridPaletteWindow_spec L origins mesh a number
    have spec := physicalGrid_source_spectrum L U B C 2 cover
      (fun _ : Unit ↦ a) (fun _ ↦ nativeGridPaletteWindow L origins mesh a number)
      (fun _ ↦ buff.1) (fun _ ↦ buff.2.1)
      (fun _ ↦ s.uses_source j β basis) (fun _ ↦ t.uses_source j β basis)
    have words : ∀ y ∈ K₀, ∀ u v, IntegerTableOn cell 4 ((L).forcing U B C 2 a u v y) :=
      fun y hy ↦ spec () y (buff.2.2 hy)
    exact has_single_orientation words

#print axioms MaterialGridReturn.joint_at_coarse_width
end CriticalEmbedding.Convergence
