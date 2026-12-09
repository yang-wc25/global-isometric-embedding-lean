import CriticalEmbedding.Convergence.PhysicalMixedGridWords

/-! Comparison with the actual selected Fourier mean. The labels are
those of the entire physical Gram table, with one oriented representative
for every nonzero sign class on each partition cell. Spatial sampling of
the remaining mean is kept as the separate normal-mean input. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Zero character of an ordered Gram, written as the actual two
rectangular slot sums. This includes means on either side and both
the equal and opposite carrier resonances. -/
private theorem gridGram_zero_slots {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (e : OpenPartialHomeomorph M X)
    (z u v : X) :
    let x := realVelocityCoefficients pa e z u
    let y := realVelocityCoefficients pb e z v
    (physicalGramCoefficients ka kb e z u v).1 0 =
      ∑ i, ∑ j, ((if ka.slotLabel i = kb.slotLabel j then
        (inner ℝ (x i).1 (y j).1+inner ℝ (x i).2 (y j).2)/2 else 0)+
        (if ka.slotLabel i+kb.slotLabel j = 0 then
          (inner ℝ (x i).1 (y j).1-inner ℝ (x i).2 (y j).2)/2 else 0)) := by
  classical
  intro x y
  have eq := physicalGramCoefficients_mean ka kb e z u v
  simp only [formalTrigMean,Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity,
    Sum.elim_inl,Sum.elim_inr,Prod.fst_zero,Prod.snd_zero,inner_zero_left,inner_zero_right,
    add_zero,zero_add,sub_zero,zero_div,ite_self,Finset.sum_const_zero] at eq
  rw [eq]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  dsimp only [x, y]
  congr 1 <;> (split_ifs <;> rfl)

theorem physicalGram_zero_transpose {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (e : OpenPartialHomeomorph M X)
    (z u v : X) : (physicalGramCoefficients ka kb e z u v).1 0 = (physicalGramCoefficients kb ka e z v u).1 0 := by
  classical
  rw [gridGram_zero_slots ka kb,gridGram_zero_slots kb ka,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  · by_cases h : ka.slotLabel l = kb.slotLabel i
    · rw [if_pos h, if_pos h.symm, real_inner_comm, real_inner_comm (realVelocityCoefficients pa e z u l).2]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · by_cases h : ka.slotLabel l + kb.slotLabel i = 0
    · rw [if_pos h, if_pos (by rwa [add_comm]), real_inner_comm, real_inner_comm (realVelocityCoefficients pa e z u l).2]
    · rw [if_neg h, if_neg (by rwa [add_comm])]

private theorem gridGram_realize_transpose (L : Site) (U V : Weight) (b : «ι») (z u v : X) :
    let φ := L.phase b
    let «λ₀» := L.wavelength b
    let θ := materialIntegerAngle φ «λ₀» z
    trigRealize θ (physicalGramCoefficients (U.carriers φ «λ₀») (V.carriers φ «λ₀») (L.chart b) z u v) =
      trigRealize θ (physicalGramCoefficients (V.carriers φ «λ₀») (U.carriers φ «λ₀») (L.chart b) z v u) := by
  intro φ «λ₀» θ
  have a := physicalGramCoefficients_realize (U.carriers φ «λ₀») (V.carriers φ «λ₀») (L.chart b) z u v rfl
  have d := physicalGramCoefficients_realize (V.carriers φ «λ₀») (U.carriers φ «λ₀») (L.chart b) z v u rfl
  rw [weightFourierPairing_eq] at a d
  exact a.trans ((real_inner_comm _ _).trans d.symm)

/-- The ordered source table can carry opposite oriented sine rows.
Its zero coefficient and its full physical realization both have the
symmetry of the prescribed two tangent slots. -/
theorem mixedForcing_zero_and_realize_symmetric (L : Site) (U V Z : Weight) (i : Fin 3) (b : «ι») (z u v : X) :
    let uv := L.forcing U V Z i b u v z
    let vu := L.forcing U V Z i b v u z
    let θ := materialIntegerAngle (L.phase b) (L.wavelength b) z
    uv.1 0 = vu.1 0 ∧ trigRealize θ uv = trigRealize θ vu := by
  intro uv vu θ
  let gram := fun (A B : Weight) (p q : X) ↦ physicalGramCoefficients (A.carriers (L.phase b) (L.wavelength b))
    (B.carriers (L.phase b) (L.wavelength b)) (L.chart b) z p q
  have swap (A B : Weight) : (gram A B u v).1 0 = (gram B A v u).1 0 := physicalGram_zero_transpose _ _ _ _ _ _
  have physical (A B : Weight) : trigRealize θ (gram A B u v) = trigRealize θ (gram B A v u) :=
    gridGram_realize_transpose L A B b z u v
  fin_cases i
  · change (-(gram U U u v)).1 0 = (-(gram U U v u)).1 0 ∧
      trigRealize θ (-(gram U U u v)) = trigRealize θ (-(gram U U v u))
    simp only [Prod.fst_neg,Finsupp.neg_apply,map_neg,swap U U,physical U U,and_self]
  · change (-(gram U V u v+gram V U u v)).1 0 = (-(gram U V v u+gram V U v u)).1 0 ∧
      trigRealize θ (-(gram U V u v+gram V U u v)) = trigRealize θ (-(gram U V v u+gram V U v u))
    simp only [Prod.fst_neg,Prod.fst_add,Finsupp.neg_apply,Finsupp.add_apply,map_neg,map_add,
      swap U V,swap V U,physical U V,physical V U]
    constructor <;> ring
  · change (-(gram U Z u v+gram Z U u v+gram V V u v)).1 0 = (-(gram U Z v u+gram Z U v u+gram V V v u)).1 0 ∧
      trigRealize θ (-(gram U Z u v+gram Z U u v+gram V V u v)) =
        trigRealize θ (-(gram U Z v u+gram Z U v u+gram V V v u))
    simp only [Prod.fst_neg,Prod.fst_add,Finsupp.neg_apply,Finsupp.add_apply,map_neg,map_add,
      swap U Z,swap Z U,swap V V,physical U Z,physical Z U,physical V V]
    constructor <;> ring

/-- The selected lifting is fixed from exactly the lower charts and their
material phases in the Fourier forcing; no independent mean is chosen. -/
def mixedChartLift (L : Site) (U V Z : Weight) :
    (i : Fin 3) → SelectedLiftedRows (G := Row) (mixedChartSelection L.demand U V Z L.phase L.wavelength i)
  | 0 => .second L.demand U.weight _ (fun b ↦ U.carriers (L.phase b) (L.wavelength b))
  | 1 => .third U.weight V.weight _ _ (fun b ↦ U.carriers (L.phase b) (L.wavelength b))
      (fun b ↦ V.carriers (L.phase b) (L.wavelength b)) (fun _ _ ↦ rfl)
  | 2 => .fourth U.weight V.weight Z.weight _ _ _ (fun b ↦ U.carriers (L.phase b) (L.wavelength b))
      (fun b ↦ V.carriers (L.phase b) (L.wavelength b)) (fun b ↦ Z.carriers (L.phase b) (L.wavelength b)) (fun _ _ ↦ rfl)

/-- The zero label of the fourth source reads the selected formal mean in
both tangent slots, with the same carriers on the observation chart. -/
theorem mixed_fourth_zero_read (L : Site) (A B C : Weight) (o : «ι») (z u v : X) :
    let k := fun T : Weight ↦ T.carriers (L.phase o) (L.wavelength o)
    (quarticIntegerBinary (k A) (k B) (k C) (L.chart o) z 0 2).1 u v =
      (mixedChartLift L A B C 2).formalMean o (L.chart o) u v z := by
  intro k
  let gram (P Q : Weight) := physicalGramCoefficients (k P) (k Q) (L.chart o) z u v
  calc
    _ = (L.forcing A B C 2 o u v z).1 0 :=
      (quarticIntegerBinary_apply (k A) (k B) (k C) (L.chart o) z u v 0 2).1
    _ = _ := by
      change (-(gram A C + gram C A + gram B B)).1 0 =
        -(formalTrigMean (gram A C) + formalTrigMean (gram C A) + formalTrigMean (gram B B))
      simp only [formalTrigMean, Prod.fst_neg, Prod.fst_add, Finsupp.neg_apply, Finsupp.add_apply]

/-- On an overlap of two observation charts the two fourth zero forms
are related by pullback in both tangent slots. All three weights use the
same global material phases and wavelengths. -/
theorem mixed_fourth_zero_chart_transition (site : Site) (phase : κ → M → ℝ)
    (wave : κ → ℝ) (A B C : Weight) (a b : «ι») (z : X) (hz : z ∈ (site.chart a).target)
    (hit : (site.chart a).symm z ∈ (site.chart b).source) :
    let L := site.withMaterialPhases phase wave
    let form (o : «ι») (y : X) :=
      let k := fun T : Weight ↦ T.carriers (L.phase o) (L.wavelength o)
      (quarticIntegerBinary (k A) (k B) (k C) (L.chart o) y 0 2).1
    let R := (L.chart b : M → X) ∘ ((L.chart a).symm : X → M)
    form a z = (form b (R z)).bilinearComp (fderiv ℝ R z) (fderiv ℝ R z) := by
  intro L form R
  have read (o : «ι») (y u v : X) : form o y u v = (L.forcing A B C 2 o u v y).1 0 :=
    (quarticIntegerBinary_apply (A.carriers (L.phase o) (L.wavelength o))
      (B.carriers (L.phase o) (L.wavelength o)) (C.carriers (L.phase o) (L.wavelength o))
      (L.chart o) y u v 0 2).1
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change form a z u v = form b (R z) (fderiv ℝ R z u) (fderiv ℝ R z v)
  have tables := L.forcing_chart_transition A B C 2 a b z u v hz hit
    (A.materialAgreement_of_pullback site phase wave hz hit)
    (fun _ ↦ B.materialAgreement_of_pullback site phase wave hz hit)
    (fun _ ↦ C.materialAgreement_of_pullback site phase wave hz hit)
  exact (read a z u v).trans ((congrArg (fun f : (Row →₀ ℝ) × (Row →₀ ℝ) ↦ f.1 0) tables).trans
    (read b (R z) (fderiv ℝ R z u) (fderiv ℝ R z v)).symm)

section FourthMeanJets

/-- A paid jet of the normalized fourth source controls the actual selected
mean at the same normalization and observation width. The two tangent
directions enter only through their norms. -/
theorem mixed_fourth_normalized_mean_jet (L : Site) (A B C : Weight) (o : «ι»)
    (N : ℕ) (ell : {r : ℝ // 0 < r}) (O K : Set X) (opened : IsOpen O) (inside : K ⊆ O)
    (amp fee : ℝ) (u v : X) :
    let k := fun T : Weight ↦ T.carriers (L.phase o) (L.wavelength o)
    ForcingJet N ell O K
      (amp⁻¹ • fun z ↦ (quarticIntegerBinary (k A) (k B) (k C) (L.chart o) z 0 2).1) fee →
    ForcingJet N ell O K (amp⁻¹ • (mixedChartLift L A B C 2).formalMean o (L.chart o) u v)
      (‖u‖ * ‖v‖ * fee) := by
  intro k paid
  let f : X → ChartForm X :=
    amp⁻¹ • fun z ↦ (quarticIntegerBinary (k A) (k B) (k C) (L.chart o) z 0 2).1
  let read : ChartForm X →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) u)
  have hlin : ForcingJet N ell O K (read ∘ f) (‖u‖ * ‖v‖ * fee) := by
    refine ⟨read.contDiff.comp_contDiffOn paid.smooth, read.contDiff.comp_contDiffOn paid.budget.1,
      mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)) paid.budget.2.1, ?_⟩
    intro m hm z hz
    have reg : ContDiffAt ℝ m f z := (paid.smooth.contDiffAt (opened.mem_nhds (inside hz))).of_le (by simp)
    rw [read.iteratedFDeriv_comp_left reg le_rfl]
    have hmult : ‖read.compContinuousMultilinearMap (iteratedFDeriv ℝ m f z)‖ ≤
        (‖u‖ * ‖v‖) * ‖iteratedFDeriv ℝ m f z‖ := by
      apply ContinuousMultilinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg _))
      intro x
      change ‖(iteratedFDeriv ℝ m f z x) u v‖ ≤ ((‖u‖ * ‖v‖) * ‖iteratedFDeriv ℝ m f z‖) * ∏ i, ‖x i‖
      calc
        ‖(iteratedFDeriv ℝ m f z x) u v‖
            ≤ ‖(iteratedFDeriv ℝ m f z x) u‖ * ‖v‖ := ((iteratedFDeriv ℝ m f z x) u).le_opNorm v
        _ ≤ (‖iteratedFDeriv ℝ m f z x‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((iteratedFDeriv ℝ m f z x).le_opNorm u) (norm_nonneg v)
        _ ≤ ((‖iteratedFDeriv ℝ m f z‖ * ∏ i, ‖x i‖) * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((iteratedFDeriv ℝ m f z).le_opNorm x) (norm_nonneg u))
              (norm_nonneg v)
        _ = ((‖u‖ * ‖v‖) * ‖iteratedFDeriv ℝ m f z‖) * ∏ i, ‖x i‖ := by ring
    calc
      (ell : ℝ)^m * ‖read.compContinuousMultilinearMap (iteratedFDeriv ℝ m f z)‖
          ≤ (ell : ℝ)^m * ((‖u‖ * ‖v‖) * ‖iteratedFDeriv ℝ m f z‖) :=
          mul_le_mul_of_nonneg_left hmult (pow_nonneg ell.property.le _)
      _ = (‖u‖ * ‖v‖) * ((ell : ℝ)^m * ‖iteratedFDeriv ℝ m f z‖) := by ring
      _ ≤ (‖u‖ * ‖v‖) * fee :=
          mul_le_mul_of_nonneg_left (paid.budget.2.2 m hm z hz) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  apply ForcingJet.congr opened inside hlin
  intro z _
  change amp⁻¹ * (mixedChartLift L A B C 2).formalMean o (L.chart o) u v z =
    amp⁻¹ * (quarticIntegerBinary (k A) (k B) (k C) (L.chart o) z 0 2).1 u v
  exact congrArg (amp⁻¹ * ·) (mixed_fourth_zero_read L A B C o z u v).symm

end FourthMeanJets

/-- The fourth real zero coefficient as a bilinear form in its native chart. -/
def mixedFourthZeroForm (L : Site) (A B C : Weight) (o : «ι») (z : X) : ChartForm X :=
  let k := fun T : Weight ↦ T.carriers (L.phase o) (L.wavelength o)
  (quarticIntegerBinary (k A) (k B) (k C) (L.chart o) z 0 2).1

private theorem mixedFourthZeroForm_symm (L : Site) (A B C : Weight) (o : «ι») (z u v : X) :
    mixedFourthZeroForm L A B C o z u v = mixedFourthZeroForm L A B C o z v u := by
  have read (p q : X) : mixedFourthZeroForm L A B C o z p q = (L.forcing A B C 2 o p q z).1 0 :=
    (quarticIntegerBinary_apply (A.carriers (L.phase o) (L.wavelength o))
      (B.carriers (L.phase o) (L.wavelength o)) (C.carriers (L.phase o) (L.wavelength o))
      (L.chart o) z p q 0 2).1
  exact (read u v).trans ((mixedForcing_zero_and_realize_symmetric L A B C 2 o z u v).1.trans
    (read v u).symm)

private theorem mixedFourth_chart_cover (L : Site) (x : M) : ∃ o, x ∈ (L.chart o).source := by
  obtain ⟨o,positive⟩ := L.atlas.part.exists_pos_of_mem (mem_univ x)
  exact ⟨o,L.atlas.subordinate o (subset_tsupport (L.atlas.part o) positive.ne')⟩

/-- Pull the original zero coefficient back to the actual tangent fiber.
The atlas partition supplies a chart over each point. -/
def mixedFourthZeroTensor (L : Site) (A B C : Weight) :
    SymmetricTensorSection (I := IM) (M := M) := by
  let owner (x : M) := (mixedFourth_chart_cover L x).choose
  let T (x : M) := maximalTensorReconstruct (L.chart (owner x))
    (mixedFourthZeroForm L A B C (owner x)) x
  refine ⟨fun x ↦ (T x).toLinearMap₁₂,fun x ↦ ⟨?_⟩⟩
  intro v w
  exact mixedFourthZeroForm_symm L A B C (owner x) (L.chart (owner x) x)
    (forwardChartFrame (L.chart (owner x)) x v) (forwardChartFrame (L.chart (owner x)) x w)

/-- The global fourth tensor can be sampled before choosing the third
normal mean. Its modes, both ordered cross terms and the second self
term use the original weights. -/
theorem mixed_fourth_zero_tensor_independent_of_third_mean (L : Site) (A B C : Weight)
    (cover : MixedPrimaryCover L A) (primaryMean : A.weight.mean = 0)
    (mean : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ mean) :
    let C' : Weight := ⟨{C.weight with mean := mean, meanSmooth := smooth}, C.label⟩
    (mixedFourthZeroTensor L A B C).val = (mixedFourthZeroTensor L A B C').val := by
  intro C'
  have nonzero (i : Fin A.weight.count) : A.label i ≠ 0 := by
    intro zero
    have read := DFunLike.congr_fun zero (cover.primary i)
    rcases cover.label i with plus | minus
    · simpa only [plus,Finsupp.single_eq_same,Finsupp.zero_apply,one_ne_zero] using read
    · simpa [minus] using read
  funext x
  let o := (mixedFourth_chart_cover L x).choose
  let e := L.chart o
  have hx : x ∈ e.source := (mixedFourth_chart_cover L x).choose_spec
  have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart o) (L.center o) L.scale
  let k := fun W : Weight ↦ W.carriers (L.phase o) (L.wavelength o)
  have same : mixedFourthZeroForm L A B C o (e x) = mixedFourthZeroForm L A B C' o (e x) :=
    quarticFourth_zero_mean_independent (k A) (k B) (k C) e he (e x) (e.map_source hx)
      primaryMean nonzero mean smooth
  exact congrArg (fun Q : ChartForm X ↦
    (maximalTensorReconstruct e (fun _ ↦ Q) x).toLinearMap₁₂) same

/-- Every material observer reads its own full zero coefficient from the
single section, even when the partition chose a different chart at that point. -/
theorem mixed_fourth_zero_tensor_chart (site : Site) (phase : κ → M → ℝ)
    (wave : κ → ℝ) (A B C : Weight) (o : «ι») (z : X) (hz : z ∈ (site.chart o).target) :
    let L := site.withMaterialPhases phase wave
    chartTensorField (L.chart o) (mixedFourthZeroTensor L A B C).val z =
      mixedFourthZeroForm L A B C o z := by
  intro L
  let x := (L.chart o).symm z
  let b := (mixedFourth_chart_cover L x).choose
  have hb : x ∈ (L.chart b).source := (mixedFourth_chart_cover L x).choose_spec
  have rebuilt := maximalTensorCoordinates_reconstruct
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart o) (L.center o) L.scale)
    hz hb (mixedFourthZeroForm L A B C b)
  have agrees := mixed_fourth_zero_chart_transition site phase wave A B C o b z hz hb
  have eq : maximalTensorCoordinates (L.chart o)
      (maximalTensorReconstruct (L.chart b) (mixedFourthZeroForm L A B C b)) z =
      mixedFourthZeroForm L A B C o z := rebuilt.trans agrees.symm
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact congrArg (fun H : ChartForm X ↦ H v w) eq

/-- The tensor constructed on the manifold supplies the selected continuum
mean in each pair of tangent slots on the whole observing chart. -/
theorem mixed_fourth_zero_tensor_mean (site : Site) (phase : κ → M → ℝ)
    (wave : κ → ℝ) (A B C : Weight) (o : «ι») (z u v : X) (hz : z ∈ (site.chart o).target) :
    let L := site.withMaterialPhases phase wave
    chartBilinCoefficient (L.chart o) (mixedFourthZeroTensor L A B C).val u v z =
      (mixedChartLift L A B C 2).formalMean o (L.chart o) u v z := by
  exact (congrArg (fun H : ChartForm X ↦ H u v)
    (mixed_fourth_zero_tensor_chart site phase wave A B C o z hz)).trans
    (mixed_fourth_zero_read _ A B C o z u v)

section FourthTensorJets
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- On an observed velocity window the global tensor has the full smooth
chart field and every paid jet of the original three slot tables. -/
theorem mixed_fourth_zero_tensor_chart_jet (site : Site) (phase : κ → M → ℝ)
    (wave : κ → ℝ) (A B C : Weight) (o : «ι») (N : ℕ) (ell : {r : ℝ // 0 < r})
    (O K : Set X) (openO : IsOpen O) (inside : K ⊆ O) (target : O ⊆ (site.chart o).target)
    (a : Option (Fin A.weight.count) → ℝ) (b : Option (Fin B.weight.count) → ℝ)
    (c : Option (Fin C.weight.count) → ℝ) :
    let L := site.withMaterialPhases phase wave
    let tab := fun W : Weight ↦ WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o)
    let k := fun W : Weight ↦ W.carriers (L.phase o) (L.wavelength o)
    FullVelocityJetTable (tab A) (L.chart o) N ell O K a →
    FullVelocityJetTable (tab B) (L.chart o) N ell O K b →
    FullVelocityJetTable (tab C) (L.chart o) N ell O K c →
    ForcingJet N ell O K (chartTensorField (L.chart o) (mixedFourthZeroTensor L A B C).val)
      (quarticSourcePrice (k A) (k B) (k C) N a b c 0 2) := by
  intro L tab k first second third
  have paid := (quarticIntegerBinary_jet (k A) (k B) (k C) (L.chart o) N ell O K openO inside
    a b c 0 2 first (fun _ ↦ second) (fun _ ↦ third)).1
  exact ForcingJet.congr openO inside paid fun z hz ↦
    mixed_fourth_zero_tensor_chart site phase wave A B C o z (target hz)

/-- Smooth observer windows of the actual fourth tensor give its regularity
on every maximal chart at the same scalar normalization. The original
partition selects a window over each point of the manifold. -/
theorem mixed_fourth_zero_tensor_regular (L : Site) (A B C : Weight) (c : ℝ)
    (seen : ∀ b z, z ∈ L.obs b → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ContDiffOn ℝ ∞ (c • chartTensorField (L.chart b) (mixedFourthZeroTensor L A B C).val) O)
    (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (c • chartTensorField ob (mixedFourthZeroTensor L A B C).val) ob.target := by
  let «D» := c • (mixedFourthZeroTensor L A B C).val
  rw [← chartTensorField_smul]
  intro z hz
  let x := ob.symm z
  obtain ⟨b,positive⟩ := L.atlas.part.exists_pos_of_mem (mem_univ x)
  have active : x ∈ tsupport (L.atlas.part b) := subset_tsupport _ positive.ne'
  let e := L.chart b
  have inside : x ∈ e.source := L.atlas.subordinate b active
  have visible : e x ∈ L.obs b := by
    have plateau := nativeOuterCutoff_plateau (L.atlas.chart b) (L.atlas.cutoff b)
      (L.center b) L.scale L.smallScale x (L.atlas.plateau b x active)
    exact subset_tsupport _ (ne_of_eq_of_ne (plateau (Metric.mem_ball_self L.atlas.radius_pos)) one_ne_zero)
  obtain ⟨O,opened,mem,smooth⟩ := seen b (e x) visible
  have field : ContDiffOn ℝ ∞ (chartTensorField e «D») O := by
    simpa only [«D»,chartTensorField_smul] using smooth
  let back := (e : M → X) ∘ (ob.symm : X → M)
  let overlap := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  have he : e ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _
  have openOverlap : IsOpen overlap := ob.isOpen_inter_preimage_symm e.open_source
  have coord : ContDiffOn ℝ ∞ back overlap := by
    intro y hy
    exact (((contMDiffAt_of_mem_maximalAtlas he hy.2).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas ho hy.1)).contDiffAt).contDiffWithinAt
  let V := overlap ∩ back ⁻¹' O
  have openV : IsOpen V := coord.continuousOn.isOpen_inter_preimage openOverlap opened
  have here : z ∈ V := ⟨⟨hz,inside⟩,mem⟩
  have coordV : ContDiffOn ℝ ∞ back V := coord.mono Set.inter_subset_left
  have pulled := chartForm_pullback_contDiffOn
    (field.comp coordV (fun _ hy ↦ hy.2)) (coordV.fderiv_of_isOpen openV (m := ∞) (by simp))
  have observed : ContDiffOn ℝ ∞ (chartTensorField ob «D») V := by
    apply pulled.congr
    intro y hy
    simp only [chartTensorField_eq_maximalCoordinates]
    exact maximalTensorCoordinates_transition he ho (continuousTensorSection «D») hy.1.1 hy.1.2
  exact (observed.contDiffAt (openV.mem_nhds here)).contDiffWithinAt

end FourthTensorJets

theorem mixedChartLift_oscillatory (L : Site) (U V Z : Weight) (i : Fin 3) (b : «ι») (z u v : X) :
    let Q := mixedChartSelection L.demand U V Z L.phase L.wavelength i
    let K := mixedChartLift L U V Z i
    let f := L.forcing U V Z i b u v z
    Q.observed b (L.chart b) z u v-K.formalMean b (L.chart b) u v z =
      trigRealize (materialIntegerAngle (L.phase b) (L.wavelength b) z) f-f.1 0 := by
  intro Q K f
  let θ := materialIntegerAngle (L.phase b) (L.wavelength b) z
  let tab := fun W : Weight ↦ WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)
  let gram := fun (A B : Weight) ↦ physicalGramCoefficients (A.carriers (L.phase b) (L.wavelength b))
    (B.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v
  let pair := fun (A B : Weight) ↦ weightFourierPairing (tab A) (tab B) (L.chart b) z u v
  have reads (A B : Weight) : trigRealize θ (gram A B) = pair A B :=
    physicalGramCoefficients_realize (A.carriers (L.phase b) (L.wavelength b))
      (B.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v rfl
  fin_cases i
  · change _-(_-formalTrigMean (gram U U)) = trigRealize θ (-(gram U U))-(-(gram U U)).1 0
    change (quarticPacketComponent (L.chart b) u v L.demand.val z-selfFourierGram (tab U) (L.chart b) z u v)-_ = _
    rw [selfFourierGram_eq,map_neg,reads]
    change (_-pair U U)-(_-(gram U U).1 0) = -(pair U U)-(-(gram U U).1 0)
    ring
  · change -(pair U V+pair V U)-(-(formalTrigMean (gram U V)+formalTrigMean (gram V U))) =
      trigRealize θ (-(gram U V+gram V U))-(-(gram U V+gram V U)).1 0
    simp only [formalTrigMean,Prod.fst_neg,Prod.fst_add,Finsupp.neg_apply,Finsupp.add_apply,map_neg,map_add,reads]
  · change -(pair U Z+pair Z U+selfFourierGram (tab V) (L.chart b) z u v)-
      (-(formalTrigMean (gram U Z)+formalTrigMean (gram Z U)+formalTrigMean (gram V V))) =
      trigRealize θ (-(gram U Z+gram Z U+gram V V))-(-(gram U Z+gram Z U+gram V V)).1 0
    rw [selfFourierGram_eq]
    change -(pair U Z+pair Z U+pair V V)-_ = _
    simp only [formalTrigMean,Prod.fst_neg,Prod.fst_add,Finsupp.neg_apply,Finsupp.add_apply,map_neg,map_add,reads]

variable {Cut S F : Type*} {q : ℕ} [Fintype Cut] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Original physical cells and the three already installed weights.
The signed search sets are generated from the full old velocity labels.
All nonzero directions on a cell are queried before folding its rows. -/
structure MixedFourierCells (L : Site) (U V Z : Weight) (i : Fin 3) where
  origin : Cut → «ι»
  palette : Cut → Finset κ
  window : Cut → Set X
  partition : SmoothPartitionOfUnity Cut IM M univ
  geometry : Cut → Row → Word
  primary : ∀ c y, y ∈ window c → ∀ a, (L.chart (origin c)).symm y ∈
    tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) → U.label a ∈ integerPrimaryWords (palette c) 1
  second : 1 ≤ i.val → ∀ c y, y ∈ window c → ∀ a, (L.chart (origin c)).symm y ∈
    tsupport (V.weight.realField a) ∪ tsupport (V.weight.imagField a) → V.label a ∈ integerPrimaryWords (palette c) 2
  third : 2 ≤ i.val → ∀ c y, y ∈ window c → ∀ a, (L.chart (origin c)).symm y ∈
    tsupport (Z.weight.realField a) ∪ tsupport (Z.weight.imagField a) → Z.label a ∈ integerPrimaryWords (palette c) 3
  cover : ∀ c x, partition c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ window c
  guards : ∀ c m, m ∈ selectedReturnWordSet (palette c) (i.val+2) (window c) (L.forcing U V Z i (origin c)) →
    window c ⊆ (geometry c m).domain

/-- Primary coordinates of the actual finite list of bodies meeting the
open solving cell. The full table ranges over these coordinates; its
cardinality does not enter any movement or transport bill. -/
def fourierCellPrimaryPalette (L : Site) (U : Weight) (P : MixedPrimaryCover L U) (b : «ι») (O : Set X) : Finset κ := by
  classical
  exact ((Finset.univ : Finset (Fin U.weight.count)).filter (fun a ↦
    ∃ z ∈ O, (L.chart b).symm z ∈ (L.chart (P.source a)).symm '' P.body a)).image P.primary

theorem grid_velocities (L : Site) (W : Weight) (p : Finset κ) (degree : ℕ) (b : «ι») (z : X)
    (ancestry : ∀ a, (L.chart b).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) →
      W.label a ∈ integerPrimaryWords p degree) (u : X) :
    IntegerVelocityWordsAt (W.carriers (L.phase b) (L.wavelength b)) p degree (L.chart b) z u :=
  integerVelocityWords_of_closed_carriers _ p degree _ z u
    (fun a ↦ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a))
    (fun _ ↦ Set.subset_union_left) (fun _ ↦ Set.subset_union_right) ancestry

/-- For an actually installed second or third slot, a nonzero character
comes from one of the two signed rows tested somewhere on this very
cell. Its ancestry follows from the physical lower velocities. -/
theorem grid_returned_label (L : Site) (W A B C : Weight) (i : Fin 3) (p : Finset κ)
    (b : «ι») (O : Set X) (uses : PhysicalReturnUsesSource (W.carriers (L.phase b) (L.wavelength b))
      (L.chart b) O (L.forcing A B C i b))
    (one : ∀ y ∈ O, ∀ u, IntegerVelocityWordsAt (A.carriers (L.phase b) (L.wavelength b)) p 1 (L.chart b) y u)
    (two : 1 ≤ i.val → ∀ y ∈ O, ∀ u, IntegerVelocityWordsAt (B.carriers (L.phase b) (L.wavelength b)) p 2 (L.chart b) y u)
    (three : 2 ≤ i.val → ∀ y ∈ O, ∀ u, IntegerVelocityWordsAt (C.carriers (L.phase b) (L.wavelength b)) p 3 (L.chart b) y u)
    (y : X) (hy : y ∈ O) (a : Fin W.weight.count)
    (active : (L.chart b).symm y ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)) :
    W.label a ∈ integerPrimaryWords p (i.val+2) := by
  rcases uses y hy a active with zero | witness
  · change W.label a = 0 at zero
    rw [zero]
    exact integerPrimaryWords_zero_mem p _
  · exact mixedWord_mem_of_local_forcing _ _ _ p (L.chart b) i one two three _ witness

/-- Compute every cell's search alphabet from the primary placement. At
later weights the selected prior fields provide only their already proved
return-to-source property. Evaluating their true quadratures on the cell
then proves that its signed search set contains every possible old row. -/
def MixedFourierCells.of_previous (L : Site) (U V Z : Weight) (i : Fin 3) (P : MixedPrimaryCover L U)
    (origin : Cut → «ι») (window : Cut → Set X) (openWindow : ∀ c, IsOpen (window c))
    (inTarget : ∀ c, window c ⊆ (L.chart (origin c)).target) («π» : SmoothPartitionOfUnity Cut IM M univ)
    (geometry : Cut → Row → Word)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1))
    (cover : ∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ window c)
    (guard : ∀ c m, m ∈ selectedReturnWordSet (fourierCellPrimaryPalette L U P (origin c) (window c))
      (i.val+2) (window c) (L.forcing U V Z i (origin c)) → window c ⊆ (geometry c m).domain) :
    MixedFourierCells (Cut := Cut) (S := S) (F := F) (q := q) L U V Z i := by
  classical
  let palette := fun c ↦ fourierCellPrimaryPalette L U P (origin c) (window c)
  have primary (c) (y) (hy : y ∈ window c) (a) (active : (L.chart (origin c)).symm y ∈
      tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a)) :
      U.label a ∈ integerPrimaryWords (palette c) 1 := by
    have body : (L.chart (origin c)).symm y ∈ (L.chart (P.source a)).symm '' P.body a :=
      active.elim (fun h ↦ P.realBody a h) (fun h ↦ P.imagBody a h)
    have mem : P.primary a ∈ palette c :=
      Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,body⟩,rfl⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters (palette c) _).2
      (Or.inr ⟨P.primary a,mem,P.label a⟩))
  have second (h : 1 ≤ i.val) (c) (y) (hy : y ∈ window c) (a) (active : (L.chart (origin c)).symm y ∈
      tsupport (V.weight.realField a) ∪ tsupport (V.weight.imagField a)) :
      V.label a ∈ integerPrimaryWords (palette c) 2 := by
    exact grid_returned_label L V U U U 0 (palette c) (origin c) (window c)
      (priorB h (origin c) (window c) (openWindow c) (inTarget c))
      (fun z hz ↦ grid_velocities L U (palette c) 1 (origin c) z (primary c z hz))
      (fun bad ↦ by omega) (fun bad ↦ by omega) y hy a active
  refine ⟨origin,palette,window,«π»,geometry,primary,second,?_,cover,guard⟩
  intro h c y hy a active
  exact grid_returned_label L Z U V U 1 (palette c) (origin c) (window c)
    (priorC h (origin c) (window c) (openWindow c) (inTarget c))
    (fun z hz ↦ grid_velocities L U (palette c) 1 (origin c) z (primary c z hz))
    (fun _ z hz ↦ grid_velocities L V (palette c) 2 (origin c) z (second (by omega) c z hz))
    (fun bad ↦ by omega) y hy a active

namespace MixedFourierCells
variable (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (U V Z : (MixedPhysicalWeight κ n M)) (i : Fin 3)
local notation "Lₚ" => site.withMaterialPhases phase wave
variable (G : MixedFourierCells (Cut := Cut) (S := S) (F := F) (q := q) (site.withMaterialPhases phase wave) U V Z i)
local notation "labels" => (fun c ↦ selectedReturnWordSet (G.palette c) (i.val+2) (G.window c) ((Lₚ).forcing U V Z i (G.origin c)))
local notation "slots" => Fintype.card (MixedGridEntries labels)

def words (j : S ≃ₗ[ℝ] SymmetricSquare X) (a : Fin slots) : Word :=
  let raw := mixedGridWord Lₚ labels G.origin G.geometry a
  let c := mixedGridCell labels a
  raw.withFoldedSource j Lₚ U V Z i (fun y ↦ G.partition c (((Lₚ).chart (G.origin c)).symm y))

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (d m : ℕ) (gain price T δ : ℝ) (meanValue : «ι» → (E n) → ℝ) (meanError : «ι» → (E n) → ℕ → ℝ)
local notation "Dₚ" => mixedComponentData (G.words site phase wave U V Z i j) j (Lₚ).chart d m (Lₚ).slope
  (Lₚ).amplitude gain price T δ meanValue meanError
local notation "Qₚ" => mixedChartSelection (Lₚ).demand U V Z (Lₚ).phase (Lₚ).wavelength i
local notation "Kₚ" => mixedChartLift Lₚ U V Z i

/-- With all signed resonances and all principal pieces of each cell paid,
the first of the three selected Fourier errors vanishes everywhere in the
target of the observing chart. The inverse and the sampler use exactly
the same principal symbols and fields. -/
theorem principal_remainder (b : «ι») (u v : X) :
    EqOn (fun z ↦ (Qₚ).observed b ((Lₚ).chart b) z u v-(Kₚ).formalMean b ((Lₚ).chart b) u v z-
      ∑ a, ((Dₚ).carrier b a z*(Dₚ).principal b a u v z).re) 0 ((Lₚ).chart b).target := by
  intro z hz
  have support (c : Cut) (y : X) (hy : y ∈ G.window c) (u v : X) :
      IntegerTableOn (G.palette c) (i.val+2) ((Lₚ).forcing U V Z i (G.origin c) u v y) := by
    let b := G.origin c
    let p := G.palette c
    let ka := U.carriers ((Lₚ).phase b) ((Lₚ).wavelength b)
    let kb := V.carriers ((Lₚ).phase b) ((Lₚ).wavelength b)
    let kc := Z.carriers ((Lₚ).phase b) ((Lₚ).wavelength b)
    have one := grid_velocities Lₚ U p 1 b y (G.primary c y hy)
    have two (need : 1 ≤ i.val) := grid_velocities Lₚ V p 2 b y (G.second need c y hy)
    have three (need : 2 ≤ i.val) := grid_velocities Lₚ Z p 3 b y (G.third need c y hy)
    fin_cases i
    · exact (physicalGram_integerTableOn ka ka p 1 1 _ y u v (one u) (one v)).neg
    · exact ((physicalGram_integerTableOn ka kb p 1 2 _ y u v (one u) (two (by decide) v)).add
        (physicalGram_integerTableOn kb ka p 2 1 _ y u v (two (by decide) u) (one v))).neg
    · exact (quartic_physical_integer_word_tables ka kb kc p _ y u v one (two (by decide)) (three (by decide))).2.2
  let θ := materialIntegerAngle ((Lₚ).phase b) ((Lₚ).wavelength b) z
  let uv := (Lₚ).forcing U V Z i b u v z
  let vu := (Lₚ).forcing U V Z i b v u z
  let priceSum := ∑ a, ((Dₚ).carrier b a z*(Dₚ).principal b a u v z).re
  have original := mixedGrid_physical_principal_sum site phase wave U V Z i G.origin G.palette G.window G.partition
    j G.geometry support G.cover G.guards b z u v hz
  change (trigRealize θ uv+trigRealize θ vu)/2-priceSum = (uv.1 0+vu.1 0)/2 at original
  obtain ⟨sameZero,sameValue⟩ := mixedForcing_zero_and_realize_symmetric Lₚ U V Z i b z u v
  change uv.1 0 = vu.1 0 at sameZero
  change trigRealize θ uv = trigRealize θ vu at sameValue
  rw [← sameZero,← sameValue] at original
  have osc := mixedChartLift_oscillatory Lₚ U V Z i b z u v
  change (Qₚ).observed b ((Lₚ).chart b) z u v-(Kₚ).formalMean b ((Lₚ).chart b) u v z =
    trigRealize θ uv-uv.1 0 at osc
  change (Qₚ).observed b ((Lₚ).chart b) z u v-(Kₚ).formalMean b ((Lₚ).chart b) u v z-priceSum = 0
  linarith only [original,osc]

/-- Both the ambient chart derivatives and the derivatives within the
chart target vanish, at every order including order zero. -/
theorem principal_remainder_derivatives (b : «ι») (z u v : X) (hz : z ∈ ((Lₚ).chart b).target) (k : ℕ) :
    let rem := fun y ↦ (Qₚ).observed b ((Lₚ).chart b) y u v-(Kₚ).formalMean b ((Lₚ).chart b) u v y-
      ∑ a, ((Dₚ).carrier b a y*(Dₚ).principal b a u v y).re
    iteratedFDeriv ℝ k rem z = 0 ∧ iteratedFDerivWithin ℝ k rem ((Lₚ).chart b).target z = 0 := by
  intro rem
  have eq := G.principal_remainder site phase wave U V Z i j d m gain price T δ meanValue meanError b u v
  have withinJet : iteratedFDerivWithin ℝ k rem ((Lₚ).chart b).target z = 0 := by
    calc
      _ = iteratedFDerivWithin ℝ k (0 : X → ℝ) ((Lₚ).chart b).target z :=
        eq.iteratedFDerivWithin (𝕜 := ℝ) k hz
      _ = 0 := by simp only [iteratedFDerivWithin_zero, Pi.zero_apply]
  refine ⟨?_,withinJet⟩
  rwa [← iteratedFDerivWithin_of_isOpen k ((Lₚ).chart b).open_target hz]

/-- All orders of the zero remainder are free on the original chart,
including order zero; the tensor calculation already holds on the full
open chart target, not only on the points sampled by the smoother. -/
def principal_remainder_jet (b : «ι») (z u v : X) (hz : z ∈ ((Lₚ).chart b).target) (k : ℕ) :
    QuarticComponentJet (fun y ↦ (Qₚ).observed b ((Lₚ).chart b) y u v-(Kₚ).formalMean b ((Lₚ).chart b) u v y-
      ∑ a, ((Dₚ).carrier b a y*(Dₚ).principal b a u v y).re) z k δ 0 := by
  have eq := G.principal_remainder site phase wave U V Z i j d m gain price T δ meanValue meanError b u v
  refine ⟨((Lₚ).chart b).target,((Lₚ).chart b).open_target,hz,?_,?_⟩
  · exact (show ContDiffOn ℝ k (fun _ : X ↦ (0:ℝ)) ((Lₚ).chart b).target from contDiffOn_const).congr eq z hz
  · rw [(G.principal_remainder_derivatives site phase wave U V Z i j d m gain price T δ meanValue meanError b z u v hz k).2,
      norm_zero,mul_zero]

theorem two_remaining_errors {α : Type*} (b : «ι») (I : Finset α) (read : α → X → X → X → ℝ)
    (u v : X) (continuum : X → ℝ) :
    EqOn (slowMeanDiscrepancy Dₚ b ((Lₚ).chart b) (Qₚ).tensor I read u v)
      (fun z ↦ ((Kₚ).formalMean b ((Lₚ).chart b) u v z-continuum z)+(continuum z-∑ a ∈ I,read a u v z))
      ((Lₚ).chart b).target := by
  intro z hz
  have h := congrFun ((Kₚ).three_errors Dₚ b ((Lₚ).chart b) I read u v continuum) z
  have vanished := G.principal_remainder site phase wave U V Z i j d m gain price T δ meanValue meanError b u v hz
  dsimp only [Pi.add_apply] at h
  change (Qₚ).observed b ((Lₚ).chart b) z u v-(Kₚ).formalMean b ((Lₚ).chart b) u v z-
    ∑ a, ((Dₚ).carrier b a z*(Dₚ).principal b a u v z).re = 0 at vanished
  rw [vanished,zero_add] at h
  exact h

/-- Supply the actual continuum discrepancy and the separately sampled
normal readings to C's Fourier mean bound. The equality on the chart
transports the former jet without any new fee or differentiability
assumption for the complete finite principal discrepancy. -/
def RemainingMeanErrors {α : Type*} (σ : ℝ) (I : Finset α) (means : α → QuarticMeanField n M) : Prop :=
  ∀ b, ∀ z ∈ (Lₚ).obs b, ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (read : α → X → X → X → ℝ) (continuum : X → ℝ) (error₁ error₂ : ℝ),
        IsOpen O ∧ z ∈ O ∧ (∀ a ∈ I, NormalMeanReading (Lₚ).G ((Lₚ).chart b) σ (means a) O (read a)) ∧
        error₁+error₂ ≤ (Dₚ).meanError b z k*(‖u‖*‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (Kₚ).formalMean b ((Lₚ).chart b) u v y-continuum y) z k δ error₁) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuum y-∑ a ∈ I,read a u v y) z k δ error₂)

/-- For the fourth stage the continuum is the global zero tensor. Its
difference from the formal mean has zero jet in every order, so only the
normal sampler's error against this particular tensor must be supplied. -/
theorem fourth_remaining_of_normal_sampling
    (G₄ : MixedFourierCells (Cut := Cut) (S := S) (F := F) (q := q) Lₚ U V Z 2)
    {α : Type*} (σ : ℝ) (I : Finset α) (means : α → QuarticMeanField n M)
    (sampled : ∀ b, ∀ z ∈ (Lₚ).obs b, ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (read : α → X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
        (∀ a ∈ I, NormalMeanReading (Lₚ).G ((Lₚ).chart b) σ (means a) O (read a)) ∧
        Nonempty (QuarticComponentJet (fun y ↦
          chartBilinCoefficient ((Lₚ).chart b) (mixedFourthZeroTensor Lₚ U V Z).val u v y -
            ∑ a ∈ I, read a u v y) z k δ (meanError b z k * (‖u‖ * ‖v‖)))) :
    G₄.RemainingMeanErrors site phase wave U V Z 2 j d m gain price T δ meanValue meanError σ I means := by
  intro b z hz k hk u v
  obtain ⟨O,read,openO,here,normal,err⟩ := sampled b z hz k hk u v
  let continuum := chartBilinCoefficient ((Lₚ).chart b) (mixedFourthZeroTensor Lₚ U V Z).val u v
  let rem := fun y ↦ (mixedChartLift Lₚ U V Z 2).formalMean b ((Lₚ).chart b) u v y - continuum y
  have eq : EqOn rem (0 : X → ℝ) ((Lₚ).chart b).target := fun y hy ↦
    sub_eq_zero.mpr (mixed_fourth_zero_tensor_mean site phase wave U V Z b y u v hy).symm
  have ht : z ∈ ((Lₚ).chart b).target :=
    nativeOuterCutoff_support_in_chart ((Lₚ).atlas.supportCutoff b) _ _ hz
  refine ⟨O,read,continuum,0,meanError b z k * (‖u‖ * ‖v‖),openO,here,normal,(zero_add _).le,?_,err⟩
  refine ⟨⟨((Lₚ).chart b).target,((Lₚ).chart b).open_target,ht,?_,?_⟩⟩
  · exact (show ContDiffOn ℝ k (0 : X → ℝ) ((Lₚ).chart b).target from contDiffOn_const).congr eq z ht
  · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k ht,iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]

theorem fourierMeanErrorBounds {α : Type*} (σ : ℝ) (I : Finset α) (means : α → QuarticMeanField n M)
    (paid : G.RemainingMeanErrors site phase wave U V Z i j d m gain price T δ meanValue meanError σ I means) :
    FourierMeanErrorBounds Qₚ Dₚ (Lₚ).chart (Lₚ).obs (Lₚ).G σ δ m I means := by
  intro b z hz k hk u v
  obtain ⟨O,read,continuum,E₁,E₂,op,owns,normal,bound,⟨left⟩,right⟩ := paid b z hz k hk u v
  refine ⟨O,read,continuum,E₁,E₂,op,owns,normal,bound,?_,right⟩
  have ht : z ∈ ((Lₚ).chart b).target := nativeOuterCutoff_support_in_chart ((Lₚ).atlas.supportCutoff b) _ _ hz
  let proofWindow := left.window ∩ ((Lₚ).chart b).target
  have openWindow : IsOpen proofWindow := left.isOpen.inter ((Lₚ).chart b).open_target
  have here : z ∈ proofWindow := ⟨left.mem,ht⟩
  have eq : EqOn (fun y ↦ (Qₚ).observed b ((Lₚ).chart b) y u v-
        (∑ a, ((Dₚ).carrier b a y*(Dₚ).principal b a u v y).re)-continuum y)
      (fun y ↦ (Kₚ).formalMean b ((Lₚ).chart b) u v y-continuum y) proofWindow := by
    intro y hy
    have raw := G.principal_remainder site phase wave U V Z i j d m gain price T δ meanValue meanError b u v hy.2
    change (Qₚ).observed b ((Lₚ).chart b) y u v-(Kₚ).formalMean b ((Lₚ).chart b) u v y-
      ∑ a, ((Dₚ).carrier b a y*(Dₚ).principal b a u v y).re = 0 at raw
    dsimp only
    linarith only [raw]
  refine ⟨⟨proofWindow,openWindow,here,?_,?_⟩⟩
  · exact (left.reg.mono Set.inter_subset_left).congr_of_eventuallyEq_of_mem
      (eq.eventuallyEq_of_mem self_mem_nhdsWithin) here
  · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k here]
    exact left.restrict_bound openWindow here

/-- The selected lower weights, installed principal pieces and genuine
normal sample now share C's mean-ready consumer. Only the continuum
and normal-row errors and the mean's actual position price enter. -/
theorem meanReady_of_remaining_errors {α : Type*} (hδ : 0 ≤ δ) (I : Finset α) (means : α → QuarticMeanField n M)
    (value : ∀ b, ∀ z ∈ (Lₚ).obs b,
      meanObservationPrice ((finiteNormalMean I means).field ∘ (((Lₚ).chart b).symm : X → M)) z m δ ≤ (Dₚ).meanValue b z)
    (paid : G.RemainingMeanErrors site phase wave U V Z i j d m gain price T δ meanValue meanError (Lₚ).slope I means) :
    (Dₚ).MeanReady (Lₚ).chart (Lₚ).obs (Qₚ).tensor (Lₚ).G (Lₚ).slope δ m (finiteNormalMean I means) :=
  meanReady_of_actual_fourier_sampling Qₚ Dₚ (Lₚ).chart (Lₚ).obs (Lₚ).G
    (contMDiff_const_rescale (Lₚ).reference (Lₚ).smooth ((Lₚ).scale:ℝ)⁻¹)
    (fun b ↦ nativeChart_mem_maximalAtlas ((Lₚ).atlas.smoothChart b) _ _)
    (fun b ↦ nativeOuterCutoff_support_in_chart ((Lₚ).atlas.supportCutoff b) _ _)
    (Lₚ).slope_ne hδ m I means value
    (G.fourierMeanErrorBounds site phase wave U V Z i j d m gain price T δ meanValue meanError (Lₚ).slope I means paid)

/-- A normal sampler purchased from the third weight's modes supplies
mean readiness for the full fourth Fourier data, with the original
third mean restored in every principal component. -/
theorem meanReady_of_fourth_mode_sampling
    (G₄ : MixedFourierCells (Cut := Cut) (S := S) (F := F) (q := q) Lₚ U V Z 2)
    (cover : MixedPrimaryCover Lₚ U) (primaryMean : U.weight.mean = 0)
    {α : Type*} (hδ : 0 ≤ δ) (I : Finset α) (means : α → QuarticMeanField n M) :
    let Z₀ : Weight := ⟨{Z.weight with mean := 0, meanSmooth := contMDiff_const}, Z.label⟩
    let Q := mixedChartSelection (Lₚ).demand U V Z (Lₚ).phase (Lₚ).wavelength 2
    let «D» := mixedComponentData (G₄.words site phase wave U V Z 2 j) j (Lₚ).chart d m (Lₚ).slope
      (Lₚ).amplitude gain price T δ meanValue meanError
    (∀ b, ∀ z ∈ (Lₚ).obs b,
      meanObservationPrice ((finiteNormalMean I means).field ∘ (((Lₚ).chart b).symm : X → M)) z m δ ≤ «D».meanValue b z) →
    (∀ b, ∀ z ∈ (Lₚ).obs b, ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (read : α → X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
        (∀ a ∈ I, NormalMeanReading (Lₚ).G ((Lₚ).chart b) (Lₚ).slope (means a) O (read a)) ∧
        Nonempty (QuarticComponentJet (fun y ↦
          chartBilinCoefficient ((Lₚ).chart b) (mixedFourthZeroTensor Lₚ U V Z₀).val u v y -
            ∑ a ∈ I, read a u v y) z k δ (meanError b z k * (‖u‖ * ‖v‖)))) →
    «D».MeanReady (Lₚ).chart (Lₚ).obs Q.tensor (Lₚ).G (Lₚ).slope δ m (finiteNormalMean I means) := by
  intro Z₀ Q «D» value sampled
  apply G₄.meanReady_of_remaining_errors site phase wave U V Z 2 j d m gain price T δ meanValue meanError
    hδ I means value
  apply fourth_remaining_of_normal_sampling site phase wave U V Z j d m gain price T δ meanValue meanError
    G₄ (Lₚ).slope I means
  have same : (mixedFourthZeroTensor Lₚ U V Z).val = (mixedFourthZeroTensor Lₚ U V Z₀).val :=
    mixed_fourth_zero_tensor_independent_of_third_mean Lₚ U V Z cover primaryMean 0 contMDiff_const
  rw [same]
  exact sampled

end MixedFourierCells

#print axioms physicalGram_zero_transpose
#print axioms mixedForcing_zero_and_realize_symmetric
#print axioms MixedFourierCells.of_previous
#print axioms MixedFourierCells.principal_remainder
#print axioms MixedFourierCells.principal_remainder_derivatives
#print axioms MixedFourierCells.principal_remainder_jet
#print axioms MixedFourierCells.two_remaining_errors
#print axioms MixedFourierCells.fourierMeanErrorBounds
#print axioms MixedFourierCells.meanReady_of_remaining_errors
#print axioms mixed_fourth_zero_tensor_independent_of_third_mean
#print axioms MixedFourierCells.meanReady_of_fourth_mode_sampling

end CriticalEmbedding.Convergence
end
