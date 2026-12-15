import CriticalEmbedding.Feedback.FourthMotionPurchase
import CriticalEmbedding.Feedback.SpatialSamplingTariff

/-! The physical fourth table and its signed Picard representative. -/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeRealSlotDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeRealSlotDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeRealSlotChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeRealSlotChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» M : Type*} {S : Type} {n : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
variable [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}



local notation "Field" => QuarticMeanField n M

section Cell
variable {k : ℕ} (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {u : ℝ // 0 < u}) (i : «ι») (index : Fin n → ℤ)
local notation "e₀" => (L.chart i)
local notation "K₀" => (physicalGridSourceBody L.atlas L.center L.scale o b i index)
variable (N : NormalMeanChart S k L.reference (L.chart i) L.σ)
variable (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
/-- The exact last two premises of zero_paid_kernel on one live cell.
Input `picard` is the one-room conclusion of fourth_short_residual,
and `components` is the H-vs-sample price of selected_appended_receiver.
A shared residual is used for all kernel covectors and both slots. -/
theorem paid_physical_representative {I : Type*} [Fintype I] {m : ℕ} {width : Pos}
    {y : X} (center : y ∈ K₀) (t : Pos)
    (spread : 2*materialGridRadius n b ≤ (t:ℝ))
    (good : Metric.closedBall y (t:ℝ) ⊆ L.obs i ∩ N.domain)
    (imm : ∀ z ∈ L.obs i, Function.Injective (fderiv ℝ (L.reference ∘ ((e₀).symm : X → M)) z))
    (dim : Module.finrank ℝ Y = Module.finrank ℝ X + Module.finrank ℝ (E k))
    (P : Field)
    (normal : ∀ z ∈ (e₀).target, P.field ((e₀).symm z) ∈
      PolarGap.firstJetNormal (fderiv ℝ (L.reference ∘ ((e₀).symm : X → M)) z))
    (seed iterate output : SymmetricTensorSection (I:=IM) (M:=M))
    (ground gap : X → ChartForm X)
    (H : I → TensorSection (I:=IM) (M:=M))
    (gain : ℝ) (sampleValue : X → X → X → ℝ) (B A : ℝ) (nn : 0 ≤ A) :
    let R₀ := rescaled_ball L o b i index N met positive center t spread
      (good.trans Set.inter_subset_right)
    let e := L.chart i
    let Z := R₀.support ∩ K₀
    let read := fun (T : SymmetricTensorSection (I:=IM) (M:=M)) z ↦
      integerFeedbackStressRead N.stress (chartTensorField e T.val z)
    let raw := fun (T : SymmetricTensorSection (I:=IM) (M:=M)) ↦ chartTensorField e T.val
    let lin := chartTensorField e (linearStrain (I:=IM) L.σ L.reference P.field)
    let measure := fun z ↦ gain • ∑ l, chartTensorField e (H l) z
    let physical := fun z u v ↦ gain * ∑ l, chartTensorField e (H l) z u v
    (∀ z ∈ e.target, read iterate z - integerFeedbackStressRead N.stress (lin z) =
      integerFeedbackStressRead N.stress (ground z)) →
    (∀ z ∈ e.target, (ground+gap) z = measure z) →
    (∀ z u v, z ∈ e.target → chartBilinCoefficient e output.val u v z =
      chartBilinCoefficient e seed.val u v z - sampleValue z u v) →
    (∀ z ∈ L.obs i, ∀ u v, ForcingJet m width e.target {z} (fun w ↦
      physical w u v - sampleValue w u v) (A*‖u‖*‖v‖)) →
    ContDiffOn ℝ ∞ (chartTensorField e output.val) e.target →
    ContDiffOn ℝ ∞ (raw iterate) e.target →
    ContDiffOn ℝ ∞ ground e.target →
    (∀ D₀ W : X → ChartForm X, ∀ a : ℝ,
      let E₁ := raw seed - raw iterate + (D₀-W)
      ContDiffOn ℝ ∞ E₁ e.target →
      ForcingJet m width e.target (L.obs i) (D₀+gap-W) a →
      ForcingJet m width e.target (L.obs i) E₁ (B+a)) →
    ∃ E₁ : X → StrongDual ℝ S,
      ForcingJet m width R₀.domain Z E₁ (‖integerFeedbackStressRead N.stress‖*(B+A)) ∧
      ∀ z ∈ R₀.domain, ∀ s : S, integerFeedbackStressRead R₀.stress
        (chartTensorField e output.val z) (R₀.kernelPart z s) = E₁ z (R₀.kernelPart z s) := by
  intro R₀ e Z read raw lin measure physical exactGround correct reading components regular iterSmooth grSmooth picard
  let W := chartTensorField e seed.val - chartTensorField e output.val
  have agree (z : X) (_hz : z ∈ e.target) (u v : X) :
      chartTensorField e output.val z u v = chartTensorField e seed.val z u v - W z u v := by
    change _ = chartTensorField e seed.val z u v -
      (chartTensorField e seed.val z u v - chartTensorField e output.val z u v)
    rw [sub_sub_cancel]
  have rep := physical_picard_representative L o b i index N met positive
    center t spread good imm dim P normal seed iterate output W
    (integerFeedbackStressRead N.stress ∘ ground) agree exactGround regular
  have billed : Z ⊆ L.obs i :=
    Set.inter_subset_right.trans ((covered_origin L o b i index center spread).trans
      (good.trans Set.inter_subset_left))
  have inside : L.obs i ⊆ e.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) _ _
  let q := fun u v z ↦ physical z u v - sampleValue z u v
  have merged (z : X) (hz : z ∈ e.target) (u v : X) :
      W z u v = (ground+gap) z u v - q u v z := by
    rw [correct z hz]
    have h : W z u v = sampleValue z u v := by
      change chartBilinCoefficient e seed.val u v z - chartBilinCoefficient e output.val u v z = _
      rw [reading z u v hz,sub_sub_cancel]
    rw [h]
    have same : measure z u v = physical z u v := by
      simp only [measure,physical,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sum_apply]
    rw [same]
    change _ = _ - (physical z u v - sampleValue z u v)
    rw [sub_sub_cancel]
  have fiber (z : X) (hz : z ∈ L.obs i) :
      ForcingJet m width e.target {z} (ground+gap-W) A :=
    sampled_tensor e.open_target (inside hz) (ground+gap) W q A nn merged (components z hz)
  have price : ForcingJet m width e.target (L.obs i) (ground+gap-W) A := by
    have start := fiber y (billed ⟨center,center⟩)
    refine ⟨start.smooth,start.budget.1,nn,?_⟩
    intro l hl z hz
    exact (fiber z hz).budget.2.2 l hl z (mem_singleton z)
  let residual := raw seed - raw iterate + (ground-W)
  have tidy : residual = raw output - raw iterate + ground := by
    change raw seed - raw iterate + (ground - (raw seed - raw output)) = _
    abel
  have smoothAll : ContDiffOn ℝ ∞ residual e.target := by
    rw [tidy]
    exact (regular.sub iterSmooth).add grSmooth
  have full := picard ground W _ smoothAll price
  have cell : ForcingJet m width R₀.domain Z residual (B+A) :=
    ⟨full.smooth.mono R₀.inside,full.budget.1.mono R₀.inside,full.budget.2.1,
      fun k hk z hz ↦ full.budget.2.2 k hk z (billed hz)⟩
  let readS := integerFeedbackStressRead N.stress
  have cost := ForcingJet.linear R₀.openDomain (Set.inter_subset_left.trans R₀.buffered) readS cell
  refine ⟨readS ∘ residual,cost,?_⟩
  intro z hz s
  rw [rep.2 z hz s]
  change (readS (raw seed z) - readS (raw iterate z) +
    (readS (ground z) - readS (W z))) _ = readS (raw seed z - raw iterate z + (ground z-W z)) _
  rw [map_add,map_sub,map_sub]

end Cell
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The amount of motion and the sample tolerance are fixed before
the booked index k or any installed state. The stress price, including
the single copy multiplying the discretization error, is explicit.
Only a unit reserve is needed, not the special illustrative choice 3. -/
theorem booked_observer_release
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (m r : ℕ)
    (B : ℝ) :
    ∃ C tol old : Pos,
      ∀ k : ℕ, (1:ℝ) ≤ k → ∀ (raw metric : Pos) (cost : NativeGridSeedCosts),
      SpatialGridPriceBook.MeanReserve n r k raw metric cost →
      let cells := ((Fintype.card «ι»*2^n:ℕ):ℝ)
      (((m+3:ℕ):ℝ) * (cells * (C:ℝ)) ≤ (cost.meanMovement 2:ℝ)) ∧
      ∀ (L : MixedPhysicalSite κ «ι» n M), L.atlas = atlas → L.window = windows.window →
      L.amplitude ≤ (old:ℝ) → ∀ extra, blockExponent r/40 ≤ extra →
      ∀ A, 0 ≤ A → A ≤ (tol:ℝ) * L.amplitude^(1/8:ℝ) →
      let bill := ‖integerFeedbackStressRead j‖ * (L.amplitude^(1/8+extra) * 1 + A)
      let K := zero_observer_rate atlas windows j m B * bill
      0 ≤ K ∧ cells * K ≤ (cost.meanError 2:ℝ)*L.amplitude^(1/8:ℝ) ∧
      ∀ (box : Finset (Fin n → ℤ)) {count : ℕ}
        (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
        (rank : Fin count → ℕ)
        (R : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope),
        (∀ a, (R a).stress = j) →
        ∀ a, zero_transfer_fee L box slot rank R m (fun _ ↦ bill) (fun _ ↦ B) a ≤ K := by
  let fee := ‖integerFeedbackStressRead j‖
  let volume := ((m+3:ℕ):ℝ) * ((Fintype.card «ι»*2^n:ℕ):ℝ)
  have fn : 0 ≤ fee := norm_nonneg (integerFeedbackStressRead j)
  have vp : 0 ≤ volume := by unfold volume; positivity
  obtain ⟨tol,old,buy⟩ := zero_observer_release (κ:=κ) atlas windows j m r B
    fee fn (⟨1,one_pos⟩ : Pos)
  refine ⟨⟨1/(1+volume),by positivity⟩,⟨(tol:ℝ)/(1+fee),div_pos tol.property
    (add_pos_of_pos_of_nonneg zero_lt_one fn)⟩,old,?_⟩
  intro k floor raw metric cost reserve cells
  have hm : (k:ℝ) ≤ (cost.meanMovement 2:ℝ) := by exact_mod_cast (reserve.2.1 2).1
  have he : (k:ℝ) ≤ (cost.meanError 2:ℝ) := by exact_mod_cast (reserve.2.1 2).2
  constructor
  · refine le_trans ?_ (floor.trans hm)
    change ((m+3:ℕ):ℝ) * (cells * (1 / (1 + volume))) ≤ 1
    rw [← mul_assoc, ← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity : 0 < 1+volume)).2 (by
      change volume ≤ 1 * (1 + volume)
      linarith)
  intro L ha hw cap extra gap A an ap bill K
  have allowed : fee*A ≤ (tol:ℝ)*L.amplitude^(1/8:ℝ) := by
    have p : fee * ((tol:ℝ)/(1+fee)) ≤ tol := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : 0 < 1+fee)).mpr
        (by nlinarith [tol.property])
    exact (mul_le_mul_of_nonneg_left ap fn).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right p (Real.rpow_nonneg L.positive.le _))
  have paid := buy L.amplitude L.positive L.small cap extra gap (fee*A) (mul_nonneg fn an) allowed
  have same : bill = L.amplitude^(1/8+extra)*fee + fee*A := by
    change fee * (_ * (1:ℝ) + _) = _
    ring
  dsimp only [K]
  rw [same]
  exact ⟨paid.1,paid.2.1.trans (mul_le_mul_of_nonneg_right (floor.trans he)
      (Real.rpow_nonneg L.positive.le _)),paid.2.2 L ha hw⟩

/-- Both debits inhabit one actual reserve. The original H₄ and the
fresh sample use the same P₀ and the same terminal iterate Y₀. The
constructed P is the displacement after remeasuring that sample on
the already purchased affine cells. -/
theorem measured_secondary_ready
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
    (k m : ℕ) (A B F K : ℝ)
    (r : ℕ) (β ν sampleFee : ℝ)
    (beta : 0 ≤ β) (loss : ν ∈ Icc (0:ℝ) (1/40))
    (an : 0 ≤ sampleFee) :
    ∃ tol old : Pos, ∀ index : ℕ, (1:ℝ) ≤ index → ∀ (raw metric : Pos)
      (cost : NativeGridSeedCosts),
    SpatialGridPriceBook.MeanReserve n r index raw metric cost →
    let e := blockExponent r
    ∀ (L : MixedPhysicalSite κ «ι» n M),
      L.atlas = atlas → L.window = windows.window → L.exponent = e+2*β →
      L.amplitude ≤ (old:ℝ) →
      ∀ (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ)),
      ∀ (enough : ∀ i z, z ∈ tsupport (L.atlas.part i) →
        gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box),
      ∀ {count : ℕ} (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box)),
      (∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
        (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty → ∃ a, slot a = c) →
      (b:ℝ) ≤ 1 → L.δ ≤ (b:ℝ) → (∀ a, tsupport (L.atlas.part a) ⊆ L.window a) →
      let own := fun a ↦ (slot a).val.1
      let ix := fun a ↦ (slot a).val.2
      let cell := fun a ↦ physicalGridSourceBody L.atlas L.center L.scale o b (own a) (ix a)
      ∀ (y : Fin count → X) (inside : ∀ a, y a ∈ cell a)
        (N : ∀ a, NormalMeanChart S k L.reference (L.chart (own a)) L.σ) (t : Fin count → Pos)
        (spread : ∀ a, 2*materialGridRadius n b ≤ (t a:ℝ))
        (good : ∀ a, Metric.closedBall (y a) (t a:ℝ) ⊆ L.obs (own a) ∩ (N a).domain),
      (∀ a, (t a:ℝ) ≤ 1) → (∀ a, (N a).stress = j) →
      (∀ a, let U := Metric.closedBall (y a) (t a:ℝ)
        (∀ z ∈ U, ∃ P : E k →L[ℝ] S,
          ((N a).row z).comp P = ContinuousLinearMap.id ℝ (E k) ∧ ‖P‖ ≤ K) ∧
        WeightedJetBound (m+3) (t a) U (N a).row A ∧
        WeightedJetBound (m+3) (t a) U (fderiv ℝ (N a).row) B ∧
        WeightedJetBound (m+3) (t a) U (N a).frame F) →
      ∀ (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ),
      L = site.withMaterialPhases phase wave →
      ∀ (U V Z W H : Weight) (cover : MixedPrimaryCover L U)
        (v₂ : V.hasLetterOrder 2) (w₂ : W.hasLetterOrder 2)
        (z₃ : Z.hasLetterOrder 3) (h₃ : H.hasLetterOrder 3)
        (quad : «ι» → X → X → X → ℝ),
      let seed := mixedFourthZeroTensor L U V Z
      let T := mixedFourthZeroTensor L U (V.appendModes W) (Z.appendModes H)
      let g₀ := (L.amplitude^e)^(-3:ℝ)*L.amplitude^(-(e/32))
      let v : Pos := ⟨L.δ,Real.rpow_pos_of_pos L.positive _⟩
      (∀ a z, z ∈ L.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (m+3) v O {z} (g₀⁻¹ • chartTensorField (L.chart a) seed.val) 1) →
      (∀ a z, z ∈ (L.chart a).target → ∀ u v,
        chartTensorField (L.chart a) T.val z u v = chartTensorField (L.chart a) seed.val z u v - quad a u v z) →
      (∀ a z, z ∈ L.obs a → ∀ u r, ForcingJet (m+3) v (L.chart a).target {z} (quad a u r)
        (sampleFee*g₀*L.amplitude^(-ν)*‖u‖*‖r‖)) →
      ∀ (extra err : ℝ), e/40 ≤ extra → 0 ≤ err → err ≤ (tol:ℝ)*L.amplitude^(1/8:ℝ) →
      ∀ {I : Type*} [Fintype I] (P₀ : Field) (Y₀ : SymmetricTensorSection (I:=IM) (M:=M))
        (measure : I → TensorSection (I:=IM) (M:=M))
        (ground gap : «ι» → X → ChartForm X),
      (∀ i z, z ∈ L.obs i → Function.Injective
        (fderiv ℝ (L.reference ∘ ((L.chart i).symm : X → M)) z)) →
      Module.finrank ℝ Y = Module.finrank ℝ X + Module.finrank ℝ (E k) →
      (∀ i z, z ∈ (L.chart i).target → P₀.field ((L.chart i).symm z) ∈
        PolarGap.firstJetNormal (fderiv ℝ (L.reference ∘ ((L.chart i).symm : X → M)) z)) →
      (∀ i z, z ∈ (L.chart i).target →
        integerFeedbackStressRead j (chartTensorField (L.chart i) Y₀.val z) -
          integerFeedbackStressRead j (chartTensorField (L.chart i)
            (linearStrain (I:=IM) L.σ L.reference P₀.field) z) =
        integerFeedbackStressRead j (ground i z)) →
      (∀ i z, z ∈ (L.chart i).target →
        (ground i+gap i) z = g₀ • ∑ a, chartTensorField (L.chart i) (measure a) z) →
      (∀ i z, z ∈ L.obs i → ∀ u t,
        ForcingJet m v (L.chart i).target {z} (fun x ↦
          g₀ * (∑ a, chartTensorField (L.chart i) (measure a) x u t) - quad i u t x)
          (err*‖u‖*‖t‖)) →
      (∀ i, ContDiffOn ℝ ∞ (chartTensorField (L.chart i) T.val) (L.chart i).target) →
      (∀ i, ContDiffOn ℝ ∞ (chartTensorField (L.chart i) Y₀.val) (L.chart i).target) →
      (∀ i, ContDiffOn ℝ ∞ (ground i) (L.chart i).target) →
      (∀ i, ∀ D₀ D₁ : X → ChartForm X, ∀ a : ℝ,
        let E₁ := chartTensorField (L.chart i) seed.val - chartTensorField (L.chart i) Y₀.val + (D₀-D₁)
        ContDiffOn ℝ ∞ E₁ (L.chart i).target →
        ForcingJet m v (L.chart i).target (L.obs i) (D₀+gap i-D₁) a →
        ForcingJet m v (L.chart i).target (L.obs i) E₁ (L.amplitude^(1/8+extra)*1+a)) →
      let G := secondary_grid L U V Z W H cover v₂ w₂ z₃ h₃ o b box enough
      ∃ P : Field, ∀ (data : QuarticComponentData n «ι» G.count), (∀ a, G.reads data a) →
        let pricedData := { data with
          meanValue := fun _ _ ↦ (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
          meanError := fun _ _ _ ↦ (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) }
        pricedData.MeanReady site.chart site.obs
          (mixedLowerForcing site.demand U.weight (V.appendModes W).weight (Z.appendModes H).weight 2)
          site.reference site.σ site.δ m P := by
  let graph := fixed_graph_fee met positive n k m B K
  obtain ⟨C,tol,oldR,release⟩ := booked_observer_release (κ:=κ) atlas windows j m r graph
  obtain ⟨oldM,move⟩ := affine_secondary_motion (κ:=κ) atlas windows j met positive k m A B F K
    (blockExponent r) β ν sampleFee C (blockExponent_pos r) beta loss an C.property
  refine ⟨tol,⟨min (oldR:ℝ) (oldM:ℝ),lt_min oldR.property oldM.property⟩,?_⟩
  intro index floor raw metric cost reserve e L lane window degree early o b box enough count slot
    occupied small fit carry own ix cell y inside N t spread good below same account site phase wave stage
    U V Z W H cover v₂ w₂ z₃ h₃ quad seed T g₀ v initial observed sample
    extra err gap₁ nn budget I fI P₀ Y₀ measure ground gap imm dim normal exactGround correct measured
    smooth iterSmooth grSmooth picard G
  let fitChart := fun a ↦ (good a).trans Set.inter_subset_right
  let R := fun a ↦ rescaled_ball L o b (own a) (ix a) (N a) met positive
        (inside a) (t a) (spread a) (fitChart a)
  have earlyR := le_trans early (min_le_left (oldR:ℝ) (oldM:ℝ))
  have earlyM := le_trans early (min_le_right (oldR:ℝ) (oldM:ℝ))
  obtain ⟨P,movement,_,image⟩ := move L lane window degree earlyM o b box enough slot occupied
    small fit carry y inside N t spread fitChart below same account U V Z W H quad initial observed sample
  have wire (a : Fin count) := (same_support_geometry L o b (own a) (ix a) (N a) met positive
      m B K).2 v (t a) fit (spread a) (below a) (y a) (inside a) (fitChart a) (account a).1
      A F (account a).2.1 (account a).2.2.1 (account a).2.2.2
  have kept (a : Fin count) : cell a ⊆ (R a).support :=
    (rescaled_ball_source L o b (own a) (ix a) (N a) met positive
      (inside a) (t a) (spread a) (fitChart a)).2.2.2.2.2.symm.subset
  have exactStress (a : Fin count) : (R a).stress = j := (rescaled_ball_source
    L o b (own a) (ix a) (N a) met positive (inside a) (t a) (spread a) (fitChart a)).2.1.trans (same a)
  let bill := ‖integerFeedbackStressRead j‖ * (L.amplitude^(1/8+extra) * 1 + err)
  have paid (a : Fin count) :
      ∃ E₁ : X → StrongDual ℝ S,
        ForcingJet m v (R a).domain ((R a).support ∩ cell a) E₁ bill ∧
        ∀ z ∈ (R a).domain, ∀ s : S, integerFeedbackStressRead (R a).stress
          (chartTensorField (L.chart (own a)) T.val z) ((R a).kernelPart z s) =
            E₁ z ((R a).kernelPart z s) := by
    have groundEq (z : X) (hz : z ∈ (L.chart (own a)).target) :
        integerFeedbackStressRead (N a).stress (chartTensorField (L.chart (own a)) Y₀.val z) -
          integerFeedbackStressRead (N a).stress (chartTensorField (L.chart (own a))
            (linearStrain (I:=IM) L.σ L.reference P₀.field) z) =
        integerFeedbackStressRead (N a).stress (ground (own a) z) := by
      rw [same a]
      exact exactGround (own a) z hz
    obtain ⟨E₁,fee,rep⟩ := paid_physical_representative
      (m:=m) (width:=v) L o b (own a) (ix a) (N a) met positive (inside a) (t a) (spread a) (good a)
      (imm (own a)) dim P₀ (normal (own a)) seed Y₀ T (ground (own a)) (gap (own a)) measure g₀
      (fun x u v ↦ quad (own a) u v x) (L.amplitude^(1/8+extra)*1) err nn groundEq
      (correct (own a)) (fun z u t hz ↦ observed (own a) z hz u t) (measured (own a))
      (smooth (own a)) (iterSmooth (own a)) (grSmooth (own a)) (picard (own a))
    rw [same a] at fee
    exact ⟨E₁,fee,rep⟩
  choose E₁ charge reads using paid
  obtain ⟨movementCap,give⟩ := release index floor raw metric cost reserve
  obtain ⟨nonneg,residualCap,realFee⟩ := give L lane window earlyR extra gap₁ err nn budget
  refine ⟨P,?_⟩
  exact secondary_same_clock L o b box enough slot (fun _ ↦ k) R site phase wave stage
    U V Z W H cover v₂ w₂ z₃ h₃ cost m small fit carry kept
    (fun _ ↦ graph) (fun _ ↦ bill) E₁ (fun a ↦ (wire a).2.2.2.2.2) charge
    (zero_observer_rate atlas windows j m graph * bill) nonneg
    (realFee box slot (fun _ ↦ k) R exactStress) residualCap C movementCap reads P movement image

end CriticalEmbedding.Convergence.FourthPolarization
end
