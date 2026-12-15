import CriticalEmbedding.Feedback.FourthOccupiedRooms

/-! Bill the measured, occupied cells at their proved unit charge before applying
any reserve monotonicity. The ambient sampling book (which may pay a very large
first-mean Gram term) is unchanged. The unit quote is only used to display the
actual two grade-2 debits in the proof of the *same* component solve. -/
noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Installation Installation.FiniteInstallationFamily Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {κ «ι» M A : Type*} {n m : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance unitRoomsDualXNorm {n : ℕ} : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance unitRoomsDualXSpace {n : ℕ} : NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ) := inferInstance
private local instance unitRoomsChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance unitRoomsChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) := inferInstance
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

variable {ag : BufferedScalarAtlas «ι» n M} {collar₀ : PrefixChartCollars ag m} {P : A → Set M}
namespace FourthOwners
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Y" => E (criticalDim n)
local notation "Field" => QuarticMeanField n M

theorem unit_observer_release
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (m r : ℕ)
    (B : ℝ) :
    ∃ C tol old : Pos,
      let cells := ((Fintype.card «ι»*2^n:ℕ):ℝ)
      (((m+3:ℕ):ℝ) * (cells * (C:ℝ)) ≤ (1:ℝ)) ∧
      ∀ (L : MixedPhysicalSite κ «ι» n M), L.atlas = atlas → L.window = windows.window →
      L.amplitude ≤ (old:ℝ) → ∀ extra, blockExponent r/40 ≤ extra →
      ∀ A, 0 ≤ A → A ≤ (tol:ℝ) * L.amplitude^(1/8:ℝ) →
      let bill := ‖integerFeedbackStressRead j‖ * (L.amplitude^(1/8+extra) * 1 + A)
      let K := zero_observer_rate atlas windows j m B * bill
      0 ≤ K ∧ cells * K ≤ (1:ℝ)*L.amplitude^(1/8:ℝ) ∧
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
  intro cells
  constructor
  · change ((m+3:ℕ):ℝ) * (cells * (1 / (1 + volume))) ≤ 1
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
  exact ⟨paid.1,paid.2.1,paid.2.2 L ha hw⟩

/-- This is only the display map for secondary_same_clock. It is not a new
sampling tariff and in particular we do not assert MeanReserve for it. -/
def fourthDisplay (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  {cost with
    meanMovement := fun i ↦ if i = 2 then 1 else cost.meanMovement i
    meanError := fun i ↦ if i = 2 then 1 else cost.meanError i}

theorem fourthDisplay_debit {index r : ℕ} {raw metric : Pos} {cost : NativeGridSeedCosts}
    (floor : (1:ℝ) ≤ index) (reserve : SpatialGridPriceBook.MeanReserve n r index raw metric cost) :
    (fourthDisplay cost).meanMovement 2 ≤ cost.meanMovement 2 ∧
    (fourthDisplay cost).meanError 2 ≤ cost.meanError 2 := by
  have enough : (1:ℝ≥0) ≤ index := by exact_mod_cast floor
  exact ⟨enough.trans (reserve.2.1 2).1,enough.trans (reserve.2.1 2).2⟩

/-- A component-solver output for the genuinely appended second and third
rows. Keep the exact spectrum as labels and the original packet clock.
Only charge the true unit bill of the last mean, not the global Gram reserve. -/
theorem unit_component_exit (L : Site) (U V Z W H : Weight) {m : ℕ} {N : ℕ}
    (data : QuarticComponentData n «ι» N) (P : Field)
    (modes : Fin N → QuarticModeField n M) (label : Fin N → κ →₀ ℤ)
    (w : ℝ) (hw : 0 < w) (fit : w ≤ L.δ)
    (ready : ∀ a,data.ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    (one : quarticModeBill L 3 m (data.exitPrices L.δ w) (fun a ↦ (label a).support.card ≤ 1))
    (many : quarticModeBill L 3 m (data.exitPrices L.δ w) (fun a ↦ 2 ≤ (label a).support.card)) :
    let priced := { data with
      meanValue := fun _ _ ↦ (1:ℝ)*L.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ)
      meanError := fun _ _ _ ↦ (1:ℝ)*L.amplitude^(1/8:ℝ) }
    let V' := V.appendModes W
    let Z' := Z.appendModes H
    let Y₄ : Weight := ⟨QuarticWeight.fromComponents data.wavelength P modes, label⟩
    priced.MeanReady L.chart L.obs (mixedLowerForcing L.demand U.weight V'.weight Z'.weight 2)
      L.reference L.σ L.δ m P →
    QuarticComponentSolve L.chart L.obs 3 (quarticFourthForcing U.weight V'.weight Z'.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude w 5 5 {Y₄.weight} := by
  intro priced V' Z' Y₄ mean
  have movement : (1:ℝ) ≤ 3 := by norm_num
  have comparison := movement
  refine QuarticComponentData.solveOfSplitModes_at_exit L 3 m w hw fit priced
    (mixedLowerForcing L.demand U.weight V'.weight Z'.weight 2) P modes label
    mean ready ?_ one many
  intro b z hz
  have fourth : (Real.sqrt L.amplitude)^4 = L.amplitude^2 := by
    calc
      _ = ((Real.sqrt L.amplitude)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt L.positive.le]
  have hδ := hw.trans_le fit
  have hp := L.positive
  constructor
  · change (Real.sqrt L.amplitude)^4 *
      ((1:ℝ)*L.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ)) ≤
      3*(L.amplitude^(((3:ℝ)+1)/2-1/40)*L.δ^(-3*(3:ℝ)/2))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right movement (by positivity))
    apply le_of_eq
    rw [fourth,show ((3:ℝ)+1)/2-1/40 = 2 + (-(1/40:ℝ)) by norm_num,
      show -3*(3:ℝ)/2 = -9/2 by norm_num,Real.rpow_add hp,Real.rpow_two]
    ring
  · intro k _
    change (Real.sqrt L.amplitude)^4 * ((w/L.δ)^k *
      ((1:ℝ)*L.amplitude^(1/8:ℝ))) ≤ 3*L.amplitude^(2+1/8:ℝ)
    have discount : (w/L.δ)^k ≤ 1 :=
      pow_le_one₀ (div_nonneg hw.le hδ.le) ((div_le_one hδ).mpr fit)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (show 0 ≤ (1:ℝ)*L.amplitude^(1/8:ℝ) by positivity) discount)
      (by positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right comparison (by positivity))
    apply le_of_eq
    rw [fourth,Real.rpow_add hp,Real.rpow_two]
    ring

theorem occupied_unit_exit
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
    (k m : ℕ) (fee η K : ℝ)
    (r : ℕ) (β ν sampleFee : ℝ)
    (beta : 0 ≤ β) (loss : ν ∈ Icc (0:ℝ) (1/40))
    (an : 0 ≤ sampleFee) :
    ∃ tol old : Pos, ∀ index : ℕ, (1:ℝ) ≤ index → ∀ (raw metric : Pos)
      (cost : NativeGridSeedCosts),
    SpatialGridPriceBook.MeanReserve n r index raw metric cost →
    let e := blockExponent r
    ∀ (orig : Site) (phase : κ → M → ℝ) (wave : κ → ℝ),
      let L := orig.withMaterialPhases phase wave
      ∀ {u : ℕ} {collar : PrefixChartCollars L.atlas u} {op : A → Set M}
        {fund : FundedPolarChartCover L.atlas collar op} (p : FourthOwners fund),
      p.atlas = atlas → (fun i ↦ tsupport (p.part i)) = windows.window →
      L.exponent = e+2*β → L.amplitude ≤ (old:ℝ) →
      let radius := 66*Real.sqrt (L.amplitude^(e-e/320))
      (∀ a ∈ fund.centers, let i := fund.chart a
        ∀ y ∈ (L.chart i).target,
        L.center i + (L.scale:ℝ) • y ∈ Metric.ball (L.atlas.chart i a) (fund.radius a/8) →
        let V := Metric.closedBall y radius
        ∀ f : X → StrongDual ℝ S, ContDiffOn ℝ ∞ f (L.chart i).target →
        ∃ (N : NormalMeanChart S k L.reference (L.chart i) L.σ) (ht : 0 < radius),
          V ⊆ L.obs i ∩ N.domain ∧ N.stress = j ∧ N.metric = (fun _ ↦ met) ∧
          (∀ z ∈ Metric.closedBall y (radius/2), N.forcing =ᶠ[𝓝 z] f) ∧
          (∀ z ∈ V, ∃ P : E k →L[ℝ] S,
            (N.row z).comp P = ContinuousLinearMap.id ℝ (E k) ∧ ‖P‖ ≤ K) ∧
          WeightedJetBound (m+3) ⟨radius,ht⟩ V N.row fee ∧
          WeightedJetBound (m+3) ⟨radius,ht⟩ V (fderiv ℝ N.row) fee ∧
          WeightedJetBound (m+3) ⟨radius,ht⟩ V N.frame (1+η)) →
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
      (∀ i, ContDiffOn ℝ ∞ (chartTensorField (L.chart i) Y₀.val) (L.chart i).target) →
      (∀ i, ContDiffOn ℝ ∞ (ground i) (L.chart i).target) →
      (∀ i, ∀ D₀ D₁ : X → ChartForm X, ∀ a : ℝ,
        let E₁ := chartTensorField (L.chart i) seed.val - chartTensorField (L.chart i) Y₀.val + (D₀-D₁)
        ContDiffOn ℝ ∞ E₁ (L.chart i).target →
        ForcingJet m v (L.chart i).target (L.obs i) (D₀+gap i-D₁) a →
        ForcingJet m v (L.chart i).target (L.obs i) E₁ (L.amplitude^(1/8+extra)*1+a)) →
      ∀ (o : «ι» → X) (b : Pos), L.δ ≤ (b:ℝ) → (b:ℝ) ≤ Real.sqrt (L.amplitude^e) →
      ∃ box : Finset (Fin n → ℤ), ∃ enough : ∀ i z, z ∈ tsupport (p.part i) →
        gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box,
      let G := secondary_grid (site L p) U V Z W H (primary L p cover) v₂ w₂ z₃ h₃ o b box enough
      ∃ P : Field,
        ((fourthDisplay cost).meanMovement 2 ≤ cost.meanMovement 2 ∧
         (fourthDisplay cost).meanError 2 ≤ cost.meanError 2) ∧
        ∀ (data : QuarticComponentData n «ι» G.count), (∀ a, G.reads data a) →
        ∀ (modes : Fin G.count → QuarticModeField n M)
          (w : ℝ), 0 < w → w ≤ orig.δ →
        (∀ a,data.ModeReady orig.chart orig.obs orig.reference orig.σ orig.δ m a (modes a)) →
        quarticModeBill L 3 m (data.exitPrices orig.δ w)
          (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
        quarticModeBill L 3 m (data.exitPrices orig.δ w)
          (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) →
        let Y₄ : Weight := ⟨QuarticWeight.fromComponents data.wavelength P modes,
          fun a ↦ mixedGridLabel G.labels a⟩
        QuarticComponentSolve orig.chart orig.obs 3
          (quarticFourthForcing U.weight (V.appendModes W).weight (Z.appendModes H).weight)
          orig.reference m (Real.sqrt orig.amplitude) orig.σ orig.amplitude w 5 5 {Y₄.weight} := by
  let graph := fixed_graph_fee met positive n k m fee K
  obtain ⟨C,tol,oldR,release⟩ := unit_observer_release (κ:=κ) atlas windows j m r graph
  obtain ⟨oldM,move⟩ := affine_secondary_motion (κ:=κ) atlas windows j met positive k m fee fee (1+η) K
    (blockExponent r) β ν sampleFee C (blockExponent_pos r) beta loss an C.property
  obtain ⟨oldT,mesh⟩ := prepared_mesh n (blockExponent r) (blockExponent_pos r)
  refine ⟨tol,⟨min (min (oldR:ℝ) (oldM:ℝ)) (oldT:ℝ),lt_min (lt_min oldR.property oldM.property) oldT.property⟩,?_⟩
  intro index floor raw metric cost reserve e orig phase wave L u collar op fund p lane window degree
    early radius reach
    U V Z W H cover v₂ w₂ z₃ h₃ quad seed T g₀ v initial observed sample
    extra err gap₁ nn budget I fI P₀ Y₀ measure ground gap imm dim normal exactGround correct measured
    iterSmooth grSmooth picard o b fit bound
  have smooth (i : «ι») : ContDiffOn ℝ ∞ (chartTensorField (L.chart i) T.val) (L.chart i).target := by
    have live (a : «ι») (z : X) (hz : z ∈ L.obs a) :
        ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
          ContDiffOn ℝ ∞ ((1:ℝ) • chartTensorField (L.chart a) T.val) O := by
      obtain ⟨O,op,hit,inside,before⟩ := initial a z hz
      have gp : 0 < g₀ := by
        have hp := L.positive
        unfold g₀
        positivity
      have base : ContDiffOn ℝ ∞ (chartTensorField (L.chart a) seed.val) O := by
        simpa only [Pi.smul_apply,smul_smul,mul_inv_cancel₀ gp.ne',one_smul] using before.smooth.const_smul g₀
      refine ⟨O,op,hit,?_⟩
      rw [one_smul]
      apply contDiffOn_clm_apply.mpr
      intro u
      apply contDiffOn_clm_apply.mpr
      intro t
      have value := contDiffOn_clm_apply.mp (contDiffOn_clm_apply.mp base u) t
      exact (value.sub ((sample a z hz u t).smooth.mono inside)).congr
        (fun x hx ↦ observed a x (inside hx) u t)
    have he : L.chart i ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
    simpa only [one_smul] using mixed_fourth_zero_tensor_regular L U
      (V.appendModes W) (Z.appendModes H) 1 live (L.chart i) he
  have pre := early.trans (min_le_left (min (oldR:ℝ) (oldM:ℝ)) (oldT:ℝ))
  obtain ⟨pos,small,wide⟩ := mesh L.amplitude L.positive (early.trans (min_le_right _ _))
  let t : Pos := ⟨radius,pos⟩
  have tiny : (b:ℝ) ≤ 1 := bound.trans ((Real.sqrt_le_sqrt
    (Real.rpow_le_one L.positive.le L.small (blockExponent_pos r).le)).trans_eq Real.sqrt_one)
  obtain ⟨box,enough⟩ := exists_gridStencil_truncation p.atlas L.center L.scale o b
  refine ⟨box,enough,?_⟩
  have spread := wide b bound
  have twice : 2*materialGridRadius n b ≤ (t:ℝ) := by
    change 2*materialGridRadius n b ≤ radius
    change 4*materialGridRadius n b ≤ radius at spread
    linarith only [spread,pos]
  obtain ⟨count,slot,occupied,y,N,charge⟩ := sampled_affine_rooms L p o b box k (m+3) j met
    fee K η t (fun _ _ _ ↦ True) (fun _ _ ↦ 0) (fun _ ↦ contDiffOn_const) (by
      intro a ha i z hz ok U f sf
      obtain ⟨R,ht,inside,hj,hm,fg,remainder⟩ := reach a ha z hz ok f sf
      exact ⟨R,inside,hj,hm,trivial,fg,remainder⟩) spread
  let live := site L p
  let own := fun a ↦ (slot a).val.1
  let ix := fun a ↦ (slot a).val.2
  let cell := fun a ↦ physicalGridSourceBody live.atlas live.center live.scale o b (own a) (ix a)
  have inside (a : Fin count) : y a ∈ cell a := (charge a).1
  have good (a : Fin count) : Metric.closedBall (y a) (t:ℝ) ⊆ live.obs (own a) ∩ (N a).domain :=
    (charge a).2.1
  have same (a : Fin count) : (N a).stress = j := (charge a).2.2.1
  have account := fun a ↦ (charge a).2.2.2.2.2.2
  have carry (i : «ι») : tsupport (live.atlas.part i) ⊆ live.window i := Subset.rfl
  let fitChart := fun a ↦ (good a).trans Set.inter_subset_right
  let R := fun a ↦ rescaled_ball live o b (own a) (ix a) (N a) met positive
        (inside a) t twice (fitChart a)
  have earlyR := le_trans pre (min_le_left (oldR:ℝ) (oldM:ℝ))
  have earlyM := le_trans pre (min_le_right (oldR:ℝ) (oldM:ℝ))
  obtain ⟨P,movement,_,image⟩ := move live lane window degree earlyM o b box enough slot occupied
    tiny fit carry y inside N (fun _ ↦ t) (fun _ ↦ twice) fitChart (fun _ ↦ small) same account U V Z W H quad initial observed sample
  have wire (a : Fin count) := (same_support_geometry live o b (own a) (ix a) (N a) met positive
      m fee K).2 v t fit twice small (y a) (inside a) (fitChart a) (account a).1
      fee (1+η) (account a).2.1 (account a).2.2.1 (account a).2.2.2
  have kept (a : Fin count) : cell a ⊆ (R a).support :=
    (rescaled_ball_source live o b (own a) (ix a) (N a) met positive
      (inside a) t twice (fitChart a)).2.2.2.2.2.symm.subset
  have exactStress (a : Fin count) : (R a).stress = j := (rescaled_ball_source
    live o b (own a) (ix a) (N a) met positive (inside a) t twice (fitChart a)).2.1.trans (same a)
  let bill := ‖integerFeedbackStressRead j‖ * (live.amplitude^(1/8+extra) * 1 + err)
  have paid (a : Fin count) :
      ∃ E₁ : X → StrongDual ℝ S,
        ForcingJet m v (R a).domain ((R a).support ∩ cell a) E₁ bill ∧
        ∀ z ∈ (R a).domain, ∀ s : S, integerFeedbackStressRead (R a).stress
          (chartTensorField (live.chart (own a)) T.val z) ((R a).kernelPart z s) =
            E₁ z ((R a).kernelPart z s) := by
    have groundEq (z : X) (hz : z ∈ (live.chart (own a)).target) :
        integerFeedbackStressRead (N a).stress (chartTensorField (live.chart (own a)) Y₀.val z) -
          integerFeedbackStressRead (N a).stress (chartTensorField (live.chart (own a))
            (linearStrain (I:=IM) live.σ live.reference P₀.field) z) =
        integerFeedbackStressRead (N a).stress (ground (own a) z) := by
      rw [same a]
      exact exactGround (own a) z hz
    obtain ⟨E₁,fee,rep⟩ := paid_physical_representative
      (m:=m) (width:=v) live o b (own a) (ix a) (N a) met positive (inside a) t twice (good a)
      (imm (own a)) dim P₀ (normal (own a)) seed Y₀ T (ground (own a)) (gap (own a)) measure g₀
      (fun x u v ↦ quad (own a) u v x) (live.amplitude^(1/8+extra)*1) err nn groundEq
      (correct (own a)) (fun z u t hz ↦ observed (own a) z hz u t) (measured (own a))
      (smooth (own a)) (iterSmooth (own a)) (grSmooth (own a)) (picard (own a))
    rw [same a] at fee
    exact ⟨E₁,fee,rep⟩
  choose E₁ paidJets reads using paid
  obtain ⟨movementCap,give⟩ := release
  obtain ⟨nonneg,residualCap,realFee⟩ := give live lane window earlyR extra gap₁ err nn budget
  refine ⟨P,fourthDisplay_debit floor reserve,?_⟩
  intro data read modes w hw width ready one many
  refine unit_component_exit L U V Z W H data P modes (mixedGridLabel
    (secondary_grid live U V Z W H (primary L p cover) v₂ w₂ z₃ h₃ o b box enough).labels)
    w hw width ready one many ?_
  exact secondary_same_clock live o b box enough slot (fun _ ↦ k) R (site orig p) phase wave rfl
    U V Z W H (primary L p cover) v₂ w₂ z₃ h₃ (fourthDisplay cost) m tiny fit carry kept
    (fun _ ↦ graph) (fun _ ↦ bill) E₁ (fun a ↦ (wire a).2.2.2.2.2) paidJets
    (zero_observer_rate atlas windows j m graph * bill) nonneg
    (realFee box slot (fun _ ↦ k) R exactStress) residualCap C movementCap reads P movement image data read

end FourthOwners
end CriticalEmbedding.Convergence.FourthPolarization
end
