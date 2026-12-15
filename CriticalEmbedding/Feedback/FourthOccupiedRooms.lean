import CriticalEmbedding.Feedback.FourthMeasuredCell
import CriticalEmbedding.Feedback.FourthOwners

/-! Actual per-cell room witnesses. The fourth-only subpartition fixes
the owner before quantization; there is no assumption that every chart
contains an admissible center over an arbitrary physical point. -/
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

private local instance affineRoomsDualXNorm {n : ℕ} : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance affineRoomsDualXSpace {n : ℕ} : NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ) := inferInstance
private local instance affineRoomsChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance affineRoomsChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) := inferInstance
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

variable {ag : BufferedScalarAtlas «ι» n M} {collar₀ : PrefixChartCollars ag m} {P : A → Set M}
namespace FourthOwners

/-- Real prestate aperture: the previous arbitrary 1/256 slack is
converted to the smaller 1/320 aperture, retaining the whole range
b ≤ √(h^e) and a threshold fixed before h. -/
theorem measured_mesh (n : ℕ) (e : ℝ) (ep : 0 < e) :
    ∃ old : Pos, ∀ h : ℝ, 0 < h → h ≤ (old:ℝ) →
      ∀ b : Pos, (b:ℝ) ≤ Real.sqrt (h^e) →
        4*materialGridRadius n b ≤ 66*Real.sqrt (h^(e-e/320)) := by
  let τ : Pos := ⟨33,by norm_num⟩
  let e₀ := 4*e/5
  obtain ⟨old,buy⟩ := full_mesh n e₀ (by unfold e₀; positivity) τ
  refine ⟨old,?_⟩
  intro h hp small b order
  let r := h^(e/10)
  have rp : 0 < r := Real.rpow_pos_of_pos hp _
  have split (x : ℝ) :
      Real.sqrt (h^(x + e/5)) = Real.sqrt (h^x)*r := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      ← Real.rpow_mul hp.le,← Real.rpow_add hp]
    congr 1
    ring
  let b₀ : Pos := ⟨(b:ℝ)/r,div_pos b.property rp⟩
  have fit : (b₀:ℝ) ≤ Real.sqrt (h^e₀) := by
    apply (div_le_iff₀ rp).mpr
    rw [← split,show e₀+e/5=e by unfold e₀; ring]
    exact order
  have eq : materialGridRadius n b = materialGridRadius n b₀ * r := by
    dsimp only [materialGridRadius,b₀]
    field_simp <;> ring
  have partialFee : 2*materialGridRadius n b ≤ 33*Real.sqrt (h^(e-e/320)) := by
    rw [eq,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (buy h hp small b₀ fit) rp.le).trans_eq ?_
    rw [mul_assoc,← split,show e₀-e₀/256+e/5=e-e/320 by unfold e₀; ring] <;> rfl
  linarith only [partialFee]

/-- Same preselected 66-aperture used by the measured owner atlas.
The cap applies even to an empty cover: no point or chart is chosen in
order to force the measured radius below 1. -/
theorem prepared_mesh (n : ℕ) (e : ℝ) (ep : 0 < e) :
    ∃ old : Pos, ∀ h : ℝ, 0 < h → h ≤ (old:ℝ) →
      let t := 66 * Real.sqrt (h^(e-e/320))
      0 < t ∧ t ≤ 1 ∧
      ∀ b : Pos, (b:ℝ) ≤ Real.sqrt (h^e) → 4*materialGridRadius n b ≤ t := by
  obtain ⟨old,pay⟩ := measured_mesh n e ep
  let l := (e-e/320)*(1/2)
  have lp : 0 < l := by unfold l; linarith
  let q : ℝ := 1/66
  have qp : 0 < q := by unfold q; norm_num
  refine ⟨⟨min (old:ℝ) (q^l⁻¹),lt_min old.property (Real.rpow_pos_of_pos qp _)⟩,?_⟩
  intro h hp early t
  refine ⟨by unfold t; positivity,?_,pay h hp (early.trans (min_le_left _ _))⟩
  have tiny : h^l ≤ q := by
    refine (Real.rpow_le_rpow hp.le (early.trans (min_le_right _ _)) lp.le).trans_eq ?_
    rw [←Real.rpow_mul qp.le,inv_mul_cancel₀ lp.ne',Real.rpow_one]
  unfold t
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
  change 66*h^l ≤ 1
  unfold q at tiny
  linarith

/-- Fourth-only refinement. The earlier s and t are not recomputed.
For any preselected fraction, the new mesh is below the fresh width
and still above the physical observation scale at the last exit. -/
theorem fourth_refinement (e : ℝ) (ep : 0 < e) (c : Pos) :
    ∃ old : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (old:ℝ) → ∀ x : ℝ, e ≤ x →
      let d := Real.sqrt (h^x)
      ∃ b : Pos, (b:ℝ) = min 1 (c:ℝ)*d ∧ h^x ≤ (b:ℝ) ∧ (b:ℝ) ≤ 1 ∧
        (b:ℝ) ≤ (c:ℝ)*d ∧ (b:ℝ) ≤ d ∧ (b:ℝ) ≤ Real.sqrt (h^e) := by
  let q := min 1 (c:ℝ)
  have qp : 0 < q := lt_min one_pos c.property
  let l := e*(1/2)
  have lp : 0 < l := by unfold l; positivity
  refine ⟨⟨q^l⁻¹,Real.rpow_pos_of_pos qp _⟩,?_⟩
  intro h hp small early x ge d
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have maxD : d ≤ Real.sqrt (h^e) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hp small ge)
  have cheap : d ≤ q := by
    refine maxD.trans ?_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    refine (Real.rpow_le_rpow hp.le early lp.le).trans_eq ?_
    change (q^l⁻¹)^l = q
    rw [←Real.rpow_mul qp.le,inv_mul_cancel₀ lp.ne',Real.rpow_one]
  have bfit : q*d ≤ d := by simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right (min_le_left 1 (c:ℝ)) dp.le)
  refine ⟨⟨q*d,mul_pos qp dp⟩,rfl,?_,bfit.trans (cheap.trans (min_le_left _ _)),
    mul_le_mul_of_nonneg_right (min_le_right _ _) dp.le,bfit,bfit.trans maxD⟩
  calc
    _ = d*d := (Real.mul_self_sqrt (Real.rpow_nonneg hp.le x)).symm
    _ ≤ q*d := mul_le_mul_of_nonneg_right cheap dp.le

variable (L : MixedPhysicalSite κ «ι» n M)
variable {collar : PrefixChartCollars L.atlas m} {opens : A → Set M}
  {rooms : FundedPolarChartCover L.atlas collar opens} (p : FourthOwners rooms)
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "L₄" => site L p

/-- Use a purchased entitlement for *the prescribed room*, not a cover
that merely contains some eligible room above the same manifold point. -/
theorem retained_center (serve : M → M → Prop)
    (paid : ∀ x a, a ∈ rooms.centers →
      x ∈ (L.atlas.chart (rooms.chart a)).source →
      L.atlas.chart (rooms.chart a) x ∈ Metric.ball (L.atlas.chart (rooms.chart a) a) (rooms.radius a/8) →
      serve x a) (a : M) (ha : a ∈ rooms.centers)
    (z : X) (hit : z ∈ (L.chart (rooms.chart a)).target)
    (core : L.center (rooms.chart a) + (L.scale:ℝ) • z ∈
      Metric.ball (L.atlas.chart (rooms.chart a) a) (rooms.radius a/8)) :
    let i := rooms.chart a
    let x := (L.chart i).symm z
    (L.chart i) x = z ∧ x ∈ (L.atlas.chart i).source ∧
    L.atlas.chart i x = L.center i + (L.scale:ℝ) • z ∧ serve x a := by
  intro i x
  have src : x ∈ (L.atlas.chart i).source := (L.chart i).map_target hit
  have same : L.atlas.chart i x = L.center i + (L.scale:ℝ) • z := by
    have eq := (L.chart i).right_inv hit
    have d : (L.scale:ℝ)⁻¹ • (L.atlas.chart i x - L.center i) = z := eq
    rw [← d,smul_smul,mul_inv_cancel₀ L.scale.property.ne',one_smul,add_comm,sub_add_cancel]
  exact ⟨(L.chart i).right_inv hit,src,same,paid x a ha src (same.symm ▸ core)⟩

/-- Specialize the measured affine entitlement to exactly the occupied
cells. The old room, observation set, F and σ are retained; only the
partition used by the fourth return changes. -/
theorem sampled_affine_rooms
    (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ))
    (k J : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (fee bound η : ℝ) (t : Pos)
    (attached : ∀ i : «ι», X → NormalMeanChart S k L.reference (L.chart i) L.σ → Prop)
    (force : «ι» → X → StrongDual ℝ S)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (force i) (L.chart i).target)
    (bought : ∀ a ∈ rooms.centers, let i := rooms.chart a
      ∀ y ∈ (L.chart i).target,
      L.center i + (L.scale:ℝ) • y ∈ Metric.ball (L.atlas.chart i a) (rooms.radius a/8) →
      let V := Metric.closedBall y (t:ℝ)
      ∀ f : X → StrongDual ℝ S, ContDiffOn ℝ ∞ f (L.chart i).target →
      ∃ N : NormalMeanChart S k L.reference (L.chart i) L.σ,
        V ⊆ L.obs i ∩ N.domain ∧ N.stress = j ∧ N.metric = (fun _ ↦ met) ∧
        attached i y N ∧
        (∀ z ∈ Metric.closedBall y ((t:ℝ)/2), N.forcing =ᶠ[𝓝 z] f) ∧
        (∀ z ∈ V, ∃ P : E k →L[ℝ] S,
          (N.row z).comp P = ContinuousLinearMap.id ℝ (E k) ∧ ‖P‖ ≤ bound) ∧
        WeightedJetBound J t V N.row fee ∧
        WeightedJetBound J t V (fderiv ℝ N.row) fee ∧
        WeightedJetBound J t V N.frame (1+η))
    (spread : 4*materialGridRadius n b ≤ (t:ℝ)) :
    let Ix := ↥((Finset.univ : Finset «ι») ×ˢ box)
    let cell := fun c : Ix ↦ physicalGridSourceBody (L₄).atlas L.center L.scale o b c.val.1 c.val.2
    ∃ count : ℕ, ∃ slot : Fin count ↪ Ix,
      (∀ c : Ix, (cell c).Nonempty → ∃ a, slot a = c) ∧
      ∃ y : Fin count → X, ∃ N : ∀ a, NormalMeanChart S k L.reference (L.chart (slot a).val.1) L.σ,
        ∀ a, let i := (slot a).val.1
        let V := Metric.closedBall (y a) (t:ℝ)
        y a ∈ cell (slot a) ∧ V ⊆ L.obs i ∩ (N a).domain ∧
        (N a).stress = j ∧ (N a).metric = (fun _ ↦ met) ∧
        attached i (y a) (N a) ∧
        (∀ z ∈ cell (slot a), (N a).forcing =ᶠ[𝓝 z] force i) ∧
        (∀ z ∈ V, ∃ P : E k →L[ℝ] S,
          ((N a).row z).comp P = ContinuousLinearMap.id ℝ (E k) ∧ ‖P‖ ≤ bound) ∧
        WeightedJetBound J t V (N a).row fee ∧
        WeightedJetBound J t V (fderiv ℝ (N a).row) fee ∧
        WeightedJetBound J t V (N a).frame (1+η) := by
  intro Ix cell
  obtain ⟨count,slot,covers,live⟩ := occupied L p o b box
  choose y data using live
  have offer (a : Fin count) :
      let i := (slot a).val.1
      let V := Metric.closedBall (y a) (t:ℝ)
      ∃ N : NormalMeanChart S k L.reference (L.chart i) L.σ,
        V ⊆ L.obs i ∩ N.domain ∧ N.stress = j ∧ N.metric = (fun _ ↦ met) ∧
        attached i (y a) N ∧
        (∀ z ∈ Metric.closedBall (y a) ((t:ℝ)/2), N.forcing =ᶠ[𝓝 z] force i) ∧
        (∀ z ∈ V, ∃ P : E k →L[ℝ] S,
          (N.row z).comp P = ContinuousLinearMap.id ℝ (E k) ∧ ‖P‖ ≤ bound) ∧
        WeightedJetBound J t V N.row fee ∧
        WeightedJetBound J t V (fderiv ℝ N.row) fee ∧
        WeightedJetBound J t V N.frame (1+η) := by
    intro i V
    obtain ⟨_,target,_,c,hc,eq,pos⟩ := data a
    have award := bought c hc
    dsimp only at award
    rw [eq] at award
    exact award (y a) target pos _ (smooth i)
  choose N accounts using offer
  refine ⟨count,slot,covers,y,N,?_⟩
  intro a i V
  obtain ⟨U,e,f,valid,trace,whole⟩ := accounts a
  refine ⟨(data a).1,U,e,f,valid,?_,whole⟩
  intro z hz
  apply trace z
  exact covered_origin L₄ o b i (slot a).val.2 (data a).1 (t:=⟨(t:ℝ)/2,half_pos t.property⟩)
    (by change 2*materialGridRadius n b ≤ (t:ℝ)/2; linarith only [spread]) hz


end FourthOwners
namespace FourthOwners
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Y" => E (criticalDim n)
local notation "Field" => QuarticMeanField n M
/-- Atlas and price are fixed before installation. The only variable
geometric input is the affine entitlement in the actual owner; there
is no prescribed family of physical-grid charts, no injected indices
and no assumption about nonempty cells or rooms. All inherited fields
remain evaluated at the current physical phases. -/
theorem measured_from_same_rooms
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
      ∃ P : Field, ∀ (data : QuarticComponentData n «ι» G.count), (∀ a, G.reads data a) →
        let pricedData := { data with
          meanValue := fun _ _ ↦ (cost.meanMovement 2:ℝ)*orig.amplitude^(-(1/40:ℝ))*orig.δ^(-9/2:ℝ)
          meanError := fun _ _ _ ↦ (cost.meanError 2:ℝ)*orig.amplitude^(1/8:ℝ) }
        pricedData.MeanReady orig.chart orig.obs
          (mixedLowerForcing orig.demand U.weight (V.appendModes W).weight (Z.appendModes H).weight 2)
          orig.reference orig.σ orig.δ m P := by
  obtain ⟨tol,oldR,ready⟩ := measured_secondary_ready (κ:=κ) atlas windows j met positive k m
    fee fee (1+η) K r β ν sampleFee beta loss an
  obtain ⟨oldT,mesh⟩ := prepared_mesh n (blockExponent r) (blockExponent_pos r)
  refine ⟨tol,⟨min (oldR:ℝ) (oldT:ℝ),lt_min oldR.property oldT.property⟩,?_⟩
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
  have pre := early.trans (min_le_left (oldR:ℝ) (oldT:ℝ))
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
  exact ready index floor raw metric cost reserve (site L p) lane window degree pre o b box enough
    slot occupied tiny fit (fun _ ↦ Subset.rfl) y (fun a ↦ (charge a).1) N (fun _ ↦ t)
    (fun _ ↦ twice) (fun a ↦ (charge a).2.1) (fun _ ↦ small) (fun a ↦ (charge a).2.2.1)
    (fun a ↦ (charge a).2.2.2.2.2.2)
    (site orig p) phase wave rfl U V Z W H (primary L p cover) v₂ w₂ z₃ h₃ quad
    initial observed sample extra err gap₁ nn budget P₀ Y₀ measure ground gap imm dim normal
    exactGround correct measured smooth iterSmooth grSmooth picard

end FourthOwners
end CriticalEmbedding.Convergence.FourthPolarization
end
