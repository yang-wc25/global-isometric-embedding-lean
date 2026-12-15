import CriticalEmbedding.Feedback.FourthRemodulation
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalNormalMeanSourcePrices

/-! The exact fourth zero-source mask at its own derivative grade. -/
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

private local instance nativeFourthDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeFourthChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» M : Type*} {S : Type} {n : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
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
local notation "χ₀" => (physicalGridMask L.atlas L.center L.scale o b i index)
local notation "cut₀" => (χ₀ ∘ ((e₀).symm : X → M))
variable (R : NormalMeanChart S k L.G (L.chart i) L.slope)
local notation "Fc" => (L.G ∘ ((e₀).symm : X → M))
local notation "cols" => (fun (l : Fin k) (x : X) ↦ R.frame x (EuclideanSpace.single l 1))
local notation "sample" => (R.support ∩ K₀)
local notation "supply" => (fun (g : ℝ) (v : Pos) (H : ℕ) (T : X → ChartForm X) ↦
  ∀ z ∈ L.obs i, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (e₀).target ∧
    ForcingJet H v O {z} (g⁻¹ • T) 1)
local notation "dual₀" => (integerFeedbackStressRead R.stress)
local notation "priced" => (fun (T : X → ChartForm X) ↦ -(dual₀ ∘ T))


/-- The signed input of withPrimaryDifference is the negative of the
prescribed stress. Consequently it places the positive row part of T.
The normalized tensor is charged only on actual physical samples. -/
theorem received_zero_source {g : ℝ} {v : Pos} {J H : ℕ}
    (T : X → ChartForm X) (gp : 0 < g) (grade : J+1 ≤ H)
    (regular : ContDiffOn ℝ ∞ (g⁻¹ • T) (e₀).target) (localPrice : supply g v H T) :
    ContDiffOn ℝ ∞ (priced T) R.domain ∧
    WeightedJetBound (J+1) v sample (priced T) (‖dual₀‖*g) := by
  have smooth : ContDiffOn ℝ ∞ T (e₀).target := by
    simpa only [Pi.smul_apply,smul_smul,mul_inv_cancel₀ gp.ne',one_smul] using regular.const_smul g
  have membership : K₀ ⊆ L.obs i :=
    (physicalGridSourceBody_spec L.atlas L.center L.scale o b i index L.smallScale).2.1
  refine ⟨((dual₀).contDiff.comp_contDiffOn (smooth.mono R.inside)).neg,
    mul_nonneg (norm_nonneg dual₀) gp.le,?_⟩
  intro t ht z hz
  obtain ⟨O,op,hit,_,window⟩ := localPrice z (membership hz.2)
  have setIn : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr hit
  have raw : ForcingJet H v O {z} T g := by
    have raw' := ForcingJet.scale op setIn g window
    rw [abs_of_pos gp,mul_one] at raw'
    apply raw'.congr op setIn
    intro y _
    change T y = g • (g⁻¹ • T y)
    rw [smul_smul,mul_inv_cancel₀ gp.ne',one_smul]
  exact (ForcingJet.neg op setIn (ForcingJet.linear op setIn dual₀ raw)).budget.2.2 t
    (ht.trans grade) z rfl

/-- A field for an actual source (smooth, priced only after a single
normalization) together with its movement on every observer. The
unpaid local discrepancy is exactly the kernel summand. -/
theorem received_zero_cell {g : ℝ} {v : Pos} {J H : ℕ}
    (T : X → ChartForm X) (gp : 0 < g) (grade : J+1 ≤ H)
    (regular : ContDiffOn ℝ ∞ (g⁻¹ • T) (e₀).target) (localPrice : supply g v H T)
    (symmetric : ∀ z ∈ (e₀).target, ∀ a c : X, T z a c = T z c a)
    (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b) (carry : tsupport (L.atlas.part i) ⊆ L.window i)
    (off : ∀ z ∈ R.domain, z ∉ R.support → cut₀ z = 0)
    {upper lower frame B : ℝ} (row : Fin k → ℝ) (positive : 0 < lower)
    (guard₀ : ∀ z ∈ sample, normalRowEntryMap L.slope Fc cols z ∈ FirstJetClass.firstJets upper lower)
    (rows : ∀ l, WeightedJetBound (J+1) v sample (normalizedNormalShapeRow L.slope Fc (cols l)) (row l))
    (columns : JetBudget (J+1) v R.domain sample R.frame frame)
    (projection : WeightedJetBound (J+1) v sample (fun z ↦ metricKernelProjection (R.metric z) (R.row z)) B) :
    let A := ‖dual₀‖*g
    let fee := (normalMeanChartPrice L J:ℝ)*
      (normalMeanGeometryPrice n J lower (∑ a,row a) frame*
      ((2:ℝ)^(J+1)*(carrierObservationCutoffPrice L.atlas (J+1):ℝ))*‖normalMeanStressReader R.stress‖)*
      (A+2^(J+1)*A*B)
    ∃ P : Field, tsupport P.field ⊆ (e₀).symm '' sample ∧
      (∀ x, ‖P.field x‖ ≤ normalMeanOccupiedPrice ((e₀).symm '' sample) x fee) ∧
      (∀ a z, z ∈ L.obs a → ∀ t ≤ J,
        (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (P.field ∘ ((L.chart a).symm : X → M)) z‖ ≤
          normalMeanOccupiedPrice ((e₀).symm '' sample) ((L.chart a).symm z) fee / (v:ℝ)) ∧
      (∀ a z, z ∈ (L.chart a).target →
        P.field ((L.chart a).symm z) ∈ (fderiv ℝ (L.G ∘ ((L.chart a).symm : X → M)) z).toLinearMap.rangeᗮ) ∧
      ∀ z ∈ R.domain, ∀ u w : X,
        cut₀ z * T z u w - quarticPacketComponent e₀ u w
          (linearStrain (I:=IM) L.slope L.G P.field) z =
        cut₀ z * dual₀ (T z) (R.kernelPart z (R.stress.symm (symmetricSquareProduct X u w))) := by
  intro A fee
  let w₀ := priced T
  obtain ⟨hw,source⟩ := received_zero_source L o b i index R T gp grade regular localPrice
  let mask := normalMean_physical_mask_jets L o b i index (J+1) v small fit R.domain R.openDomain R.inside
  let C := physicalGridNormalMean L o b i index R w₀ hw mask.smooth off
  have he (a : «ι») : L.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
  have smooth : ContMDiff IM IY ∞ L.G := contMDiff_const_rescale _ L.smooth _
  obtain ⟨P,supp,germ⟩ := C.exists_placed (he i)
  have outer : tsupport P.field ⊆ (e₀).symm '' R.support := supp.trans (image_mono Set.inter_subset_left)
  refine ⟨P,supp,?_,?_,?_,?_⟩
  · exact physicalGridNormalMean_rowPart_value L o b i index R J v small fit w₀ hw off row positive
      guard₀ rows columns source projection P outer germ
  · intro a z hz t ht
    by_cases hit : (L.chart a).symm z ∈ (e₀).symm '' sample
    · simp only [normalMeanOccupiedPrice, if_pos hit]
      exact (physicalGridNormalMean_rowPart_observed L o b i index R J v small fit w₀ hw off row
        positive guard₀ rows columns source projection P outer germ carry a z hz t ht).trans_eq
        (by dsimp only [fee,A]; ring)
    · rw [placedNormalMean_zero_off L P a z hz (fun mem ↦ hit (supp mem)) t,norm_zero,mul_zero]
      simp only [normalMeanOccupiedPrice,if_neg hit,zero_div,le_rfl]
  · exact fun a z hz ↦ normal_in_observer C (he i) smooth P supp germ (L.chart a) (he a) z hz
  intro z hz u w
  have image := C.strain (P:=P) (he i) smooth L.slope_ne hz (germ z hz) u w
  let q := R.stress.symm (symmetricSquareProduct X u w)
  have eq : dual₀ (T z) q = T z u w := by
    unfold q
    rw [integerFeedbackStressRead_product,symmetric z (R.inside hz) u w]
    ring
  have pay (s : S) : C.forcing z s = cut₀ z * dual₀ (T z) s := by
    change -(cut₀ z * -(dual₀ (T z) s)) = _
    ring
  change _ = C.forcing z q - C.forcing z (R.kernelPart z q) at image
  rw [image,pay,pay,eq,sub_sub_cancel]

/-- Exact allowance for an a priori loss f in the geometry book.
No term depending on the later grid is hidden in this exponent. -/
theorem zero_motion_gain {h ε β₀ f : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (pay : f ≤ 31*ε/32+9*β₀+1/40) :
    (h^(-f) * ((h^ε)^(-3:ℝ)*h^(-(ε/32)))) / Real.sqrt (h^ε) ≤
      h^(-(1/40:ℝ))*(h^(ε+2*β₀))^(-9/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
    ← Real.rpow_mul hp.le,← Real.rpow_neg hp.le]
  simp only [← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  linarith only [pay]

/-- Aggregate pricing at the fourth grade, using only the physical
germs paid at that grade. In particular no first-order mean receipt
for this new field at grade m+2(d+1) is needed. -/
theorem purchased_movement {count : ℕ} (means : Fin count → Field)
    (fees : Fin count → M → ℝ) (m : ℕ) (ε β₀ f C : ℝ)
    (width : L.exponent = ε+2*β₀) (nonneg : 0 ≤ ε) (bn : 0 ≤ β₀)
    (cp : 0 ≤ C) (pay : f ≤ 31*ε/32+9*β₀+1/40)
    (v : Pos) (floor : L.δ ≤ (v:ℝ)) (narrow : (v:ℝ) ≤ Real.sqrt (L.amplitude^ε))
    (amount : ∀ x, ∑ l,fees l x ≤ C * L.amplitude^(-f) * ((v:ℝ)/Real.sqrt (L.amplitude^ε)) *
      ((L.amplitude^ε)^(-3:ℝ)*L.amplitude^(-(ε/32))))
    (value : ∀ l x, ‖(means l).field x‖ ≤ fees l x)
    (velocity : ∀ l a z, z ∈ L.obs a → ∀ t ≤ m+2,
        (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1)
          ((means l).field ∘ ((L.chart a).symm : X → M)) z‖ ≤
          fees l ((L.chart a).symm z) / (v:ℝ)) :
    ∀ a z, z ∈ L.obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ ((L.chart a).symm : X → M))
        z m L.δ ≤ (((m+3:ℕ):ℝ)*C)*L.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ) := by
  intro a z hz
  let nu₀ : ℝ := v
  let x := (L.chart a).symm z
  let D₀ := (∑ l,fees l x) / nu₀
  let F := (finiteNormalMean Finset.univ means).field ∘ ((L.chart a).symm : X → M)
  have hp := L.positive
  have hd : 0 < L.δ := Real.rpow_pos_of_pos hp _
  have hw : 0 < nu₀ := v.property
  have hw' : nu₀ ≤ 1 := narrow.trans ((Real.sqrt_le_sqrt
    (Real.rpow_le_one hp.le L.small nonneg)).trans_eq Real.sqrt_one)
  have le : L.δ ≤ nu₀ := floor
  have pos : 0 ≤ ∑ l,fees l x := Finset.sum_nonneg fun l _ ↦ (norm_nonneg ((means l).field x)).trans (value l x)
  have dp : 0 ≤ D₀ := div_nonneg pos hw.le
  have initial : ‖F z‖ ≤ D₀ := by
    calc
      _ = ‖∑ l,(means l).field x‖ := by
        simp only [F,Function.comp_apply,finiteNormalMean,Finset.sum_apply,x]
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ l,fees l x := Finset.sum_le_sum fun l _ ↦ value l x
      _ ≤ D₀ := (le_div_iff₀ hw).mpr (mul_le_of_le_one_right pos hw')
  have bound (t : Fin (m+3)) :
      L.δ^t.val*‖iteratedFDeriv ℝ t.val (fderiv ℝ F) z‖ ≤ D₀ := by
    have lt := t.isLt
    rw [norm_iteratedFDeriv_fderiv]
    refine (finiteNormalMean_observed_jet L means a z hz t.val L.δ nu₀ hd.le le
      (fun l ↦ fees l x / nu₀) (fun l ↦ velocity l a z hz t.val (by omega))).trans_eq ?_
    unfold D₀
    rw [Finset.sum_div]
  have all : meanObservationPrice F z m L.δ ≤ ((m+3:ℕ):ℝ)*D₀ := by
    change max ‖F z‖ (∑ t : Fin (m+3), L.δ^t.val*‖iteratedFDeriv ℝ t.val (fderiv ℝ F) z‖) ≤ _
    refine max_le (initial.trans (le_mul_of_one_le_left dp ?_)) ?_
    · exact_mod_cast (by omega : 1 ≤ m+3)
    · refine (Finset.sum_le_sum fun t _ ↦ bound t).trans_eq ?_
      simp [nsmul_eq_mul]
  have rate := zero_motion_gain hp L.small pay
  rw [show L.amplitude^(ε+2*β₀) = L.δ from
    congrArg (fun e : ℝ ↦ L.amplitude^e) width.symm] at rate
  apply all.trans
  calc
    _ ≤ ((m+3:ℕ):ℝ)*(C * L.amplitude^(-f) * ((v:ℝ)/Real.sqrt (L.amplitude^ε)) *
      ((L.amplitude^ε)^(-3:ℝ)*L.amplitude^(-(ε/32))) / nu₀) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (amount x) hw.le) (Nat.cast_nonneg _)
    _ = (((m+3:ℕ):ℝ)*C)*((L.amplitude^(-f) *
      ((L.amplitude^ε)^(-3:ℝ)*L.amplitude^(-(ε/32)))) / Real.sqrt (L.amplitude^ε)) :=
        by
            dsimp only [nu₀]
            simp only [div_eq_mul_inv]
            rw [show ∀ a b c : ℝ, a * ((v:ℝ)*b) * c * (v:ℝ)⁻¹ = a*b*c by
              intro a b c
              rw [show a * ((v:ℝ)*b) * c * (v:ℝ)⁻¹ = a*b*c*((v:ℝ)*(v:ℝ)⁻¹) by ring,
                mul_inv_cancel₀ hw.ne',mul_one]]
            ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left rate (mul_nonneg (Nat.cast_nonneg _) cp)).trans_eq (by ring)

end Cell

/-- The movement column is chosen before any subsequently chosen frame,
cell origin, mask or failed state. A positive reserve may be arbitrarily
small. Only the uniform prefactor is used in choosing the amplitude cap. -/
theorem zero_motion_advance (bill target : ℕ → ℝ) (credit : ∀ r, 0 < target r) :
    ∃ old : ℕ → Pos, ∀ r : ℕ, ∀ h f C : ℝ, 0 < h → h ≤ 1 → h ≤ (old r:ℝ) →
      C ≤ bill r * h^(-f) → C ≤ target r * h^(-(f+blockExponent r/40)) := by
  obtain ⟨old,purchase⟩ := full_prestate_cap (fun r ↦ bill r / target r)
  refine ⟨old,?_⟩
  intro r h f C hp small cap cost
  have paid := purchase r h 0 (bill r / target r)
    (div_nonneg (blockExponent_pos r).le (by norm_num)) hp small cap le_rfl
  rw [mul_zero,sub_zero,div_mul_eq_mul_div,div_le_iff₀ (credit r),one_mul] at paid
  have target₀ : bill r ≤ target r * h^(-(blockExponent r/40)) := by
    rw [Real.rpow_neg hp.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr paid
  exact cost.trans ((mul_le_mul_of_nonneg_right target₀ (Real.rpow_nonneg hp.le _)).trans_eq
    (by rw [mul_assoc,← Real.rpow_add hp, show -(blockExponent r/40) + -f = -(f+blockExponent r/40) by ring]))

/-- A physical radius can be a preselected fraction of the finer
square-root scale.  This costs one power β, not β times the grade:
no jet is widened. The amplitude threshold precedes the actual cell. -/
theorem zero_positive_width (r : ℕ) (ρ : Pos) :
    ∃ old : Pos, ∀ h β₀ : ℝ, 0 < h → h ≤ 1 → h ≤ (old:ℝ) → 0 ≤ β₀ →
      let e := blockExponent r
      ∀ v : Pos, (ρ:ℝ)*Real.sqrt (h^(e+2*β₀)) ≤ v →
        h^(e+2*β₀) ≤ (v:ℝ) ∧
        ∀ K f fee : ℝ, 0 ≤ K → fee ≤ K*h^(-f) →
          fee ≤ K/(ρ:ℝ)*h^(-(f+β₀))*((v:ℝ)/Real.sqrt (h^e)) := by
  obtain ⟨old,price⟩ := full_prestate_cap (fun _ ↦ (ρ:ℝ)⁻¹)
  refine ⟨old r,?_⟩
  intro h β₀ hp small cap bn e v hv
  have ep : 0 < e := blockExponent_pos r
  have bp := price r h 0 (ρ:ℝ)⁻¹ (div_nonneg ep.le (by norm_num)) hp small cap le_rfl
  rw [mul_zero,sub_zero,inv_mul_le_iff₀ ρ.property,mul_one] at bp
  have wsmall : Real.sqrt (h^(e+2*β₀)) ≤ (ρ:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hp small
      (show e/40 ≤ (e+2*β₀)*(1/2:ℝ) by linarith)).trans bp
  constructor
  · have prod := mul_le_mul_of_nonneg_right wsmall (Real.sqrt_nonneg (h^(e+2*β₀)))
    rw [← sq,Real.sq_sqrt (Real.rpow_nonneg hp.le _)] at prod
    exact prod.trans hv
  intro K f fee kn bound
  have wp : 0 < Real.sqrt (h^e) := Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)
  have root : Real.sqrt (h^(e+2*β₀)) = Real.sqrt (h^e) * h^β₀ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp,show (e+2*β₀)*(1/2:ℝ) = e*(1/2:ℝ)+β₀ by ring]
  have below : (ρ:ℝ)*h^β₀ ≤ (v:ℝ)/Real.sqrt (h^e) := by
    rw [le_div_iff₀ wp,mul_assoc,mul_comm (h^β₀),← root]
    exact hv
  apply bound.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left below
    (mul_nonneg (div_nonneg kn ρ.property.le) (Real.rpow_nonneg hp.le _)))
  rw [mul_mul_mul_comm,div_mul_cancel₀ _ ρ.property.ne',← Real.rpow_add hp,
    show -(f+β₀)+β₀ = -f by ring]

section Family
variable (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {u : ℝ // 0 < u}) (box : Finset (Fin n → ℤ))
local notation "Ix" => ↥((Finset.univ : Finset «ι») ×ˢ box)
variable (enough : ∀ i z, z ∈ tsupport (L.atlas.part i) →
  gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box)
  {count : ℕ} (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
  (rank : Fin count → ℕ) (R : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope)
local notation "own" => (fun a : Fin count ↦ (slot a).val.1)
local notation "idx" => (fun a : Fin count ↦ (slot a).val.2)
local notation "cell" => (fun a ↦ physicalGridSourceBody L.atlas L.center L.scale o b (own a) (idx a))
local notation "mass" => (fun a ↦ physicalGridMask L.atlas L.center L.scale o b (own a) (idx a))
local notation "owner" => (fun a ↦ L.chart (own a))
local notation "sample" => (fun a ↦ (R a).support ∩ cell a)
local notation "body" => (fun a ↦ (owner a).symm '' sample a)
local notation "read₀" => (fun a ↦ integerFeedbackStressRead (R a).stress)

include enough in
/-- The grid count, not the size of the later chosen stencil, pays all
the fields meeting a point. Inactive cells are charged nothing. -/
theorem received_zero_occupied (fee : Fin count → ℝ) {A : ℝ} (nonneg : 0 ≤ A)
    (localCap : ∀ a, fee a ≤ A) (x : M) :
    (∑ a, normalMeanOccupiedPrice (body a) x (fee a)) ≤ ((Fintype.card «ι»*2^n:ℕ):ℝ)*A := by
  classical
  let part := physicalGridPartition L.atlas L.center L.scale o b box enough
  have carried (a) (hit : x ∈ body a) : slot a ∈ part.fintsupport x := by
    apply (part.mem_fintsupport_iff x _).mpr
    exact (physicalGridSourceBody_inverse_image L o b (own a) (idx a)).le
      (image_mono (show sample a ⊆ cell a from Set.inter_subset_right) hit)
  have fiber (c : Ix) : ∑ a ∈ Finset.univ.filter (fun a ↦ slot a = c), (1:ℝ) ≤ 1 := by
    have bound : (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b₀ hb
      exact slot.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast bound
  have raw := normalMean_sum_by_cells slot (part.fintsupport x) body x carried fee (fun _ ↦ 1)
    A 1 nonneg (fun _ ↦ zero_le_one) (fun a ↦ by simpa using localCap a) (fun c _ ↦ fiber c)
  rw [mul_one] at raw
  have num := (physicalGridPartition_spec L.atlas L.center L.scale o b box enough).2.2.1 x
  exact raw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast num) nonneg)

/-- The remaining observable error uses only the source restrictions
to the material kernels, with both observer vectors transported. -/
def zeroCellRemainder (T : SymmetricTensorSection (I:=IM) (M:=M))
    (a : Fin count) (d : OpenPartialHomeomorph M X) (u t z : X) : ℝ :=
  let y := (owner a) (d.symm z)
  let A := fderiv ℝ (((owner a) : M → X) ∘ (d.symm : X → M)) z
  let q := (R a).stress.symm (symmetricSquareProduct X (A u) (A t))
  mass a (d.symm z) * read₀ a (chartTensorField (owner a) T.val y) ((R a).kernelPart y q)

include enough in
theorem zero_cell_residual (T : SymmetricTensorSection (I:=IM) (M:=M))
    (covered : ∀ c : Ix,
      (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty → ∃ a, slot a = c)
    (buffered : ∀ a, cell a ⊆ (R a).domain)
    (means : Fin count → Field) (support : ∀ a, tsupport (means a).field ⊆ body a)
    (localRead : ∀ a y, y ∈ (R a).domain → ∀ u t : X,
      mass a ((owner a).symm y) * chartTensorField (owner a) T.val y u t -
        quarticPacketComponent (owner a) u t (linearStrain (I:=IM) L.slope L.G (means a).field) y =
      mass a ((owner a).symm y) * read₀ a (chartTensorField (owner a) T.val y)
        ((R a).kernelPart y ((R a).stress.symm (symmetricSquareProduct X u t))))
    (i : «ι») (u t z : X) (hz : z ∈ (L.chart i).target) :
    quarticPacketComponent (L.chart i) u t T.val z -
      quarticPacketComponent (L.chart i) u t
        (linearStrain (I:=IM) L.slope L.G (finiteNormalMean Finset.univ means).field) z =
      ∑ a, zeroCellRemainder L o b box slot rank R T a (L.chart i) u t z := by
  classical
  have he (a : «ι») : L.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
  have smooth : ContMDiff IM IY ∞ L.G := contMDiff_const_rescale _ L.smooth _
  let d := L.chart i
  let x := d.symm z
  have parts := physicalGrid_effective_mask_read L o b box enough slot covered (fun a ↦ (R a).domain) buffered
  have total : ∑ a,mass a x = 1 := by
    have h := parts.2.1 x
    simpa only [parts.1] using h
  have strain : quarticPacketComponent d u t
      (linearStrain (I:=IM) L.slope L.G (finiteNormalMean Finset.univ means).field) z =
      ∑ a, quarticPacketComponent d u t (linearStrain (I:=IM) L.slope L.G (means a).field) z :=
    (finite_normal_mean_strain Finset.univ means L.G L.slope).2 x
      (inverseChartTangent d z u) (inverseChartTangent d z t)
  rw [strain,← one_mul (quarticPacketComponent (L.chart i) u t T.val z),← total,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases hit : x ∈ tsupport (mass a)
  · have src : x ∈ (owner a).source :=
      (physicalGridMask_window L.atlas L.center L.scale o b (own a) (idx a) hit).1
    have hy : (owner a) x ∈ (R a).domain := buffered a ⟨x,hit,rfl⟩
    let move := fderiv ℝ (((owner a) : M → X) ∘ (d.symm : X → M)) z
    have bill := localRead a ((owner a) x) hy (move u) (move t)
    rw [(owner a).left_inv src] at bill
    rw [quarticPacketComponent_chart_transition (owner a) d (he _) (he _) T.val z u t hz src,
      quarticPacketComponent_chart_transition (owner a) d (he _) (he _) _
        z u t hz src]
    exact bill
  · have gone := image_eq_zero_of_notMem_tsupport hit
    have off : x ∉ tsupport (means a).field :=
      fun h ↦ hit ((physicalGridSourceBody_inverse_image L o b (own a) (idx a)).le
        (image_mono (show sample a ⊆ cell a from Set.inter_subset_right) (support a h)))
    have zero := quarticMetricPath_off_support L.G (means a).field x off
      (inverseChartTangent d z u) (inverseChartTangent d z t)
    rw [deriv_actual_metric_path L.G (means a).field smooth (means a).smooth] at zero
    have quiet : quarticPacketComponent d u t (linearStrain (I:=IM) L.slope L.G (means a).field) z = 0 := by
      change L.slope⁻¹ * metricCrossTerm (I:=IM) L.G (means a).field x
        (inverseChartTangent d z u) (inverseChartTangent d z t) = 0
      rw [zero,mul_zero]
    unfold zeroCellRemainder
    rw [quiet,gone,zero_mul,sub_zero]
    exact (zero_mul _).symm

local notation "Fc₁" => (fun a ↦ L.G ∘ ((owner a).symm : X → M))
local notation "cols₁" => (fun (a : Fin count) (l : Fin (rank a)) (x : X) ↦
  (R a).frame x (EuclideanSpace.single l 1))

include enough in
/-- Simultaneous realization at the actual grade. The only price
hypotheses involve the physical raw geometry already in the solve.
No receipt for the new displacement or any second problem enters. -/
theorem zero_grid_motion
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (m H : ℕ) (ε β₀ f C : ℝ)
    (width : L.exponent = ε+2*β₀) (nonneg : 0 ≤ ε) (bn : 0 ≤ β₀)
    (cp : 0 ≤ C) (pay : f ≤ 31*ε/32+9*β₀+1/40)
    (v : Pos) (floor : L.δ ≤ (v:ℝ)) (narrow : (v:ℝ) ≤ Real.sqrt (L.amplitude^ε))
    (grade : m+3 ≤ H)
    (covered : ∀ c : Ix,
      (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty → ∃ a, slot a = c)
    (buffered : ∀ a, cell a ⊆ (R a).support)
    (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ (b:ℝ))
    (carry : ∀ a, tsupport (L.atlas.part a) ⊆ L.window a)
    (upper lower frame B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (positive : ∀ a, 0 < lower a)
    (guards : ∀ a z, z ∈ sample a →
      normalRowEntryMap L.slope (Fc₁ a) (cols₁ a) z ∈ FirstJetClass.firstJets (upper a) (lower a)) :
    let g := (L.amplitude^ε)^(-3:ℝ)*L.amplitude^(-(ε/32))
    let fee := fun a ↦ (normalMeanChartPrice L (m+2):ℝ)*
      (normalMeanGeometryPrice n (m+2) (lower a) (∑ l,row a l) (frame a)*
      ((2:ℝ)^(m+3)*(carrierObservationCutoffPrice L.atlas (m+3):ℝ))*‖normalMeanStressReader (R a).stress‖)*
      (‖read₀ a‖+2^(m+3)*‖read₀ a‖*B a)
    (∀ a l, WeightedJetBound (m+3) v (sample a)
      (normalizedNormalShapeRow L.slope (Fc₁ a) (cols₁ a l)) (row a l)) →
    (∀ a, JetBudget (m+3) v (R a).domain (sample a) (R a).frame (frame a)) →
    (∀ a, WeightedJetBound (m+3) v (sample a)
      (fun z ↦ metricKernelProjection ((R a).metric z) ((R a).row z)) (B a)) →
    (∀ a, fee a ≤ C * L.amplitude^(-f)*((v:ℝ)/Real.sqrt (L.amplitude^ε))) →
    (∀ a z, z ∈ L.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
      ForcingJet H v O {z} (g⁻¹ • chartTensorField (L.chart a) T.val) 1) →
    (∀ d : OpenPartialHomeomorph M X, d ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (g⁻¹ • chartTensorField d T.val) d.target) →
    ∃ P : Field,
      (∀ a z, z ∈ L.obs a →
        meanObservationPrice (P.field ∘ ((L.chart a).symm : X → M)) z m L.δ ≤
          (((m+3:ℕ):ℝ)*(((Fintype.card «ι»*2^n:ℕ):ℝ)*C))*L.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ)) ∧
      (∀ a z, z ∈ (L.chart a).target →
        P.field ((L.chart a).symm z) ∈ (fderiv ℝ (L.G ∘ ((L.chart a).symm : X → M)) z).toLinearMap.rangeᗮ) ∧
      ∀ a u t z, z ∈ (L.chart a).target →
        quarticPacketComponent (L.chart a) u t T.val z -
          quarticPacketComponent (L.chart a) u t (linearStrain (I:=IM) L.slope L.G P.field) z =
          ∑ l, zeroCellRemainder L o b box slot rank R T l (L.chart a) u t z := by
  classical
  intro g fee rows columns projection localFee paid smooth
  have he (a : «ι») : L.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
  have gp : 0 < g := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos L.positive _) _)
    (Real.rpow_pos_of_pos L.positive _)
  have off a (z : X) (hz : z ∈ (R a).domain) (gone : z ∉ (R a).support) :
      mass a ((owner a).symm z) = 0 :=
    (physicalGridMask_native_germ_off L o b (own a) (idx a) ((R a).inside hz)
      (fun h ↦ gone (buffered a h))).eq_of_nhds
  have point a := received_zero_cell L o b (own a) (idx a) (R a) (J:=m+2) (v:=v)
    (chartTensorField (owner a) T.val) gp grade (smooth _ (he _)) (paid (own a))
    (fun z _ u t ↦ (T.property ((owner a).symm z)).eq
      (inverseChartTangent (owner a) z u) (inverseChartTangent (owner a) z t))
    small fit (carry _) (off a) (row a) (positive a) (guards a) (rows a) (columns a) (projection a)
  choose means support value velocity normal strain using point
  let occ := fun a x ↦ normalMeanOccupiedPrice (body a) x (fee a*g)
  have p a : (normalMeanChartPrice L (m+2):ℝ)*
      (normalMeanGeometryPrice n (m+2) (lower a) (∑ l,row a l) (frame a)*
      ((2:ℝ)^(m+3)*(carrierObservationCutoffPrice L.atlas (m+3):ℝ))*‖normalMeanStressReader (R a).stress‖)*
      (‖read₀ a‖*g+2^(m+3)*(‖read₀ a‖*g)*B a) = fee a*g := by
    dsimp only [fee]
    ring
  have total x : ∑ a,occ a x ≤
      (((Fintype.card «ι»*2^n:ℕ):ℝ)*C)*L.amplitude^(-f)*((v:ℝ)/Real.sqrt (L.amplitude^ε))*g := by
    exact (received_zero_occupied L o b box enough slot rank R (fun a ↦ fee a*g)
      (mul_nonneg (mul_nonneg (mul_nonneg cp (Real.rpow_nonneg L.positive.le (-f)))
          (div_nonneg v.property.le (Real.sqrt_nonneg _))) gp.le)
      (fun a ↦ mul_le_mul_of_nonneg_right (localFee a) gp.le) x).trans_eq (by ring)
  refine ⟨finiteNormalMean Finset.univ means,?_,?_,
    zero_cell_residual L o b box enough slot rank R T covered
      (fun a ↦ (buffered a).trans (R a).buffered) means support strain⟩
  · apply purchased_movement L means occ m ε β₀ f (((Fintype.card «ι»*2^n:ℕ):ℝ)*C) width
      nonneg bn (mul_nonneg (Nat.cast_nonneg _) cp) pay v floor narrow total
    · intro a x
      simp only [occ,← p a]
      exact value a x
    intro a i z hz t ht
    simp only [occ,← p a]
    exact velocity a i z hz t ht
  · intro a z hz
    change (∑ l,(means l).field) ((L.chart a).symm z) ∈ _
    rw [Finset.sum_apply]
    exact Submodule.sum_mem _ (fun l _ ↦ normal l a z hz)

end Family
/-- This is the actual grid of the third solve. Every active signed row
uses the same physical mask that its local normal displacement uses. -/
def returnMaskSpectrum (L : Site) (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (origins : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (stencil : ∀ i z, z ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (origins i) mesh z) ⊆ box)
    (first : L.uses V (L.forcing U U U 0)) (second : L.uses Z (L.forcing U V U 1)) :
    RegisteredGridSpectrum L U V Z 2 (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) where
  origin := fun c ↦ c.val.1
  palette := fun c ↦ fourierCellPrimaryPalette L U cover c.val.1
    (nativeGridPaletteWindow L origins mesh c.val.1 c.val.2)
  body := fun c ↦ physicalGridSourceBody L.atlas L.center L.scale origins mesh c.val.1 c.val.2
  partition := physicalGridPartition L.atlas L.center L.scale origins mesh box stencil
  support := by
    intro c y hy
    have buff := nativeGridPaletteWindow_spec L origins mesh c.val.1 c.val.2
    exact physicalGrid_source_spectrum L U V Z 2 cover
      (fun _ : Unit ↦ c.val.1) (fun _ ↦ nativeGridPaletteWindow L origins mesh c.val.1 c.val.2)
      (fun _ ↦ buff.1) (fun _ ↦ buff.2.1)
      (fun _ ↦ first) (fun _ ↦ second) () y (buff.2.2 hy)
  carries := by
    intro c x hx
    have inside : x ∈ tsupport (physicalGridMask L.atlas L.center L.scale origins mesh c.val.1 c.val.2) :=
      subset_tsupport _ hx
    exact ⟨L.atlas.subordinate _ (physicalGridMask_tsupport L.atlas L.center L.scale origins mesh _ _ inside),
      x,inside,rfl⟩

section ReturnFamily
variable {J F S₀ : Type*} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {q : ℕ} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
variable (j : S₀ ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
variable (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (cost : NativeGridSeedCosts)
local notation "kernelRates₀" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i))
local notation "pay₃" => (fun i : Fin 3 ↦ (kernelRates₀ i).buffered)
variable (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (o : «ι» → (E n)) (b : {u : ℝ // 0 < u}) (box : Finset (Fin n → ℤ))
local notation "L₃" => site.withMaterialPhases phase wave
local notation "w₃" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "P₃" => pricedGridParameters (κ := κ) (q := q) j β basis site.atlas w₃ r m kernelRates₀ cost
local notation "d₃" => nativeGridFeedbackDepth n r
local notation "K₃" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "c₃" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d₃ pay₃ K₃ (nativeGridCountRate «ι» n) P₃
local notation "I₃" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
variable (U : (MixedPhysicalWeight κ n M)) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "stage₃" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := I₃) (q := q)
  j β basis L₃ (pay₃ i) (c₃ i) (quarticFeedbackBase m d₃ i) d₃ U V Z i cover)
local notation "receipt₃" => MaterialGridReturn j β basis site phase wave r m kernelRates₀ cost box U cover
local notation "Ix" => ↥((Finset.univ : Finset «ι») ×ˢ box)
variable (enough : ∀ i z, z ∈ tsupport ((site.withMaterialPhases phase wave).atlas.part i) →
  gridCardinalStencil (nativeChart ((site.withMaterialPhases phase wave).chart i) (o i) b z) ⊆ box)
  {count : ℕ} (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
  (rank : Fin count → ℕ) (R : ∀ a, NormalMeanChart S (rank a) (site.withMaterialPhases phase wave).G ((site.withMaterialPhases phase wave).chart (slot a).val.1) (site.withMaterialPhases phase wave).slope)
local notation "own" => (fun a : Fin count ↦ (slot a).val.1)
local notation "idx" => (fun a : Fin count ↦ (slot a).val.2)
local notation "cell" => (fun a ↦ physicalGridSourceBody (L₃).atlas (L₃).center (L₃).scale o b (own a) (idx a))
local notation "mass" => (fun a ↦ physicalGridMask (L₃).atlas (L₃).center (L₃).scale o b (own a) (idx a))
local notation "owner" => (fun a ↦ (L₃).chart (own a))
local notation "sample" => (fun a ↦ (R a).support ∩ cell a)
local notation "body" => (fun a ↦ (owner a).symm '' sample a)
local notation "read₀" => (fun a ↦ integerFeedbackStressRead (R a).stress)
local notation "Fc₁" => (fun a ↦ (L₃).G ∘ ((owner a).symm : X → M))
local notation "cols₁" => (fun (a : Fin count) (l : Fin (rank a)) (x : X) ↦
  (R a).frame x (EuclideanSpace.single l 1))

include enough in
/-- A single choice of the physical zero field gives the paid
movement before any residual estimate. For this same field and
the actual read spectrum, only the displayed signed kernel sum
still needs a smallness proof. No observer frame is assumed. -/
theorem projected_grid_mean
    (s : stage₃ 0 U U) (t : stage₃ 1 (s.output j β basis) U)
    (hs : receipt₃ s) (ht : receipt₃ t)
    (width : site.exponent = blockExponent r+2*(P₃).β)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β basis inverse kernel cost site.atlas w₃ r m)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((P₃).β+(P₃).η))
    (primary : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(P₃).β) →
      ∀ a z, z ∈ (L₃).obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d₃ pay₃ K₃ (nativeGridCountRate «ι» n)
      (L₃).observedVelocityWindow U a (quarticFeedbackSourceOrder m d₃ 2) w (book.2 0) ((P₃).β+(P₃).η) 0 z)
    (f C : ℝ) (cp : 0 ≤ C) (pay : f ≤ 31*blockExponent r/32+9*(P₃).β+1/40)
    (reserve : ((m+3:ℕ):ℝ)*(((Fintype.card «ι»*2^n:ℕ):ℝ)*C) ≤ (cost.meanMovement 2:ℝ))
    (v : Pos) (floor : site.δ ≤ (v:ℝ)) (narrow : (v:ℝ) ≤ Real.sqrt (site.amplitude^(blockExponent r)))
    (covered : ∀ c : Ix,
      (physicalGridSourceBody (L₃).atlas (L₃).center (L₃).scale o b c.val.1 c.val.2).Nonempty → ∃ a, slot a = c)
    (buffered : ∀ a, cell a ⊆ (R a).support)
    (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ (b:ℝ))
    (carry : ∀ a, tsupport ((L₃).atlas.part a) ⊆ (L₃).window a)
    (upper lower frame B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (positive : ∀ a, 0 < lower a)
    (guards : ∀ a z, z ∈ sample a →
      normalRowEntryMap (L₃).slope (Fc₁ a) (cols₁ a) z ∈ FirstJetClass.firstJets (upper a) (lower a)) :
    let V := s.output j β basis
    let Z := t.output j β basis
    let G := returnMaskSpectrum L₃ U V Z cover o b box enough (s.uses_source j β basis) (t.uses_source j β basis)
    ∀ (data : QuarticComponentData n «ι» G.count), (∀ a, G.reads data a) →
    let T := mixedFourthZeroTensor L₃ U V Z
    let H := quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) 2
    let g := ((L₃).amplitude^(blockExponent r))^(-3:ℝ)*(L₃).amplitude^(-((blockExponent r)/32))
    let fee := fun a ↦ (normalMeanChartPrice L₃ (m+2):ℝ)*
      (normalMeanGeometryPrice n (m+2) (lower a) (∑ l,row a l) (frame a)*
      ((2:ℝ)^(m+3)*(carrierObservationCutoffPrice (L₃).atlas (m+3):ℝ))*‖normalMeanStressReader (R a).stress‖)*
      (‖read₀ a‖+2^(m+3)*‖read₀ a‖*B a)
    (∀ a l, WeightedJetBound (m+3) v (sample a)
      (normalizedNormalShapeRow (L₃).slope (Fc₁ a) (cols₁ a l)) (row a l)) →
    (∀ a, JetBudget (m+3) v (R a).domain (sample a) (R a).frame (frame a)) →
    (∀ a, WeightedJetBound (m+3) v (sample a)
      (fun z ↦ metricKernelProjection ((R a).metric z) ((R a).row z)) (B a)) →
    (∀ a, fee a ≤ C * (L₃).amplitude^(-f)*((v:ℝ)/Real.sqrt (site.amplitude^(blockExponent r)))) →
    let pricedData := { data with
      meanValue := fun _ _ ↦ (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
      meanError := fun _ _ _ ↦ (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) }
    ∃ P : Field,
      (∀ a z, z ∈ site.obs a →
        meanObservationPrice (P.field ∘ ((site.chart a).symm : X → M))
          z m site.δ ≤ pricedData.meanValue a z) ∧
      (∀ a u t z, z ∈ ((L₃).chart a).target →
        quarticPacketComponent ((L₃).chart a) u t T.val z -
          quarticPacketComponent ((L₃).chart a) u t (linearStrain (I:=IM) (L₃).slope (L₃).G P.field) z =
          ∑ l, zeroCellRemainder L₃ o b box slot rank R T l ((L₃).chart a) u t z) ∧
      ((∀ i z, z ∈ (L₃).obs i → ∀ k ≤ m, ∀ u t : X,
        Nonempty (QuarticComponentJet (fun y ↦
          ∑ a, zeroCellRemainder L₃ o b box slot rank R T a ((L₃).chart i) u t y) z k (L₃).δ
          (pricedData.meanError i z k*(‖u‖*‖t‖)))) →
       pricedData.MeanReady site.chart site.obs (mixedLowerForcing site.demand U.weight V.weight Z.weight 2)
          site.reference site.σ site.δ m P) := by
  intro V Z G data read T H g fee rows columns projection localFee pricedData
  have grade : m+3 ≤ H := by
    unfold H
    rw [(quarticFeedbackSourceOrder_values m (nativeGridFeedbackDepth n r)).2.2]
    omega
  have grid := commonMaterialGridCap_spec (κ:=κ) (q:=q) j β basis inverse kernel cost site.atlas w₃ r m
  have small₀ := cap.trans grid.2.2.2
  have paid : ∀ a z, z ∈ (L₃).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L₃).chart a).target ∧
      ForcingJet H v O {z} (g⁻¹ • chartTensorField ((L₃).chart a) T.val) 1 := by
    intro a z hz
    obtain ⟨O,opened,through,hit,purchase⟩ := MaterialGridReturn.normalized_fourth_tensor_at_coarse_width
      j β basis site phase wave r m kernelRates₀ cost box U cover s t hs ht width small₀ many loss primary a z hz
    have unit := purchase.increase (commonMaterialGridCap_fourth_price
      (κ:=κ) (q:=q) j β basis inverse kernel cost site.atlas w₃ r m site.positive cap)
    refine ⟨O,opened,through,hit,unit.smooth,unit.budget.1,zero_le_one,?_⟩
    intro i hi p hp
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le narrow i)
      (norm_nonneg _)).trans (unit.budget.2.2 i hi p hp)
  have smooth := MaterialGridReturn.normalized_fourth_tensor_regular
    j β basis site phase wave r m kernelRates₀ cost box U cover s t hs ht width small₀ many loss primary
  obtain ⟨P,price,_,image⟩ := zero_grid_motion L₃ o b box enough slot rank R T m H
    (blockExponent r) (P₃).β f C width (blockExponent_pos r).le (P₃).beta_pos.le cp pay
    v floor narrow grade covered buffered small fit carry upper lower frame B row positive guards
    rows columns projection localFee paid smooth
  let stage := site.withMaterialPhases phase wave
  have paidMotion a z (hz : z ∈ site.obs a) :
      meanObservationPrice (P.field ∘ ((site.chart a).symm : X → M))
        z m site.δ ≤ pricedData.meanValue a z := by
    exact (price a z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right reserve (Real.rpow_nonneg site.positive.le _))
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  refine ⟨P,paidMotion,image,?_⟩
  intro tests
  let H₄ := mixedLowerForcing site.demand U.weight V.weight Z.weight 2
  refine QuarticComponentData.MeanReady.of_normalized_reference pricedData site.chart site.obs H₄
    site.scale site.reference site.smooth site.slope site.δ m P ?_
  intro i z hz
  let e := site.chart i
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ hz
  have native := nativePacketBound_meanObservation P e z target m site.δ
    (Real.rpow_nonneg site.positive.le _)
  refine ⟨⟨native.1.trans (paidMotion i z hz),
      fun k hk ↦ (native.2 k hk).trans (paidMotion i z hz)⟩,?_⟩
  intro k hk u t
  obtain ⟨jet⟩ := tests i z hz k hk u t
  let O := jet.window ∩ e.target
  have opened : IsOpen O := jet.isOpen.inter e.open_target
  have here : z ∈ O := ⟨jet.mem,target⟩
  let strain := quarticPacketComponent e u t (linearStrain (I:=IM) stage.slope stage.G P.field)
  let residual := fun y ↦ quarticPacketComponent e u t H₄ y - strain y -
    ∑ a, (data.carrier i a y * data.principal i a u t y).re
  have eq : EqOn residual (fun y ↦
      ∑ a, zeroCellRemainder stage o b box slot rank R T a e u t y) O := by
    intro y hy
    let Q := mixedChartSelection stage.demand U V Z stage.phase stage.wavelength 2
    have observed : quarticPacketComponent e u t H₄ y = Q.observed i e y u t :=
      Q.observed_eq i e y u t
    have zeroSource : quarticPacketComponent e u t H₄ y -
        (∑ a, (data.carrier i a y * data.principal i a u t y).re) =
          quarticPacketComponent e u t T.val y := by
      rw [observed]
      exact (RegisteredGridSpectrum.principal_sum site phase wave G data read i y u t hy.2).trans
        (mixed_fourth_zero_tensor_mean site phase wave U V Z i y u t hy.2).symm
    unfold residual
    rw [sub_right_comm,zeroSource]
    exact image i u t y hy.2
  refine ⟨⟨O,opened,here,?_,?_⟩⟩
  · exact (jet.reg.mono (show O ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
      (fun _ hy ↦ eq hy) here
  · change site.δ^k * ‖iteratedFDerivWithin ℝ k residual O z‖ ≤ _
    rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k here]
    exact jet.restrict_bound opened here

end ReturnFamily
#print axioms received_zero_cell
#print axioms zero_motion_advance
#print axioms projected_grid_mean
end CriticalEmbedding.Convergence.FourthPolarization
