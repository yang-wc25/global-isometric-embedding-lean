import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Coefficients.NativeMaterialPackingBounds
import CriticalEmbedding.Convergence.Smoothing.FrozenAffineFramePrice

/-! Material tensor pullback estimates using centered transitions on the measured support. -/

noncomputable section
open CriticalEmbedding.Installation.NativeAccelerationJets
open Set Function Filter CriticalEmbedding.Installation CriticalEmbedding.Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section QuantitativeMaterialTensorPullback

open CriticalEmbedding.Convergence.Smoothing

/-- The coordinate change is recentered at the actual observed point and
divided by the same material width on both sides. Its value at zero
therefore carries no chart-origin cost. -/
def centeredMaterialTransition {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0 < s}) (z:X₀) : Y₀ :=
  (scale:ℝ)⁻¹ • (transition (x+(scale:ℝ) • z)-transition x)

theorem centeredMaterialTransition_zero {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0 < s}) :
    centeredMaterialTransition transition x scale 0=0 := by
  simp [centeredMaterialTransition]

theorem centeredMaterialTransition_rescale {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0 < s}) (z:X₀) :
    transition x+(scale:ℝ) • centeredMaterialTransition transition x scale z=
      transition (x+(scale:ℝ) • z) := by
  rw [centeredMaterialTransition,smul_smul,mul_inv_cancel₀ scale.property.ne',one_smul]
  abel

/-- Positive jets of the centered transition retain the already bought
power bound. The missing order-zero bound on the original chart
transition is not used. -/
theorem centeredMaterialTransition_positive_jets {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0 < s}) (small:(scale:ℝ)≤1)
    (J:ℕ) (A:ℝ) (regular:ContDiffAt ℝ ∞ transition x)
    (price:∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    ∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k (centeredMaterialTransition transition x scale) 0‖≤A^k := by
  intro k positive bounded
  have smooth:ContDiffAt ℝ k transition x:=regular.of_le (by simp)
  have difference:iteratedFDeriv ℝ k (fun y=>transition y-transition x) x=
      iteratedFDeriv ℝ k transition x := by
    change iteratedFDeriv ℝ k (transition-fun _=>transition x) x=_
    rw [iteratedFDeriv_sub_apply smooth contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : k≠0),Pi.zero_apply,sub_zero]
  have width:(scale:ℝ)^k*(scale:ℝ)⁻¹≤1 := by
    obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    calc
      (scale:ℝ)^(l+1)*(scale:ℝ)⁻¹=(scale:ℝ)^l := by
        rw [pow_succ,mul_assoc,mul_inv_cancel₀ scale.property.ne',mul_one]
      _≤1:=pow_le_one₀ scale.property.le small
  calc
    ‖iteratedFDeriv ℝ k (centeredMaterialTransition transition x scale) 0‖=
        (scale:ℝ)^k*((scale:ℝ)⁻¹*‖iteratedFDeriv ℝ k transition x‖) := by
      change ‖iteratedFDeriv ℝ k
        (fun z=>(fun y=>(scale:ℝ)⁻¹ • (transition y-transition x)) (x+(scale:ℝ) • z)) 0‖=_
      rw [norm_material_dilated_jet (fun y => (scale:ℝ)⁻¹ • (transition y-transition x)) x scale k,
        iteratedFDeriv_const_smul_apply' (smooth.sub contDiffAt_const),
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr scale.property),difference]
    _=((scale:ℝ)^k*(scale:ℝ)⁻¹)*‖iteratedFDeriv ℝ k transition x‖:=by ring
    _≤1*‖iteratedFDeriv ℝ k transition x‖:=
      mul_le_mul_of_nonneg_right width (norm_nonneg _)
    _≤A^k:=by simpa only [one_mul] using price k positive bounded

/-- Composition with a genuine coordinate transition preserves a weighted
jet budget up to J! A^J. Only positive transition derivatives are paid.
The source coefficient may have an arbitrary value at the chart origin. -/
theorem weighted_jet_coordinate_composition_at {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Z₀) {Ω:Set X₀} {U:Set Y₀}
    (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (x:X₀) (inDomain:x∈Ω) (inTarget:transition x∈U)
    (scale:{s:ℝ // 0 < s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ}
    (one:1≤A) (price:WeightedJetBound J scale {transition x} field S)
    (transitionPrice:∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale {x} (field ∘ transition) (((J.factorial:ℝ)*A^J)*S) := by
  let left:=fun z:X₀=>x+(scale:ℝ) • z
  let right:=fun z:Y₀=>transition x+(scale:ℝ) • z
  let native:=centeredMaterialTransition transition x scale
  let V:=Ω∩transition ⁻¹' U
  have openV:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact Filter.inter_mem (openΩ.mem_nhds hy.1)
      (((smoothTransition.continuousOn y hy.1).continuousAt
        (openΩ.mem_nhds hy.1)).eventually (openU.mem_nhds hy.2))
  have leftSmooth:ContDiff ℝ ∞ left:=contDiff_const.add (contDiff_id.const_smul _)
  have rightSmooth:ContDiff ℝ ∞ right:=contDiff_const.add (contDiff_id.const_smul _)
  have sourceOpen:IsOpen (left ⁻¹' V):=openV.preimage leftSmooth.continuous
  have targetOpen:IsOpen (right ⁻¹' U):=openU.preimage rightSmooth.continuous
  have sourceZero:(0:X₀)∈left ⁻¹' V:=by
    change left 0∈V
    simpa only [left,smul_zero,add_zero] using (show x∈V from ⟨inDomain,inTarget⟩)
  have nativeZero:native 0=0:=centeredMaterialTransition_zero transition x scale
  have rightNative:∀ z,right (native z)=transition (left z):=
    centeredMaterialTransition_rescale transition x scale
  have targetZero:(0:Y₀)∈right ⁻¹' U:=by simpa [right] using inTarget
  have sourceInside:left ⁻¹' V⊆left ⁻¹' Ω:=fun _ h=>h.1
  have transitionScaled:ContDiffOn ℝ ∞ (transition ∘ left) (left ⁻¹' V):=
    (smoothTransition.comp leftSmooth.contDiffOn (fun _ h=>h)).mono sourceInside
  have nativeSmooth:ContDiffOn ℝ ∞ native (left ⁻¹' V):=
    (transitionScaled.sub contDiffOn_const).const_smul _
  have fieldScaled:ContDiffOn ℝ ∞ (field ∘ right) (right ⁻¹' U):=
    smoothField.comp rightSmooth.contDiffOn (fun _ h=>h)
  have maps:MapsTo native (left ⁻¹' V) (right ⁻¹' U):=by
    intro z hz
    change right (native z)∈U
    rw [rightNative]
    exact hz.2
  have positiveJets:=centeredMaterialTransition_positive_jets transition x scale small J A
    (smoothTransition.contDiffAt (openΩ.mem_nhds inDomain)) transitionPrice
  have equality:((field ∘ right) ∘ native)=fun z=>field (transition (left z)):=by
    funext z
    simp only [comp_apply,rightNative]
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans one) _)) price.1,?_⟩
  intro k hk y hy
  have yx:y=x:=mem_singleton_iff.mp hy
  subst y
  have outer (l:ℕ) (hl:l≤k) :
      ‖iteratedFDerivWithin ℝ l (field ∘ right) (right ⁻¹' U) (native 0)‖≤S := by
    rw [nativeZero,iteratedFDerivWithin_of_isOpen l targetOpen targetZero]
    change ‖iteratedFDeriv ℝ l (fun z=>field (transition x+(scale:ℝ) • z)) 0‖≤S
    rw [norm_material_dilated_jet]
    exact price.2 l (hl.trans hk) (transition x) (mem_singleton _)
  have inner (l:ℕ) (positive:1≤l) (hl:l≤k) :
      ‖iteratedFDerivWithin ℝ l native (left ⁻¹' V) 0‖≤A^l := by
    rw [iteratedFDerivWithin_of_isOpen l sourceOpen sourceZero]
    exact positiveJets l positive (hl.trans hk)
  have paid:=norm_iteratedFDerivWithin_comp_le fieldScaled nativeSmooth
    (by simp : (k:ℕ∞ω)≤∞) targetOpen.uniqueDiffOn sourceOpen.uniqueDiffOn
    maps sourceZero outer inner
  rw [iteratedFDerivWithin_of_isOpen k sourceOpen sourceZero,equality] at paid
  change ‖iteratedFDeriv ℝ k
    (fun z:X₀=>(field ∘ transition) (x+(scale:ℝ) • z)) 0‖≤(k.factorial:ℝ)*S*A^k at paid
  rw [norm_material_dilated_jet] at paid
  have original:(scale:ℝ)^k*‖iteratedFDeriv ℝ k (field ∘ transition) x‖≤
      (k.factorial:ℝ)*S*A^k:=paid
  have factorial:(k.factorial:ℝ)≤(J.factorial:ℝ):=by exact_mod_cast Nat.factorial_le hk
  calc
    (scale:ℝ)^k*‖iteratedFDeriv ℝ k (field ∘ transition) x‖≤(k.factorial:ℝ)*S*A^k:=original
    _≤(J.factorial:ℝ)*S*A^J:=
      mul_le_mul (mul_le_mul_of_nonneg_right factorial price.1) (pow_le_pow_right₀ one hk)
        (pow_nonneg (zero_le_one.trans one) _) (mul_nonneg (Nat.cast_nonneg _) price.1)
    _=((J.factorial:ℝ)*A^J)*S:=by ring

/-- The bilinear composition law on continuous linear maps has operator
norm at most one. Each use therefore costs only the product-rule factor. -/
theorem weighted_jet_clm_composition {W₀ X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (operator:W₀→Y₀→L[ℝ]Z₀) (input:W₀→X₀→L[ℝ]Y₀) {Ω B:Set W₀}
    (opened:IsOpen Ω) (smoothOperator:ContDiffOn ℝ ∞ operator Ω)
    (smoothInput:ContDiffOn ℝ ∞ input Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {R S:ℝ}
    (operatorPrice:WeightedJetBound J scale B operator R)
    (inputPrice:WeightedJetBound J scale B input S) :
    WeightedJetBound J scale B (fun x=>(operator x).comp (input x)) (2^J*R*S) := by
  have first:JetBudget J scale Ω B operator R:=
    ⟨smoothOperator.of_le (by simp),operatorPrice.1,operatorPrice.2⟩
  have second:JetBudget J scale Ω B input S:=
    ⟨smoothInput.of_le (by simp),inputPrice.1,inputPrice.2⟩
  have paid:=JetBudget.bilinear opened inside (ContinuousLinearMap.compL ℝ X₀ Y₀ Z₀)
    (ContinuousLinearMap.norm_compL_le ℝ X₀ Y₀ Z₀) first second
  exact ⟨paid.2.1,paid.2.2⟩

private theorem weighted_jet_isometry {W X Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (field : W → X) {Ω B : Set W}
    (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ field Ω) (inside : B ⊆ Ω)
    (scale : {s : ℝ // 0 < s}) (J : ℕ) {S : ℝ} (price : WeightedJetBound J scale B field S) :
    ContDiffOn ℝ ∞ (fun x => e (field x)) Ω ∧
      WeightedJetBound J scale B (fun x => e (field x)) S := by
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap
  have bounded : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro x
    change ‖e x‖ ≤ 1 * ‖x‖
    simp
  refine ⟨e.contDiff.comp_contDiffOn smooth,?_⟩
  simpa only [one_mul] using! weighted_jet_linear_image T field opened smooth inside scale J bounded price

/-- Swapping the two slots is a linear isometry, also in a zero-dimensional
space, so it does not change any weighted derivative price. -/
private theorem paid_bilinear_flip {W₀ X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (field:W₀→X₀→L[ℝ]Y₀→L[ℝ]Z₀) {Ω B:Set W₀}
    (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ field Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {S:ℝ} (price:WeightedJetBound J scale B field S) :
    ContDiffOn ℝ ∞ (fun x => (field x).flip) Ω ∧
    WeightedJetBound J scale B (fun x=>(field x).flip) S := by
  let e : (X₀ →L[ℝ] Y₀ →L[ℝ] Z₀) ≃ₗᵢ[ℝ] (Y₀ →L[ℝ] X₀ →L[ℝ] Z₀) :=
    ContinuousLinearMap.flipₗᵢ ℝ X₀ Y₀ Z₀
  have same : (fun x => (field x).flip) = (fun x => e (field x)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [same]
  exact weighted_jet_isometry (X := X₀ →L[ℝ] Y₀ →L[ℝ] Z₀) (Y := Y₀ →L[ℝ] X₀ →L[ℝ] Z₀)
    e field opened smooth inside scale J price

theorem weighted_jet_bilinear_flip {W₀ X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (field:W₀→X₀→L[ℝ]Y₀→L[ℝ]Z₀) {Ω B:Set W₀}
    (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ field Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {S:ℝ} (price:WeightedJetBound J scale B field S) :
    WeightedJetBound J scale B (fun x=>(field x).flip) S := by
  exact (paid_bilinear_flip field opened smooth inside scale J price).2

/-- Both moving tangent slots are charged. This is the full tensor
pullback, including derivatives falling on either Jacobian. -/
theorem weighted_jet_bilinear_pullback {W₀ X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (field:W₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    (left right:W₀→X₀→L[ℝ]Y₀) {Ω B:Set W₀}
    (opened:IsOpen Ω) (smoothField:ContDiffOn ℝ ∞ field Ω)
    (smoothLeft:ContDiffOn ℝ ∞ left Ω) (smoothRight:ContDiffOn ℝ ∞ right Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {S L R:ℝ}
    (fieldPrice:WeightedJetBound J scale B field S)
    (leftPrice:WeightedJetBound J scale B left L)
    (rightPrice:WeightedJetBound J scale B right R) :
    WeightedJetBound J scale B
      (fun x=>(field x).bilinearComp (left x) (right x)) (2^J*(2^J*S*L)*R) := by
  let first:=fun x=>(field x).comp (left x)
  have firstSmooth:ContDiffOn ℝ ∞ first Ω:=smoothField.clm_comp smoothLeft
  have firstPrice:=weighted_jet_clm_composition field left opened smoothField smoothLeft
    inside scale J fieldPrice leftPrice
  let swapped:=fun x=>(first x).flip
  have flipJet := paid_bilinear_flip first opened firstSmooth inside scale J firstPrice
  have swappedSmooth:ContDiffOn ℝ ∞ swapped Ω:=flipJet.1
  have swappedPrice:=flipJet.2
  let second:=fun x=>(swapped x).comp (right x)
  have secondSmooth:ContDiffOn ℝ ∞ second Ω:=swappedSmooth.clm_comp smoothRight
  have secondPrice:=weighted_jet_clm_composition swapped right opened swappedSmooth smoothRight
    inside scale J swappedPrice rightPrice
  exact weighted_jet_bilinear_flip second opened secondSmooth inside scale J secondPrice

/-- The derivative field of the transition uses one extra positive jet.
The observation width is not inverted. -/
theorem weighted_jet_transition_differential_at {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0 < s}) (small:(scale:ℝ)≤1)
    (J:ℕ) {A:ℝ} (one:1≤A)
    (price:∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale {x} (fderiv ℝ transition) (A^(J+1)) := by
  refine ⟨pow_nonneg (zero_le_one.trans one) _,?_⟩
  intro k hk y hy
  have yx:y=x:=mem_singleton_iff.mp hy
  subst y
  rw [norm_iteratedFDeriv_fderiv]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ scale.property.le small)).trans
    (price (k+1) (by omega) (by omega))).trans (pow_le_pow_right₀ one (by omega))

/-- A scalar constant chosen solely from the derivative order and the
original chart-transition budget. It is independent of material
width, chart origins, coefficient tensors and selected patch counts. -/
def materialTensorPullbackPrice (J:ℕ) (A:ℝ) : ℝ :=
  2^J*(2^J*((J.factorial:ℝ)*A^J)*A^(J+1))*A^(J+1)

theorem materialTensorPullbackPrice_pos (J:ℕ) {A:ℝ} (one:1≤A) :
    0<materialTensorPullbackPrice J A := by
  have positive:0<A:=lt_of_lt_of_le zero_lt_one one
  dsimp only [materialTensorPullbackPrice]
  positivity

/-- All weighted jets of the actual two-slot coordinate pullback at a
point are bounded by the previously fixed price. -/
theorem material_tensor_pullback_point_price {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    {Ω:Set X₀} {U:Set Y₀} (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (x:X₀) (inDomain:x∈Ω) (inTarget:transition x∈U)
    (scale:{s:ℝ // 0 < s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ} (one:1≤A)
    (price:WeightedJetBound J scale {transition x} field S)
    (transitionPrice:∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale {x}
      (fun y=>(field (transition y)).bilinearComp (fderiv ℝ transition y) (fderiv ℝ transition y))
      (materialTensorPullbackPrice J A*S) := by
  let V:=Ω∩transition ⁻¹' U
  have openV:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact Filter.inter_mem (openΩ.mem_nhds hy.1)
      (((smoothTransition.continuousOn y hy.1).continuousAt
        (openΩ.mem_nhds hy.1)).eventually (openU.mem_nhds hy.2))
  have sub:V⊆Ω:=fun _ h=>h.1
  have inside:({x}:Set X₀)⊆V:=by
    intro y hy
    have yx:y=x:=mem_singleton_iff.mp hy
    subst y
    exact ⟨inDomain,inTarget⟩
  have compSmooth:ContDiffOn ℝ ∞ (field ∘ transition) V:=
    smoothField.comp (smoothTransition.mono sub) (fun _ h=>h.2)
  have derivativeSmooth:ContDiffOn ℝ ∞ (fderiv ℝ transition) V:=
    (smoothTransition.fderiv_of_isOpen openΩ (m:=∞) (by simp)).mono sub
  have compPrice:=weighted_jet_coordinate_composition_at transition field openΩ openU
    smoothTransition smoothField x inDomain inTarget scale small J one price
    (fun k positive bounded=>transitionPrice k positive (bounded.trans (Nat.le_succ J)))
  have derivativePrice:=weighted_jet_transition_differential_at transition x scale small J one transitionPrice
  have paid:=weighted_jet_bilinear_pullback (field ∘ transition)
    (fderiv ℝ transition) (fderiv ℝ transition) openV compSmooth derivativeSmooth derivativeSmooth
    inside scale J compPrice derivativePrice derivativePrice
  have fee:2^J*(2^J*(((J.factorial:ℝ)*A^J)*S)*A^(J+1))*A^(J+1)=
      materialTensorPullbackPrice J A*S:=by
    dsimp only [materialTensorPullbackPrice]
    ring
  rwa [fee] at paid

/-- The pointwise pullback estimate on a full observation set. Source
jets are required only at its actual image in the owning chart. -/
theorem material_tensor_pullback_price {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    {Ω B:Set X₀} {U:Set Y₀} (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (inside:B⊆Ω) (maps:MapsTo transition B U)
    (scale:{s:ℝ // 0 < s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ} (one:1≤A)
    (price:WeightedJetBound J scale (transition '' B) field S)
    (transitionPrice:∀ x∈B,∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale B
      (fun y=>(field (transition y)).bilinearComp (fderiv ℝ transition y) (fderiv ℝ transition y))
      (materialTensorPullbackPrice J A*S) := by
  refine ⟨mul_nonneg (materialTensorPullbackPrice_pos J one).le price.1,?_⟩
  intro k hk x hx
  have atPoint:WeightedJetBound J scale {transition x} field S:=by
    refine ⟨price.1,?_⟩
    intro l hl y hy
    have yx:y=transition x:=mem_singleton_iff.mp hy
    subst y
    exact price.2 l hl (transition x) ⟨x,hx,rfl⟩
  exact (material_tensor_pullback_point_price transition field openΩ openU
    smoothTransition smoothField x (inside hx) (maps hx) scale small J one atPoint
    (transitionPrice x hx)).2 k hk x (mem_singleton _)

/-- A genuine neighborhood identity transfers every derivative price;
agreement at the observed point alone is not used for higher jets. -/
theorem weighted_jet_of_germs {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field actual:X₀→Y₀) (B:Set X₀) (scale:{s:ℝ // 0 < s}) (J:ℕ) {S:ℝ}
    (price:WeightedJetBound J scale B field S)
    (same:∀ x∈B,actual=ᶠ[𝓝 x]field) :
    WeightedJetBound J scale B actual S := by
  refine ⟨price.1,?_⟩
  intro k hk x hx
  rw [((same x hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact price.2 k hk x hx

/-- The actual observed tensor can be identified on its chart overlap.
Its price is obtained from that same local pullback, with no replacement
of the tensor by a second selected coefficient. -/
theorem material_tensor_pullback_germ_price {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    (actual:X₀→X₀→L[ℝ]X₀→L[ℝ]Z₀)
    {Ω:Set X₀} {U:Set Y₀} (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (x:X₀) (inDomain:x∈Ω) (inTarget:transition x∈U)
    (scale:{s:ℝ // 0 < s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ} (one:1≤A)
    (price:WeightedJetBound J scale {transition x} field S)
    (transitionPrice:∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k)
    (same:actual=ᶠ[𝓝 x]
      (fun y=>(field (transition y)).bilinearComp (fderiv ℝ transition y) (fderiv ℝ transition y))) :
    WeightedJetBound J scale {x} actual (materialTensorPullbackPrice J A*S) := by
  have pulled:=material_tensor_pullback_point_price transition field openΩ openU
    smoothTransition smoothField x inDomain inTarget scale small J one price transitionPrice
  apply weighted_jet_of_germs _ actual {x} scale J pulled
  intro y hy
  have yx:y=x:=mem_singleton_iff.mp hy
  subst y
  exact same

/-- Prices only have to be proved on the actual closed support. Every
derivative vanishes elsewhere, independently of any chart extension. -/
theorem weighted_jet_from_supported_points {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) (B K:Set X₀) (scale:{s:ℝ // 0 < s}) (J:ℕ) {S:ℝ}
    (nonneg:0≤S) (supported:tsupport field⊆K)
    (price:∀ x∈B,x∈K→WeightedJetBound J scale {x} field S) :
    WeightedJetBound J scale B field S := by
  refine ⟨nonneg,?_⟩
  intro k hk x hx
  by_cases hit:x∈tsupport field
  · exact (price x hx (supported hit)).2 k hk x (mem_singleton _)
  · have zero:iteratedFDeriv ℝ k field x=0:=
      image_eq_zero_of_notMem_tsupport
        (fun member=>hit ((tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=field) k) member))
    simpa only [zero,norm_zero,mul_zero] using nonneg

/-- The global sum of observed material patches uses the physical
overlap count after both tangent slots have been transported. -/
theorem finite_material_fields_from_supported_prices {X₀ Y₀ κ:Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:κ→X₀→Y₀) (support:κ→Set X₀) {Ω B:Set X₀}
    (opened:IsOpen Ω) (smooth:∀ i,ContDiffOn ℝ ∞ (field i) Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J K:ℕ) {S:ℝ} (nonneg:0≤S)
    (supported:∀ i,tsupport (field i)⊆support i)
    (price:∀ i x,x∈B→x∈support i→WeightedJetBound J scale {x} (field i) S)
    (overlap:∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈support i)).card≤K) :
    WeightedJetBound J scale B (fun x=>∑ i,field i x) ((K:ℝ)*S) := by
  classical
  apply weighted_jet_sum_overlap field opened smooth inside scale J K
    (fun i=>weighted_jet_from_supported_points (field i) B (support i) scale J nonneg
      (supported i) (price i)) nonneg
  intro x hx
  apply (Finset.card_le_card (show
    Finset.univ.filter (fun i:κ=>x∈tsupport (field i))⊆
      Finset.univ.filter (fun i:κ=>x∈support i) from ?_)).trans (overlap x hx)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,supported i (Finset.mem_filter.mp hi).2⟩

end QuantitativeMaterialTensorPullback


#print axioms material_tensor_pullback_point_price
#print axioms material_tensor_pullback_germ_price
#print axioms finite_material_fields_from_supported_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
