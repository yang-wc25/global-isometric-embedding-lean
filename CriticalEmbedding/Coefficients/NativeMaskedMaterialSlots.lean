import CriticalEmbedding.Coefficients.NativeWeightedMaterialJets
import CriticalEmbedding.Convergence.Smoothing.FrozenAffineFramePrice

/-! Uniform weighted estimates for finite families of masked slots and their physical tails. -/

noncomputable section
open Set Function Filter CriticalEmbedding.Installation CriticalEmbedding.Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

/-- A finite named family uses the supremum norm. Its common derivative
price does not acquire a factor equal to the number of active labels. -/
theorem weighted_jet_finite_family {X₀ I₀ : Type*} {Y₀ : I₀→Type*} [Fintype I₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [∀ i,NormedAddCommGroup (Y₀ i)] [∀ i,NormedSpace ℝ (Y₀ i)]
    (field : (i:I₀)→X₀→Y₀ i) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:∀ i,ContDiffOn ℝ ∞ (field i) Ω) (inside:B⊆Ω)
    (v:{s:ℝ // 0 < s}) (J:ℕ) (R:ℝ) (hR:0≤R)
    (price:∀ i,WeightedJetBound J v B (field i) R) :
    WeightedJetBound J v B (fun z i=>field i z) R := by
  let family:=fun z i=>field i z
  have regular:ContDiffOn ℝ ∞ family Ω:=contDiffOn_pi.mpr smooth
  refine ⟨hR,?_⟩
  intro k hk x hx
  have reg:=regular.contDiffAt (opened.mem_nhds (inside hx))
  have same:iteratedFDeriv ℝ k family x=
      ContinuousMultilinearMap.pi (fun i=>iteratedFDeriv ℝ k (field i) x):=by
    apply ContinuousMultilinearMap.ext
    intro ξ
    funext i
    let proj:(∀ i,Y₀ i)→L[ℝ]Y₀ i:=ContinuousLinearMap.proj i
    have read:iteratedFDeriv ℝ k (field i) x=
        proj.compContinuousMultilinearMap (iteratedFDeriv ℝ k family x):=
      proj.iteratedFDeriv_comp_left reg (by simp : (k:ℕ∞ω)≤∞)
    exact (congrArg (fun T=>T ξ) read).symm
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k family x‖≤R
  rw [same,ContinuousMultilinearMap.opNorm_pi]
  calc
    _=‖(v:ℝ)^k • (fun i=>iteratedFDeriv ℝ k (field i) x)‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg v.property.le _)]
    _≤R:=by
      apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro i
      change ‖(v:ℝ)^k • iteratedFDeriv ℝ k (field i) x‖≤R
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg v.property.le _)]
      exact (price i).2 k hk x hx

#print axioms weighted_jet_finite_family
section QuantitativeMaskedMaterialSlots

open CriticalEmbedding.Convergence.Smoothing

/-- Multiply a spatial field by a fixed real scalar, keeping its exact
absolute-value cost and the same observation scale. -/
theorem weighted_jet_fixed_scalar {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ field Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {R:ℝ} (price:WeightedJetBound J scale B field R)
    (factor:ℝ) :
    WeightedJetBound J scale B (fun x=>factor • field x) (|factor| * R) := by
  refine ⟨mul_nonneg (abs_nonneg _) price.1,?_⟩
  intro k hk x hx
  have regular:ContDiffAt ℝ k field x :=
    (smooth.contDiffAt (opened.mem_nhds (inside hx))).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' regular,norm_smul,Real.norm_eq_abs]
  calc
    (scale:ℝ)^k*(|factor| * ‖iteratedFDeriv ℝ k field x‖)=
        |factor| * ((scale:ℝ)^k*‖iteratedFDeriv ℝ k field x‖) := by ring
    _≤|factor| * R := mul_le_mul_of_nonneg_left (price.2 k hk x hx) (abs_nonneg _)

/-- Paying one further derivative of the amplitude pays its full
differential multiplied by the actual source radius. -/
theorem weighted_jet_scaled_differential {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R) :
    WeightedJetBound J scale B (fun x=>(scale:ℝ) • fderiv ℝ amplitude x) R := by
  have derivativeSmooth:ContDiffOn ℝ ∞ (fderiv ℝ amplitude) Ω :=
    smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  refine ⟨price.1,?_⟩
  intro k hk x hx
  have regular:ContDiffAt ℝ k (fderiv ℝ amplitude) x :=
    (derivativeSmooth.contDiffAt (opened.mem_nhds (inside hx))).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' regular,norm_smul,Real.norm_eq_abs,
    abs_of_pos scale.property,norm_iteratedFDeriv_fderiv]
  calc
    (scale:ℝ)^k*((scale:ℝ)*‖iteratedFDeriv ℝ (k+1) amplitude x‖)=
        (scale:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) amplitude x‖ := by rw [pow_succ]; ring
    _≤R := price.2 (k+1) (Nat.add_le_add_right hk 1) x hx

/-- Evaluation on a vector of norm at most one preserves the entire
jet budget of a differential field. -/
theorem weighted_jet_evaluate_unit {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (field:X₀→Y₀→L[ℝ]Z₀) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ field Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {R:ℝ} (price:WeightedJetBound J scale B field R)
    (direction:Y₀) (unit:‖direction‖≤1) :
    WeightedJetBound J scale B (fun x=>field x direction) R := by
  let evaluate:=ContinuousLinearMap.apply ℝ Z₀ direction
  have bound:‖evaluate‖≤1 := by
    apply evaluate.opNorm_le_bound zero_le_one
    intro L
    change ‖L direction‖ ≤ 1 * ‖L‖
    simpa only [one_mul] using
      (L.le_opNorm direction).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left unit (norm_nonneg L))
  simpa only [one_mul] using! weighted_jet_linear_image evaluate field
    opened smooth inside scale J bound price

/-- The four coefficients are exactly the physical square-amplitude
weights, with one source radius on the two cross terms and two source
radii on the final differential product. -/
def scaledMaterialMaskWeights {X₀:Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (u v:X₀) (x:X₀) : Fin 4→ℝ :=
  ![(amplitude x)^2,
    (1/2:ℝ)*amplitude x*(scale*fderiv ℝ amplitude x u),
    (1/2:ℝ)*amplitude x*(scale*fderiv ℝ amplitude x v),
    (scale*fderiv ℝ amplitude x u)*(scale*fderiv ℝ amplitude x v)]

/-- One amplitude budget pays the complete four-slot coefficient vector.
In particular no factor equal to the number of selected patches occurs. -/
theorem scaledMaterialMaskWeights_price {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1) :
    WeightedJetBound J scale B (scaledMaterialMaskWeights amplitude scale u v) (2^J*R*R) := by
  have hR:0≤R:=price.1
  let differential:=fun x=>(scale:ℝ) • fderiv ℝ amplitude x
  have derivativeSmooth:ContDiffOn ℝ ∞ differential Ω :=
    (smooth.fderiv_of_isOpen opened (m:=∞) (by simp)).const_smul _
  have derivativePrice:=weighted_jet_scaled_differential amplitude opened smooth inside scale J price
  let du:=fun x=>differential x u
  let dv:=fun x=>differential x v
  have su:ContDiffOn ℝ ∞ du Ω:=derivativeSmooth.clm_apply contDiffOn_const
  have sv:ContDiffOn ℝ ∞ dv Ω:=derivativeSmooth.clm_apply contDiffOn_const
  have pu:WeightedJetBound J scale B du R:=
    weighted_jet_evaluate_unit differential opened derivativeSmooth inside scale J derivativePrice u unitU
  have pv:WeightedJetBound J scale B dv R:=
    weighted_jet_evaluate_unit differential opened derivativeSmooth inside scale J derivativePrice v unitV
  have pa:WeightedJetBound J scale B amplitude R:=
    ⟨price.1,fun k hk x hx=>price.2 k (hk.trans (Nat.le_succ J)) x hx⟩
  have square:WeightedJetBound J scale B (fun x=>(amplitude x)^2) (2^J*R*R) := by
    simpa only [smul_eq_mul,pow_two] using
      weighted_jet_scalar_product amplitude amplitude opened smooth smooth inside scale J pa pa
  have cross (d:X₀→ℝ) (sd:ContDiffOn ℝ ∞ d Ω) (pd:WeightedJetBound J scale B d R) :
      WeightedJetBound J scale B (fun x=>(1/2:ℝ)*amplitude x*d x) (2^J*R*R) := by
    have product:=weighted_jet_scalar_product amplitude d opened smooth sd inside scale J pa pd
    have half:=weighted_jet_fixed_scalar (fun x=>amplitude x*d x) opened (smooth.mul sd)
      inside scale J product (1/2)
    refine ⟨product.1,?_⟩
    intro k hk x hx
    have estimate:=half.2 k hk x hx
    have positive:0≤2^J*R*R:=product.1
    simpa only [smul_eq_mul,mul_assoc] using estimate.trans
      (by norm_num; linarith : |(1/2:ℝ)| * (2^J*R*R)≤2^J*R*R)
  have final:WeightedJetBound J scale B (fun x=>du x*dv x) (2^J*R*R) := by
    simpa only [smul_eq_mul] using weighted_jet_scalar_product du dv opened su sv inside scale J pu pv
  have regular (j:Fin 4) :
      ContDiffOn ℝ ∞ (fun x=>scaledMaterialMaskWeights amplitude scale u v x j) Ω := by
    fin_cases j
    · exact smooth.pow 2
    · simpa [scaledMaterialMaskWeights,du,differential] using (smooth.const_smul (1/2:ℝ)).mul su
    · simpa [scaledMaterialMaskWeights,dv,differential] using (smooth.const_smul (1/2:ℝ)).mul sv
    · simpa [scaledMaterialMaskWeights,du,dv,differential] using su.mul sv
  apply weighted_jet_finite_family
    (fun j x=>scaledMaterialMaskWeights amplitude scale u v x j)
    opened regular inside scale J (2^J*R*R) (by positivity)
  intro j
  fin_cases j
  · exact square
  · exact cross du su pu
  · exact cross dv sv pv
  · exact final

/-- All four weights and their derivatives vanish off the same original
closed amplitude support. This is the support counted in the global
packing estimate. -/
theorem scaledMaterialMaskWeights_tsupport {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (u v:X₀) :
    tsupport (scaledMaterialMaskWeights amplitude scale u v)⊆tsupport amplitude := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x nonzero
  by_contra off
  have zero:=notMem_tsupport_iff_eventuallyEq.mp off
  have val:amplitude x=0:=zero.eq_of_nhds
  have der:fderiv ℝ amplitude x=0:=by rw [zero.fderiv_eq (𝕜:=ℝ)]; simp
  apply nonzero
  ext j
  fin_cases j <;> simp [scaledMaterialMaskWeights,val,der]

/-- Passing to a smaller material observation scale retains the exact
power of the ratio, separately in every derivative order. -/
theorem weighted_jet_at_smaller_scale {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) (B:Set X₀) (source observer:{s:ℝ // 0 < s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound J source B field R) :
    ∀ k≤J,∀ x∈B,(observer:ℝ)^k*‖iteratedFDeriv ℝ k field x‖≤
      ((observer:ℝ)/(source:ℝ))^k*R := by
  intro k hk x hx
  have estimate:=mul_le_mul_of_nonneg_left (price.2 k hk x hx)
    (pow_nonneg (div_nonneg observer.property.le source.property.le) k)
  have cancel:((observer:ℝ)/(source:ℝ))^k*((source:ℝ)^k*‖iteratedFDeriv ℝ k field x‖)=
      (observer:ℝ)^k*‖iteratedFDeriv ℝ k field x‖ := by
    rw [div_pow]
    field_simp [source.property.ne']
  rwa [cancel] at estimate


/-- A fixed comparison of the observer and source radii changes the
full jet price by a fixed power only, before either radius is chosen. -/
theorem weighted_jet_scale_comparison {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) (B:Set X₀) (source observer:{s:ℝ // 0 < s}) (J:ℕ) {R cap:ℝ}
    (price:WeightedJetBound J source B field R) (one:1≤cap)
    (width:(observer:ℝ)≤cap*(source:ℝ)) :
    WeightedJetBound J observer B field (cap^J*R) := by
  have positive:0≤cap:=zero_le_one.trans one
  have ratio:(observer:ℝ)/(source:ℝ)≤cap:=(div_le_iff₀ source.property).mpr width
  refine ⟨mul_nonneg (pow_nonneg positive _) price.1,?_⟩
  intro k hk x hx
  have smaller:=weighted_jet_at_smaller_scale field B source observer J price k hk x hx
  exact smaller.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (div_nonneg observer.property.le source.property.le) ratio k).trans
      (pow_le_pow_right₀ one hk)) price.1)

/-- The four selected rows are combined with the same physical
amplitude coefficients; numeric width factors are kept separately. -/
def scaledMaterialSlotSum {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (weights:Fin 4→ℝ) (u v:X₀)
    (rows:Fin 4→X₀→Y₀) (x:X₀) : Y₀ :=
  ∑ j:Fin 4,(weights j*scaledMaterialMaskWeights amplitude scale u v x j) • rows j x

theorem scaledMaterialMaskWeights_smooth {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (scale:ℝ) (u v:X₀) (j:Fin 4) :
    ContDiffOn ℝ ∞ (fun x=>scaledMaterialMaskWeights amplitude scale u v x j) Ω := by
  have derivative:=smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  have du:ContDiffOn ℝ ∞ (fun x=>scale*fderiv ℝ amplitude x u) Ω :=
    (derivative.clm_apply contDiffOn_const).const_smul scale
  have dv:ContDiffOn ℝ ∞ (fun x=>scale*fderiv ℝ amplitude x v) Ω :=
    (derivative.clm_apply contDiffOn_const).const_smul scale
  fin_cases j
  · exact smooth.pow 2
  · exact (smooth.const_smul (1/2:ℝ)).mul du
  · exact (smooth.const_smul (1/2:ℝ)).mul dv
  · exact du.mul dv

/-- Each of the four actual scalar coefficients has the same price as
the complete coefficient vector. -/
theorem scaledMaterialMaskWeight_price {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1) (j:Fin 4) :
    WeightedJetBound J scale B
      (fun x=>scaledMaterialMaskWeights amplitude scale u v x j) (2^J*R*R) := by
  let projection:(Fin 4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  have bound:‖projection‖≤1:=by
    apply projection.opNorm_le_bound zero_le_one
    intro f
    change ‖f j‖≤1*‖f‖
    simpa only [one_mul] using norm_le_pi_norm f j
  have familySmooth:ContDiffOn ℝ ∞ (scaledMaterialMaskWeights amplitude scale u v) Ω :=
    contDiffOn_pi.mpr (fun i=>scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v i)
  have masks:=scaledMaterialMaskWeights_price amplitude opened smooth inside scale J price u v unitU unitV
  simpa only [one_mul] using! weighted_jet_linear_image projection
    (scaledMaterialMaskWeights amplitude scale u v) opened familySmooth inside scale J bound masks

theorem scaledMaterialSlotSum_smooth {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (scale:ℝ) (weights:Fin 4→ℝ) (u v:X₀)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω) :
    ContDiffOn ℝ ∞ (scaledMaterialSlotSum amplitude scale weights u v rows) Ω :=
  ContDiffOn.sum (s:=Finset.univ) (fun j _=>
    ((scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j).const_smul (weights j)).smul
      (rowSmooth j))

theorem scaledMaterialSlotSum_tsupport {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (weights:Fin 4→ℝ) (u v:X₀)
    (rows:Fin 4→X₀→Y₀) :
    tsupport (scaledMaterialSlotSum amplitude scale weights u v rows)⊆tsupport amplitude := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x nonzero
  by_contra off
  have zero:scaledMaterialMaskWeights amplitude scale u v x=0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h=>off (scaledMaterialMaskWeights_tsupport amplitude scale u v h))
  apply nonzero
  simp only [scaledMaterialSlotSum,zero,Pi.zero_apply,mul_zero,zero_smul,Finset.sum_const_zero]

/-- The fee for the complete four-slot row is linear in the separately
kept numeric width gain. -/
theorem scaledMaterialSlotSum_price {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J:ℕ) {R S gain:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R)
    (weights:Fin 4→ℝ) (gainNonneg:0≤gain) (weightPrice:∀ j,|weights j|≤gain)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω)
    (rowPrice:∀ j,WeightedJetBound J scale B (rows j) S) :
    WeightedJetBound J scale B (scaledMaterialSlotSum amplitude scale weights u v rows)
      (4*(gain*(2^J*(2^J*R*R)*S))) := by
  classical
  let coeff:=fun j:Fin 4=>fun x=>scaledMaterialMaskWeights amplitude scale u v x j
  have coefficient (j:Fin 4) : WeightedJetBound J scale B (coeff j) (2^J*R*R) :=
    scaledMaterialMaskWeight_price amplitude opened smooth inside scale J price u v unitU unitV j
  let field:=fun j:Fin 4=>fun x=>(weights j*coeff j x) • rows j x
  have regular (j:Fin 4) : ContDiffOn ℝ ∞ (field j) Ω :=
    ((scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j).const_smul (weights j)).smul
      (rowSmooth j)
  have each (j:Fin 4) :
      WeightedJetBound J scale B (field j) (gain*(2^J*(2^J*R*R)*S)) := by
    have product:=weighted_jet_scalar_product (coeff j) (rows j) opened
      (scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j) (rowSmooth j)
      inside scale J (coefficient j) (rowPrice j)
    have fixed:=weighted_jet_fixed_scalar (fun x=>coeff j x • rows j x) opened
      ((scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j).smul (rowSmooth j))
      inside scale J product (weights j)
    refine ⟨mul_nonneg gainNonneg product.1,?_⟩
    intro k hk x hx
    have estimate:=fixed.2 k hk x hx
    simpa only [smul_smul] using! estimate.trans
      (mul_le_mul_of_nonneg_right (weightPrice j) product.1)
  have result:=weighted_jet_sum_overlap field opened regular inside scale J 4 each
    (each 0).1 (by
      intro x _
      exact (Finset.card_filter_le _ _).trans (by simp))
  simpa only [Nat.cast_ofNat] using! result

/-- Patch summation is charged only by the previously bought overlap
constant. The selected finite family may have arbitrarily many labels. -/
theorem finite_material_masked_rows_price {X₀ Y₀ κ:Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:κ→X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:∀ i,ContDiffOn ℝ ∞ (amplitude i) Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0 < s}) (J K:ℕ) {R S gain:ℝ}
    (nonnegR:0≤R) (nonnegS:0≤S)
    (price:∀ i,WeightedJetBound (J+1) scale B (amplitude i) R)
    (overlap:∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (amplitude i))).card≤K)
    (weights:κ→Fin 4→ℝ) (gainNonneg:0≤gain) (weightPrice:∀ i j,|weights i j|≤gain)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:κ→Fin 4→X₀→Y₀) (rowSmooth:∀ i j,ContDiffOn ℝ ∞ (rows i j) Ω)
    (rowPrice:∀ i j,WeightedJetBound J scale B (rows i j) S) :
    WeightedJetBound J scale B
      (fun x=>∑ i,scaledMaterialSlotSum (amplitude i) scale (weights i) u v (rows i) x)
      ((K:ℝ)*(4*(gain*(2^J*(2^J*R*R)*S)))) := by
  classical
  apply weighted_jet_sum_overlap
    (fun i=>scaledMaterialSlotSum (amplitude i) scale (weights i) u v (rows i))
    opened (fun i=>scaledMaterialSlotSum_smooth _ opened (smooth i) _ _ _ _ _ (rowSmooth i))
    inside scale J K
    (fun i=>scaledMaterialSlotSum_price _ opened (smooth i) inside scale J (price i)
      (weights i) gainNonneg (weightPrice i) u v unitU unitV (rows i) (rowSmooth i) (rowPrice i))
    (by positivity)
  intro x hx
  have subset : Finset.univ.filter (fun i:κ=>x∈tsupport
      (scaledMaterialSlotSum (amplitude i) scale (weights i) u v (rows i)))⊆
      Finset.univ.filter (fun i:κ=>x∈tsupport (amplitude i)) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      scaledMaterialSlotSum_tsupport _ _ _ _ _ _ (Finset.mem_filter.mp hi).2⟩
  exact (Finset.card_le_card subset).trans (overlap x hx)

/-- The physical cross terms carry one width-to-source ratio; the
quadratic differential term carries its square. Both are bounded by
the first ratio on the admitted width interval. -/
theorem material_tail_width_gains {source width:ℝ} (positive:0 < source)
    (nonneg:0≤width) (small:width≤source) :
    let factors:Fin 4→ℝ:=![0,width/source,width/source,(width/source)^2]
    ∀ j:Fin 4,|factors j|≤width/source := by
  have low:0≤width/source:=div_nonneg nonneg positive.le
  have high:width/source≤1:=(div_le_one positive).2 small
  intro factors j
  fin_cases j
  · simpa [factors] using low
  · simpa [factors,abs_of_nonneg low]
  · simpa [factors,abs_of_nonneg low]
  · change |(width/source)^2|≤width/source
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith


/-- Apply the actual admitted width gain to the whole masked tail.
The estimate keeps one power of width/source outside its early price. -/
theorem material_masked_tail_price {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (source:{s:ℝ // 0 < s}) (J:ℕ) {R S:ℝ}
    (price:WeightedJetBound (J+1) source B amplitude R)
    (width:ℝ) (widthNonneg:0≤width) (small:width≤(source:ℝ))
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω)
    (rowPrice:∀ j,WeightedJetBound J source B (rows j) S) :
    WeightedJetBound J source B
      (scaledMaterialSlotSum amplitude source
        ![0,width/(source:ℝ),width/(source:ℝ),(width/(source:ℝ))^2] u v rows)
      (4*((width/(source:ℝ))*(2^J*(2^J*R*R)*S))) :=
  scaledMaterialSlotSum_price amplitude opened smooth inside source J price _
    (div_nonneg widthNonneg source.property.le)
    (material_tail_width_gains source.property widthNonneg small)
    u v unitU unitV rows rowSmooth rowPrice

/-- Re-expanding the source-scaled weights recovers the two physical
cross terms and the physical quadratic differential term exactly. -/
theorem material_masked_tail_identity {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) (source width:ℝ) (sourceNonzero:source≠0)
    (u v:X₀) (rows:Fin 4→X₀→Y₀) (x:X₀) :
    width^2 • scaledMaterialSlotSum amplitude source
      ![0,width/source,width/source,(width/source)^2] u v rows x =
      (width^3/2*amplitude x*fderiv ℝ amplitude x u) • rows 1 x +
      ((width^3/2*amplitude x*fderiv ℝ amplitude x v) • rows 2 x +
      (width^4*(fderiv ℝ amplitude x u*fderiv ℝ amplitude x v)) • rows 3 x) := by
  have cross (a d:ℝ) :
      width^2*((width/source)*((1/2:ℝ)*a*(source*d)))=
        width^3/2*a*d := by
    field_simp [sourceNonzero] <;> ring
  have last (du dv:ℝ) :
      width^2*((width/source)^2*((source*du)*(source*dv)))=
        width^4*(du*dv) := by
    field_simp [sourceNonzero] <;> ring
  simp only [scaledMaterialSlotSum,Fin.sum_univ_succ,Fin.sum_univ_zero,
    scaledMaterialMaskWeights,Matrix.cons_val_zero,Matrix.cons_val_succ,
    mul_zero,zero_mul,zero_smul,zero_add,add_zero]
  simp only [smul_add,smul_smul,cross,last] <;> rfl

/-- The physical width factor is applied only after the radius-scaled
tail has been priced. The same field is therefore controlled with its
true cubic-over-source gain. -/
theorem material_masked_physical_tail_price {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (source:{s:ℝ // 0 < s}) (J:ℕ) {R S:ℝ}
    (price:WeightedJetBound (J+1) source B amplitude R)
    (width:ℝ) (widthNonneg:0≤width) (small:width≤(source:ℝ))
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω)
    (rowPrice:∀ j,WeightedJetBound J source B (rows j) S) :
    WeightedJetBound J source B
      (fun x=>(width^3/2*amplitude x*fderiv ℝ amplitude x u) • rows 1 x +
        ((width^3/2*amplitude x*fderiv ℝ amplitude x v) • rows 2 x +
        (width^4*(fderiv ℝ amplitude x u*fderiv ℝ amplitude x v)) • rows 3 x))
      (width^2*(4*((width/(source:ℝ))*(2^J*(2^J*R*R)*S)))) := by
  let weights:Fin 4→ℝ:=![0,width/(source:ℝ),width/(source:ℝ),(width/(source:ℝ))^2]
  have paid:=material_masked_tail_price amplitude opened smooth inside source J price
    width widthNonneg small u v unitU unitV rows rowSmooth rowPrice
  have result:=weighted_jet_fixed_scalar
    (scaledMaterialSlotSum amplitude source weights u v rows) opened
    (scaledMaterialSlotSum_smooth _ opened smooth _ _ _ _ _ rowSmooth)
    inside source J paid (width^2)
  have identity:(fun x=>width^2 • scaledMaterialSlotSum amplitude source weights u v rows x)=
      (fun x=>(width^3/2*amplitude x*fderiv ℝ amplitude x u) • rows 1 x +
        ((width^3/2*amplitude x*fderiv ℝ amplitude x v) • rows 2 x +
        (width^4*(fderiv ℝ amplitude x u*fderiv ℝ amplitude x v)) • rows 3 x)) :=
    funext (fun x=>material_masked_tail_identity _ _ _ source.property.ne' _ _ _ x)
  rw [identity,abs_of_nonneg (sq_nonneg width)] at result
  exact result


end QuantitativeMaskedMaterialSlots


#print axioms weighted_jet_scale_comparison
#print axioms scaledMaterialSlotSum_price
#print axioms material_masked_physical_tail_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
