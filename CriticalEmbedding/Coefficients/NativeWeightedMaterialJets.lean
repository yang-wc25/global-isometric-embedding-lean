import CriticalEmbedding.Coefficients.NativeSpatialOperatorPrice
import CriticalEmbedding.Convergence.Smoothing.MaterialDilatedJets
import CriticalEmbedding.Coefficients.NativeMaterialPackingBounds
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Weighted composition, contraction and amplitude normalization on fixed observation sets. -/

noncomputable section
open Set Function Filter CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

/-- A joint parameter price becomes a spatial weighted price only after
the complete parameter field has its own weighted jet budget. The
budget includes order zero and every component of that field. -/
theorem weighted_spatial_operator_comp_price {X₁ A₂ B₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (row:X₁→A₂) (op:A₂→B₂) {Ω Z:Set X₁} {U:Set A₂}
    (openΩ:IsOpen Ω) (openU:IsOpen U)
    (sr:ContDiffOn ℝ ∞ row Ω) (so:ContDiffOn ℝ ∞ op U)
    (x:X₁) (hx:x∈Ω) (observed:x∈Z) (inside:row x∈U)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R price:ℝ)
    (rowPrice:WeightedJetBound J v Z row R)
    (outerPrice:∀ l≤J,‖iteratedFDeriv ℝ l op (row x)‖≤price)
    (k:ℕ) (hk:k≤J) :
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (op ∘ row) x‖≤
      (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*R)^J := by
  let φ:=fun t:X₁=>x+(v:ℝ) • t
  have smoothφ:ContDiff ℝ ∞ φ:=contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have center:φ 0=x:=by simp [φ]
  have atCenter:(0:X₁)∈φ ⁻¹' Ω:=by
    change φ 0∈Ω
    rwa [center]
  have atOuter:(row ∘ φ) 0∈U:=by simpa only [comp_apply,center] using inside
  have innerSmooth:ContDiffOn ℝ ∞ (row ∘ φ) (φ ⁻¹' Ω):=
    sr.comp smoothφ.contDiffOn (fun _ h=>h)
  have fees (l:ℕ) (hl:l≤k) :
      ‖iteratedFDeriv ℝ l op ((row ∘ φ) 0)‖≤price:=by
    simpa only [comp_apply,center] using outerPrice l (hl.trans hk)
  have bound:=spatial_operator_comp_price (row ∘ φ) op
    (openΩ.preimage smoothφ.continuous) openU innerSmooth so 0 atCenter atOuter J k hk price fees
  let H:=1+((J:ℝ)+1)*R
  have rNonneg:0≤R:=rowPrice.1
  have oneH:1≤H:=by
    dsimp only [H]
    apply le_add_of_nonneg_right
    positivity
  have scaleNonneg:0≤spatialRowJetScale (row ∘ φ) (0:X₁) J:=
    zero_le_one.trans (le_max_left _ _)
  have scale:spatialRowJetScale (row ∘ φ) (0:X₁) J≤H:=by
    apply max_le oneH
    calc
      _≤∑ _l∈Finset.range (J+1),R:=by
        apply Finset.sum_le_sum
        intro l hl
        exact bounded_material_dilated_jet row observed rowPrice l
          (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
      _=((J:ℝ)+1)*R:=by simp [nsmul_eq_mul]
      _≤H:=le_add_of_nonneg_left zero_le_one
  have pNonneg:0≤price:=(norm_nonneg _).trans (outerPrice 0 (Nat.zero_le _))
  have factorial:(k.factorial:ℝ)≤(J.factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le hk
  have powers:(spatialRowJetScale (row ∘ φ) (0:X₁) J)^k≤H^J:=
    (pow_le_pow_left₀ scaleNonneg scale k).trans (pow_le_pow_right₀ oneH hk)
  have final:‖iteratedFDeriv ℝ k (fun t:X₁=>(op ∘ row) (x+(v:ℝ) • t)) 0‖≤
      (J.factorial:ℝ)*price*H^J:=
    bound.trans (mul_le_mul (mul_le_mul_of_nonneg_right factorial pNonneg) powers
      (pow_nonneg scaleNonneg _) (mul_nonneg (Nat.cast_nonneg _) pNonneg))
  rwa [norm_material_dilated_jet] at final

/-- Pulling a weighted jet table back through a contraction preserves
its price, including order zero. No cardinality or dimension factor is
introduced by the two material-coordinate projections. -/
theorem weighted_jet_precompose_contraction {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (P:X₀→L[ℝ]Y₀) (normP:‖P‖≤1) (f:Y₀→Z₀)
    {Ω B:Set Y₀} {K:Set X₀} (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ f Ω)
    (inside:B⊆Ω) (maps:MapsTo P K B) (v:{t:ℝ // 0<t}) (J:ℕ) {R:ℝ}
    (paid:WeightedJetBound J v B f R) :
    WeightedJetBound J v K (f ∘ P) R := by
  refine ⟨paid.1,?_⟩
  intro k hk x hx
  have atB:=maps hx
  have op:IsOpen (P ⁻¹' Ω):=opened.preimage P.continuous
  have inΩ:=inside atB
  have identify:=P.iteratedFDerivWithin_comp_right smooth opened.uniqueDiffOn op.uniqueDiffOn
    inΩ (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k op inΩ,
    iteratedFDerivWithin_of_isOpen k opened inΩ] at identify
  have product : (∏ _i:Fin k,‖P‖)≤1 := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (pow_le_one₀ (norm_nonneg P) normP (n:=k))
  have bound:‖iteratedFDeriv ℝ k (f ∘ P) x‖≤‖iteratedFDeriv ℝ k f (P x)‖:=by
    rw [identify]
    exact ((iteratedFDeriv ℝ k f (P x)).norm_compContinuousLinearMap_le (fun _=>P)).trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left product (norm_nonneg (iteratedFDeriv ℝ k f (P x))))
  exact (mul_le_mul_of_nonneg_left bound (pow_nonneg v.property.le _)).trans (paid.2 k hk _ atB)

/-- The linear angular map has only its value and first derivative to
pay. All higher derivatives vanish, while a material width at most one
does not enlarge the first derivative. -/
theorem weighted_jet_linear_map {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (P:X₀→L[ℝ]Y₀) (K:Set X₀) (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1)
    (J:ℕ) (value operator:ℝ) (hvalue:0≤value)
    (point:∀ x∈K,‖P x‖≤value) (normP:‖P‖≤operator) :
    WeightedJetBound J v K P (max value operator) := by
  refine ⟨hvalue.trans (le_max_left _ _),?_⟩
  intro k hk x hx
  rcases k with _|k
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (point x hx).trans (le_max_left _ _)
  rcases k with _|k
  · rw [norm_iteratedFDeriv_one,P.fderiv,pow_one]
    exact (mul_le_of_le_one_left (norm_nonneg P) small).trans
      (normP.trans (le_max_right _ _))
  · have derivative:fderiv ℝ (P:X₀→Y₀)=(fun _=>P):=funext fun z=>P.fderiv
    have zero:‖iteratedFDeriv ℝ (k+1+1) (P:X₀→Y₀) x‖=0:=by
      rw [←norm_iteratedFDeriv_fderiv,derivative,iteratedFDeriv_succ_const]
      exact norm_zero
    simpa only [zero,mul_zero] using (hvalue.trans (le_max_left value operator))

section QuantitativeMaterialNormalization

open CriticalEmbedding.Convergence.Smoothing

/-- A scalar factor and a vector factor retain all Leibniz terms in the
same observation scale. -/
theorem weighted_jet_scalar_product {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (scalar : X₀→ℝ) (vector : X₀→Y₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smoothScalar : ContDiffOn ℝ ∞ scalar Ω)
    (smoothVector : ContDiffOn ℝ ∞ vector Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J : ℕ) {R S : ℝ}
    (scalarPrice : WeightedJetBound J v B scalar R)
    (vectorPrice : WeightedJetBound J v B vector S) :
    WeightedJetBound J v B (fun x=>scalar x • vector x) (2^J*R*S) := by
  have paidScalar : JetBudget J v Ω B scalar R :=
    ⟨smoothScalar.of_le (by simp),scalarPrice.1,scalarPrice.2⟩
  have paidVector : JetBudget J v Ω B vector S :=
    ⟨smoothVector.of_le (by simp),vectorPrice.1,vectorPrice.2⟩
  have paid := JetBudget.bilinear opened inside
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]Y₀→L[ℝ]Y₀)
    ContinuousLinearMap.opNorm_lsmul_le paidScalar paidVector
  exact ⟨paid.2.1,paid.2.2⟩

/-- The energy of the unnormalised physical bumps has a price depending
on the overlap bound, rather than the number of selected rooms. -/
theorem weighted_material_energy_price {X₀ κ : Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (bump : κ→X₀→ℝ) {Ω B : Set X₀} (opened : IsOpen Ω)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (bump i) Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J K : ℕ) {R : ℝ} (nonneg : 0≤R)
    (price : ∀ i,WeightedJetBound J v B (bump i) R)
    (overlap : ∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))).card≤K) :
    WeightedJetBound J v B (fun x=>∑ i,(bump i x)^2) ((K:ℝ)*(2^J*R*R)) := by
  classical
  have squared (i:κ) : WeightedJetBound J v B (fun x=>(bump i x)^2) (2^J*R*R) := by
    simpa only [smul_eq_mul,pow_two] using
      weighted_jet_scalar_product (bump i) (bump i) opened (smooth i) (smooth i)
        inside v J (price i) (price i)
  have support (i:κ) : tsupport (fun x=>(bump i x)^2)⊆tsupport (bump i) := by
    apply closure_mono
    intro x hx
    change (bump i x)^2≠0 at hx
    change bump i x≠0
    exact fun zero=>hx (by rw [zero]; norm_num)
  apply weighted_jet_sum_overlap (fun i x=>(bump i x)^2) opened
    (fun i=>(smooth i).pow 2) inside v J K squared (by positivity)
  intro x hx
  exact (Finset.card_le_card (by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,support i (Finset.mem_filter.mp hi).2⟩)).trans
      (overlap x hx)

/-- A bump equal to one gives a fixed energy floor. At most K supported
bumps, each between zero and one, give the matching upper bound. -/
theorem material_bump_energy_range {X₀ κ : Type*} [TopologicalSpace X₀] [Fintype κ]
    (bump : κ→X₀→ℝ) (x:X₀) (K:ℕ)
    (range : ∀ i,bump i x∈Icc (0:ℝ) 1)
    (covered : ∃ i,bump i x=1)
    (overlap : (Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))).card≤K) :
    (∑ i,(bump i x)^2)∈Icc (1:ℝ) (K:ℝ) := by
  classical
  obtain ⟨i,one⟩ := covered
  have lower : (1:ℝ)≤∑ j,(bump j x)^2 := by
    simpa only [one,one_pow] using
      (Finset.single_le_sum (fun j _=>sq_nonneg (bump j x)) (Finset.mem_univ i))
  let live := Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))
  have reduce : (∑ i,(bump i x)^2)=∑ i∈live,(bump i x)^2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ off
    have zero : bump i x=0 := image_eq_zero_of_notMem_tsupport
      (fun h=>off (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
    simp only [zero,zero_pow (by decide : (2:ℕ)≠0)]
  refine ⟨lower,?_⟩
  rw [reduce]
  calc
    (∑ i∈live,(bump i x)^2)≤∑ _i∈live,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [(range i).1,(range i).2]
    _=(live.card:ℝ) := by simp
    _≤(K:ℝ) := by exact_mod_cast overlap

/-- The reciprocal square root is priced once on a fixed scalar
interval. The lower endpoint is one, before a bump family is selected. -/
theorem reciprocal_sqrt_interval_price (J K : ℕ) :
    ∃ price>0,∀ x∈Icc (1:ℝ) (K:ℝ),∀ k≤J,
      ‖iteratedFDeriv ℝ k (fun t:ℝ=>(Real.sqrt t)⁻¹) x‖≤price := by
  let op := fun t:ℝ=>(Real.sqrt t)⁻¹
  have smooth : ContDiffOn ℝ ∞ op (Ioi (0:ℝ)) := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (ne_of_gt hx)).inv
      (Real.sqrt_pos.2 hx).ne').contDiffWithinAt
  obtain ⟨price,hprice,bound⟩ := compactChartFiniteOrders J
    (fun _:Unit=>op) (fun _=>Icc (1:ℝ) (K:ℝ)) (fun _=>Ioi (0:ℝ))
    (fun _=>isCompact_Icc) (fun _=>isOpen_Ioi)
    (fun _ x hx=>lt_of_lt_of_le zero_lt_one hx.1)
    (fun _=>smooth.of_le (by simp))
  exact ⟨price,hprice,fun x hx k hk=>bound () k hk x hx⟩

/-- The square normalisation has one price for every finite family of
bumps with the purchased overlap and jet bounds. The price is selected
before the family and before its positive observation width. -/
theorem normalized_material_amplitude_price (J K : ℕ) (R:ℝ) (nonneg:0≤R) :
    ∃ C>(0:ℝ),∀ {X₀ κ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [Fintype κ]
      (bump:κ→X₀→ℝ) (Ω B:Set X₀),IsOpen Ω →
      (∀ i,ContDiffOn ℝ ∞ (bump i) Ω) → B⊆Ω →
      (∀ x∈Ω,∃ i,bump i x=1) →
      (∀ i, ∀ x∈B,bump i x∈Icc (0:ℝ) 1) →
      (∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))).card≤K) →
      ∀ v:{s:ℝ // 0<s},(∀ i,WeightedJetBound J v B (bump i) R) →
      ∀ i,WeightedJetBound J v B
        (fun x=>bump i x*(Real.sqrt (∑ j,(bump j x)^2))⁻¹) C := by
  classical
  obtain ⟨price,hprice,bound⟩ := reciprocal_sqrt_interval_price J K
  let energyFee := (K:ℝ)*(2^J*R*R)
  let rootFee := (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*energyFee)^J
  let amplitudeFee := 2^J*R*rootFee
  refine ⟨max amplitudeFee 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro X₀ κ _ _ _ bump Ω B opened smooth inside covered range overlap v paid i
  let energy := fun x:X₀=>∑ j,(bump j x)^2
  let reciprocal := fun x:X₀=>(Real.sqrt (energy x))⁻¹
  have energySmooth : ContDiffOn ℝ ∞ energy Ω :=
    ContDiffOn.sum (s:=Finset.univ) (fun j _=>(smooth j).pow 2)
  have positive (x:X₀) (hx:x∈Ω) : 0<energy x := by
    obtain ⟨j,one⟩ := covered x hx
    have lower := Finset.single_le_sum
      (fun l (_:l∈(Finset.univ:Finset κ))=>sq_nonneg (bump l x)) (Finset.mem_univ j)
    rw [one,one_pow] at lower
    exact zero_lt_one.trans_le lower
  have reciprocalSmooth : ContDiffOn ℝ ∞ reciprocal Ω := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (positive x hx).ne').inv
      (Real.sqrt_pos.2 (positive x hx)).ne').comp_contDiffWithinAt x (energySmooth x hx)
  have energyPrice : WeightedJetBound J v B energy energyFee :=
    weighted_material_energy_price bump opened smooth inside v J K nonneg paid overlap
  have opSmooth : ContDiffOn ℝ ∞ (fun t:ℝ=>(Real.sqrt t)⁻¹) (Ioi (0:ℝ)) := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (ne_of_gt hx)).inv
      (Real.sqrt_pos.2 hx).ne').contDiffWithinAt
  have rootPrice : WeightedJetBound J v B reciprocal rootFee := by
    refine ⟨by dsimp only [rootFee,energyFee]; positivity,?_⟩
    intro k hk x hx
    have interval := material_bump_energy_range bump x K
      (fun j=>range j x hx) (covered x (inside hx)) (overlap x hx)
    exact weighted_spatial_operator_comp_price energy (fun t:ℝ=>(Real.sqrt t)⁻¹)
      opened isOpen_Ioi energySmooth opSmooth x (inside hx) hx (positive x (inside hx))
      v J energyFee price energyPrice (fun l hl=>bound _ interval l hl) k hk
  have amplitudePrice := weighted_jet_scalar_product (bump i) reciprocal opened
    (smooth i) reciprocalSmooth inside v J (paid i) rootPrice
  refine ⟨zero_le_one.trans (le_max_right _ _),?_⟩
  intro k hk x hx
  exact (amplitudePrice.2 k hk x hx).trans (le_max_left _ _)

end QuantitativeMaterialNormalization

#print axioms weighted_spatial_operator_comp_price
#print axioms weighted_jet_precompose_contraction
#print axioms weighted_jet_linear_map
#print axioms normalized_material_amplitude_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
