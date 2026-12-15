import CriticalEmbedding.Feedback.FourthPaidKernel
import CriticalEmbedding.Feedback.FourthSecondaryModes

/-! Pay actual displacement after a change of the zero mode. -/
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

private local instance nativeSampleDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeSampleDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeSampleChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeSampleChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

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



/-- At the genuine observation width the position and velocity book
can even pay the full 1/40 angular debt once. A is the finite-envelope
cost, K is the normal geometry tariff, and nu₀,τ are their respective
power losses. The fee C may be an arbitrarily small, but pre-bought,
positive entry. None of these numbers is picked after h. -/
theorem secondary_motion_cap (e β nu₀ τ A K C : ℝ)
    (an : 0 ≤ A) (kn : 0 ≤ K) (cp : 0 < C)
    (room : nu₀+τ < 1/40+15*e/32+7*β) :
    ∃ old : Pos, ∀ h ∈ Ioc (0:ℝ) (old:ℝ),
      let x := e+2*β
      let δ := h^x
      let f := 31*x/32+1/40
      let g := (h^e)^(-3:ℝ)*h^(-(e/32))
      let G := (h^x)^(-3:ℝ)*h^(-(x/32))
      let bound := (1+A)*g*h^(-nu₀)
      K*h^(-τ)*bound ≤ C*h^(-f)*(δ/Real.sqrt δ)*G := by
  let D₀ := 1+K*(1+A)/C
  let γ := 1/40+15*e/32+7*β-(nu₀+τ)
  have dp : 0 < D₀ := by unfold D₀; positivity
  have gp : 0 < γ := sub_pos.mpr room
  refine ⟨⟨min 1 ((D₀⁻¹)^γ⁻¹),lt_min one_pos
    (Real.rpow_pos_of_pos (inv_pos.mpr dp) _)⟩,?_⟩
  intro h hh x δ f g G bound
  obtain ⟨hp,small⟩ := hh
  have pay : h^γ ≤ D₀⁻¹ := by
    refine (Real.rpow_le_rpow hp.le (small.trans (min_le_right _ _)) gp.le).trans_eq ?_
    rw [← Real.rpow_mul (inv_pos.mpr dp).le,inv_mul_cancel₀ gp.ne',Real.rpow_one]
  have normed : K*(1+A)*h^γ ≤ C := by
    have q := (mul_le_mul_of_nonneg_left pay dp.le).trans_eq (mul_inv_cancel₀ dp.ne')
    have le : K*(1+A)/C ≤ D₀ := le_add_of_nonneg_left zero_le_one
    have bill := (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg hp.le γ)).trans q
    rw [div_mul_eq_mul_div,div_le_iff₀ cp,one_mul] at bill
    exact bill
  have same : K*h^(-τ)*bound =
      K*(1+A)*h^γ * (h^(-f)*(δ/Real.sqrt δ)*G) := by

    have tight : h^(-τ) * g * h^(-nu₀) =
        h^γ * (h^(-f)*(δ/Real.sqrt δ)*G) := by
      dsimp only [g,G,δ]
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,
        ←Real.rpow_mul hp.le,←Real.rpow_sub hp]
      simp only [← Real.rpow_add hp]
      congr 1
      dsimp only [f,x,γ]
      ring
    calc
      K*h^(-τ)*bound = K*(1+A)*(h^(-τ)*g*h^(-nu₀)) := by unfold bound; ring
      _ = _ := by rw [tight]; ring
  rw [same]
  have non : 0 ≤ h^(-f)*(δ/Real.sqrt δ)*G := by
    dsimp only [δ,G]
    positivity
  exact (mul_le_mul_of_nonneg_right normed non).trans_eq (by ring)

/-- Recover the actual norm of the bilinear sample, with no loss
in the two-slot passage. The input is the same price for *all*
pairs of test vectors at the same observation point. -/
theorem sampled_tensor {m : ℕ} {v : Pos} {U : Set X} {z : X}
    (op : IsOpen U) (hit : z ∈ U)
    (T W : X → ChartForm X) (q : X → X → X → ℝ)
    (A : ℝ) (nn : 0 ≤ A)
    (same : ∀ y ∈ U, ∀ u t, W y u t = T y u t - q u t y)
    (sample : ∀ u t, ForcingJet m v U {z} (q u t) (A*‖u‖*‖t‖)) :
    ForcingJet m v U {z} (T-W) A := by
  have eq (u t) : EqOn (fun y ↦ (T-W) y u t) (q u t) U := by
    intro y hy
    change T y u t - W y u t = q u t y
    rw [same y hy,sub_sub_cancel]
  have sm : ContDiffOn ℝ ∞ (T-W) U := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro t
    exact (sample u t).smooth.congr (eq u t)
  refine ⟨sm,sm.of_le (by simp),nn,?_⟩
  intro k hk y hy
  have eqz : y = z := Set.mem_singleton_iff.mp hy
  subst y
  apply weighted_bilinear_jet_norm_le ((sm.contDiffAt (op.mem_nhds hit)).of_le (by simp))
    v.property nn
  intro u t
  have germ := (eq u t).eventuallyEq_of_mem (op.mem_nhds hit)
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa only [mul_assoc] using (sample u t).budget.2.2 k hk z (Set.mem_singleton z)

/-- Buy the true tensor after appending the secondary packet at the
original observation width. Its scalar estimates need not be small.
The separate signed quadrature discrepancy is not used here. -/
theorem sampled_normalization {m : ℕ} {v : Pos} {U : Set X} {z : X}
    (op : IsOpen U) (hit : z ∈ U)
    (T W : X → ChartForm X) (q : X → X → X → ℝ)
    (A g a : ℝ) (an : 0 ≤ A) (gp : 0 < g) (one : 1 ≤ a)
    (same : ∀ y ∈ U, ∀ u t, W y u t = T y u t - q u t y)
    (seed : ForcingJet m v U {z} (g⁻¹ • T) 1)
    (sample : ∀ u t, ForcingJet m v U {z} (q u t) (A*g*a*‖u‖*‖t‖)) :
    ForcingJet m v U {z} (((1+A)*g*a)⁻¹ • W) 1 := by
  have ap := zero_lt_one.trans_le one
  have inside : ({z}:Set X) ⊆ U := singleton_subset_iff.mpr hit
  have old : ForcingJet m v U {z} T g := by
    have raw := ForcingJet.scale op inside g seed
    rw [abs_of_pos gp,mul_one] at raw
    apply raw.congr op inside
    intro y _
    change T y = g • (g⁻¹ • T y)
    rw [smul_smul,mul_inv_cancel₀ gp.ne',one_smul]
  have fresh := sampled_tensor op hit T W q (A*g*a) (by positivity) same sample
  have out : ForcingJet m v U {z} W ((1+A)*g*a) := by
    have both := ForcingJet.sub op inside old fresh
    have charge : g+A*g*a ≤ (1+A)*g*a := by
      linarith only [mul_le_mul_of_nonneg_left one gp.le]
    apply (both.increase charge).congr op inside
    intro y _
    change W y = T y - (T y - W y)
    rw [sub_sub_cancel]
  have p : 0 < (1+A)*g*a := by positivity
  have normalized :=  ForcingJet.scale op inside ((1+A)*g*a)⁻¹ out
  rw [abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne'] at normalized
  exact normalized

local notation "Field" => QuarticMeanField n M
/-- A positive per-occupied-cell fee even for the empty atlas.
Only the positivity of the already-chosen movement entry is used. -/
theorem fourth_single_rate (N m : ℕ) (cost : NativeGridSeedCosts)
    (hp : 0 < (cost.meanMovement 2:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ((m+3:ℕ):ℝ)*((N:ℝ)*C) ≤ (cost.meanMovement 2:ℝ) := by
  let d := ((m+3:ℕ):ℝ)*(N:ℝ)
  have nn : 0 ≤ d := by unfold d; positivity
  let C := (cost.meanMovement 2:ℝ)/(1+d)
  have cp : 0<C := div_pos hp (by positivity)
  refine ⟨C,cp,?_⟩
  rw [←mul_assoc]
  have q : d ≤ 1+d := le_add_of_nonneg_left zero_le_one
  exact (mul_le_mul_of_nonneg_right q cp.le).trans_eq
    (by rw [mul_comm]; exact div_mul_cancel₀ _ (show 1+d ≠ 0 by positivity))

section Geometry
variable (A : BufferedScalarAtlas «ι» n M) (W : MixedPriceGeometry A)
 (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
/-- All prices are fixed by the original stress convention and the
fourth owner geometry, not the cell index or selected late field. -/
def fourth_geometry_cap (m : ℕ) (l r F B : ℝ) : ℝ :=
  |(returnedVelocityChartPrice (A.returnedVelocityTransition W.window W.closed W.inside (m+2)) (m+2):ℝ)*
    (normalMeanGeometryPrice n (m+2) l r F*
      ((2:ℝ)^(m+3)*(carrierObservationCutoffPrice A (m+3):ℝ))*‖normalMeanStressReader j‖)*
    (‖integerFeedbackStressRead j‖+2^(m+3)*‖integerFeedbackStressRead j‖*B)|

theorem early_common_geometry (m : ℕ) (l r F B : ℝ)
    (L : MixedPhysicalSite κ «ι» n M) (atEq : L.atlas = A) (wa : L.window = W.window)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X) (same : j₀ = j) :
    (normalMeanChartPrice L (m+2):ℝ)*
      (normalMeanGeometryPrice n (m+2) l r F*
        ((2:ℝ)^(m+3)*(carrierObservationCutoffPrice L.atlas (m+3):ℝ))*‖normalMeanStressReader j₀‖)*
      (‖integerFeedbackStressRead j₀‖+2^(m+3)*‖integerFeedbackStressRead j₀‖*B)
      ≤ fourth_geometry_cap A W j m l r F B := by
  subst A j₀
  obtain ⟨w,cl,sub⟩ := W
  dsimp only at wa
  subst w
  exact le_abs_self _
end Geometry

section Combined
variable (A : BufferedScalarAtlas «ι» n M)
  (W : MixedPriceGeometry A) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))

/-- The observer fee is a scalar fixed before any of the actual cells,
their cardinalities and the signed iterate. The cost of the full physical
chart transport is paid here, not by choosing separate coordinates in
each test. -/
def zero_observer_rate (m : ℕ) (B : ℝ) : ℝ :=
  |forcingTransitionPrice (A.returnedVelocityTransition W.window W.closed W.inside m) m *
    (2^m*(carrierObservationCutoffPrice A m:ℝ)*
    (‖normalMeanStressReader j‖*(2^m*B)))|

theorem zero_observer_release (m r : ℕ) (B B₀ : ℝ) (bn : 0 ≤ B₀) (targetCost : Pos) :
    ∃ tol old : Pos,
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (old:ℝ) →
    ∀ extra : ℝ, blockExponent r/40 ≤ extra →
    ∀ error : ℝ, 0 ≤ error → error ≤ (tol:ℝ)*h^(1/8:ℝ) →
    let bill := h^(1/8+extra)*B₀ + error
    let K := zero_observer_rate A W j m B * bill
    0 ≤ K ∧ ((Fintype.card «ι»*2^n:ℕ):ℝ)*K ≤ (targetCost:ℝ)*h^(1/8:ℝ) ∧
    ∀ (L : MixedPhysicalSite κ «ι» n M), L.atlas = A → L.window = W.window →
    ∀ (box : Finset (Fin n → ℤ)) {count : ℕ}
      (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
      (rank : Fin count → ℕ) (R : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope),
      (∀ a, (R a).stress = j) →
      ∀ a, zero_transfer_fee L box slot rank R m (fun _ ↦ bill) (fun _ ↦ B) a ≤ K := by
  have kn : 0 ≤ zero_observer_rate A W j m B := abs_nonneg _
  obtain ⟨tol,old,price⟩ := zero_early_residual r (Fintype.card «ι»*2^n) targetCost
    (zero_observer_rate A W j m B) B₀ kn bn
  refine ⟨tol,old,?_⟩
  intro h hp small prior extra gap error nn cap bill K
  have bp : 0 ≤ bill := add_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) bn) nn
  refine ⟨mul_nonneg kn bp,price h hp small prior extra gap error cap,?_⟩
  intro L he hw box count slot κₙ R stress a
  have chart : L.atlas.returnedVelocityTransition L.window L.closed L.inside m =
      A.returnedVelocityTransition W.window W.closed W.inside m := by
    subst A
    obtain ⟨w,closed,inside⟩ := W
    dsimp only at hw
    subst w
    rfl
  unfold zero_transfer_fee
  dsimp only
  rw [chart,he,stress]
  dsimp only [K,zero_observer_rate]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) bp)
  exact le_of_eq (by ring)
end Combined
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
/-- Use the literal already-selected pair. A new fourth observer width
requires no new lower solves and no new fourth-source tariff. The actual
seed keeps the full order m+depth+3; in particular, when p=depth−520+1
and depth≥520 this is exactly m+(p+1)+1+520. The sampled packet used
later is charged only at m+3, not at this higher order. -/
theorem secondary_original_measure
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
    (b₄ : Pos) (thin : (b₄:ℝ) ≤ Real.sqrt (site.amplitude^(blockExponent r))) :
    let V := s.output j β basis
    let Z := t.output j β basis
    let T := mixedFourthZeroTensor L₃ U V Z
    let g := ((L₃).amplitude^(blockExponent r))^(-3:ℝ)*(L₃).amplitude^(-((blockExponent r)/32))
    ∀ a z, z ∈ (L₃).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L₃).chart a).target ∧
      ForcingJet (quarticFeedbackSourceOrder m d₃ 2) b₄ O {z} (g⁻¹ • chartTensorField ((L₃).chart a) T.val) 1 ∧
      ForcingJet (m+3) b₄ O {z} (g⁻¹ • chartTensorField ((L₃).chart a) T.val) 1 := by
  intro V Z T g a z hz
  have grid := commonMaterialGridCap_spec (κ:=κ) (q:=q) j β basis inverse kernel cost site.atlas w₃ r m
  obtain ⟨O,opened,through,hit,purchase⟩ := MaterialGridReturn.normalized_fourth_tensor_at_coarse_width
    j β basis site phase wave r m kernelRates₀ cost box U cover s t hs ht width
      (cap.trans grid.2.2.2) many loss primary a z hz
  have unit := purchase.increase (commonMaterialGridCap_fourth_price
    (κ:=κ) (q:=q) j β basis inverse kernel cost site.atlas w₃ r m site.positive cap)
  have full : ForcingJet (quarticFeedbackSourceOrder m d₃ 2) b₄ O {z}
      (g⁻¹ • chartTensorField ((L₃).chart a) T.val) 1 := by
    refine ⟨unit.smooth,unit.smooth.of_le (by simp),zero_le_one,?_⟩
    intro i hi p hp
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b₄.property.le thin i)
      (norm_nonneg _)).trans (unit.budget.2.2 i hi p hp)
  refine ⟨O,opened,through,hit,full,full.smooth,full.smooth.of_le (by simp),zero_le_one,?_⟩
  intro i hi p hp
  have grade : i ≤ quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) 2 := by
    rw [(quarticFeedbackSourceOrder_values m (nativeGridFeedbackDepth n r)).2.2]
    omega
  exact full.budget.2.2 i grade p hp
end ReturnFamily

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
local notation "Fc₁" => (fun a ↦ L.G ∘ ((owner a).symm : X → M))
local notation "cols₁" => (fun (a : Fin count) (l : Fin (rank a)) (x : X) ↦
  (R a).frame x (EuclideanSpace.single l 1))
local notation "lev" => (⟨L.δ,Real.rpow_pos_of_pos L.positive _⟩ : Pos)

include enough in
/-- The actual changed tensor shares the old packet and its placed
cell assignment. Its displacement field is constructed afresh using
the new material response. Composite signed residuals are retained
exactly and are *not* presumed to be small here. -/
theorem secondary_grid_motion
    (U V Z W H : Weight)
    (quad : «ι» → X → X → X → ℝ) (m : ℕ)
    (e β₀ nu₀ τ A K C : ℝ) (an : 0 ≤ A) (kn : 0 ≤ K) (cp : 0 < C)
    (lp : 0 ≤ nu₀) (room : nu₀+τ < 1/40+15*e/32+7*β₀)
    (width : L.exponent = e+2*β₀)
    (cap : L.amplitude ≤ ((secondary_motion_cap e β₀ nu₀ τ A K C an kn cp room).choose:ℝ))
    (covered : ∀ c : Ix,
      (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty → ∃ a, slot a = c)
    (buffered : ∀ a, cell a ⊆ (R a).support)
    (small : (b:ℝ) ≤ 1) (fit : L.δ ≤ (b:ℝ))
    (carry : ∀ a, tsupport (L.atlas.part a) ⊆ L.window a)
    (upper lower frame B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (positive : ∀ a, 0 < lower a)
    (guards : ∀ a z, z ∈ sample a →
      normalRowEntryMap L.slope (Fc₁ a) (cols₁ a) z ∈ FirstJetClass.firstJets (upper a) (lower a)) :
    let seed := mixedFourthZeroTensor L U V Z
    let T := mixedFourthZeroTensor L U (V.appendModes W) (Z.appendModes H)
    let g₀ := (L.amplitude^e)^(-3:ℝ)*L.amplitude^(-(e/32))
    let fee := fun a ↦ (normalMeanChartPrice L (m+2):ℝ)*
      (normalMeanGeometryPrice n (m+2) (lower a) (∑ l,row a l) (frame a)*
      ((2:ℝ)^(m+3)*(carrierObservationCutoffPrice L.atlas (m+3):ℝ))*‖normalMeanStressReader (R a).stress‖)*
      (‖read₀ a‖+2^(m+3)*‖read₀ a‖*B a)
    (∀ a l, WeightedJetBound (m+3) lev (sample a)
      (normalizedNormalShapeRow L.slope (Fc₁ a) (cols₁ a l)) (row a l)) →
    (∀ a, JetBudget (m+3) lev (R a).domain (sample a) (R a).frame (frame a)) →
    (∀ a, WeightedJetBound (m+3) lev (sample a)
      (fun z ↦ metricKernelProjection ((R a).metric z) ((R a).row z)) (B a)) →
    (∀ a, fee a ≤ K * L.amplitude^(-τ)) →
    (∀ a z, z ∈ L.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
      ForcingJet (m+3) lev O {z} (g₀⁻¹ • chartTensorField (L.chart a) seed.val) 1) →
    (∀ a z, z ∈ (L.chart a).target → ∀ u t,
      chartTensorField (L.chart a) T.val z u t = chartTensorField (L.chart a) seed.val z u t - quad a u t z) →
    (∀ a z, z ∈ L.obs a → ∀ u t, ForcingJet (m+3) lev (L.chart a).target {z} (quad a u t)
      (A*g₀*L.amplitude^(-nu₀)*‖u‖*‖t‖)) →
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
  intro seed T g₀ fee rows columns projection localFee old same samples
  have hp := L.positive
  have sm := L.small
  let v : Pos := lev
  let f := 31*L.exponent/32+1/40
  let G := (L.amplitude^L.exponent)^(-3:ℝ)*L.amplitude^(-(L.exponent/32))
  let g := (1+A)*g₀*L.amplitude^(-nu₀)
  have oldp : 0 < g₀ := by unfold g₀; positivity
  have gp : 0 < g := by unfold g; positivity
  have gain := (secondary_motion_cap e β₀ nu₀ τ A K C an kn cp room).choose_spec
    L.amplitude ⟨hp,cap⟩
  have full : K*L.amplitude^(-τ)*g ≤
      C*L.amplitude^(-f)*(L.δ/Real.sqrt (L.amplitude^L.exponent))*G := by
    dsimp only [f,G,MixedPhysicalSite.δ]
    rw [width]
    exact gain
  have slack : 1 ≤ L.amplitude^(-nu₀) := by
    rw [← Real.rpow_zero L.amplitude]
    exact Real.rpow_le_rpow_of_exponent_ge hp sm (neg_nonpos.mpr lp)
  have paid a z (hz : z ∈ L.obs a) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (m+3) v O {z} (g⁻¹ • chartTensorField (L.chart a) T.val) 1 := by
    obtain ⟨O,op,hit,inside,known⟩ := old a z hz
    refine ⟨O,op,hit,inside,sampled_normalization op hit _ _ (quad a) A g₀ _ an oldp slack
      (fun y hy ↦ same a y (inside hy)) known ?_⟩
    intro u t
    have p := samples a z hz u t
    exact ⟨p.smooth.mono inside,p.budget.1.mono inside,p.budget.2⟩
  have smooth (d : OpenPartialHomeomorph M X) (hd : d ∈ maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (g⁻¹ • chartTensorField d T.val) d.target := by
    refine mixed_fourth_zero_tensor_regular L U (V.appendModes W) (Z.appendModes H) g⁻¹ ?_ d hd
    intro a z hz
    obtain ⟨O,opened,mem,_,jets⟩ := paid a z hz
    exact ⟨O,opened,mem,jets.smooth⟩
  have he (a : «ι») : L.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
  have off a (z : X) (hz : z ∈ (R a).domain) (gone : z ∉ (R a).support) :
      mass a ((owner a).symm z) = 0 :=
    (physicalGridMask_native_germ_off L o b (own a) (idx a) ((R a).inside hz)
      (fun h ↦ gone (buffered a h))).eq_of_nhds
  have point a := received_zero_cell L o b (own a) (idx a) (R a) (J:=m+2) (v:=v)
    (chartTensorField (owner a) T.val) gp (le_refl (m+3)) (smooth _ (he _)) (paid (own a))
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
      (((Fintype.card «ι»*2^n:ℕ):ℝ)*C)*L.amplitude^(-f)*
        ((v:ℝ)/Real.sqrt (L.amplitude^L.exponent))*G := by
    have whole := (mul_nonneg (mul_nonneg kn (Real.rpow_nonneg hp.le (-τ))) gp.le).trans full
    exact (received_zero_occupied L o b box enough slot rank R (fun a ↦ fee a*g)
      whole (fun a ↦ (mul_le_mul_of_nonneg_right (localFee a) gp.le).trans full) x).trans_eq (by ring)
  refine ⟨finiteNormalMean Finset.univ means,?_,?_,
    zero_cell_residual L o b box enough slot rank R T covered
      (fun a ↦ (buffered a).trans (R a).buffered) means support strain⟩
  · have narrow : L.δ ≤ Real.sqrt (L.amplitude^L.exponent) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
      exact Real.rpow_le_rpow_of_exponent_ge hp sm
        (show L.exponent*(1/2:ℝ) ≤ L.exponent by linarith only [L.exponent_nonneg])
    apply purchased_movement L means occ m L.exponent 0 f (((Fintype.card «ι»*2^n:ℕ):ℝ)*C)
      (by ring) L.exponent_nonneg le_rfl (mul_nonneg (Nat.cast_nonneg _) cp.le)
      (by unfold f; linarith) v le_rfl narrow total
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

include enough in
/-- Consume the *fresh* fourth solve without requiring the fresh secondary
letter to be present in the old quadratic forcing. The same cut is used
for each observed zero mode and the occupied nonzero spectrum; the error
is charged as a kernel action, before transport to the observation point. -/
theorem secondary_same_clock (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (sameSite : L = site.withMaterialPhases phase wave)
    (U V₀ Z₀ W H : Weight) (cover : MixedPrimaryCover L U)
    (v₂ : V₀.hasLetterOrder 2) (w₂ : W.hasLetterOrder 2)
    (z₃ : Z₀.hasLetterOrder 3) (h₃ : H.hasLetterOrder 3)
    (cost : NativeGridSeedCosts) (m : ℕ)
    (small : (b:ℝ) ≤ 1) (fit : L.δ ≤ (b:ℝ))
    (carry : ∀ a, tsupport (L.atlas.part a) ⊆ L.window a)
    (buffered : ∀ a, cell a ⊆ (R a).support)
    (B A : Fin count → ℝ) (E₁ : Fin count → X → StrongDual ℝ S)
    (projection : ∀ a, WeightedJetBound (m+3) lev (sample a)
      (fun z ↦ metricKernelProjection ((R a).metric z) ((R a).row z)) (B a))
    (paid : ∀ a, ForcingJet m lev (R a).domain (sample a) (E₁ a) (A a))
    (K : ℝ) (hp : 0 ≤ K)
    (price : ∀ a, zero_transfer_fee L box slot rank R m A B a ≤ K)
    (reserve : (((Fintype.card «ι»*2^n:ℕ):ℝ)*K) ≤ (cost.meanError 2:ℝ) * L.amplitude^(1/8:ℝ))
    (C : ℝ)
    (balance : ((m+3:ℕ):ℝ)*(((Fintype.card «ι»*2^n:ℕ):ℝ)*C) ≤ (cost.meanMovement 2:ℝ)) :
    let V := V₀.appendModes W
    let Z := Z₀.appendModes H
    let G := secondary_grid L U V₀ Z₀ W H cover v₂ w₂ z₃ h₃ o b box enough
    let T := mixedFourthZeroTensor L U V Z
    (∀ a z, z ∈ (R a).domain → ∀ s : S,
      read₀ a (chartTensorField (owner a) T.val z) ((R a).kernelPart z s) =
        E₁ a z ((R a).kernelPart z s)) →
    ∀ P : Field,
    (∀ a z, z ∈ L.obs a →
      meanObservationPrice (P.field ∘ ((L.chart a).symm : X → M)) z m L.δ ≤
        (((m+3:ℕ):ℝ)*(((Fintype.card «ι»*2^n:ℕ):ℝ)*C))*L.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ)) →
    (∀ a u t z, z ∈ (L.chart a).target →
      quarticPacketComponent (L.chart a) u t T.val z -
        quarticPacketComponent (L.chart a) u t (linearStrain (I:=IM) L.slope L.G P.field) z =
        ∑ l, zeroCellRemainder L o b box slot rank R T l (L.chart a) u t z) →
    ∀ (data : QuarticComponentData n «ι» G.count), (∀ a, G.reads data a) →
    let pricedData := { data with
      meanValue := fun _ _ ↦ (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
      meanError := fun _ _ _ ↦ (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) }
    pricedData.MeanReady site.chart site.obs (mixedLowerForcing site.demand U.weight V.weight Z.weight 2)
      site.reference site.σ site.δ m P := by
  intro V Z G T same P moving image data read pricedData
  have tests := zero_paid_kernel L o b box enough slot rank R m T lev le_rfl small fit carry
    buffered B A E₁ projection paid same K hp price (cost.meanError 2:ℝ) reserve
  subst L
  let stage := site.withMaterialPhases phase wave
  have paidMotion a z (hz : z ∈ site.obs a) :
      meanObservationPrice (P.field ∘ ((site.chart a).symm : X → M))
        z m site.δ ≤ pricedData.meanValue a z := by
    exact (moving a z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right balance (Real.rpow_nonneg site.positive.le _))
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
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

end Family

end CriticalEmbedding.Convergence.FourthPolarization
