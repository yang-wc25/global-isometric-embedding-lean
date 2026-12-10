import CriticalEmbedding.Convergence.PhysicalForcingSeedBudget
import CriticalEmbedding.Convergence.PhysicalMixedChartSources

/-! Buy one common source allowance on a whole geometric cell by
summing actual velocity slots separately at its sampling points. The
slots, their prices and their neighborhoods may change at every point.
The global pair of folded covectors remains the input to the inverse. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance pfcsDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pfcsDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance pfcsChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pfcsChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

/-- Points outside the samples lie off the closed outer body.
The same argument includes the empty sampling set. -/
theorem integerReturnInput_of_singleton_windows (T : Rows) (Ω Z K : Set X)
    (openΩ : IsOpen Ω) (closed : IsClosed K) (observed : K ⊆ Z)
    (off : ∀ y ∈ Ω, y ∉ K → T.1 y = 0 ∧ T.2 y = 0) (ell price : ℝ) (N : ℕ)
    (windows : ∀ z ∈ Z, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      IntegerReturnInput O {z} K ell N price T) :
    IntegerReturnInput Ω Z K ell N price T := by
  have smooth (y : X) (hy : y ∈ Ω) : ContDiffAt ℝ ∞ T.1 y ∧ ContDiffAt ℝ ∞ T.2 y := by
    by_cases hz : y ∈ Z
    · obtain ⟨O,op,hit,both⟩ := windows y hz
      exact ⟨both.1.contDiffAt (op.mem_nhds hit),both.2.1.contDiffAt (op.mem_nhds hit)⟩
    · let O := Ω ∩ Kᶜ
      have op : IsOpen O := openΩ.inter closed.isOpen_compl
      have hit : y ∈ O := ⟨hy,fun inside ↦ hz (observed inside)⟩
      have z₁ : EqOn T.1 (fun _ ↦ 0) O := fun x hx ↦ (off x hx.1 hx.2).1
      have z₂ : EqOn T.2 (fun _ ↦ 0) O := fun x hx ↦ (off x hx.1 hx.2).2
      have a : ContDiffOn ℝ ∞ T.1 O := contDiffOn_const.congr z₁
      have b : ContDiffOn ℝ ∞ T.2 O := contDiffOn_const.congr z₂
      exact ⟨a.contDiffAt (op.mem_nhds hit),b.contDiffAt (op.mem_nhds hit)⟩
  refine ⟨fun y hy ↦ (smooth y hy).1.contDiffWithinAt,fun y hy ↦ (smooth y hy).2.contDiffWithinAt,off,?_⟩
  intro k hk z hz
  obtain ⟨O,_op,_hit,both⟩ := windows z hz
  exact both.2.2.2 k hk z (by simp)

/-- The source chart has identity transition in every target germ.
Its two Jacobian slots cost the fixed transition price one. -/
theorem sameChart_seed_transition (e : OpenPartialHomeomorph M X) (O : Set X) (inside : O ⊆ e.target) :
    let R := (e : M → X) ∘ (e.symm : X → M)
    ContDiffOn ℝ ∞ R O ∧ MapsTo R O O ∧
    ∀ z ∈ O, R z = z ∧ ∀ k, 1 ≤ k → ‖iteratedFDeriv ℝ k R z‖ ≤ (1:ℝ)^k := by
  intro R
  have eq : EqOn R id e.target := fun _ hz ↦ e.right_inv hz
  refine ⟨contDiffOn_id.congr (fun _ hz ↦ eq (inside hz)),fun z hz ↦ ?_,?_⟩
  · change R z ∈ O
    rw [show R z = z from eq (inside hz)]
    exact hz
  intro z hz
  refine ⟨eq (inside hz),?_⟩
  intro k hk
  have germ := eq.eventuallyEq_of_mem (e.open_target.mem_nhds (inside hz))
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,one_pow]
  rcases eq_or_lt_of_le hk with e₁ | e₂
  · subst k
    rw [norm_iteratedFDeriv_one,fderiv_id]
    exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)
  · have constant : fderiv ℝ (id : X → X) = fun _ ↦ ContinuousLinearMap.id ℝ X :=
      funext fun _ ↦ fderiv_id
    calc
      _ = ‖iteratedFDeriv ℝ (k-1) (fderiv ℝ (id : X → X)) z‖ := by
        rw [norm_iteratedFDeriv_fderiv,show k-1+1 = k by omega]
      _ = 0 := by
        rw [constant,iteratedFDeriv_const_of_ne (by omega : k-1 ≠ 0) _,Pi.zero_apply,norm_zero]
      _ ≤ 1 := zero_le_one

/-- The previously purchased lower fields and their costs on a single
physical observation. Each higher weight first appears when it is used. -/
structure MixedCellPointTables («D» : Word) (L : Site) (U V Z : Weight) (i : Fin 3)
    (N : ℕ) (mask : X → ℝ) (cut primary second third : ForcingSeedRate) (τ : ℝ) (z : X) where
  patch : Set X
  openPatch : IsOpen patch
  hit : z ∈ patch
  inside : patch ⊆ «D».domain
  firstFees : Option (Fin U.weight.count) → ℝ
  secondFees : Option (Fin V.weight.count) → ℝ
  thirdFees : Option (Fin Z.weight.count) → ℝ
  cutoffFee : ℝ
  bounds :
    let ell : {t : ℝ // 0 < t} :=
      ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    let e := L.chart «D».source
    let φ := L.phase «D».source
    let «λ₀» := L.wavelength «D».source
    ForcingJet N ell patch {z} mask cutoffFee ∧ cut.Pays L.amplitude L.δ τ 0 cutoffFee ∧
    FullVelocityJetTable (WeightCarrierTable.integer U.weight U.label φ «λ₀») e N ell patch {z} firstFees ∧
    primary.Pays L.amplitude L.δ τ 0 (∑ l,firstFees l) ∧
    (1 ≤ i.val → FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label φ «λ₀») e N ell patch {z} secondFees ∧
      second.Pays L.amplitude L.δ τ 1 (∑ l,secondFees l)) ∧
    (2 ≤ i.val → FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label φ «λ₀») e N ell patch {z} thirdFees ∧
      third.Pays L.amplitude L.δ τ 2 (∑ l,thirdFees l))

/-- Elect a positive price before reading any of the pointwise active
lists. The rows still use the original global positions and material phases. -/
def MixedIntegerWord.prepaidMaterialCell («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site)
    (U V Z : Weight) (i : Fin 3) (mask : X → ℝ) (N : ℕ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) : Word :=
  let rate := foldedPhysicalSeedRate j N 1 cut primary second third i
  { «D».withFoldedSource j L U V Z i mask with seed := rate.positiveRate.value L.amplitude L.δ τ i.val }

/-- Both folded stress duals of the actual cell at the common stage
price, assembled from prices on individual sampling points. -/
theorem MixedIntegerWord.prepaidMaterialCell_input («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (L : Site) (U V Z : Weight) (i : Fin 3) (N : ℕ) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (openΩ : IsOpen «D».domain) (inside : «D».domain ⊆ (L.chart «D».source).target)
    (closed : IsClosed «D».outerBody) (observed : «D».outerBody ⊆ «D».samples)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) (width : L.amplitude^«D».exponent ≤ 1)
    (tables : ∀ z ∈ «D».samples, MixedCellPointTables «D» L U V Z i N mask cut primary second third τ z) :
    let out := «D».prepaidMaterialCell j L U V Z i mask N cut primary second third τ
    let rate := foldedPhysicalSeedRate j N 1 cut primary second third i
    0 < out.seed ∧ IntegerReturnInput out.domain out.samples out.outerBody
      (Real.sqrt (L.amplitude^out.exponent)) N out.seed out.forcing ∧
    ∀ base : MixedStageRates, let c := rate.stageRates base τ
      out.seed = (c.seed:ℝ)*L.amplitude^(-c.seedLoss)*L.δ^(-3*(i.val:ℝ)/2) := by
  intro out rate
  let e := L.chart «D».source
  let φ := L.phase «D».source
  let «λ₀» := L.wavelength «D».source
  let ku := U.carriers φ «λ₀»
  let kv := V.carriers φ «λ₀»
  let kz := Z.carriers φ «λ₀»
  let ell : {t : ℝ // 0 < t} :=
    ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  have one : (ell:ℝ) ≤ 1 := by simpa [ell] using Real.sqrt_le_sqrt width
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have allowance := rate.positiveRate_spec (τ := τ) L.positive dp i.val
  refine ⟨allowance.1,?_,?_⟩
  · apply integerReturnInput_of_singleton_windows out.forcing «D».domain «D».samples «D».outerBody openΩ closed observed
    · intro y hy outside
      simp only [out,prepaidMaterialCell,withFoldedSource,quarticFoldedSourceRows,off y hy outside,zero_smul,and_self]
    · intro z hz
      let v := tables z hz
      obtain ⟨maskJet,maskFee,a,aFee,b,c⟩ := v.bounds
      have self := sameChart_seed_transition e v.patch (v.inside.trans inside)
      let R := (e : M → X) ∘ (e.symm : X → M)
      have im : R '' ({z}:Set X) = {z} := by rw [Set.image_singleton]; dsimp only [R]; rw [(self.2.2 z v.hit).1]
      have sing : ({z}:Set X) ⊆ v.patch := Set.singleton_subset_iff.2 v.hit
      have paid := quarticFoldedSourceRows_prepaid_seed j ku kv kz e e «D».label i mask N ell one
        v.patch v.patch {z} «D».outerBody v.openPatch v.openPatch sing v.firstFees v.secondFees v.thirdFees 1 v.cutoffFee
        maskJet (fun y hy ↦ off y (v.inside hy)) cut primary second third L.positive L.small dp hτ maskFee
        self.1 self.2.1 (fun y hy k k1 _ ↦ (self.2.2 y (sing hy)).2 k k1)
        (by change FullVelocityJetTable _ e N ell v.patch (R '' {z}) _; rw [im]; exact a) aFee
        (fun hi ↦ ⟨by change FullVelocityJetTable _ e N ell v.patch (R '' {z}) _; rw [im]; exact (b hi).1,(b hi).2⟩)
        (fun hi ↦ ⟨by change FullVelocityJetTable _ e N ell v.patch (R '' {z}) _; rw [im]; exact (c hi).1,(c hi).2⟩)
      have realCost := paid.1
      have cap := paid.2.bound.trans allowance.2
      exact ⟨v.patch,v.openPatch,v.hit,realCost.1,realCost.2.1,realCost.2.2.1,fun k hk y hy ↦
        ⟨(realCost.2.2.2 k hk y hy).1.trans cap,(realCost.2.2.2 k hk y hy).2.trans cap⟩⟩
  · intro base
    change (rate.positiveRate.coefficient:ℝ)*L.amplitude^(-(rate.loss:ℝ)*τ)*L.δ^(-3*(i.val:ℝ)/2) = _
    dsimp only [ForcingSeedRate.stageRates]
    rw [neg_mul]

section Stage
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]

/-- The geometric blank uses a fixed unit price. Replacing its two
fields and its price by the purchased covectors preserves each actual
phase, determinant, shape and center of the original geometric inverse. -/
theorem MixedIntegerWord.prepaidMaterialCell_geometry («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (L : Site) (R : MixedInverseRates) (U V Z : Weight) (i : Fin 3) (N : ℕ) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (shape : R.words j β basis ({«D».blank with seed := 1} : Word) (L.chart «D».source) L.G L.slope L.amplitude N)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) (width : L.amplitude^«D».exponent ≤ 1)
    (tables : ∀ z ∈ «D».samples, MixedCellPointTables «D» L U V Z i N mask cut primary second third τ z) :
    let W := «D».prepaidMaterialCell j L U V Z i mask N cut primary second third τ
    R.words j β basis W (L.chart «D».source) L.G L.slope L.amplitude N := by
  intro W
  have receipt := «D».prepaidMaterialCell_input j L U V Z i N mask cut primary second third τ hτ
    shape.openDomain shape.inChart shape.compact.isClosed shape.sampledBody off width tables
  exact { shape with seed_pos := receipt.1, input := receipt.2.1 }

/-- Restrict the expensive old-weight tables to sample points on the
true closed support of the current mask. The original sources and the
original full sampling set are preserved. At an unsampled exterior
germ both stress duals vanish with all their derivatives. -/
theorem MixedIntegerWord.prepaid_input_on_mask («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (L : Site) (A B C : Weight) (i : Fin 3) (N : ℕ) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (openΩ : IsOpen «D».domain) (inChart : «D».domain ⊆ (L.chart «D».source).target)
    (closed : IsClosed «D».outerBody) (sample : «D».outerBody ⊆ «D».samples)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) (unitWidth : L.amplitude^«D».exponent ≤ 1)
    (tables : ∀ z ∈ «D».samples ∩ tsupport mask,
      MixedCellPointTables «D» L A B C i N mask cut primary second third τ z) :
    let W := «D».prepaidMaterialCell j L A B C i mask N cut primary second third τ
    0 < W.seed ∧ IntegerReturnInput «D».domain «D».samples «D».outerBody
      (Real.sqrt (L.amplitude^«D».exponent)) N W.seed W.forcing := by
  intro W
  let small := {«D» with samples := «D».samples ∩ tsupport mask,outerBody := «D».outerBody ∩ tsupport mask}
  have vanish (y : X) (hy : y ∉ tsupport mask) : mask y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
  have offSmall (y : X) (hy : y ∈ «D».domain) (out : y ∉ small.outerBody) : mask y = 0 := by
    by_cases hm : y ∈ tsupport mask
    · exact off y hy (fun h ↦ out ⟨h,hm⟩)
    · exact vanish y hm
  have smallTables (z : X) (hz : z ∈ small.samples) :
      MixedCellPointTables small L A B C i N mask cut primary second third τ z := by
    let t := tables z hz
    exact ⟨t.patch,t.openPatch,t.hit,t.inside,t.firstFees,t.secondFees,t.thirdFees,t.cutoffFee,t.bounds⟩
  have purchase := small.prepaidMaterialCell_input j L A B C i N mask cut primary second third τ hτ
    openΩ inChart (closed.inter (isClosed_tsupport mask)) (fun _ h ↦ ⟨sample h.1,h.2⟩) offSmall unitWidth smallTables
  have inner : IntegerReturnInput «D».domain («D».samples ∩ tsupport mask) («D».outerBody ∩ tsupport mask)
      (Real.sqrt (L.amplitude^«D».exponent)) N W.seed W.forcing := purchase.2.1
  have pos : 0 < W.seed := purchase.1
  refine ⟨pos,inner.1,inner.2.1,fun y hy outside ↦ inner.2.2.1 y hy (fun h ↦ outside h.1),?_⟩
  intro t ht z hz
  by_cases active : z ∈ tsupport mask
  · exact inner.2.2.2 t ht z ⟨hz,active⟩
  · let O := (tsupport mask)ᶜ
    have openO : IsOpen O := (isClosed_tsupport mask).isOpen_compl
    have owns : ({z}:Set X) ⊆ O := Set.singleton_subset_iff.2 active
    have gone (y : X) (hy : y ∈ O) : W.forcing.1 y = 0 ∧ W.forcing.2 y = 0 := by
      simp only [W,prepaidMaterialCell,withFoldedSource,quarticFoldedSourceRows,vanish y hy,zero_smul,and_self]
    let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    have zero := ForcingJet.zero (V := StrongDual ℝ S) (N := N) (ell := ell) (U := O) (Z := {z})
    have first : ForcingJet N ell O {z} W.forcing.1 0 := zero.congr openO owns (fun y hy ↦ (gone y hy).1)
    have second : ForcingJet N ell O {z} W.forcing.2 0 := zero.congr openO owns (fun y hy ↦ (gone y hy).2)
    exact ⟨(first.budget.2.2 t ht z (by simp)).trans pos.le,(second.budget.2.2 t ht z (by simp)).trans pos.le⟩

/-- The numeric seed of a material cell is fixed before reading the
old weights, including at points where its mask vanishes. -/
theorem MixedIntegerWord.prepaidMaterialCell_seed_value («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (L : Site) (A B C : Weight) (i : Fin 3) (N : ℕ) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (base : MixedStageRates) :
    let rate := foldedPhysicalSeedRate j N 1 cut primary second third i
    let out := «D».prepaidMaterialCell j L A B C i mask N cut primary second third τ
    let c := rate.stageRates base τ
    out.seed = (c.seed:ℝ)*L.amplitude^(-c.seedLoss)*L.δ^(-3*(i.val:ℝ)/2) := by
  intro rate out c
  change (rate.positiveRate.coefficient:ℝ)*L.amplitude^(-(rate.loss:ℝ)*τ)*L.δ^(-3*(i.val:ℝ)/2) = _
  dsimp only [c,ForcingSeedRate.stageRates]
  rw [neg_mul]

/-- Price the complete original word using the two true covectors
furnished by the masked singleton input. No earlier velocity is read
outside the closed support of the present partition function. -/
theorem MixedIntegerWord.prepaid_geometry_of_mask_samples («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (L : Site) (R : MixedInverseRates) (A B C : Weight) (i : Fin 3) (N : ℕ) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (shape : R.words j β basis ({«D».blank with seed := 1} : Word) (L.chart «D».source) L.G L.slope L.amplitude N)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) (unitWidth : L.amplitude^«D».exponent ≤ 1)
    (tables : ∀ z ∈ «D».samples ∩ tsupport mask, MixedCellPointTables «D» L A B C i N mask cut primary second third τ z) :
    let W := «D».prepaidMaterialCell j L A B C i mask N cut primary second third τ
    R.words j β basis W (L.chart «D».source) L.G L.slope L.amplitude N := by
  intro W
  have receipt := «D».prepaid_input_on_mask j L A B C i N mask cut primary second third τ hτ
    shape.openDomain shape.inChart shape.compact.isClosed shape.sampledBody off unitWidth tables
  exact {shape with seed_pos := receipt.1,input := receipt.2}

/-- The geometric unit blank keeps its original outer buffer. If the
mask support is in the observation set, all of the later word's old
velocity tables are now requested only at genuine observations. -/
theorem MixedIntegerWord.prepaid_geometry_on_mask («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (L : Site) (R : MixedInverseRates) (A B C : Weight) (i : Fin 3) (N : ℕ) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (shape : R.words j β basis ({«D».blank with seed := 1} : Word) (L.chart «D».source) L.G L.slope L.amplitude N)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) (unitWidth : L.amplitude^«D».exponent ≤ 1)
    (inObservation : «D».samples ∩ tsupport mask ⊆ L.obs «D».source)
    (tables : ∀ z ∈ «D».samples, z ∈ L.obs «D».source → MixedCellPointTables «D» L A B C i N mask cut primary second third τ z) :
    let W := «D».prepaidMaterialCell j L A B C i mask N cut primary second third τ
    R.words j β basis W (L.chart «D».source) L.G L.slope L.amplitude N := by
  exact «D».prepaid_geometry_of_mask_samples j β basis L R A B C i N mask cut primary second third τ hτ
    shape off unitWidth (fun z hz ↦ tables z hz.1 (inObservation hz))

/-- Each constructed word is observed with its two native Jacobians
in every chart, using the global material phase chosen for the cell. -/
theorem MixedIntegerWord.prepaidMaterialCell_reads («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (site : Site) (phase : κ → M → ℝ) («λ₀» : κ → ℝ) (U V Z : Weight)
    (i : Fin 3) (N : ℕ) (mask : X → ℝ) (cut primary second third : ForcingSeedRate) (τ : ℝ)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases phase «λ₀»
    let W := «D».prepaidMaterialCell j L U V Z i mask N cut primary second third τ
    ∀ b, W.reads j (L.chart W.source) (L.chart b) mask (L.forcing U V Z i b) :=
  «D».withFoldedSource_reads j site phase «λ₀» U V Z i mask inside

/-- The distinct cut count can be paid before the source support is
computed. Any active folded character belongs to its original outer
body at the same physical observation. -/
theorem activeIntegerPacketModes_image_mono {N : ℕ} {Cut : Type*} [DecidableEq Cut]
    (chart : «ι» → OpenPartialHomeomorph M X) (s : Fin N → «ι») (K K' : Fin N → Set X)
    (small : ∀ a, K a ⊆ K' a) (cut : Fin N → Cut) (b : «ι») (z : X) :
    ((activeIntegerPacketModes chart s K b z).image cut).card ≤
      ((activeIntegerPacketModes chart s K' b z).image cut).card := by
  classical
  apply Finset.card_le_card
  apply Finset.image_mono
  intro a ha
  have test : (chart b).symm z ∈ (chart (s a)).symm '' K a := by
    simpa only [activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and] using ha
  change a ∈ Finset.univ.filter _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.image_mono (small a) test⟩

/-- The output has the prescribed per-weight seed price, while all the
fields for the Fourier mean act on the same paid word positions. Point
tables belong only to old weights. Counts below concern the original
geometric cut cells and do not depend on the new source supports. -/
def mixedStageInput_of_prepaid_cell_samples {Cut : Type*} [DecidableEq Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : κ → M → ℝ) (wavelength : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth : ℕ) (U V Z : Weight) (i : Fin 3)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wavelength) U)
    (N : ℕ) (cells : Fin N → Word) (cutIndex : Fin N → Cut) (mask : Fin N → X → ℝ)
    (unique : Function.Injective (fun a ↦ (cutIndex a,(cells a).label)))
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) :
    let L := site.withMaterialPhases phase wavelength
    let order := m+3+depth
    let rate := foldedPhysicalSeedRate j order 1 cut primary second third i
    let c := rate.stageRates base τ
    let W := fun a ↦ (cells a).prepaidMaterialCell j L U V Z i (mask a) order cut primary second third τ
    (∀ a, R.words j β basis ({(cells a).blank with seed := 1} : Word)
      (L.chart (cells a).source) L.G L.slope L.amplitude order) →
    (∀ a y, y ∈ (cells a).domain → y ∉ (cells a).outerBody → mask a y = 0) →
    (∀ a z, z ∈ (cells a).samples → MixedCellPointTables (cells a) L U V Z i order (mask a) cut primary second third τ z) →
    (∀ a, (L.chart (cells a).source).symm '' (cells a).outerBody ⊆ L.window (cells a).source) →
    (∀ a, let w := L.amplitude^(cells a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (cells a).determinant ∧ L.δ^(1/2:ℝ) ≤ base.determinant*(cells a).determinant ∧
      w/(Real.sqrt w*(cells a).determinant) ≤ base.determinant*L.amplitude^base.gap) →
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    3 ≤ base.gap*((depth+1:ℕ):ℝ) → fees.1*((base.determinant:ℝ)*L.amplitude^base.gap) ≤ 1 →
    base.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+(rate.loss:ℝ)*τ ≤ 1/40 →
    (∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart (fun a ↦ (cells a).source) (fun a ↦ (cells a).outerBody) b z).image cutIndex).card:ℝ) ≤
        (base.cut:ℝ)*L.amplitude^(-base.cutLoss)) →
    ∀ (nMean : ℕ) (P : Fin nMean → QuarticMeanField n M) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ),
    let data := mixedComponentData W j L.chart depth m L.slope L.amplitude fees.1 fees.2 (L.transition m) L.δ meanValue meanError
    (∀ b z, z ∈ L.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ P).field ∘ ((L.chart b).symm : X → M)) z m L.δ ≤ meanValue b z) →
    FourierMeanErrorBounds (mixedChartSelection L.demand U V Z L.phase L.wavelength i) data
      L.chart L.obs L.G L.slope L.δ m Finset.univ P →
    (∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude)^(i.succ.val+1)*meanValue b z ≤
      base.meanMovement*(L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2))) →
    (∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*meanError b z k ≤
      base.meanError*L.amplitude^(2+1/8:ℝ)) →
    MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U V Z i cover := by
  intro L order rate c W shape off point inside band fees deep gain reserve count nMean P meanValue meanError data upper book move err
  have geometry (a : Fin N) := (cells a).prepaidMaterialCell_geometry j β basis L R U V Z i order
    (mask a) cut primary second third τ hτ (shape a) (off a) (band a).2.1 (point a)
  refine ⟨N,W,cutIndex,unique,mask,?_,geometry,inside,band,deep,gain,reserve,?_,?_,
    nMean,P,meanValue,meanError,upper,book,move,err⟩
  · intro b a
    exact (cells a).prepaidMaterialCell_reads j site phase wavelength U V Z i order (mask a)
      cut primary second third τ (shape a).inChart b
  · intro a
    have paid := (cells a).prepaidMaterialCell_input j L U V Z i order (mask a)
      cut primary second third τ hτ (shape a).openDomain (shape a).inChart (shape a).compact.isClosed
      (shape a).sampledBody (off a) (band a).2.1 (point a)
    exact (paid.2.2 base).le
  · intro b z hz
    have sub (a : Fin N) : (W a).body ⊆ (cells a).outerBody :=
      mixedWordBody_subset (W a).forcing (geometry a).compact.isClosed (geometry a).input.2.2.1
    have small := activeIntegerPacketModes_image_mono L.chart (fun a ↦ (cells a).source) _ _ sub cutIndex b z
    have upperCount :
        (((activeIntegerPacketModes L.chart (fun a ↦ (cells a).source) (fun a ↦ (W a).body) b z).image cutIndex).card:ℝ) ≤
          (((activeIntegerPacketModes L.chart (fun a ↦ (cells a).source) (fun a ↦ (cells a).outerBody) b z).image cutIndex).card:ℝ) := by
      exact_mod_cast small
    exact upperCount.trans (count b z hz)

end Stage

/-- Restrict only the open smoothness neighborhood. The prices of all
sampled derivatives are unchanged. -/
theorem ForcingJet.restrict_domain {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {N : ℕ} {ell : {s : ℝ // 0 < s}} {U V Z : Set X} {f : X → A} {p : ℝ}
    (h : ForcingJet N ell U Z f p) (sub : V ⊆ U) : ForcingJet N ell V Z f p :=
  ⟨h.smooth.mono sub,h.budget.1.mono sub,h.budget.2⟩

/-- The entire continuous linear pair vanishes off the two physical
position supports even if its character is repeated or has zero phase. -/
theorem fullIntegerVelocityOperators_zero_off_positions {W : QuarticWeight n M}
    (tab : WeightCarrierTable W) (e : OpenPartialHomeomorph M X) (z : X) (a : Fin W.count)
    (r : e.symm z ∉ tsupport (W.realField a)) (i : e.symm z ∉ tsupport (W.imagField a)) :
    fullIntegerVelocityOperators tab e z (some a) = 0 := by
  let I := 𝓘(ℝ,E n)
  let IY := 𝓘(ℝ,E (criticalDim n))
  have zeroVel (f : M → E (criticalDim n)) (off : e.symm z ∉ tsupport f) :
      actualVelocity (I := 𝓘(ℝ,E n)) f (e.symm z) = 0 := by
    have germ : f =ᶠ[nhds (e.symm z)] (fun _ ↦ (0 : E (criticalDim n))) :=
      notMem_tsupport_iff_eventuallyEq.mp off
    change mfderiv I IY f (e.symm z) = 0
    rw [germ.mfderiv_eq (I := I) (I' := IY)]
    simp
  simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot]
  rw [zeroVel _ r,zeroVel _ i]
  exact Prod.ext (by ext v; simp) (by ext v; simp)

/-- Price the active physical positions at the observation, and give
every inactive position price zero using its two actual support germs.
The active summands may originally have distinct smoothness neighborhoods. -/
theorem exists_singleton_fullVelocityJetTable {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z : X) (target : z ∈ e.target)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (U : Set X) (op : IsOpen U) (inU : z ∈ U)
    (active : Finset (Fin W.count)) (cost : Fin W.count → ℝ) (mean : ℝ)
    (off : ∀ i, i ∉ active → e.symm z ∉ tsupport (W.realField i) ∪ tsupport (W.imagField i))
    (zeroSlot : ForcingJet N ell U {z} (fun y ↦ (fullIntegerVelocityOperators tab e y none).1) mean ∧
      ForcingJet N ell U {z} (fun y ↦ (fullIntegerVelocityOperators tab e y none).2) mean)
    (present : ∀ i ∈ active, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N ell O {z} (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).1) (cost i) ∧
      ForcingJet N ell O {z} (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).2) (cost i)) :
    let fees := Option.elim' mean (fun i ↦ if i ∈ active then cost i else 0)
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ FullVelocityJetTable tab e N ell O {z} fees := by
  classical
  intro fees
  let price := fun i ↦ if i ∈ active then cost i else 0
  have patches (i : Fin W.count) : ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N ell O {z} (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).1) (price i) ∧
      ForcingJet N ell O {z} (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).2) (price i) := by
    by_cases hi : i ∈ active
    · simpa only [price,if_pos hi] using present i hi
    · let B := tsupport (W.realField i) ∪ tsupport (W.imagField i)
      have closed : IsClosed B := (isClosed_tsupport _).union (isClosed_tsupport _)
      have «near» := e.continuousAt_symm target (closed.isOpen_compl.mem_nhds (off i hi))
      obtain ⟨O,sub,openO,hit⟩ := mem_nhds_iff.mp «near»
      have both (y : X) (hy : y ∈ O) : fullIntegerVelocityOperators tab e y (some i) = 0 :=
        fullIntegerVelocityOperators_zero_off_positions tab e y i
          (fun hr ↦ sub hy (Or.inl hr)) (fun hm ↦ sub hy (Or.inr hm))
      have hz : ({z}:Set X) ⊆ O := Set.singleton_subset_iff.2 hit
      rw [show price i = 0 by simp [price,hi]]
      exact ⟨O,openO,hit,ForcingJet.congr openO hz ForcingJet.zero (fun y hy ↦ congrArg Prod.fst (both y hy)),
        ForcingJet.congr openO hz ForcingJet.zero (fun y hy ↦ congrArg Prod.snd (both y hy))⟩
  choose P openP memP bound using patches
  let O := U ∩ ⋂ i, P i
  have openO : IsOpen O := op.inter (isOpen_iInter_of_finite openP)
  have hit : z ∈ O := ⟨inU,Set.mem_iInter.mpr memP⟩
  have sub : O ⊆ U := fun _ hy ↦ hy.1
  have subP (i : Fin W.count) : O ⊆ P i := fun _ hy ↦ Set.mem_iInter.mp hy.2 i
  refine ⟨O,openO,hit,sub,?_⟩
  exact fullVelocityJetTable_of_slots tab e N ell O {z} mean price
    ⟨zeroSlot.1.restrict_domain sub,zeroSlot.2.restrict_domain sub⟩
    (fun i ↦ ⟨(bound i).1.restrict_domain (subP i),(bound i).2.restrict_domain (subP i)⟩)

/-- Read an already paid singleton complete table on any smaller
neighborhood around the same point. -/
theorem fullVelocityJetTable_restrict_domain {W : QuarticWeight n M} {tab : WeightCarrierTable W}
    {e : OpenPartialHomeomorph M X} {N : ℕ} {ell : {s : ℝ // 0 < s}} {U O Z : Set X}
    {price : Option (Fin W.count) → ℝ} (table : FullVelocityJetTable tab e N ell U Z price)
    (sub : O ⊆ U) : FullVelocityJetTable tab e N ell O Z price :=
  fun i ↦ ⟨(table i).1.restrict_domain sub,(table i).2.restrict_domain sub⟩

/-- A word observed at a point is charged by the actual active
cut-character pairs, not by the total global packet count. The returned
table and its sum use the same zero-extended list of individual fees. -/
theorem exists_mixed_active_velocity_window {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    {Cut : Type*} [DecidableEq Cut] (e : OpenPartialHomeomorph M X) (z : X) (target : z ∈ e.target)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (U : Set X) (op : IsOpen U) (inU : z ∈ U)
    (active : Finset (Fin W.count)) (cells : Finset Cut) (cut : Fin W.count → Cut)
    (label : Fin W.count → κ →₀ ℤ) (P : Finset κ) (degree r : ℕ)
    (native cost : Fin W.count → ℝ) (mean : ℝ)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (primary pieces word meanRate : ForcingSeedRate) (T : ℝ≥0)
    (many : primary.Pays h δ τ 0 (P.card:ℝ)) (held : pieces.Pays h δ τ 0 (cells.card:ℝ))
    (inCut : ∀ i ∈ active, cut i ∈ cells) (support : ∀ i ∈ active, label i ∈ integerPrimaryWords P degree)
    (unique : Set.InjOn (fun i ↦ (cut i,label i)) (active:Set (Fin W.count)))
    (nativePaid : ∀ i ∈ active, word.Pays h δ τ r (native i))
    (chartFee : ∀ i ∈ active, 0 ≤ cost i ∧ cost i ≤ (T:ℝ)*native i)
    (meanPaid : meanRate.Pays h δ τ r mean)
    (off : ∀ i, i ∉ active → e.symm z ∉ tsupport (W.realField i) ∪ tsupport (W.imagField i))
    (meanJet : ForcingJet N ell U {z} (fun y ↦ (fullIntegerVelocityOperators tab e y none).1) mean ∧
      ForcingJet N ell U {z} (fun y ↦ (fullIntegerVelocityOperators tab e y none).2) mean)
    (present : ∀ i ∈ active, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N ell O {z} (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).1) (cost i) ∧
      ForcingJet N ell O {z} (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).2) (cost i)) :
    let fees := Option.elim' mean (fun i ↦ if i ∈ active then cost i else 0)
    let rate := meanRate.plus (mixedActiveSeedRate degree primary pieces ((ForcingSeedRate.fixed T).times word))
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧
      FullVelocityJetTable tab e N ell O {z} fees ∧ rate.Pays h δ τ r (∑ l,fees l) := by
  intro fees rate
  obtain ⟨O,openO,hit,inside,table⟩ :=
    exists_singleton_fullVelocityJetTable tab e z target N ell U op inU active cost mean off meanJet present
  refine ⟨O,openO,hit,inside,table,?_⟩
  apply forcingSeed_observed_mixed_weight_mass active cells cut label P degree r fees native hh small hδ hτ
    primary pieces word meanRate T many held inCut support unique nativePaid
  · intro i hi
    simpa only [fees,Option.elim',if_pos hi] using chartFee i hi
  · intro i hi
    simp [fees,hi]
  · exact meanPaid

/-- Combine independent local patches for the cutoff and each needed
older weight. A future weight receives the empty fee list and has no
jet obligation. The intersection is finite and still contains the
original sampling point of the geometric cell. -/
theorem nonempty_mixedCellPointTables_of_windows («D» : Word) (L : Site) (U V Z : Weight)
    (i : Fin 3) (N : ℕ) (mask : X → ℝ) (cut primary second third : ForcingSeedRate) (τ : ℝ) (z : X)
    (O : Set X) (op : IsOpen O) (hit : z ∈ O) (inside : O ⊆ «D».domain) (P : ℝ) :
    let ell : {s : ℝ // 0 < s} :=
      ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    let window := fun (W : Weight) (r : ℕ) (rate : ForcingSeedRate) (enabled : Prop) ↦
      ∃ T : Set X, ∃ fees : Option (Fin W.weight.count) → ℝ, IsOpen T ∧ z ∈ T ∧
        (enabled → FullVelocityJetTable
          (WeightCarrierTable.integer W.weight W.label (L.phase «D».source) (L.wavelength «D».source))
          (L.chart «D».source) N ell T {z} fees ∧ rate.Pays L.amplitude L.δ τ r (∑ l,fees l))
    ForcingJet N ell O {z} mask P → cut.Pays L.amplitude L.δ τ 0 P →
    window U 0 primary True → (1 ≤ i.val → window V 1 second True) → (2 ≤ i.val → window Z 2 third True) →
    Nonempty (MixedCellPointTables «D» L U V Z i N mask cut primary second third τ z) := by
  intro ell window maskJet maskFee u v w
  have elect (W : Weight) (r : ℕ) (rate : ForcingSeedRate) (enabled : Prop)
      (use : enabled → window W r rate True) : window W r rate enabled := by
    by_cases flag : enabled
    · obtain ⟨T,fees,openT,zT,paid⟩ := use flag
      exact ⟨T,fees,openT,zT,fun _ ↦ paid trivial⟩
    · exact ⟨Set.univ,fun _ ↦ 0,isOpen_univ,Set.mem_univ _,fun h ↦ (flag h).elim⟩
  obtain ⟨T₁,p,op₁,hit₁,paid₁⟩ := u
  obtain ⟨T₂,q,op₂,hit₂,paid₂⟩ := elect V 1 second (1 ≤ i.val) v
  obtain ⟨T₃,t,op₃,hit₃,paid₃⟩ := elect Z 2 third (2 ≤ i.val) w
  let patch := O ∩ (T₁ ∩ (T₂ ∩ T₃))
  have patchOpen : IsOpen patch := op.inter (op₁.inter (op₂.inter op₃))
  have patchHit : z ∈ patch := ⟨hit,hit₁,hit₂,hit₃⟩
  have g₀ : patch ⊆ O := fun _ h ↦ h.1
  have g₁ : patch ⊆ T₁ := fun _ h ↦ h.2.1
  have g₂ : patch ⊆ T₂ := fun _ h ↦ h.2.2.1
  have g₃ : patch ⊆ T₃ := fun _ h ↦ h.2.2.2
  exact ⟨⟨patch,patchOpen,patchHit,g₀.trans inside,p,q,t,P,maskJet.restrict_domain g₀,maskFee,
    fullVelocityJetTable_restrict_domain (paid₁ trivial).1 g₁,(paid₁ trivial).2,
    fun h ↦ ⟨fullVelocityJetTable_restrict_domain (paid₂ h).1 g₂,(paid₂ h).2⟩,
    fun h ↦ ⟨fullVelocityJetTable_restrict_domain (paid₃ h).1 g₃,(paid₃ h).2⟩⟩⟩

#print axioms MixedIntegerWord.prepaid_input_on_mask
#print axioms MixedIntegerWord.prepaid_geometry_on_mask
#print axioms MixedIntegerWord.prepaid_geometry_of_mask_samples
#print axioms mixedStageInput_of_prepaid_cell_samples
#print axioms MixedIntegerWord.prepaidMaterialCell_input
#print axioms MixedIntegerWord.prepaidMaterialCell_geometry
#print axioms exists_mixed_active_velocity_window
#print axioms nonempty_mixedCellPointTables_of_windows
#print axioms exists_singleton_fullVelocityJetTable
#print axioms integerReturnInput_of_singleton_windows
end CriticalEmbedding.Convergence
end
