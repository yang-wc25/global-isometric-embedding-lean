import CriticalEmbedding.Feedback.SpatialSamplingTariff

/-! The local multiplicity pays for the charts and material channels
meeting a physical observation. The angular slot and spatial lattice
index of every closed body are counted separately. -/

noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Smoothing Correction.Phase1 Correction.IntegerCarriers

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- An actual growing cutoff with physical width d, measured on
the finer lattice d h^β, costs 2 h^(-2β) in grid coordinates. -/
theorem scaled_cutoff_grid_displacement
    (χ : CriticalEmbedding.E n → ℝ) (origin : CriticalEmbedding.E n)
    (d mesh : {v : ℝ // 0 < v}) (index : Fin n → ℤ)
    {h β : ℝ} (hp : 0 < h) (grid : (mesh:ℝ) = (d:ℝ)*h^β)
    (support : ∀ y ∈ tsupport χ, ∀ k, |y k| ≤ 2) :
    ∀ y ∈ primaryCutoffBody (fun z ↦ χ (h^β • z)) (nativeGridCenter origin mesh index) d, ∀ k,
      |(y-nativeGridCenter origin mesh index) k| ≤ (mesh:ℝ)*(2*h^(-(β+β))) := by
  have cut := growing_primary_cutoff_radius χ 2 1 (by simpa using support) (τ:=β) hp
  have paid := primaryCutoffBody_fine_grid_halo
    (fun z ↦ χ (h^(((1:ℝ≥0):ℝ)*β) • z)) origin d mesh index 2 1 1 (τ:=β) hp
    (by simpa using grid) cut
  simpa only [NNReal.coe_one,NNReal.coe_ofNat,one_mul,neg_mul,add_mul] using paid

/-- Only locally present material tags enter this bound. In particular
a late finite spatial truncation or the total number of patches used to
cover the manifold need not be bounded in advance. -/
theorem active_at_placed_cutoffs
    (L : MixedPhysicalSite κ idx n M) {N : ℕ}
    (source : Fin N → idx) (body : Fin N → Set (CriticalEmbedding.E n))
    {Tag : Type*} {nodes tags : ℕ} (tag : Fin N → Tag) (slot : Fin N → Fin nodes)
    (index : Fin N → Fin n → ℤ) (unique : Injective (fun a ↦ ((tag a,slot a),index a)))
    (owner : Tag → idx) (same : ∀ a, source a = owner (tag a))
    (origin : Tag → CriticalEmbedding.E n) (mesh : Tag → {v : ℝ // 0 < v})
    (width : Fin N → {v : ℝ // 0 < v}) (β : ℝ)
    (grid : ∀ a, (mesh (tag a):ℝ) = (width a:ℝ)*L.amplitude^β)
    (χ : Fin N → CriticalEmbedding.E n → ℝ)
    (support : ∀ a, ∀ y ∈ tsupport (χ a), ∀ k, |y k| ≤ 2)
    (placed : ∀ a, body a ⊆ primaryCutoffBody (fun z ↦ χ a (L.amplitude^β • z))
      (nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) (width a))
    (target : ∀ a, body a ⊆ (L.chart (source a)).target)
    (b : idx) (z : CriticalEmbedding.E n)
    (labels : Finset Tag) (size : labels.card ≤ tags)
    (hit : ∀ a, (L.chart b).symm z ∈ (L.chart (source a)).symm '' body a → tag a ∈ labels) :
    ((activeIntegerPacketModes L.chart source body b z).card:ℝ) ≤
      ((tags*nodes:ℕ):ℝ)*(2*(2*L.amplitude^(-(β+β)))+5)^n := by
  classical
  let active := activeIntegerPacketModes L.chart source body b z
  have live (a : ↥active) : (L.chart b).symm z ∈ (L.chart (source a)).symm '' body a :=
    (Finset.mem_filter.mp a.property).2
  let code : ↥active → ↥labels × Fin nodes := fun a ↦ (⟨tag a,hit a (live a)⟩,slot a)
  let lattice : ↥active → Fin n → ℤ := fun a ↦ index a
  have inj : Injective (fun a ↦ (code a,lattice a)) := by
    intro a c eq
    apply Subtype.ext
    apply unique
    exact congrArg (fun p : (↥labels × Fin nodes) × (Fin n → ℤ) ↦
      ((p.1.1.val,p.1.2),p.2)) eq
  let coord (p : ↥labels × Fin nodes) : Fin n → ℝ :=
    ((mesh p.1.val:ℝ)⁻¹ • (L.chart (owner p.1.val) ((L.chart b).symm z)-origin p.1.val))
  let radius := 2*L.amplitude^(-(β+β))
  have positive : 0 ≤ radius := mul_nonneg (by norm_num) (Real.rpow_nonneg L.positive.le _)
  have close (a : ↥active) (_ : a ∈ active.attach) (k : Fin n) :
      |coord (code a) k - (lattice a k:ℝ)| ≤ radius := by
    obtain ⟨y,hy,eq⟩ := live a
    have chartEq : L.chart (owner (tag a)) ((L.chart b).symm z) = y := by
      rw [←same a, ←eq]
      exact (L.chart (source a)).right_inv (target a hy)
    change |((mesh (tag a):ℝ)⁻¹ • (L.chart (owner (tag a)) ((L.chart b).symm z) -
      origin (tag a))) k - (index a k:ℝ)| ≤ radius
    rw [chartEq]
    exact primaryGrid_coordinate_bound _ _ _ _ (scaled_cutoff_grid_displacement
      (χ a) _ _ _ _ L.positive (grid a) (support a) y (placed a hy)) k
  have localBound := primary_grid_card_of_real_coordinate_bounds active.attach
    code lattice inj coord positive close
  rw [Finset.card_attach,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at localBound
  exact localBound.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_right nodes size))
    (pow_nonneg (add_nonneg (mul_nonneg (by norm_num) positive) (by norm_num)) _))

#print axioms scaled_cutoff_grid_displacement
#print axioms active_at_placed_cutoffs

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test M idx S F J : Type*} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

/-- Build the cover from the two actual supported fields and their
placement. No preliminary multiplicity estimate on a cover is used.
The two count entries agree exactly with the selected price book. -/
theorem SamplingEntry.calibrated_cover
    (entry : SamplingEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum rawFee metric r plan)
    (L : MixedPhysicalSite Key idx n M) (U : MixedPhysicalWeight Key n M)
    (source : Fin U.weight.count → idx) (body : Fin U.weight.count → Set (CriticalEmbedding.E n))
    (primary : Fin U.weight.count → Key)
    (closed : ∀ a, IsClosed ((L.chart (source a)).symm '' body a))
    (re : ∀ a, tsupport (U.weight.realField a) ⊆ (L.chart (source a)).symm '' body a)
    (im : ∀ a, tsupport (U.weight.imagField a) ⊆ (L.chart (source a)).symm '' body a)
    (label : ∀ a, U.label a = Finsupp.single (primary a) 1 ∨ U.label a = Finsupp.single (primary a) (-1))
    {Tag : Type*} (tag : Fin U.weight.count → Tag)
    (slot : Fin U.weight.count → Fin (price r).nodes)
    (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ ((tag a,slot a),index a)))
    (owner : Tag → idx) (same : ∀ a, source a = owner (tag a))
    (origin : Tag → CriticalEmbedding.E n) (mesh : Tag → Pos)
    (width : Fin U.weight.count → Pos) (χ : Fin U.weight.count → CriticalEmbedding.E n → ℝ)
    (support : ∀ a, ∀ y ∈ tsupport (χ a), ∀ k, |y k| ≤ 2)
    (target : ∀ a, body a ⊆ (L.chart (source a)).target)
    (labels : M → Finset Tag) (size : ∀ x, (labels x).card ≤ (price r).multiplicity)
    (present : ∀ a, ∀ x ∈ (L.chart (source a)).symm '' body a, tag a ∈ labels x) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    let count := (plan.seed r).primaryCount
    (∀ a, (mesh (tag a):ℝ) = (width a:ℝ)*L.amplitude^P.β) →
    (∀ a, body a ⊆ primaryCutoffBody (fun z ↦ χ a (L.amplitude^P.β • z))
      (nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) (width a)) →
    ∃ cover : MixedPrimaryCover L U, cover.source = source ∧ cover.body = body ∧
      cover.primary = primary ∧ cover.countRate = count.coefficient ∧
      (cover.loss:ℝ) = (count.loss:ℝ)*(P.β+P.η) := by
  intro P count grid placed
  obtain ⟨k,_,_,_,_,seed,_⟩ := entry
  have calibrated : count = samplingGridCountRate n ((price r).multiplicity*(price r).nodes)
      2 (loss r).dimension (loss r).exponent :=
    congrArg NativeGridSeedCosts.primaryCount seed
  let τ : ℝ≥0 := ⟨P.β+P.η,add_nonneg P.beta_pos.le P.eta_pos.le⟩
  have paid (b z) (_ : z ∈ L.obs b) :
      ((activeIntegerPacketModes L.chart source body b z).card:ℝ) ≤
        (count.coefficient:ℝ)*L.amplitude^(-((count.loss*τ:ℝ≥0):ℝ)) := by
    have actual := active_at_placed_cutoffs L source body tag slot index unique owner same origin
      mesh width P.β grid χ support placed target b z (labels ((L.chart b).symm z)) (size _)
      (fun a ha ↦ present a _ ha)
    have bought := samplingGridCountRate_original_count P ((price r).multiplicity*(price r).nodes)
      2 (loss r).dimension (loss r).exponent (activeIntegerPacketModes L.chart source body b z)
      L.positive L.small (δ:=1) zero_le_one (by simpa only [NNReal.coe_ofNat] using actual)
    rw [calibrated]
    simpa only [ForcingSeedRate.value,NNReal.coe_mul,show (τ:ℝ) = P.β+P.η from rfl,Nat.cast_zero,mul_zero,zero_div,
      Real.rpow_zero,mul_one,neg_mul] using bought.bound
  exact ⟨⟨source,body,primary,closed,re,im,label,count.coefficient,count.loss*τ,paid⟩,
    rfl,rfl,rfl,rfl,rfl⟩

#print axioms SamplingEntry.calibrated_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
