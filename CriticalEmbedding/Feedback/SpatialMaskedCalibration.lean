import CriticalEmbedding.Feedback.SpatialPrimaryCalibration

/-! The spatial plan counts the actual masked Gaussian placements.
Closed support is pulled back through each native chart. The charged
multiplicity is the overlap of the physical partitions times their
sheet bound, independently of the number of rooms or translations. -/

noncomputable section
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Smoothing Correction.Phase1 Correction.IntegerCarriers

variable {idx M : Type*} {n : ℕ} [TopologicalSpace M] [T2Space M] [Fintype idx]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}

/-- Pull back the physical mask on the whole chart target. At the
boundary we use eventual vanishing, without evaluating a germ from
the value of a function at a single point. -/
theorem FixedGaussianMaterial.masked_inside_partition
    (packet : FixedGaussianMaterial site) (mask : CriticalEmbedding.E n → ℝ)
    (smooth : ContDiff ℝ ∞ mask) (part : M → ℝ)
    (agrees : ∀ z ∈ packet.chart.target, mask z = part (packet.chart.symm z)) :
    packet.chart.symm '' (packet.masked mask smooth).body ⊆ tsupport part := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨body,active⟩ := packet.masked_body_subset mask smooth hz
  have landed := packet.target body
  by_contra off
  have zero := notMem_tsupport_iff_eventuallyEq.mp off
  have vanish : ∀ᶠ y in 𝓝 z, part (packet.chart.symm y) = 0 :=
    (packet.chart.continuousAt_symm landed) zero
  have flat : mask =ᶠ[𝓝 z] (fun _ ↦ 0) := by
    filter_upwards [vanish,packet.chart.open_target.mem_nhds landed] with y hy target
    exact (agrees y target).trans hy
  exact (notMem_tsupport_iff_eventuallyEq.mpr flat) active

#print axioms FixedGaussianMaterial.masked_inside_partition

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

open scoped Classical

/-- Derive both support inclusions, the full sheet and angle charge,
and the selected loss from the actual mask and the unmasked fixed
cutoff. The phase and wave registers may already be installed. -/
theorem SamplingEntry.masked_gaussian_cover
    (entry : SamplingEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum rawFee metric r plan)
    (site : MixedPhysicalSite Key idx n M)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U : MixedPhysicalWeight Key n M)
    (packet : Fin U.weight.count → FixedGaussianMaterial site)
    (mask : Fin U.weight.count → CriticalEmbedding.E n → ℝ)
    (smooth : ∀ a, ContDiff ℝ ∞ (mask a)) (coeff : Fin U.weight.count → ℝ)
    {Room : Type*} [Fintype Room] (part : Room → M → ℝ) (owner : Room → idx)
    {overlap sheets : ℕ} (covered : overlap*sheets ≤ (price r).multiplicity)
    (bounded : ∀ x : M, (Finset.univ.filter (fun t ↦ x ∈ tsupport (part t))).card ≤ overlap)
    (room : Fin U.weight.count → Room) (sheet : Fin U.weight.count → Fin sheets)
    (slot : Fin U.weight.count → Fin (price r).nodes) (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ (room a,(sheet a).val,(slot a).val,index a)))
    (home : ∀ a, (packet a).source = owner (room a))
    (agrees : ∀ a, ∀ z ∈ (packet a).chart.target, mask a z = part (room a) ((packet a).chart.symm z))
    (step : Pos) (center : ∀ a, (packet a).center = nativeGridCenter (0:CriticalEmbedding.E n) step (index a))
    (χ : Fin U.weight.count → CriticalEmbedding.E n → ℝ)
    (supp : ∀ a, tsupport (χ a) ⊆ Metric.closedBall (0:CriticalEmbedding.E n) 2)
    (label : ∀ a, U.label a = Finsupp.single (.inl a.val) 1) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    let count := (plan.seed r).primaryCount
    let src := fun a ↦ (packet a).masked (mask a) (smooth a)
    (∀ a, (step:ℝ) = ((packet a).width:ℝ)*site.amplitude^P.β) →
    (∀ a, (packet a).cutoff = fun z ↦ χ a (site.amplitude^P.β • z)) →
    (∀ a, U.weight.realField a = coeff a • (src a).onManifold (src a).nativeReal) →
    (∀ a, U.weight.imagField a = coeff a • (src a).onManifold (src a).nativeImag) →
    ∃ cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U,
      cover.source = (fun a ↦ (src a).source) ∧ cover.body = (fun a ↦ (src a).body) ∧
      cover.primary = (fun a ↦ Sum.inl a.val) ∧ cover.countRate = count.coefficient ∧
      (cover.loss:ℝ) = (count.loss:ℝ)*(P.β+P.η) ∧
      ∀ b z, ((activeIntegerPacketModes site.chart cover.source cover.body b z).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n := by
  intro P count src grid scaled re im
  let tags (x : M) := (Finset.univ.filter (fun t ↦ x ∈ tsupport (part t))) ×ˢ
    (Finset.univ : Finset (Fin sheets))
  have size (x : M) : (tags x).card ≤ (price r).multiplicity := by
    unfold tags
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact (Nat.mul_le_mul_right sheets (bounded x)).trans covered
  have distinguish : Injective (fun a ↦ (((room a,sheet a),slot a),index a)) := by
    intro a b eq
    apply unique
    exact congrArg (fun p : ((Room × Fin sheets) × Fin (price r).nodes) × (Fin n → ℤ) ↦
      (p.1.1.1,p.1.1.2.val,p.1.2.val,p.2)) eq
  have realBody (a) : tsupport (U.weight.realField a) ⊆ (src a).chart.symm '' (src a).body := by
    rw [re a]
    exact (tsupport_smul_subset_right (fun _ : M ↦ coeff a) _).trans (src a).real_spec.2.1
  have imagBody (a) : tsupport (U.weight.imagField a) ⊆ (src a).chart.symm '' (src a).body := by
    rw [im a]
    exact (tsupport_smul_subset_right (fun _ : M ↦ coeff a) _).trans (src a).imag_spec.2.1
  have radius (a) (y) (hy : y ∈ tsupport (χ a)) (k) : |y k| ≤ 2 := by
    have inside := supp a hy
    exact (PiLp.norm_apply_le y k).trans
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using inside)
  have visible (a) (x) (hx : x ∈ (src a).chart.symm '' (src a).body) : (room a,sheet a) ∈ tags x := by
    have present := (packet a).masked_inside_partition (mask a) (smooth a) (part (room a)) (agrees a) hx
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩,Finset.mem_univ _⟩
  have placed (a) : (src a).body ⊆ primaryCutoffBody (fun z ↦ χ a (site.amplitude^P.β • z))
      (nativeGridCenter (0:CriticalEmbedding.E n) step (index a)) (packet a).width := by
    intro y hy
    have inside := ((packet a).masked_body_subset (mask a) (smooth a) hy).1
    change y ∈ primaryCutoffBody (packet a).cutoff (packet a).center (packet a).width at inside
    rw [scaled a,center a] at inside
    exact inside
  obtain ⟨cover,hs,hb,hp,hc,hl⟩ := SamplingEntry.calibrated_cover (q:=q) j dual basis ag geometry collar entry
    (site.withMaterialPhases phase wave) U (fun a ↦ (src a).source) (fun a ↦ (src a).body)
    (fun a ↦ Sum.inl a.val) (fun a ↦ (src a).closedBody) realBody imagBody (fun a ↦ Or.inl (label a))
    (fun a ↦ (room a,sheet a)) slot index distinguish (fun p ↦ owner p.1) home
    (fun _ ↦ 0) (fun _ ↦ step) (fun a ↦ (packet a).width) χ radius (fun a ↦ (src a).target)
    tags size visible grid placed
  refine ⟨cover,hs,hb,hp,hc,hl,?_⟩
  intro b z
  rw [hs,hb]
  exact active_at_placed_cutoffs site (fun a ↦ (src a).source) (fun a ↦ (src a).body)
    (fun a ↦ (room a,sheet a)) slot index distinguish (fun p ↦ owner p.1) home
    (fun _ ↦ 0) (fun _ ↦ step) (fun a ↦ (packet a).width) P.β grid χ radius placed
    (fun a ↦ (src a).target) b z (tags ((site.chart b).symm z)) (size _) (fun a ha ↦ visible a _ ha)

#print axioms SamplingEntry.masked_gaussian_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
