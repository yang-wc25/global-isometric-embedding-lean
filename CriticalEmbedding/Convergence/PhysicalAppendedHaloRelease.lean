import CriticalEmbedding.Convergence.PhysicalAppendedMotion
import CriticalEmbedding.Convergence.PhysicalAppendedHaloReceiver

/-! The aperture radius is independent of the derivative scale.
The small coefficient is chosen before the post-cutoff read. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory FreshRadialWindow
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Pos" => {d : ℝ // 0 < d}
local notation "Demand" => TensorSection (I := 𝓘(ℝ,X)) (M := M)

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M] [DecidableEq L]

/-- The untruncated integral cancels before charging the observer. Only
the selected table and the actual χ-supported tensor are compact. -/
theorem selected_appended_halo_at (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A →
    ∀ (w : Pos), (w:ℝ) ≤ 1 → ∀ (wb : Pos),
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X) (cap : ℕ)
      (mask : I → M → ℝ) (O : I → Set X) (gain tailFee reserve integralFee : ℝ),
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (materialPhysicalBump (e i) (center i) (freshObserverWidth wb))
    (∀ i, Metric.closedBall (center i) (16*(wb:ℝ)) ⊆ (e i).target) →
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) wb))).card ≤ cap) →
    (∀ i, tsupport (mask i) ⊆ tsupport (materialPhysicalBump (e i) (center i) wb)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    0 ≤ gain → 0 ≤ tailFee → 0 ≤ reserve → 0 ≤ integralFee →
    ∀ {angle : I → Type*} [∀ i, MeasurableSpace (angle i)] {law : ∀ i, Measure (angle i)}
      {count : I → ℕ} (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
      (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial base)
      (z₀ : ∀ i, Fin (count i) → X) (r : ℝ) (d : Pos) (jac : ℝ)
      (intensity : ∀ i, Fin (count i) → angle i → ℝ)
      (H : I → Demand) (continuum : I → Fin n → Fin n → X → ℝ)
      (raw : ∀ i t, Fin (atoms i t).count → Fin n → Fin n → X → ℝ)
      (other : Key → M → ℝ) (later : Key → ℝ) (U U₂ U₃ C₃ : Weight),
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (z₀ i t) r
    let mass := fun i t k => (atoms i t).weight k *
      (jac * ((part i (z₀ i t))^2 * intensity i t ((atoms i t).point k)))
    let V := fun i t => (atoms i t).positions
      (selectedSitePrimary Z (fun _ _ => jac) α intensity i t)
    let bill := fun i t θ => gain * intensity i t θ
    let W := secondary (selectedSiteRegister atoms Z (fun _ _ => jac) α bill (d:ℝ))
    let phase := selectedSitePhases atoms Z α (other ∘ Sum.swap) ∘ Sum.swap
    let clock := selectedSiteWaves atoms (d:ℝ) (later ∘ Sum.swap) ∘ Sum.swap
    let site := base.withMaterialPhases phase clock
    let prim := fun i t => selectedSitePrimary Z (fun _ _ => jac) α bill i t
    let sample := fun a y u v => ∑ i, ∑ t, (atoms i t).diagonal (prim i t) (base.chart a) y u v
    let physical := fun a y u v => gain * (∑ i, chartTensorField (base.chart a) (H i) y u v)
    let price := (cap:ℝ)*C*(tailFee + (reserve + integralFee))
    (δ:ℝ) ≤ d → (d:ℝ) ≤ w → 0 ≤ jac → (∀ i t θ, 0 ≤ intensity i t θ) →
    ∀ (_ : MixedPrimaryCover site U), U.weight.mean = 0 →
    (∀ i j, U.label i (.inr j) = 0) → (∀ i j, U₂.label i (.inr j) = 0) →
    site.uses C₃ (site.forcing U W U 1) →
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) r) →
    (∀ i, O i ⊆ (e i).target) →
    (∀ i, ContDiffOn ℝ ∞ (chartTensorField (e i) (H i)) (O i)) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a l,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*(continuum i a l y -
        chartTensorField (e i) (H i) y (b a) (b l))) integralFee ∧
      ∀ j ≤ m, ∃ fee : ℝ, (δ:ℝ)^j *
        ‖iteratedFDeriv ℝ j (fun y => (∑ t, ∑ k, mass i t k*raw i t k a l y) -
          continuum i a l y) (e i p)‖ ≤ fee ∧ |gain| * fee ≤ reserve) →
    (∀ a z u v, z ∈ (base.chart a).target →
      chartBilinCoefficient (base.chart a)
        (mixedFourthZeroTensor site U (U₂.appendModes W) (U₃.appendModes C₃)).val u v z =
      chartBilinCoefficient (base.chart a) (mixedFourthZeroTensor site U U₂ U₃).val u v z -
        sample a z u v) ∧
    ∀ a z, z ∈ base.obs a → ∀ u v,
      let diff := fun y => physical a y u v - sample a y u v
      ForcingJet m δ (base.chart a).target {z} diff (price*‖u‖*‖v‖) ∧
      ∀ k ≤ m, Nonempty (QuarticComponentJet diff z k base.δ (price*‖u‖*‖v‖)) := by
  obtain ⟨C,hC,solve⟩ := measured_integral_rooms A body closed inside m
  let factor := Fintype.card L * freshObserverCount n
  refine ⟨(factor:ℝ)*C,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
  intro base eqA
  subst A
  intro w hw wb I _ owner center cap mask O gain tailFee reserve integralFee δ e b K
    outer overlap narrow bodyK op gp hp rp ip angle _ law count atoms Z z₀ r d jac intensity H
    continuum raw other later U U₂ U₃ C₃ part α mass V bill W phase clock site prim sample
    physical price small fine hj hi cover u0 first second uses names safe target regular off charge
  constructor
  · exact selected_appended_tensor atoms Z (fun _ _ => jac) α bill (d:ℝ) phase clock
      U U₂ U₃ C₃ cover u0 first second uses
  intro a z hz u v
  have active : ∀ i, K i ⊆ (e i).source := fun i => (bodyK i).trans (inside (owner i))
  have shrink (i) : tsupport (mask i) ⊆ K i :=
    (narrow i).trans (selected_halo_support (e i) (center i) wb (outer i)).1
  have sparsity := fresh_observer_overlap base.chart owner center wb cap outer overlap
  have hits : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) _ _ hz
  have supp : ∀ i t k, tsupport ((V i t).realPosition k) ⊆ K i ∧
      tsupport ((V i t).imagPosition k) ⊆ K i := by
    intro i t k
    have both := selected_material_support (e i) (mask i) ((shrink i).trans (active i))
      (Z i t) (z₀ i t) r (names i t) (safe i t) jac (intensity i t) (atoms i t).point (atoms i t).weight k
    exact ⟨both.1.trans (shrink i),both.2.trans (shrink i)⟩
  have paid := solve base.center base.scale base.smallScale a w hw δ (small.trans fine)
    owner (factor*cap) K O gain tailFee reserve integralFee sparsity (fun _ => isClosed_tsupport _)
    bodyK op hp rp ip V H mask z₀ (fun i t => (atoms i t).weight)
    (fun i t k => intensity i t ((atoms i t).point k)) jac continuum raw target regular
    supp off charge z hz u v
  rw [show ((factor*cap:ℕ):ℝ)*(C*(tailFee+(reserve+integralFee))*(‖u‖*‖v‖)) =
    price*‖u‖*‖v‖ by rw [Nat.cast_mul]; dsimp only [price]; ring] at paid
  exact selected_appended_jet atoms Z (fun _ _ => jac) α intensity H gain (base.chart a) u v
    (fun _ _ => hj) hi gp hits paid
#print axioms selected_appended_halo_at

/-- Use an arbitrary prescribed positive coefficient. The gain acts
on the unweighted diagonal exactly once. Neither the bump width nor
the angular law is tuned by the derivative budget. -/
theorem selected_appended_halo_release (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m stage cap rank : ℕ) (cloud cutoff high low picard ε : ℝ)
    (cp : 0 ≤ cloud) (cg : 0 ≤ cutoff) (hi : 0 ≤ high) (lo : 0 ≤ low)
    (pi₀ : 0 ≤ picard) (ep : 0 < ε) :
    ∃ threshold > (0:ℝ), ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A →
    base.amplitude ≤ threshold →
    ∀ (w : Pos), (w:ℝ) ≤ 1 → ∀ (wb : Pos),
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X)
      (mask : I → M → ℝ) (O : I → Set X),
    let h := base.amplitude
    let gain := (h^(blockExponent stage))^(-3:ℝ) * h^(-(blockExponent stage/32))
    let S₀ := h^(1/40:ℝ)*cloud
    let tailFee := (rank:ℝ)*S₀*cutoff*h^(1/8:ℝ)
    let reserve := high*h^(9/8:ℝ) + low*h^(1/8+1/40:ℝ)
    let integralFee := picard*h^(1/8+1/40:ℝ)
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (materialPhysicalBump (e i) (center i) (freshObserverWidth wb))
    (∀ i, Metric.closedBall (center i) (16*(wb:ℝ)) ⊆ (e i).target) →
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) wb))).card ≤ cap) →
    (∀ i, tsupport (mask i) ⊆ tsupport (materialPhysicalBump (e i) (center i) wb)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    ∀ {angle : I → Type*} [∀ i, MeasurableSpace (angle i)] {law : ∀ i, Measure (angle i)}
      {count : I → ℕ} (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
      (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial base)
      (z₀ : ∀ i, Fin (count i) → X) (r : ℝ) (d : Pos) (jac : ℝ)
      (intensity : ∀ i, Fin (count i) → angle i → ℝ)
      (H : I → Demand) (continuum : I → Fin n → Fin n → X → ℝ)
      (raw : ∀ i t, Fin (atoms i t).count → Fin n → Fin n → X → ℝ)
      (other : Key → M → ℝ) (later : Key → ℝ) (U U₂ U₃ C₃ : Weight),
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (z₀ i t) r
    let mass := fun i t k => (atoms i t).weight k *
      (jac * ((part i (z₀ i t))^2 * intensity i t ((atoms i t).point k)))
    let V := fun i t => (atoms i t).positions
      (selectedSitePrimary Z (fun _ _ => jac) α intensity i t)
    let bill := fun i t θ => gain * intensity i t θ
    let W := secondary (selectedSiteRegister atoms Z (fun _ _ => jac) α bill (d:ℝ))
    let phase := selectedSitePhases atoms Z α (other ∘ Sum.swap) ∘ Sum.swap
    let clock := selectedSiteWaves atoms (d:ℝ) (later ∘ Sum.swap) ∘ Sum.swap
    let site := base.withMaterialPhases phase clock
    let prim := fun i t => selectedSitePrimary Z (fun _ _ => jac) α bill i t
    let sample := fun a y u v => ∑ i, ∑ t, (atoms i t).diagonal (prim i t) (base.chart a) y u v
    let physical := fun a y u v => gain * (∑ i, chartTensorField (base.chart a) (H i) y u v)
    let price := ε*h^(1/8:ℝ)
    (δ:ℝ) ≤ d → (d:ℝ) ≤ w → 0 ≤ jac → (∀ i t θ, 0 ≤ intensity i t θ) →
    ∀ (_ : MixedPrimaryCover site U), U.weight.mean = 0 →
    (∀ i j, U.label i (.inr j) = 0) → (∀ i j, U₂.label i (.inr j) = 0) →
    site.uses C₃ (site.forcing U W U 1) →
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) r) →
    (∀ i, O i ⊆ (e i).target) →
    (∀ i, ContDiffOn ℝ ∞ (chartTensorField (e i) (H i)) (O i)) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a l,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*(continuum i a l y -
        chartTensorField (e i) (H i) y (b a) (b l))) integralFee ∧
      ∀ j ≤ m, ∃ fee : ℝ, (δ:ℝ)^j *
        ‖iteratedFDeriv ℝ j (fun y => (∑ t, ∑ k, mass i t k*raw i t k a l y) -
          continuum i a l y) (e i p)‖ ≤ fee ∧ |gain| * fee ≤ reserve) →
    (∀ a z u v, z ∈ (base.chart a).target →
      chartBilinCoefficient (base.chart a)
        (mixedFourthZeroTensor site U (U₂.appendModes W) (U₃.appendModes C₃)).val u v z =
      chartBilinCoefficient (base.chart a) (mixedFourthZeroTensor site U U₂ U₃).val u v z -
        sample a z u v) ∧
    ∀ a z, z ∈ base.obs a → ∀ u v,
      let diff := fun y => physical a y u v - sample a y u v
      ForcingJet m δ (base.chart a).target {z} diff (price*‖u‖*‖v‖) ∧
      ∀ k ≤ m, Nonempty (QuarticComponentJet diff z k base.δ (price*‖u‖*‖v‖)) := by
  obtain ⟨C,hC,solve⟩ := selected_appended_halo_at A body closed inside m
  obtain ⟨threshold,tp,shrink⟩ := selected_appended_release (n:=n) cap rank C cloud cutoff
    high low picard ε hC cp cg hi lo pi₀ ep
  refine ⟨threshold,tp,?_⟩
  intro base eqA tiny w hw wb I _ owner center mask O h gain S₀ tailFee reserve integralFee
    δ e b K outer overlap narrow bodyK op angle _ law count atoms Z z₀ r d jac intensity H
    continuum raw other later U U₂ U₃ C₃ part α mass V bill W phase clock site prim sample
    physical price small fine hj nonneg cover u0 first second uses names safe target regular off charge
  have ap : 0 < h := base.positive
  have gp : 0 ≤ gain := by dsimp only [gain]; positivity
  have hp : 0 ≤ tailFee := by dsimp only [tailFee,S₀]; positivity
  have rp : 0 ≤ reserve := by dsimp only [reserve]; positivity
  have ip : 0 ≤ integralFee := by dsimp only [integralFee]; positivity
  obtain ⟨identity,paid⟩ := solve base eqA w hw wb owner center cap mask O gain tailFee
    reserve integralFee outer overlap narrow bodyK op gp hp rp ip atoms Z z₀ r d jac intensity
    H continuum raw other later U U₂ U₃ C₃ small fine hj nonneg cover u0 first second uses
    names safe target regular off charge
  refine ⟨identity,?_⟩
  intro a z hz u v diff
  have inChart : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) _ _ hz
  exact (shrink h ap base.small tiny).2 m δ (base.chart a).target z u v diff
    (base.chart a).open_target inChart (paid a z hz u v).1
#print axioms selected_appended_halo_release

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
