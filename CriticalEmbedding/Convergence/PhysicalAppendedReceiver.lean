import CriticalEmbedding.Convergence.PhysicalAppendedActiveTensor
import CriticalEmbedding.Convergence.PhysicalMeasuredIntegralLedger
import CriticalEmbedding.Convergence.PhysicalSelectedRegisterMean

/-! Read the actual fourth tensor after adding the measured W and its
own mixed response C.  The untouched terms are the independent movement
and the residual of the old tensor against the same normal strain. -/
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

section ActualNames
local notation "FRow" => (Key →₀ ℤ)

private theorem old_table_off (site : Site) (P Q : Weight)
    (first : ∀ i j, P.label i (.inr j) = 0) (second : ∀ i j, Q.label i (.inr j) = 0)
    (o : L) (z u v : X) (m : FRow) (j : ℕ) (hit : m (.inr j) ≠ 0) :
    let k := fun T : Weight => T.carriers (site.phase o) (site.wavelength o)
    let g := physicalGramCoefficients (k P) (k Q) (site.chart o) z u v
    g.1 m = 0 ∧ g.2 m = 0 := by
  intro k g
  have blank (T : Weight) (old : ∀ i j, T.label i (.inr j) = 0)
      (a : Option (Fin T.weight.count)) : (k T).slotLabel a (.inr j) = 0 := by
    cases a with
    | none => rfl
    | some i => exact old i j
  refine physicalGram_zero_of_no_resonance (k P) (k Q) (site.chart o) z u v m ?_
  intro a b _ _
  constructor
  · intro eq
    exact hit (by rw [eq,Finsupp.sub_apply,blank P first,blank Q second,sub_zero])
  · intro eq
    exact hit (by rw [eq,Finsupp.add_apply,blank P first,blank Q second,add_zero])

/-- This applies even to a retained zero-amplitude slot: selection already
certifies a nonzero folded coefficient in some directions on its own cell. -/
theorem selected_quadratic_old {C₂ : Type*} [Fintype C₂]
    (site : Site) (U : Weight) (first : ∀ i j, U.label i (.inr j) = 0)
    (G : RegisteredGridSpectrum site U U U 0 C₂) (a : Fin G.count) (j : ℕ) :
    mixedGridLabel G.labels a (.inr j) = 0 := by
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  let o := G.origin c
  have selected : l ∈ selectedReturnWordSet (G.palette c) 2 (G.body c) (site.forcing U U U 0 o) :=
    (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,z,_,u,v,live⟩ := selectedReturnWordSet_spec selected
  by_contra hit
  change l (.inr j) ≠ 0 at hit
  let k := U.carriers (site.phase o) (site.wavelength o)
  let g := physicalGramCoefficients k k (site.chart o) z u v
  have pos : g.1 l = 0 ∧ g.2 l = 0 := old_table_off site U U first first o z u v l j hit
  have neg : g.1 (-l) = 0 ∧ g.2 (-l) = 0 :=
    old_table_off site U U first first o z u v (-l) j (by rwa [Finsupp.neg_apply,neg_ne_zero])
  change foldedIntegerSource (-g) l ≠ 0 at live
  have nonzero := (foldedIntegerSource_ne_zero_iff _ _).1 live
  simp [pos.1,pos.2,neg.1,neg.2] at nonzero

theorem selected_cubic_old {C₃ : Type*} [Fintype C₃]
    (site : Site) (U V : Weight) (first : ∀ i j, U.label i (.inr j) = 0)
    (second : ∀ i j, V.label i (.inr j) = 0)
    (G : RegisteredGridSpectrum site U V U 1 C₃) (a : Fin G.count) (j : ℕ) :
    mixedGridLabel G.labels a (.inr j) = 0 := by
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  let o := G.origin c
  have selected : l ∈ selectedReturnWordSet (G.palette c) 3 (G.body c) (site.forcing U V U 1 o) :=
    (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,z,_,u,v,live⟩ := selectedReturnWordSet_spec selected
  by_contra hit
  change l (.inr j) ≠ 0 at hit
  have inv : (-l) (.inr j) ≠ 0 := by rwa [Finsupp.neg_apply,neg_ne_zero]
  let k := fun T : Weight => T.carriers (site.phase o) (site.wavelength o)
  let g := fun P Q => physicalGramCoefficients (k P) (k Q) (site.chart o) z u v
  have miss (m : FRow) (out : m (.inr j) ≠ 0) :
      (g U V).1 m = 0 ∧ (g U V).2 m = 0 ∧ (g V U).1 m = 0 ∧ (g V U).2 m = 0 := by
    have left := old_table_off site U V first second o z u v m j out
    exact ⟨left.1,left.2,old_table_off site V U second first o z u v m j out⟩
  obtain ⟨a₁,b₁,c₁,d₁⟩ := miss l hit
  obtain ⟨a₂,b₂,c₂,d₂⟩ := miss (-l) inv
  change foldedIntegerSource (-(g U V + g V U)) l ≠ 0 at live
  have nonzero := (foldedIntegerSource_ne_zero_iff _ _).1 live
  simp [a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂] at nonzero

#print axioms selected_quadratic_old
#print axioms selected_cubic_old
end ActualNames

section Register
set_option Elab.async false
set_option maxRecDepth 4000
variable {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))

variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (Z : ∀ i : I₁, Fin (points i) → angle i → FixedGaussianMaterial (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))
    (jac α : ∀ i, Fin (points i) → ℝ) (intensity : ∀ i, Fin (points i) → angle i → ℝ)

variable (d : ℝ)


/-- No assumptions on the quadratic or cubic palettes or dormant labels:
both actual pre-spectra are the original registered returns. -/
theorem selected_registered_sources {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃]
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (phase : Key → M → ℝ) (clock : Key → ℝ) (U C : Weight) :
    let site := base.withMaterialPhases phase clock
    let A := selectedSiteRegister atoms Z jac α intensity d
    let W := secondary A
    (∀ i b, U.label i (.inr b) = 0) →
    site.uses C (site.forcing U W U 1) →
    ∀ (G₂ : RegisteredGridSpectrum site U U U 0 C₂) (w₂ : Fin G₂.count → ℝ)
      (P₂ : QuarticMeanField n M) (u₂ : Fin G₂.count → QuarticModeField n M),
    let V : Weight := ⟨QuarticWeight.fromComponents w₂ P₂ u₂,mixedGridLabel G₂.labels⟩
    ∀ (G₃ : RegisteredGridSpectrum site U V U 1 C₃) (w₃ : Fin G₃.count → ℝ)
      (P₃ : QuarticMeanField n M) (u₃ : Fin G₃.count → QuarticModeField n M),
    let Z₀ : Weight := ⟨QuarticWeight.fromComponents w₃ P₃ u₃,mixedGridLabel G₃.labels⟩
    (∀ i b, V.label i (.inr b) = 0) ∧ (∀ i b, Z₀.label i (.inr b) = 0) ∧
    ∀ (slot : Fin A.weight.count) (o : L) (e : OpenPartialHomeomorph M X) (mask : X → ℝ),
    let old := fun B : Weight => B.carriers (site.phase o) (site.wavelength o)
    let newK := A.carriers ((relayed site).phase o) ((relayed site).wavelength o)
    let fresh := quarticFoldedSourceRows j (old U) (old (V.appendModes W))
      (old (Z₀.appendModes C)) e (site.chart o)
    let primary := quarticFoldedSourceRows j newK newK newK e (site.chart o)
    let r : Key →₀ ℤ := Finsupp.single (.inr slot.val) 2
    let l : Key →₀ ℤ := Finsupp.single (.inl slot.val) 2
    fresh r 2 mask = primary l 0 mask ∧
    fresh (-r) 2 mask = primary (-l) 0 mask ∧
    fresh (-r) 2 mask = ((primary l 0 mask).1,-(primary l 0 mask).2) := by
  intro site A W first uses G₂ w₂ P₂ u₂ V G₃ w₃ P₃ u₃ Z₀
  have second : ∀ i b, V.label i (.inr b) = 0 := selected_quadratic_old site U first G₂
  have third : ∀ i b, Z₀.label i (.inr b) = 0 := selected_cubic_old site U V first second G₃
  refine ⟨second,third,?_⟩
  intro slot o e mask
  exact appended_sources site U V Z₀ A C first second third (fun _ ↦ rfl) uses slot j o e mask

#print axioms selected_registered_sources

/-- The sampler's observed diagonal is the one produced by the
newly activated fresh letters.  No positivity of the gate is used. -/
theorem selected_appended_tensor [CompactSpace M] [DecidableEq L]
    (phase : Key → M → ℝ) (clock : Key → ℝ) (U V Z₀ C : Weight) :
    let site := base.withMaterialPhases phase clock
    let W := secondary (selectedSiteRegister atoms Z jac α intensity d)
    let prim := fun i p => selectedSitePrimary Z jac α intensity i p
    let sample := fun a z u v => ∑ i, ∑ p, (atoms i p).diagonal (prim i p) (base.chart a) z u v
    ∀ (_ : MixedPrimaryCover site U), U.weight.mean = 0 →
    (∀ i j, U.label i (.inr j) = 0) → (∀ i j, V.label i (.inr j) = 0) →
    site.uses C (site.forcing U W U 1) →
    ∀ a z u v, z ∈ (base.chart a).target →
      chartBilinCoefficient (base.chart a)
        (mixedFourthZeroTensor site U (V.appendModes W) (Z₀.appendModes C)).val u v z =
        chartBilinCoefficient (base.chart a) (mixedFourthZeroTensor site U V Z₀).val u v z -
        sample a z u v := by
  intro site W prim sample cover u0 first second uses a z u v hz
  let packed := selectedSiteRegister atoms Z jac α intensity d
  have flat : packed.weight.mean = 0 := rfl
  have read := secondary_fourth_tensor_read_active site phase clock U V Z₀ packed C
    cover u0 flat first second uses a z u v hz
  change chartBilinCoefficient (base.chart a)
      (mixedFourthZeroTensor site U (V.appendModes W) (Z₀.appendModes C)).val u v z =
    chartBilinCoefficient (base.chart a) (mixedFourthZeroTensor site U V Z₀).val u v z -
      W.observedGram W (site.phase a) (site.wavelength a) (base.chart a) z u v at read
  rw [read]
  apply congrArg (fun t : ℝ => chartBilinCoefficient (base.chart a)
    (mixedFourthZeroTensor site U V Z₀).val u v z-t)
  simp only [sample,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]
  exact selected_secondary_zero atoms Z jac α intensity d (site.phase a) (site.wavelength a)
    (base.chart a) z u v
#print axioms selected_appended_tensor

/-- Pay the missing diagonal on the target of the same observer. -/
theorem selected_appended_jet
    (H : I₁ → Demand) (gain : ℝ) (e : OpenPartialHomeomorph M X)
    {m : ℕ} {δ : Pos} {x : X} (u v : X) {fee : ℝ}
    (hj : ∀ i p, 0 ≤ jac i p) (hi : ∀ i p θ, 0 ≤ intensity i p θ) :
    let V := fun i p => (atoms i p).positions (selectedSitePrimary Z jac α intensity i p)
    let physical := fun y => ∑ i, chartTensorField e (H i) y u v
    let bill := fun i p θ => gain * intensity i p θ
    let prim := fun i p => selectedSitePrimary Z jac α bill i p
    let sample := fun y => ∑ i, ∑ p, (atoms i p).diagonal (prim i p) e y u v
    0 ≤ gain → x ∈ e.target →
    ForcingJet m δ e.target {x}
      (fun y => ∑ i, measuredCompactError (V i) (H i) gain e y u v) fee →
    let live := fun y => gain * physical y - sample y
    ForcingJet m δ e.target {x} live fee ∧
      ∀ k ≤ m, Nonempty (QuarticComponentJet live x k δ fee) := by
  intro V physical bill prim sample gp hx paid live
  have pair (i : I₁) (p : Fin (points i)) (a : Fin (atoms i p).count) (y : X) :
      ((atoms i p).positions (prim i p)).chartMean e a y =
        gain • (V i p).chartMean e a y := by
    let Q := atoms i p
    have left : ((atoms i p).positions (prim i p)).chartMean e a y =
        (Q.weight a * (jac i p * ((α i p)^2 * bill i p (Q.point a)))) •
          (FixedGaussianMaterial.family (Z i p)).chartMean e (Q.point a) y :=
      freshRadialPhysical_chart (Z i p) (α i p) (bill i p) Q.point Q.weight (hj i p)
        (fun θ => mul_nonneg gp (hi i p θ)) (fun k => (Q.positive k).le) e a y
    have right : (V i p).chartMean e a y =
        (Q.weight a * (jac i p * ((α i p)^2 * intensity i p (Q.point a)))) •
          (FixedGaussianMaterial.family (Z i p)).chartMean e (Q.point a) y :=
      freshRadialPhysical_chart (Z i p) (α i p) (intensity i p) Q.point Q.weight (hj i p)
        (hi i p) (fun k => (Q.positive k).le) e a y
    rw [left,right,smul_smul]
    congr 1
    dsimp only [bill]
    ring

  have same (y : X) : sample y =
      gain * (∑ i, ∑ p, ∑ a, (V i p).chartMean e a y u v) := by
    simp only [sample,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply,
      pair,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  have jet : ForcingJet m δ e.target {x} live fee := by
    have sub := singleton_subset_iff.mpr hx
    apply ForcingJet.congr e.open_target sub (ForcingJet.neg e.open_target sub paid)
    intro y _
    simp only [live,same,physical,Pi.neg_apply,measuredCompactError,
      ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sum_apply,← Finset.mul_sum,Finset.sum_sub_distrib]
    ring
  refine ⟨jet,?_⟩
  intro k hk
  have smooth : ContDiffOn ℝ k live e.target := jet.smooth.of_le (by simp)
  refine ⟨⟨e.target,e.open_target,hx,smooth x hx,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k e.open_target hx]
  exact jet.budget.2.2 k hk x (mem_singleton x)
#print axioms selected_appended_jet

end Register

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M] [DecidableEq L]

/-- The two powered quadratures use the original angular weights.
The nonnegative scalar is applied exactly once to the intensity.
The resulting sample is compared in every observation slot at once. -/
theorem selected_appended_receiver (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A →
    ∀ (w : Pos), (w:ℝ) ≤ 1 →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X) (cap : ℕ)
      (mask : I → M → ℝ) (O : I → Set X) (gain tailFee reserve integralFee : ℝ),
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (mask i)
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) w))).card ≤ cap) →
    (∀ i, K i = tsupport (materialPhysicalBump (e i) (center i) w)) →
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
  refine ⟨C,hC,?_⟩
  intro base eqA
  subst A
  intro w hw I _ owner center cap mask O gain tailFee reserve integralFee δ e b K
    overlap same bodyK op gp hp rp ip angle _ law count atoms Z z₀ r d jac intensity H
    continuum raw other later U U₂ U₃ C₃ part α mass V bill W phase clock site prim sample
    physical price small fine hj hi cover u0 first second uses names safe target regular off charge
  constructor
  · exact selected_appended_tensor atoms Z (fun _ _ => jac) α bill (d:ℝ) phase clock
      U U₂ U₃ C₃ cover u0 first second uses
  intro a z hz u v
  have active : ∀ i, K i ⊆ (e i).source := fun i => (bodyK i).trans (inside (owner i))
  have sparsity (p : M) : (Finset.univ.filter (fun i : I => p ∈ K i)).card ≤ cap := by
    refine (Finset.card_le_card ?_).trans (overlap p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(same i) ▸ (Finset.mem_filter.mp hi).2⟩
  have hits : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) _ _ hz
  have supp : ∀ i t k, tsupport ((V i t).realPosition k) ⊆ K i ∧
      tsupport ((V i t).imagPosition k) ⊆ K i := fun i t k =>
    selected_material_support (e i) (mask i) (active i) (Z i t) (z₀ i t) r
      (names i t) (safe i t) jac (intensity i t) (atoms i t).point (atoms i t).weight k
  have paid := solve base.center base.scale base.smallScale a w hw δ (small.trans fine)
    owner cap K O gain tailFee reserve integralFee sparsity (fun i => isClosed_tsupport (mask i))
    bodyK op hp rp ip V H mask z₀ (fun i t => (atoms i t).weight)
    (fun i t k => intensity i t ((atoms i t).point k)) jac continuum raw target regular
    supp off charge z hz u v
  rw [show (cap:ℝ)*(C*(tailFee+(reserve+integralFee))*(‖u‖*‖v‖)) =
    price*‖u‖*‖v‖ by dsimp only [price]; ring] at paid
  exact selected_appended_jet atoms Z (fun _ _ => jac) α intensity H gain (base.chart a) u v
    (fun _ _ => hj) hi gp hits paid
#print axioms selected_appended_receiver

open scoped NNReal
local notation "IM" => 𝓘(ℝ,X)

/-- Consume both conclusions of selected_appended_receiver at the native
fourth order.  The old tensor minus the chosen finite normal strain and
the same physical target is a separate payment. -/
theorem selected_appended_common (base : Site) (phase : Key → M → ℝ) (clock : Key → ℝ)
    (U U₂ U₃ W C₃ : Weight) (stage grade m : ℕ) (cost : NativeGridSeedCosts)
    (sample physical : L → X → X → X → ℝ) (price : ℝ) {cnt : ℕ}
    (means : Fin cnt → QuarticMeanField n M) :
    let site := base.withMaterialPhases phase clock
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let required := quarticFeedbackBase grade (nativeGridFeedbackDepth n stage) 2
    let P := finiteNormalMean Finset.univ means
    required ≤ m →
    ((∀ a z u v, z ∈ (base.chart a).target →
      chartBilinCoefficient (base.chart a)
        (mixedFourthZeroTensor site U (U₂.appendModes W) (U₃.appendModes C₃)).val u v z =
      chartBilinCoefficient (base.chart a) (mixedFourthZeroTensor site U U₂ U₃).val u v z -
        sample a z u v) ∧
    ∀ a z, z ∈ base.obs a → ∀ u v,
      let diff := fun y => physical a y u v - sample a y u v
      ForcingJet m δ (base.chart a).target {z} diff (price*‖u‖*‖v‖) ∧
      ∀ k ≤ m, Nonempty (QuarticComponentJet diff z k base.δ (price*‖u‖*‖v‖))) →
    (∀ a z, z ∈ base.obs a →
      meanObservationPrice (P.field ∘ ((base.chart a).symm : X → M)) z required base.δ ≤
        (cost.meanMovement 2:ℝ)*base.amplitude^(-(1/40:ℝ))*base.δ^(-9/2:ℝ)) →
    (∀ a z, z ∈ base.obs a → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading base.G (base.chart a) base.slope (means i) O (read i)) →
    (∀ a z, z ∈ base.obs a → ∀ k ≤ required, ∀ u v : X, ∃ right : ℝ,
      price*‖u‖*‖v‖+right ≤ ((cost.meanError 2:ℝ)*base.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦ chartBilinCoefficient (base.chart a)
        (mixedFourthZeroTensor site U U₂ U₃).val u v y -
        quarticPacketComponent (base.chart a) u v
          (linearStrain (I:=IM) base.slope base.G P.field) y - physical a y u v) z k base.δ right)) →
    Nonempty (CommonGridFourthNormalMeans cost base phase clock stage grade U
      (U₂.appendModes W) (U₃.appendModes C₃)) := by
  intro site δ required P enough supplied movement reading old
  refine ⟨⟨cnt,means,movement,reading,?_⟩⟩
  intro a z hz k hk u v
  have ht : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) (base.center a) base.scale hz
  obtain ⟨right,pay,rhs⟩ := old a z hz k hk u v
  have lhs := (supplied.2 a z hz u v).2 k (hk.trans enough)
  refine registered_scalar_remainders (Real.rpow_nonneg base.positive.le _)
    (base.chart a).open_target ht ?_ pay lhs rhs
  intro y hy
  change chartBilinCoefficient (base.chart a)
      (mixedFourthZeroTensor site U (U₂.appendModes W) (U₃.appendModes C₃)).val u v y -
      quarticPacketComponent (base.chart a) u v (linearStrain (I:=IM) base.slope base.G P.field) y =
    (physical a y u v - sample a y u v) +
      (chartBilinCoefficient (base.chart a) (mixedFourthZeroTensor site U U₂ U₃).val u v y -
        quarticPacketComponent (base.chart a) u v (linearStrain (I:=IM) base.slope base.G P.field) y -
          physical a y u v)
  rw [supplied.1 a y u v hy]
  ring
#print axioms selected_appended_common

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
