import CriticalEmbedding.Feedback.BandNormals
import CriticalEmbedding.Feedback.BandResidual

/-! Iterate positive corrections on prescribed widths. Only a one-step
estimate is used. The waves and normal fields are retained from the
same construction at every step. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096


theorem geometric_charge (depth : ℕ) {r : ℝ} (pos : 0 ≤ r) (small : r ≤ 1/2)
    {A : ℝ} (nonneg : 0 ≤ A) :
    (∑ i : Fin depth, |r^i.val| * (A/2)) ≤ A := by
  have sum := residual_telescope (m:=depth) r (fun _ => 1) (fun _ => 1-r) (fun i => by ring)
  rw [← Finset.sum_mul, mul_one] at sum
  let B := ∑ i : Fin depth, r^i.val
  have nn : 0 ≤ B := Finset.sum_nonneg fun i _ => pow_nonneg pos _
  have bound : B ≤ 2 := by
    have le := mul_le_mul_of_nonneg_left small nn
    change 1 - B * (1-r) = r^depth at sum
    nlinarith [pow_nonneg pos depth]
  simp only [abs_of_nonneg (pow_nonneg pos _),← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ A/2)).trans_eq (by ring)

#print axioms geometric_charge

variable [T2Space M] [CompactSpace M]

/-- An adaptive construction. All tensor, normal, and harmonic
information in a layer may depend on the earlier layers. The only
analytic approximation demanded locally is the new physical defect
on the next narrower observation width. -/
private theorem first_mean_at_booked_input_widths
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (positive : 0 < depth) (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*depth)
    (order : Fin (depth+1) → ℕ) (C : ℝ)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop) (d : Fin (depth+1) → Pos) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    d 0 = v → site.δ ≤ (d (Fin.last depth):ℝ) →
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, (i.val=0 → T=site.demand) →
      Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        Priced site (P.defect site T) (order i.succ) (d i.succ) r) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro win par N h r s v head fine width loss reserve margin small last initial step
  have rp : 0 < r := Real.rpow_pos_of_pos site.positive _
  let occupied := fun (i : Fin depth) (T : Tensor) (P : PhysicalBand n M) => keep i T P ∧
    Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2))
  obtain ⟨T,family,first,_,good,eq,terminal⟩ :=
    realize_bands_from_origin positive site r rp C order d occupied (head.symm ▸ initial) (by
      intro i Q birth inRange
      obtain ⟨P,hp,sp,result⟩ := step i Q birth inRange
      exact ⟨P,⟨hp,sp⟩,result⟩)
  refine ⟨T,family,first,(fun i => (good i).1),eq,?_⟩
  intro U phase' tune' V Z
  let paid := fun i => Classical.choice (good i).2
  obtain ⟨sources⟩ := local_price_total (q:=q) (stage:=stage) (m:=m)
    stress dual basis site phase' tune' rates cost family s (fun _ => ((cost.mean 0).coefficient:ℝ)/2)
    (geometric_charge depth rp.le small (cost.mean 0).coefficient.property) loss paid
  let entry := fun (i : Fin (depth+1)) (a : idx) (u w : X) =>
    quarticPacketComponent (site.chart a) u w (T i).val
  apply first_mean_of_bands (stage:=stage) (m:=m) (q:=q)
    stress dual basis site phase' tune' rates cost family r (d (Fin.last depth)) rp.le fine
    (band_comparison enough site.positive site.small) margin entry width loss reserve sources _ _ _ V Z
  · intro a z hz u w
    simp only [entry,first]
  · intro i a z hz u w
    unfold entry
    rw [eq i]
    exact update (family i) site _ r rp a z u w
  · intro a z hz k hk u w
    exact final_price site _ _ _ terminal a z hz k (hk.trans last) u w

theorem first_mean_by_refinement
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (positive : 0 < depth) (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*depth)
    (order : Fin (depth+1) → ℕ) (C : ℝ)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        Priced site (P.defect site T) (order i.succ) (d i.succ) r) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro win par N h r s v d width loss reserve margin small last initial step
  have head : d 0 = v := Subtype.ext (band_endpoints (h:=h) par positive).1
  have fine : site.δ ≤ (d (Fin.last depth):ℝ) := by
    unfold MixedPhysicalSite.δ
    rw [width]
    exact (band_range par positive site.positive site.small depth le_rfl).2.1
  exact first_mean_at_booked_input_widths (q:=q) (m:=m) stress dual basis site rates cost positive enough
    order C keep d head fine width loss reserve margin small last initial
    (fun i T _ paid↦step i T paid)

/-- In the adaptive read of the already elected band family, the
current correction runs at physical width dᵢ but its input tensor was
paid at the preceding dᵢ₋₁. In particular, the exact output defect price
at dᵢ becomes the next input without pretending a price at dᵢ₊₁
controls its positive density at the same scale. -/
theorem first_mean_by_predecessor_refinement_from_origin
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (positive : 0 < depth) (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*depth)
    (order : Fin (depth+1) → ℕ) (C : ℝ)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h (i.val-1),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, (i.val=0 → T=site.demand) →
      Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        Priced site (P.defect site T) (order i.succ) (d i.succ) r) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro win par N h r s v d width loss reserve margin small last initial step
  have head : d 0 = v := Subtype.ext (band_endpoints (h:=h) par positive).1
  have fine : site.δ ≤ (d (Fin.last depth):ℝ) := by
    unfold MixedPhysicalSite.δ
    rw [width]
    exact (band_range par positive site.positive site.small (depth-1) (Nat.sub_le _ _)).2.1
  exact first_mean_at_booked_input_widths (q:=q) (m:=m) stress dual basis site rates cost positive enough
    order C keep d head fine width loss reserve margin small last initial step

#print axioms first_mean_by_predecessor_refinement_from_origin

theorem first_mean_by_predecessor_refinement
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (positive : 0 < depth) (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*depth)
    (order : Fin (depth+1) → ℕ) (C : ℝ)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h (i.val-1),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        Priced site (P.defect site T) (order i.succ) (d i.succ) r) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) :=
  fun width loss reserve margin small last initial step ↦
    first_mean_by_predecessor_refinement_from_origin (q:=q) (m:=m) stress dual basis site rates cost
      positive enough order C keep width loss reserve margin small last initial
      (fun i T _ paid↦step i T paid)

#print axioms first_mean_by_predecessor_refinement

/-- The true signed defect price may be evaluated against the assembled
mean. The adaptive layer retains the witnessed local summands of that
*same* mean, restoring their owners without changing the primary field,
the frequencies, or the physical defect. -/
theorem priced_step_with_retained_normals
    {q stage N : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (P : PhysicalBand n M) (T : Tensor) (width : Pos) (r fee : ℝ)
    {count : ℕ} (fields : Fin count → QuarticMeanField n M)
    (same : (finiteNormalMean Finset.univ fields).field = P.normal.field)
    (loss : (raw.mean 0).loss=0) (afford : ((raw.mean 0).coefficient:ℝ)≤fee)
    (placed : Nonempty (SpatialNormalMeanSources (q:=q) stress dual basis site phase wave
      stage m rates raw (0:Fin 2).castSucc count fields 0))
    (priced : Priced site (P.defect site T) N width r) :
    let Q:=withNormalFields P fields
    let J₀:=quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+2
    let v:Pos:=⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    Nonempty (LocalNormals S site Q J₀ v fee) ∧ Priced site (Q.defect site T) N width r := by
  intro Q J₀ v
  obtain ⟨source⟩:=placed
  refine ⟨⟨LocalNormals.ofFirstSources (q:=q) stress dual basis site phase wave rates raw P
      fields fee loss afford source⟩,?_⟩
  have unchanged : Q.defect site T=P.defect site T := by
    apply Subtype.ext
    change T.val-P.gramSection.val-
        linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ fields).field =
      T.val-P.gramSection.val-linearStrain (I:=IM) site.slope site.G P.normal.field
    rw [same]
  rwa [unchanged]

#print axioms priced_step_with_retained_normals

/-- Consume the actual chartwise signed remainder and the true triangular
source receipt in one call. The arbitrary normalized target is preserved,
and the signed read is used at its executed band width. -/
theorem priced_defect_of_retained_normal
    {q stage N : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (P : PhysicalBand n M) (T : Tensor) (width : Pos) (r fee : ℝ)
    {count : ℕ} (fields : Fin count → QuarticMeanField n M)
    (same : (finiteNormalMean Finset.univ fields).field = P.normal.field)
    (loss : (raw.mean 0).loss=0) (afford : ((raw.mean 0).coefficient:ℝ)≤fee)
    (placed : Nonempty (SpatialNormalMeanSources (q:=q) stress dual basis site phase wave
      stage m rates raw (0:Fin 2).castSucc count fields 0))
    (signed : idx→X→ChartForm X)
    (read : ∀ a, EqOn (chartTensorField (site.chart a) (P.defect site T).val)
      (signed a) (site.chart a).target)
    (jets : ∀ a, ForcingJet N width (site.chart a).target (site.obs a) (signed a) r) :
    let Q:=withNormalFields P fields
    let J₀:=quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+2
    let v:Pos:=⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    Nonempty (LocalNormals S site Q J₀ v fee) ∧ Priced site (Q.defect site T) N width r := by
  apply priced_step_with_retained_normals (q:=q) stress dual basis site phase wave rates raw P T
    width r fee fields same loss afford placed
  intro a
  have inside : site.obs a⊆(site.chart a).target :=
    fun _ hx => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hx
  exact (jets a).congr (site.chart a).open_target inside (read a)

#print axioms priced_defect_of_retained_normal



#print axioms first_mean_by_refinement

/-- The whole addressed band sequence is supplied by the native polarity
return at the executed clocks. Each step consumes the exact previous
target at its earlier width, stores the local normal sources, and only
then passes the current defect to the verified telescope. -/
theorem first_mean_by_native_return_transitions_from_origin
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (positive : 0 < depth) (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*depth)
    (order : Fin (depth+1) → ℕ) (C : ℝ)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (normalBook : Fin depth → NativeGridSeedCosts)
    (bookLoss : ∀ i,((normalBook i).mean 0).loss = 0)
    (bookPrice : ∀i,(((normalBook i).mean 0).coefficient:ℝ)≤((cost.mean 0).coefficient:ℝ)/2) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h (i.val-1),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let executed := fun i : Fin depth => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, (i.val=0 → T=site.demand) →
      Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ (P : PhysicalBand n M) (count : ℕ) (fields : Fin count → QuarticMeanField n M),
        keep i T (withNormalFields P fields) ∧
        (finiteNormalMean Finset.univ fields).field=P.normal.field ∧
        Nonempty (SpatialNormalMeanSources (q:=q) stress dual basis site phase wave
          stage m rates (normalBook i) (0:Fin 2).castSucc count fields 0) ∧
        ∃ signed : idx→X→ChartForm X,
          (∀ a, EqOn (chartTensorField (site.chart a) (P.defect site T).val)
            (signed a) (site.chart a).target) ∧
          (∀ a, ForcingJet (order i.succ) (executed i) (site.chart a).target (site.obs a)
            (signed a) r)) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, Nonempty (LocalNormals S site (family i) (N+2) v
        (((cost.mean 0).coefficient:ℝ)/2))) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro win par N h r s v d executed width loss reserve margin small last initial returnAt
  let fee : ℝ := ((cost.mean 0).coefficient:ℝ)/2
  let keep' (i:Fin depth) (T:Tensor) (P:PhysicalBand n M) :=
    keep i T P ∧ Nonempty (LocalNormals S site P (N+2) v fee)
  have transition (i:Fin depth) (T:Tensor)
      (birth : i.val=0 → T=site.demand)
      (bought : Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val=0 then C else 1)) :
      ∃ P : PhysicalBand n M, keep' i T P ∧
        Nonempty (LocalNormals S site P (N+2) v fee) ∧
        Priced site (P.defect site T) (order i.succ) (d i.succ) r := by
    obtain ⟨P,count,fields,held,normal,sources,signed,read,jets⟩:=returnAt i T birth bought
    have step := priced_defect_of_retained_normal (q:=q) stress dual basis site phase wave rates
      (normalBook i) P T (executed i) r fee fields normal
      (bookLoss i) (bookPrice i) sources signed read jets
    have sameWidth : d i.succ = executed i := by
      apply Subtype.ext
      change bandWidth par depth h (i.val+1-1)=bandWidth par depth h i.val
      rw [Nat.add_sub_cancel]
    refine ⟨withNormalFields P fields,⟨held,step.1⟩,step.1,?_⟩
    rw [sameWidth]
    exact step.2
  obtain ⟨T,family,first,retained,recur,mean⟩:=
    first_mean_by_predecessor_refinement_from_origin (q:=q) (m:=m) stress dual basis site rates cost positive
      enough order C keep' width loss reserve margin small last initial transition
  exact ⟨T,family,first,fun i=>(retained i).1,fun i=>(retained i).2,recur,mean⟩

#print axioms first_mean_by_native_return_transitions_from_origin

theorem first_mean_by_native_return_transitions
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (positive : 0 < depth) (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*depth)
    (order : Fin (depth+1) → ℕ) (C : ℝ)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (normalBook : Fin depth → NativeGridSeedCosts)
    (bookLoss : ∀ i,((normalBook i).mean 0).loss = 0)
    (bookPrice : ∀i,(((normalBook i).mean 0).coefficient:ℝ)≤((cost.mean 0).coefficient:ℝ)/2) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h (i.val-1),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let executed := fun i : Fin depth => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ (P : PhysicalBand n M) (count : ℕ) (fields : Fin count → QuarticMeanField n M),
        keep i T (withNormalFields P fields) ∧
        (finiteNormalMean Finset.univ fields).field=P.normal.field ∧
        Nonempty (SpatialNormalMeanSources (q:=q) stress dual basis site phase wave
          stage m rates (normalBook i) (0:Fin 2).castSucc count fields 0) ∧
        ∃ signed : idx→X→ChartForm X,
          (∀ a, EqOn (chartTensorField (site.chart a) (P.defect site T).val)
            (signed a) (site.chart a).target) ∧
          (∀ a, ForcingJet (order i.succ) (executed i) (site.chart a).target (site.obs a)
            (signed a) r)) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, Nonempty (LocalNormals S site (family i) (N+2) v
        (((cost.mean 0).coefficient:ℝ)/2))) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) :=
  fun width loss reserve margin small last initial returnAt ↦
    first_mean_by_native_return_transitions_from_origin (q:=q) (m:=m)
      stress dual basis site rates cost positive enough order C keep phase wave normalBook bookLoss bookPrice
      width loss reserve margin small last initial (fun i T _ paid↦returnAt i T paid)

#print axioms first_mean_by_native_return_transitions

end PhysicalBand
end CriticalEmbedding.Feedback
