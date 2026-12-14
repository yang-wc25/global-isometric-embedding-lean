import CriticalEmbedding.Feedback.NativeHarmonicForcedSlot
import CriticalEmbedding.Convergence.NativeSelectedHarmonicInput

/-!
# Cost of the forced normal term at the selected wavelength

For each nonzero label the registered sampling theorem gives the ratio
of the incoming wavelength to the square of the actual profile width.
Use this very ratio to charge the derivative of the carrier. The
coefficient is independent of the incoming amplitude and of the label.
-/

noncomputable section
open Set Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {d : ℝ // 0 < d}

private theorem native_harmonic_force_fee_nonneg (dim N : ℕ) (B₁ invoice : ℝ) :
    0 ≤ nativeHarmonicForceFee dim N B₁ invoice := by
  have comp := registered_comp_nn N (max 1 B₁) invoice
  unfold nativeHarmonicForceFee
  positivity

/-- The full order J+1 is used before taking the velocity. The factor
two covers all four harmonics without increasing the loss exponent. -/
def nativeHarmonicForcedRate (dim J : ℕ) (freq : ℝ≥0) (B₁ invoice : ℝ) : ForcingSeedRate :=
  ForcingSeedRate.fixed ⟨2*((1+(2:ℝ)^J*(2*(freq:ℝ))) *
    nativeHarmonicForceFee dim (J+1) B₁ invoice), by
      have fee := native_harmonic_force_fee_nonneg dim (J+1) B₁ invoice
      positivity⟩

/-- The two normal corrections together use one velocity slot. The
source bound and the slot use precisely the same wavelength. -/
theorem ForcingSeedRate.Pays.native_harmonic_forced
    {source : ForcingSeedRate} {h δ τ amount : ℝ} {i : ℕ}
    (paid : source.Pays h δ τ i amount)
    (hp : 0 < h) (dp : 0 < δ) (unit : δ ≤ 1) (scale : Pos)
    (ratio : δ/(scale:ℝ)^2 ≤ 2)
    (dim J : ℕ) (freq : ℝ≥0) (B₁ invoice : ℝ) :
    let normal := nativeHarmonicForceFee dim (J+1) B₁ invoice
    let rate := nativeHarmonicForcedRate dim J freq B₁ invoice
    (source.times rate).Pays h δ τ (i+1)
      ((1+(2:ℝ)^J*(2*(freq:ℝ))) * (normal*amount/(scale:ℝ)^2)) := by
  intro normal rate
  let L := 1+(2:ℝ)^J*(2*(freq:ℝ))
  have cn : 0 ≤ normal := native_harmonic_force_fee_nonneg dim (J+1) B₁ invoice
  have ln : 0 ≤ L := by unfold L; positivity
  have bound : ((scale:ℝ)^2)⁻¹ ≤ 2 * δ^(-3/2:ℝ) := by
    have low : ((scale:ℝ)^2)⁻¹ ≤ 2/δ := by
      apply (le_div_iff₀ dp).mpr
      rwa [mul_comm, ← div_eq_mul_inv]
    rw [div_eq_mul_inv, show δ⁻¹ = δ^(-1:ℝ) by rw [Real.rpow_neg_one]] at low
    exact low.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge dp unit (by norm_num)) (by norm_num))
  apply paid.mul_slot hp dp (mul_nonneg ln (div_nonneg (mul_nonneg cn paid.nonneg) (sq_nonneg _)))
  calc
    _ = amount*(L*normal)*((scale:ℝ)^2)⁻¹ := by unfold L; ring
    _ ≤ amount*(L*normal)*(2 * δ^(-3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left bound (mul_nonneg paid.nonneg (mul_nonneg ln cn))
    _ = amount * rate.value h δ τ 1 := by
      have fee : (rate.coefficient:ℝ) = 2*(L*normal) := rfl
      have zero : (rate.loss:ℝ) = 0 := rfl
      simp only [ForcingSeedRate.value,fee,zero,neg_zero,zero_mul,Real.rpow_zero,mul_one,Nat.cast_one]
      ring

#print axioms ForcingSeedRate.Pays.native_harmonic_forced

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype idx] [DecidableEq idx] [CompactSpace M] [T2Space M]

local notation "X" => CriticalEmbedding.E n
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- The folded source budget comes from the original observed velocity
windows. Retain both orientations at the same selected scale, and charge
the actual two normal corrections at the next degree. -/
theorem RegisteredGridSpectrum.native_selected_forced_rows
    {L : Site} {U V W : Weight} {stage : Fin 3} {Cut : Type*} [Fintype Cut]
    (G : RegisteredGridSpectrum L U V W stage Cut)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (a : Fin G.count)
    (single : (mixedGridLabel G.labels a).support.card ≤ 1)
    {r : ℕ} (par : PhysicalFeedbackParameters n r)
    (width : L.exponent = blockExponent r+2*par.β)
    (small : L.amplitude ≤ nativeHarmonicSamplingCap par.β)
    (o : idx → X) (index : Fin n → ℤ) (owner : idx) (J dim : ℕ) (freq : ℝ≥0) (B₁ invoice : ℝ)
    (C : ℝ≥0) (primary second third : ForcingSeedRate) :
    let N := J+1
    let cell := mixedGridCell G.labels a
    let m := mixedGridLabel G.labels a
    let origin := G.origin cell
    let mesh := L.nativeRadialMesh r
    let mask := physicalGridMask L.atlas L.center L.scale o mesh origin index
    let F := nativeHarmonicOwnerMask L owner mask
    let φ := L.phase origin
    let wave := L.wavelength origin
    let rows := fun w ↦ quarticFoldedSourceRows j (U.carriers φ wave) (V.carriers φ wave)
      (W.carriers φ wave) (L.chart owner) (L.chart origin) w stage F
    let T := nativeHarmonicTransitionPrice L.atlas L.window L.closed L.inside N
    let bill := foldedPhysicalSeedRate j N T (ForcingSeedRate.fixed C) primary second third stage
    let τ := par.β+par.η
    let price := bill.positiveRate.value L.amplitude L.δ τ stage.val
    let d : {s : ℝ // 0 < s} := ⟨Real.sqrt (L.amplitude^(blockExponent r+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos L.positive _)⟩
    let force := nativeHarmonicForceFee dim N B₁ invoice
    let nextRate := bill.positiveRate.times (nativeHarmonicForcedRate dim J freq B₁ invoice)
    let ready := fun w (scale : Pos) =>
      ForcingJet N scale univ univ (rows w).1 price ∧ ForcingJet N scale univ univ (rows w).2 price
    G.body cell = physicalGridSourceBody L.atlas L.center L.scale o mesh origin index →
    (G.partition cell : M → ℝ) = mask →
    (L.chart origin).symm '' Metric.ball (nativeGridCenter (o origin) mesh index)
      (materialGridRadius n mesh) ⊆ L.window owner →
    ((tsupport mask).Nonempty → ForcingJet N mesh univ univ F C) →
    (∀ z ∈ L.obs origin, L.observedVelocityWindow U origin N mesh primary τ 0 z) →
    (1 ≤ stage.val → ∀ z ∈ L.obs origin, L.observedVelocityWindow V origin N mesh second τ 1 z) →
    (2 ≤ stage.val → ∀ z ∈ L.obs origin, L.observedVelocityWindow W origin N mesh third τ 2 z) →
    0 < price ∧ ∃ l ∈ G.palette cell, ∃ (k : ℕ) (hk : 0 < k),
      let w := Finsupp.single l (k:ℤ)
      let scale := nativeHarmonicWidth d k hk
      k ≤ stage.val+2 ∧ k ≤ 4 ∧ (m = w ∨ m = -w) ∧
      (∃ z ∈ G.body cell, ∃ u v, foldedIntegerSource (L.forcing U V W stage origin u v z) w ≠ 0) ∧
      (scale:ℝ) ≤ (mesh:ℝ) ∧ L.δ/(scale:ℝ)^2 = (k:ℝ)/2 ∧
      ready m scale ∧ ready w scale ∧
      nextRate.Pays L.amplitude L.δ τ (stage.val+1)
        ((1+(2:ℝ)^J*(2*(freq:ℝ))) * (force*price/(scale:ℝ)^2)) := by
  intro N cell m origin mesh mask F φ wave rows T bill τ price d force nextRate ready
    body same win jet first two three
  obtain ⟨_,_,pos,l,member,k,hk,degree,upper,sign,active,fit,ratio,bound,raw,oriented,_⟩ :=
    G.native_selected_harmonic_input j a single par width small o index owner N C
      primary second third body same win jet first two three
  let scale := nativeHarmonicWidth d k hk
  have both (w : κ →₀ ℤ)
      (paid : IntegerReturnInput univ univ (tsupport F) (scale:ℝ) N price (rows w)) :
      ready w scale :=
    ⟨⟨paid.1,paid.1.of_le (by simp),pos.le,fun p hp z hz => (paid.2.2.2 p hp z hz).1⟩,
     ⟨paid.2.1,paid.2.1.of_le (by simp),pos.le,fun p hp z hz => (paid.2.2.2 p hp z hz).2⟩⟩
  have source : bill.positiveRate.Pays L.amplitude L.δ τ stage.val price := ⟨pos.le,le_rfl⟩
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have unit : L.δ ≤ 1 := Real.rpow_le_one L.positive.le L.small L.exponent_nonneg
  exact ⟨pos,l,member,k,hk,degree,upper,sign,active,fit,ratio,both m raw,
    both (Finsupp.single l (k:ℤ)) oriented,
    source.native_harmonic_forced L.positive dp unit scale bound dim J freq B₁ invoice⟩

#print axioms RegisteredGridSpectrum.native_selected_forced_rows

end CriticalEmbedding.Convergence
end
