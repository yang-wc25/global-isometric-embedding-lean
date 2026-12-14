import CriticalEmbedding.Convergence.NativeHarmonicSampling
import CriticalEmbedding.Convergence.NativeHarmonicOwnerInput
import CriticalEmbedding.Convergence.NativeRadialGridPurchase

/-!
# Signed observations at the frequency selected on the actual radial grid

The witness for a nonzero folded coefficient lies in the source chart.
The mask and both stress slots are transported to the owner chart. The
character is evaluated at the corresponding point of the source chart.
-/

noncomputable section
open Set Filter Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff NNReal ComplexConjugate
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Label" => κ →₀ ℤ

/-- The opposite representative conjugates both the phase and the
principal. This identity uses a chart transition even for the phase. -/
theorem native_harmonic_oriented_principal
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U V W : Weight) (stage : Fin 3)
    (origin owner : idx) (F : X → ℝ) (m w : Label) (orientation : m = w ∨ m = -w) :
    let ob := L.chart origin
    let e := L.chart owner
    let φ := L.phase origin
    let wave := L.wavelength origin
    let rows := fun a ↦ quarticFoldedSourceRows j (U.carriers φ wave)
      (V.carriers φ wave) (W.carriers φ wave) e ob a stage F
    ∀ u v z : X,
      let t := ob (e.symm z)
      (materialIntegerPhase m φ wave t * integerReturnPrincipal j (rows m) u v z).re =
      (materialIntegerPhase w φ wave t * integerReturnPrincipal j (rows w) u v z).re := by
  intro ob e φ wave rows u v z t
  rcases orientation with same | flip
  · rw [same]
  have ph : materialIntegerPhase (-w) φ wave t = conj (materialIntegerPhase w φ wave t) := by
    simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using materialIntegerPhase_sub w 0 φ wave t
  have row : integerReturnPrincipal j (rows (-w)) u v z =
      conj (integerReturnPrincipal j (rows w) u v z) := by
    unfold rows
    rw [quarticFoldedSourceRows_neg]
    simp [integerReturnPrincipal] <;> ring
  rw [flip,ph,row,← map_mul,Complex.conj_re]

variable [Fintype idx] [DecidableEq idx] [CompactSpace M] [T2Space M]

/-- The nonzero selection itself activates the owner mask price. The
initial velocity, the actual quadratic output and the cubic output
are charged only at the stages where they occur. -/
theorem RegisteredGridSpectrum.native_selected_harmonic_input
    {L : Site} {U V W : Weight} {stage : Fin 3} {Cut : Type*} [Fintype Cut]
    (G : RegisteredGridSpectrum L U V W stage Cut)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (a : Fin G.count)
    (single : (mixedGridLabel G.labels a).support.card ≤ 1)
    {r : ℕ} (par : PhysicalFeedbackParameters n r)
    (width : L.exponent = blockExponent r+2*par.β)
    (small : L.amplitude ≤ nativeHarmonicSamplingCap par.β)
    (o : idx → X) (index : Fin n → ℤ) (owner : idx) (N : ℕ)
    (C : ℝ≥0) (primary second third : ForcingSeedRate) :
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
    G.body cell = physicalGridSourceBody L.atlas L.center L.scale o mesh origin index →
    (G.partition cell : M → ℝ) = mask →
    (L.chart origin).symm '' Metric.ball (nativeGridCenter (o origin) mesh index)
      (materialGridRadius n mesh) ⊆ L.window owner →
    ((tsupport mask).Nonempty → ForcingJet N mesh univ univ F C) →
    (∀ z ∈ L.obs origin, L.observedVelocityWindow U origin N mesh primary τ 0 z) →
    (1 ≤ stage.val → ∀ z ∈ L.obs origin, L.observedVelocityWindow V origin N mesh second τ 1 z) →
    (2 ≤ stage.val → ∀ z ∈ L.obs origin, L.observedVelocityWindow W origin N mesh third τ 2 z) →
    (tsupport (G.partition cell)).Nonempty ∧ F = nativeHarmonicOwnerMask L owner (G.partition cell) ∧
    0 < price ∧ ∃ l ∈ G.palette cell, ∃ (k : ℕ) (hk : 0 < k),
      let w := Finsupp.single l (k:ℤ)
      let scale := nativeHarmonicWidth d k hk
      k ≤ stage.val+2 ∧ k ≤ 4 ∧ (m = w ∨ m = -w) ∧
      (∃ z ∈ G.body cell, ∃ u v, foldedIntegerSource (L.forcing U V W stage origin u v z) w ≠ 0) ∧
      (scale:ℝ) ≤ (mesh:ℝ) ∧ L.δ/(scale:ℝ)^2 = (k:ℝ)/2 ∧ L.δ/(scale:ℝ)^2 ≤ 2 ∧
      IntegerReturnInput univ univ (tsupport F) (scale:ℝ) N price (rows m) ∧
      IntegerReturnInput univ univ (tsupport F) (scale:ℝ) N price (rows w) ∧
      ∀ u v z : X,
        let t := L.chart origin ((L.chart owner).symm z)
        (materialIntegerPhase m φ wave t * integerReturnPrincipal j (rows m) u v z).re =
        (materialIntegerPhase w φ wave t * integerReturnPrincipal j (rows w) u v z).re := by
  intro cell m origin mesh mask F φ wave rows T bill τ price d body same win jet first two three
  obtain ⟨l,used,k,hk,degree,limit,sign,nonzero⟩ := G.native_harmonic_index a single
  have live : (tsupport mask).Nonempty := by
    obtain ⟨z,hz,_⟩ := nonzero
    have member : z ∈ G.body cell := hz
    rw [body] at member
    obtain ⟨x,hx,_⟩ := member
    exact ⟨x,hx⟩
  have placed : tsupport mask ⊆ L.window owner := by
    unfold mask
    rw [← physicalGridSourceBody_inverse_image L o mesh origin index]
    exact (Set.image_mono (physicalGridSourceBody_ball L o mesh origin index)).trans win
  have unit : (mesh:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one L.positive.le L.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  have hτ : 0 ≤ τ := add_nonneg par.beta_pos.le par.eta_pos.le
  obtain ⟨positive,paid⟩ := native_harmonic_owner_input j L origin owner U V W stage N mesh
    primary second third τ unit hτ o index C placed (jet live) first two three
  let w := Finsupp.single l (k:ℤ)
  let scale := nativeHarmonicWidth d k hk
  obtain ⟨fit,exactRatio,ratio⟩ :=
    (native_harmonic_sampling (x:=blockExponent r) L.positive par.beta_pos small).2 k hk limit
  have delta : L.δ = L.amplitude^(blockExponent r+2*par.β) := by
    unfold MixedPhysicalSite.δ
    rw [width]
  refine ⟨?_,?_,positive,l,used,k,hk,degree,limit,sign,nonzero,fit,?_,?_,
    (paid m).at_smaller_width scale.2 fit,(paid w).at_smaller_width scale.2 fit,
    native_harmonic_oriented_principal j L U V W stage origin owner F m w sign⟩
  · rw [same]
    exact live
  · rw [same]
  · rw [delta]
    exact exactRatio
  · rw [delta]
    exact ratio

#print axioms native_harmonic_oriented_principal
#print axioms RegisteredGridSpectrum.native_selected_harmonic_input

end CriticalEmbedding.Convergence
end
