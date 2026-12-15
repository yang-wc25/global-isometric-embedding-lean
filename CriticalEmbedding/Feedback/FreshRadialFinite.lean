import CriticalEmbedding.Feedback.FreshRadialObserved
import CriticalEmbedding.Convergence.PhysicalPrimaryGrowingProfiles

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
  {Θ J : Type*}
local notation "IM" => 𝓘(ℝ,X)
variable {I P : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- The irreversible support change only consumes the exact additional charge
of the selected, already reweighted Gram entries. No atom is counted twice,
including repeated labels and labels removed by the boundary test. -/
theorem freshRadial_selected_sum [Fintype J]
    (U V : GlobalSamplingPrimary J n M) (ob : OpenPartialHomeomorph M X)
    {z : X} (inside : z ∈ ob.target) (u v : X) (gain : ℝ)
    {m k : ℕ} (hk : k ≤ m) {ell : Pos} (fee : J → ℝ)
    (row : ∀ j, ForcingJet m ell ob.target {z}
      (fun y => gain * (U.chartMean ob j y u v - V.chartMean ob j y u v)) (fee j))
    (target : X → ChartForm X) {before : ℝ}
    (paid : Nonempty (QuarticComponentJet
      (fun y => target y u v - (∑ j, gain • U.chartMean ob j y) u v) z k ell before)) :
    Nonempty (QuarticComponentJet
      (fun y => target y u v - (∑ j, gain • V.chartMean ob j y) u v) z k ell
      (before + ∑ j, fee j)) := by
  let mean := fun j => fun y => gain • U.chartMean ob j y
  let actual := fun j => fun y => gain • V.chartMean ob j y
  have angle (j : J) (_ : 0 < (1:ℝ)) :
      Nonempty (QuarticComponentJet
        (fun y => actual j y u v - mean j y u v) z k ell (fee j)) := by
    have sub : ({z} : Set X) ⊆ ob.target := singleton_subset_iff.mpr inside
    have charge : ForcingJet m ell ob.target {z}
        (fun y => actual j y u v - mean j y u v) (fee j) := by
      apply ForcingJet.congr ob.open_target sub (ForcingJet.neg ob.open_target sub (row j))
      intro y _
      simp only [actual, mean, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.neg_apply]
      ring
    refine ⟨⟨ob.target,ob.open_target,inside,
      (charge.smooth.of_le (by simp)).contDiffWithinAt inside,?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen _ ob.open_target inside]
    exact charge.budget.2.2 k hk z (mem_singleton _)
  have unit (f : ChartForm X) : (1:ℝ) • f = f := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,one_mul]
  have price := registered_cell_quadrature_jet (fun _ : J => (1:ℝ)) (fun _ => zero_le_one)
    target mean actual u v z k ell.property.le fee
    (by simpa only [unit,mean] using paid) angle
  simpa only [unit,one_mul,actual] using price

/-- Only the total reachable intensity enters. Losses of up to 1/40 in
the angular selector are paid by the spare exponent, with no cardinality
factor and no inverse central amplitude. -/
theorem freshRadial_angular_sum {A B a loss I₀ : ℝ} [Fintype J]
    (ap : 0 < a) (small : a ≤ 1) (allowed : loss ≤ 1/40)
    (mass cost : J → ℝ) (nonneg : ∀ j, 0 ≤ mass j)
    (total : (∑ j, mass j) ≤ a^(-loss)*I₀)
    (cap : ∀ j, cost j ≤ B) (bn : 0 ≤ B) :
    (∑ j, mass j * (a^(1/8+1/40:ℝ) * A^2) * cost j) ≤
      a^(1/8:ℝ) * I₀ * A^2 * B := by
  have price : 0 ≤ a^(1/8+1/40:ℝ)*A^2 :=
    mul_nonneg (Real.rpow_nonneg ap.le _) (sq_nonneg _)
  have inn : 0 ≤ I₀ := by
    by_contra! bad
    exact (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ap (-loss)) bad).not_ge
      ((Finset.sum_nonneg (fun j _ => nonneg j)).trans total)
  calc
    _ ≤ ∑ j, mass j * (a^(1/8+1/40:ℝ) * A^2) * B := by
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (cap j)
        (mul_nonneg (nonneg j) price))
    _ = (∑ j, mass j) * (a^(1/8+1/40:ℝ) * A^2) * B := by rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (a^(-loss)*I₀) * (a^(1/8+1/40:ℝ) * A^2) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right total price) bn
    _ = a^(-loss+(1/8+1/40):ℝ) * I₀ * A^2 * B := by rw [Real.rpow_add ap (-loss) (1/8+1/40:ℝ)]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bn
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ inn
      apply Real.rpow_le_rpow_of_exponent_ge ap small
      linarith only [allowed]

/-- A uniform bound for all true transition fees. The mark is selected
only after both the cutoff and the frequency cap have been purchased. -/
theorem freshRadial_menu_uniform (G : GrowingPrimaryMenu I P n) (m : ℕ) (C : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}, ∀ p ∈ G.parameters, ∀ (B₀ : FixedGaussianMaterial site),
    B₀.frequency = (G.mark p).frequency →
    ∀ (b : L) (z : X),
    let cost := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
    let base := spatialPrimaryNativePrice m ‖B₀.frequency‖ ((2:ℝ≥0)^(m+1)*C*G.positionPrice (m+1))
    let fee := if (site.chart b).symm z ∈ B₀.chart.symm '' B₀.body then packetTransitionPrice cost m * base else 0
    ∀ u v : X, (2:ℝ)^m*(‖u‖ * fee)*(‖v‖ * fee) ≤ B*(packetTransitionPrice cost m)^2*(‖u‖ * ‖v‖) := by
  let price (p : P) :=
    spatialPrimaryNativePrice m ‖(G.mark p).frequency‖ ((2:ℝ≥0)^(m+1)*C*G.positionPrice (m+1))
  have reg : Continuous price := by
    have h := G.smoothMark.frequency.continuous.norm
    unfold price spatialPrimaryNativePrice
    exact continuous_const.mul ((continuous_const.mul
      ((continuous_const.max h).pow _)).mul continuous_const)
  obtain ⟨B,buy⟩ := G.compactParameters.exists_bound_of_continuousOn reg.continuousOn
  refine ⟨(2:ℝ)^m * B^2,by positivity,?_⟩
  intro site p hp B₀ same b z cost₀ base fee u v
  have cap : fee^2 ≤ (packetTransitionPrice cost₀ m)^2 * B^2 := by
    by_cases hit : (site.chart b).symm z ∈ B₀.chart.symm '' B₀.body
    · have bound : |price p| ≤ B := by simpa only [Real.norm_eq_abs] using buy p hp
      have sameFee : fee = packetTransitionPrice cost₀ m * price p := by
        dsimp only [fee,base]
        rw [if_pos hit,same] <;> rfl
      rw [sameFee,mul_pow,← sq_abs (price p)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) bound _) (sq_nonneg _)
    · simp only [fee,if_neg hit,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = (2:ℝ)^m * fee^2 * (‖u‖ * ‖v‖) := by ring
    _ ≤ (2:ℝ)^m * ((packetTransitionPrice cost₀ m)^2 * B^2) * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by positivity)) (by positivity)
    _ = _ := by ring

/-- A compact family of marked true fields buys all selected Gram errors
at once. No uncut-profile bound is an input: the fixed menu itself pays it. -/
theorem freshRadialPacket_finite [Fintype J] (G : GrowingPrimaryMenu I P n)
    (unit : ∀ y : X, ‖y‖ < 1 → G.cutoff y = 1)
    (supp : tsupport G.cutoff ⊆ Metric.closedBall (0:X) 2) (m : ℕ) :
    ∃ C : ℝ≥0, ∃ Bmax ≥ (0:ℝ), ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
      (s : L) (c : X) (param : Θ → P), (∀ θ, param θ ∈ G.parameters) →
    let a := site.amplitude
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rad := a^par.β
    let spatial : Pos := ⟨Real.sqrt (a^(e + 2*fourthExitSlope stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (spatial:ℝ)
    let gate : Pos := ⟨rad,Real.rpow_pos_of_pos site.positive _⟩
    let ρ := 2*Real.sqrt rad
    let N := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let ell : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    rad ≤ 1/4 → site.δ = a^(e + 2*fourthExitSlope stage) →
    ∀ (fit : primaryCutoffBody (fun y ↦ G.cutoff (rad • y)) c spatial ⊆ (site.chart s).target)
      (room : (site.chart s).symm '' primaryCutoffBody (fun y ↦ G.cutoff (rad • y)) c spatial ⊆ site.window s),
    let B₀ := fun θ => G.material site s (param θ) c spatial gate fit room
    ∃ Z : Θ → FixedGaussianMaterial site,
      (∀ θ, let B := Z θ
        B.source = s ∧ B.center = c ∧ (B.width:ℝ) = d ∧
        B.frequency = (G.mark (param θ)).frequency ∧ B.body ⊆ (B₀ θ).body ∧
        B.body ⊆ Metric.closedBall c (d*(2/ρ)) ∧
        (∀ y ∈ B.body, ∀ j, |(y-c) j| ≤ d*(3/rad)) ∧
        ∀ y : X, B.realShape y = G.cutoff (ρ • y) • (B₀ θ).cosine y ∧
          B.imagShape y = G.cutoff (ρ • y) • (B₀ θ).sine y) ∧
      ∀ (mask : X → ℝ) (A : ℝ), ForcingJet N w univ univ mask A →
      ∀ (pick : J → Θ) {jac : ℝ} (intensity : Θ → ℝ) (weight : J → ℝ),
      0 ≤ jac → (∀ θ, 0 ≤ intensity θ) → (∀ i, 0 ≤ weight i) →
      ∀ (b : L) (z : X), z ∈ site.obs b → ∀ u v : X,
      let α := freshRadialCenter mask c (d*(2/ρ))
      let ob := site.chart b
      let cost := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
      let T := freshRadialPhysical Z α
      let U := freshRadialSelected Z jac (mask c) intensity pick weight
      let V := freshRadialSelected T jac α intensity pick weight
      let price := fun j : J =>
        let θ := pick j
        let B := Z θ
        let base := spatialPrimaryNativePrice m ‖B.frequency‖ ((2:ℝ≥0)^(m+1)*C*G.positionPrice (m+1))
        let fee := if ob.symm z ∈ B.chart.symm '' B.body then packetTransitionPrice cost m * base else 0
        |weight j * (jac * intensity θ)| * (a^(1/8+1/40:ℝ) * A^2) *
          ((2:ℝ)^m*(‖u‖ * fee)*(‖v‖ * fee))
      (∀ loss I₀ : ℝ, loss ≤ 1/40 →
        (∑ j, |weight j * (jac * intensity (pick j))|) ≤ a^(-loss)*I₀ →
        (∑ j, price j) ≤ a^(1/8:ℝ) * I₀ * A^2 * (Bmax*(packetTransitionPrice cost m)^2*(‖u‖*‖v‖))) ∧
      (∀ j, let θ := pick j
        (T θ).body ⊆ (Z θ).body ∩ tsupport mask ∧ (α = 0 → (T θ).body = ∅)) ∧
      ∀ (k : ℕ), k ≤ m → ∀ (target : X → ChartForm X) (before : ℝ),
        Nonempty (QuarticComponentJet
          (fun y => target y u v - (∑ j, gain • U.chartMean ob j y) u v) z k ell before) →
        Nonempty (QuarticComponentJet
          (fun y => target y u v - (∑ j, gain • V.chartMean ob j y) u v) z k ell
          (before + ∑ j, price j)) := by
  obtain ⟨C,buy⟩ := freshRadialPacket_observed (M:=M) (L:=L) (Θ:=Θ) (J:=J)
    G.cutoff G.smoothCutoff unit supp m
  obtain ⟨Bmax,positive,maximal⟩ := freshRadial_menu_uniform (M:=M) (L:=L) G m C
  refine ⟨C,Bmax,positive,?_⟩
  intro site stage par s c param hitP a e w rad spatial d gate ρ N gain ell thin scale fit room B₀
  have early := fun θ => G.material_profile site s (param θ) c spatial gate fit room
    (hitP θ) (thin.trans (by norm_num)) (m+1) univ
  obtain ⟨Z,same,paid⟩ := buy (site:=site) par B₀ (fun θ => (B₀ θ).cosine) (fun θ => (B₀ θ).sine)
    (fun _ => G.positionPrice (m+1)) c thin scale (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun θ => (early θ).2.1) (fun θ => (early θ).2.2)
  refine ⟨Z,same,?_⟩
  intro mask A jets pick jac intensity weight hj hi hw b z hz u v α ob cost T U V price
  have hit : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have selected := fun j => paid mask A jets pick j intensity weight hj hi hw b z hz u v
  refine ⟨?_,(fun j => (selected j).1),?_⟩
  · intro loss I₀ allowed total
    let key (j : J) := |weight j * (jac * intensity (pick j))|
    let reading (j : J) :=
      let B := Z (pick j)
      let base := spatialPrimaryNativePrice m ‖B.frequency‖ ((2:ℝ≥0)^(m+1)*C*G.positionPrice (m+1))
      let fee := if ob.symm z ∈ B.chart.symm '' B.body then packetTransitionPrice cost m * base else 0
      (2:ℝ)^m*(‖u‖ * fee)*(‖v‖ * fee)
    exact freshRadial_angular_sum (A:=A) site.positive site.small allowed key reading
      (fun j => abs_nonneg _) total (fun j => maximal (param (pick j)) (hitP (pick j))
        (Z (pick j)) (same (pick j)).2.2.2.1 b z u v) (by positivity)
  intro k hk target before prior
  exact freshRadial_selected_sum U V ob hit u v gain hk (ell:=ell) price
    (fun j => (selected j).2) target prior

#print axioms freshRadialPacket_finite

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
