import CriticalEmbedding.Feedback.FreshRadialMounted

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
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

/-- The aperture sample is installed independently of the centre test.
This retains the comparison field even when the eventual physical body is empty. -/
theorem freshRadial_comparison (B : FixedGaussianMaterial site)
    (U V : X → Y) (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    {rad ρ : ℝ} (rp : 0 < rad) (gap : 2*rad < ρ)
    (cut : B.cutoff = (fun y => χ (rad • y))) :
    let d := (B.width:ℝ)
    let off := GaussianPrimary.offset B.center d
    let narrow := fun z => χ (ρ • off z)
    ∃ Z : FixedGaussianMaterial site,
      Z.source = B.source ∧ Z.center = B.center ∧ Z.width = B.width ∧
      Z.frequency = B.frequency ∧ Z.body ⊆ B.body ∩ tsupport narrow ∧
      Z.body ⊆ Metric.closedBall B.center (d*(2/ρ)) ∧
      (∀ y ∈ Z.body, ∀ j, |(y-B.center) j| ≤ d*(3/rad)) ∧
      Z.nativeReal = narrow • U ∧ Z.nativeImag = narrow • V ∧
      ∀ y : X, let z := B.center + d • y
        let t := B.frequency y / d
        let a := (d^2)⁻¹ * narrow z
        GaussianPrimary.envelope y • Z.realShape y =
          a • (Real.cos t • U z + Real.sin t • V z) ∧
        GaussianPrimary.envelope y • Z.imagShape y =
          a • (Real.cos t • V z - Real.sin t • U z) := by
  intro d off narrow
  let live := fun _ : X => (1:ℝ)
  have whole : tsupport live = univ := by simp [live,tsupport,Function.support]
  have α : freshRadialCenter live B.center (d*(2/ρ)) ≠ 0 := by
    have yes : Metric.closedBall B.center (d*(2/ρ)) ⊆ tsupport live := by rw [whole]; exact subset_univ _
    rw [freshRadialCenter,if_pos yes]
    exact one_ne_zero
  have take := freshRadial_mounted B U V su sv χ smooth unit supp rp gap cut live
  dsimp only at take
  rw [if_neg α] at take
  obtain ⟨Z,cz,z,w,f,cover,_,_,box,re,im,profiles⟩ := take
  have collar := freshRadial_aperture_support B χ unit supp rp gap cut
  exact ⟨Z,cz,z,w,f,cover,(cover.trans inter_subset_right).trans
    (collar.1.trans inter_subset_right),box,re,im,profiles⟩

def freshRadialPhysical (Z : Θ → FixedGaussianMaterial site) (α : ℝ) (θ : Θ) :
    FixedGaussianMaterial site :=
  if α = 0 then (Z θ).masked (fun _ => 0) contDiff_const else Z θ

theorem freshRadialPhysical_safe (Z : Θ → FixedGaussianMaterial site) (mask : X → ℝ)
    (c : X) (r : ℝ) (body : ∀ θ, (Z θ).body ⊆ Metric.closedBall c r) (θ : Θ) :
    let α := freshRadialCenter mask c r
    let T := freshRadialPhysical Z α θ
    T.source = (Z θ).source ∧ T.center = (Z θ).center ∧ T.width = (Z θ).width ∧
    T.frequency = (Z θ).frequency ∧ T.body ⊆ (Z θ).body ∩ tsupport mask ∧
    (α = 0 → T.body = ∅) ∧ (α ≠ 0 → T = Z θ) := by
  intro α T
  by_cases h : α = 0
  · have dead : T.body = ∅ := by
      have sub : T.body ⊆ tsupport (fun _ : X => (0:ℝ)) := by
        rw [show T = (Z θ).masked (fun _ => 0) contDiff_const from if_pos h]
        exact ((Z θ).masked_body_subset (fun _ => 0) contDiff_const).trans inter_subset_right
      have he : tsupport (fun _ : X => (0:ℝ)) = ∅ := by simp [tsupport,Function.support]
      exact Set.eq_empty_of_subset_empty (sub.trans he.le)
    refine ⟨?_,?_,?_,?_,?_,fun _ => dead,fun nh => False.elim (nh h)⟩
    · simp only [T,freshRadialPhysical,if_pos h] <;> rfl
    · simp only [T,freshRadialPhysical,if_pos h] <;> rfl
    · simp only [T,freshRadialPhysical,if_pos h] <;> rfl
    · simp only [T,freshRadialPhysical,if_pos h] <;> rfl
    · rw [dead]; exact empty_subset _
  · have same : T = Z θ := if_neg h
    have good : Metric.closedBall c r ⊆ tsupport mask := by
      by_contra miss
      exact h (if_neg miss)
    rw [same]
    exact ⟨rfl,rfl,rfl,rfl,subset_inter Subset.rfl ((body θ).trans good),
      fun z => False.elim (h z),fun _ => rfl⟩

/-- Mark first, select actual nodes, then apply each occurrence mass. -/
def freshRadialSelected (src : Θ → FixedGaussianMaterial site)
    (jac α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ) :
    GlobalSamplingPrimary J n M :=
  (((FixedGaussianMaterial.family src).reweight
    (fun θ => jac * (α^2 * intensity θ))).select pick).reweight weight

theorem freshRadial_read_one (G : GlobalSamplingPrimary Θ n M) (ρ : Θ → ℝ)
    (nn : ∀ θ, 0 ≤ ρ θ) (ob : OpenPartialHomeomorph M X) (θ : Θ) (y : X) :
    (G.reweight ρ).chartMean ob θ y = ρ θ • G.chartMean ob θ y :=
  (G.select (fun _ : Set.Icc (0:ℝ) 1 => θ)).chartMean_reweight
    (fun _ => ρ θ) (fun _ => nn θ) ob ⟨0,le_rfl,zero_le_one⟩ y

theorem freshRadialSelected_chart (Z : Θ → FixedGaussianMaterial site)
    {jac : ℝ} (α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ j, 0 ≤ weight j)
    (ob : OpenPartialHomeomorph M X) (j : J) (y : X) :
    (freshRadialSelected Z jac α intensity pick weight).chartMean ob j y =
      (weight j * (jac * (α^2 * intensity (pick j)))) •
        (FixedGaussianMaterial.family Z).chartMean ob (pick j) y := by
  let G := FixedGaussianMaterial.family Z
  let P := G.reweight (fun θ => jac * (α^2 * intensity θ))
  have atom := freshRadial_read_one (P.select pick) weight hw ob j y
  change (freshRadialSelected Z jac α intensity pick weight).chartMean ob j y =
    weight j • P.chartMean ob (pick j) y at atom
  have mass := freshRadial_read_one G (fun θ => jac * (α^2 * intensity θ))
    (fun θ => mul_nonneg hj (mul_nonneg (sq_nonneg α) (hi θ))) ob (pick j) y
  change P.chartMean ob (pick j) y = _ at mass
  rw [atom,mass,smul_smul]

/-- The discarded carrier has empty support, not just a zero coefficient.
The comparison still uses the full narrow input even in that case. -/
theorem freshRadialPhysical_chart (Z : Θ → FixedGaussianMaterial site)
    {jac : ℝ} (α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ j, 0 ≤ weight j)
    (ob : OpenPartialHomeomorph M X) (j : J) (y : X) :
    (freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight).chartMean ob j y =
      (weight j * (jac * (α^2 * intensity (pick j)))) •
        (FixedGaussianMaterial.family Z).chartMean ob (pick j) y := by
  rw [freshRadialSelected_chart _ _ _ _ _ hj hi hw]
  by_cases hz : α = 0
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [hz,ContinuousLinearMap.smul_apply,smul_eq_mul]
  · rw [show freshRadialPhysical Z α = Z from funext (fun θ => if_neg hz)]

/-- Actual occurrence by occurrence, not a comparison on a test-only field.
The first term is the untruncated narrow mark at the raw centre value.
The second is the physically supported mark selected with its true mass. -/
theorem freshRadialPhysical_payment {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^P.β ≤ 1/4)
    (mask : X → ℝ) (c : X) (A : ℝ)
    {m : ℕ} {ell : Pos} {O S : Set X} (op : IsOpen O) (inside : S ⊆ O)
    (Z : Θ → FixedGaussianMaterial site) (ob : OpenPartialHomeomorph M X)
    (pick : J → Θ) (j : J) (u v : X) {jac : ℝ} (intensity : Θ → ℝ) (weight : J → ℝ)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ j, 0 ≤ weight j)
    {p q t b : ℝ} :
    let G := FixedGaussianMaterial.family Z
    let θ := pick j
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)⟩
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^P.β)
    let N := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let α := freshRadialCenter mask c (d*(2/ρ))
    let price := |(1/2:ℝ)| * (2^m*p*q + 2^m*t*b)
    (∀ ν, (Z ν).body ⊆ Metric.closedBall c (d*(2/ρ))) →
    ForcingJet N w univ univ mask A →
    ForcingJet m ell O S (fun y => weightChartVelocity ob (G.realPosition θ) y u) p →
    ForcingJet m ell O S (fun y => weightChartVelocity ob (G.realPosition θ) y v) q →
    ForcingJet m ell O S (fun y => weightChartVelocity ob (G.imagPosition θ) y u) t →
    ForcingJet m ell O S (fun y => weightChartVelocity ob (G.imagPosition θ) y v) b →
    let T := freshRadialPhysical Z α
    ((T θ).body ⊆ (Z θ).body ∩ tsupport mask ∧ (α = 0 → (T θ).body = ∅)) ∧
    ForcingJet m ell O S
      (fun y => gain * ((freshRadialSelected Z jac (mask c) intensity pick weight).chartMean ob j y u v -
        (freshRadialSelected T jac α intensity pick weight).chartMean ob j y u v))
      (|weight j * (jac * intensity θ)| * (a^(1/8+1/40:ℝ) * A^2) * price) := by
  intro G θ e w d ρ N gain α price body jets ru rv iu iv T
  have safe := freshRadialPhysical_safe Z mask c (d*(2/ρ)) body θ
  refine ⟨⟨safe.2.2.2.2.1,safe.2.2.2.2.2.1⟩,?_⟩
  have paid := freshRadialCenter_chart P ap small thin mask c A op inside
    G ob θ u v ru rv iu iv (hw j) hj (hi θ) jets
  apply ForcingJet.congr op inside paid
  intro y _
  have expand (x : ℝ) :=
    freshRadial_read_one G (fun _ => weight j * (jac * (x^2 * intensity θ)))
      (fun _ => mul_nonneg (hw j) (mul_nonneg hj (mul_nonneg (sq_nonneg x) (hi θ)))) ob θ y
  change gain * ((freshRadialSelected Z jac (mask c) intensity pick weight).chartMean ob j y u v -
    (freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight).chartMean ob j y u v) =
    gain * ((G.reweight (fun _ => weight j * (jac * ((mask c)^2 * intensity θ)))).chartMean ob θ y u v -
      (G.reweight (fun _ => weight j * (jac * (α^2 * intensity θ)))).chartMean ob θ y u v)
  rw [freshRadialSelected_chart Z (mask c) intensity pick weight hj hi hw ob j y,
    freshRadialPhysical_chart Z α intensity pick weight hj hi hw ob j y, expand (mask c), expand α] <;> rfl

#print axioms freshRadial_comparison
#print axioms freshRadialPhysical_payment

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
