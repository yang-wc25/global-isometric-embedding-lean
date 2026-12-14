import CriticalEmbedding.Feedback.PhysicalBandAtoms

/-! At every point where the cut is nonzero, the original mark and
Jacobian both have unit weight. All its angular atoms therefore carry
one common, strictly positive history factor, including before pruning. -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)

def AngularPlateau (d : Pos) (cut : X → ℝ) (region : Set X) : Prop :=
  ∀ (a : I) (x : X), x ∈ region → cut x ≠ 0 →
    ∃ hx : x ∈ «D».domain,
    let z : «D».domain := ⟨x,hx⟩
    let slot := G.labels z a
    let t := G.historyIntensity pol T C degree d z slot.1 slot.2
    1/2 ≤ t ∧ x ∈ (G.plan a).tube.centerWindow ∧
      ∀ θ : Kθ, ((G.menu a).mark θ ((d:ℝ),x)).weight = 1 ∧
        G.historyWeight pol T C degree a d x θ = t

theorem angular_plateau (d : Pos) (cut : X → ℝ) (region : Set X)
    (inside : ∀ x ∈ region, cut x ≠ 0 → x ∈ «D».domain)
    (active : ∀ a, region ⊆ (G.plan a).tube.centerWindow)
    (unit : ∀ a, G.jacobian a = (fun _ => 1))
    (one : ∀ a (θ : Kθ) x, ((G.menu a).mark θ ((d:ℝ),x)).weight = 1)
    (reserve : ∀ z : «D».domain, ∀ b j, 1/2 ≤ G.historyIntensity pol T C degree d z b j) :
    G.AngularPlateau pol T C degree d cut region := by
  intro a x hx used
  have carry := active a hx
  have domain := inside x hx used
  refine ⟨domain,reserve _ _ _,carry,?_⟩
  intro θ
  refine ⟨one a θ x,?_⟩
  simpa only [unit a,one a θ x,mul_one] using
    G.history_multipliers pol T C degree a d x domain carry θ

/-- The entire charged rule, including slots where the cut vanishes.
The last identity transports every scalar moment of the same rule. -/
theorem charged_angular_rule (a : I) (r d : Pos) (χ cut : X → ℝ) (x : X)
    (region : Set X) (hx : x ∈ region) (mask : 0 ≤ cut x) (plate : cut x * χ x = cut x)
    (live : G.AngularPlateau pol T C degree d cut region) (density : ℝ≥0)
    (fixed : G.weights a = fun _ _ => density) {L : ℕ} (node : Fin L → Kθ) (u : Fin L → ℝ)
    (atom : Fin L → ℝ)
    (paid : ∀ b, atom b = G.law₀.real univ * (density:ℝ) * u b)
    (positive : ∀ b, 0 < atom b) :
    let charge := fun b => G.siteMass pol T C degree a r d (fun z => cut z * χ z) x (node b) (u b)
    let intensity := (G.mother pol a).siteIntensity (G.historyIntensity pol T C degree d) x
    let scale := ((r:ℝ)/d)^n * (cut x * intensity)
    ((r:ℝ)/d)^n * cut x / 2 ≤ scale ∧
    (∀ b, charge b = scale * atom b ∧ (0 < charge b ↔ 0 < cut x)) ∧
    (∑ b, charge b) = scale * ∑ b, atom b ∧
    (∀ f : Fin L → ℝ, (∑ b, charge b • f b) = scale * ∑ b, atom b • f b) := by
  intro charge intensity scale
  have vol := pow_pos (div_pos r.property d.property) n
  have liveGain (nonzero : cut x ≠ 0) :
      1/2 ≤ intensity ∧ ∀ θ : Kθ, G.historyWeight pol T C degree a d x θ = intensity := by
    obtain ⟨hz,low,_,unit⟩ := live a x hx nonzero
    have val := G.mother_intensity pol a ⟨x,hz⟩ (G.historyIntensity pol T C degree d)
    exact ⟨low.trans_eq val.symm,fun θ => (unit θ).2.trans val.symm⟩
  have lower : ((r:ℝ)/d)^n * cut x / 2 ≤ scale := by
    by_cases zero : cut x = 0
    · simp only [scale,zero,mul_zero,zero_mul,zero_div,le_refl]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (liveGain zero).1 mask) vol.le
    dsimp only [scale]
    simpa only [div_eq_mul_inv,mul_assoc,one_mul] using h
  have exactCharge (b : Fin L) : charge b = scale * atom b := by
    dsimp only [charge,scale,siteMass,siteFactor]
    rw [paid b,fixed,plate]
    by_cases zero : cut x = 0
    · simp only [zero,mul_zero,zero_mul]
    rw [(liveGain zero).2]
    ring
  refine ⟨lower,?_,?_,?_⟩
  · intro b
    refine ⟨exactCharge b,?_⟩
    rw [exactCharge]
    constructor
    · intro h
      refine lt_of_le_of_ne mask ?_
      intro miss
      simp only [scale,← miss,zero_mul,mul_zero,lt_self_iff_false] at h
    · intro h
      exact mul_pos (lt_of_lt_of_le (div_pos (mul_pos vol h) (by norm_num)) lower) (positive b)
  · simp only [exactCharge,Finset.mul_sum]
  · intro f
    simp only [exactCharge,smul_eq_mul,Finset.mul_sum,mul_assoc]

#print axioms AngularPlateau
#print axioms angular_plateau
#print axioms charged_angular_rule
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
