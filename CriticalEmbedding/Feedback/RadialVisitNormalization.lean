import CriticalEmbedding.Feedback.VisitPlateau
import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! Normalize the actual two-phase family by the centre visit count.
The multiplier is constant on the manifold. Its price bound also holds
for an empty visit family. Every mixed Gram term keeps both multipliers.
-/

noncomputable section
open Set Filter Metric Manifold Bundle
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Feedback

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {I : Type*} [Fintype I] {c : X} {d r : ℝ}

/-- The price estimate does not need a nonempty visit family. In the
zero-count case Lean's real division gives the zero multiplier. -/
theorem visitGain_bound (χ : I → X → ℝ) (hd : 0 < d) (hr : 0 < r)
    (smooth : ∀ i, Continuous (χ i))
    (plateau : ∀ i y, c+d • y ∈ tsupport (χ i) → ‖y‖ < r →
      χ i =ᶠ[𝓝 (c+d • y)] fun _ => 1) (target : ℝ) :
    |visitGain χ c target| ≤ |target| := by
  obtain ⟨k,_,_,count⟩ := visitMask_count χ hd hr smooth plateau
  unfold visitGain
  rw [count c (mem_ball_self (mul_pos hd hr))]
  by_cases hk : k = 0
  · simpa only [hk,Nat.cast_zero,div_zero,abs_zero] using abs_nonneg target
  have one : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have count_nonnegative : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  rw [abs_div,abs_of_nonneg count_nonnegative]
  exact div_le_self (abs_nonneg target) one

/-- Scaling a complete paid read by this fixed multiplier does not
increase its price, including all derivatives at the original width. -/
theorem visitGain_jet {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Type*} [Fintype I] (χ : I → E n → ℝ) {c : E n} {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (smooth : ∀ i, Continuous (χ i))
    (plateau : ∀ i y, c+d • y ∈ tsupport (χ i) → ‖y‖ < r →
      χ i =ᶠ[𝓝 (c+d • y)] fun _ => 1)
    (target : ℝ) (unit : |target| ≤ 1)
    {δ : {s:ℝ // 0<s}} {Ω Z : Set (E n)} {f : E n → V} {fee : ℝ}
    (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (paid : Convergence.ForcingJet N δ Ω Z f fee) :
    Convergence.ForcingJet N δ Ω Z (visitGain χ c target • f) fee := by
  exact (Convergence.ForcingJet.scale op inside (visitGain χ c target) paid).increase
    (mul_le_of_le_one_left paid.budget.2.1
      ((visitGain_bound χ hd hr smooth plateau target).trans unit))

#print axioms visitGain_bound
#print axioms visitGain_jet

end CriticalEmbedding.Feedback

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing CriticalEmbedding.Phase1
open CriticalEmbedding.Feedback CriticalEmbedding.Correction.Phase1
open GlobalEmbedding.Offline GlobalEmbedding.Paper
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Both positions use the same signed multiplier from the already
chosen cutoff family. There is no new physical or angular choice. -/
def GlobalSamplingPrimary.normalizeVisits (G : GlobalSamplingPrimary Θ n M)
    {Visit : Θ → Type*} [∀ θ, Fintype (Visit θ)]
    (χ : ∀ θ, Visit θ → X → ℝ) (center : Θ → X) (target : Θ → ℝ) :
    GlobalSamplingPrimary Θ n M where
  realPosition θ := visitGain (χ θ) (center θ) (target θ) • G.realPosition θ
  imagPosition θ := visitGain (χ θ) (center θ) (target θ) • G.imagPosition θ
  realSmooth θ := contMDiff_const_rescale _ (G.realSmooth θ) _
  imagSmooth θ := contMDiff_const_rescale _ (G.imagSmooth θ) _

/-- Keep both signed multipliers in every ordered cross term. -/
theorem radial_cross_rescale (F H : M → Y)
    (sf : ContMDiff IM IY ∞ F) (sh : ContMDiff IM IY ∞ H) (a b : ℝ) :
    metricCrossTerm (I:=IM) (a • F) (b • H) =
      (a*b) • metricCrossTerm (I:=IM) F H := by
  funext x
  ext u v
  change inner ℝ (actualVelocity (I:=IM) (a • F) x u)
      (actualVelocity (I:=IM) (b • H) x v) +
    inner ℝ (actualVelocity (I:=IM) (b • H) x u)
      (actualVelocity (I:=IM) (a • F) x v) =
    (a*b)*(inner ℝ (actualVelocity (I:=IM) F x u) (actualVelocity (I:=IM) H x v) +
      inner ℝ (actualVelocity (I:=IM) H x u) (actualVelocity (I:=IM) F x v))
  rw [show actualVelocity (I:=IM) (a • F) x = _ from ambientDerivative_const_rescale F sf a x,
    show actualVelocity (I:=IM) (b • H) x = _ from ambientDerivative_const_rescale H sh b x]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem radial_metric_rescale (F : M → Y)
    (sf : ContMDiff IM IY ∞ F) (a : ℝ) (x : M) (u v : TangentSpace IM x) :
    inducedMetric (I:=IM) (a • F) x u v = a^2*inducedMetric (I:=IM) F x u v := by
  change inner ℝ (actualVelocity (I:=IM) (a • F) x u)
      (actualVelocity (I:=IM) (a • F) x v) =
    a^2*inner ℝ (actualVelocity (I:=IM) F x u) (actualVelocity (I:=IM) F x v)
  rw [show actualVelocity (I:=IM) (a • F) x = _ from ambientDerivative_const_rescale F sf a x]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

/-- The actual normalized two-phase mean, before any comparison to a
nominal Gaussian. The exact factor is the square of the visit gain. -/
theorem GlobalSamplingPrimary.chartMean_normalizeVisits (G : GlobalSamplingPrimary Θ n M)
    {Visit : Θ → Type*} [∀ θ, Fintype (Visit θ)]
    (χ : ∀ θ, Visit θ → X → ℝ) (center : Θ → X) (target : Θ → ℝ)
    (e : OpenPartialHomeomorph M X) (θ : Θ) (z : X) :
    (G.normalizeVisits χ center target).chartMean e θ z =
      (visitGain (χ θ) (center θ) (target θ))^2 • G.chartMean e θ z := by
  ext u v
  let x := e.symm z
  let a := inverseChartTangent e z u
  let b := inverseChartTangent e z v
  let κ := visitGain (χ θ) (center θ) (target θ)
  change (1/2:ℝ)*(inducedMetric (I:=IM) (κ • G.realPosition θ) x a b +
    inducedMetric (I:=IM) (κ • G.imagPosition θ) x a b) =
    κ^2*((1/2:ℝ)*(inducedMetric (I:=IM) (G.realPosition θ) x a b +
      inducedMetric (I:=IM) (G.imagPosition θ) x a b))
  rw [radial_metric_rescale _ (G.realSmooth θ),radial_metric_rescale _ (G.imagSmooth θ)]
  ring

/-- The reference and physical strain scale are unchanged. -/
theorem radial_strain_rescale (F H : M → Y)
    (sh : ContMDiff IM IY ∞ H) (σ a : ℝ) :
    linearStrain (I:=IM) σ F (a • H) = a • linearStrain (I:=IM) σ F H := by
  funext x
  ext u v
  change σ⁻¹*(inner ℝ (actualVelocity (I:=IM) F x u)
      (actualVelocity (I:=IM) (a • H) x v) +
    inner ℝ (actualVelocity (I:=IM) (a • H) x u) (actualVelocity (I:=IM) F x v)) =
    a*(σ⁻¹*(inner ℝ (actualVelocity (I:=IM) F x u) (actualVelocity (I:=IM) H x v) +
      inner ℝ (actualVelocity (I:=IM) H x u) (actualVelocity (I:=IM) F x v)))
  rw [show actualVelocity (I:=IM) (a • H) x = _ from ambientDerivative_const_rescale H sh a x]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Read the very same real field on its original observer and scale. -/
theorem GlobalSamplingPrimary.normalizeVisits_real_jet
    (G : GlobalSamplingPrimary Θ n M)
    {Visit : Θ → Type*} [∀ θ, Fintype (Visit θ)]
    (χ : ∀ θ, Visit θ → X → ℝ) (center : Θ → X) (target : Θ → ℝ)
    (θ : Θ) {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (smooth : ∀ i, Continuous (χ θ i))
    (plateau : ∀ i y, center θ+d • y ∈ tsupport (χ θ i) → ‖y‖ < r →
      χ θ i =ᶠ[𝓝 (center θ+d • y)] fun _ => 1)
    (unit : |target θ| ≤ 1)
    {N : ℕ} {δ : {s:ℝ // 0<s}} {Ω Z : Set X} {fee : ℝ}
    (e : OpenPartialHomeomorph M X) (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (paid : ForcingJet N δ Ω Z (G.realPosition θ ∘ (e.symm : X → M)) fee) :
    ForcingJet N δ Ω Z ((G.normalizeVisits χ center target).realPosition θ ∘
      (e.symm : X → M)) fee :=
  visitGain_jet (χ θ) hd hr smooth plateau (target θ) unit op inside paid

theorem GlobalSamplingPrimary.normalizeVisits_imag_jet
    (G : GlobalSamplingPrimary Θ n M)
    {Visit : Θ → Type*} [∀ θ, Fintype (Visit θ)]
    (χ : ∀ θ, Visit θ → X → ℝ) (center : Θ → X) (target : Θ → ℝ)
    (θ : Θ) {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (smooth : ∀ i, Continuous (χ θ i))
    (plateau : ∀ i y, center θ+d • y ∈ tsupport (χ θ i) → ‖y‖ < r →
      χ θ i =ᶠ[𝓝 (center θ+d • y)] fun _ => 1)
    (unit : |target θ| ≤ 1)
    {N : ℕ} {δ : {s:ℝ // 0<s}} {Ω Z : Set X} {fee : ℝ}
    (e : OpenPartialHomeomorph M X) (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (paid : ForcingJet N δ Ω Z (G.imagPosition θ ∘ (e.symm : X → M)) fee) :
    ForcingJet N δ Ω Z ((G.normalizeVisits χ center target).imagPosition θ ∘
      (e.symm : X → M)) fee :=
  visitGain_jet (χ θ) hd hr smooth plateau (target θ) unit op inside paid

/-- The complete real strain keeps its already purchased price. The
same source and observer occur on both sides of the equality. -/
theorem GlobalSamplingPrimary.normalizeVisits_real_strain
    (G : GlobalSamplingPrimary Θ n M)
    {Visit : Θ → Type*} [∀ θ, Fintype (Visit θ)]
    (χ : ∀ θ, Visit θ → X → ℝ) (center : Θ → X) (target : Θ → ℝ)
    (θ : Θ) {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (smooth : ∀ i, Continuous (χ θ i))
    (plateau : ∀ i y, center θ+d • y ∈ tsupport (χ θ i) → ‖y‖ < r →
      χ θ i =ᶠ[𝓝 (center θ+d • y)] fun _ => 1)
    (unit : |target θ| ≤ 1)
    {N : ℕ} {δ : {s:ℝ // 0<s}} {Ω Z : Set X} {fee : ℝ}
    (F : M → Y) (σ : ℝ) (e : OpenPartialHomeomorph M X)
    (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (paid : ForcingJet N δ Ω Z
      (chartTensorField e (linearStrain (I:=IM) σ F (G.realPosition θ))) fee) :
    ForcingJet N δ Ω Z (chartTensorField e (linearStrain (I:=IM) σ F
      ((G.normalizeVisits χ center target).realPosition θ))) fee := by
  change ForcingJet N δ Ω Z (chartTensorField e (linearStrain (I:=IM) σ F
    (visitGain (χ θ) (center θ) (target θ) • G.realPosition θ))) fee
  rw [radial_strain_rescale F _ (G.realSmooth θ),chartTensorField_smul]
  exact visitGain_jet (χ θ) hd hr smooth plateau (target θ) unit op inside paid

theorem GlobalSamplingPrimary.normalizeVisits_imag_strain
    (G : GlobalSamplingPrimary Θ n M)
    {Visit : Θ → Type*} [∀ θ, Fintype (Visit θ)]
    (χ : ∀ θ, Visit θ → X → ℝ) (center : Θ → X) (target : Θ → ℝ)
    (θ : Θ) {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (smooth : ∀ i, Continuous (χ θ i))
    (plateau : ∀ i y, center θ+d • y ∈ tsupport (χ θ i) → ‖y‖ < r →
      χ θ i =ᶠ[𝓝 (center θ+d • y)] fun _ => 1)
    (unit : |target θ| ≤ 1)
    {N : ℕ} {δ : {s:ℝ // 0<s}} {Ω Z : Set X} {fee : ℝ}
    (F : M → Y) (σ : ℝ) (e : OpenPartialHomeomorph M X)
    (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (paid : ForcingJet N δ Ω Z
      (chartTensorField e (linearStrain (I:=IM) σ F (G.imagPosition θ))) fee) :
    ForcingJet N δ Ω Z (chartTensorField e (linearStrain (I:=IM) σ F
      ((G.normalizeVisits χ center target).imagPosition θ))) fee := by
  change ForcingJet N δ Ω Z (chartTensorField e (linearStrain (I:=IM) σ F
    (visitGain (χ θ) (center θ) (target θ) • G.imagPosition θ))) fee
  rw [radial_strain_rescale F _ (G.imagSmooth θ),chartTensorField_smul]
  exact visitGain_jet (χ θ) hd hr smooth plateau (target θ) unit op inside paid

#print axioms GlobalSamplingPrimary.normalizeVisits
#print axioms radial_cross_rescale
#print axioms GlobalSamplingPrimary.chartMean_normalizeVisits
#print axioms radial_strain_rescale
#print axioms CriticalEmbedding.Endpoint.GlobalSamplingPrimary.normalizeVisits_real_jet
#print axioms CriticalEmbedding.Endpoint.GlobalSamplingPrimary.normalizeVisits_imag_jet
#print axioms CriticalEmbedding.Endpoint.GlobalSamplingPrimary.normalizeVisits_real_strain
#print axioms CriticalEmbedding.Endpoint.GlobalSamplingPrimary.normalizeVisits_imag_strain

end CriticalEmbedding.Endpoint
