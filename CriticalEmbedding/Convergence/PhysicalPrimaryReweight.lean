import CriticalEmbedding.Convergence.PhysicalFreshRegister

/-! Exact scaling of the *oscillatory* paired source by the same mass as
the physical mean.  No positivity of the mass and no division by it. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff Topology Classical TensorProduct
namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Op" => (X →L[ℝ] Y)
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

/-- The inverse physical carrier is used only to strip its phase. -/
def recoveredPair (τ : ℂ) (T S : Op) : Op × Op :=
  ((τ⁻¹).re • T - (τ⁻¹).im • S, (-(τ⁻¹).im) • T - (τ⁻¹).re • S)

private theorem chart_velocity (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (H : M → Y)
    (smoothH : ContMDiff IM IY ∞ H) (P : X → Y) (diff : DifferentiableAt ℝ P z) (ρ : ℝ)
    (same : H ∘ (e.symm : X → M) =ᶠ[𝓝 z] ρ • P) :
    (actualVelocity (I := IM) H (e.symm z)).comp (inverseChartTangent e z) = ρ • fderiv ℝ P z := by
  let T := ρ • ContinuousLinearMap.id ℝ Y
  have der : HasFDerivAt (ρ • P) (T.comp (fderiv ℝ P z)) z :=
    T.hasFDerivAt.comp z diff.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro u
  have base := fderiv_chart_repr_apply H e he hz (smoothH.contMDiffAt.mdifferentiableAt (by simp)) u
  rw [same.fderiv_eq,der.fderiv] at base
  exact base.symm

theorem full_pair_scale {W : QuarticWeight n M} (tab : WeightCarrierTable W) (slot : Fin W.count)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target)
    (sim : ContMDiff IM IY ∞ (W.imagField slot))
    (P Q : X → Y) (hp : DifferentiableAt ℝ P z) (hq : DifferentiableAt ℝ Q z) (ρ : ℝ)
    (re : W.realField slot ∘ (e.symm : X → M) =ᶠ[𝓝 z] ρ • P)
    (im : W.imagField slot ∘ (e.symm : X → M) =ᶠ[𝓝 z] ρ • Q) :
    fullIntegerVelocityOperators tab e z (some slot) =
      ρ • recoveredPair (tab.phase slot z) (fderiv ℝ P z) (fderiv ℝ Q z) := by
  have a := chart_velocity e he z hz _ (W.realSmooth slot) P hp ρ re
  have b := chart_velocity e he z hz _ sim Q hq ρ im
  simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,a,b]
  let τ := (tab.phase slot z)⁻¹
  let F₁ := fderiv ℝ P z
  let F₂ := fderiv ℝ Q z
  apply Prod.ext
  · change τ.re • (ρ • F₁) - τ.im • (ρ • F₂) = ρ • (τ.re • F₁ - τ.im • F₂)
    rw [smul_sub,smul_comm ρ τ.re,smul_comm ρ τ.im]
  · change (-τ.im) • (ρ • F₁) - τ.re • (ρ • F₂) = ρ • ((-τ.im) • F₁ - τ.re • F₂)
    rw [smul_sub,smul_comm ρ (-τ.im),smul_comm ρ τ.re]

private theorem scaleRead (ρ : ℝ) (A B : Y × Y) :
    squareRead (ρ • A) (ρ • B) = ((ρ:ℂ)^2)*squareRead A B := by
  simp [squareRead,real_inner_smul_left,real_inner_smul_right] <;> ring

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
theorem squareStress_scale (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ρ : ℝ) (A : Op × Op) (s : S) :
    squareStress j (ρ • A) s = (ρ:ℂ)^2*squareStress j A s := by
  have add (U : Op × Op) (a b : S) : squareStress j U (a+b) =
      squareStress j U a + squareStress j U b := by
    simp only [squareStress,map_add,Complex.ofReal_add]
    ring
  let eq := fun t ↦ squareStress j (ρ • A) t = (ρ:ℂ)^2*squareStress j A t
  have lift (t : X ⊗[ℝ] X) : eq (j.symm (symmetricSquareQuotient X t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp [eq,squareStress]
    | tmul u v =>
      change eq (j.symm (symmetricSquareProduct X u v))
      unfold eq
      rw [squareStress_read,squareStress_read]
      exact scaleRead ρ (A.1 u,A.2 u) (A.1 v,A.2 v)
    | add a b ha hb =>
      unfold eq at ha hb ⊢
      rw [map_add,map_add,add,add,ha,hb,mul_add]
  have test (t : SymmetricSquare X) : eq (j.symm t) := by
    induction t using Submodule.Quotient.induction_on with
    | _ x => exact lift x
  have done₀ := test (j s)
  rw [j.symm_apply_apply] at done₀
  exact done₀

/-- No strict positivity at the boundary of the support is required. -/
theorem mass_switch (weight jac a : ℝ) (hw : 0 ≤ weight) (hj : 0 ≤ jac) :
    Real.sqrt jac*Real.sqrt (weight*a) = Real.sqrt weight*Real.sqrt (jac*a) := by
  rw [Real.sqrt_mul hw,Real.sqrt_mul hj,mul_left_comm]

/-- Read the actual rebilled source on an arbitrary kernel projection.
The two mass factors are constants on the observing chart and no
derivative is spent on the mask amplitude α or the chosen gain. -/
theorem primary_half_reweight {F : Type*} {q : ℕ}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (mask : X → ℝ) (inside : tsupport mask ⊆ (site.chart «D».source).target)
    (z : X) (s : S) (P Q : X → Y)
    (hp : DifferentiableAt ℝ P z) (hq : DifferentiableAt ℝ Q z)
    (sim : ContMDiff IM IY ∞ (U.weight.imagField slot))
    (weight jac α gain : ℝ) (hw : 0 ≤ weight) (hj : 0 ≤ jac) (hg : 0 ≤ gain) :
    let ρ := Real.sqrt weight*Real.sqrt (jac*(α^2*gain))
    let e := site.chart «D».source
    let W := «D».withFoldedSource j site U U U 0 mask
    let phase := materialIntegerPhase (Finsupp.single (.inl slot.val : Key) 1)
      (site.phase «D».source) (site.wavelength «D».source)
    let A := recoveredPair (phase z) (fderiv ℝ P z) (fderiv ℝ Q z)
    e ∈ maximalAtlas IM ∞ M → z ∈ e.target →
    U.weight.realField slot ∘ (e.symm : X → M) =ᶠ[𝓝 z] ρ • P →
    U.weight.imagField slot ∘ (e.symm : X → M) =ᶠ[𝓝 z] ρ • Q →
    ((W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ))/2 =
      ((weight*(jac*(α^2*gain)) : ℝ):ℂ) * ((mask z:ℂ)*squareStress j A s/2) := by
  intro ρ e W phase A he hz re im
  let tab := WeightCarrierTable.integer U.weight U.label (site.phase «D».source) (site.wavelength «D».source)
  have source : tab.phase slot = phase := by
    change materialIntegerPhase (U.label slot) _ _ = _
    rw [named]
  have scale : (ρ:ℂ)^2 = ((weight*(jac*(α^2*gain)) : ℝ):ℂ) := by
    have r : ρ^2 = weight*(jac*(α^2*gain)) := by
      unfold ρ
      rw [mul_pow,Real.sq_sqrt hw,Real.sq_sqrt (mul_nonneg hj (mul_nonneg (sq_nonneg α) hg))]
    exact_mod_cast r
  apply (primary_half_pulled j site U named slot «D» dbl mask inside z s).trans
  change (mask z:ℂ)*squareStress j (fullIntegerVelocityOperators tab e z (some slot)) s/2 = _
  rw [full_pair_scale tab slot e he z hz sim P Q hp hq ρ re im,source,squareStress_scale,scale]
  dsimp only [A]
  ring

#print axioms primary_half_reweight
end CriticalEmbedding.Convergence.FreshRegister
end
