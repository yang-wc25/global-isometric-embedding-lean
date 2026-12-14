import CriticalEmbedding.Feedback.SpatialMenuPurchase

/-! Use the larger of the two physical wavelengths at each stage as
the spacing of a new material grid. The original common spacing is
used only for numerical upper bounds. The stencil, partition and
selected word purchases below all belong to the new grid. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

local notation "Pos" => {v : ℝ // 0 < v}

/-- Both radial widths dominate the coarse square root by at least
the power x/1280. The transition constant is fixed before the state. -/
def radialMeshLimit (n r : ℕ) (B : ℝ≥0) : Pos :=
  ⟨fixedSourceThreshold (1+(B:ℝ)*2*((n:ℝ)+1)) (blockExponent r/1280) (1/2),
   (fixedSourceThreshold_spec (by positivity : 0 ≤ 1+(B:ℝ)*2*((n:ℝ)+1))
     (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1280))
     (by norm_num : (0:ℝ) < 1/2)).1⟩

theorem radialMeshLimit_spec {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    (B : ℝ≥0) {h : ℝ} (hp : 0 < h) (small : h ≤ (radialMeshLimit n r B:ℝ)) :
    h ≤ 1/2 ∧ h^(blockExponent r/64) ≤ 1/2 ∧
    ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r + 2*P.β →
      Real.sqrt (h^y) ≤ Real.sqrt (h^blockExponent r) ∧
      (B:ℝ)*2*((n:ℝ)+1)*Real.sqrt (h^blockExponent r) ≤ 4*(33*h^(y/2-y/640)/128) := by
  let C := (B:ℝ)*2*((n:ℝ)+1)
  have cp : 0 ≤ C := by unfold C; positivity
  have loss : 0 < blockExponent r/1280 := div_pos (blockExponent_pos r) (by norm_num)
  have entry := fixedSourceThreshold_spec (show 0 ≤ 1+C by positivity) loss (by norm_num : (0:ℝ) < 1/2)
  have one : h ≤ 1 := small.trans entry.2.1.le
  have paid := entry.2.2 h 1 hp small zero_lt_one le_rfl 1 le_rfl (1+C) (by positivity) le_rfl
  rw [one_mul,pow_one,mul_comm] at paid
  have power : 0 ≤ h^(blockExponent r/1280) := Real.rpow_nonneg hp.le _
  rw [add_mul,one_mul] at paid
  have bound : h^(blockExponent r/64) ≤ h^(blockExponent r/1280) :=
    Real.rpow_le_rpow_of_exponent_ge hp one (by linarith only [blockExponent_pos r])
  refine ⟨small.trans (min_le_left _ _),
    bound.trans ((le_add_of_nonneg_right (mul_nonneg cp power)).trans paid),?_⟩
  intro y band
  have range : blockExponent r ≤ y ∧ y ≤ blockExponent r + blockExponent r/4096 := by
    rcases band with rfl | rfl
    · exact ⟨le_rfl,le_add_of_nonneg_right (div_nonneg (blockExponent_pos r).le (by norm_num))⟩
    · exact ⟨le_add_of_nonneg_right (by linarith only [P.beta_pos]),add_le_add le_rfl P.fine_width⟩
  have gain : blockExponent r/1280 + (y/2-y/640) ≤ blockExponent r*(1/2) := by
    linarith only [range.2,blockExponent_pos r]
  refine ⟨Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hp one range.1),?_⟩
  calc
    C*Real.sqrt (h^blockExponent r) = C*h^(blockExponent r*(1/2)) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    _ ≤ C*h^(blockExponent r/1280 + (y/2-y/640)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp one gain) cp
    _ = C*h^(blockExponent r/1280)*h^(y/2-y/640) := by
      rw [Real.rpow_add hp]
      exact (mul_assoc C _ _).symm
    _ ≤ (4*33/128)*h^(y/2-y/640) :=
      mul_le_mul_of_nonneg_right (((le_add_of_nonneg_left power).trans paid).trans
        (by norm_num : (1:ℝ)/2 ≤ 4*33/128)) (Real.rpow_nonneg hp.le _)
    _ = 4*(33*h^(y/2-y/640)/128) := by ring

/-- Reduce the external allowance and target. In particular the
unrounded sampling losses, actual amplitudes and coefficients of all
three modal returns are unchanged. -/
def SamplingPrices.forRadialMesh {Test : Type*} (p : SamplingPrices Test)
    (n r : ℕ) (B : ℝ≥0) : SamplingPrices Test :=
  {p with
    allowance := ⟨min (p.allowance:ℝ) (radialMeshLimit n r B:ℝ),
      lt_min p.allowance.2 (radialMeshLimit n r B).2⟩
    target := ⟨min (p.target:ℝ) (1/2),lt_min p.target.2 (by norm_num)⟩}

private theorem entry_cap_mono (r : ℕ) (a b : Pos) (le : (a:ℝ) ≤ b) :
    physicalFeedbackEntryCap r (a:ℝ)⁻¹ 1 ≤ physicalFeedbackEntryCap r (b:ℝ)⁻¹ 1 := by
  unfold physicalFeedbackEntryCap fixedSourceThreshold
  refine min_le_min le_rfl ?_
  have ap := a.2
  have bp := b.2
  refine Real.rpow_le_rpow (by positivity) ?_ (inv_pos.mpr (physicalFeedbackGain_pos r)).le
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ a.2 le) zero_le_one) le_rfl)

private theorem gram_limit_of_halves {K h ε : ℝ} (kp : 0 ≤ K) (hp : 0 < h) (ep : 0 < ε)
    (low : h ≤ 1/2) (power : h^ε ≤ 1/2) (fee : K*h^ε ≤ 1/2) :
    h ≤ fixedSourceThreshold K ε 1 := by
  refine le_min low ?_
  have bound : h^ε ≤ 1/(K+1) := by
    apply (le_div_iff₀ (by positivity : 0 < K+1)).mpr
    rw [mul_comm,add_mul,one_mul]
    linarith only [power,fee]
  have take := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) bound (inv_pos.mpr ep).le
  rw [← Real.rpow_mul hp.le,mul_inv_cancel₀ ep.ne',Real.rpow_one] at take
  exact take

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

/-- The funded fraction with the additional phase collar pays the
ordinary grid entry cap with the unmodified spectral fraction. -/
theorem fundedFraction_le_common (plan : SpatialGridPriceBook) (r : ℕ) :
    (fundedFraction j dual basis ag geometry collar plan r:ℝ) ≤
      commonMaterialMeshFraction j dual basis (plan.inverse r) (plan.kernel r) (plan.seed r) ag := by
  let C := commonMaterialDeterminantPrice (plan.seed r).determinant
  let w := commonMaterialSpectralFraction
    (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
  have low : min (min 1 (w:ℝ)) ((collar.radius:ℝ)/2) ≤ (w:ℝ) :=
    (min_le_left _ _).trans (min_le_right _ _)
  exact min_le_min le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right low
      (mul_nonneg (add_nonneg (Real.sqrt_nonneg (n:ℝ)) zero_le_one) C.2.le)))

/-- A price actually elected inside a finite menu pays the cap for
the same three inverses and the same kernel chosen for the full menu.
This includes the added unit in the fourth Gram threshold. -/
theorem ChargedSamplingPrice.radial_limits {Test : Type*} [Fintype Test]
    {orders : SamplingOrders} {loss : SamplingLosses Test} {plan : SpatialGridPriceBook}
    {price : SamplingPrices Test} {r : ℕ} {B : ℝ≥0}
    (paid : ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
      orders loss r plan (price.forRadialMesh n r B))
    {h : ℝ} (hp : 0 < h) (small : h ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    h ≤ commonMaterialGridCap (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis (plan.inverse r)
      (plan.kernel r) (plan.seed r) ag geometry r (samplingGrade r) ∧
    ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r + 2*P.β →
      Real.sqrt (h^y) ≤ Real.sqrt (h^blockExponent r) ∧
      (B:ℝ)*2*((n:ℝ)+1)*Real.sqrt (h^blockExponent r) ≤ 4*(33*h^(y/2-y/640)/128) := by
  intro P
  obtain ⟨_,_,_,_,_,_,_,_,_,_,limits⟩ := paid
  obtain ⟨bounds,gram,_⟩ := limits h hp small
  have early : h ≤ (radialMeshLimit n r B:ℝ) := bounds.1.trans (min_le_right _ _)
  obtain ⟨half,power,fit⟩ := radialMeshLimit_spec P B hp early
  let rate := fourthAt (q:=q) j dual basis ag geometry plan r
  have charge : (rate.coefficient:ℝ)*h^(blockExponent r/64) ≤ 1/2 :=
    gram.trans ((min_le_left _ _).trans (min_le_right _ _))
  have entry := entry_cap_mono r (fundedFraction j dual basis ag geometry collar plan r)
    (commonMaterialMeshFraction j dual basis (plan.inverse r) (plan.kernel r) (plan.seed r) ag)
    (fundedFraction_le_common j dual basis ag geometry collar plan r)
  refine ⟨le_min ?_ (gram_limit_of_halves rate.coefficient.2 hp
      (div_pos (blockExponent_pos r) (by norm_num)) half power charge),fit⟩
  exact small.trans (min_le_min entry le_rfl)

#print axioms radialMeshLimit
#print axioms radialMeshLimit_spec
#print axioms SamplingPrices.forRadialMesh
#print axioms fundedFraction_le_common
#print axioms ChargedSamplingPrice.radial_limits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
