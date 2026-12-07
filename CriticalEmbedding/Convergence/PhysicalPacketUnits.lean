import CriticalEmbedding.Convergence.PhysicalQuarticComponents

/-!
# The same integer-carrier fields in physical reference units

The native comparison is the global map Ghat = s^(-1) Fbar. The local
carrier construction uses its actual derivative and the slope mu. After
restoring the reference Fbar, the same global real and imaginary fields
have the same principal symbol and the same transport error, with the
physical parameter sigma = s mu.

Only the reference is rescaled here. The actual packet fields, carrier,
wavelength, local observation window and all jet fees are unchanged.
In particular the transport fee is not charged an additional factor of
s or mu. The equality of normalized linear strains also transports the
mean equation at every quartic weight without changing its forcing.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- The cross term is linear in the actual reference derivative. The
displacement is the original global field on both sides. -/
theorem metricCrossTerm_reference_smul (F U : M → Y) (hF : ContMDiff IM IY ∞ F)
    (a : ℝ) (x : M) (v w : TangentSpace IM x) :
    metricCrossTerm (I := IM) (a • F) U x v w = a * metricCrossTerm (I := IM) F U x v w := by
  have velocity : actualVelocity (I := IM) (a • F) x = a • actualVelocity (I := IM) F x :=
    ambientDerivative_const_rescale F hF a x
  change inner ℝ (actualVelocity (I := IM) (a • F) x v) (actualVelocity (I := IM) U x w) +
      inner ℝ (actualVelocity (I := IM) U x v) (actualVelocity (I := IM) (a • F) x w) =
    a * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) U x w) +
      inner ℝ (actualVelocity (I := IM) U x v) (actualVelocity (I := IM) F x w))
  rw [velocity]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Scaling the reference and the slope together preserves the full
normalized linear strain, including all tangent slots. -/
theorem linearStrain_reference_smul (F U : M → Y) (hF : ContMDiff IM IY ∞ F)
    (a : ℝ) (ha : a ≠ 0) (μ : ℝ) :
    linearStrain (I := IM) (a*μ) (a • F) U = linearStrain (I := IM) μ F U := by
  funext x
  ext v w
  change (a*μ)⁻¹ * metricCrossTerm (I := IM) (a • F) U x v w =
    μ⁻¹ * metricCrossTerm (I := IM) F U x v w
  rw [metricCrossTerm_reference_smul F U hF a x v w,mul_inv_rev]
  calc
    _ = μ⁻¹ * ((a⁻¹*a) * metricCrossTerm (I := IM) F U x v w) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ha,one_mul]

/-- The true metric-path derivative has exactly one reference scale
factor. Its self-Gram term vanishes at t=0, without rescaling the field. -/
theorem deriv_actual_metric_path_reference_smul (F U : M → Y)
    (hF : ContMDiff IM IY ∞ F) (hU : ContMDiff IM IY ∞ U)
    (a : ℝ) (x : M) (v w : TangentSpace IM x) :
    deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun y ↦ (a • F) y + t • U y) x v w) 0 =
      a * deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun y ↦ F y + t • U y) x v w) 0 := by
  rw [deriv_actual_metric_path (a • F) U (contMDiff_const_rescale F hF a) hU,
    deriv_actual_metric_path F U hF hU]
  exact metricCrossTerm_reference_smul F U hF a x v w

/-- The tangent slots used by the component solver are those of the
same actual inverse chart, so no coordinate fee enters this equality. -/
theorem quartic_path_deriv_reference_smul (F U : M → Y)
    (hF : ContMDiff IM IY ∞ F) (hU : ContMDiff IM IY ∞ U) (a : ℝ)
    (e : OpenPartialHomeomorph M X) (v w z : X) :
    deriv (fun t : ℝ ↦ quarticPacketComponent e v w
      (inducedMetric (I := IM) (fun y ↦ (a • F) y + t • U y)) z) 0 =
      a * deriv (fun t : ℝ ↦ quarticPacketComponent e v w
        (inducedMetric (I := IM) (fun y ↦ F y + t • U y)) z) 0 :=
  deriv_actual_metric_path_reference_smul F U hF hU a (e.symm z)
    (inverseChartTangent e z v) (inverseChartTangent e z w)

/-- The demodulated identity of one actual mode changes from mu to
a mu when the reference changes from G to a G. Its transport function
and its measured local jet are copied from the same source packet. -/
def QuarticModeGerm.reference_rescale {V : QuarticModeField n M} {F : M → Y}
    (hF : ContMDiff IM IY ∞ F) (hI : ContMDiff IM IY ∞ V.imagField)
    {e : OpenPartialHomeomorph M X} {v w z : X} {k : ℕ}
    {μ δ wavelength fee : ℝ} {carrier principal : X → ℂ}
    (packet : QuarticModeGerm V F e v w z k μ δ wavelength fee carrier principal) (a : ℝ) :
    QuarticModeGerm V (a • F) e v w z k (a*μ) δ wavelength fee carrier principal := by
  refine ⟨packet.transport,packet.jet,packet.nonzero,?_⟩
  intro y hy
  have source := packet.demodulated y hy
  dsimp only at source ⊢
  rw [quartic_path_deriv_reference_smul F V.realField hF V.realSmooth a e v w y,
    quartic_path_deriv_reference_smul F V.imagField hF hI a e v w y]
  push_cast
  calc
    _ = (a : ℂ) * ((carrier y)⁻¹ *
        ((deriv (fun t : ℝ ↦ quarticPacketComponent e v w
          (inducedMetric (I := IM) (fun x ↦ F x + t • V.realField x)) y) 0 : ℂ) +
        Complex.I * (deriv (fun t : ℝ ↦ quarticPacketComponent e v w
          (inducedMetric (I := IM) (fun x ↦ F x + t • V.imagField x)) y) 0 : ℂ))) := by ring
    _ = _ := by rw [source]; ring

/-- The fields returned by the actual global carrier producer are smooth
in both components. Their native packet budget is independent of which
reference units describe the linearized metric equation. -/
theorem QuarticComponentData.ModeReady.reference_rescale {N : ℕ}
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X)
    (observe : ι → Set X) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (μ δ : ℝ) (m : ℕ) (j : Fin N) (V : QuarticModeField n M)
    (hI : ContMDiff IM IY ∞ V.imagField)
    (ready : D.ModeReady chart observe F μ δ m j V) (a : ℝ) :
    D.ModeReady chart observe (a • F) (a*μ) δ m j V := by
  intro b z hz
  obtain ⟨position,modes⟩ := ready b z hz
  refine ⟨position,?_⟩
  intro k hk v w
  exact ⟨QuarticModeGerm.reference_rescale hF hI (modes k hk v w).some a⟩

/-- The full mean residual is literally unchanged. This also applies to
the later quartic forcings built from the same already selected fields. -/
theorem QuarticComponentData.MeanReady.reference_rescale {N : ℕ}
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X)
    (observe : ι → Set X) (H : Tensor) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (μ δ : ℝ) (m : ℕ) (P : QuarticMeanField n M)
    (ready : D.MeanReady chart observe H F μ δ m P) (a : ℝ) (ha : a ≠ 0) :
    D.MeanReady chart observe H (a • F) (a*μ) δ m P := by
  intro b z hz
  obtain ⟨position,errors⟩ := ready b z hz
  refine ⟨position,?_⟩
  intro k hk v w
  simpa only [linearStrain_reference_smul F P.field hF a ha μ] using errors k hk v w

/-- Restore the reference selected by the physical comparison from the
same globally normalized map used in the carrier's Gram inverse. -/
theorem physical_reference_restore (s : {r : ℝ // 0 < r}) (F : M → Y) :
    (s : ℝ) • ((s : ℝ)⁻¹ • F) = F := by
  rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]

/-- A same-field nonzero-mode certificate for Ghat and mu is therefore
the physical certificate for Fbar and sigma=s mu. -/
theorem QuarticComponentData.ModeReady.of_normalized_reference {N : ℕ}
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X)
    (observe : ι → Set X) (s : {r : ℝ // 0 < r}) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (μ δ : ℝ) (m : ℕ) (j : Fin N) (V : QuarticModeField n M)
    (hI : ContMDiff IM IY ∞ V.imagField)
    (ready : D.ModeReady chart observe ((s : ℝ)⁻¹ • F) μ δ m j V) :
    D.ModeReady chart observe F ((s : ℝ)*μ) δ m j V := by
  have nativeSmooth := contMDiff_const_rescale F hF (s : ℝ)⁻¹
  simpa only [physical_reference_restore s F] using
    QuarticComponentData.ModeReady.reference_rescale D chart observe _ nativeSmooth μ δ m j V hI ready (s : ℝ)

/-- The continuous mean equation uses the same normalization as the
nonzero modes. The already installed lower-weight fields remain fixed. -/
theorem QuarticComponentData.MeanReady.of_normalized_reference {N : ℕ}
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X)
    (observe : ι → Set X) (H : Tensor) (s : {r : ℝ // 0 < r}) (F : M → Y)
    (hF : ContMDiff IM IY ∞ F) (μ δ : ℝ) (m : ℕ) (P : QuarticMeanField n M)
    (ready : D.MeanReady chart observe H ((s : ℝ)⁻¹ • F) μ δ m P) :
    D.MeanReady chart observe H F ((s : ℝ)*μ) δ m P := by
  have nativeSmooth := contMDiff_const_rescale F hF (s : ℝ)⁻¹
  simpa only [physical_reference_restore s F] using
    QuarticComponentData.MeanReady.reference_rescale D chart observe H _ nativeSmooth μ δ m P ready
      (s : ℝ) s.property.ne'

#print axioms linearStrain_reference_smul
#print axioms QuarticModeGerm.reference_rescale
#print axioms QuarticComponentData.ModeReady.of_normalized_reference
#print axioms QuarticComponentData.MeanReady.of_normalized_reference

end CriticalEmbedding.Convergence
end
