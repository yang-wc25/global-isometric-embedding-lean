import CriticalEmbedding.Installation.PulseMaterialCost
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation PulseMaterialHessian PulseMaterialCost PulsePrimitive
local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- One common class before both physical radii, center, covector, angle
-- and vector. The normal purchase and remainder are actual bilinear maps.
example (B D : ℝ) (b : 0≤B) (d : 0≤D) : ∃ C≥0, ∀ (c y:E) (s r : {t:ℝ//0<t}) (_ : (s:ℝ)≤r)
    (e:V) (a : E→ℝ) (_ : ContDiff ℝ ∞ a) (k : E→L[ℝ]ℝ),
    let φ := fun z:E => Real.sin (k z)
    let x := c+(s:ℝ) • y
    let T := 2*Real.pi
    let K := fun p:E×ℝ => Real.cos p.2 • e
    let θ := nativePhase φ c s
    let q := (((s:ℝ)/(r:ℝ)) • y,θ y)
    let U := jointAtRadius T K a c r
    let f := fderiv ℝ φ x
    let Z := PulseStage.normalPosition T (fun p => K (c+(s:ℝ) • p.1,p.2)) (fun z => a (c+(s:ℝ) • z)) θ
    ‖fderiv ℝ U q‖ ≤ B → ‖fderiv ℝ (fderiv ℝ U) q‖ ≤ B →
    ‖f‖≤D → (r:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖≤D →
    ‖fderiv ℝ (fderiv ℝ Z) y - f.smulRight (f.smulRight (a x • K (x,θ y)))‖ ≤ (s:ℝ)/(r:ℝ)*C := by
  obtain ⟨C,hC,price⟩ := exists_normal_price (n:=1) (N:=2) B D b d
  refine ⟨C,hC,?_⟩
  intro c y s r hsr e a ha k φ x T K θ q U f Z h1 h2 hk hd
  apply price T (by positivity : 2*Real.pi≠0) K ((Real.contDiff_cos.comp contDiff_snd).smul contDiff_const)
    a φ ha c s r hsr y (Real.contDiff_sin.comp k.contDiff).contDiffAt _ _ h1 h2 hk hd
  · intro t
    change Real.cos (t+2*Real.pi) • e = Real.cos t • e
    rw [Real.cos_periodic t]
  · unfold periodMean
    change (∫ t in (0:ℝ)..1, Real.cos ((2*Real.pi)*t) • e) = 0
    rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_comp_mul_left _ (by positivity)]
    simp

#print axioms CriticalEmbedding.Installation.PulseMaterialCost.slow_le
#print axioms CriticalEmbedding.Installation.PulseMaterialCost.exists_normal_price
