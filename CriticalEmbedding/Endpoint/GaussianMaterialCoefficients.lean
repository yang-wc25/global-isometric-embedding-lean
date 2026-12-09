import CriticalEmbedding.Endpoint.GaussianGrowingTail
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coefficients of the actual placed material Gaussian

A finite spatial frame reads the complete stress covector. Its bounded
linear reconstruction is fixed before any carrier, mark or width. Actual
positive-width placement then identifies the full Taylor jet at zero of
the original source up to its stated regularity order. The center moments
use the signed intensity, Jacobian and angular law of that same source.
-/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators Classical TensorProduct

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing GaussianPrimary

section RightJets
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Identification on positive widths determines the value at zero by
continuity. On the closed half-line the derivatives can then be compared
at zero itself, through the actual two-sided differentiability order. -/
theorem right_material_jet_eq {j : ℕ} (f g : ℝ → B)
    (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0)
    (right : f =ᶠ[𝓝[>] (0:ℝ)] g) :
    iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  have limf := hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have limg := hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have zero : f 0 = g 0 := tendsto_nhds_unique limf (limg.congr' right.symm)
  have closed : f =ᶠ[𝓝[≥] (0:ℝ)] g := by
    have ev : ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → f d = g d := eventually_nhdsWithin_iff.mp right
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ev] with d h hd
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hd) with hd | hd
    · simpa only [← hd] using zero
    · exact h hd
  have same := (closed.iteratedFDerivWithin ℝ j).self_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)
  have contracted : iteratedDerivWithin j f (Ici 0) 0 = iteratedDerivWithin j g (Ici 0) 0 :=
    congrArg (fun L ↦ L (fun _ ↦ (1:ℝ))) same
  simpa only [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hf self_mem_Ici,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hg self_mem_Ici] using contracted

end RightJets

section StressReadings
variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Slots" => (Fin n × Fin n → ℝ)
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

def nativeSlotBasis (n : ℕ) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- All ordered pairs are retained. Redundancy from symmetric slots
requires no choice of an ordering on the off-diagonal entries. -/
def NormalMeanChart.nativeSlotMap («D» : NormalMeanChart S k F e σ) : Cov →ₗ[ℝ] Slots where
  toFun c := fun i ↦ c («D».stress.symm (symmetricSquareProduct X (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem NormalMeanChart.nativeSlotMap_injective («D» : NormalMeanChart S k F e σ) :
    Function.Injective «D».nativeSlotMap := by
  intro c b eq
  let rc := c.toLinearMap.comp «D».stress.symm.toLinearMap
  let rb := b.toLinearMap.comp «D».stress.symm.toLinearMap
  have lifted : rc.comp (symmetricSquareQuotient X) = rb.comp (symmetricSquareQuotient X) := by
    apply ((nativeSlotBasis n).tensorProduct (nativeSlotBasis n)).ext
    intro i
    rw [Module.Basis.tensorProduct_apply']
    exact congrFun eq i
  have same : rc = rb := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ t => exact congrArg (fun L : X ⊗[ℝ] X →ₗ[ℝ] ℝ ↦ L t) lifted
  ext s
  have h := DFunLike.congr_fun same («D».stress s)
  change c («D».stress.symm («D».stress s)) = b («D».stress.symm («D».stress s)) at h
  simpa only [«D».stress.symm_apply_apply] using h

/-- Fixed continuous reconstruction on the finite array. Values on the
range of nativeSlotMap are uniquely determined full stress covectors. -/
def NormalMeanChart.ofNativeSlots («D» : NormalMeanChart S k F e σ) : Slots →L[ℝ] Cov :=
  «D».nativeSlotMap.leftInverse.toContinuousLinearMap

theorem NormalMeanChart.ofNativeSlots_read («D» : NormalMeanChart S k F e σ) (c : Cov) :
    «D».ofNativeSlots («D».nativeSlotMap c) = c :=
  LinearMap.leftInverse_apply_of_inj (f := «D».nativeSlotMap) (LinearMap.ker_eq_bot.mpr «D».nativeSlotMap_injective) c

end StressReadings

namespace GaussianPrimary

section SmoothSlots
variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype J] {n : ℕ}
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Data" => PolynomialMark J n (criticalDim n)

/-- The actual positive-width formula has a scalar continuation at zero.
The width is read from the mark. The cutoff scale may also vary smoothly
with the material, independently of its wavelength. -/
def PolynomialMark.cutSlot (x : Data) (χ : X → ℝ) (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : J → ℕ) (multi : J → Fin n → ℕ) (ρ : ℝ) (y u v : X) : ℝ :=
  x.weight * kernel x.frequency (x.chartAmplitude χ coordinate grade multi true false ρ)
    (x.chartAmplitude χ coordinate grade multi true true ρ) x.width y u v

theorem chartAmplitude_joint (G : P → Data) (sg : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hs : ContDiff ℝ ∞ χ) (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : J → ℕ) (multi : J → Fin n → ℕ) (ρ : P → ℝ) (hρ : ContDiff ℝ ∞ ρ) (imag : Bool) :
    ContDiff ℝ ∞ fun t : P × X ↦ (G t.1).chartAmplitude χ coordinate grade multi true imag (ρ t.1) t.2 := by
  have poly (c : J → P → V) (hc : ∀ j, ContDiff ℝ ∞ (c j)) :
      ContDiff ℝ ∞ fun t : P × X ↦ (G t.1).polynomial coordinate grade multi (fun j ↦ c j t.1) t.2 := by
    unfold PolynomialMark.polynomial
    apply ContDiff.sum
    intro j _
    have w : ContDiff ℝ ∞ (fun t : P × X ↦ (G t.1).width ^ grade j) := (sg.width.comp (contDiff_fst (𝕜 := ℝ))).pow (grade j)
    have m : ContDiff ℝ ∞ (fun t : P × X ↦ ∏ i, (coordinate i t.2)^(multi j i)) := by fun_prop
    exact (w.mul m).smul ((hc j).comp contDiff_fst)
  have a := poly _ sg.realCoeff
  have b := poly _ sg.imagCoeff
  have q := ((sg.damping.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd
  have h := ((sg.chirp.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd
  have angle : ContDiff ℝ ∞ (fun t : P × X ↦ (G t.1).chirp t.2 t.2 / 2) := h.div_const 2
  have relative : ContDiff ℝ ∞ (fun t : P × X ↦ relativeFactor (fun y ↦ (G t.1).damping y y) t.2) := by
    unfold relativeFactor
    exact (contDiff_const.mul ((contDiff_snd.norm_sq (𝕜 := ℝ)).sub q)).exp
  have cutoff : ContDiff ℝ ∞ (fun t : P × X ↦ χ (ρ t.1 • t.2)) := hs.comp ((hρ.comp contDiff_fst).smul contDiff_snd)
  cases imag
  · exact relative.smul (cutoff.smul ((angle.cos.smul a).sub (angle.sin.smul b)))
  · exact relative.smul (cutoff.smul ((angle.sin.smul a).add (angle.cos.smul b)))

theorem PolynomialMark.cutSlot_joint (G : P → Data) (sg : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hs : ContDiff ℝ ∞ χ) (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : J → ℕ) (multi : J → Fin n → ℕ) (ρ : P → ℝ) (hρ : ContDiff ℝ ∞ ρ) (u v : X) :
    ContDiff ℝ ∞ fun t : P × X ↦ (G t.1).cutSlot χ coordinate grade multi (ρ t.1) t.2 u v := by
  let amp := fun imag (t : (ℝ × P) × X) ↦
    (G t.1.2).chartAmplitude χ coordinate grade multi true imag (ρ t.1.2) t.2
  have smooth (imag : Bool) : ContDiff ℝ ∞ (amp imag) :=
    (chartAmplitude_joint G sg χ hs coordinate grade multi ρ hρ imag).comp
      (f := fun t : (ℝ × P) × X ↦ (t.1.2, t.2))
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have kernelSmooth := familyKernel_smooth (fun p ↦ (G p).frequency) (amp false) (amp true)
    u v sg.frequency (smooth false) (smooth true)
  have harg : ContDiff ℝ ∞ (fun t : P × X ↦ (((G t.1).width, t.1), t.2)) :=
    (((sg.width.comp (contDiff_fst (𝕜 := ℝ))).prodMk (contDiff_fst (𝕜 := ℝ))).prodMk (contDiff_snd (𝕜 := ℝ)))
  have hcomb : ContDiff ℝ ∞ (fun t : P × X ↦ (G t.1).weight *
      familyKernel (fun p ↦ (G p).frequency) (amp false) (amp true) u v (((G t.1).width, t.1), t.2)) :=
    (sg.weight.comp (contDiff_fst (𝕜 := ℝ))).mul (kernelSmooth.comp harg)
  have heq : (fun t : P × X ↦ (G t.1).cutSlot χ coordinate grade multi (ρ t.1) t.2 u v) =
      (fun t : P × X ↦ (G t.1).weight *
        familyKernel (fun p ↦ (G p).frequency) (amp false) (amp true) u v (((G t.1).width, t.1), t.2)) := by
    funext t
    rfl
  rw [heq]
  exact hcomb

end SmoothSlots
end GaussianPrimary

section Source

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Ω : Type*} [MeasurableSpace Ω]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Slots" => (Fin n × Fin n → ℝ)
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} {«D» : NormalMeanChart S k F e σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}

/-- One finite primary transport table on a common center buffer. The
positive-width premise concerns actual chart placements of the two
whole global fields. The dimension of the polynomial menu can be zero.
A center-dependent native law is used for the almost-everywhere statement. -/
structure BufferedGaussianMaterial (L : MaterialPrimarySource A) where
  size : ℕ
  coordinate : Fin n → X →L[ℝ] ℝ
  grade : Fin size → ℕ
  multi : Fin size → Fin n → ℕ
  cutoff : X → ℝ
  cutoffSmooth : ContDiff ℝ ∞ cutoff
  mark : X → Ω → ℝ × X → PolynomialMark (Fin size) n (criticalDim n)
  coefficients : ∀ y θ, PolynomialMarkSmooth (mark y θ)
  radius : X → Ω → ℝ × X → ℝ
  radiusSmooth : ∀ y θ, ContDiff ℝ ∞ (radius y θ)
  buffer : Set X
  openBuffer : IsOpen buffer
  centerInside : L.center ∈ buffer
  chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M
  placement : ∀ x ∈ buffer, ∀ y, ∀ᵐ θ ∂L.siteLaw x, ∀ᶠ d in 𝓝[>] (0:ℝ),
    GrowingGaussianPlacement L (mark y θ (d,x)) cutoff coordinate grade multi d (radius y θ (d,x)) x y θ

namespace BufferedGaussianMaterial
variable {L : MaterialPrimarySource A} (P : BufferedGaussianMaterial L)

/-- Stress coordinates are reconstructed after reading all the actual
native pairs. The material source's own transport is undone here,
exactly as it is in physicalKernel. -/
def extension (y : X) (θ : Ω) (p : ℝ × X) : Cov :=
  L.transport.symm («D».ofNativeSlots (fun i ↦ (P.mark y θ p).cutSlot P.cutoff P.coordinate P.grade P.multi
    (P.radius y θ p) y (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)))

theorem extension_joint (y : X) (θ : Ω) : ContDiff ℝ ∞ (P.extension y θ) := by
  apply L.transport.symm.toContinuousLinearMap.contDiff.comp
  apply «D».ofNativeSlots.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  exact (PolynomialMark.cutSlot_joint (P.mark y θ) (P.coefficients y θ) P.cutoff P.cutoffSmooth P.coordinate
    P.grade P.multi (P.radius y θ) (P.radiusSmooth y θ) (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)).comp
      (contDiff_id.prodMk contDiff_const)

/-- Every positive-width placement produces a full covector identity at
that width. Only the position germs enter the hypotheses; this is the
reconstruction step from two independent directional readings. -/
theorem extension_positive {d : ℝ} (hd : 0 < d) (x y : X) (θ : Ω)
    (placed : GrowingGaussianPlacement L (P.mark y θ (d,x)) P.cutoff P.coordinate P.grade P.multi d
      (P.radius y θ (d,x)) x y θ) :
    P.extension y θ (d,x) = L.physicalKernel x y θ d := by
  let m := P.mark y θ (d,x)
  let r := P.radius y θ (d,x)
  let c := m.chartAmplitude P.cutoff P.coordinate P.grade P.multi
  have reg (imag : Bool) : ContDiff ℝ ∞ (c true imag r) := by
    have h1 := GaussianPrimary.chartAmplitude_joint (P.mark y θ) (P.coefficients y θ) P.cutoff P.cutoffSmooth
      P.coordinate P.grade P.multi (P.radius y θ) (P.radiusSmooth y θ) imag
    have h2 : ContDiff ℝ ∞ (fun z : X ↦ (((d, x) : ℝ × X), z)) := (contDiff_const (c := ((d, x) : ℝ × X))).prodMk contDiff_id
    have hfun : c true imag r =
        (fun t : (ℝ × X) × X ↦ (P.mark y θ t.1).chartAmplitude P.cutoff P.coordinate P.grade P.multi
          true imag (P.radius y θ t.1) t.2) ∘ (fun z : X ↦ (((d, x) : ℝ × X), z)) := by
      funext z
      rfl
    rw [hfun]
    exact h1.comp h2
  have reads : (fun i : Fin n × Fin n ↦ m.cutSlot P.cutoff P.coordinate P.grade P.multi r y
        (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)) =
      «D».nativeSlotMap (L.transport (L.physicalKernel x y θ d)) := by
    funext i
    have actual := L.gaussian_position_reading m.frequency (c true false r) (c true true r) hd x y
      (nativeSlotBasis n i.1) (nativeSlotBasis n i.2) θ P.chart placed.inside placed.observation
      placed.real placed.imag ((reg false).differentiable (by simp) y) ((reg true).differentiable (by simp) y)
    rw [L.physicalRepresentative_at d hd,placed.scalar] at actual
    change m.weight * kernel m.frequency _ _ m.width _ _ _ = _
    rw [placed.width]
    exact actual.symm
  change L.transport.symm («D».ofNativeSlots _) = _
  rw [reads,«D».ofNativeSlots_read,L.transport.symm_apply_apply]

/-- Agreement is one-sided at zero. The stored representative may be
different at negative widths. No relationship there is required. -/
theorem extension_right (x : X) (hx : x ∈ P.buffer) (y : X) :
    ∀ᵐ θ ∂L.siteLaw x, (fun d ↦ P.extension y θ (d,x)) =ᶠ[𝓝[>] (0:ℝ)] L.resolved x y θ := by
  filter_upwards [P.placement x hx y] with θ placed
  have right : (fun d ↦ P.extension y θ (d,x)) =ᶠ[𝓝[>] (0:ℝ)] L.physicalKernel x y θ := by
    filter_upwards [placed,(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with d p hd
    exact P.extension_positive hd x y θ p
  exact right.trans (L.physical x y θ).symm

def kernelCoefficient (j : ℕ) (x y : X) (θ : Ω) : Cov :=
  ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (fun d ↦ P.extension y θ (d,x)) 0

theorem kernelCoefficient_eq {j : ℕ} (hj : j ≤ L.order) (x : X) (hx : x ∈ P.buffer) (y : X) :
    ∀ᵐ θ ∂L.siteLaw x, P.kernelCoefficient j x y θ = L.kernelCoefficient j x y θ := by
  filter_upwards [P.extension_right x hx y] with θ same
  have reg : ContDiff ℝ ∞ (fun d ↦ P.extension y θ (d,x)) :=
    (P.extension_joint y θ).comp (contDiff_id.prodMk contDiff_const)
  exact congrArg (fun c : Cov ↦ ((j.factorial : ℝ)⁻¹) • c) (right_material_jet_eq _ _
    (reg.contDiffAt.of_le (by simp)) ((L.regular x y θ).of_le (by exact_mod_cast hj)) same)

/-- All center derivatives of each scalar/Gaussian transport coefficient
are genuine derivatives of the reconstructed extension. Angular
integration is done separately using the actual law at that center. -/
theorem kernelCoefficient_center_smooth (j : ℕ) (y : X) (θ : Ω) :
    ContDiff ℝ ∞ (fun x ↦ P.kernelCoefficient j x y θ) := by
  let f := P.extension y θ
  let t : ℝ × X := (1,0)
  have line (x : X) : iteratedDeriv j (fun d ↦ f (d,x)) 0 =
      iteratedFDeriv ℝ j f (0,x) (fun _ ↦ t) := by
    have equal : (fun d ↦ f (d,x)) = GlobalEmbedding.Offline.lineProfile f (0,x) t := by
      funext d
      change f (d,x) = f ((0,x)+d • t)
      apply congrArg f
      simp [t,Prod.smul_mk]
    rw [equal,GlobalEmbedding.Offline.lineProfile_iteratedDeriv (P.extension_joint y θ) ((0 : ℝ),x) t j (by simp) 0]
    simp [f]
  have derivative : ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) := (P.extension_joint y θ).iteratedFDeriv_right (by simp)
  have hline : ContDiff ℝ ∞ (fun x : X ↦ ((0 : ℝ), x)) := (contDiff_const (c := (0 : ℝ))).prodMk contDiff_id
  let ev : ((ℝ × X) [×j]→L[ℝ] Cov) →L[ℝ] Cov :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × X) Cov (fun _ ↦ t)
  have evaluate : ContDiff ℝ ∞ (fun x : X ↦ iteratedFDeriv ℝ j f ((0 : ℝ), x) (fun _ ↦ t)) := by
    change ContDiff ℝ ∞ (ev ∘ iteratedFDeriv ℝ j f ∘ (fun x : X ↦ ((0 : ℝ), x)))
    exact ev.contDiff.comp (derivative.comp hline)
  change ContDiff ℝ ∞ (fun x : X ↦ ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (fun d ↦ f (d,x)) 0)
  simpa only [line] using evaluate.const_smul ((j.factorial : ℝ)⁻¹)

def toTaylor : PrimaryTaylorSource (MeanIntensityField A) Ω S X :=
  { L.toTaylor with kernel := P.kernelCoefficient }

/-- An open common center window turns pointwise angular-a.e. equality
into a center germ after integration. Thus a varying law is kept inside
the differentiated expression along with its true signed density. -/
theorem centerAmplitude_germ (t : MeanIntensityField A) {j : ℕ} (hj : j ≤ L.order) (y : X) :
    P.toTaylor.centerAmplitude t j y =ᶠ[𝓝 L.center] L.toTaylor.centerAmplitude t j y := by
  filter_upwards [P.openBuffer.mem_nhds P.centerInside] with x hx
  change (L.siteIntensity t x * L.centerJacobian x) • (∫ θ, P.kernelCoefficient j x y θ ∂L.siteLaw x) =
    (L.siteIntensity t x * L.centerJacobian x) • (∫ θ, L.kernelCoefficient j x y θ ∂L.siteLaw x)
  exact congrArg (fun c : Cov ↦ (L.siteIntensity t x * L.centerJacobian x) • c)
    (integral_congr_ae (P.kernelCoefficient_eq hj x hx y))

theorem moment_eq (t : MeanIntensityField A) {j : ℕ} (hj : j ≤ L.order) (r : ℕ) :
    P.toTaylor.moment t j r = L.toTaylor.moment t j r := by
  change L.transport (((r.factorial : ℝ)⁻¹) • ∫ y, iteratedFDeriv ℝ r
    (P.toTaylor.centerAmplitude t j y) L.center (fun _ ↦ -y) ∂L.nativeMeasure) =
    L.transport (((r.factorial : ℝ)⁻¹) • ∫ y, iteratedFDeriv ℝ r
      (L.toTaylor.centerAmplitude t j y) L.center (fun _ ↦ -y) ∂L.nativeMeasure)
  apply congrArg (fun c : Cov ↦ L.transport (((r.factorial : ℝ)⁻¹) • c))
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ congrArg (fun B ↦ B (fun _ ↦ -y))
    (((P.centerAmplitude_germ t hj y).iteratedFDeriv ℝ r).self_of_nhds)

theorem coefficient_eq (t : MeanIntensityField A) {a : ℕ} (ha : a ≤ L.order) :
    P.toTaylor.coefficient t a = L.toTaylor.coefficient t a := by
  apply Finset.sum_congr rfl
  intro j _
  exact P.moment_eq t (by have := j.isLt; omega) _

/-- The normalized coefficient is reconstructed from the actual
individual scalar Gaussian derivatives. The complete finite set of stress
slots is read using the same width, frequency and global placements. -/
theorem kernelCoefficient_slots (j : ℕ) (x y : X) (θ : Ω) :
    P.kernelCoefficient j x y θ = L.transport.symm («D».ofNativeSlots (fun i ↦ ((j.factorial : ℝ)⁻¹) *
      iteratedDeriv j (fun d ↦ (P.mark y θ (d,x)).cutSlot P.cutoff P.coordinate P.grade P.multi
        (P.radius y θ (d,x)) y (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)) 0)) := by
  let g := fun (d : ℝ) (i : Fin n × Fin n) ↦ (P.mark y θ (d,x)).cutSlot P.cutoff P.coordinate
    P.grade P.multi (P.radius y θ (d,x)) y (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)
  let H := L.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
  have sg : ContDiff ℝ ∞ g := by
    apply contDiff_pi.mpr
    intro i
    exact (PolynomialMark.cutSlot_joint (P.mark y θ) (P.coefficients y θ) P.cutoff P.cutoffSmooth
      P.coordinate P.grade P.multi (P.radius y θ) (P.radiusSmooth y θ)
      (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)).comp
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  have linear {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : Slots →L[ℝ] Z) :
      iteratedDeriv j (fun d ↦ B (g d)) 0 = B (iteratedDeriv j g 0) := by
    change iteratedFDeriv ℝ j (B ∘ g) 0 (fun _ ↦ (1:ℝ)) = _
    rw [B.iteratedFDeriv_comp_left sg.contDiffAt (by simp)] <;> rfl
  change ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (fun d ↦ H (g d)) 0 =
    H (fun i ↦ ((j.factorial : ℝ)⁻¹) * iteratedDeriv j (fun d ↦ g d i) 0)
  have hH : iteratedDeriv j (fun d ↦ H (g d)) 0 = H (iteratedDeriv j g 0) := linear H
  rw [hH, ← H.map_smul]
  apply congrArg H
  funext i
  have projected := linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n ↦ ℝ) i)
  change ((j.factorial : ℝ)⁻¹) * iteratedDeriv j g 0 i = _
  exact congrArg (fun a : ℝ ↦ ((j.factorial : ℝ)⁻¹)*a) projected.symm

/-- Pointwise angular null sets may depend on the center. The common
open buffer is traversed only after angular integration, so there is no
uncountable intersection of sets of full measure. -/
theorem shiftedCenter_germ (t : MeanIntensityField A) {j : ℕ} (hj : j ≤ L.order) (y : X) :
    (fun d ↦ P.toTaylor.centerAmplitude t j y (L.shiftedCenter y d)) =ᶠ[𝓝 (0:ℝ)]
      fun d ↦ L.toTaylor.centerAmplitude t j y (L.shiftedCenter y d) := by
  have c : Continuous (L.shiftedCenter y) := continuous_const.add (continuous_id.smul continuous_const)
  have h : Tendsto (L.shiftedCenter y) (𝓝 (0:ℝ)) (𝓝 L.center) := by
    simpa only [MaterialPrimarySource.shiftedCenter,zero_smul,add_zero,sub_zero] using (c.continuousAt (x := (0:ℝ))).tendsto
  exact h.eventually (P.centerAmplitude_germ t hj y)

/-- Local line restriction on the actual open center buffer. Only the
smoothness of the integrated density on this buffer is needed; there
is no smooth extension of the angular law outside it among the data. -/
private theorem local_center_line {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Z) (r : ℕ) (y : X) (reg : ContDiffOn ℝ r f P.buffer) :
    iteratedDeriv r (fun d ↦ f (L.shiftedCenter y d)) 0 =
      iteratedFDeriv ℝ r f L.center (fun _ ↦ -y) := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight (-y)
  let O := (fun v : X ↦ L.center+v) ⁻¹' P.buffer
  let g := fun v : X ↦ f (L.center+v)
  have op : IsOpen O := P.openBuffer.preimage (continuous_const.add continuous_id)
  have op' : IsOpen (T ⁻¹' O) := op.preimage T.continuous
  have atZero : T 0 ∈ O := by simpa [T,O] using P.centerInside
  have regular : ContDiffOn ℝ r g O :=
    reg.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have chain := T.iteratedFDerivWithin_comp_right regular op.uniqueDiffOn op'.uniqueDiffOn atZero (i := r) le_rfl
  rw [iteratedFDerivWithin_of_isOpen r op' (show (0:ℝ) ∈ T ⁻¹' O from atZero),
    iteratedFDerivWithin_of_isOpen r op atZero,map_zero] at chain
  change iteratedFDeriv ℝ r (g ∘ T) 0 (fun _ ↦ (1:ℝ)) = _
  rw [chain]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,g,iteratedFDeriv_comp_add_left,
    add_zero,T,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]

/-- Diagonal Taylor coefficient of the same shifted physical center.
The right hand side differentiates the native angular integral, its
signed intensity and its Jacobian together. -/
theorem coefficient_shifted_integral (t : MeanIntensityField A) {a : ℕ} (ha : a ≤ L.order)
    (reg : ∀ j ≤ a, ∀ y, ContDiffOn ℝ (a-j) (P.toTaylor.centerAmplitude t j y) P.buffer) :
    L.toTaylor.coefficient t a = ∑ j : Fin (a+1),
      L.transport ((((a-j.val).factorial : ℝ)⁻¹) • ∫ y, iteratedDeriv (a-j.val)
        (fun d ↦
          let x := L.shiftedCenter y d
          (L.siteIntensity t x * L.centerJacobian x) •
            ∫ θ, P.kernelCoefficient j.val x y θ ∂L.siteLaw x) 0 ∂L.nativeMeasure) := by
  rw [← P.coefficient_eq t ha]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun c : Cov ↦ L.transport ((((a-j.val).factorial : ℝ)⁻¹) • c))
  apply integral_congr_ae
  apply ae_of_all
  intro y
  exact (P.local_center_line (P.toTaylor.centerAmplitude t j.val y) (a-j.val) y
    (reg j.val (by have := j.isLt; omega) y)).symm

/-- The homogeneous polynomial with these Gaussian coefficients is exactly
the one attached to the physical material. The finite regularity of the
source only pays the coefficients through its recorded order. -/
theorem polynomial_eq (t : MeanIntensityField A) {q : ℕ} (hq : q ≤ L.order) (d : ℝ) :
    ∑ a ∈ Finset.range (q+1), d^a • P.toTaylor.coefficient t a =
      ∑ a ∈ Finset.range (q+1), d^a • L.toTaylor.coefficient t a := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [P.coefficient_eq t (by have := Finset.mem_range.mp ha; omega)]

/-- The polynomial computed from the Gaussian slot derivatives pays the
actual two-law material remainder at nonzero width, with exactly the
angular and center prices of the original source. This step only
identifies the finite coefficients. The derivative majorants remain the
ones for the physical integral on the full interval. -/
theorem physical_integral_remainder (t : MeanIntensityField A) (q : ℕ) (hq : q ≤ L.order)
    {cap : ℝ} (hc : 0 < cap)
    (angles : ∀ d, 0 < d → d ≤ cap → ∀ y, MaterialAngularDerivativeTable L q cap (L.shiftedCenter y d) y d)
    (envelope : X → ℝ) (envelopeInt : Integrable envelope L.nativeMeasure)
    (density : ∀ d (hd : 0 < d) (small : d ≤ cap), ∀ᵐ y ∂L.nativeMeasure,
      let x := L.shiftedCenter y d
      |L.siteIntensity t x * L.centerJacobian x| * (∫ θ, (angles d hd small y).majorant θ ∂L.siteLaw x) ≤ envelope y)
    (sourceInt : ∀ d, 0 < d → d ≤ cap → Integrable (fun y ↦ L.physicalAmplitude t y d) L.nativeMeasure)
    (major : ℕ → X → ℝ) (majorInt : ∀ j ≤ q, Integrable (major j) L.nativeMeasure)
    (smooth : ∀ j ≤ q, ∀ y, ContDiff ℝ (q-j+1) (L.toTaylor.centerAmplitude t j y))
    (centerBound : ∀ j ≤ q, ∀ᵐ y ∂L.nativeMeasure, ∀ s ∈ Icc 0 cap,
      ‖iteratedDeriv (q-j+1) (fun a ↦ L.toTaylor.centerAmplitude t j y (L.shiftedCenter y a)) s‖ ≤ major j y)
    (centerInt : ∀ j ≤ q, ∀ d ∈ Icc 0 cap, Integrable
      (fun y ↦ L.toTaylor.centerAmplitude t j y (L.shiftedCenter y d)) L.nativeMeasure)
    (coefficientInt : ∀ j ≤ q, ∀ a ≤ q-j, Integrable (fun y ↦ iteratedFDeriv ℝ a
      (L.toTaylor.centerAmplitude t j y) L.center (fun _ ↦ -y)) L.nativeMeasure) :
    let angularPrice := ‖L.toTaylor.observe‖ * ((∫ y, envelope y ∂L.nativeMeasure)/(q.factorial : ℝ))
    let centerPrice := ∑ j ∈ Finset.range (q+1), ‖L.toTaylor.observe‖ *
      ((∫ y, major j y ∂L.nativeMeasure)/((q-j).factorial : ℝ))
    ∀ d, 0 < d → d ≤ cap → ‖L.transport (∫ y, L.physicalAmplitude t y d ∂L.nativeMeasure) -
      ∑ a ∈ Finset.range (q+1), d^a • P.toTaylor.coefficient t a‖ ≤ (angularPrice+centerPrice)*d^(q+1) := by
  intro angularPrice centerPrice d hd small
  rw [P.polynomial_eq t hq d]
  exact L.continuumTaylor_remainder t q hc angles envelope envelopeInt density sourceInt major majorInt
    smooth centerBound centerInt coefficientInt d hd small

end BufferedGaussianMaterial

private theorem gaussian_realPosition_congr {n : ℕ} (ξ : E n →L[ℝ] ℝ)
    (a₁ a₂ b₁ b₂ : E n → E (criticalDim n)) (z : E n) (d : ℝ) (w : E n)
    (ha : a₁ (GaussianPrimary.offset z d w) = a₂ (GaussianPrimary.offset z d w))
    (hb : b₁ (GaussianPrimary.offset z d w) = b₂ (GaussianPrimary.offset z d w)) :
    GaussianPrimary.realPosition ξ a₁ b₁ z d w = GaussianPrimary.realPosition ξ a₂ b₂ z d w := by
  have hpa : GaussianPrimary.positionAmplitude a₁ z d w = GaussianPrimary.positionAmplitude a₂ z d w := by
    unfold GaussianPrimary.positionAmplitude; rw [ha]
  have hpb : GaussianPrimary.positionAmplitude b₁ z d w = GaussianPrimary.positionAmplitude b₂ z d w := by
    unfold GaussianPrimary.positionAmplitude; rw [hb]
  unfold GaussianPrimary.realPosition
  rw [hpa, hpb]

private theorem gaussian_imagPosition_congr {n : ℕ} (ξ : E n →L[ℝ] ℝ)
    (a₁ a₂ b₁ b₂ : E n → E (criticalDim n)) (z : E n) (d : ℝ) (w : E n)
    (ha : a₁ (GaussianPrimary.offset z d w) = a₂ (GaussianPrimary.offset z d w))
    (hb : b₁ (GaussianPrimary.offset z d w) = b₂ (GaussianPrimary.offset z d w)) :
    GaussianPrimary.imagPosition ξ a₁ b₁ z d w = GaussianPrimary.imagPosition ξ a₂ b₂ z d w := by
  have hpa : GaussianPrimary.positionAmplitude a₁ z d w = GaussianPrimary.positionAmplitude a₂ z d w := by
    unfold GaussianPrimary.positionAmplitude; rw [ha]
  have hpb : GaussianPrimary.positionAmplitude b₁ z d w = GaussianPrimary.positionAmplitude b₂ z d w := by
    unfold GaussianPrimary.positionAmplitude; rw [hb]
  unfold GaussianPrimary.imagPosition
  rw [hpa, hpb]

private theorem chartAmplitude_congr_scale {J : Type*} [Fintype J] {n : ℕ}
    (m : PolynomialMark J n (criticalDim n)) (χ : E n → ℝ)
    (coordinate : Fin n → E n →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (imag : Bool) {ρ ρ' : ℝ} {u : E n} (hχ : χ (ρ • u) = χ (ρ' • u)) :
    m.chartAmplitude χ coordinate grade multi true imag ρ u =
      m.chartAmplitude χ coordinate grade multi true imag ρ' u := by
  unfold GaussianPrimary.PolynomialMark.chartAmplitude
  simp only [↓reduceIte]
  rw [hχ]

private theorem eventually_plateau_offset {n : ℕ} {d ρ : ℝ} {x y : E n}
    (hd : 0 < d) (small : ‖ρ • y‖ < 1) :
    ∀ᶠ w in 𝓝 (x + d • y), ‖ρ • GaussianPrimary.offset x d w‖ < 1 := by
  have cg : Continuous (GaussianPrimary.offset x d) := by
    show Continuous (fun w : E n ↦ d⁻¹ • (w - x))
    exact continuous_const.smul ((continuous_id : Continuous (fun w : E n ↦ w)).sub continuous_const)
  have scaled : Continuous (fun w : E n ↦ ‖ρ • GaussianPrimary.offset x d w‖) :=
    (continuous_const.smul cg).norm
  have here : ‖ρ • GaussianPrimary.offset x d (x + d • y)‖ < 1 := by
    rw [GaussianPrimary.offset_centered hd.ne']
    exact small
  exact (isOpen_lt scaled continuous_const).mem_nhds here

private theorem eventuallyEq_realPosition_zeroScale {J : Type*} [Fintype J] {n : ℕ}
    (m : PolynomialMark J n (criticalDim n)) (χ : E n → ℝ)
    (coordinate : Fin n → E n →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    {d ρ : ℝ} {x y : E n} (hd : 0 < d) (plateau : ∀ z : E n, ‖z‖ < 1 → χ z = 1) (small : ‖ρ • y‖ < 1) :
    GaussianPrimary.realPosition m.frequency
      (m.chartAmplitude χ coordinate grade multi true false ρ)
      (m.chartAmplitude χ coordinate grade multi true true ρ) x d =ᶠ[𝓝 (x + d • y)]
    GaussianPrimary.realPosition m.frequency
      (m.chartAmplitude χ coordinate grade multi true false 0)
      (m.chartAmplitude χ coordinate grade multi true true 0) x d := by
  have zero : χ 0 = 1 := plateau 0 (by simp)
  filter_upwards [eventually_plateau_offset hd small] with w hw
  have hχ : χ (ρ • GaussianPrimary.offset x d w) = χ ((0 : ℝ) • GaussianPrimary.offset x d w) := by
    rw [zero_smul, zero, plateau _ hw]
  exact gaussian_realPosition_congr m.frequency _ _ _ _ x d w
    (chartAmplitude_congr_scale m χ coordinate grade multi false hχ)
    (chartAmplitude_congr_scale m χ coordinate grade multi true hχ)

private theorem eventuallyEq_imagPosition_zeroScale {J : Type*} [Fintype J] {n : ℕ}
    (m : PolynomialMark J n (criticalDim n)) (χ : E n → ℝ)
    (coordinate : Fin n → E n →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    {d ρ : ℝ} {x y : E n} (hd : 0 < d) (plateau : ∀ z : E n, ‖z‖ < 1 → χ z = 1) (small : ‖ρ • y‖ < 1) :
    GaussianPrimary.imagPosition m.frequency
      (m.chartAmplitude χ coordinate grade multi true false ρ)
      (m.chartAmplitude χ coordinate grade multi true true ρ) x d =ᶠ[𝓝 (x + d • y)]
    GaussianPrimary.imagPosition m.frequency
      (m.chartAmplitude χ coordinate grade multi true false 0)
      (m.chartAmplitude χ coordinate grade multi true true 0) x d := by
  have zero : χ 0 = 1 := plateau 0 (by simp)
  filter_upwards [eventually_plateau_offset hd small] with w hw
  have hχ : χ (ρ • GaussianPrimary.offset x d w) = χ ((0 : ℝ) • GaussianPrimary.offset x d w) := by
    rw [zero_smul, zero, plateau _ hw]
  exact gaussian_imagPosition_congr m.frequency _ _ _ _ x d w
    (chartAmplitude_congr_scale m χ coordinate grade multi false hχ)
    (chartAmplitude_congr_scale m χ coordinate grade multi true hχ)

/-- Once the cutoff is on its plateau near a physical point, the full
real and imaginary position germs equal those for scale zero. This
applies also to growing windows whose radius is nonsmooth at width zero. -/
theorem GrowingGaussianPlacement.zeroScale_of_plateau {L : MaterialPrimarySource A} {J : Type*} [Fintype J]
    {m : PolynomialMark J n (criticalDim n)} {χ : X → ℝ}
    {coordinate : Fin n → X →L[ℝ] ℝ} {grade : J → ℕ} {multi : J → Fin n → ℕ}
    {d ρ : ℝ} {x y : X} {θ : Ω}
    (placed : GrowingGaussianPlacement L m χ coordinate grade multi d ρ x y θ) (hd : 0 < d)
    (plateau : ∀ z : X, ‖z‖ < 1 → χ z = 1) (small : ‖ρ • y‖ < 1) :
    GrowingGaussianPlacement L m χ coordinate grade multi d 0 x y θ :=
  ⟨placed.width, placed.inside, placed.observation, placed.scalar,
    placed.real.trans (eventuallyEq_realPosition_zeroScale m χ coordinate grade multi hd plateau small),
    placed.imag.trans (eventuallyEq_imagPosition_zeroScale m χ coordinate grade multi hd plateau small)⟩

/-- Use a vanishing inverse window radius with no differentiability
assumption on it. For each native offset, all sufficiently small
positive widths lie in the cutoff plateau. A smooth fixed radius zero
therefore represents the original position germs through every paid
order. Integration at nonzero width still uses the original cutoff. -/
def BufferedGaussianMaterial.ofVanishingRadius (L : MaterialPrimarySource A)
    (size : ℕ) (coordinate : Fin n → X →L[ℝ] ℝ) (grade : Fin size → ℕ) (multi : Fin size → Fin n → ℕ)
    (χ : X → ℝ) (hc : ContDiff ℝ ∞ χ) (plateau : ∀ w : X, ‖w‖ < 1 → χ w = 1)
    (mark : X → Ω → ℝ × X → PolynomialMark (Fin size) n (criticalDim n))
    (hs : ∀ y θ, PolynomialMarkSmooth (mark y θ)) (radius : X → Ω → ℝ × X → ℝ)
    (O : Set X) (ho : IsOpen O) (center : L.center ∈ O)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (vanish : ∀ x ∈ O, ∀ y, ∀ᵐ θ ∂L.siteLaw x,
      Tendsto (fun d ↦ radius y θ (d,x)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (placed : ∀ x ∈ O, ∀ y, ∀ᵐ θ ∂L.siteLaw x, ∀ᶠ d in 𝓝[>] (0:ℝ),
      GrowingGaussianPlacement L (mark y θ (d,x)) χ coordinate grade multi d (radius y θ (d,x)) x y θ) :
    BufferedGaussianMaterial L where
  size := size
  coordinate := coordinate
  grade := grade
  multi := multi
  cutoff := χ
  cutoffSmooth := hc
  mark := mark
  coefficients := hs
  radius := fun _ _ _ ↦ 0
  radiusSmooth := fun _ _ ↦ contDiff_const
  buffer := O
  openBuffer := ho
  centerInside := center
  chart := chart
  placement x hx y := by
    filter_upwards [vanish x hx y,placed x hx y] with θ h small
    have normlim : Tendsto (fun d ↦ ‖radius y θ (d,x) • y‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_smul,norm_zero] using (h.smul (tendsto_const_nhds (x := y))).norm
    filter_upwards [small,normlim.eventually_lt_const (by norm_num : (0:ℝ)<1),
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with d p hsmall hd
    exact p.zeroScale_of_plateau hd plateau hsmall

/-- In particular the physical inverse radius h^ν on positive widths
has the vanishing property used above for every real ν>0. -/
theorem gaussian_inverseRadius_tendsto {α : Type*} {l : Filter α} {h : α → ℝ} {ν : ℝ}
    (hh : Tendsto h l (𝓝 0)) (positive : 0 < ν) : Tendsto (fun i ↦ (h i)^ν) l (𝓝 0) := by
  exact hh.rpow_const_nhds_zero positive

/-- Finite angular menus can have different cardinalities at different
sites. Every summand is the Gaussian family for its own original source,
with its original global real/imaginary fields. -/
structure GaussianMaterialTable (table : MaterialPrimaryTable A) where
  source : ∀ z i j, BufferedGaussianMaterial (table.source z i j)

namespace GaussianMaterialTable
variable {table : MaterialPrimaryTable A} (G : GaussianMaterialTable table)
local notation "IM" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)

def operator (a : ℕ) (t : MeanIntensityField A) (z : «D».domain) : Cov :=
  ∑ i, ∑ j, (G.source z i j).toTaylor.coefficient t a

theorem operator_eq {a : ℕ} (room : ∀ z i j, a ≤ (table.source z i j).order) :
    G.operator a = table.operator a := by
  funext t z
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (G.source z i j).coefficient_eq t (room z i j)

theorem operator_zero (t : MeanIntensityField A) (z : «D».domain) :
    G.operator 0 t z = leadingMeanField A t z := by
  rw [G.operator_eq (fun _ _ _ ↦ Nat.zero_le _),table.operator_zero]

/-- The whole signed recursive field agrees through precisely the paid
grade. Higher coefficients of a finite-regularity material are never
consulted, even implicitly by the fitting step. -/
theorem constructed_stages (T : «D».domain → Cov) (C : ℝ) (a : ℕ)
    (room : ∀ z i j, a ≤ (table.source z i j).order) :
    constructedMeanGrade A T C G.operator a = constructedMeanGrade A T C table.operator a := by
  induction a using Nat.strong_induction_on with
  | h a prior =>
    have targets : (constructedMeanGrade A T C G.operator a).1 =
        (constructedMeanGrade A T C table.operator a).1 := by
      cases a with
      | zero =>
        exact (constructedMeanGrade_initial A T C G.operator).1.trans
          (constructedMeanGrade_initial A T C table.operator).1.symm
      | succ b =>
        funext z
        rw [constructedMeanGrade_higher A T C G.operator,constructedMeanGrade_higher A T C table.operator]
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro j _
        have jj := j.isLt
        have lo : b+1-(j.val+1) < b+1 := by omega
        have hi : j.val+1 ≤ b+1 := by omega
        rw [G.operator_eq (fun z i l ↦ hi.trans (room z i l)),
          prior _ lo (fun z i l ↦ lo.le.trans (room z i l))]
    exact Prod.ext targets (by rw [constructedMeanGrade_intensity A T C G.operator,
      constructedMeanGrade_intensity A T C table.operator,targets])

/-- The full stress discrepancy between the leading operator evaluated
at this grade and the signed tensor fitted by the same recurrence. -/
def difference (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (a : ℕ) (z : X) : Cov :=
  if hz : z ∈ «D».domain then
    let s := constructedMeanGrade A (fun x ↦ «D».readGlobalMeanTensor T x.1) C G.operator a
    G.operator 0 s.2 ⟨z,hz⟩ - s.1 ⟨z,hz⟩
  else 0

theorem difference_eq (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) {a : ℕ}
    (room : ∀ z i j, a ≤ (table.source z i j).order) :
    G.difference T C a = «D».materialMeanDifference A table T C a := by
  funext z
  by_cases hz : z ∈ «D».domain
  · simp only [difference,NormalMeanChart.materialMeanDifference,dif_pos hz,
      G.constructed_stages _ C a room,G.operator_eq (fun _ _ _ ↦ Nat.zero_le _)]
  · simp only [difference,NormalMeanChart.materialMeanDifference,dif_neg hz]

/-- Kernel annihilation follows from the actual projected columns, also
for the Gaussian coefficients computed by differentiating along the
moving center and integrating the original signed material. -/
theorem kills_kernel (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) {a : ℕ}
    (room : ∀ z i j, a ≤ (table.source z i j).order) (z : X) (hz : z ∈ «D».domain)
    (q : S) (hq : q ∈ («D».row z).ker) : G.difference T C a z q = 0 := by
  rw [G.difference_eq T C room]
  exact «D».materialMeanDifference_kills_kernel A table T C a z hz q hq

/-- At a fixed native point all column sums, intensities, the normal
forcing and the original target use the same stress fiber, including
the homogeneous degrees where several lower stages contribute. -/
theorem cancellation (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (N : ℕ)
    (room : ∀ z i j, N ≤ (table.source z i j).order) (z : «D».domain) :
    let stages := constructedMeanGrade A (fun x ↦ «D».readGlobalMeanTensor T x.1) C G.operator
    G.operator 0 (stages 0).2 z - G.difference T C 0 z.1 = «D».readGlobalMeanTensor T z.1 ∧
    ∀ a < N, G.operator 0 (stages (a+1)).2 z +
      (∑ j : Fin (a+1), G.operator (j.val+1) (stages ((a+1)-(j.val+1))).2 z) -
        G.difference T C (a+1) z.1 = 0 := by
  intro stages
  have actual := «D».materialMeanDifference_coefficients A table T C z
  have lower (b : ℕ) (hb : b ≤ N) := G.constructed_stages
    (fun x ↦ «D».readGlobalMeanTensor T x.1) C b (fun y i j ↦ hb.trans (room y i j))
  have op0 := G.operator_eq (a := 0) (fun _ _ _ ↦ Nat.zero_le _)
  constructor
  · simpa only [stages,lower 0 (Nat.zero_le N),op0,G.difference_eq T C (a := 0) (fun _ _ _ ↦ Nat.zero_le _)]
      using actual.1
  · intro a ha
    have h1 := G.difference_eq T C (a := a+1) (fun z i j ↦ (show a+1 ≤ N from ha).trans (room z i j))
    change G.operator 0 (constructedMeanGrade A _ C G.operator (a+1)).2 z + _ - _ = 0
    rw [op0,lower (a+1) ha,h1]
    have aligned : (∑ j : Fin (a+1), G.operator (j.val+1) (stages ((a+1)-(j.val+1))).2 z) =
        ∑ j : Fin (a+1), table.operator (j.val+1)
          (constructedMeanGrade A (fun x ↦ «D».readGlobalMeanTensor T x.1) C table.operator ((a+1)-(j.val+1))).2 z := by
      apply Finset.sum_congr rfl
      intro j _
      have jj := j.isLt
      have jr : j.val+1 ≤ N := by omega
      rw [G.operator_eq (fun y i l ↦ jr.trans (room y i l))]
      dsimp only [stages]
      rw [lower _ (by omega)]
    rw [aligned]
    exact actual.2 a

/-- One genuinely supported global normal displacement with the coefficient
read from this Gaussian table. Its strain and both input directions use
the original map, the original stress frame and the original chart. -/
theorem exists_placed_normal [T2Space M] (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM IV ∞ F) (hσ : σ ≠ 0)
    (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (a : ℕ)
    (room : ∀ z i j, a ≤ (table.source z i j).order) (cut : X → ℝ)
    (hw : ContDiffOn ℝ ∞ (G.difference T C a) «D».domain) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0) :
    let w := G.difference T C a
    let row := fun u v z ↦ -(cut z * w z («D».stress.symm (symmetricSquareProduct X u v)))
    ∃ U : QuarticMeanField n M, tsupport U.field ⊆ e.symm '' «D».support ∧
      (∀ z ∈ «D».domain, U.field ∘ (e.symm : X → M) =ᶠ[𝓝 z]
        («D».withPrimaryDifference w cut hw hc outside).position) ∧
      NormalMeanReading F e σ U «D».domain row ∧
      ∀ z ∈ «D».domain, ∀ u v : X, quarticPacketComponent e u v (linearStrain (I := IM) σ F U.field) z =
        row u v z := by
  intro w row
  let N := «D».withPrimaryDifference w cut hw hc outside
  obtain ⟨U,support,germ⟩ := N.exists_placed chart
  have reads : NormalMeanReading F e σ U «D».domain row := by
    apply NormalMeanReading.active N Subset.rfl (fun z hz ↦ (germ z hz).self_of_nhds)
    intro z hz q hq
    change -(cut z * G.difference T C a z q) = 0
    rw [G.kills_kernel T C room z hz q hq,mul_zero,neg_zero]
  exact ⟨U,support,germ,reads,reads.eq_strain smooth chart hσ «D».openDomain⟩

end GaussianMaterialTable
end Source
end CriticalEmbedding.Endpoint
end
