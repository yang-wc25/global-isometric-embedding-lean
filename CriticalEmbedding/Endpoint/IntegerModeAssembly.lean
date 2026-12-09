import CriticalEmbedding.Convergence.PhysicalQuarticComponents
import CriticalEmbedding.Convergence.PhysicalNativeDemand
import CriticalEmbedding.Correction.IntegerCarriers

/-!
# Integer carrier estimates for a nonzero quartic mode

The sampled packet theorem controls derivatives of the true real and imaginary
positions at their fastest surviving wavelength. A quartic component observes
the unweighted first velocity and uses the next physical width on its higher
derivatives. Both prices below refer to the same global positions placed in the
material chart. The transport error is read in two fixed tangent directions,
as in the component equation.
-/

noncomputable section

open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Convergence Convergence.Smoothing Installation

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ, Eu n) ∞ M]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Reobserving a packet at a larger width charges the largest power of
the width ratio through the requested grade. At any smaller width the
velocity price is exactly the original velocity price. -/
def integerModeWidthCost (w δ : ℝ) (m : ℕ) : ℝ := (max 1 (δ / w)) ^ m

theorem integerModeWidthCost_of_le {δ w : ℝ} (hw : 0 < w) (h : δ ≤ w) (m : ℕ) :
    integerModeWidthCost w δ m = 1 := by
  simp [integerModeWidthCost, max_eq_left ((div_le_one hw).2 h)]

theorem integerMode_change_width {δ w a C : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) {j m : ℕ} (hj : j ≤ m) (bound : w^j * a ≤ C) :
    δ^j * a ≤ integerModeWidthCost w δ m * C := by
  have hC := (mul_nonneg (pow_nonneg hw.le _) ha).trans bound
  have ratio : 0 ≤ δ / w := div_nonneg hδ hw.le
  have pow : (δ / w)^j ≤ integerModeWidthCost w δ m :=
    (pow_le_pow_left₀ ratio (le_max_right 1 _) j).trans (pow_le_pow_right₀ (le_max_left _ _) hj)
  calc
    δ^j * a = (δ / w)^j * (w^j * a) := by rw [div_pow]; field_simp [hw.ne']
    _ ≤ (δ / w)^j * C := mul_le_mul_of_nonneg_left bound (pow_nonneg ratio _)
    _ ≤ integerModeWidthCost w δ m * C := mul_le_mul_of_nonneg_right pow hC

/-- The value and the unweighted first velocity are paid separately before
one takes their maximum in the native packet price. -/
def integerModeNativePrice (w δ : ℝ) (m : ℕ) (value velocity : ℝ) : ℝ :=
  max value (integerModeWidthCost w δ m * velocity)

theorem nativePacketBound_of_integer_mode (e : OpenPartialHomeomorph M X) (z : X) (hz : z ∈ e.target)
    (U : M → Y) (f : X → Y) (same : U ∘ (e.symm : X → M) =ᶠ[𝓝 z] f)
    {w δ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ) (m : ℕ) {value velocity : ℝ}
    (size : ‖f z‖ ≤ value) (jets : ∀ j ≤ m, w^j * ‖iteratedFDeriv ℝ j (fderiv ℝ f) z‖ ≤ velocity) :
    NativePacketBound e z m δ U (integerModeNativePrice w δ m value velocity) := by
  constructor
  · have eq : U (e.symm z) = f z := same.eq_of_nhds
    rw [eq]
    exact size.trans (le_max_left _ _)
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen (j+1) e.open_target hz, (same.iteratedFDeriv ℝ (j+1)).eq_of_nhds,
      ← norm_iteratedFDeriv_fderiv]
    exact (integerMode_change_width hw hδ (norm_nonneg _) hj (jets j hj)).trans (le_max_right _ _)

/-- The value at the centre of the old support and its neighbourhood agree
for the canonical chart extension used by the global integer packet. -/
theorem integerMode_placed_germ (e : OpenPartialHomeomorph M X) {Ω : Set X}
    (openΩ : IsOpen Ω) (inside : Ω ⊆ e.target) (f : X → Y) (z : X) (hz : z ∈ Ω) :
    e.source.indicator (Ω.indicator f ∘ (e : M → X)) ∘ (e.symm : X → M) =ᶠ[𝓝 z] f := by
  classical
  filter_upwards [openΩ.mem_nhds hz] with x hx
  simp only [Function.comp_apply, Set.indicator_of_mem (e.map_target (inside hx)),
    e.right_inv (inside hx), Set.indicator_of_mem hx]

/-- The tensor to be used in the native normal forcing is the amplitude
times the tensor entry of the smoothed pair formed with the physical
multiplier `s*μ`. The units for the position and tensor are tracked
simultaneously in this identity. -/
theorem integerMode_native_forcing_units {ι : Type*} [Fintype ι] (A : BufferedScalarAtlas ι n M)
    (g : Reference.Draft.Metric n M) (F W : M → Y) (s : {r : ℝ // 0 < r})
    {μ : ℝ} (hμ : μ ≠ 0) (h width : ℝ) (m : ℕ) (e : OpenPartialHomeomorph M X) (z : X) :
    let σ := (s : ℝ) * μ
    let current := installedPosition F W σ
    let Qn := smoothedCorrectionPair m width A.part A.chart A.cutoff W (originalTransferDemand g current σ h)
    let Qp := smoothedCorrectionPair m width A.part A.chart A.cutoff ((s : ℝ) • W)
      (originalTransferDemand g current μ h)
    installedPosition F Qn.1 σ = installedPosition F Qp.1 μ ∧
      chartComparisonDemand h e Qn.2 z = ((s : ℝ)^2)⁻¹ • chartComparisonDemand h e Qp.2 z := by
  intro σ current Qn Qp
  have same := physicalNativeDemand_pair_units A g F W s hμ h width m
  refine ⟨same.2.1.symm, ?_⟩
  rw [same.2.2 e z, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ s.property.ne'), one_smul]

/-- A compactly placed integer mode with the actual local real and
imaginary positions, their packet prices and the chart metric identity.
The principal and transport are bilinear evaluations on the same
directions as the true metric derivative. -/
structure PlacedIntegerMode (G : M → Y) (e : OpenPartialHomeomorph M X)
    (Ω Z K : Set X) (σ w : ℝ) (grade : ℕ) (value velocity errorFee : ℝ)
    (carrier : X → ℂ) (principal transport : X → X → X → ℂ)
    (UR UI : X → Y) where
  mode : QuarticModeField n M
  realPlacement : mode.realField = e.source.indicator (Ω.indicator UR ∘ (e : M → X))
  imagPlacement : mode.imagField = e.source.indicator (Ω.indicator UI ∘ (e : M → X))
  imagSmooth : ContMDiff IM IY ∞ mode.imagField
  realSupport : tsupport mode.realField ⊆ e.symm '' K
  imagSupport : tsupport mode.imagField ⊆ e.symm '' K
  sampled : ∀ δ : ℝ, 0 ≤ δ → ∀ z ∈ Z,
    NativePacketBound e z grade δ mode.realField (integerModeNativePrice w δ grade value velocity) ∧
    NativePacketBound e z grade δ mode.imagField (integerModeNativePrice w δ grade value velocity)
  transportRegular : ∀ u v, ContDiffOn ℝ ∞ (fun y ↦ w * (carrier y * transport u v y).re) Ω
  transportBound : ∀ δ : ℝ, 0 ≤ δ → ∀ u v, ∀ i ≤ grade, ∀ z ∈ Z,
    δ^i * ‖iteratedFDeriv ℝ i (fun y ↦ w * (carrier y * transport u v y).re) z‖ ≤
      (integerModeWidthCost w δ grade * errorFee) * (‖u‖*‖v‖)
  metric : ∀ z ∈ Ω, ∀ a d : X, carrier z ≠ 0 ∧
    let γ := fun (U : M → Y) (t : ℝ) ↦ quarticPacketComponent e a d
      (inducedMetric (I := IM) (fun x ↦ G x + t • U x)) z
    (carrier z)⁻¹ * (Complex.ofReal (deriv (γ mode.realField : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ mode.imagField : ℝ → ℝ) (0 : ℝ))) =
      (σ : ℂ) * (principal a d z + (w : ℂ) * transport a d z)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev integerModeDualSeminorm (d : ℕ) :
    SeminormedAddCommGroup (Eu d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := Eu d) (F := ℝ)

attribute [local instance 2300] integerModeDualSeminorm

private abbrev integerModeBilinearSeminorm (d : ℕ) :
    SeminormedAddCommGroup (Eu d →L[ℝ] Eu d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := Eu d) (F := Eu d →L[ℝ] ℝ)

attribute [local instance 2300] integerModeBilinearSeminorm

/-- The physical determinant, the actual shaped Hessian and the source and frame
jets pay both sampled prices of the compactly placed pair. The comparison
map in the induced metric is exactly the one differentiated in the Gram term. -/
theorem exists_priced_placed_integer_mode_of_physical_rows
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n k : ℕ} {Nₘ : Type*}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ]
    [IsManifold 𝓘(ℝ, Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape Kerror : ℝ, 0 < Kshape ∧ 0 < Kerror ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 ≤ R_B →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let Merr := 4 * Kj * P₁ + Kerror * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj Dadj : ℝ, 0 ≤ Cadj ∧ 0 ≤ Dadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let Lerr := W * (Fintype.card J : ℝ) * Dadj * V
    let berr := max Lerr (R_B * (K₀ * Lerr + 1))
    let Terr := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (berr*Merr) N * berr * T₀
    let CΓ := GlobalEmbedding.Continuation.actualConnectionSlowConstant g cG G₀ G₀
    let Ct := 2 * (1 + (2:ℝ)^g * CΓ) * Terr
    let Cmod := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost 1 *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant g (4 * max P₀ P₁)
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n) *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (Fstar : Nₘ → Eu (criticalDim n)) (e : OpenPartialHomeomorph Nₘ (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ Fstar →
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ Nₘ → Ω ⊆ e.target →
    let G := Fstar ∘ (e.symm : Eu n → Nₘ)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k),
    μ ≠ 0 → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    (∀ y ∈ Ω, ∀ q : Eu k, frame y (strength y q) ∈
      (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) →
    let row : Fin k → Eu n → (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) := fun i =>
      CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    ∀ K : Set (Eu n), IsCompact K → K ⊆ Ω → (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin (criticalDim n) =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin (criticalDim n) =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let Epacket := |μ| * w * CT + Cnor
    let principal := fun u v y ↦
      let q := j.symm (symmetricSquareProduct (Eu n) u v)
      ((TR y q : ℝ) : ℂ) + Complex.I * ((TI y q : ℝ) : ℂ)
    let transport := fun u v y ↦
      let D := fderiv ℝ G y
      let Γ := (D.adjoint.comp D).inverse (D.adjoint (fderiv ℝ (fderiv ℝ G) y u v))
      let L := fun C : Eu n → Eu n ↦
        inner ℝ (fderiv ℝ C y u) v + inner ℝ (fderiv ℝ C y v) u - 2 * inner ℝ Γ (C y)
      ((L CR : ℝ) : ℂ) + Complex.I * ((L CI : ℝ) : ℂ)
    Nonempty (PlacedIntegerMode Fstar e Ω Z K μ w g (Cfast*Epacket/Δ)
      (Cfast*Epacket/(w*Δ)) (Cmod*w*Ct/(ell*Δ)) a principal transport UR UI) := by
  classical
  obtain ⟨Kshape, hshapePrice, book⟩ := mixed_integer_carrier_physical_packet_weighted_position_velocity
    (ι := ι) (J := J) (F := F) (k := k) (p := criticalDim n) j
  obtain ⟨Kerror, herrorPrice, errorBook⟩ := mixed_integer_carrier_physical_packet_weighted_transport_at_width
    (ι := ι) (J := J) (F := F) (k := k) (p := criticalDim n) j
  refine ⟨Kshape, Kerror, hshapePrice, herrorPrice, ?_⟩
  intro β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hp₀ hp₁ hr₀ hV hb₀ ht₀ hf₀ he₀ hcG hg₀ N Kj K₀ M Merr W U
  obtain ⟨Cadj, hCadj, box, price⟩ :=
    book β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hp₀ hp₁ hr₀ hV hb₀ ht₀ hf₀ he₀ hcG hg₀
  obtain ⟨Dadj, hDadj, _, errorPrice⟩ :=
    errorBook β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hp₀ hp₁ hr₀ hV hb₀ ht₀ hf₀ he₀ hcG hg₀
  refine ⟨Cadj, Dadj, hCadj, hDadj, box, ?_⟩
  intro Lerr berr Terr CΓ Ct Cmod L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ Fstar e smooth he hΩe G μ H B TR TI frame strength hμ himm reserve hGj
    hH hs hshape normal row hrowj hTR hTI hframe hstrength i₀ c hchart ξ mixed pencil
    det hframeval hright hcost K hK hKΩ hzero solve cR cI eR eI CR CI νR νI a P Q UR UI Epacket principal transport
  have hG : ContDiffOn ℝ ∞ G Ω :=
    ((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hΩe
  have hrow (i : Fin k) : ContDiffOn ℝ ∞ (row i) Ω := by
    apply contDiffOn_infty.mpr
    intro order
    let axis := fun y : Eu n => frame y (strength y (EuclideanSpace.single i (1 : ℝ)))
    have axisSmooth : ContDiffOn ℝ ∞ axis Ω :=
      hframe.clm_apply (hstrength.clm_apply contDiffOn_const)
    exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ G axis hΩ order
      (contDiffOn_infty.mp hG (order+2)) (contDiffOn_infty.mp axisSmooth order)
      (fun y hy => normal y hy (EuclideanSpace.single i 1))
  obtain ⟨_, _, _, _, position, velocity⟩ := price ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ G μ H B TR TI frame strength hG himm reserve hGj hH hs hshape
    hrow hrowj hTR hTI hframe hstrength i₀ c hchart det hframeval hright hcost
  have error := errorPrice ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    G μ H B TR TI frame strength hG himm reserve hGj hH hs hshape hrow hrowj hTR hTI hframe hstrength
    i₀ c hchart det hframeval hright hcost
  obtain ⟨_, _, rows⟩ := CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  have hB : ContDiffOn ℝ ∞ B Ω := by
    apply contDiffOn_infty.mpr
    intro d
    have regular := rows k (criticalDim n) (d+2) 0 μ (by omega) le_rfl Ω hΩ G frame strength B hshape
      (fun _ ↦ 0) (fun i ↦ contDiffOn_infty.mp (hrow i) (d+2)) (by
        intro i y hy
        simp [show d+2-1 = d+1 by omega])
    exact regular.1.of_le (by exact_mod_cast (show d ≤ d+2 by omega))
  have invert (y : Eu n) (hy : y ∈ Ω) : Function.Bijective (mixed y) := by
    let E := c.fiberEquiv y (hchart hy)
    let mat : Matrix J J ℝ := fun i l ↦ mixed y (β l) (E (u i))
    have same : mat = fun i l ↦ pencil y (β l) (c.inclusion y (u i)) := by
      funext i l
      change mixedStressCovector j (ξ y) (β l) (c.fiberEquiv y (hchart hy) (u i) : S) =
        mixedStressCovector j (ξ y) (β l) (c.inclusion y (u i))
      rw [c.inclusion_eq y (hchart hy) (u i)]
    have unit : IsUnit mat := mat.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
      rw [same]
      exact abs_pos.mp (hΔ.trans_le (det y hy))))
    let read (l : StrongDual ℝ (B y).ker) := fun i ↦ l (E (u i))
    have faithful : Function.Injective read := by
      intro l t eq
      have columns : l.toLinearMap = t.toLinearMap :=
        (u.map E.toLinearEquiv).ext (fun i ↦ congrFun eq i)
      exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun columns v
    have eval (v : J → ℝ) : read (mixed y (β.equivFun.symm v)) = mat.mulVec v := by
      funext i
      let rowMap := (ContinuousLinearMap.apply ℝ ℝ (E (u i))).comp (mixed y)
      change rowMap (β.equivFun.symm v) = ∑ l, rowMap (β l) * v l
      simp only [β.equivFun_symm_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
    have action (v : StrongDual ℝ (Eu n)) : mat.mulVec (β.equivFun v) = read (mixed y v) := by
      simpa only [LinearEquiv.symm_apply_apply] using (eval (β.equivFun v)).symm
    constructor
    · intro x z eq
      apply β.equivFun.injective
      apply (Matrix.mulVec_injective_iff_isUnit.mpr unit)
      rw [action, action, eq]
    · intro t
      obtain ⟨v, eq⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr unit) (read t)
      exact ⟨β.equivFun.symm v, faithful ((eval v).trans eq)⟩
  obtain ⟨hR, hI, hsR, hsI, _, _, metric⟩ := mixed_integer_carrier_global_metric_identity
    Fstar smooth e he hΩ hK hKΩ hΩe himm m φ wavelength hw hμ hfast hφ j H hH B hB hs TR TI
    hTR hTI hzero frame strength hframe hstrength normal hshape invert
  let WR := e.source.indicator (Ω.indicator UR ∘ (e : Nₘ → Eu n))
  let WI := e.source.indicator (Ω.indicator UI ∘ (e : Nₘ → Eu n))
  let Vmode : QuarticModeField n Nₘ := ⟨WR, WI, hR⟩
  refine ⟨⟨Vmode, rfl, rfl, hI, hsR, hsI, ?_, ?_, ?_, ?_⟩⟩
  · intro δ hδ z hz
    have zΩ := hZ hz
    have sizes := position 0 (Nat.zero_le _) z hz
    have pair : ‖UR z‖ ≤ Cfast*Epacket/Δ ∧ ‖UI z‖ ≤ Cfast*Epacket/Δ := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using sizes.2.2
    exact ⟨nativePacketBound_of_integer_mode e z (hΩe zΩ) WR UR (integerMode_placed_germ e hΩ hΩe UR z zΩ)
        hw hδ g pair.1 (fun i hi ↦ (velocity i hi z hz).1),
      nativePacketBound_of_integer_mode e z (hΩe zΩ) WI UI (integerMode_placed_germ e hΩ hΩe UI z zΩ)
        hw hδ g pair.2 (fun i hi ↦ (velocity i hi z hz).2)⟩
  · intro u v
    exact (error u v).2.2.1
  · intro δ hδ u v i hi z hz
    have factor : max 1 ((δ/w)^g) = integerModeWidthCost w δ g := by
      rcases le_total (δ/w) 1 with small | large
      · rw [integerModeWidthCost, max_eq_left small, one_pow,
          max_eq_left (pow_le_one₀ (div_nonneg hδ hw.le) small)]
      · have power : 1 ≤ (δ/w)^g := by
          simpa only [pow_zero] using (pow_le_pow_right₀ large (Nat.zero_le g))
        rw [integerModeWidthCost, max_eq_right large, max_eq_right power]
    calc
      _ ≤ max 1 ((δ/w)^g) * (Cmod*w*Ct/(ell*Δ) * ‖u‖ * ‖v‖) :=
        ((error u v).2.2.2.2.2 δ hδ i hi z hz).1
      _ = _ := by rw [factor]; ring
  · intro z hz u v
    have nonzero : a z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (Complex.exp_ne_zero _)
    refine ⟨nonzero, ?_⟩
    obtain ⟨_, _, identity⟩ := metric z hz u v
    refine identity.trans ?_
    dsimp only [principal, transport]
    push_cast
    ring


/-- The placed packet also accepts a precomputed table of smooth normalized rows. -/
theorem exists_priced_placed_integer_mode
    {ι : Type*} {J : Type*} {S : Type*} {F : Type*} {n k : ℕ} {Nₘ : Type*}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ]
    [IsManifold 𝓘(ℝ, Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Kshape Kerror : ℝ, 0 < Kshape ∧ 0 < Kerror ∧
    ∀ (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (g : ℕ) (P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ : ℝ),
      0 ≤ P₀ → 0 ≤ P₁ → 0 ≤ R₀ → 0 ≤ V → 0 ≤ R_B →
      0 ≤ T₀ → 0 ≤ F₀ → 0 ≤ E₀ → 0 < cG → 0 ≤ G₀ →
    let N := g+1
    let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
    let K₀ := 4 * Kj * P₀
    let M := 4 * Kj * P₁ + Kshape * R₀
    let Merr := 4 * Kj * P₁ + Kerror * R₀
    let W := ∑ l, ‖β l‖
    let U := K₀ * W * V
    ∃ Cadj Dadj : ℝ, 0 ≤ Cadj ∧ 0 ≤ Dadj ∧
      (∀ N : Matrix J J ℝ, (∀ i l, |N i l| ≤ U) → ∀ i l, |N.adjugate i l| ≤ Cadj) ∧
    let Lerr := W * (Fintype.card J : ℝ) * Dadj * V
    let berr := max Lerr (R_B * (K₀ * Lerr + 1))
    let Terr := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (berr*Merr) N * berr * T₀
    let CΓ := GlobalEmbedding.Continuation.actualConnectionSlowConstant g cG G₀ G₀
    let Ct := 2 * (1 + (2:ℝ)^g * CΓ) * Terr
    let Cmod := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost 1 *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant g (4 * max P₀ P₁)
    let L := W * (Fintype.card J : ℝ) * Cadj * V
    let b := max L (R_B * (K₀ * L + 1))
    let Ctan := (2 : ℝ)^N * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * T₀
    let Cnor := (2 : ℝ)^N * F₀ * ((2 : ℝ)^N * E₀ * Ctan)
    let Cgram := (2:ℝ)^N * G₀ *
      GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let CT := (2:ℝ)^N * Cgram * Ctan
    let Cfast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n) *
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : ι →₀ ℤ) (φ : ι → Eu n → ℝ) (wavelength : ι → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (Fstar : Nₘ → Eu (criticalDim n)) (e : OpenPartialHomeomorph Nₘ (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ Fstar →
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ Nₘ → Ω ⊆ e.target →
    let G := Fstar ∘ (e.symm : Eu n → Nₘ)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k),
    μ ≠ 0 → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    (∀ y ∈ Ω, ∀ q : Eu k, frame y (strength y q) ∈
      (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) →
    let row : Fin k → Eu n → (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) := fun i =>
      CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i TR x‖ ≤ T₀ ∧ ell^i * ‖iteratedFDeriv ℝ i TI x‖ ≤ T₀ ∧
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    ∀ K : Set (Eu n), IsCompact K → K ⊆ Ω → (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (mixed y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
    let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
      (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    let νR := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
    let νI := fun y : Eu n => frame y (strength y
      ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y) ((μ*w) • CR y) + νR y
    let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ G y) ((μ*w) • CI y) + νI y
    let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin (criticalDim n) =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
    let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin (criticalDim n) =>
      (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
    let Epacket := |μ| * w * CT + Cnor
    let principal := fun u v y ↦
      let q := j.symm (symmetricSquareProduct (Eu n) u v)
      ((TR y q : ℝ) : ℂ) + Complex.I * ((TI y q : ℝ) : ℂ)
    let transport := fun u v y ↦
      let D := fderiv ℝ G y
      let Γ := (D.adjoint.comp D).inverse (D.adjoint (fderiv ℝ (fderiv ℝ G) y u v))
      let L := fun C : Eu n → Eu n ↦
        inner ℝ (fderiv ℝ C y u) v + inner ℝ (fderiv ℝ C y v) u - 2 * inner ℝ Γ (C y)
      ((L CR : ℝ) : ℂ) + Complex.I * ((L CI : ℝ) : ℂ)
    Nonempty (PlacedIntegerMode Fstar e Ω Z K μ w g (Cfast*Epacket/Δ)
      (Cfast*Epacket/(w*Δ)) (Cmod*w*Ct/(ell*Δ)) a principal transport UR UI) := by
  obtain ⟨Kshape, Kerror, hshape, herror, book⟩ :=
    exists_priced_placed_integer_mode_of_physical_rows (ι := ι) (J := J) (F := F) (Nₘ := Nₘ) (k := k) j
  refine ⟨Kshape, Kerror, hshape, herror, ?_⟩
  intro β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hp₀ hp₁ hr₀ hV hb₀ ht₀ hf₀ he₀ hcG hg₀ N Kj K₀ M Merr W U
  obtain ⟨Cadj, Dadj, hCadj, hDadj, box, place⟩ :=
    book β u g P₀ P₁ R₀ V R_B T₀ F₀ E₀ cG G₀ hp₀ hp₁ hr₀ hV hb₀ ht₀ hf₀ he₀ hcG hg₀
  refine ⟨Cadj, Dadj, hCadj, hDadj, box, ?_⟩
  intro Lerr berr Terr CΓ Ct Cmod L b Ctan Cnor Cgram CT Cfast ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w
    hw hwℓ hfast hm hφ hφ₀ hφ₁ Fstar e smooth he hΩe G μ H B TR TI frame strength hμ himm reserve hGj
    hH hs hshape normal row _
  exact place ell Δ hell hΔ hΔ₁ Ω Z hΩ hZ m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    Fstar e smooth he hΩe μ H B TR TI frame strength hμ himm reserve hGj hH hs hshape normal

namespace PlacedIntegerMode

variable {G : M → Eu (criticalDim n)} {e : OpenPartialHomeomorph M (Eu n)}
  {Ω Z K : Set (Eu n)} {σ w : ℝ} {grade : ℕ} {value velocity errorFee : ℝ}
  {carrier : Eu n → ℂ} {principal transport : Eu n → Eu n → Eu n → ℂ}
  {UR UI : Eu n → Eu (criticalDim n)}

/-- At derivative order `k` the actual transport uses the width ratio to
the power `k`, including when the placement was built through a higher grade. -/
def germAtOrder (packet : PlacedIntegerMode (n := n) G e Ω Z K σ w grade
      value velocity errorFee carrier principal transport UR UI)
    (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) {z : X} (hz : z ∈ Z)
    (u v : X) (k : ℕ) (hk : k ≤ grade) {δ : ℝ} (hδ : 0 ≤ δ) :
    QuarticModeGerm packet.mode G e u v z k σ δ w
      ((integerModeWidthCost w δ k * errorFee) * (‖u‖*‖v‖)) carrier (principal u v) where
  transport := transport u v
  jet := ⟨Ω, openΩ, sample hz, ((packet.transportRegular u v).of_le (by simp)) z (sample hz), by
    rw [iteratedFDerivWithin_of_isOpen k openΩ (sample hz)]
    by_cases hw : 0 < w
    · have atCarrier := packet.transportBound w hw.le u v k hk z hz
      rw [integerModeWidthCost_of_le hw le_rfl, one_mul] at atCarrier
      simpa only [mul_assoc] using
        integerMode_change_width hw hδ (norm_nonneg _) (le_refl k) atCarrier
    · have small : δ / w ≤ 1 := (div_nonpos_of_nonneg_of_nonpos hδ (le_of_not_gt hw)).trans zero_le_one
      simpa only [integerModeWidthCost, max_eq_left small, one_pow, one_mul] using
        packet.transportBound δ hδ u v k hk z hz⟩
  nonzero := fun y hy ↦ (packet.metric y hy u v).1
  demodulated := fun y hy ↦ (packet.metric y hy u v).2

/-- The real transport slot of a mode uses a scalar estimate on each
pair of directions. The neighbourhood is the same open material chart on
which the metric identity for the very same global pair was proved. -/
def germ (packet : PlacedIntegerMode (n := n) G e Ω Z K σ w grade
      value velocity errorFee carrier principal transport UR UI)
    (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) {z : X} (hz : z ∈ Z)
    (u v : X) (k : ℕ) (hk : k ≤ grade) {δ fee : ℝ} (hδ : 0 ≤ δ)
    (errorPaid : integerModeWidthCost w δ grade * errorFee ≤ fee) :
    QuarticModeGerm packet.mode G e u v z k σ δ w (fee * (‖u‖*‖v‖)) carrier (principal u v) := by
  let paid := packet.germAtOrder openΩ sample hz u v k hk hδ
  have nonnegative : 0 ≤ errorFee * (‖u‖*‖v‖) := by
    have atZero := packet.transportBound 0 le_rfl u v 0 (Nat.zero_le grade) z hz
    have nonneg := (mul_nonneg (pow_nonneg (le_refl (0 : ℝ)) 0) (norm_nonneg _)).trans atZero
    simpa [integerModeWidthCost] using nonneg
  have factor : integerModeWidthCost w δ k ≤ integerModeWidthCost w δ grade :=
    pow_le_pow_right₀ (le_max_left 1 (δ/w)) hk
  have enlarge : (integerModeWidthCost w δ k * errorFee) * (‖u‖*‖v‖) ≤ fee * (‖u‖*‖v‖) := calc
    _ = integerModeWidthCost w δ k * (errorFee * (‖u‖*‖v‖)) := mul_assoc _ _ _
    _ ≤ integerModeWidthCost w δ grade * (errorFee * (‖u‖*‖v‖)) :=
      mul_le_mul_of_nonneg_right factor nonnegative
    _ = (integerModeWidthCost w δ grade * errorFee) * (‖u‖*‖v‖) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right errorPaid (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact ⟨paid.transport, ⟨paid.jet.window, paid.jet.isOpen, paid.jet.mem, paid.jet.reg,
    paid.jet.bound.trans enlarge⟩, paid.nonzero, paid.demodulated⟩

/-- Price a sample in the owning chart. The only remaining numerical
comparisons charge the computed position/velocity and transport constants
to a mode's two fee slots. -/
theorem active (packet : PlacedIntegerMode (n := n) G e Ω Z K σ w grade
      value velocity errorFee carrier principal transport UR UI)
    (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) {z : X} (hz : z ∈ Z)
    {m : ℕ} (order : m + 2 ≤ grade) {δ pv : ℝ} (hδ : 0 ≤ δ)
    (valuePaid : integerModeNativePrice w δ grade value velocity ≤ pv) (pe : ℕ → ℝ)
    (errorPaid : ∀ k ≤ m, integerModeWidthCost w δ grade * errorFee ≤ pe k) :
    NativePacketBound e z (m+2) δ packet.mode.realField pv ∧
      ∀ k ≤ m, ∀ u v, Nonempty (QuarticModeGerm packet.mode G e u v z k σ δ w
        (pe k * (‖u‖*‖v‖)) carrier (principal u v)) := by
  have native := (packet.sampled δ hδ z hz).1
  refine ⟨⟨native.1.trans valuePaid, fun i hi ↦ (native.2 i (hi.trans order)).trans valuePaid⟩, ?_⟩
  intro k hk u v
  exact ⟨packet.germ openΩ sample hz u v k (by omega) hδ (errorPaid k hk)⟩

end PlacedIntegerMode

/-- Germ equality of two displacements preserves the actual derivative of
their induced metric curves, for every pair of chart tangent vectors. -/
theorem integerMode_metric_path_congr (G : M → Y) (e : OpenPartialHomeomorph M X)
    (u v z : X) {U V : M → Y} (same : U =ᶠ[𝓝 (e.symm z)] V) :
    let γ := fun (P : M → Y) (t : ℝ) ↦ quarticPacketComponent e u v
      (inducedMetric (I := IM) (fun x ↦ G x + t • P x)) z
    deriv (γ U) 0 = deriv (γ V) 0 := by
  intro γ
  apply congrArg (fun f : ℝ → ℝ ↦ deriv f 0)
  funext t
  have path : (fun x ↦ G x + t • U x) =ᶠ[𝓝 (e.symm z)] (fun x ↦ G x + t • V x) := by
    filter_upwards [same] with x hx
    rw [hx]
  have vel : actualVelocity (I := IM) (fun x ↦ G x + t • U x) (e.symm z) =
      actualVelocity (I := IM) (fun x ↦ G x + t • V x) (e.symm z) := by
    apply ContinuousLinearMap.ext
    intro w
    exact DFunLike.congr_fun (path.mfderiv_eq (I := IM) (I' := IY)) w
  change inner ℝ (actualVelocity (I := IM) _ _ (inverseChartTangent e z u))
      (actualVelocity (I := IM) _ _ (inverseChartTangent e z v)) =
    inner ℝ (actualVelocity (I := IM) _ _ (inverseChartTangent e z u))
      (actualVelocity (I := IM) _ _ (inverseChartTangent e z v))
  rw [vel]

/-- Data from the actual physical carrier construction at one active
observation. The restrict-to-chart equalities compare the prescribed global
mode with both members of that construction on an open manifold patch. -/
structure IntegerModeObservation {ι : Type*} {N : ℕ} (D : QuarticComponentData n ι N)
    (b : ι) (j : Fin N) (e : OpenPartialHomeomorph M X) (z : X) (G : M → Y)
    (σ δ : ℝ) (m : ℕ) (V : QuarticModeField n M) where
  domain : Set X
  samples : Set X
  support : Set X
  openDomain : IsOpen domain
  inside : samples ⊆ domain
  sample : z ∈ samples
  grade : ℕ
  enough : m+2 ≤ grade
  value : ℝ
  velocity : ℝ
  errorFee : ℝ
  realPosition : X → Y
  imagPosition : X → Y
  transport : X → X → X → ℂ
  charged : PlacedIntegerMode G e domain samples support σ (D.wavelength j) grade value velocity errorFee
    (D.carrier b j) (D.principal b j) transport realPosition imagPosition
  patch : Set M
  openPatch : IsOpen patch
  mem : e.symm z ∈ patch
  realEq : EqOn V.realField charged.mode.realField patch
  imagEq : EqOn V.imagField charged.mode.imagField patch
  valuePaid : integerModeNativePrice (D.wavelength j) δ grade value velocity ≤ D.packetValue b z j
  errorPaid : ∀ k ≤ m, integerModeWidthCost (D.wavelength j) δ grade * errorFee ≤ D.packetError b z k j

/-- Both the scalar demodulation equation and the native position bound
pass to the chosen global mode. Matching the positions only at the sample
would not determine either its spatial jets or its metric variation. -/
theorem IntegerModeObservation.active {ι : Type*} {N : ℕ} {D : QuarticComponentData n ι N}
    {b : ι} {j : Fin N} {e : OpenPartialHomeomorph M X} {z : X} {G : M → Y}
    {σ δ : ℝ} {m : ℕ} {V : QuarticModeField n M}
    (fit : IntegerModeObservation D b j e z G σ δ m V) (hz : z ∈ e.target) (hδ : 0 ≤ δ) :
    NativePacketBound e z (m+2) δ V.realField (D.packetValue b z j) ∧
      ∀ k ≤ m, ∀ u v, Nonempty (QuarticModeGerm V G e u v z k σ δ (D.wavelength j)
        (D.packetError b z k j * (‖u‖*‖v‖)) (D.carrier b j) (D.principal b j u v)) := by
  let O := e.target ∩ (e.symm : X → M) ⁻¹' fit.patch
  have hO : IsOpen O := e.isOpen_inter_preimage_symm fit.openPatch
  have mem : z ∈ O := ⟨hz, fit.mem⟩
  have realGerm : V.realField ∘ (e.symm : X → M) =ᶠ[𝓝 z] fit.charged.mode.realField ∘ (e.symm : X → M) :=
    by
      filter_upwards [hO.mem_nhds mem] with y hy
      exact fit.realEq hy.2
  obtain ⟨native, germs⟩ := fit.charged.active fit.openDomain fit.inside fit.sample fit.enough hδ fit.valuePaid
    (fun k ↦ D.packetError b z k j) fit.errorPaid
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [fit.realEq fit.mem]
    exact native.1
  · intro k hk
    rw [iteratedFDerivWithin_of_isOpen (k+1) e.open_target hz,
      (realGerm.iteratedFDeriv ℝ (k+1)).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen (k+1) e.open_target hz]
    exact native.2 k hk
  · intro k hk u v
    obtain ⟨q⟩ := germs k hk u v
    let W := q.jet.window ∩ O
    have openW : IsOpen W := q.jet.isOpen.inter hO
    have zW : z ∈ W := ⟨q.jet.mem, mem⟩
    have sub : W ⊆ q.jet.window := fun _ h ↦ h.1
    refine ⟨⟨q.transport, ⟨W, openW, zW, q.jet.reg.mono sub, q.jet.restrict_bound openW zW⟩,
      fun y hy ↦ q.nonzero y hy.1, ?_⟩⟩
    intro y hy γ
    have here : ∀ᶠ p in 𝓝 (e.symm y), p ∈ fit.patch := fit.openPatch.mem_nhds hy.2.2
    have re : V.realField =ᶠ[𝓝 (e.symm y)] fit.charged.mode.realField := here.mono (fun _ h ↦ fit.realEq h)
    have im : V.imagField =ᶠ[𝓝 (e.symm y)] fit.charged.mode.imagField := here.mono (fun _ h ↦ fit.imagEq h)
    change (D.carrier b j y)⁻¹ * (Complex.ofReal (deriv (γ V.realField : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ V.imagField : ℝ → ℝ) (0 : ℝ))) = _
    rw [show deriv (γ V.realField) 0 = _ from integerMode_metric_path_congr G e u v y re,
      show deriv (γ V.imagField) 0 = _ from integerMode_metric_path_congr G e u v y im]
    exact q.demodulated y hy.1

/-- All observations on a closed carrier body can use different material
chart representatives of one mode. The exterior contribution and its jets
are supplied by the closed-support theorem. -/
theorem modeReady_of_integer_observations {ι : Type*} {N : ℕ} (D : QuarticComponentData n ι N)
    (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X)
    (target : ∀ b, observe b ⊆ (chart b).target) (G : M → Y) (σ δ : ℝ) (hδ : 0 ≤ δ)
    (m : ℕ) (j : Fin N) (V : QuarticModeField n M) (body : Set M) (closed : IsClosed body)
    (realSupport : tsupport V.realField ⊆ body) (imagSupport : tsupport V.imagField ⊆ body)
    (outside : ∀ b y, y ∈ (chart b).target → (chart b).symm y ∉ body → D.carrier b j y ≠ 0 ∧
      ∀ u v, D.principal b j u v y = 0)
    (nonnegative : ∀ b, ∀ z ∈ observe b, 0 ≤ D.packetValue b z j ∧ ∀ k ≤ m, 0 ≤ D.packetError b z k j)
    (paid : ∀ b, ∀ z ∈ observe b, (chart b).symm z ∈ body →
      Nonempty (IntegerModeObservation D b j (chart b) z G σ δ m V)) :
    D.ModeReady chart observe G σ δ m j V := by
  intro b z hz
  by_cases active : (chart b).symm z ∈ body
  · obtain ⟨fit⟩ := paid b z hz active
    exact fit.active (target b hz) hδ
  have zero := nativePacketBound_off_support V.realField (chart b) z (target b hz)
    (fun h ↦ active (realSupport h)) (m+2) δ
  have fees := nonnegative b z hz
  refine ⟨⟨zero.1.trans fees.1, fun k hk ↦ (zero.2 k hk).trans fees.1⟩, ?_⟩
  intro k hk u v
  exact ⟨QuarticModeGerm.off_body V G (chart b) u v z k σ δ (D.wavelength j) _
    (mul_nonneg (fees.2 k hk) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
    (D.carrier b j) (D.principal b j u v) body closed realSupport imagSupport (target b hz) active
    (fun y hy hbody ↦ ⟨(outside b y hy hbody).1, (outside b y hy hbody).2 u v⟩)⟩

/-- A mean and separately placed integer modes give exactly the single-
weight component solve. The degree and transport accounts are the sums of
the fees used for those modes on these observations. The output set can
retain the actual earlier fields when constructing the next forcing. -/
theorem quarticComponentSolve_of_integer_modes {ι : Type*} {N : ℕ}
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X)
    (target : ∀ b, observe b ⊆ (chart b).target)
    (i : Fin 4) (H : TensorSection (I := IM) (M := M)) (G : M → Y)
    (m : ℕ) (t σ h δ K L : ℝ) (hδ : 0 ≤ δ) (out : Set (QuarticWeight n M))
    (means : Set (QuarticMeanField n M))
    (modes : QuarticMeanField n M → (j : Fin N) → Set (QuarticModeField n M))
    (selected : quarticComponentOutputs D.wavelength means modes ⊆ out)
    (value : ∀ b, ∀ z ∈ observe b, |t|^(i.val+1) * (D.meanValue b z + ∑ j, D.packetValue b z j) ≤
      K * (h ^ (((i.val : ℝ)+1)/2-1/40) * δ ^ (-3*(i.val : ℝ)/2)))
    (error : ∀ b, ∀ z ∈ observe b, ∀ k ≤ m, |t|^(i.val+1) * (D.meanError b z k + ∑ j, D.packetError b z k j) ≤
      L * h ^ (2 + 1/8 : ℝ))
    (mean : ∃ P ∈ means, D.MeanReady chart observe H G σ δ m P)
    (integerModes : ∀ P ∈ means, D.MeanReady chart observe H G σ δ m P → ∀ j,
      ∃ V ∈ modes P j, ∃ body : Set M, IsClosed body ∧ tsupport V.realField ⊆ body ∧ tsupport V.imagField ⊆ body ∧
        (∀ b y, y ∈ (chart b).target → (chart b).symm y ∉ body →
          D.carrier b j y ≠ 0 ∧ ∀ u v, D.principal b j u v y = 0) ∧
        (∀ b, ∀ z ∈ observe b, 0 ≤ D.packetValue b z j ∧ ∀ k ≤ m, 0 ≤ D.packetError b z k j) ∧
        ∀ b, ∀ z ∈ observe b, (chart b).symm z ∈ body →
          Nonempty (IntegerModeObservation D b j (chart b) z G σ δ m V)) :
    QuarticComponentSolve chart observe i H G m t σ h δ K L out := by
  refine ⟨N, D, means, modes, selected, value, error, mean, ?_⟩
  intro P hP hmean j
  obtain ⟨V, hV, body, closed, re, im, inactive, nonneg, active⟩ := integerModes P hP hmean j
  exact ⟨V, hV, modeReady_of_integer_observations D chart observe target G σ δ hδ m j V body closed
    re im inactive nonneg active⟩

end CriticalEmbedding.Endpoint
end
