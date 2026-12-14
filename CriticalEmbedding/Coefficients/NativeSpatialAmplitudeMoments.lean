import CriticalEmbedding.Convergence.Smoothing.PhysicalTransport
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! Material amplitudes, scalar packet mass, and regularity of sampled position moments. -/

noncomputable section

open Set Function Filter Bundle Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths


set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Installation CriticalEmbedding.Convergence.Smoothing
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

section SpatialAmplitude

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline IsManifold GaussianPrimary MeasureTheory
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

/-- Multiply both global physical positions by a smooth amplitude on the material manifold. -/
def materialAmplitudePrimary {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (α : M → ℝ) (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) : GlobalSamplingPrimary Θ n M where
  realPosition θ x := α x • V.realPosition θ x
  imagPosition θ x := α x • V.imagPosition θ x
  realSmooth θ := smooth.smul (V.realSmooth θ)
  imagSmooth θ := smooth.smul (V.imagSmooth θ)

private theorem amplitude_velocity (e : OpenPartialHomeomorph M Model)
    (atlas : e ∈ IsManifold.maximalAtlas IM ∞ M) {z : Model} (hz : z ∈ e.target)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (f : M → PacketTarget) (smooth : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ f) (u : Model) :
    weightChartVelocity e (fun x => α x • f x) z u =
      α (e.symm z) • weightChartVelocity e f z u +
        fderiv ℝ (α ∘ (e.symm : Model → M)) z u • f (e.symm z) := by
  let a := α ∘ (e.symm : Model → M)
  let F := f ∘ (e.symm : Model → M)
  have tr := contMDiffAt_symm_of_mem_maximalAtlas atlas hz
  have da : DifferentiableAt ℝ a z :=
    (((regular (e.symm z)).comp z tr).contDiffAt).differentiableAt (by simp)
  have df : DifferentiableAt ℝ F z :=
    (((smooth (e.symm z)).comp z tr).contDiffAt).differentiableAt (by simp)
  have dmul := fderiv_chart_repr_apply (fun x => α x • f x) e atlas hz
    ((regular.smul smooth).contMDiffAt.mdifferentiableAt (by simp)) u
  have native := fderiv_chart_repr_apply f e atlas hz
    (smooth.contMDiffAt.mdifferentiableAt (by simp)) u
  change fderiv ℝ (fun y => a y • F y) z u = weightChartVelocity e (fun x => α x • f x) z u at dmul
  change fderiv ℝ F z u = weightChartVelocity e f z u at native
  rw [← dmul, ← native, fderiv_fun_smul da df]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] <;> rfl

/-- Twice the unweighted scalar position mass, at the original material point. -/
def physicalPositionSquare {Θ : Type*} (V : GlobalSamplingPrimary Θ n M) (θ : Θ) (x : M) : ℝ :=
  inner ℝ (V.realPosition θ x) (V.realPosition θ x) +
    inner ℝ (V.imagPosition θ x) (V.imagPosition θ x)

/-- The mixed position–velocity term is charted in the original material variable. -/
def physicalPositionMoment {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (θ : Θ) (e : OpenPartialHomeomorph M Model) (z u : Model) : ℝ :=
  inner ℝ (V.realPosition θ (e.symm z)) (weightChartVelocity e (V.realPosition θ) z u) +
    inner ℝ (V.imagPosition θ (e.symm z)) (weightChartVelocity e (V.imagPosition θ) z u)

/-- Product rule for the complete Hermitian tensor of the two actual masked positions. -/
theorem materialAmplitudePrimary_mean {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (e : OpenPartialHomeomorph M Model) (atlas : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (θ : Θ) {z : Model} (hz : z ∈ e.target) (u v : Model) :
    let a := α (e.symm z)
    let da := fderiv ℝ (α ∘ (e.symm : Model → M)) z
    (materialAmplitudePrimary V α regular).chartMean e θ z u v =
      a ^ 2 * V.chartMean e θ z u v + (1/2 : ℝ) *
        (a * (da u * physicalPositionMoment V θ e z v +
          da v * physicalPositionMoment V θ e z u) +
          da u * da v * physicalPositionSquare V θ (e.symm z)) := by
  dsimp only
  let pair (f : M → PacketTarget) (u v : Model) :=
    inner ℝ (weightChartVelocity e f z u) (weightChartVelocity e f z v)
  change (1/2 : ℝ) * (pair (fun x => α x • V.realPosition θ x) u v +
    pair (fun x => α x • V.imagPosition θ x) u v) =
    _ * ((1/2 : ℝ) * (pair (V.realPosition θ) u v + pair (V.imagPosition θ) u v)) + _
  dsimp only [pair, physicalPositionMoment, physicalPositionSquare]
  rw [amplitude_velocity e atlas hz α regular _ (V.realSmooth θ) u,
    amplitude_velocity e atlas hz α regular _ (V.realSmooth θ) v,
    amplitude_velocity e atlas hz α regular _ (V.imagSmooth θ) u,
    amplitude_velocity e atlas hz α regular _ (V.imagSmooth θ) v]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (weightChartVelocity e (V.realPosition θ) z u) (V.realPosition θ (e.symm z)),
    real_inner_comm (weightChartVelocity e (V.imagPosition θ) z u) (V.imagPosition θ (e.symm z))]
  ring

private theorem packet_rotation_inner (s : ℝ) (a b c f : PacketTarget) :
    inner ℝ (Real.cos s • a - Real.sin s • b) (Real.cos s • c - Real.sin s • f) +
      inner ℝ (Real.sin s • a + Real.cos s • b) (Real.sin s • c + Real.cos s • f) =
        inner ℝ a c + inner ℝ b f := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (norm := ring_nf) (inner ℝ a c + inner ℝ b f) * Real.sin_sq_add_cos_sq s

private theorem packet_carrier_cancel (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (d : ℝ) (y v : Model) :
    inner ℝ (a y) (realRow ξ a b d y v) + inner ℝ (b y) (imagRow ξ a b d y v) =
      d * (inner ℝ (a y) (envelopeRow a y v) + inner ℝ (b y) (envelopeRow b y v)) := by
  simp only [realRow, imagRow, inner_sub_right, inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (b y) (a y)]
  ring

/-- Cancellation of the common carrier holds for the positions themselves and for
their mixed first moments. Its fourth and third powers of the width are explicit. -/
theorem gaussian_position_moments (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    {d : ℝ} (hd : d ≠ 0) (z y : Model)
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    let x := z + d • y
    let r := realPosition ξ a b z d
    let i := imagPosition ξ a b z d
    (inner ℝ (r x) (r x) + inner ℝ (i x) (i x) =
      d^4 * envelope y ^ 2 * (inner ℝ (a y) (a y) + inner ℝ (b y) (b y))) ∧
    ∀ v : Model, inner ℝ (r x) (fderiv ℝ r x v) + inner ℝ (i x) (fderiv ℝ i x v) =
      d^3 * envelope y ^ 2 *
        (inner ℝ (a y) (envelopeRow a y v) + inner ℝ (b y) (envelopeRow b y v)) := by
  intro x r i
  let t := phase ξ z x / d^2
  let p := positionAmplitude a z d x
  let q := positionAmplitude b z d x
  have offset_at : offset z d x = y := offset_centered hd z y
  have pv : p = (d^2 * envelope y) • a y := by simp only [p, positionAmplitude, offset_at, smul_smul]
  have qv : q = (d^2 * envelope y) • b y := by simp only [q, positionAmplitude, offset_at, smul_smul]
  obtain ⟨pr,pi⟩ := position_rotation ξ a b z d x
  change r x = Real.cos t • p - Real.sin t • q at pr
  change i x = Real.sin t • p + Real.cos t • q at pi
  constructor
  · rw [pr, pi, packet_rotation_inner, pv, qv]
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  · intro v
    let R := realRow ξ a b d y v
    let I₀ := imagRow ξ a b d y v
    obtain ⟨dr,di⟩ := position_derivatives ξ a b hd z y v ha hb
    change fderiv ℝ r x v = envelope y • (Real.cos t • R - Real.sin t • I₀) at dr
    change fderiv ℝ i x v = envelope y • (Real.sin t • R + Real.cos t • I₀) at di
    rw [pr, pi, dr, di, real_inner_smul_right, real_inner_smul_right, ← mul_add,
      packet_rotation_inner, pv, qv, real_inner_smul_left, real_inner_smul_left, ← mul_add,
      packet_carrier_cancel]
    ring

/-- Demodulated physical kernel for multiplication by an arbitrary spatial amplitude.
Here A is its actual value, and dA is its actual covector at the observation. -/
def spatialAmplitudeKernel (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (d : ℝ) (y : Model) (A : ℝ) (dA : Model →L[ℝ] ℝ) (u v : Model) : ℝ :=
  let mixed := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let mass := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  A^2 * kernel ξ a b d y u v +
    d^3 * ((1/2:ℝ) * envelope y^2 * A * (dA u * mixed v + dA v * mixed u)) +
    d^4 * ((1/2:ℝ) * envelope y^2 * (dA u * dA v) * mass)

/-- The value and the two first width coefficients of the additional term vanish. -/
theorem spatialAmplitudeKernel_remainder (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (y : Model) (A : ℝ) (dA : Model →L[ℝ] ℝ) (u v : Model) :
    ∃ p₃ p₄ : ℝ, ∀ d : ℝ,
      spatialAmplitudeKernel ξ a b d y A dA u v - A^2 * kernel ξ a b d y u v =
        d^3 * p₃ + d^4 * p₄ := by
  let B := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let mass := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  refine ⟨(1/2:ℝ)*envelope y^2*A*(dA u*B v+dA v*B u),
    (1/2:ℝ)*envelope y^2*(dA u*dA v)*mass, fun d => ?_⟩
  dsimp only [spatialAmplitudeKernel, B, mass]
  ring


private theorem amplitudeAtCenter {Θ : Type*} (G : CenteredGaussianMenu Θ n)
    (θ : Θ) (d : ℝ) (x : Model) (ρ : ℝ) (t : Bool) :
    ContDiff ℝ ∞ ((G.mark θ (d,x)).chartAmplitude G.cutoff G.coordinate G.grade G.multi true t ρ) := by
  have freeze : ContDiff ℝ ∞ (fun y : Model => ((d,x),y)) :=
    (contDiff_const (c := (d,x))).prodMk contDiff_id
  have joint := GaussianPrimary.chartAmplitude_joint (G.mark θ) (G.mark_smooth θ)
    G.cutoff G.regularCutoff G.coordinate G.grade G.multi (fun _ => ρ) contDiff_const t
  have restricted := joint.comp freeze
  exact restricted

/-- A fixed physical mother gives the demodulated formula on its actual chart
at every admitted positive width, for every angle and every observed offset. -/
theorem materialAmplitudePrimary_gaussian {L Θ : Type*} [Fintype L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {j : L}
    {G : CenteredGaussianMenu Θ n} {K W : Set Model} {scale : ℝ → ℝ}
    (P : GaussianSourcePlan G site j K W scale)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    {d : ℝ} (hd : d ∈ Ioc 0 P.cap) {x : Model} (hx : x ∈ P.tube.centerWindow)
    (θ : Θ) (y u v : Model) (hit : x + d • y ∈ (site.chart j).target) :
    let e := site.chart j
    let z := x + d • y
    let m := G.mark θ (d,x)
    let amp := m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true
    (materialAmplitudePrimary (P.family d x) α regular).chartMean e θ z u v =
      spatialAmplitudeKernel m.frequency (amp false (scale d)) (amp true (scale d))
        d y (α (e.symm z)) (fderiv ℝ (α ∘ (e.symm : Model → M)) z) u v := by
  intro e z m amp
  let V := P.family d x
  let a := amp false (scale d)
  let b := amp true (scale d)
  let R := realPosition m.frequency a b x d
  let I₀ := imagPosition m.frequency a b x d
  have cs (t : Bool) : ContDiff ℝ ∞ (amp t (scale d)) :=
    amplitudeAtCenter G θ d x (scale d) t
  have da : DifferentiableAt ℝ a y := (cs false).differentiable (by simp) y
  have db : DifferentiableAt ℝ b y := (cs true).differentiable (by simp) y
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  obtain ⟨re,im⟩ := P.family_chart_germs hd hx θ hit
  change (V.realPosition θ ∘ (e.symm : Model → M)) =ᶠ[𝓝 z] R at re
  change (V.imagPosition θ ∘ (e.symm : Model → M)) =ᶠ[𝓝 z] I₀ at im
  have rv : V.realPosition θ (e.symm z) = R z := re.eq_of_nhds
  have iv : V.imagPosition θ (e.symm z) = I₀ z := im.eq_of_nhds
  have dr (w : Model) : weightChartVelocity e (V.realPosition θ) z w = fderiv ℝ R z w :=
    (fderiv_chart_repr_apply _ e atlas hit
      ((V.realSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : Model →L[ℝ] PacketTarget => l w) (re.fderiv_eq (𝕜 := ℝ)))
  have di (w : Model) : weightChartVelocity e (V.imagPosition θ) z w = fderiv ℝ I₀ z w :=
    (fderiv_chart_repr_apply _ e atlas hit
      ((V.imagSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : Model →L[ℝ] PacketTarget => l w) (im.fderiv_eq (𝕜 := ℝ)))
  have native : V.chartMean e θ z u v = kernel m.frequency a b d y u v := by
    change (1/2:ℝ)*(inner ℝ (weightChartVelocity e (V.realPosition θ) z u)
      (weightChartVelocity e (V.realPosition θ) z v) +
      inner ℝ (weightChartVelocity e (V.imagPosition θ) z u)
        (weightChartVelocity e (V.imagPosition θ) z v)) = _
    rw [dr, dr, di, di]
    exact actual_hermitian m.frequency a b hd.1.ne' x y u v da db
  let B := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let H := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  obtain ⟨mass,mixed⟩ := gaussian_position_moments m.frequency a b hd.1.ne' x y da db
  have hmass : physicalPositionSquare V θ (e.symm z) = d^4*envelope y^2*H := by
    rw [physicalPositionSquare,rv,iv]
    exact mass
  have hmoment (w : Model) : physicalPositionMoment V θ e z w = d^3*envelope y^2*B w := by
    rw [physicalPositionMoment,rv,iv,dr,di]
    exact mixed w
  change (materialAmplitudePrimary V α regular).chartMean e θ z u v =
    spatialAmplitudeKernel m.frequency a b d y _ _ u v
  rw [materialAmplitudePrimary_mean V α regular e atlas θ hit u v, native,
    hmoment, hmoment, hmass]
  dsimp only [spatialAmplitudeKernel,B,H]
  ring

end SpatialAmplitude


section ScalarPacketMass

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GaussianPrimary
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

/-- Freeze the carrier width for a mass reading, retaining every original
width power of its polynomial amplitudes in the corresponding coefficient. -/
def positionMassMark (m : PolynomialMark J n (criticalDim n))
    (grades : J → ℕ) (ξ : Model →L[ℝ] ℝ) : PolynomialMark J n (criticalDim n) :=
  { m with
    width := 0, frequency := ξ,
    realCoeff := fun j => m.width ^ grades j • m.realCoeff j,
    imagCoeff := fun j => m.width ^ grades j • m.imagCoeff j }

theorem positionMassMark_amplitude (m : PolynomialMark J n (criticalDim n))
    (grades : J → ℕ) (ξ : Model →L[ℝ] ℝ) (χ : Model → ℝ)
    (c : Fin n → Model →L[ℝ] ℝ) (power : J → Fin n → ℕ) (side : Bool) (s : ℝ) :
    (positionMassMark m grades ξ).chartAmplitude χ c (fun _=>0) power true side s =
      m.chartAmplitude χ c grades power true side s := by
  funext y
  cases side <;> simp only [PolynomialMark.chartAmplitude,PolynomialMark.chirped,positionMassMark,
    if_true,Bool.false_eq_true,if_false]
  all_goals
    simp only [PolynomialMark.polynomial,pow_zero,one_mul,smul_smul,mul_comm]

/-- Scalar mass reader on the very same compact material class. -/
def positionMassMenu (A : GrowingPrimaryMenu J P n) (ξ : Model →L[ℝ] ℝ) :
    GrowingPrimaryMenu J P n :=
  { A with
    mark := fun p => positionMassMark (A.mark p) A.grade ξ,grade := fun _=>0,
    smoothMark := ⟨contDiff_const,A.smoothMark.weight,contDiff_const,A.smoothMark.damping,A.smoothMark.chirp,
      fun j => ((A.smoothMark.width).pow (A.grade j)).smul (A.smoothMark.realCoeff j),
      fun j => ((A.smoothMark.width).pow (A.grade j)).smul (A.smoothMark.imagCoeff j)⟩ }

/-- The scalar density of the squared physical position after removal of d⁴. -/
def positionMassDensity (A : GrowingPrimaryMenu J P n) (q : P×Model) : ℝ :=
  let m := A.mark q.1
  let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
  m.weight*(1/2:ℝ)*envelope q.2^2*(‖c false 0 q.2‖^2 + ‖c true 0 q.2‖^2)

theorem mass_slot (A : GrowingPrimaryMenu J P n) (ξ : Model →L[ℝ] ℝ) (w : Model)
    (value : ξ w=1) :
    (positionMassMenu A ξ).fullSlot w w = positionMassDensity A := by
  funext q
  let m := A.mark q.1
  let c := (positionMassMark m A.grade ξ).chartAmplitude A.cutoff A.coordinate (fun _=>0) A.powers true
  change m.weight * kernel ξ (c false 0) (c true 0) 0 q.2 w w = _
  rw [zero_width,value,←envelope_sq]
  change _ = m.weight*(1/2:ℝ)*envelope q.2^2*(_+_)
  dsimp only [c]
  rw [positionMassMark_amplitude,positionMassMark_amplitude]
  ring

/-- The Gaussian decay price includes derivatives jointly in the material
parameter and in the offset, with the scalar weight of the original mark. -/
theorem positionMassDensity_price (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (i : Fin n) (N : ℕ) :
    ContDiff ℝ ∞ (positionMassDensity A) ∧ ∃ C>0,∀ p∈A.parameters,∀ y:Model,∀ j≤N,
      ‖iteratedFDeriv ℝ j (positionMassDensity A) (p,y)‖ ≤ C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  let w := nativeSlotBasis n i
  let ξ := ((nativeSlotBasis n).coord i).toContinuousLinearMap
  have one : ξ w = 1 := by simp [ξ,w,Module.Basis.coord_apply]
  let B := positionMassMenu A ξ
  have eq := mass_slot A ξ w one
  rw [←eq]
  exact ⟨B.fullSlot_smooth w w,B.fullSlot_mixed_price plateau w w N⟩

private theorem squared_norm_velocity (f : Model → PacketTarget) (y u : Model)
    (reg : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun x=>‖f x‖^2) y u = 2*inner ℝ (f y) (fderiv ℝ f y u) := by
  have h := (hasStrictFDerivAt_norm_sq (f y)).hasFDerivAt.comp y reg.hasFDerivAt
  rw [show fderiv ℝ (fun x => ‖f x‖^2) y = _ from h.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,innerSL_apply_apply,two_smul,two_mul,ContinuousLinearMap.add_apply]

/-- Differentiating the scalar mass in offset space gives exactly the mixed
slow position–velocity entry occurring in the third-order cutoff term. -/
def packetCutMass (menu : GrowingPrimaryMenu J P n) (ρ:ℝ) (q:P × Model) : ℝ :=
  let m:=menu.mark q.1
  let f:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
  m.weight*(1/2:ℝ)*envelope q.2^2*(‖f false ρ q.2‖^2+‖f true ρ q.2‖^2)

theorem packetCutMass_offset (A : GrowingPrimaryMenu J P n) (ρ:ℝ) (p : P) (y u : Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let a := c false ρ
    let b := c true ρ
    fderiv ℝ (fun w=>packetCutMass A ρ (p,w)) y u =
      m.weight*envelope y^2*
        (inner ℝ (a y) (envelopeRow a y u) + inner ℝ (b y) (envelopeRow b y u)) := by
  intro m c a b
  have smooth (side : Bool) : ContDiff ℝ ∞ (c side ρ) := by
    have freeze : ContDiff ℝ ∞ (fun y : Model => (p,y)) :=
      (contDiff_const (c := p)).prodMk contDiff_id
    have joint := chartAmplitude_joint A.mark A.smoothMark A.cutoff A.smoothCutoff A.coordinate
      A.grade A.powers (fun _ => ρ) contDiff_const side
    have restricted := joint.comp freeze
    exact restricted
  have da : DifferentiableAt ℝ a y := (smooth false).differentiable (by simp) _
  have db : DifferentiableAt ℝ b y := (smooth true).differentiable (by simp) _
  let v := fun z:Model=>‖a z‖^2+‖b z‖^2
  have da₂ : DifferentiableAt ℝ (fun z=>‖a z‖^2) y :=
    ((hasStrictFDerivAt_norm_sq (a y)).hasFDerivAt.comp y da.hasFDerivAt).differentiableAt
  have db₂ : DifferentiableAt ℝ (fun z=>‖b z‖^2) y :=
    ((hasStrictFDerivAt_norm_sq (b y)).hasFDerivAt.comp y db.hasFDerivAt).differentiableAt
  have dv : DifferentiableAt ℝ v y := da₂.add db₂
  have ds := (envelope_smooth (n:=n)).differentiable (by simp) y
  have derivative := (((ds.hasFDerivAt.mul ds.hasFDerivAt).mul dv.hasFDerivAt).const_mul
    (m.weight*(1/2:ℝ))).fderiv
  have eq : (fun z=>packetCutMass A ρ (p,z)) =
      fun z=>(m.weight*(1/2:ℝ))*((envelope * envelope * v : Model → ℝ) z) := by
    funext z
    dsimp only [packetCutMass,m,c,a,b,v,Pi.mul_apply]
    ring
  rw [eq,derivative]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply,
    Pi.mul_apply, envelope_derivative, v, fderiv_fun_add da₂ db₂,squared_norm_velocity a y u da,
    squared_norm_velocity b y u db, envelopeRow,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem positionMassDensity_offset (A : GrowingPrimaryMenu J P n) (p : P) (y u : Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let a := c false 0
    let b := c true 0
    fderiv ℝ (fun w=>positionMassDensity A (p,w)) y u =
      m.weight*envelope y^2*
        (inner ℝ (a y) (envelopeRow a y u) + inner ℝ (b y) (envelopeRow b y u)) := by
  exact packetCutMass_offset A 0 p y u

/-- Scalar reader for the two extra tensor terms. The derivative is in
the offset variable alone, before translating the spatial centers. -/
def positionMassRead (A : GrowingPrimaryMenu J P n) (u : Option Model) : P×Model → ℝ :=
  match u with
  | none => positionMassDensity A
  | some w => fun q => fderiv ℝ (positionMassDensity A) q (0,w)

theorem positionMassRead_price (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1) (i : Fin n) (u : Option Model) (N : ℕ) :
    ContDiff ℝ ∞ (positionMassRead A u) ∧ ∃ C>0,∀ p∈A.parameters,∀ y:Model,∀ k≤N,
      ‖iteratedFDeriv ℝ k (positionMassRead A u) (p,y)‖≤C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  cases u with
  | none => exact positionMassDensity_price A plateau i N
  | some w =>
    obtain ⟨smooth,C,pos,bound⟩ := positionMassDensity_price A plateau i (N+1)
    let v : P×Model := (0,w)
    let U := fderiv ℝ (positionMassDensity A)
    have reg : ContDiff ℝ ∞ U := smooth.fderiv_right (by simp)
    have good : ContDiff ℝ ∞ (positionMassRead A (some w)) := reg.clm_apply contDiff_const
    refine ⟨good,(1+‖v‖)*C,mul_pos (by positivity) pos,?_⟩
    intro p hp y k hk
    have atPoint : ContDiffAt ℝ k U (p,y) := reg.contDiffAt.of_le (by simp)
    have read := norm_iteratedFDeriv_clm_apply_const (c:=v) atPoint le_rfl
    have next := bound p hp y (k+1) (by omega)
    change ‖iteratedFDeriv ℝ k (fun q=>U q v) (p,y)‖≤_
    calc
      _ ≤ ‖v‖*‖iteratedFDeriv ℝ k U (p,y)‖ := read
      _ = ‖v‖*‖iteratedFDeriv ℝ (k+1) (positionMassDensity A) (p,y)‖ := by
        rw [show U=fderiv ℝ (positionMassDensity A) from rfl,norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v‖*(C*Real.exp (-(A.dampingFloor/2)*‖y‖^2)) :=
        mul_le_mul_of_nonneg_left next (norm_nonneg _)
      _ ≤ _ := by nlinarith only [mul_pos pos (Real.exp_pos (-(A.dampingFloor/2)*‖y‖^2))]

theorem positionMassRead_some (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1) (i : Fin n) (p : P) (y u : Model) :
    positionMassRead A (some u) (p,y) =
      let m := A.mark p
      let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
      m.weight * envelope y^2 * (inner ℝ (c false 0 y) (envelopeRow (c false 0) y u) +
        inner ℝ (c true 0 y) (envelopeRow (c true 0) y u)) := by
  have reg := (positionMassDensity_price A plateau i 0).1
  let J₀ := ContinuousLinearMap.inr ℝ P Model
  have affine : (fun z:Model=>(p,z)) = fun z=>(p,0)+J₀ z := by funext z; simp [J₀]
  have dh : HasFDerivAt (fun z:Model=>(p,z)) J₀ y := by
    rw [affine]
    simpa only [zero_add] using J₀.hasFDerivAt.const_add (p,0)
  have h := ((reg.differentiable (by simp) (p,y)).hasFDerivAt.comp y dh).fderiv
  change fderiv ℝ (fun z=>positionMassDensity A (p,z)) y =
    (fderiv ℝ (positionMassDensity A) (p,y)).comp J₀ at h
  exact (congrArg (fun l:Model→L[ℝ]ℝ=>l u) h).symm.trans (positionMassDensity_offset A p y u)


/-- Read a weighted material mark at zero inverse cutoff radius in the
original compact chart. The two additional slots are the scalar read
and its offset derivative on that same material, direction and profile. -/
theorem positionMassRead_masked_slot (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y:Model,‖y‖<1 → A.cutoff y=1) (i:Fin n)
    (p:P) (y:Model) (α:ℝ) (dα:Model→L[ℝ]ℝ) (u v:Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let d := m.width
    m.weight * spatialAmplitudeKernel m.frequency (c false 0) (c true 0) d y α dα u v =
      α^2 * A.fullSlot u v (p,y) + d^3 * ((1/2:ℝ)*α*
        (dα u * positionMassRead A (some v) (p,y) + dα v * positionMassRead A (some u) (p,y))) +
      d^4 * (dα u*dα v*positionMassRead A none (p,y)) := by
  intro m c d
  rw [positionMassRead_some A plateau i p y v,positionMassRead_some A plateau i p y u]
  change m.weight * spatialAmplitudeKernel m.frequency (c false 0) (c true 0) d y α dα u v =
     α^2*(m.weight*kernel m.frequency (c false 0) (c true 0) d y u v) + _ + _
  simp only [spatialAmplitudeKernel,positionMassRead,positionMassDensity,
    real_inner_self_eq_norm_sq,m,c,d]
  ring

section Integrated

open MeasureTheory Metric
open scoped ENNReal NNReal
variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω}

def sampledPositionMoment (μ : Measure ↥Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (direction : Option Model) (widthDegree centerDegree : ℕ) (x : Model) : ℝ :=
  let field := materialWidthCoefficient widthDegree (positionMassRead A direction)
  let angular := angularIntegral μ ((↑):Kθ→Ω) field
  ∫ y:Model,signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) centerDegree angular (x,y)

theorem sampledPositionMoment_rows (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (test : Fin n) (direction : Option Model) (j r₀ : ℕ) (O : Set Model)
    (openO : IsOpen O) (admitted : ∀ θ:Kθ,∀ x∈O,(θ.val,((0:ℝ),x))∈A.parameters) (N : ℕ) :
    Nonempty (MaterialIntegralRows N ⟨1,one_pos⟩ O (volume:Measure Model)
      (fun y x:Model => signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r₀
        (angularIntegral μ ((↑):Kθ→Ω) (materialWidthCoefficient j (positionMassRead A direction))) (x,y))) := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compactAngle
  let U := positionMassRead A direction
  let V := materialWidthCoefficient j U
  let H₁ := angularIntegral μ ((↑):Kθ→Ω) V
  have su : ContDiff ℝ ∞ U := (positionMassRead_price A plateau test direction 0).1
  have sv : ContDiff ℝ ∞ V := materialWidthCoefficient_smooth j U su
  have sh : ContDiff ℝ ∞ H₁ := angularIntegral_smooth μ ((↑):Kθ→Ω) continuous_subtype_val V sv
  let source := fun y x:Model => signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r₀ H₁ (x,y)
  obtain ⟨C,hC,pay⟩ := (positionMassRead_price A plateau test direction (N+r₀+j)).2
  let B := ‖widthCoefficientMap (P:=Ω) (n:=n) (B:=ℝ) j‖*C
  let price := B*μ.real univ
  have nn : 0≤price := mul_nonneg (mul_nonneg (norm_nonneg (widthCoefficientMap (P:=Ω) (n:=n) (B:=ℝ) j)) hC.le) measureReal_nonneg
  refine ⟨signedSpatialMoment_rows (ContinuousLinearMap.id ℝ ℝ) N r₀ H₁ sh
    openO (half_pos A.positive) nn ?_ ⟨1,one_pos⟩ le_rfl source (fun _ _ _ => rfl)⟩
  intro x hx y k hk
  have each (θ:Kθ) : ‖iteratedFDeriv ℝ k V ((θ.val,x),y)‖ ≤ B * Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
    apply (materialWidthCoefficient_price j k U su _).trans
    have bound := pay (θ.val,((0:ℝ),x)) (admitted θ x hx) y (k+j) (by omega)
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg (widthCoefficientMap (P:=Ω) (n:=n) (B:=ℝ) j))).trans_eq (mul_assoc _ _ _).symm
  have bound := angularIntegral_jet_price μ ((↑):Kθ→Ω) continuous_subtype_val V sv (x,y) k (ae_of_all _ each)
  simpa only [price,mul_right_comm] using bound

/-- All signed center moments of the physical mass and mixed position terms
are smooth after integration in the original angular law and spatial volume.
The outer material domain can include the entire closed observation collar. -/
theorem sampledPositionMoment_regular (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (test : Fin n) (direction : Option Model) (j r₀ : ℕ) (O : Set Model)
    (openO : IsOpen O) (admitted : ∀ θ:Kθ,∀ x∈O,(θ.val,((0:ℝ),x))∈A.parameters) :
    ContDiffOn ℝ ∞ (sampledPositionMoment μ A direction j r₀) O := by
  exact materialIntegral_smooth openO (sampledPositionMoment_rows μ compactAngle A plateau test direction
    j r₀ O openO admitted)

end Integrated

end ScalarPacketMass

#print axioms sampledPositionMoment_regular
#print axioms positionMassRead_masked_slot
#print axioms positionMassDensity_price
#print axioms positionMassDensity_offset
#print axioms materialAmplitudePrimary_gaussian
#print axioms spatialAmplitudeKernel_remainder

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
