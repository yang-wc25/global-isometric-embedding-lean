import CriticalEmbedding.Endpoint.SpatialMaterialRows
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import CriticalEmbedding.SignedPencils.P04.LocalPositivePhysicalPhase

/-!
# The two Riesz polarizations of a native Gaussian primary

At a native marked point the complex ground coefficient has two real right
kernel components. Both are lifted through the same physical shape and
frame. Their squared norms add in the Hermitian tensor. The offset measure
is native volume and the exponent is the imaginary part of the selected
Hessian. Its mass may vary with the angular mark.

The scalar column used by the real moment solver has an equivalent real
representative. Only that column uses the representative. The two physical
positions below retain their original, possibly independent, quadratures.
-/

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal InnerProductSpace
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder

section Normal

variable {n k : ℕ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  («D» : NormalMeanChart S k F e σ)

namespace NormalMeanChart

/-- Lift one component of the original ground coefficient. The supplied
frame already contains the physical strength. -/
def groundVector (z : X) (ξ b : StrongDual ℝ X) : V :=
  «D».frame z ((InnerProductSpace.toDual ℝ (E k)).symm
    (metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ b)))

theorem groundVector_recovered {z : X} (hz : z ∈ «D».domain) (ξ b : StrongDual ℝ X)
    (null : b ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker) :
    (metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ b)).comp («D».row z) =
      mixedStressCovector «D».stress ξ b :=
  metricRowCoefficient_comp («D».metric z) («D».positive z hz) («D».row z) («D».onto z hz) _
    ((mem_normedMixedStressPencil_ker_iff _ _ _ _).mp null)

theorem groundVector_normal {z : X} (hz : z ∈ «D».domain) (ξ b : StrongDual ℝ X) :
    «D».groundVector z ξ b ∈ (LinearMap.range (fderiv ℝ (F ∘ (e.symm : X → M)) z).toLinearMap)ᗮ :=
  «D».normal z hz _

theorem groundVector_smul (z : X) (ξ b : StrongDual ℝ X) (t : ℝ) :
    «D».groundVector z ξ (t • b) = t • «D».groundVector z ξ b := by
  have eq : mixedStressCovector «D».stress ξ (t • b) = t • mixedStressCovector «D».stress ξ b := by
    ext q
    simp [mixedStressCovector_apply]
  simp only [groundVector,eq,metricRowCoefficient,
    ContinuousLinearMap.smul_comp,map_smul]

def groundEnergy (z : X) (ξ bR bI : StrongDual ℝ X) : ℝ :=
  ‖«D».groundVector z ξ bR‖^2 + ‖«D».groundVector z ξ bI‖^2

/-- A real mark can encode a nonnegative column length without assuming
collinearity of the two vectors. The nonzero branch scales a true right
kernel vector. The zero branch is needed on a degenerate fiber. -/
def columnPolarization (z : X) (ξ bR bI : StrongDual ℝ X) : StrongDual ℝ X :=
  if «D».groundVector z ξ bR = 0 then bI
  else (Real.sqrt («D».groundEnergy z ξ bR bI) / ‖«D».groundVector z ξ bR‖) • bR

theorem columnPolarization_null (z : X) (ξ bR bI : StrongDual ℝ X)
    (re : bR ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker)
    (im : bI ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker) :
    «D».columnPolarization z ξ bR bI ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker := by
  unfold columnPolarization
  split_ifs
  · exact im
  · exact Submodule.smul_mem _ _ re

theorem columnPolarization_energy (z : X) (ξ bR bI : StrongDual ℝ X) :
    ‖«D».groundVector z ξ («D».columnPolarization z ξ bR bI)‖^2 = «D».groundEnergy z ξ bR bI := by
  unfold columnPolarization
  split_ifs with zero
  · simp [groundEnergy,zero]
  · have pos := norm_pos_iff.mpr zero
    have ge : 0 ≤ «D».groundEnergy z ξ bR bI := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [«D».groundVector_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) pos.le),
      div_mul_cancel₀ _ pos.ne',Real.sq_sqrt ge]

def complexColumnMark (z : X) (ξ bR bI : StrongDual ℝ X) (mass : ℝ) : MeanAngularMark n :=
  ⟨ξ,«D».columnPolarization z ξ bR bI,mass⟩

end NormalMeanChart
end Normal

section Normal
variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  («D» : NormalMeanChart S k F e σ)

namespace NormalMeanChart

theorem complexColumnMark_value (z : X) (ξ bR bI : StrongDual ℝ X) (mass : ℝ) :
    «D».primaryIntegrand z («D».complexColumnMark z ξ bR bI mass) =
      (mass * (1/2:ℝ) * «D».groundEnergy z ξ bR bI) • mixedStressCovector «D».stress ξ ξ := by
  change (mass * (1/2:ℝ) * ‖«D».groundVector z ξ («D».columnPolarization z ξ bR bI)‖^2) •
    mixedStressCovector «D».stress ξ ξ = _
  rw [«D».columnPolarization_energy]

theorem complexColumnMark_slot (z : X) (ξ bR bI : StrongDual ℝ X) (mass : ℝ) (u v : X) :
    «D».primaryIntegrand z («D».complexColumnMark z ξ bR bI mass)
        («D».stress.symm (symmetricSquareProduct X u v)) =
      mass * (1/2:ℝ) * «D».groundEnergy z ξ bR bI * (ξ u*ξ v) := by
  rw [«D».primaryIntegrand_slot]
  change mass * (1/2:ℝ) * ‖«D».groundVector z ξ («D».columnPolarization z ξ bR bI)‖^2 * (ξ u*ξ v) = _
  rw [«D».columnPolarization_energy]

end NormalMeanChart
end Normal

section Native

variable {n k r : ℕ} {M S P K T κ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [Fintype κ] [DecidableEq κ]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Raw" => T × ((S →L[ℝ] E k) × (X →L[ℝ] S →L[ℝ] E k))
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  («D» : NormalMeanChart S k F e σ)

/-- Use the original material basis in both arguments of the actual
complex Hessian. Its imaginary part is the Gaussian damping in the
originating chart. -/
def markHessianForm (H : Matrix (Fin n) (Fin n) ℂ) (coord : X ≃L[ℝ] (Fin n → ℝ))
    (part : ℂ →L[ℝ] ℝ) : Form :=
  ((ContinuousLinearMap.compL ℝ X ℂ ℝ) part).comp
    (((ContinuousLinearMap.compL ℝ X (Fin n → ℝ) ℂ).flip coord.toContinuousLinearMap).comp
      ((materialPhaseBilinear H).comp coord.toContinuousLinearMap))

theorem markHessianForm_apply (H : Matrix (Fin n) (Fin n) ℂ) (coord : X ≃L[ℝ] (Fin n → ℝ))
    (part : ℂ →L[ℝ] ℝ) (y u : X) :
    markHessianForm H coord part y u = part (materialPhaseBilinear H (coord y) (coord u)) := rfl

theorem markHessianForm_definite (H : Matrix (Fin n) (Fin n) ℂ) (coord : X ≃L[ℝ] (Fin n → ℝ))
    (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef) :
    ∀ y : X, y ≠ 0 → 0 < markHessianForm H coord Complex.imCLM y y := by
  intro y hy
  have nonzero : coord y ≠ 0 := fun h ↦ hy (coord.injective (h.trans (map_zero coord).symm))
  have h := (materialScalarPhase_jet_and_decay 0 H hs hp).2.2.2.1 (coord y) nonzero
  change 0 < (materialPhaseBilinear H (coord y) (coord y)).im
  simp only [materialScalarPhase,quadraticPhase_im] at h
  linarith

/-- A full Haar fiber is read before cubature. Both right components,
their coefficient recovery and the positive quadratic form are evaluated
at the continued center plus the *same* scaled angular parameter. -/
theorem native_marked_ground {z : X} (hz : z ∈ «D».domain) (basis : Module.Basis (Fin n) ℝ X)
    (coord : X ≃L[ℝ] (Fin n → ℝ)) {C₀ : S →L[ℝ] E k} {dC₀ : X →L[ℝ] S →L[ℝ] E k}
    (s : NativeCubicCenter r «D».stress («D».metric z) basis C₀ dC₀ P K κ)
    (c : NativeMarkedCell r T P X S (E k) (Fin n)) (p : T) (dC : X →L[ℝ] S →L[ℝ] E k)
    (μ : Measure (NativeMarkSource r c.d)) (body : Set (NativeMarkSource r c.d))
    (works : c.works «D».stress («D».metric z) basis s μ body (p,(«D».row z,dC)))
    (a : ℝ) (positive : 0 < a) (bounded : a ≤ c.scale) (θ : body) :
    let v : Raw := (p,(«D».row z,dC))
    let u := (v,c.sectionPoint v + a • θ.val)
    let ξ := s.chart (1,c.angle u)
    let b := c.right u
    let Q := markHessianForm (c.hessian u) coord Complex.imCLM
    u ∈ c.guard ∧
      (∀ j : Fin 2, b j ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker ∧
        (metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ (b j))).comp
          («D».row z) = mixedStressCovector «D».stress ξ (b j) ∧
        «D».groundVector z ξ (b j) ∈ (LinearMap.range (fderiv ℝ (F ∘ (e.symm : X → M)) z).toLinearMap)ᗮ) ∧
      (∀ y : X, y ≠ 0 → 0 < Q y y) ∧ 0 < nativeGaussianMass Q := by
  dsimp only
  let v : Raw := (p,(«D».row z,dC))
  let u := (v,c.sectionPoint v + a • θ.val)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,samples,_,fiber⟩ := works
  have hu : u ∈ c.guard := (fiber a positive bounded).1 θ.property
  obtain ⟨right,_,symm,_,pd,_,_,_⟩ := (samples u hu).1
  have floor := markHessianForm_definite (c.hessian u) coord symm pd
  refine ⟨hu,fun j ↦ ?_,floor,nativeGaussianMass_pos _ floor⟩
  have hj : c.right u j ∈ (normedMixedStressPencil «D».stress («D».row z) (s.chart (1,c.angle u))).ker :=
    (mem_normedMixedStressPencil_ker_iff _ _ _ _).mpr
      ((mem_mixedStressPencil_ker_iff _ _ _ _).mp (right j))
  exact ⟨hj,«D».groundVector_recovered hz _ _ hj,«D».groundVector_normal hz _ _⟩

end Native

section Native
variable {n k r : ℕ} {M : Type*} {S : Type} {P K T κ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [Fintype κ] [DecidableEq κ]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Raw" => T × ((S →L[ℝ] E k) × (X →L[ℝ] S →L[ℝ] E k))
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  («D» : NormalMeanChart S k F e σ)

/-- Integrate the two physical native quadratures in this order: first
the same Gaussian over its full native offset, then the original signed
angular law. The weight and chart Jacobian occur exactly once. -/
theorem native_marked_signed_column {z : X} (basis : Module.Basis (Fin n) ℝ X)
    (coord : X ≃L[ℝ] (Fin n → ℝ)) {C₀ : S →L[ℝ] E k} {dC₀ : X →L[ℝ] S →L[ℝ] E k}
    (s : NativeCubicCenter r «D».stress («D».metric z) basis C₀ dC₀ P K κ)
    (c : NativeMarkedCell r T P X S (E k) (Fin n)) (p : T) (dC : X →L[ℝ] S →L[ℝ] E k)
    (μ : Measure (NativeMarkSource r c.d)) (body : Set (NativeMarkSource r c.d))
    (compact : IsCompact body) (weight : body → ℝ≥0) (a J signed : ℝ)
    (packetWeight : body → ℝ) (u v : X) :
    let raw : Raw := (p,(«D».row z,dC))
    let pt := fun θ : body ↦ (raw,c.sectionPoint raw+a • θ.val)
    let ξ := fun θ ↦ s.chart (1,c.angle (pt θ))
    let b := fun θ ↦ c.right (pt θ)
    let Q := fun θ ↦ markHessianForm (c.hessian (pt θ)) coord Complex.imCLM
    let R := fun θ ↦ markHessianForm (c.hessian (pt θ)) coord Complex.reCLM
    let r₀ := fun θ ↦ «D».groundVector z (ξ θ) (b θ 0)
    let i₀ := fun θ ↦ «D».groundVector z (ξ θ) (b θ 1)
    let ν := (compactMaterialHaar body μ).withDensity (fun θ ↦ (weight θ : ENNReal))
    let mark := fun θ ↦ «D».complexColumnMark z (ξ θ) (b θ 0) (b θ 1) (J*nativeGaussianMass (Q θ)*packetWeight θ)
    (∫ θ, signed*J*(∫ y : X, packetWeight θ * kernel (ξ θ)
      (fun t ↦ chirpedPiece false (Q θ) (R θ) (r₀ θ) (i₀ θ) t)
      (fun t ↦ chirpedPiece true (Q θ) (R θ) (r₀ θ) (i₀ θ) t) 0 y u v) ∂ν) =
      ∫ θ, signed*«D».primaryIntegrand z (mark θ) («D».stress.symm (symmetricSquareProduct X u v)) ∂ν := by
  intro raw pt ξ b Q R r₀ i₀ ν mark
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  let E₀ := «D».groundEnergy z (ξ θ) (b θ 0) (b θ 1)
  let C := packetWeight θ*(1/2:ℝ)*E₀*ξ θ u*ξ θ v
  have eq (y : X) : packetWeight θ * kernel (ξ θ)
      (fun t ↦ chirpedPiece false (Q θ) (R θ) (r₀ θ) (i₀ θ) t)
      (fun t ↦ chirpedPiece true (Q θ) (R θ) (r₀ θ) (i₀ θ) t) 0 y u v =
        C*Real.exp (-(Q θ y y)) := by
    rw [chirped_zero_width (ξ θ) (Q θ) (R θ) (fun _ ↦ r₀ θ) (fun _ ↦ i₀ θ)]
    dsimp only [C,E₀,NormalMeanChart.groundEnergy,r₀,i₀]
    ring
  simp_rw [eq]
  rw [integral_const_mul,«D».complexColumnMark_slot]
  change signed*J*(C*nativeGaussianMass (Q θ)) =
      signed*((J*nativeGaussianMass (Q θ)*packetWeight θ)*(1/2:ℝ)*E₀*(ξ θ u*ξ θ v))
  dsimp only [C]
  ring


end Native

section GroundPolynomial

variable {n N : ℕ} {Ω : Type*}
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

/-- Insert a constant ground coefficient and keep the entire finite
positive-grade polynomial. Grades are indexed here by their predecessor.
This places the two genuine ambient vectors independently. -/
def withGaussianGround (T : CenteredGaussianMenu Ω n)
    (re im : Ω → ℝ × X → V) (sre : ∀ θ, ContDiff ℝ ∞ (re θ))
    (sim : ∀ θ, ContDiff ℝ ∞ (im θ)) : CenteredGaussianMenu Ω n where
  size := T.size+1
  coordinate := T.coordinate
  grade := Fin.cases 0 (fun j ↦ T.grade j+1)
  multi := Fin.cases (fun _ ↦ 0) T.multi
  cutoff := T.cutoff
  regularCutoff := T.regularCutoff
  compactCutoff := T.compactCutoff
  plateau := T.plateau
  data θ p :=
    { width := (T.data θ p).width
      weight := (T.data θ p).weight
      frequency := (T.data θ p).frequency
      damping := (T.data θ p).damping
      chirp := (T.data θ p).chirp
      realCoeff := Fin.cases (re θ p) (T.data θ p).realCoeff
      imagCoeff := Fin.cases (im θ p) (T.data θ p).imagCoeff }
  smooth θ :=
    ⟨(T.smooth θ).width,(T.smooth θ).weight,(T.smooth θ).frequency,(T.smooth θ).damping,
      (T.smooth θ).chirp,Fin.cases (sre θ) (T.smooth θ).realCoeff,Fin.cases (sim θ) (T.smooth θ).imagCoeff⟩

/-- At positive width the successor terms of the original moment table
remain present. The factor of width comes only from the actual grade
shift. This identity includes all spatial polynomial powers. -/
theorem withGaussianGround_polynomial (T : CenteredGaussianMenu Ω n)
    (re im : Ω → ℝ × X → V) (sre : ∀ θ, ContDiff ℝ ∞ (re θ))
    (sim : ∀ θ, ContDiff ℝ ∞ (im θ)) (θ : Ω) (p : ℝ × X) (y : X) (imag : Bool) :
    let G := withGaussianGround T re im sre sim
    let m := G.mark θ p
    let t := T.mark θ p
    m.polynomial G.coordinate G.grade G.multi (if imag then m.imagCoeff else m.realCoeff) y =
      (if imag then im θ p else re θ p) +
      p.1 • t.polynomial T.coordinate T.grade T.multi (if imag then t.imagCoeff else t.realCoeff) y := by
  cases imag <;>
    simp only [withGaussianGround,CenteredGaussianMenu.mark,PolynomialMark.polynomial,
      Bool.false_eq_true,if_false,if_true,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
      pow_zero,Finset.prod_const_one,one_mul,one_smul,Finset.smul_sum,pow_succ,smul_smul] <;>
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> congr 1 <;> ring

/-- Read a full finite coefficient table at zero width. Positive Taylor
grades vanish. No assumption about a limiting tensor is needed. -/
theorem polynomialGround_zero_slot (G : CenteredGaussianMenu Ω n) (θ : Ω) (x y u v : X)
    (r b : V)
    (first : ∀ j : Bool, (G.mark θ (0,x)).polynomial G.coordinate G.grade G.multi
       (if j then (G.mark θ (0,x)).imagCoeff else (G.mark θ (0,x)).realCoeff) =
        fun _ ↦ (if j then b else r)) :
    let m := G.mark θ (0,x)
    m.cutSlot G.cutoff G.coordinate G.grade G.multi 0 y u v =
      m.weight*((1/2:ℝ)*Real.exp (-m.damping y y)*(‖r‖^2+‖b‖^2)*m.frequency u*m.frequency v) := by
  let m := G.mark θ (0,x)
  have rr := first false
  have ii := first true
  simp only [Bool.false_eq_true,if_false,if_true] at rr ii
  have amplitude (j : Bool) : G.amplitude θ (0,x) j = fun t ↦
      chirpedPiece j m.damping m.chirp (r) (b) t := by
    funext t
    have ea : relativeFactor (fun w ↦ m.damping w w) t = Real.exp ((‖t‖^2-m.damping t t)/2) := by
      unfold relativeFactor
      congr 1
      ring
    change relativeFactor _ t • m.chirped G.coordinate G.grade G.multi j t = _
    rw [ea]
    simp only [PolynomialMark.chirped,m,rr,ii,chirpedPiece]
  change m.weight*kernel m.frequency
    (m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true false 0)
    (m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true true 0) 0 y u v = _
  rw [G.zero_cut_amplitude,G.zero_cut_amplitude,amplitude,amplitude]
  exact congrArg (fun w : ℝ ↦ m.weight*w) (chirped_zero_width m.frequency m.damping m.chirp
    (fun _ ↦ r) (fun _ ↦ b) y u v)

theorem withGaussianGround_zero_slot (T : CenteredGaussianMenu Ω n)
    (re im : Ω → ℝ × X → V) (sre : ∀ θ, ContDiff ℝ ∞ (re θ))
    (sim : ∀ θ, ContDiff ℝ ∞ (im θ)) (θ : Ω) (x y u v : X) :
    let G := withGaussianGround T re im sre sim
    let m := G.mark θ (0,x)
    m.cutSlot G.cutoff G.coordinate G.grade G.multi 0 y u v =
      m.weight*((1/2:ℝ)*Real.exp (-m.damping y y)*
        (‖re θ (0,x)‖^2+‖im θ (0,x)‖^2)*m.frequency u*m.frequency v) := by
  let G := withGaussianGround T re im sre sim
  let m := G.mark θ (0,x)
  have first (j : Bool) : m.polynomial G.coordinate G.grade G.multi (if j then m.imagCoeff else m.realCoeff) =
      fun _ ↦ (if j then im θ (0,x) else re θ (0,x)) := by
    funext t
    simpa [G,m] using withGaussianGround_polynomial T re im sre sim θ (0,x) t j
  exact polynomialGround_zero_slot G θ x y u v _ _ first

end GroundPolynomial

section Menu

variable {n k : ℕ} {M : Type*} {S : Type} {Ω : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
local notation "Cov" => StrongDual ℝ S
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  («D» : NormalMeanChart S k F e σ)

theorem nativeGaussianMass_continuous (Q : Ω → Form) (cont : Continuous Q)
    (pd : ∀ θ (y : X), y ≠ 0 → 0 < Q θ y y) :
    Continuous (fun θ ↦ nativeGaussianMass (Q θ)) := by
  let L := (univ : Set Ω) ×ˢ sphere (0:X) 1
  have hc : IsCompact L := isCompact_univ.prod (isCompact_sphere _ _)
  have read : Continuous (fun p : Ω × X ↦ Q p.1 p.2 p.2) := by fun_prop
  obtain ⟨c,hc',bound⟩ := hc.exists_forall_le' read.continuousOn (a := 0) (by
    intro p hp
    apply pd
    intro h
    have h1 := hp.2
    simpa [h] using h1)
  have lower (θ : Ω) (y : X) : c*‖y‖^2 ≤ Q θ y y := by
    by_cases hy : y = 0
    · simp [hy]
    let u := ‖y‖⁻¹ • y
    have pos := norm_pos_iff.mpr hy
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),pos.ne']
    have val := bound (θ,u) ⟨mem_univ _,by simpa [Metric.mem_sphere,dist_zero_right] using hu⟩
    have scale : ‖y‖ • u = y := by simp [u,smul_smul,pos.ne']
    calc
      c*‖y‖^2 ≤ Q θ u u*‖y‖^2 := mul_le_mul_of_nonneg_right val (sq_nonneg _)
      _ = Q θ (‖y‖ • u) (‖y‖ • u) := by simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
      _ = Q θ y y := by rw [scale]
  apply continuous_iff_continuousAt.mpr
  intro θ
  apply continuousAt_of_dominated (bound := fun y : X ↦ Real.exp (-c*‖y‖^2))
  · exact Filter.Eventually.of_forall fun q ↦ (show Continuous (fun y : X ↦ Real.exp (-Q q y y)) by fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun q ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [lower q y])
  · exact integrable_floor_gaussian n hc'
  · exact ae_of_all _ fun y ↦ (show Continuous (fun q ↦ Real.exp (-Q q y y)) by fun_prop).continuousAt

/-- Build the angular menu from the original two true Riesz inputs and
the original (possibly weighted, nonprobability) angular measures.
Compactness and continuous coefficients prove integrability of the
whole unprojected column. No continuity of the branch used to encode
its scalar norm is required. -/
def nativeComplexMenu (z : X) (hz : z ∈ «D».domain) {N d : ℕ} (hN : 0 < N)
    (coords : («D».row z).ker ≃L[ℝ] E d) (law : Fin N → Measure Ω)
    (finite : ∀ j, IsFiniteMeasure (law j)) (J : ℝ)
    (ξ r b : Fin N → Ω → StrongDual ℝ X) (Q : Fin N → Ω → Form) (w : Fin N → Ω → ℝ)
    (cξ : ∀ j, Continuous (ξ j)) (cr : ∀ j, Continuous (r j)) (cb : ∀ j, Continuous (b j))
    (cq : ∀ j, Continuous (Q j)) (cw : ∀ j, Continuous (w j))
    (pd : ∀ j θ (y : X), y ≠ 0 → 0 < Q j θ y y) :
    PhysicalMeanMenu «D» z hz Ω where
  count := N
  count_pos := hN
  dim := d
  coordinates := coords
  law := law
  mark j θ := «D».complexColumnMark z (ξ j θ) (r j θ) (b j θ) (J*nativeGaussianMass (Q j θ)*w j θ)
  integrable j := by
    letI := finite j
    have mixed (f g : Ω → StrongDual ℝ X) (hf : Continuous f) (hg : Continuous g) :
        Continuous (fun θ ↦ mixedStressCovector «D».stress (f θ) (g θ)) := by
      unfold mixedStressCovector
      fun_prop
    have vector (f : Ω → StrongDual ℝ X) (hf : Continuous f) :
        Continuous (fun θ ↦ «D».groundVector z (ξ j θ) (f θ)) := by
      have co := mixed (ξ j) f (cξ j) hf
      unfold NormalMeanChart.groundVector metricRowCoefficient
      fun_prop
    have en : Continuous (fun θ ↦ «D».groundEnergy z (ξ j θ) (r j θ) (b j θ)) :=
      ((vector (r j) (cr j)).norm.pow 2).add ((vector (b j) (cb j)).norm.pow 2)
    have mass := nativeGaussianMass_continuous (Q j) (cq j) (pd j)
    have total : Continuous (fun θ ↦ «D».primaryIntegrand z
        («D».complexColumnMark z (ξ j θ) (r j θ) (b j θ) (J*nativeGaussianMass (Q j θ)*w j θ))) := by
      simp_rw [«D».complexColumnMark_value]
      exact ((((continuous_const.mul mass).mul (cw j)).mul continuous_const).mul en).smul
        (mixed (ξ j) (ξ j) (cξ j) (cξ j))
    exact total.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

end Menu

section Mother

variable {n k : ℕ} {M «ι» P I : Type*} {S : Type}
  [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ} (G : SpatialGaussianFamily A I)

/-- There is exactly one constant monomial at grade zero. Its two
coefficients go through unchanged at width zero, independently of the
degrees, cardinality and amplitudes of the remaining terms. -/
theorem singleGroundCoefficient (T : CenteredGaussianMenu Kθ n) (h : Fin T.size)
    (grade : T.grade h = 0) (others : ∀ j, j ≠ h → 0 < T.grade j)
    (multi : ∀ j, T.multi h j = 0) (θ : Kθ) (x : X) (c : Fin T.size → V) :
    (T.mark θ (0,x)).polynomial T.coordinate T.grade T.multi c = fun _ ↦ c h := by
  funext y
  unfold PolynomialMark.polynomial
  rw [Finset.sum_eq_single h]
  · simp [grade,multi]
  · intro j _ hj
    have pos := others j hj
    change ((0:ℝ)^T.grade j * _) • c j = 0
    simp [zero_pow (Nat.ne_of_gt pos)]
  · simp

namespace SpatialGaussianFamily

/-- Produce the mother's tensor agreement from two actual Riesz
coefficient reads. The signed menu uses the same Hessian mass, original
packet weight and Jacobian. A nativeComplexMenu supplies the mark
identity by definition; the two slow amplitudes need no common line. -/
def energyOfNativeGround (a : I) (h : Fin (G.menu a).size)
    (grade : (G.menu a).grade h = 0) (others : ∀ j, j ≠ h → 0 < (G.menu a).grade j)
    (multi : ∀ j, (G.menu a).multi h j = 0)
    (r b : «D».domain → Kθ → StrongDual ℝ X)
    (placed : ∀ z : «D».domain, z.val ∈ (G.plan a).tube.centerWindow)
    (coeff : ∀ z : «D».domain, ∀ θ : Kθ, let m := (G.menu a).mark θ (0,z.1)
      m.realCoeff h = «D».groundVector z.1 m.frequency (r z θ) ∧
      m.imagCoeff h = «D».groundVector z.1 m.frequency (b z θ))
    (named : ∀ z : «D».domain, ∀ θ : Kθ, let m := (G.menu a).mark θ (0,z.1)
      ((A z).menu (G.labels z a).1).mark (G.labels z a).2 θ =
        «D».complexColumnMark z.1 m.frequency (r z θ) (b z θ)
          (G.jacobian a z.1*nativeGaussianMass m.damping*m.weight)) :
    GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a) := by
  have names {x : X} {z : «D».domain} {s : Fin (A z).count} {l : Fin ((A z).menu s).count}
      (eq : (G.measureData a).assign x = some ⟨z,s,l⟩) :
      ∃ hx : x ∈ «D».domain, (⟨⟨x,hx⟩,G.labels ⟨x,hx⟩ a⟩ :
        (q : «D».domain) × (t : Fin (A q).count) × Fin ((A q).menu t).count) = ⟨z,s,l⟩ := by
    change spatialMaterialName G.labels a x = _ at eq
    by_cases hx : x ∈ «D».domain
    · have atName := spatialMaterialName_center G.labels ⟨x,hx⟩ a
      exact ⟨hx,Option.some.inj (atName.symm.trans eq)⟩
    · simp [spatialMaterialName,hx] at eq
  constructor
  · intro x z s l eq
    obtain ⟨hx,_⟩ := names eq
    exact placed ⟨x,hx⟩
  · intro x z s l eq y θ
    obtain ⟨hx,read⟩ := names eq
    have zEq : (⟨x,hx⟩ : «D».domain) = z := congrArg Sigma.fst read
    subst z
    let z : «D».domain := ⟨x,hx⟩
    have pairEq : G.labels z a = ⟨s,l⟩ := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp read).2
    let T := G.menu a
    let m := T.mark θ (0,x)
    let R := «D».groundVector x m.frequency (r z θ)
    let B := «D».groundVector x m.frequency (b z θ)
    have first (j : Bool) :
        m.polynomial T.coordinate T.grade T.multi (if j then m.imagCoeff else m.realCoeff) =
          fun _ ↦ (if j then B else R) := by
      cases j
      · change m.polynomial T.coordinate T.grade T.multi m.realCoeff = fun _ ↦ R
        rw [singleGroundCoefficient T h grade others multi θ x m.realCoeff]
        exact funext (fun _ ↦ (coeff z θ).1)
      · change m.polynomial T.coordinate T.grade T.multi m.imagCoeff = fun _ ↦ B
        rw [singleGroundCoefficient T h grade others multi θ x m.imagCoeff]
        exact funext (fun _ ↦ (coeff z θ).2)
    let p := nativeGaussianProfile (G.jacobian a x) m.damping y
    let M₀ := «D».complexColumnMark x m.frequency (r z θ) (b z θ) (G.jacobian a x*nativeGaussianMass m.damping*m.weight)
    let H := p • «D».primaryIntegrand x M₀
    have normalization := nativeGaussianProfile_cancel (G.nonzeroJacobian a x hx) m.damping
      (G.positiveDamping a x hx θ) m.weight y
    change p * _ = _ at normalization
    have slots : (fun j : Fin n × Fin n ↦ m.cutSlot T.cutoff T.coordinate T.grade T.multi 0 y
        (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) = «D».nativeSlotMap H := by
      funext j
      let u := nativeSlotBasis n j.1
      let v := nativeSlotBasis n j.2
      change m.cutSlot T.cutoff T.coordinate T.grade T.multi 0 y u v =
        p*«D».primaryIntegrand x M₀ («D».stress.symm (symmetricSquareProduct X u v))
      change (T.mark θ (0,x)).cutSlot T.cutoff T.coordinate T.grade T.multi 0 y u v =
        p*«D».primaryIntegrand x («D».complexColumnMark x m.frequency (r z θ) (b z θ)
          (G.jacobian a x*nativeGaussianMass m.damping*m.weight))
          («D».stress.symm (symmetricSquareProduct X u v))
      rw [polynomialGround_zero_slot T θ x y u v R B first,«D».complexColumnMark_slot]
      change m.weight*((1/2:ℝ)*Real.exp (-m.damping y y)*(‖R‖^2+‖B‖^2)*m.frequency u*m.frequency v) =
        p*((G.jacobian a x*nativeGaussianMass m.damping*m.weight)*(1/2:ℝ)*
        (‖R‖^2+‖B‖^2)*(m.frequency u*m.frequency v))
      linear_combination (norm := ring_nf) -(1/2:ℝ)*(‖R‖^2+‖B‖^2)*(m.frequency u*m.frequency v)*normalization
    let markAt := fun u : (q : Fin (A z).count) × Fin ((A z).menu q).count ↦
      ((A z).menu u.1).mark u.2 θ
    have eqMark : ((A z).menu s).mark l θ = M₀ :=
      (congrArg markAt pairEq).symm.trans (named z θ)
    change «D».ofNativeSlots _ = p • «D».primaryIntegrand x (((A z).menu s).mark l θ)
    rw [eqMark]
    change «D».ofNativeSlots _ = H
    rw [slots,«D».ofNativeSlots_read]

end SpatialGaussianFamily
end Mother
end CriticalEmbedding.Endpoint

#print axioms CriticalEmbedding.Endpoint.SpatialGaussianFamily.law₀_finite

end
