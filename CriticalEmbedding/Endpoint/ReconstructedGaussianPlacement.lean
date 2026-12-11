import CriticalEmbedding.Endpoint.GaussianPrimaryKernel
import CriticalEmbedding.Endpoint.PrimaryCovectorCutoff
import CriticalEmbedding.Endpoint.NativeWhitenedTransport
import CriticalEmbedding.Endpoint.PrimaryCarrierJetBudget
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary

/-!
# Gaussian amplitudes of the physical primary reconstruction

The tangential Gram right inverse reads the value of the covector, and the
normal synthesis reads its first jet. Evaluating those two operations on
affine covectors gives the dephased amplitudes at the physical point
`z + d • y`, including a formula at width zero.
-/

noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 120000

open Set Filter Function Bundle Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff InnerProductSpace ComplexOrder MatrixOrder

namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport

open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch06

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "N" => E k

private theorem rotationN {l : ℕ} (ξ : X →L[ℝ] ℝ) (A B : X → E l)
    (z : X) (d : ℝ) (x : X) :
    let t := phase ξ z x / d^2
    let P := positionAmplitude A z d x
    let Q := positionAmplitude B z d x
    realPosition ξ A B z d x = Real.cos t • P - Real.sin t • Q ∧
      imagPosition ξ A B z d x = Real.sin t • P + Real.cos t • Q := by
  intro t P Q
  constructor
  · ext i
    change (Complex.exp ((t : ℂ)*Complex.I)*((P i : ℂ)+Complex.I*(Q i : ℂ))).re =
      Real.cos t * P i - Real.sin t * Q i
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · ext i
    change (Complex.exp ((t : ℂ)*Complex.I)*((P i : ℂ)+Complex.I*(Q i : ℂ))).im =
      Real.sin t * P i + Real.cos t * Q i
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

private theorem positionsSmoothN {l : ℕ} (ξ : X →L[ℝ] ℝ) (A B : X → E l)
    (z : X) (d : ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (realPosition ξ A B z d) ∧ ContDiff ℝ ∞ (imagPosition ξ A B z d) := by
  let t := fun x => phase ξ z x / d^2
  have ht : ContDiff ℝ ∞ t :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have amp (F : X → E l) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (positionAmplitude F z d) :=
    (((envelope_smooth.smul hF).comp ((contDiff_id.sub contDiff_const).const_smul d⁻¹))).const_smul _
  have c := Real.contDiff_cos.comp ht
  have s := Real.contDiff_sin.comp ht
  constructor
  · rw [funext fun x => (rotationN ξ A B z d x).1]
    exact (c.smul (amp A hA)).sub (s.smul (amp B hB))
  · rw [funext fun x => (rotationN ξ A B z d x).2]
    exact (s.smul (amp A hA)).add (c.smul (amp B hB))

/-- At a fixed material point the actual reconstruction is real linear
in the value and the derivative of its covector argument. -/
private theorem reconstruct_jet_lin (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (x : X) (F A B : X → X) (a b : ℝ)
    (hv : F x = a • A x + b • B x)
    (hj : fderiv ℝ F x = a • fderiv ℝ A x + b • fderiv ℝ B x) :
    reconstructedPosition j μ G F frame strength x =
      a • reconstructedPosition j μ G A frame strength x +
      b • reconstructedPosition j μ G B frame strength x := by
  let «D» := fderiv ℝ G x
  let H := fderiv ℝ (fderiv ℝ G) x
  let lc (C : X → X) (u v : X) :=
    inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u -
      2 * inner ℝ ((«D».adjoint.comp «D»).inverse («D».adjoint (H u v))) (C x)
  have forms : packetLeviCivitaForm G F x =
      a • packetLeviCivitaForm G A x + b • packetLeviCivitaForm G B x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change lc F u v = a * lc A u v + b * lc B u v
    dsimp only [lc]
    rw [hj,hv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have stress : homogeneousStress j G F x =
      a • homogeneousStress j G A x + b • homogeneousStress j G B x := by
    simp only [homogeneousStress,forms,map_add,map_smul]
    module
  let L := freeGramRightInverse (fderiv ℝ G x)
  let T := normalSynthesisMap j μ G frame strength x
  change L (μ • F x) + T (homogeneousStress j G F x) =
    a • (L (μ • A x) + T (homogeneousStress j G A x)) +
    b • (L (μ • B x) + T (homogeneousStress j G B x))
  rw [hv,stress]
  simp only [map_add,map_smul]
  module

private theorem affD (x v : X) (L : X →L[ℝ] X) :
    fderiv ℝ (fun u : X => v + L (u-x)) x = L := by
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
    ((L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add v).fderiv

/-- The two dephased ambient amplitudes of the reconstructed packet. At each
offset the affine covectors carry the true value and the unrotated first jet
required by the tangential and normal reconstructions. -/
def primaryReconstructedAmplitudes (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (ξ : X →L[ℝ] ℝ) (A B : X → X) (z : X) (d : ℝ) (y : X) : Y × Y :=
  let x := z + d • y
  let JR := d • (fderiv ℝ A y - (innerSL ℝ y).smulRight (A y)) - ξ.smulRight (B y)
  let JI := d • (fderiv ℝ B y - (innerSL ℝ y).smulRight (B y)) + ξ.smulRight (A y)
  let ar := fun u : X => d^2 • A y + JR (u-x)
  let ai := fun u : X => d^2 • B y + JI (u-x)
  (reconstructedPosition j μ G ar frame strength x,
   reconstructedPosition j μ G ai frame strength x)

/-- Both Gaussian quadratures, using the original real phase and wavelength
`d²`, are precisely the physical reconstructions of the two scaled covectors. -/
theorem primaryReconstructedAmplitudes_positions (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (ξ : X →L[ℝ] ℝ) (A B : X → X) (z : X) {d : ℝ} (hd : d ≠ 0)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    let V := primaryReconstructedAmplitudes j μ G frame strength ξ A B z d
    realPosition ξ (fun y => (V y).1) (fun y => (V y).2) z d =
      reconstructedPosition j μ G (fun x => d^2 • realPosition ξ A B z d x) frame strength ∧
    imagPosition ξ (fun y => (V y).1) (fun y => (V y).2) z d =
      reconstructedPosition j μ G (fun x => d^2 • imagPosition ξ A B z d x) frame strength := by
  intro V
  obtain ⟨smoothR,smoothI⟩ := positionsSmoothN ξ A B z d hA hB
  have atPoint (x : X) :
      realPosition ξ (fun y => (V y).1) (fun y => (V y).2) z d x =
        reconstructedPosition j μ G (fun s => d^2 • realPosition ξ A B z d s) frame strength x ∧
      imagPosition ξ (fun y => (V y).1) (fun y => (V y).2) z d x =
        reconstructedPosition j μ G (fun s => d^2 • imagPosition ξ A B z d s) frame strength x := by
    let y := offset z d x
    have atx : z + d • y = x := by
      simp only [y,offset,smul_smul,mul_inv_cancel₀ hd,one_smul]
      abel
    let t := phase ξ z x / d^2
    let JR := d • (fderiv ℝ A y - (innerSL ℝ y).smulRight (A y)) - ξ.smulRight (B y)
    let JI := d • (fderiv ℝ B y - (innerSL ℝ y).smulRight (B y)) + ξ.smulRight (A y)
    let ar := fun u : X => d^2 • A y + JR (u-x)
    let ai := fun u : X => d^2 • B y + JI (u-x)
    let recAt (F : X → X) := reconstructedPosition j μ G F frame strength x
    have vr : (V y).1 = recAt ar := by
      change reconstructedPosition j μ G (fun u => d^2 • A y + JR (u-(z+d • y)))
        frame strength (z+d • y) = recAt ar
      rw [atx]
    have vi : (V y).2 = recAt ai := by
      change reconstructedPosition j μ G (fun u => d^2 • B y + JI (u-(z+d • y)))
        frame strength (z+d • y) = recAt ai
      rw [atx]
    have ar0 : ar x = d^2 • A y := by simp only [ar,sub_self,map_zero,add_zero]
    have ai0 : ai x = d^2 • B y := by simp only [ai,sub_self,map_zero,add_zero]
    have ar1 : fderiv ℝ ar x = JR := affD x _ JR
    have ai1 : fderiv ℝ ai x = JI := affD x _ JI
    have val {l : ℕ} (F : X → E l) : positionAmplitude F z d x = d^2 • (envelope y • F y) := rfl
    have one (F : X → X) (a b : ℝ) (hF : DifferentiableAt ℝ F x)
        (h0 : F x = a • positionAmplitude A z d x + b • positionAmplitude B z d x)
        (h1 : ∀ u : X, fderiv ℝ F x u = envelope y • (a • JR u + b • JI u)) :
        recAt (fun s => d^2 • F s) = d^2 • (envelope y • (a • recAt ar + b • recAt ai)) := by
      let ca := d^2 * envelope y * a
      let cb := d^2 * envelope y * b
      have hvalue : d^2 • F x = ca • ar x + cb • ai x := by
        rw [h0,val A,val B,ar0,ai0]
        dsimp only [ca,cb]
        module
      have hjet : fderiv ℝ (fun s => d^2 • F s) x = ca • fderiv ℝ ar x + cb • fderiv ℝ ai x := by
        rw [fderiv_fun_const_smul hF,ar1,ai1]
        apply ContinuousLinearMap.ext
        intro u
        simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,h1]
        dsimp only [ca,cb]
        module
      calc
        _ = ca • recAt ar + cb • recAt ai :=
          reconstruct_jet_lin j μ G frame strength x (fun s => d^2 • F s) ar ai ca cb hvalue hjet
        _ = _ := by
          dsimp only [ca,cb]
          module
    have inputRot := rotationN ξ A B z d x
    have dfields (u : X) := position_derivatives ξ A B hd z y u
      (hA.differentiable (by simp) y) (hB.differentiable (by simp) y)
    have rr := one (realPosition ξ A B z d) (Real.cos t) (-Real.sin t)
      (smoothR.differentiable (by simp) x)
      (by simpa only [neg_smul,sub_eq_add_neg] using inputRot.1)
      (fun u => by have h := (dfields u).1; rw [atx] at h; rw [neg_smul, ← sub_eq_add_neg]; exact h)
    have ii := one (imagPosition ξ A B z d) (Real.sin t) (Real.cos t)
      (smoothI.differentiable (by simp) x) inputRot.2
      (fun u => by have h := (dfields u).2; rw [atx] at h; exact h)
    have outputRot := rotationN ξ (fun y => (V y).1) (fun y => (V y).2) z d x
    constructor
    · calc
        _ = _ := outputRot.1
        _ = d^2 • (envelope y • (Real.cos t • recAt ar + (-Real.sin t) • recAt ai)) := by
          rw [val (fun y => (V y).1),val (fun y => (V y).2),vr,vi]
          module
        _ = _ := rr.symm
    · calc
        _ = _ := outputRot.2
        _ = d^2 • (envelope y • (Real.sin t • recAt ar + Real.cos t • recAt ai)) := by
          rw [val (fun y => (V y).1),val (fun y => (V y).2),vr,vi]
          module
        _ = _ := ii.symm
  exact ⟨funext fun x => (atPoint x).1,funext fun x => (atPoint x).2⟩

private def finitePrimaryRelativeColumn {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (W : E n ≃L[ℝ] E n)
    (χ : E n → ℝ) (ρ d : ℝ) (vs : List (Fin n → MvPolynomial (Fin n) ℂ))
    (y : E n) (i : Fin n) : ℂ :=
  (χ (ρ • y) : ℂ) *
    Complex.exp (((‖y‖ ^ 2 / 2 : ℝ) : ℂ) + Complex.I * (primaryHessian H y y / 2)) *
    waveValue (d : ℂ) (fun f : Fin n → MvPolynomial (Fin n) ℂ =>
      MvPolynomial.eval (fun l => ((Real.sqrt 2 • W y) l : ℂ)) (f i)) vs

/-- Relative columns of the original finite covector. The coframe acts on the
polynomial argument; the real and imaginary components remain physical ones. -/
def finitePrimaryCovectorAmplitudes {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) (χ : E n → ℝ) (ρ d : ℝ)
    (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) : (E n → E n) × (E n → E n) :=
  let Z := finitePrimaryRelativeColumn H (physicalCoframe H hs hp) χ ρ d vs
  (primaryRealPart Z, primaryImagPart Z)

/-- Spatial regularity for the same finite list at fixed material parameters.
Uniform scale prices concern the Gaussian-weighted columns, not these relative
columns alone. -/
theorem finitePrimaryCovectorAmplitudes_contDiff {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) (χ : E n → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (ρ d : ℝ) (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) :
    let AB := finitePrimaryCovectorAmplitudes H hs hp χ ρ d vs
    ContDiff ℝ ∞ AB.1 ∧ ContDiff ℝ ∞ AB.2 := by
  let W := physicalCoframe H hs hp
  let Z := finitePrimaryRelativeColumn H W χ ρ d vs
  change ContDiff ℝ ∞ (primaryRealPart Z) ∧ ContDiff ℝ ∞ (primaryImagPart Z)
  have hz (i : Fin n) : ContDiff ℝ ∞ (fun y => Z y i) := by
    have hw (ws : List (Fin n → MvPolynomial (Fin n) ℂ)) :
        ContDiff ℝ ∞ (fun y : E n => waveValue (d : ℂ)
          (fun f : Fin n → MvPolynomial (Fin n) ℂ =>
            MvPolynomial.eval (fun l => ((Real.sqrt 2 • W y) l : ℂ)) (f i)) ws) := by
      induction ws with
      | nil => exact contDiff_const
      | cons f rest ih =>
        have hp' := (primaryAmplitude_smooth 1 (0 : E n) 1 (f i)).comp W.contDiff
        have hf : ContDiff ℝ ∞ (fun y : E n => MvPolynomial.eval
            (fun l => ((Real.sqrt 2 • W y) l : ℂ)) (f i)) := by
          convert hp' using 1
          funext y
          simp only [Function.comp_apply, primaryAmplitude, primaryNormalized,
            primaryOffset, mul_one, inv_one, one_smul, sub_zero]
        exact (hf.const_smul ((d : ℂ) ^ rest.length)).add ih
    have hcut : ContDiff ℝ ∞ (fun y : E n => (χ (ρ • y) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_id.const_smul ρ))
    have hq : ContDiff ℝ ∞ (fun y : E n => primaryHessian H y y) :=
      (primaryHessian H).contDiff.clm_apply contDiff_id
    have hn : ContDiff ℝ ∞ (fun y : E n => ((‖y‖ ^ 2 / 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((ContDiff.norm_sq (𝕜 := ℝ) contDiff_id).div_const 2)
    exact (hcut.mul (hn.add (contDiff_const.mul (hq.div_const 2))).cexp).mul (hw vs)
  exact ⟨primaryRealPart_smooth Z hz, primaryImagPart_smooth Z hz⟩

/-- Both real channels are the same cut covector, with its original fourth
power of the physical width. No inverse width is cancelled in this identity,
so it also holds at width zero. -/
theorem finitePrimaryCovectorAmplitudes_positions {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ (E n))
    (χ : E n → ℝ) (z : E n) (ρ d : ℝ)
    (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) :
    let W := physicalCoframe H hs hp
    let c := fun x => finitePrimaryCovector 1 (whitenedHessian H)
      (ξ.comp W.symm.toContinuousLinearMap) (W z) d vs (W x)
    let AB := finitePrimaryCovectorAmplitudes H hs hp χ ρ d vs
    (fun x => χ (ρ • primaryOffset z d x) • primaryRealPart c x) =
        (fun x => d^2 • GaussianPrimary.realPosition ξ AB.1 AB.2 z d x) ∧
      (fun x => χ (ρ • primaryOffset z d x) • primaryImagPart c x) =
        (fun x => d^2 • GaussianPrimary.imagPosition ξ AB.1 AB.2 z d x) := by
  intro W c AB
  let offs := primaryOffset z d
  let env := GaussianPrimary.envelope (n := n)
  let qphase := fun y : E n => primaryHessian H y y / 2
  let P := fun (y : E n) (i : Fin n) => waveValue (d : ℂ)
    (fun f : Fin n → MvPolynomial (Fin n) ℂ =>
      MvPolynomial.eval (fun l => ((Real.sqrt 2 • W y) l : ℂ)) (f i)) vs
  let Z := finitePrimaryRelativeColumn H W χ ρ d vs
  let fast := fun x => Complex.exp (((GaussianPrimary.phase ξ z x / d^2 : ℝ) : ℂ) * Complex.I)
  have normPoint (x : E n) :
      primaryNormalized 1 (W z) d (W x) = Real.sqrt 2 • W (offs x) := by
    simp only [primaryNormalized, primaryOffset, offs, mul_one, map_smul, map_sub]
  have carrier (x : E n) :
      primaryCarrier H ξ z d x = fast x * Complex.exp (Complex.I * qphase (offs x)) := by
    dsimp only [fast]
    rw [primaryCarrier, primaryPhase_bilinear, ← Complex.exp_add]
    congr 1
    dsimp only [GaussianPrimary.phase, qphase, offs]
    push_cast
    ring
  have cov (x : E n) (i : Fin n) : c x i = (d : ℂ)^4 *
      (fast x * Complex.exp (Complex.I * qphase (offs x))) * P (offs x) i := by
    dsimp only [c]
    rw [finitePrimaryCovector_apply, primaryCarrier_whitened H hs hp ξ z x d,
      carrier, normPoint]
  have cancel (y : E n) : (env y : ℂ) *
      Complex.exp (((‖y‖^2/2 : ℝ) : ℂ) + Complex.I * qphase y) =
        Complex.exp (Complex.I * qphase y) := by
    dsimp only [env, GaussianPrimary.envelope]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have slow (y : E n) (i : Fin n) :
      (χ (ρ • y) : ℂ) * Complex.exp (Complex.I * qphase y) * P y i =
        (env y : ℂ) * Z y i := by
    change _ = (env y : ℂ) * ((χ (ρ • y) : ℂ) *
      Complex.exp (((‖y‖^2/2 : ℝ) : ℂ) + Complex.I * qphase y) * P y i)
    calc
      _ = (χ (ρ • y) : ℂ) * ((env y : ℂ) *
          Complex.exp (((‖y‖^2/2 : ℝ) : ℂ) + Complex.I * qphase y)) * P y i := by
            rw [cancel]
      _ = _ := by ring
  have ar (y : E n) (i : Fin n) : AB.1 y i = (Z y i).re := by
    change primaryRealPart Z y i = _
    rw [primaryRealPart, primaryRealCovector_eq] <;> rfl
  have ai (y : E n) (i : Fin n) : AB.2 y i = (Z y i).im := by
    change primaryImagPart Z y i = _
    rw [primaryImagPart, primaryRealCovector_eq] <;> rfl
  let pack := fun (x : E n) (i : Fin n) =>
    (GaussianPrimary.positionAmplitude AB.1 z d x i : ℂ) +
      Complex.I * (GaussianPrimary.positionAmplitude AB.2 z d x i : ℂ)
  have pack_eq (x : E n) (i : Fin n) : pack x i =
      (d : ℂ)^2 * (env (offs x) : ℂ) * Z (offs x) i := by
    change ((d^2 * (env (offs x) * AB.1 (offs x) i) : ℝ) : ℂ) +
      Complex.I * ((d^2 * (env (offs x) * AB.2 (offs x) i) : ℝ) : ℂ) = _
    rw [ar, ai]
    push_cast
    calc
      _ = (d : ℂ)^2 * (env (offs x) : ℂ) *
          (((Z (offs x) i).re : ℂ) + ((Z (offs x) i).im : ℂ) * Complex.I) := by ring
      _ = _ := by rw [Complex.re_add_im]
  have whole (x : E n) (i : Fin n) : (χ (ρ • offs x) : ℂ) * c x i =
      ((d^2 : ℝ) : ℂ) * (fast x * pack x i) := by
    rw [cov, pack_eq, Complex.ofReal_pow]
    calc
      _ = (d : ℂ)^4 * fast x * ((χ (ρ • offs x) : ℂ) *
          Complex.exp (Complex.I * qphase (offs x)) * P (offs x) i) := by ring
      _ = _ := by rw [slow]; ring
  have castReal (r : ℝ) (t : ℂ) : ((r : ℂ) * t).re = r * t.re := by
    simp [Complex.mul_re]
  have castImag (r : ℝ) (t : ℂ) : ((r : ℂ) * t).im = r * t.im := by
    simp [Complex.mul_im]
  constructor
  · funext x
    ext i
    change χ (ρ • offs x) * (primaryRealPart c x i) = d^2 * (fast x * pack x i).re
    rw [primaryRealPart, primaryRealCovector_eq]
    simpa only [castReal] using congrArg Complex.re (whole x i)
  · funext x
    ext i
    change χ (ρ • offs x) * (primaryImagPart c x i) = d^2 * (fast x * pack x i).im
    rw [primaryImagPart, primaryRealCovector_eq]
    simpa only [castImag] using congrArg Complex.im (whole x i)

private theorem rgp_channel_cut {p : ℕ} (ξ : StrongDual ℝ X) (A B : X → E p)
    (χ : X → ℝ) (z : X) (d : ℝ) (x : X) :
    realPosition ξ (fun y => χ y • A y) (fun y => χ y • B y) z d x =
        χ (offset z d x) • realPosition ξ A B z d x ∧
      imagPosition ξ (fun y => χ y • A y) (fun y => χ y • B y) z d x =
        χ (offset z d x) • imagPosition ξ A B z d x := by
  have step (f : X → E p) : positionAmplitude (fun y => χ y • f y) z d x =
      χ (offset z d x) • positionAmplitude f z d x := by
    unfold positionAmplitude
    module
  obtain ⟨a,b⟩ := rotationN ξ (fun y => χ y • A y) (fun y => χ y • B y) z d x
  obtain ⟨c,e⟩ := rotationN ξ A B z d x
  constructor
  · rw [a,c,step,step]
    module
  · rw [b,e,step,step]
    module

/-- At a fixed nonzero width, regularity of both actual quadratures recovers
spatial regularity of the original forward amplitudes. This qualitative step
does not assert a bound uniform in the width. -/
private theorem rgp_amplitudes_regular {p : ℕ} (ξ : StrongDual ℝ X) (A B : X → E p)
    (z : X) {d : ℝ} (hd : d ≠ 0)
    (hR : ContDiff ℝ ∞ (realPosition ξ A B z d))
    (hI : ContDiff ℝ ∞ (imagPosition ξ A B z d)) :
    ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B := by
  let J := fun y : X => z + d • y
  let t := fun y => phase ξ z (J y) / d^2
  let c := fun y => Real.cos (t y)
  let s := fun y => Real.sin (t y)
  let gain := fun y : X => d^2 * envelope y
  let re := (realPosition ξ A B z d) ∘ J
  let im := (imagPosition ξ A B z d) ∘ J
  have hJ : ContDiff ℝ ∞ J := contDiff_const.add (contDiff_id.const_smul d)
  have ht : ContDiff ℝ ∞ t := (ξ.contDiff.comp (hJ.sub contDiff_const)).div_const _
  have hc : ContDiff ℝ ∞ c := Real.contDiff_cos.comp ht
  have hs : ContDiff ℝ ∞ s := Real.contDiff_sin.comp ht
  have hg (y : X) : gain y ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) (Real.exp_pos _).ne'
  have hi : ContDiff ℝ ∞ (fun y => (gain y)⁻¹) :=
    (show ContDiff ℝ ∞ gain from contDiff_const.mul envelope_smooth).inv hg
  have invrot (y : X) :
      A y = (gain y)⁻¹ • (c y • re y + s y • im y) ∧
      B y = (gain y)⁻¹ • (c y • im y - s y • re y) := by
    have rot : re y = c y • (gain y • A y) - s y • (gain y • B y) ∧
        im y = s y • (gain y • A y) + c y • (gain y • B y) := by
      simpa only [re,im,Function.comp_apply,c,s,t,J,gain,positionAmplitude,
        offset_centered hd,smul_smul] using rotationN ξ A B z d (J y)
    have unit : c y ^ 2 + s y ^ 2 = 1 := by
      change Real.cos (t y) ^ 2 + Real.sin (t y) ^ 2 = 1
      rw [add_comm,Real.sin_sq_add_cos_sq]
    have ra : c y • re y + s y • im y = gain y • A y := by
      calc
        _ = (c y ^ 2 + s y ^ 2) • (gain y • A y) := by
          rw [rot.1,rot.2]
          module
        _ = _ := by rw [unit,one_smul]
    have ib : c y • im y - s y • re y = gain y • B y := by
      calc
        _ = (c y ^ 2 + s y ^ 2) • (gain y • B y) := by
          rw [rot.1,rot.2]
          module
        _ = _ := by rw [unit,one_smul]
    constructor
    · rw [ra,smul_smul,inv_mul_cancel₀ (hg y),one_smul]
    · rw [ib,smul_smul,inv_mul_cancel₀ (hg y),one_smul]
  have ar := funext fun y => (invrot y).1
  have ai := funext fun y => (invrot y).2
  constructor
  · rw [ar]
    exact hi.smul ((hc.smul (hR.comp hJ)).add (hs.smul (hI.comp hJ)))
  · rw [ai]
    exact hi.smul ((hc.smul (hI.comp hJ)).sub (hs.smul (hR.comp hJ)))

/-- Construct the material before choosing a sampling rule. Both local fields
are exactly the positions reconstructed after cutting the original covectors.
The geometry is required to be regular only on its original open domain. -/
theorem exists_reconstructed_fixedGaussianMaterial {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [T2Space M] [Fintype «ι»]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s₀ : «ι»)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (hμ : μ ≠ 0)
    (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (Ω : Set X) (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x)) (hf : ContDiffOn ℝ ∞ frame Ω)
    (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : N,
      frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (ξ : StrongDual ℝ X) (A B : X → X) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (χ η : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (plateau : ∀ y∈tsupport χ, η y = 1) (ρ : ℝ) (hρ : ρ ≠ 0)
    (z : X) (d : {w : ℝ // 0 < w})
    (guard : primaryCutoffBody (fun y => χ (ρ • y)) z d ⊆ Ω)
    (fit : primaryCutoffBody (fun y => η (ρ • y)) z d ⊆ (site.chart s₀).target)
    (window : (site.chart s₀).symm '' primaryCutoffBody (fun y => η (ρ • y)) z d ⊆ site.window s₀) :
    let ac := fun y => χ (ρ • y) • A y
    let bc := fun y => χ (ρ • y) • B y
    let v := primaryReconstructedAmplitudes j μ G frame strength ξ ac bc z (d:ℝ)
    ∃ «D» : FixedGaussianMaterial site, «D».source = s₀ ∧ «D».center = z ∧ «D».width = d ∧
      «D».frequency = ξ ∧ «D».cutoff = (fun y => η (ρ • y)) ∧
      «D».cosine = (fun y => (v y).1) ∧ «D».sine = (fun y => (v y).2) ∧
      «D».nativeReal = reconstructedPosition j μ G
        (fun x => (d:ℝ)^2 • realPosition ξ ac bc z d x) frame strength ∧
      «D».nativeImag = reconstructedPosition j μ G
        (fun x => (d:ℝ)^2 • imagPosition ξ ac bc z d x) frame strength := by
  intro ac bc v
  let χρ := fun y : X => χ (ρ • y)
  let ηρ := fun y : X => η (ρ • y)
  let off := offset z (d:ℝ)
  let cut := χρ ∘ off
  let outer := ηρ ∘ off
  have ho : ContDiff ℝ ∞ off := (contDiff_id.sub contDiff_const).const_smul ((d:ℝ)⁻¹)
  have hχρ : ContDiff ℝ ∞ χρ := hχ.comp (contDiff_id.const_smul ρ)
  have hηρ : ContDiff ℝ ∞ ηρ := hη.comp (contDiff_id.const_smul ρ)
  have inside : tsupport cut ⊆ Ω := fun _ hx =>
    guard ((primaryCutoffBody_offset χρ z d _).2
      ((tsupport_comp_subset_preimage χρ ho.continuous) hx))
  have outerOne : ∀ x ∈ tsupport cut, outer x = 1 := fun x hx =>
    plateau _ ((tsupport_comp_subset_preimage χ
      (continuous_const_smul ρ))
        ((tsupport_comp_subset_preimage χρ ho.continuous) hx))
  have lift (C : X → X) (hC : ContDiff ℝ ∞ C) :
      let V := reconstructedPosition j μ G (fun x => cut x • C x) frame strength
      ContDiff ℝ ∞ V ∧ (fun x => outer x • V x) = V := by
    intro V
    have localReg : ContDiffOn ℝ ∞ V Ω :=
      (original_primary_metric_projection j μ α hμ G _ frame strength op source imm
        (((hχρ.comp ho).smul hC).contDiffOn) hf hs normal).1
    have supported : tsupport V ⊆ Ω :=
      (reconstructedPosition_cutoff_support j μ G cut C frame strength).trans inside
    refine ⟨contDiff_iff_contDiffAt.mpr ?_,
      reconstructedPosition_outer_plateau j μ G cut outer C frame strength outerOne⟩
    intro x
    by_cases hx : x ∈ Ω
    · exact localReg.contDiffAt (op.mem_nhds hx)
    · have away : x ∉ tsupport V := fun hxV => hx (supported hxV)
      exact (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp away)
  let r₀ := fun x : X => (d:ℝ)^2 • realPosition ξ A B z d x
  let i₀ := fun x : X => (d:ℝ)^2 • imagPosition ξ A B z d x
  have old := positionsSmoothN ξ A B z d hA hB
  have rreg := lift r₀ (old.1.const_smul ((d:ℝ)^2))
  have ireg := lift i₀ (old.2.const_smul ((d:ℝ)^2))
  have fr : (fun x : X => (d:ℝ)^2 • realPosition ξ ac bc z d x) =
      (fun x => cut x • r₀ x) := by
    funext x
    change (d:ℝ)^2 • realPosition ξ (fun y => χρ y • A y) (fun y => χρ y • B y) z d x =
      χρ (offset z d x) • ((d:ℝ)^2 • realPosition ξ A B z d x)
    rw [(rgp_channel_cut ξ A B χρ z d x).1]
    exact smul_comm _ _ _
  have fi : (fun x : X => (d:ℝ)^2 • imagPosition ξ ac bc z d x) =
      (fun x => cut x • i₀ x) := by
    funext x
    change (d:ℝ)^2 • imagPosition ξ (fun y => χρ y • A y) (fun y => χρ y • B y) z d x =
      χρ (offset z d x) • ((d:ℝ)^2 • imagPosition ξ A B z d x)
    rw [(rgp_channel_cut ξ A B χρ z d x).2]
    exact smul_comm _ _ _
  let a := fun y : X => (v y).1
  let b := fun y : X => (v y).2
  have pos := primaryReconstructedAmplitudes_positions j μ G frame strength ξ ac bc z d.property.ne'
    (hχρ.smul hA) (hχρ.smul hB)
  have pr : realPosition ξ a b z d = reconstructedPosition j μ G
      (fun x => (d:ℝ)^2 • realPosition ξ ac bc z d x) frame strength := pos.1
  have pi' : imagPosition ξ a b z d = reconstructedPosition j μ G
      (fun x => (d:ℝ)^2 • imagPosition ξ ac bc z d x) frame strength := pos.2
  have hr : ContDiff ℝ ∞ (realPosition ξ a b z d) := by
    rw [pr,fr]
    exact rreg.1
  have hi : ContDiff ℝ ∞ (imagPosition ξ a b z d) := by
    rw [pi',fi]
    exact ireg.1
  obtain ⟨sa,sb⟩ := rgp_amplitudes_regular ξ a b z d.property.ne' hr hi
  let «D» : FixedGaussianMaterial site := {
    source := s₀, center := z, width := d, frequency := ξ
    cutoff := ηρ, regular := hηρ, compact := hηc.comp_smul hρ
    cosine := a, sine := b, cosine_regular := sa, sine_regular := sb
    target := fit, window := window }
  refine ⟨«D»,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change realPosition ξ (fun y => ηρ y • a y) (fun y => ηρ y • b y) z d = _
    calc
      _ = (fun x => outer x • realPosition ξ a b z d x) :=
        funext fun x => (rgp_channel_cut ξ a b ηρ z d x).1
      _ = _ := by rw [pr,fr]; exact rreg.2
  · change imagPosition ξ (fun y => ηρ y • a y) (fun y => ηρ y • b y) z d = _
    calc
      _ = (fun x => outer x • imagPosition ξ a b z d x) :=
        funext fun x => (rgp_channel_cut ξ a b ηρ z d x).2
      _ = _ := by rw [pi',fi]; exact ireg.2

/-- The actual finite whitened covector produces the material used by the
spatial sampling family. Its complete list, physical center and width, and
the same reconstruction data are retained. No placed-field identity is an
input of this theorem. -/
theorem exists_finitePrimary_reconstructed_material {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [T2Space M] [Fintype «ι»]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s₀ : «ι»)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (hμ : μ ≠ 0)
    (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (Ω : Set X) (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x))
    (hframe : ContDiffOn ℝ ∞ frame Ω) (hstrength : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : N,
      frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Matrix (Fin n) (Fin n) ℂ) (hsym : H.transpose = H)
    (hpos : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X)
    (vs : List (Fin n → MvPolynomial (Fin n) ℂ))
    (χ η : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (plateau : ∀ y∈tsupport χ, η y = 1) (ρ : ℝ) (hρ : ρ ≠ 0)
    (z : X) (d : {w : ℝ // 0 < w})
    (guard : primaryCutoffBody (fun y => χ (ρ • y)) z d ⊆ Ω)
    (fit : primaryCutoffBody (fun y => η (ρ • y)) z d ⊆ (site.chart s₀).target)
    (window : (site.chart s₀).symm '' primaryCutoffBody (fun y => η (ρ • y)) z d ⊆ site.window s₀) :
    let W := physicalCoframe H hsym hpos
    let covector := fun x => finitePrimaryCovector 1 (whitenedHessian H)
      (ξ.comp W.symm.toContinuousLinearMap) (W z) d vs (W x)
    let AB := finitePrimaryCovectorAmplitudes H hsym hpos (fun _ => 1) ρ d vs
    let ac := fun y => χ (ρ • y) • AB.1 y
    let bc := fun y => χ (ρ • y) • AB.2 y
    let v := primaryReconstructedAmplitudes j μ G frame strength ξ ac bc z d
    ∃ «D» : FixedGaussianMaterial site, «D».source = s₀ ∧ «D».center = z ∧ «D».width = d ∧
      «D».frequency = ξ ∧ «D».cutoff = (fun y => η (ρ • y)) ∧
      «D».cosine = (fun y => (v y).1) ∧ «D».sine = (fun y => (v y).2) ∧
      «D».nativeReal = reconstructedPosition j μ G
        (fun x => χ (ρ • primaryOffset z d x) • primaryRealPart covector x) frame strength ∧
      «D».nativeImag = reconstructedPosition j μ G
        (fun x => χ (ρ • primaryOffset z d x) • primaryImagPart covector x) frame strength := by
  intro W covector AB ac bc v
  have regular := finitePrimaryCovectorAmplitudes_contDiff H hsym hpos
    (fun _ => 1) contDiff_const ρ (d:ℝ) vs
  obtain ⟨«D»,ds,dc,dw,df,dcut,dre,dim,placedR,placedI⟩ :=
    exists_reconstructed_fixedGaussianMaterial site s₀ j μ α hμ G frame strength
      Ω op source imm hframe hstrength normal ξ AB.1 AB.2 regular.1 regular.2
      χ η hχ hη hηc plateau ρ hρ z d guard fit window
  have raw := finitePrimaryCovectorAmplitudes_positions H hsym hpos ξ
    (fun _ => 1) z ρ (d:ℝ) vs
  have uncutR : primaryRealPart covector =
      (fun x => (d:ℝ)^2 • realPosition ξ AB.1 AB.2 z d x) := by
    simpa only [one_smul] using raw.1
  have uncutI : primaryImagPart covector =
      (fun x => (d:ℝ)^2 • imagPosition ξ AB.1 AB.2 z d x) := by
    simpa only [one_smul] using raw.2
  have sameR : (fun x => (d:ℝ)^2 • realPosition ξ ac bc z d x) =
      (fun x => χ (ρ • primaryOffset z d x) • primaryRealPart covector x) := by
    funext x
    calc
      _ = χ (ρ • offset z d x) • ((d:ℝ)^2 • realPosition ξ AB.1 AB.2 z d x) := by
        rw [(rgp_channel_cut ξ AB.1 AB.2 (fun y => χ (ρ • y)) z d x).1]
        exact smul_comm _ _ _
      _ = _ := (congrArg (fun t : X => χ (ρ • offset z d x) • t)
        (congrFun uncutR x)).symm
  have sameI : (fun x => (d:ℝ)^2 • imagPosition ξ ac bc z d x) =
      (fun x => χ (ρ • primaryOffset z d x) • primaryImagPart covector x) := by
    funext x
    calc
      _ = χ (ρ • offset z d x) • ((d:ℝ)^2 • imagPosition ξ AB.1 AB.2 z d x) := by
        rw [(rgp_channel_cut ξ AB.1 AB.2 (fun y => χ (ρ • y)) z d x).2]
        exact smul_comm _ _ _
      _ = _ := (congrArg (fun t : X => χ (ρ • offset z d x) • t)
        (congrFun uncutI x)).symm
  refine ⟨«D»,ds,dc,dw,df,dcut,dre,dim,?_,?_⟩
  · exact placedR.trans (congrArg
      (fun C : X → X => reconstructedPosition j μ G C frame strength) sameR)
  · exact placedI.trans (congrArg
      (fun C : X → X => reconstructedPosition j μ G C frame strength) sameI)

/-- The forward amplitudes are jointly smooth in the material parameters
and the offset, including zero width. Spatial derivatives of the covector
amplitudes freeze the material parameter. The observation remains in the
original geometric domain throughout this statement. -/
theorem primaryReconstructedAmplitudes_contDiffOn {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (G : X → Y)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    {Ω : Set X} (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : N,
      frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (z : P → X) (d : P → ℝ) (ξ : P → StrongDual ℝ X)
    (A B : P × X → X) {U : Set (P × X)} (hU : IsOpen U)
    (hz : ContDiffOn ℝ ∞ (fun t : P × X => z t.1) U)
    (hd : ContDiffOn ℝ ∞ (fun t : P × X => d t.1) U)
    (hξ : ContDiffOn ℝ ∞ (fun t : P × X => ξ t.1) U)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (inside : ∀ t∈U, z t.1 + d t.1 • t.2 ∈ Ω) :
    ContDiffOn ℝ ∞ (fun t : P × X =>
      primaryReconstructedAmplitudes j μ G frame strength (ξ t.1)
        (fun y => A (t.1,y)) (fun y => B (t.1,y)) (z t.1) (d t.1) t.2) U := by
  let obs := fun t : P × X => z t.1 + d t.1 • t.2
  have hx : ContDiffOn ℝ ∞ obs U := hz.add (hd.smul contDiffOn_snd)
  have lands : MapsTo obs U Ω := inside
  let row := physicalMaterialShapeRow j μ G frame strength
  let rinv := fun x => metricRowRightInverse
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)
  have g : ContDiffOn ℝ ∞ G Ω := fun x h => (source.regular x h).contDiffWithinAt
  have dg := g.fderiv_of_isOpen op (m := ∞) (by simp)
  have hess := dg.fderiv_of_isOpen op (m := ∞) (by simp)
  have gg := (smooth_frame_gram_coefficients (fderiv ℝ G) dg.contMDiffOn imm).contDiffOn
  have gin := (freeGramRightInverse_contMDiffOn (fderiv ℝ G) dg.contMDiffOn imm).contDiffOn
  have rowReg : ContDiffOn ℝ ∞ row Ω := by
    apply physicalMaterialShapeRow_smooth j μ G frame strength
    intro i
    apply contDiffOn_infty.mpr
    intro q
    exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ G _ op q
      (g.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
      (fun y hy => normal y hy _)
  have rin : ContDiffOn ℝ ∞ rinv Ω :=
    (contMDiffOn_metricRowRightInverse
      (fun _ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv)
      row contMDiffOn_const rowReg.contMDiffOn
      (fun _ _ v hv => real_inner_self_pos.mpr hv) (source.material_onto j)).contDiffOn
  have ggX := gg.comp hx lands
  have ginX := gin.comp hx lands
  have hhX := hess.comp hx lands
  have rinX := rin.comp hx lands
  have hfX := hf.comp hx lands
  have hsX := hs.comp hx lands
  let sharp := (InnerProductSpace.toDual ℝ N).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let pin := ContinuousLinearMap.inr ℝ P X
  have spaceDeriv (F : P × X → X) (hF : ContDiffOn ℝ ∞ F U) :
      ContDiffOn ℝ ∞ (fun t : P × X => fderiv ℝ (fun y => F (t.1,y)) t.2) U := by
    apply ((hF.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := pin))).congr
    intro t ht
    have ins : HasFDerivAt (fun y : X => (t.1,y)) pin t.2 :=
      (hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id t.2)
    exact (((hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp
      t.2 ins).fderiv
  have innerCov : ContDiffOn ℝ ∞ (fun t : P × X => innerSL ℝ t.2) U :=
    (innerSL ℝ).contDiff.comp_contDiffOn contDiffOn_snd
  let jr := fun t : P × X =>
    d t.1 • (fderiv ℝ (fun y => A (t.1,y)) t.2 - (innerSL ℝ t.2).smulRight (A t)) -
      (ξ t.1).smulRight (B t)
  let ji := fun t : P × X =>
    d t.1 • (fderiv ℝ (fun y => B (t.1,y)) t.2 - (innerSL ℝ t.2).smulRight (B t)) +
      (ξ t.1).smulRight (A t)
  have hjr : ContDiffOn ℝ ∞ jr U :=
    (hd.smul ((spaceDeriv A hA).sub (innerCov.smulRight hA))).sub (hξ.smulRight hB)
  have hji : ContDiffOn ℝ ∞ ji U :=
    (hd.smul ((spaceDeriv B hB).sub (innerCov.smulRight hB))).add (hξ.smulRight hA)
  have readJet (v : P × X → X) (jt : P × X → X →L[ℝ] X)
      (hv : ContDiffOn ℝ ∞ v U) (hj : ContDiffOn ℝ ∞ jt U) :
      ContDiffOn ℝ ∞ (fun t => reconstructedPosition j μ G
        (fun u => v t + jt t (u-obs t)) frame strength (obs t)) U := by
    let C (t : P × X) := fun u : X => v t + jt t (u-obs t)
    have cval (t : P × X) : C t (obs t) = v t := by
      simp only [C,sub_self,map_zero,add_zero]
    have cder (t : P × X) : fderiv ℝ (C t) (obs t) = jt t := affD (obs t) _ _
    have cv : ContDiffOn ℝ ∞ (fun t => C t (obs t)) U := hv.congr (fun t _ => cval t)
    have cd : ContDiffOn ℝ ∞ (fun t => fderiv ℝ (C t) (obs t)) U :=
      hj.congr (fun t _ => cder t)
    have form : ContDiffOn ℝ ∞ (fun t => packetLeviCivitaForm G (C t) (obs t)) U := by
      apply contDiffOn_clm_apply.mpr
      intro u
      apply contDiffOn_clm_apply.mpr
      intro w
      have uw := (cd.clm_apply (contDiffOn_const (c := u))).inner ℝ (contDiffOn_const (c := w))
      have wu := (cd.clm_apply (contDiffOn_const (c := w))).inner ℝ (contDiffOn_const (c := u))
      have h := (hhX.clm_apply (contDiffOn_const (c := u))).clm_apply (contDiffOn_const (c := w))
      exact (uw.add wu).sub (contDiffOn_const.mul ((ggX.clm_apply h).inner ℝ cv))
    have stressReg : ContDiffOn ℝ ∞ (fun t => homogeneousStress j G (C t) (obs t)) U :=
      ((integerFeedbackStressRead j).contDiff.comp_contDiffOn form).const_smul (1/2 : ℝ)
    have coefficientReg := stressReg.clm_comp rinX
    have normalReg := hfX.clm_apply
      (hsX.clm_apply (sharp.contDiff.comp_contDiffOn coefficientReg))
    exact (ginX.clm_apply (cv.const_smul μ)).add normalReg
  exact (readJet (fun t => d t.1 ^ 2 • A t) jr ((hd.pow 2).smul hA) hjr).prodMk
    (readJet (fun t => d t.1 ^ 2 • B t) ji ((hd.pow 2).smul hB) hji)

/-- The same two forward amplitudes at zero width. Their value vanishes
before reconstruction, so the normal synthesis reads just the two opposite
rank-one derivatives. -/
theorem primaryReconstructedAmplitudes_zero (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (ξ : X →L[ℝ] ℝ) (A B : X → X) (z y : X) :
    let T := normalSynthesisMap j μ G frame strength z
    primaryReconstructedAmplitudes j μ G frame strength ξ A B z 0 y =
      (-T (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X (B y))),
        T (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X (A y)))) := by
  intro T
  let l := fun u : X => ξ (u-z)
  have hl : HasFDerivAt l ξ z := by
    simpa only [l,Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      ξ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)
  have lz : l z = 0 := by simp [l]
  have one (t : X) : reconstructedPosition j μ G (fun u => l u • t) frame strength z =
      T (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X t)) := by
    rw [reconstructedPosition_cutoff j μ G l (fun _ => t) frame strength
      hl.differentiableAt (differentiableAt_const t),lz,zero_smul,zero_add,
      ← normalSynthesisMap_cutoff,cutoffStress_eq_mixed,hl.fderiv]
  have negmix (t : X) : mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X (-t)) =
      -mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X t) := by
    ext q
    simp [mixedStressCovector_apply]
  have hr := one (-(B y))
  rw [negmix,map_neg] at hr
  apply Prod.ext
  · have heq : (fun u => ((0 : ℝ) • (fderiv ℝ A y - ((innerSL ℝ) y).smulRight (A y)) - ξ.smulRight (B y)) (u - z)) =
        (fun u => ξ (u - z) • -B y) := by
      funext u; simp [ContinuousLinearMap.smulRight_apply, smul_neg]
    dsimp only [primaryReconstructedAmplitudes]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_smul, zero_add, add_zero, heq]
    exact hr
  · have heq : (fun u => ((0 : ℝ) • (fderiv ℝ B y - ((innerSL ℝ) y).smulRight (B y)) + ξ.smulRight (A y)) (u - z)) =
        (fun u => ξ (u - z) • A y) := by
      funext u; simp [ContinuousLinearMap.smulRight_apply]
    dsimp only [primaryReconstructedAmplitudes]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_smul, zero_add, add_zero, heq]
    exact one (A y)

/-- The zero-width Hermitian kernel of the actual reconstructed amplitudes.
The quarter rotation of the two normal lifts preserves their squared norm
sum; no identity of the individual positions is inferred from this equality. -/
theorem primaryReconstructedAmplitudes_zero_kernel (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (ξ : X →L[ℝ] ℝ) (A B : X → X) (z y u v : X) :
    let T := normalSynthesisMap j μ G frame strength z
    let V := primaryReconstructedAmplitudes j μ G frame strength ξ A B z 0
    GaussianPrimary.kernel ξ (fun q => (V q).1) (fun q => (V q).2) 0 y u v =
      (1/2 : ℝ) * Real.exp (-‖y‖^2) *
        (‖T (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X (A y)))‖^2 +
          ‖T (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X (B y)))‖^2) * ξ u * ξ v := by
  intro T V
  have pair := primaryReconstructedAmplitudes_zero j μ G frame strength ξ A B z y
  have hr := congrArg Prod.fst pair
  have hi := congrArg Prod.snd pair
  change (V y).1 = -T (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X (B y))) at hr
  change (V y).2 = T (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X (A y))) at hi
  rw [GaussianPrimary.zero_width,hr,hi,norm_neg]
  ring

/-- At zero physical wave parameter only the retained native column contributes.
The cutoff and anisotropic damping are evaluated at the same offset as the
reconstructed Hermitian kernel. -/
theorem finitePrimaryReconstructed_kernel_zero (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X)
    (b : Fin 2 → StrongDual ℝ X) («prefix» : List (Fin n → MvPolynomial (Fin n) ℂ))
    (χ : X → ℝ) (ρ : ℝ) (z y u v : X) :
    let fs := «prefix» ++ [rankOne (nativeRightColumn b) (1 : MvPolynomial (Fin n) ℂ)]
    let AB := finitePrimaryCovectorAmplitudes H hs hp χ ρ 0 fs
    let V := primaryReconstructedAmplitudes j μ G frame strength ξ AB.1 AB.2 z 0
    let T := normalSynthesisMap j μ G frame strength z
    let g := fun i : Fin 2 => T (mixedStressCovector j ξ (b i))
    GaussianPrimary.kernel ξ (fun q => (V q).1) (fun q => (V q).2) 0 y u v =
      (1/2 : ℝ) * (χ (ρ • y))^2 * Real.exp (-(primaryHessian H y y).im) *
        (‖g 0‖^2 + ‖g 1‖^2) * ξ u * ξ v := by
  intro fs AB V T g
  let W := physicalCoframe H hs hp
  let h := primaryHessian H y y
  let arg : ℂ := ((‖y‖^2 / 2 : ℝ) : ℂ) + Complex.I * (h / 2)
  let s : ℂ := (χ (ρ • y) : ℂ) * Complex.exp arg
  let seed := rankOne (nativeRightColumn b) (1 : MvPolynomial (Fin n) ℂ)
  let evalColumn (i : Fin n) (f : Fin n → MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.eval (fun l => ((Real.sqrt 2 • W y) l : ℂ)) (f i)
  have wave (i : Fin n) (pre : List (Fin n → MvPolynomial (Fin n) ℂ)) :
      waveValue (0 : ℂ) (evalColumn i) (pre ++ [seed]) = nativeRightColumn b i := by
    induction pre with
    | nil => simp [waveValue,evalColumn,seed,rankOne]
    | cons a pre ih =>
      have nonempty : (pre ++ [seed]).length ≠ 0 := by simp
      rw [List.cons_append,waveValue,zero_pow nonempty,zero_smul,zero_add,ih]
  let Z := finitePrimaryRelativeColumn H W χ ρ 0 fs
  have col (i : Fin n) : Z y i = s * nativeRightColumn b i := by
    change s * waveValue (0 : ℂ) (evalColumn i) («prefix» ++ [seed]) = _
    rw [wave i «prefix»]
  let r := fun i : Fin 2 => (InnerProductSpace.toDual ℝ X).symm (b i)
  have coord (i : Fin 2) (l : Fin n) : r i l = b i (EuclideanSpace.basisFun (Fin n) ℝ l) :=
    (EuclideanSpace.inner_basisFun_real (Fin n) (r i) l).symm.trans InnerProductSpace.toDual_symm_apply
  have ar : AB.1 y = s.re • r 0 - s.im • r 1 := by
    ext l
    change primaryRealPart Z y l = s.re * r 0 l - s.im * r 1 l
    rw [primaryRealPart,primaryRealCovector_eq]
    change (Z y l).re = _
    rw [col l,Complex.mul_re,(nativeRightColumn_parts b l).1,(nativeRightColumn_parts b l).2,
      coord 0 l,coord 1 l]
  have ai : AB.2 y = s.im • r 0 + s.re • r 1 := by
    ext l
    change primaryImagPart Z y l = s.im * r 0 l + s.re * r 1 l
    rw [primaryImagPart,primaryRealCovector_eq]
    change (Z y l).im = _
    simp only [col l,Complex.mul_im,(nativeRightColumn_parts b l).1,(nativeRightColumn_parts b l).2,
      coord 0 l,coord 1 l,add_comm]
  let flat := (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
  let K : X →L[ℝ] Y := T.comp (((ContinuousLinearMap.compL ℝ S X ℝ) ξ).comp
    ((contractionKernelCovectorOperator j.toLinearMap).comp flat))
  have ground (i : Fin 2) : K (r i) = g i := by
    change T (mixedStressCovector j ξ
      ((InnerProductSpace.toDual ℝ X) ((InnerProductSpace.toDual ℝ X).symm (b i)))) = _
    rw [(InnerProductSpace.toDual ℝ X).apply_symm_apply]
  have gram : ‖K (AB.1 y)‖^2 + ‖K (AB.2 y)‖^2 =
      ‖s‖^2 * (‖g 0‖^2 + ‖g 1‖^2) := by
    have scalar : ‖s‖^2 = s.re^2 + s.im^2 := by
      linarith only [Complex.sq_norm_sub_sq_re s]
    rw [scalar]
    simp only [ar,ai,map_sub,map_add,map_smul,ground,← real_inner_self_eq_norm_sq,
      inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    ring
  have realArg : arg.re = (‖y‖^2 - h.im) / 2 := by
    change (((‖y‖^2 / 2 : ℝ) : ℂ) + Complex.I*(h/2)).re = _
    rw [Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.div_ofNat_im]
    ring
  have damping : Real.exp (-‖y‖^2) * ‖s‖^2 =
      (χ (ρ • y))^2 * Real.exp (-h.im) := by
    have dexp : Real.exp (-‖y‖^2) * Real.exp arg.re ^ 2 = Real.exp (-h.im) := by
      rw [realArg,pow_two (Real.exp _),← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    calc
      _ = (χ (ρ • y))^2 * (Real.exp (-‖y‖^2) * Real.exp arg.re ^ 2) := by
        simp only [s,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_exp]
        ring
      _ = _ := by rw [dexp]
  calc
    _ = (1/2 : ℝ) * Real.exp (-‖y‖^2) *
        (‖K (AB.1 y)‖^2 + ‖K (AB.2 y)‖^2) * ξ u * ξ v :=
      primaryReconstructedAmplitudes_zero_kernel j μ G frame strength ξ AB.1 AB.2 z y u v
    _ = (1/2 : ℝ) * (Real.exp (-‖y‖^2) * ‖s‖^2) *
        (‖g 0‖^2 + ‖g 1‖^2) * ξ u * ξ v := by rw [gram]; ring
    _ = _ := by rw [damping]; ring

/-- Evaluating the normalized coefficient history at `t` gives both physical
covector amplitudes at width `t * b`, including either parameter equal to zero. -/
theorem finitePrimaryCovectorAmplitudes_normalizeHistory {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) (χ : E n → ℝ) (ρ t b : ℝ)
    (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) :
    finitePrimaryCovectorAmplitudes H hs hp χ ρ t (normalizeHistory (b : ℂ) vs) =
      finitePrimaryCovectorAmplitudes H hs hp χ ρ (t * b) vs := by
  let W := physicalCoframe H hs hp
  have col : finitePrimaryRelativeColumn H W χ ρ t (normalizeHistory (b : ℂ) vs) =
      finitePrimaryRelativeColumn H W χ ρ (t * b) vs := by
    funext y i
    let read (f : Fin n → MvPolynomial (Fin n) ℂ) :=
      MvPolynomial.eval (fun l => ((Real.sqrt 2 • W y) l : ℂ)) (f i)
    have scale (a : ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) :
        read (a • f) = a * read f := by
      simp only [read, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    have evalWave (ws : List (Fin n → MvPolynomial (Fin n) ℂ)) :
        waveValue (t : ℂ) read (normalizeHistory (b : ℂ) ws) =
          waveValue ((t * b : ℝ) : ℂ) read ws := by
      induction ws with
      | nil => rfl
      | cons f rest ih =>
        simp only [normalizeHistory, waveValue, normalizeHistory_length, scale, ih]
        simp only [Complex.ofReal_mul, mul_pow, smul_eq_mul, mul_assoc]
    exact congrArg (fun v : ℂ => (χ (ρ • y) : ℂ) * Complex.exp
      (((‖y‖ ^ 2 / 2 : ℝ) : ℂ) + Complex.I * (primaryHessian H y y / 2)) * v) (evalWave vs)
  exact congrArg (fun Z : E n → Fin n → ℂ => (primaryRealPart Z, primaryImagPart Z)) col

/-- At a material center the two kernel polarizations of the finite primary
give the ground energy of the original normal frame. -/
theorem normalMeanChart_finitePrimary_kernel_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) (z : X) (hz : z ∈ «D».domain)
    (regular : ContDiffAt ℝ ∞ (F ∘ (e.symm : X → M)) z)
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X)
    (b : Fin 2 → StrongDual ℝ X)
    (hb : ∀ i, b i ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker)
    («prefix» : List (Fin n → MvPolynomial (Fin n) ℂ)) (χ : X → ℝ) (ρ : ℝ) (y u v : X) :
    let G := F ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (E k)
    let fs := «prefix» ++ [rankOne (nativeRightColumn b) (1 : MvPolynomial (Fin n) ℂ)]
    let AB := finitePrimaryCovectorAmplitudes H hs hp χ ρ 0 fs
    let V := primaryReconstructedAmplitudes «D».stress σ G «D».frame str ξ AB.1 AB.2 z 0
    GaussianPrimary.kernel ξ (fun q => (V q).1) (fun q => (V q).2) 0 y u v =
      (1/2 : ℝ) * (χ (ρ • y))^2 * Real.exp (-(primaryHessian H y y).im) *
        «D».groundEnergy z ξ (b 0) (b 1) * ξ u * ξ v := by
  intro G str fs AB V
  have row : «D».row z = physicalMaterialShapeRow «D».stress σ G «D».frame str z := by
    refine PhysicalRowReading.eq_material (B := «D».row) ?_ regular
    intro a b'
    simpa only [str, ContinuousLinearMap.comp_id, nativeSecondFormArray, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, PolarGap.firstJetNormal, G] using «D».shape z hz a b'
  let R := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have lift (i : Fin 2) : normalSynthesisMap «D».stress σ G «D».frame str z
      (mixedStressCovector «D».stress ξ (b i)) = «D».groundVector z ξ (b i) := by
    have nz : normedMixedStressPencil «D».stress («D».row z) ξ (b i) = 0 := hb i
    rw [normedMixedStressPencil_eq_mixedStressPencil «D».stress («D».row z) ξ] at nz
    have co := native_ground_row_metric «D».stress («D».row z) («D».onto z hz)
      R («D».metric z) (fun q hq => real_inner_self_pos.mpr hq) («D».positive z hz) ξ (b i) nz
    change «D».frame z ((InnerProductSpace.toDual ℝ (E k)).symm
      (metricRowCoefficient R (physicalMaterialShapeRow «D».stress σ G «D».frame str z)
        (mixedStressCovector «D».stress ξ (b i)))) =
      «D».frame z ((InnerProductSpace.toDual ℝ (E k)).symm
        (metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ (b i))))
    rw [← row, co]
  rw [NormalMeanChart.groundEnergy, ← lift 0, ← lift 1]
  exact finitePrimaryReconstructed_kernel_zero «D».stress σ G «D».frame str H hs hp ξ b «prefix» χ ρ z y u v

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
