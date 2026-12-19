import CriticalEmbedding.Feedback.MaterialHaarRoom
import CriticalEmbedding.Coefficients.PhysicalHermitePrimitive
import CriticalEmbedding.Coefficients.PhysicalHermiteWhitening
import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import CriticalEmbedding.Endpoint.FixedMomentSampling
import CriticalEmbedding.Correction.Phase1.AlgebraChecks

/-!
# Fast Self-Contained Ordinary Hermite Row Primitives (Cached-Only Imports)

Provides the local ordinary Hermite row operators, offset divided-difference remainders,
two-row whitened Schwartz inverse (`exists_slot_double_rows_rectangle`), and
`ordinaryReturnCovectors` stress decomposition directly from the pre-cached
`PhysicalHermitePrimitive`, `PhysicalHermiteWhitening`, `PhysicalHermiteSeminorm`,
`PhysicalHermiteTransport`, `RegisteredReturnCovectors`, and `Feedback.MaterialHaarRoom`
modules — without importing the un-cached `NativeSmoothedShapeElection` or
`NativeMeasuredSmoothedShape` files.

All declarations live either under `CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows`
or as `slot`-prefixed methods on `MaterialHaarRoom`, guaranteeing zero name collision if
merged alongside `NativeSmoothedShapeElection`.
-/

noncomputable section

open Set Function Filter MeasureTheory Module Matrix Manifold IsManifold LineDeriv
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace NNReal ENNReal
open scoped MatrixOrder ComplexOrder ComplexConjugate LineDeriv

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows

open CriticalEmbedding.Phase1 CriticalEmbedding.Convergence CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "axisₛ" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

/-! ## Part 1: Whitened Physical Ordinary Stress Rows -/

/-- The first-order differential operator on one physical row after the carrier
factor has been stripped. -/
def physicalOrdinaryStressRow (m : ℝ) (X F : Fin n → ℂ) (f : SchwartzMap Model ℂ) (x : Model) : ℂ :=
  (∑ i, X i * fderiv ℝ (f : Model → ℂ) x (axisₛ i)) -
    Complex.I * (m : ℂ) * (∑ i, F i * (x i : ℂ)) * f x

private theorem physical_chirp_direction (m : ℝ) (B : Model →L[ℝ] Model →L[ℝ] ℝ)
    (symmetric : ∀ u v, B u v = B v u) (e : Model ≃L[ℝ] Model) (f : SchwartzMap Model ℂ) (x v : Model) :
    let T := physicalSchwartzTransport m 0 B e (0 : Model)
    let phase := physicalSchwartzChirp m 0 B x
    fderiv ℝ (T f : Model → ℂ) x v =
      phase * (fderiv ℝ (f : Model → ℂ) (e x) (e v) + Complex.I * (m : ℂ) * (B x v : ℂ) * f (e x)) := by
  intro T phase
  have qb : HasFDerivAt (fun y : Model ↦ B y y) (B x + B.flip x) x := by
    convert! B.hasFDerivAt.clm_apply (hasFDerivAt_id x) using 1
  have flip : B.flip x = B x := ContinuousLinearMap.ext (fun w ↦ symmetric w x)
  have half : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * B y y) (B x) x := by
    convert (qb.const_smul (1 / 2 : ℝ)) using 1
    rw [flip, ← two_smul ℝ (B x), smul_smul]
    norm_num
  let C : Model →L[ℝ] ℂ := Complex.ofRealCLM.comp (B x)
  have hφ : HasFDerivAt (physicalSchwartzChirp m 0 B) (phase • ((Complex.I * (m : ℂ)) • C)) x := by
    have hh : HasFDerivAt (fun y : Model ↦ (((1 / 2 : ℝ) * B y y : ℝ) : ℂ)) C x :=
      Complex.ofRealCLM.hasFDerivAt.comp x half
    convert (hh.const_smul (Complex.I * (m : ℂ))).cexp using 1
    · funext y
      simp only [physicalSchwartzChirp, physicalRealPhase, _root_.zero_apply, zero_add,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      congr 1; ring
    · dsimp only [phase]
      simp only [physicalSchwartzChirp, physicalRealPhase, _root_.zero_apply, zero_add,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      congr 2; ring
  have composed : HasFDerivAt (fun y : Model ↦ f (e y))
      ((fderiv ℝ (f : Model → ℂ) (e x)).comp e.toContinuousLinearMap) x :=
    ((f.smooth'.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x
      e.toContinuousLinearMap.hasFDerivAt
  have eq : (T f : Model → ℂ) = physicalSchwartzChirp m 0 B * (fun y ↦ f (e y)) := by
    funext y; simp only [T, physicalSchwartzTransport_apply, sub_zero, Pi.mul_apply]
  rw [eq, (hφ.mul composed).fderiv]
  simp [C, phase, ContinuousLinearMap.comp_apply, smul_eq_mul]; ring

theorem physical_coordinate_expand (L : Model →L[ℝ] ℂ) (x : Model) :
    L x = ∑ i, (x i : ℂ) * L (axisₛ i) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h := congrArg L (b.sum_repr x)
  simpa [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, map_sum,
    map_smul, Complex.real_smul] using h.symm

private theorem physical_weighted_dot (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ)
    (r : ℝ) (e : Model ≃L[ℝ] Model) (read : ∀ u, e u = r • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S u)
    (L : Model →L[ℝ] ℂ) :
    ∑ i, v i * L (e (axisₛ i)) = (r : ℂ) * ∑ k, ((S.map Complex.ofRealHom) *ᵥ v) k * L (axisₛ k) := by
  have basis (i k : Fin n) : (e (axisₛ i)) k = r * S k i := by
    rw [read]
    change r * (S *ᵥ (Pi.single i 1)) k = _
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [physical_coordinate_expand L (e (axisₛ _)), basis, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem physical_mark_symmetric (H : Matrix (Fin n) (Fin n) ℂ)
    (symm : H.transpose = H) (part : ℂ →L[ℝ] ℝ) (u v : Model) :
    markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part u v =
      markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part v u := by
  apply congrArg part
  exact materialPhaseBilinear_symmetric H symm _ _

private theorem physical_whitening_inner (H : Matrix (Fin n) (Fin n) ℂ)
    (symm : H.transpose = H) (m : ℝ) (e : Model ≃L[ℝ] Model)
    (mass : ∀ v, ‖e v‖ ^ 2 = (2 * m) * markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v)
    (u v : Model) :
    inner ℝ (e u) (e v) = (2 * m) * markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u v := by
  have h := mass (u + v)
  simp only [map_add, _root_.add_apply, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right] at h
  have hu := mass u
  have hv := mass v
  rw [← real_inner_self_eq_norm_sq] at hu hv
  have hcomm : inner ℝ (e v) (e u) = inner ℝ (e u) (e v) := real_inner_comm (e u) (e v)
  rw [physical_mark_symmetric H symm Complex.imCLM v u] at h
  linarith only [hu, hv, h, hcomm]

private theorem physical_weighted_position (H : Matrix (Fin n) (Fin n) ℂ)
    (symmetric : H.transpose = H) (m : ℝ) (e : Model ≃L[ℝ] Model)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (read : ∀ u, e u = Real.sqrt (2 * m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S u)
    (energy : ∀ v, ‖e v‖ ^ 2 = (2 * m) * markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v)
    (v : Fin n → ℂ) (x : Model) :
    (Real.sqrt (2 * m) : ℂ) * (∑ k, ((S.map Complex.ofRealHom) *ᵥ v) k * ((e x k : ℝ) : ℂ)) =
      (2 * (m : ℂ)) * (∑ i, v i * ((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i) : ℝ) : ℂ)) := by
  let eval : Model →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (e x))
  have col (i : Fin n) : eval (axisₛ i) = ((e x i : ℝ) : ℂ) := by
    simp [eval, ContinuousLinearMap.comp_apply, EuclideanSpace.inner_single_right]
  have pair (i : Fin n) : eval (e (axisₛ i)) =
      2 * (m : ℂ) * ((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i) : ℝ) : ℂ) := by
    change ((inner ℝ (e x) (e (axisₛ i)) : ℝ) : ℂ) = _
    rw [physical_whitening_inner H symmetric m e energy]; push_cast; ring
  have sum := physical_weighted_dot S v (Real.sqrt (2 * m)) e read eval
  simp only [col, pair] at sum
  rw [← sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

private theorem physical_column_read (H : Matrix (Fin n) (Fin n) ℂ) (_symm : H.transpose = H)
    (X F : Matrix (Fin n) (Fin 2) ℂ) (matched : H * X = F) (j : Fin 2) (x : Model) :
    let B := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let Q := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    ∑ i, F i j * (x i : ℂ) =
      (∑ k, X k j * (B x (axisₛ k) : ℂ)) + Complex.I * (∑ k, X k j * (Q x (axisₛ k) : ℂ)) := by
  intro B Q
  have hval (k : Fin n) : ((B x (axisₛ k) : ℝ) : ℂ) + Complex.I * ((Q x (axisₛ k) : ℝ) : ℂ) =
      ∑ i, (x i : ℂ) * H i k := by
    rw [show B x (axisₛ k) = (materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).re from rfl,
      show Q x (axisₛ k) = (materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).im from rfl,
      mul_comm Complex.I, Complex.re_add_im, materialPhaseBilinear_apply]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite]
  rw [← matched, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [show ∀ k : Fin n, X k j * (B x (axisₛ k) : ℂ) + Complex.I * (X k j * (Q x (axisₛ k) : ℂ)) =
      X k j * ((B x (axisₛ k) : ℂ) + Complex.I * (Q x (axisₛ k) : ℂ)) from fun _ ↦ by ring,
    hval, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))

private theorem physical_row_value (m : ℝ) (a : Fin n → ℂ) (f : SchwartzMap Model ℂ) (x : Model) (up : Bool) :
    let b := fun i ↦ if up then conj (a i) else a i
    let sign : ℂ := if up then -1 else 1
    physicalSchwartzRow m a up f x = (Real.sqrt (2 * m) : ℂ) *
      ((∑ i, b i * (x i : ℂ)) * f x / 2 + sign * (∑ i, b i * fderiv ℝ (f : Model → ℂ) x (axisₛ i))) := by
  intro b sign
  have mulX (i : Fin n) : (SchwartzMap.smulLeftCLM ℂ (fun z : Model ↦ (z i : ℂ) / 2) f) x =
      ((x i : ℂ) / 2) * f x := physicalGaussianHalfCoordinate_apply i f x
  have lineD (i : Fin n) :
      ((LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (axisₛ i)) f) x =
        fderiv ℝ (f : Model → ℂ) x (axisₛ i) := by
    change (∂_{axisₛ i} f) x = _
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  cases up <;>
    simp only [physicalSchwartzRow, b, sign, ite_false, ite_true, Bool.false_eq_true,
      _root_.smul_apply, _root_.sum_apply, _root_.add_apply, _root_.sub_apply,
      smul_eq_mul, lineD, mulX]
  all_goals
    congr 1
    simp only [Finset.sum_mul, div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Conjugate the annihilation and creation operators on the same physical Schwartz field. -/
theorem physical_ordinary_whitened_rows
    (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (X F : Matrix (Fin n) (Fin 2) ℂ) (matched : H * X = F)
    (m : ℝ) (e : Model ≃L[ℝ] Model) (S : Matrix (Fin n) (Fin n) ℝ)
    (read : ∀ u, e u = Real.sqrt (2 * m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S u)
    (energy : ∀ u, ‖e u‖ ^ 2 = (2 * m) * markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (j : Fin 2) (f : SchwartzMap Model ℂ) (x : Model) :
    let U := S.map Complex.ofRealHom * X
    let B := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let T := physicalSchwartzTransport m 0 B e (0 : Model)
    T (physicalSchwartzRow m (U.col j) false f) x = physicalOrdinaryStressRow m (X.col j) (F.col j) (T f) x ∧
    T (physicalSchwartzRow m (U.col j) true f) x = -physicalOrdinaryStressRow m (fun i ↦ conj (X i j))
      (fun i ↦ conj (F i j)) (T f) x := by
  intro U B T
  let Q := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  let R := Real.sqrt (2 * m)
  let phase := physicalSchwartzChirp m 0 B x
  let atX := f (e x)
  let Du := fun i ↦ fderiv ℝ (f : Model → ℂ) (e x) (axisₛ i)
  let Dt := fun i ↦ fderiv ℝ (T f : Model → ℂ) x (axisₛ i)
  let sum (a b : Fin n → ℂ) : ℂ := ∑ i, a i * b i
  let y₀ := fun i : Fin n ↦ (x i : ℂ)
  let y₁ := fun i : Fin n ↦ (e x i : ℂ)
  let qr := fun i : Fin n ↦ (B x (axisₛ i) : ℂ)
  let qi := fun i : Fin n ↦ (Q x (axisₛ i) : ℂ)
  let a := X.col j
  let c := F.col j
  let b := U.col j
  have transform (v : Fin n → ℂ) : sum v Dt =
      phase * ((R : ℂ) * sum ((S.map Complex.ofRealHom) *ᵥ v) Du +
        Complex.I * (m : ℂ) * sum v qr * atX) := by
    have deriv := fun i : Fin n ↦ physical_chirp_direction m B (physical_mark_symmetric H symm _) e f x (axisₛ i)
    have expanded : sum v Dt = phase * ((∑ i, v i * fderiv ℝ (f : Model → ℂ) (e x) (e (axisₛ i))) +
        Complex.I * (m : ℂ) * sum v qr * atX) := by
      dsimp only [sum, Dt, atX, phase, qr, T]
      simp_rw [deriv]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [expanded, physical_weighted_dot S v R e read]
  have mulY (v : Fin n → ℂ) :
      (R : ℂ) * sum ((S.map Complex.ofRealHom) *ᵥ v) y₁ = 2 * (m : ℂ) * sum v qi :=
    physical_weighted_position H symm m e S read energy v x
  have normal : sum c y₀ = sum a qr + Complex.I * sum a qi := physical_column_read H symm X F matched j x
  let starVec := fun v : Fin n → ℂ ↦ fun i ↦ conj (v i)
  have starReal (v : Fin n → ℂ) (v₀ : Fin n → ℝ) :
      conj (sum v (fun i ↦ (v₀ i : ℂ))) = sum (starVec v) (fun i ↦ (v₀ i : ℂ)) := by
    simp [sum, starVec, map_sum]
  have conjugate : sum (starVec c) y₀ = sum (starVec a) qr - Complex.I * sum (starVec a) qi := by
    have v := congrArg (starRingEnd ℂ) normal
    change conj (sum c y₀) = _ at v
    simpa only [map_add, map_mul, Complex.conj_I, y₀, qr, qi, starReal, neg_mul, sub_eq_add_neg] using v
  have mb : (S.map Complex.ofRealHom) *ᵥ a = b := rfl
  have mc : (S.map Complex.ofRealHom) *ᵥ (starVec a) = starVec b := by
    ext i; simp [starVec, a, b, U, Matrix.col, Matrix.mulVec, Matrix.mul_apply, dotProduct, map_sum, mul_comm]
  have s₀ := transform a
  have s₁ := transform (starVec a)
  have m₀ := mulY a
  have m₁ := mulY (starVec a)
  rw [mb] at s₀ m₀
  rw [mc] at s₁ m₁
  have restored : T f x = phase * atX := by simp [T, phase, atX, physicalSchwartzTransport_apply]
  constructor
  · rw [physicalSchwartzTransport_apply, sub_zero, physical_row_value]
    change phase * ((R : ℂ) * (sum b y₁ * atX / 2 + 1 * sum b Du)) =
      sum a Dt - Complex.I * (m : ℂ) * sum c y₀ * (T f x)
    rw [restored, s₀, normal]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (phase * atX / 2) * m₀
  · rw [physicalSchwartzTransport_apply, sub_zero, physical_row_value]
    change phase * ((R : ℂ) * (sum (starVec b) y₁ * atX / 2 + -1 * sum (starVec b) Du)) =
      -(sum (starVec a) Dt - Complex.I * (m : ℂ) * sum (starVec c) y₀ * (T f x))
    rw [restored, s₁, conjugate]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (phase * atX / 2) * m₁

/-! ## Part 2: Offset Operators, Divided Differences & Stress Decomposition -/

/-- Package the frozen first-order readings as a Schwartz function on all kernel tests. -/
def ordinaryFullRow {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m : ℝ) (x f : Fin n → K →L[ℝ] ℂ) (A : SchwartzMap Model ℂ) :
    SchwartzMap Model (K →L[ℝ] ℂ) :=
  let attach := fun (L : K →L[ℝ] ℂ) ↦ SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight L)
  (∑ i, attach (x i) (∂_{EuclideanSpace.single i (1 : ℝ)} A)) -
    (Complex.I * (m : ℂ)) • ∑ i, attach (f i) (SchwartzMap.smulLeftCLM ℂ (fun y : Model ↦ (y i : ℂ)) A)

theorem ordinaryFullRow_read {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m : ℝ) (x f : Fin n → K →L[ℝ] ℂ) (A : SchwartzMap Model ℂ) (y : Model) (q : K) :
    ordinaryFullRow m x f A y q = physicalOrdinaryStressRow m (fun i ↦ x i q) (fun i ↦ f i q) A y := by
  have temp (i : Fin n) : (fun z : Model ↦ (z i : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  simp only [ordinaryFullRow, _root_.sum_apply, _root_.sub_apply, _root_.smul_apply,
    SchwartzMap.postcompCLM_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temp _), SchwartzMap.lineDerivOp_apply_eq_fderiv,
    smul_eq_mul, physicalOrdinaryStressRow]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- Complex position and covector columns for an arbitrary fixed kernel test. -/
def ordinaryColumnsOnKernel
    {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (basis : Basis (Fin n) ℝ Model) (C : S →L[ℝ] W) (dC : Model →L[ℝ] S →L[ℝ] W)
    (ξ : StrongDual ℝ Model) (b : Fin 2 → StrongDual ℝ Model) :
    (Fin n → C.ker →L[ℝ] ℂ) × (Fin n → C.ker →L[ℝ] ℂ) :=
  let x := fun (u : Fin 2) (i : Fin n) ↦
    ((basis.coord i).toContinuousLinearMap.comp
      (contractionKernelCovectorOperator stress.toLinearMap (b u))).comp C.ker.subtypeL
  let f := fun (u : Fin 2) (i : Fin n) ↦
    ((metricRowCoefficient metric C (mixedStressCovector stress ξ (b u))).comp
      (dC (basis i))).comp C.ker.subtypeL
  let combine := fun (a b : StrongDual ℝ C.ker) ↦
    Complex.ofRealCLM.comp a + Complex.I • Complex.ofRealCLM.comp b
  (fun i ↦ combine (x 0 i) (x 1 i), fun i ↦ combine (f 0 i) (f 1 i))

theorem ordinaryColumnsOnKernel_read
    {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (basis : Basis (Fin n) ℝ Model) (C : S →L[ℝ] W) (dC : Model →L[ℝ] S →L[ℝ] W)
    (ξ : StrongDual ℝ Model) (b : Fin 2 → StrongDual ℝ Model) (l : Fin 2 → S)
    (keep : ∀ i, l i ∈ C.ker) (i : Fin n) (k : Fin 2) :
    let columns := ordinaryColumnsOnKernel stress metric basis C dC ξ b
    let pair := nativePhysicalPair stress metric basis C dC ξ b l
    columns.1 i ⟨_, keep k⟩ = pair.1 i k ∧ columns.2 i ⟨_, keep k⟩ = pair.2 i k := by
  simp only [ordinaryColumnsOnKernel, nativePhysicalPair, openedRightTable, physicalRightColumns,
    Fintype.linearCombination_apply_single, one_smul, columnsOfRealImag, fullShapeJetTable,
    fullShapeJetTableFor]
  constructor <;> apply Complex.ext <;> simp

/-- First divided difference in the offset variable. -/
def materialFirstDifference {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℝ) (c : Model) (g : Model → F) (Y : Model) : F :=
  d⁻¹ • (g (c + d • Y) - g c)

/-- Second divided difference in the offset variable. -/
def materialSecondDifference {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℝ) (c : Model) (g : Model → F) (Y : Model) : F :=
  (d⁻¹) ^ 2 • (g (c + d • Y) - g c - d • fderiv ℝ g c Y)

/-- Complete modulated scalar operator in one physical row. -/
def ordinaryOffsetOperator (d m : ℝ) (c : Model) (A : Model → ℂ)
    (dir : Fin n → Model → ℂ) (Γ : Model → ℂ) (f : SchwartzMap Model ℂ) (Y : Model) : ℂ :=
  let x := c + d • Y
  Complex.I * (m : ℂ) / (d : ℂ) * A x * f Y +
    (∑ i, dir i x * fderiv ℝ (f : Model → ℂ) Y (axisₛ i)) + (d : ℂ) * Γ x * f Y

/-- Frozen first-order part of the offset operator. -/
def ordinaryOffsetFirst (m : ℝ) (c : Model) (A : Model → ℂ) (dir : Fin n → Model → ℂ)
    (f : SchwartzMap Model ℂ) (Y : Model) : ℂ :=
  Complex.I * (m : ℂ) * fderiv ℝ A c Y * f Y +
    ∑ i, dir i c * fderiv ℝ (f : Model → ℂ) Y (axisₛ i)

/-- Taylor remainder of the offset operator. -/
def ordinaryOffsetRemainder (d m : ℝ) (c : Model) (A : Model → ℂ) (dir : Fin n → Model → ℂ)
    (Γ : Model → ℂ) (f : SchwartzMap Model ℂ) (Y : Model) : ℂ :=
  (d : ℂ) * (Complex.I * (m : ℂ) * materialSecondDifference d c A Y * f Y +
    (∑ i, materialFirstDifference d c (dir i) Y * fderiv ℝ (f : Model → ℂ) Y (axisₛ i)) +
    Γ (c + d • Y) * f Y)

theorem ordinaryOffsetOperator_eq (d m : ℝ) (hd : d ≠ 0) (c : Model) (A : Model → ℂ)
    (dir : Fin n → Model → ℂ) (Γ : Model → ℂ) (f : SchwartzMap Model ℂ) (Y : Model) :
    ordinaryOffsetOperator d m c A dir Γ f Y =
      Complex.I * (m : ℂ) / (d : ℂ) * A c * f Y + ordinaryOffsetFirst m c A dir f Y +
        ordinaryOffsetRemainder d m c A dir Γ f Y := by
  have h : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have directions :
      ∑ i, dir i (c + d • Y) * fderiv ℝ (f : Model → ℂ) Y (axisₛ i) =
        (∑ i, dir i c * fderiv ℝ (f : Model → ℂ) Y (axisₛ i)) +
          (d : ℂ) * ∑ i, materialFirstDifference d c (dir i) Y * fderiv ℝ (f : Model → ℂ) Y (axisₛ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [materialFirstDifference, Complex.real_smul, Complex.ofReal_inv]
    field_simp
    ring
  simp only [ordinaryOffsetOperator, ordinaryOffsetFirst, ordinaryOffsetRemainder, materialSecondDifference,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, directions]
  field_simp
  ring

/-- Read one complex scalar times a fixed real right covector through the two real Levi-Civita
stresses of the original map. -/
def ordinaryColumnStrain {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
    [FiniteDimensional ℝ Vg]
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (β : StrongDual ℝ Model) (f : Model → ℂ) (x : Model) (t : Vg) : ℂ :=
  let e := (InnerProductSpace.toDual ℝ Model).symm β
  (homogeneousStress j G (fun y ↦ (f y).re • e) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ (f y).im • e) x t : ℂ)

private theorem ordinaryColumnStrain_read {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
    [FiniteDimensional ℝ Vg]
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (β : StrongDual ℝ Model) (f : Model → ℂ) (x : Model) (t : Vg)
    (hf : DifferentiableAt ℝ f x) :
    let e := (InnerProductSpace.toDual ℝ Model).symm β
    let v := contractionKernelCovectorOperator j.toLinearMap β t
    ordinaryColumnStrain j G β f x t =
      f x * (homogeneousStress j G (fun _ ↦ e) x t : ℂ) + fderiv ℝ f x v := by
  intro e v
  let re := fun y ↦ (f y).re
  let im := fun y ↦ (f y).im
  have dr := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have di := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have r := homogeneousStress_cutoff j G re (fun _ ↦ e) dr.differentiableAt (differentiableAt_const e)
  have h := homogeneousStress_cutoff j G im (fun _ ↦ e) di.differentiableAt (differentiableAt_const e)
  change (homogeneousStress j G (fun y ↦ re y • e) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ im y • e) x t : ℂ) = _
  rw [r, h, cutoffStress_eq_mixed, cutoffStress_eq_mixed]
  have realD : fderiv ℝ re x = Complex.reCLM.comp (fderiv ℝ f x) := dr.fderiv
  have imagD : fderiv ℝ im x = Complex.imCLM.comp (fderiv ℝ f x) := di.fderiv
  have sharp : InnerProductSpace.toDual ℝ Model e = β :=
    (InnerProductSpace.toDual ℝ Model).apply_symm_apply β
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    mixedStressCovector_apply, sharp, realD, imagD, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  apply Complex.ext <;> simp [re, im, v, Complex.mul_re, Complex.mul_im] <;> rfl

/-- Exact differentiation of one cut rescaled ordinary column with arbitrary carrier speed `m / d^2`. -/
theorem ordinaryOffsetOperator_cut_column {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
    [FiniteDimensional ℝ Vg]
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (ξ β : StrongDual ℝ Model) (k : Model → Vg)
    (c : Model) (d m : ℝ) (hd : d ≠ 0) (carrier : Model → ℂ)
    (χ : Model → ℝ) (f : SchwartzMap Model ℂ) (y : Model) :
    let x := c + d • y
    let z := fun p : Model ↦ d⁻¹ • (p - c)
    let packet := fun p ↦ (χ p : ℂ) * ((d : ℂ) * (carrier p * f (z p)))
    let symbol := fun p ↦ (mixedStressCovector j ξ β (k p) : ℂ)
    let dir := fun i p ↦ (mixedStressCovector j (EuclideanSpace.proj i) β (k p) : ℂ)
    let Γ := fun p ↦ (homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm β) p (k p) : ℂ)
    DifferentiableAt ℝ carrier x → DifferentiableAt ℝ χ x →
    (∀ v, fderiv ℝ carrier x v = Complex.I * (m : ℂ) / (d : ℂ) ^ 2 * carrier x * (ξ v : ℂ)) →
    ordinaryColumnStrain j G β packet x (k x) =
      carrier x * ((χ x : ℂ) * ordinaryOffsetOperator d m c symbol dir Γ f y +
        (d : ℂ) * f y * (mixedStressCovector j (fderiv ℝ χ x) β (k x) : ℂ)) := by
  intro x z packet symbol dir Γ phase cut speed
  let v := contractionKernelCovectorOperator j.toLinearMap β (k x)
  have hdz := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul d⁻¹
  have restored : z x = y := by simp [z, x, smul_smul, hd]
  have hprofile := (f.smooth'.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x hdz
  have hcut := Complex.ofRealCLM.hasFDerivAt.comp x cut.hasFDerivAt
  have hp := hcut.mul ((phase.hasFDerivAt.mul hprofile).const_mul (d : ℂ))
  have reg : DifferentiableAt ℝ packet x := hp.differentiableAt
  rw [ordinaryColumnStrain_read j G β packet x (k x) reg]
  have value : packet x = (χ x : ℂ) * ((d : ℂ) * (carrier x * f y)) := by
    simp only [packet, restored]
  have der := congrArg (fun L : Model →L[ℝ] ℂ ↦ L v) hp.fderiv
  change fderiv ℝ packet x v = _ at der
  change _ + fderiv ℝ packet x v = _
  rw [value, der]
  have read (i : Fin n) : dir i x = (v i : ℂ) := rfl
  have atx : d⁻¹ • (x - c) = y := restored
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
    id_eq, Pi.smul_apply, Pi.mul_apply, Function.comp_apply, atx, map_smul, Complex.real_smul,
    Complex.ofReal_inv]
  have htoFun : f.toFun = (f : Model → ℂ) := rfl
  rw [htoFun, speed v, physical_coordinate_expand (fderiv ℝ (f : Model → ℂ) y) v]
  change _ = carrier x * ((χ x : ℂ) * (Complex.I * (m : ℂ) / (d : ℂ) * (ξ v : ℂ) * f y +
    (∑ i, dir i x * fderiv ℝ (f : Model → ℂ) y (axisₛ i)) +
    (d : ℂ) * Γ x * f y) + (d : ℂ) * f y * (fderiv ℝ χ x v : ℂ))
  simp only [read]
  have dc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  field_simp [Γ, dc]
  ring

/-- Expand the stress of `ordinaryReturnCovectors` into the six actual columns. -/
theorem ordinaryReturnCovectors_stress_columns {Vg : Type*} [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (c : Model) (d : ℝ) (β : Fin 2 → StrongDual ℝ Model) (carrier : Model → ℂ)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    (χ : Model → ℝ) (x : Model) (t : Vg) (cut : DifferentiableAt ℝ χ x)
    (phase : DifferentiableAt ℝ carrier x) :
    let y := fun u : Model ↦ d⁻¹ • (u - c)
    let f := fun (P : SchwartzMap Model ℂ) u ↦ (χ u : ℂ) * ((d : ℂ) * (carrier u * P (y u)))
    let g := fun u ↦ (χ u : ℂ) * ((d : ℂ) ^ 2 * carrier u)
    let sharp := (InnerProductSpace.toDual ℝ Model).symm
    let E := fun (h : SchwartzMap Model (StrongDual ℝ Model)) u ↦ sharp (h (y u))
    let column := fun (s : Model → ℂ) (e : Model → Model) ↦
      (homogeneousStress j G (fun u ↦ (s u).re • e u) x t : ℂ) +
        Complex.I * (homogeneousStress j G (fun u ↦ (s u).im • e u) x t : ℂ)
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    (homogeneousStress j G (fun u ↦ χ u • (cov u).1) x t : ℂ) +
        Complex.I * (homogeneousStress j G (fun u ↦ χ u • (cov u).2) x t : ℂ) =
      (ordinaryColumnStrain j G (β 0) (f A) x t + Complex.I * ordinaryColumnStrain j G (β 1) (f A) x t) +
      (ordinaryColumnStrain j G (β 0) (f B) x t - Complex.I * ordinaryColumnStrain j G (β 1) (f B) x t) +
      (column g (E a) + Complex.I * column g (E b)) := by
  intro y f g sharp E column cov
  let scalar : Fin 6 → Model → ℂ := ![f A, fun u ↦ Complex.I * f A u, f B,
    fun u ↦ -Complex.I * f B u, g, fun u ↦ Complex.I * g u]
  let dir : Fin 6 → Model → Model := ![fun _ ↦ sharp (β 0), fun _ ↦ sharp (β 1),
    fun _ ↦ sharp (β 0), fun _ ↦ sharp (β 1), E a, E b]
  have regularY : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have hc := Complex.ofRealCLM.differentiableAt.comp x cut
  have hf (P : SchwartzMap Model ℂ) : DifferentiableAt ℝ (f P) x :=
    hc.mul ((phase.mul ((P.smooth'.comp regularY).differentiable (by simp) x)).const_mul _)
  have hg : DifferentiableAt ℝ g x := hc.mul (phase.const_mul _)
  have hs (i : Fin 6) : DifferentiableAt ℝ (scalar i) x := by
    fin_cases i <;> first | exact hf A | exact (hf A).const_mul _ | exact hf B |
      exact (hf B).const_mul _ | exact hg | exact hg.const_mul _
  have he (P : SchwartzMap Model (StrongDual ℝ Model)) : DifferentiableAt ℝ (E P) x :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      ((P.smooth'.comp regularY).differentiable (by simp) x)
  have hv (i : Fin 6) : DifferentiableAt ℝ (dir i) x := by
    fin_cases i <;> first | exact differentiableAt_const _ | exact he a | exact he b
  have quadrature (op : ℂ →L[ℝ] ℝ) (i : Fin 6) :
      DifferentiableAt ℝ (fun u ↦ op (scalar i u) • dir i u) x :=
    (op.differentiableAt.comp x (hs i)).smul (hv i)
  let sr := fun (i : Fin 6) u ↦ (scalar i u).re • dir i u
  let si := fun (i : Fin 6) u ↦ (scalar i u).im • dir i u
  have realEq : (fun u ↦ χ u • (cov u).1) = fun u ↦ ∑ i, sr i u := by
    funext u
    simp only [cov, ordinaryReturnCovectors, sr, scalar, dir, E, f, g, y, sharp, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, map_sub, map_add, map_smul, smul_add,
      smul_sub, smul_smul, zero_mul, one_mul, neg_zero, sub_zero, add_zero, zero_sub]
    module
  have imagEq : (fun u ↦ χ u • (cov u).2) = fun u ↦ ∑ i, si i u := by
    funext u
    simp only [cov, ordinaryReturnCovectors, si, scalar, dir, E, f, g, y, sharp, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, map_sub, map_add, map_smul, smul_add,
      smul_sub, smul_smul, zero_mul, one_mul, neg_zero, sub_zero, add_zero, zero_add]
    module
  have rsum := homogeneousStress_finset_sum j G Finset.univ sr x
    (fun i _ ↦ quadrature Complex.reCLM i)
  have isum := homogeneousStress_finset_sum j G Finset.univ si x
    (fun i _ ↦ quadrature Complex.imCLM i)
  rw [realEq, imagEq, rsum, isum]
  have neg (h : Model → Model) (dh : DifferentiableAt ℝ h x) :
      homogeneousStress j G (fun u ↦ -(h u)) x t = -homogeneousStress j G h x t := by
    have add := homogeneousStress_add j G h (fun u ↦ -(h u)) dh dh.neg
    simp only [add_neg_cancel, homogeneousStress_zero] at add
    have zero : homogeneousStress j G h x t + homogeneousStress j G (fun u ↦ -(h u)) x t = 0 :=
      (congrArg (fun L : StrongDual ℝ Vg ↦ L t) add).symm
    linarith only [zero]
  have sign (s : Model → ℂ) (e : Model → Model) (ss : DifferentiableAt ℝ s x) (se : DifferentiableAt ℝ e x) :
      homogeneousStress j G (fun u ↦ -(s u).im • e u) x t =
          -homogeneousStress j G (fun u ↦ (s u).im • e u) x t ∧
      homogeneousStress j G (fun u ↦ -(s u).re • e u) x t =
          -homogeneousStress j G (fun u ↦ (s u).re • e u) x t := by
    constructor
    · simpa only [neg_smul] using neg (fun u ↦ (s u).im • e u)
        ((Complex.imCLM.differentiableAt.comp x ss).smul se)
    · simpa only [neg_smul] using neg (fun u ↦ (s u).re • e u)
        ((Complex.reCLM.differentiableAt.comp x ss).smul se)
  let e₁ := fun _ : Model ↦ sharp (β 1)
  have nA := (sign (f A) e₁ (hf A) (differentiableAt_const _)).1
  have nB := (sign (f B) e₁ (hf B) (differentiableAt_const _)).2
  have nb := (sign g (E b) hg (he b)).1
  change homogeneousStress j G (fun u ↦ -((f A u).im) • sharp (β 1)) x t = _ at nA
  change homogeneousStress j G (fun u ↦ -((f B u).re) • sharp (β 1)) x t = _ at nB
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ, sr, si, scalar, dir, column, ordinaryColumnStrain,
      Complex.mul_re, Complex.mul_im] at nA nB nb ⊢ <;>
    linarith only [nA, nB, nb]

/-- Finite Schwartz rectangle used by one application of the offset remainder. -/
def ordinarySchwartzRectangle (n J : ℕ) (f : SchwartzMap (E n) ℂ) : ℝ :=
  2 ^ (J + 2) * ((Finset.Iic (J + 2, J + 1)).sup (schwartzSeminormFamily ℂ (E n) ℂ)) f

/-- Size of the two original creation and annihilation rows in Cartesian coordinates. -/
def ordinaryPhysicalRowPrice (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (2 * m) * ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖

end CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows

/-! ## Part 3: `slot`-Prefixed `MaterialHaarRoom` Accessors & Two-Row Hermite Inverse -/

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 CriticalEmbedding.Convergence CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows

section SlotMaterialHaarRoom

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
  {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {F₁ : M → CriticalEmbedding.E (criticalDim n)} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "axisₛ" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

/-- The spectral ratio evaluated at one slot of a `MaterialHaarRoom` (definitionally identical
to `MaterialHaarRoom.fieldRatio` in `NativeMeasuredSmoothedShape`). -/
def MaterialHaarRoom.slotFieldRatio (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (z : Model) (t : body (P.sheet j) (P.arity j)) : ℝ :=
  let field := P.original j
  let atMark := (z, field.offset z + P.samplingRadius • t.val)
  nativePhysicalRatio N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
    (field.frequency atMark) (field.angular.right atMark) (field.angular.left atMark)
    (field.angular.hessian atMark)

/-- Pointwise quadratic damping lower bound and real/imaginary Hessian norm caps at one slot
(strictly weaker than `PolynomialGaussianBounds` and free of `NativeMeasuredSmoothedShape`). -/
def MaterialHaarRoom.SlotHessianBounds (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (z : Model) (t : body (P.sheet j) (P.arity j)) (floor cap : ℝ) : Prop :=
  let field := P.original j
  let pt := (z, field.offset z + P.samplingRadius • t.val)
  let H := field.angular.hessian pt
  let imagH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
  (∀ u : Model, floor * ‖u‖ ^ 2 ≤ imagH u u) ∧ ‖imagH‖ ≤ cap ∧ ‖realH‖ ≤ cap

/-- Kernel coordinate equivalence at any center `c ∈ P.window` directly from `P.graph` and
`P.coordinates`. -/
def MaterialHaarRoom.slotKerEquiv (P : MaterialHaarRoom law body N₁ yc)
    (c : Model) (hc : c ∈ P.window) : (N₁.row c).ker ≃L[ℝ] Model :=
  (P.graph.fiberEquiv c (P.inGraph hc)).symm.trans P.coordinates

/-- First-order image of the two solved kernel columns, evaluated on the entire fixed kernel. -/
def MaterialHaarRoom.slotOrdinaryKernelAction (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : Model) (t : body (P.sheet j) (P.arity j)) (m : ℝ)
    (A B : SchwartzMap Model ℂ) : SchwartzMap Model ((N₁.row c).ker →L[ℝ] ℂ) :=
  let field := P.original j
  let p := (c, field.offset c + P.samplingRadius • t.val)
  let columns := ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) (field.frequency p) (field.angular.right p)
  ordinaryFullRow m columns.1 columns.2 A +
    ordinaryFullRow m (fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (columns.1 i))
      (fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (columns.2 i)) B

/-- The real symbol with both angular and displacement covectors frozen and moving kernel projection. -/
def MaterialHaarRoom.slotProjectedOrdinarySymbol (_P : MaterialHaarRoom law body N₁ yc)
    (c : Model) (ξ β : StrongDual ℝ Model) (q : (N₁.row c).ker) (z : Model) : ℝ :=
  mixedStressCovector N₁.stress ξ β (metricKernelProjection (N₁.metric z) (N₁.row z) q.val)

omit [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] in
/-- Differentiate `slotProjectedOrdinarySymbol` at the frozen center `c`. -/
theorem MaterialHaarRoom.slotProjectedOrdinarySymbol_jet (P : MaterialHaarRoom law body N₁ yc)
    (c : Model) (hc : c ∈ P.window) (ξ β : StrongDual ℝ Model) (q : (N₁.row c).ker) (v : Model) :
    P.slotProjectedOrdinarySymbol c ξ β q c = mixedStressPencil N₁.stress (N₁.row c) ξ β q ∧
    fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ β q) c v =
      -metricRowCoefficient (N₁.metric c) (N₁.row c) (mixedStressCovector N₁.stress ξ β)
        (fderiv ℝ N₁.row c v q.val) := by
  let projK := fun x ↦ metricKernelProjection (N₁.metric x) (N₁.row x)
  let read := mixedStressCovector N₁.stress ξ β
  let eval : ((Vg →L[ℝ] Vg) →L[ℝ] ℝ) := read.comp (ContinuousLinearMap.apply ℝ Vg q.val)
  have smooth : ContDiffAt ℝ ∞ projK c := (contDiffOn_metricKernelProjection N₁.metric N₁.row
    N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto).contDiffAt (N₁.openDomain.mem_nhds (P.inDomain hc))
  have hder := eval.hasFDerivAt.comp c ((smooth.differentiableAt (by simp)).hasFDerivAt)
  have exactProjection := fderiv_metricKernelProjection_apply_of_mem N₁.openDomain N₁.metric N₁.row
    (N₁.metricSmooth.of_le (by simp)) (N₁.rowSmooth.of_le (by simp)) N₁.positive N₁.onto
    (P.inDomain hc) v q.val q.property
  constructor
  · simp only [MaterialHaarRoom.slotProjectedOrdinarySymbol, metricKernelProjection_of_mem _ _ _ q.property]
    rfl
  · change fderiv ℝ (eval ∘ projK) c v = _
    rw [hder.fderiv]
    change read (fderiv ℝ projK c v q.val) = _
    rw [exactProjection, map_neg]
    rfl

/-- The two real right covectors and sign-`±1` imaginary combination on the moving kernel section. -/
def MaterialHaarRoom.slotOrdinaryOffsetSymbols (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : Model) (t : body (P.sheet j) (P.arity j))
    (q : (N₁.row c).ker) (sign : ℝ) :
    (Model → ℂ) × (Fin n → Model → ℂ) × (Model → ℂ) :=
  let field := P.original j
  let p := (c, field.offset c + P.samplingRadius • t.val)
  let β := field.angular.right p
  let read := fun (ζ : StrongDual ℝ Model) (x : Model) ↦
    (P.slotProjectedOrdinarySymbol c ζ (β 0) q x : ℂ) +
      Complex.I * (sign : ℂ) * (P.slotProjectedOrdinarySymbol c ζ (β 1) q x : ℂ)
  let metricStress := fun (u : Fin 2) (x : Model) ↦ homogeneousStress N₁.stress (F₁ ∘ chart.symm)
    (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm (β u)) x
    (metricKernelProjection (N₁.metric x) (N₁.row x) q.val)
  (read (field.frequency p), fun i ↦ read (EuclideanSpace.proj i),
    fun x ↦ (metricStress 0 x : ℂ) + Complex.I * (sign : ℂ) * (metricStress 1 x : ℂ))

omit [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] in
/-- On every kernel test the first-order part of the real projected operator equals the two-row
construction. -/
theorem MaterialHaarRoom.slotOrdinaryKernelAction_first (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (m : ℝ) (A B : SchwartzMap Model ℂ) (Y : Model) (q : (N₁.row c).ker) :
    let pos := P.slotOrdinaryOffsetSymbols j c t q 1
    let neg := P.slotOrdinaryOffsetSymbols j c t q (-1)
    P.slotOrdinaryKernelAction j c t m A B Y q =
      ordinaryOffsetFirst m c pos.1 pos.2.1 A Y + ordinaryOffsetFirst m c neg.1 neg.2.1 B Y ∧
    pos.1 c = 0 ∧ neg.1 c = 0 := by
  intro pos neg
  let field := P.original j
  let p := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency p
  let β := field.angular.right p
  let cols := ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c) ξ β
  let sym := fun (ζ : StrongDual ℝ Model) (u : Fin 2) ↦ P.slotProjectedOrdinarySymbol c ζ (β u) q
  have regular (u : Fin 2) : DifferentiableAt ℝ (sym ξ u) c := by
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    have reg : ContDiffAt ℝ ∞ proj c := (contDiffOn_metricKernelProjection _ _ N₁.metricSmooth
      N₁.rowSmooth N₁.positive N₁.onto).contDiffAt (N₁.openDomain.mem_nhds (P.inDomain hc))
    exact ((mixedStressCovector N₁.stress ξ (β u)).contDiff.contDiffAt.comp c
      (reg.clm_apply contDiffAt_const)).differentiableAt (by simp)
  let form (u : Fin 2) : Model →L[ℝ] ℝ :=
    (metricRowCoefficient (N₁.metric c) (N₁.row c) (mixedStressCovector N₁.stress ξ (β u))).comp
      ((ContinuousLinearMap.apply ℝ _ q.val).comp (fderiv ℝ N₁.row c))
  have der (u : Fin 2) : fderiv ℝ (sym ξ u) c = -form u := by
    ext v
    exact (P.slotProjectedOrdinarySymbol_jet c hc ξ (β u) q v).2
  have rowD (i : Fin n) : cols.1 i q = pos.2.1 i c ∧ conj (cols.1 i q) = neg.2.1 i c := by
    have h0 := (P.slotProjectedOrdinarySymbol_jet c hc (EuclideanSpace.proj i) (β 0) q 0).1
    have h1 := (P.slotProjectedOrdinarySymbol_jet c hc (EuclideanSpace.proj i) (β 1) q 0).1
    dsimp only [pos, neg, MaterialHaarRoom.slotOrdinaryOffsetSymbols]
    rw [h0, h1]
    simp only [cols, ordinaryColumnsOnKernel, std, mixedStressPencil_apply,
      field, p, β, ξ, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Submodule.coe_subtypeL, Submodule.subtype_apply, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, smul_eq_mul, Complex.ofReal_one, Complex.ofReal_neg,
      mul_one, mul_neg, neg_mul]
    exact ⟨rfl, rfl⟩
  let F : Model →L[ℝ] ℂ := Complex.ofRealCLM.comp (form 0) + Complex.I • Complex.ofRealCLM.comp (form 1)
  have readF (i : Fin n) : cols.2 i q = F (axisₛ i) := by
    simp [cols, F, form, ordinaryColumnsOnKernel, std, EuclideanSpace.basisFun_apply]
  have plus : fderiv ℝ pos.1 c Y = -F Y := by
    have hfun : pos.1 = (Complex.ofRealCLM ∘ sym ξ 0) + Complex.I • (Complex.ofRealCLM ∘ sym ξ 1) := by
      funext x
      simp [pos, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, p, ξ, β, sym]
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 0).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 1).hasFDerivAt).const_smul Complex.I)).fderiv
    rw [hfun, h]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, der, _root_.neg_apply, Complex.ofReal_neg,
      smul_eq_mul, F]
    ring
  have minus : fderiv ℝ neg.1 c Y = -conj (F Y) := by
    have hfun : neg.1 = (Complex.ofRealCLM ∘ sym ξ 0) - Complex.I • (Complex.ofRealCLM ∘ sym ξ 1) := by
      funext x
      simp [neg, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, p, ξ, β, sym, sub_eq_add_neg]
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 0).hasFDerivAt).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 1).hasFDerivAt).const_smul Complex.I)).fderiv
    rw [hfun, h]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, der, _root_.neg_apply, Complex.ofReal_neg,
      smul_eq_mul, F, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have vanish (u : Fin 2) : sym ξ u c = 0 := ((P.slotProjectedOrdinarySymbol_jet c hc ξ (β u) q 0).1).trans
    (DFunLike.congr_fun ((field.angular.physical p (field.inside c hc t)).1 u) q)
  refine ⟨?_, by simp [pos, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, p, ξ, β, sym, vanish],
             by simp [neg, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, p, ξ, β, sym, vanish]⟩
  let Fbar := Complex.conjCLE.toContinuousLinearMap.comp F
  have expanded := physical_coordinate_expand F Y
  have expandedBar := physical_coordinate_expand Fbar Y
  change ordinaryFullRow m cols.1 cols.2 A Y q +
    ordinaryFullRow m (fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (cols.1 i))
      (fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (cols.2 i)) B Y q = _
  rw [ordinaryFullRow_read, ordinaryFullRow_read]
  have xp : (fun i ↦ cols.1 i q) = fun i ↦ pos.2.1 i c := funext fun i ↦ (rowD i).1
  have xn : (fun i ↦ (Complex.conjCLE.toContinuousLinearMap.comp (cols.1 i)) q) = fun i ↦ neg.2.1 i c :=
    funext fun i ↦ (rowD i).2
  rw [xp, xn]
  have x1 : (∑ i, cols.2 i q * (Y i : ℂ)) = F Y := by
    rw [expanded]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [readF, mul_comm])
  have x2 : (∑ i, (Complex.conjCLE.toContinuousLinearMap.comp (cols.2 i)) q * (Y i : ℂ)) = conj (F Y) := by
    change (∑ i, conj (cols.2 i q) * (Y i : ℂ)) = Fbar Y
    rw [expandedBar]
    exact Finset.sum_congr rfl (fun i _ ↦ by dsimp only [Fbar]; simp [readF, mul_comm])
  simp only [physicalOrdinaryStressRow, ordinaryOffsetFirst, plus, minus, x1, x2]
  ring

omit [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] in
/-- Exact residual of the two actual kernel columns before pricing any Taylor remainder. -/
theorem MaterialHaarRoom.slot_two_column_offset_residual (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (m d : ℝ) (hd : 0 < d) (A B : SchwartzMap Model ℂ) (Y : Model) (q : (N₁.row c).ker) :
    let pos := P.slotOrdinaryOffsetSymbols j c t q 1
    let neg := P.slotOrdinaryOffsetSymbols j c t q (-1)
    ordinaryOffsetOperator d m c pos.1 pos.2.1 pos.2.2 A Y +
      ordinaryOffsetOperator d m c neg.1 neg.2.1 neg.2.2 B Y - P.slotOrdinaryKernelAction j c t m A B Y q =
        ordinaryOffsetRemainder d m c pos.1 pos.2.1 pos.2.2 A Y +
        ordinaryOffsetRemainder d m c neg.1 neg.2.1 neg.2.2 B Y := by
  intro pos neg
  obtain ⟨paid, pz, nz⟩ := P.slotOrdinaryKernelAction_first std j c hc t m A B Y q
  rw [ordinaryOffsetOperator_eq d m hd.ne', ordinaryOffsetOperator_eq d m hd.ne', paid, pz, nz]
  ring

/-- Exact error in the two first-order columns and complementary displacement after pulling out
the Fourier character. -/
def MaterialHaarRoom.slotOrdinaryDoubleKernelRemainder (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c y : Model) (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker)
    (d : ℝ) (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    (χ : Model → ℝ) : ℂ :=
  let x := c + d • y
  let field := P.original j
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
  let rem := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
    let sym := P.slotOrdinaryOffsetSymbols j c t q s
    ordinaryOffsetRemainder d 2 c sym.1 sym.2.1 sym.2.2 f y
  let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) k : ℂ) +
    Complex.I * (s : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) k : ℂ)
  let comp := fun (h : SchwartzMap Model (StrongDual ℝ Model)) ↦
    let e := fun u ↦ (InnerProductSpace.toDual ℝ Model).symm (h (d⁻¹ • (u - c)))
    (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (h y) (k - q.val) : ℂ) +
      (d : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : Model → M)) e x k : ℂ) +
        (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h y) k : ℂ))
  (χ x : ℂ) * (rem 1 A + rem (-1) B) + (d : ℂ) * (A y * cut 1 + B y * cut (-1)) + comp a + Complex.I * comp b

omit [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] in
/-- Diophantine separation floor at one slot of a `MaterialHaarRoom`. -/
theorem MaterialHaarRoom.slotPureDrawTransport (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (z : Model) (hz : z ∈ P.window)
    (t : body (P.sheet j) (P.arity j)) {ε₀ : ℝ} (positive : 0 < ε₀)
    (selected : Endpoint.SpectralSeparated (P.slotFieldRatio j z t) ε₀) :
    let field := P.original j
    let point := (z, field.offset z + P.samplingRadius • t.val)
    let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    let plus := spectralPlus (gramCross U) (gramDet U)
    let minus := spectralMinus (gramCross U) (gramDet U)
    minus < 0 ∧ (∀ a b : ℕ, |minus| * ε₀ / ((a : ℝ) + 1) ^ 2 ≤ |((a : ℝ) + 1) * plus + ((b : ℝ) + 1) * minus|) := by
  intro field point pair U plus minus
  have data := field.angular.physical point (field.inside z hz t)
  have gram : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram U).PosDef := gram.symm ▸ data.2.2.2.2.2.2.1
  have neg : minus < 0 := spectralMinus_neg (gramDet_pos_of_posDef U definite)
  have rate : P.slotFieldRatio j z t = plus / |minus| := rfl
  have floor := shiftedCurlFloor_of_diophantine positive neg rate selected
  exact ⟨neg, floor.1⟩

omit [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] in
/-- Polynomial curl inverse in physical `L²` at one slot. -/
theorem MaterialHaarRoom.slotPureDrawCurlL2 (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (z : Model) (hz : z ∈ P.window)
    (t : body (P.sheet j) (P.arity j)) {ε₀ : ℝ} (positive : 0 < ε₀)
    (selected : Endpoint.SpectralSeparated (P.slotFieldRatio j z t) ε₀) :
    let field := P.original j
    let point := (z, field.offset z + P.samplingRadius • t.val)
    let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    let minus := spectralMinus (gramCross U) (gramDet U)
    let Z := Real.sqrt ((Real.sqrt (2 * Real.pi)) ^ n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      (∀ p, (S p : Model → ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹ : ℝ) : ℂ) * MvPolynomial.eval (fun i ↦ (x i : ℂ)) p * (Real.exp (-‖x‖ ^ 2 / 4) : ℂ)) ∧
      ∀ D₀ : ℕ, ∀ m₀ : ℝ, 0 < m₀ → ∀ f : MvPolynomial (Fin n) ℂ, f.totalDegree ≤ D₀ →
        let solution := originalCurlInverse D₀ m₀ U f
        physicalRowCurl m₀ U solution = f ∧
          ‖S solution‖ ≤ (((D₀ + n : ℕ) : ℝ) + 1) ^ 2 / (m₀ * (|minus| * ε₀)) * ‖S f‖ := by
  classical
  intro field point pair U minus Z
  obtain ⟨S, original, cost⟩ := physical_hermite_original_curl_gap (n := n)
  refine ⟨S, original, ?_⟩
  have data := field.angular.physical point (field.inside z hz t)
  have gram : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram U).PosDef := gram.symm ▸ data.2.2.2.2.2.2.1
  have measured := P.slotPureDrawTransport j z hz t positive selected
  have strict : 0 < |minus| * ε₀ := mul_pos (abs_pos.mpr measured.1.ne) positive
  intro D₀ m₀ hm f hf solution
  let H := (((D₀ + n : ℕ) : ℝ) + 1) ^ 2
  have hH : 0 < H := by dsimp [H]; positivity
  let gap := |minus| * ε₀ / H
  have gapPos : 0 < gap := div_pos strict hH
  have reserve (i) (hi : i ≤ D₀ + n) (l) (_ : l ≤ D₀ + n) :
      gap ≤ |((i : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) + ((l : ℝ) + 1) * minus| := by
    have base : (i : ℝ) + 1 ≤ ((D₀ + n : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi 1
    have denom : ((i : ℝ) + 1) ^ 2 ≤ H := pow_le_pow_left₀ (by positivity) base 2
    exact (div_le_div_of_nonneg_left strict.le (by positivity) denom).trans (measured.2 i l)
  have paid := cost D₀ m₀ hm U definite gap gapPos reserve f ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf)
  have exactSolution := originalCurlInverse_spec D₀ m₀ hm U definite
    (fun i hi l hl ↦ abs_pos.mp (gapPos.trans_le
      (reserve i (by rw [Fintype.card_fin] at hi; exact hi) l (by rw [Fintype.card_fin] at hl; exact hl))))
    f ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf)
  refine ⟨exactSolution.2, ?_⟩
  have divBound : ‖S solution‖ ≤ ‖S f‖ / (m₀ * gap) :=
    (le_div_iff₀ (mul_pos hm gapPos)).mpr (by rw [mul_comm]; exact paid)
  calc
    ‖S solution‖ ≤ ‖S f‖ / (m₀ * gap) := divBound
    _ = H / (m₀ * (|minus| * ε₀)) * ‖S f‖ := by dsimp only [gap]; field_simp [hm.ne', strict.ne', hH.ne']

end SlotMaterialHaarRoom

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows

open MeasureTheory MvPolynomial
open CriticalEmbedding.Phase1 CriticalEmbedding.Convergence CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section SlotDoubleRowInverse

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "axisₛ" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

private def physicalOffsetOscillator :
    SchwartzMap Model ℂ →L[ℂ] SchwartzMap Model ℂ :=
  ContinuousLinearMap.id ℂ _ + ∑ i : Fin n,
    let X := SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i : ℂ) / 2)
    let V := lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (axisₛ i)
    (X - V).comp (X + V)

private theorem physicalOffsetOscillator_apply (f : SchwartzMap Model ℂ) :
    physicalOffsetOscillator f = physicalShiftedOscillator f := by
  simp only [physicalOffsetOscillator, physicalShiftedOscillator, _root_.add_apply,
    ContinuousLinearMap.id_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  rfl

private theorem exists_physical_offset_occupation_price (Q : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ B : HilbertBasis (Fin n → ℕ) ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure Model)),
      let Z := Real.sqrt ((Real.sqrt (2 * Real.pi)) ^ n)
      (∀ α, (B α : Model → ℂ) =ᵐ[volume] fun x ↦ ((Z⁻¹ : ℝ) : ℂ) *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) (tensorHermiteMode α) * (Real.exp (-‖x‖ ^ 2 / 4) : ℂ)) →
      ∀ f : SchwartzMap Model ℂ,
        ∑' α : Fin n → ℕ, ‖B.repr (f.toLp 2 volume) α‖ * physicalOccupationHeight α ^ Q ≤
          C * (s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let T := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Model)).comp
    (physicalOffsetOscillator (n := n) ^ (Q + 2 * n))
  let semin := (normSeminorm ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure Model))).comp T.toLinearMap
  have continuous : Continuous semin := continuous_norm.comp T.continuous
  obtain ⟨s, C, _, paid⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Model ℂ) semin continuous
  let weights := fun a : Fin n → ℕ ↦ (physicalOccupationHeight a ^ (2 * n))⁻¹
  have nonneg (a : Fin n → ℕ) : 0 ≤ weights a :=
    inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)
  have sumWeights := occupation_summable_inverse_height (n := n)
  refine ⟨s, (C : ℝ) * (∑' a, weights a), mul_nonneg C.property (tsum_nonneg nonneg), ?_⟩
  intro B Z original f
  have read (α : Fin n → ℕ) (u : SchwartzMap Model ℂ) :
      B.repr (u.toLp 2 volume) α = ((Z⁻¹ : ℝ) : ℂ) *
        physicalIntegralPair (physicalGaussianMode (tensorHermiteMode α)) u := by
    rw [B.repr_apply_apply, MeasureTheory.L2.inner_def, physicalIntegralPair_apply, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [original α, u.coeFn_toLp 2 volume] with x hx hu
    rw [hx, hu]
    simp only [physicalGaussianMode_apply, physicalPolynomialValue, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal, physical_hermite_eval_conj]
    ring
  have step (α : Fin n → ℕ) (u : SchwartzMap Model ℂ) :
      B.repr ((physicalOffsetOscillator u).toLp 2 volume) α =
        ((1 + ∑ i, α i : ℕ) : ℂ) * B.repr (u.toLp 2 volume) α := by
    rw [physicalOffsetOscillator_apply, read, read, physicalIntegralPair_number]
    ring
  have powers (J : ℕ) (α : Fin n → ℕ) :
      B.repr (((physicalOffsetOscillator (n := n) ^ J) f).toLp 2 volume) α =
        ((1 + ∑ i, α i : ℕ) : ℂ) ^ J * B.repr (f.toLp 2 volume) α := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [pow_succ']
      change B.repr ((physicalOffsetOscillator ((physicalOffsetOscillator (n := n) ^ J) f)).toLp 2 volume) α = _
      rw [step, ih, pow_succ]
      ring
  have major (α : Fin n → ℕ) :
      ‖B.repr (f.toLp 2 volume) α‖ * physicalOccupationHeight α ^ Q ≤ ‖T f‖ * weights α := by
    have height := zero_lt_one.trans_le (physicalOccupationHeight_one α)
    have coeff : ‖B.repr (T f) α‖ ≤ ‖T f‖ := by
      simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (B.repr (T f)) α
    change ‖B.repr (((physicalOffsetOscillator (n := n) ^ (Q + 2 * n)) f).toLp 2 volume) α‖ ≤ ‖T f‖ at coeff
    rw [powers, norm_mul, norm_pow] at coeff
    have base : ‖((1 + ∑ i, α i : ℕ) : ℂ)‖ = physicalOccupationHeight α := by
      rw [Complex.norm_natCast]; rfl
    rw [base, pow_add] at coeff
    change _ ≤ ‖T f‖ * (physicalOccupationHeight α ^ (2 * n))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos height _)]
    linarith only [coeff]
  have series := (sumWeights.mul_left ‖T f‖).of_nonneg_of_le
    (fun α ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one α)) _)) major
  have fee : ‖T f‖ ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := paid f
  calc
    _ ≤ ∑' α, ‖T f‖ * weights α := series.tsum_le_tsum major (sumWeights.mul_left _)
    _ = ‖T f‖ * ∑' α, weights α := tsum_mul_left
    _ ≤ _ := (mul_le_mul_of_nonneg_right fee (tsum_nonneg nonneg)).trans_eq (by ring)

private theorem exists_selected_ordinary_curl_rectangle
    {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε m : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.slotFieldRatio j z t) ε → 0 < m →
        let field := P.original j
        let point := (z, field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := m * (|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ f : SchwartzMap Model ℂ, ∃ u : SchwartzMap Model ℂ, physicalSchwartzRowCurl m U u = f ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l u ≤
            C k l / gap * ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let Z := Real.sqrt ((Real.sqrt (2 * Real.pi)) ^ n)
  let Z₀ := ((Z⁻¹ : ℝ) : ℂ)
  obtain ⟨B, original, weighted⟩ := physical_schwartz_hermite_weighted_squares (n := n)
  obtain ⟨S, _, model, _⟩ := physical_hermite_number_symmetric (n := n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((model (tensorHermiteMode α)).trans (original α).symm)
  choose R hR read using (fun k l ↦ physical_cut_seminorm_price B S same k l)
  choose s H hH source using (fun (k l : ℕ) ↦
    exists_physical_offset_occupation_price (n := n) (n + (n + k + l) + 2))
  refine ⟨s, fun k l ↦ ‖Z₀‖ * R k l * (n + 1 : ℝ) ^ 2 * H k l, fun k l ↦ by
    have := hR k l; have := hH k l; positivity, ?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε m hε selected hm field point pair U gap f
  have gapPositive : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr (P.slotPureDrawTransport j z hz t hε selected).1.ne) hε)
  obtain ⟨S₁, model₁, invert⟩ := P.slotPureDrawCurlL2 j z hz t hε selected
  have equalS : S₁ = S := LinearMap.ext (fun p ↦ Lp.ext ((model₁ p).trans (model p).symm))
  rw [equalS] at invert
  let inverse := fun α : Fin n → ℕ ↦ originalCurlInverse (∑ i, α i) m U (tensorHermiteMode α)
  let coef := fun α : Fin n → ℕ ↦ Z₀ * B.repr (f.toLp 2 volume) α
  let piece := fun α ↦ coef α • physicalGaussianMode (inverse α)
  have grade (α : Fin n → ℕ) : tensorHermiteMode α ∈ restrictTotalDegree (Fin n) ℂ (∑ i, α i) := by
    rw [← tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨α, Set.mem_ofPred.mpr le_rfl, rfl⟩
  have degree (α : Fin n → ℕ) : inverse α ∈ restrictTotalDegree (Fin n) ℂ (∑ i, α i) :=
    inverseAtPoles_preserves _ _ (physicalRowCurl_cut m hm.le U _) _ (grade α)
  have solve (α : Fin n → ℕ) : physicalRowCurl m U (inverse α) = tensorHermiteMode α ∧
      ‖S (inverse α)‖ ≤ (n + 1 : ℝ) ^ 2 / gap * physicalOccupationHeight α ^ 2 := by
    obtain ⟨eq, bill⟩ := invert (∑ i, α i) m hm (tensorHermiteMode α)
      ((mem_restrictTotalDegree _ _ _).mp (grade α))
    rw [same, B.orthonormal.norm_eq_one, mul_one] at bill
    have height : (((∑ i, α i) + n : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) * physicalOccupationHeight α := by
      dsimp [physicalOccupationHeight]; push_cast
      have hsum : (0 : ℝ) ≤ ∑ i, (α i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith [Nat.cast_nonneg (α := ℝ) n, hsum]
    refine ⟨eq, bill.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) height 2)
      gapPositive.le).trans_eq ?_)⟩
    rw [mul_pow]; ring
  have major (k' l' : ℕ) (E : ℝ) (hE : 0 ≤ E)
      (bound : ∀ N : ℕ, ∀ p : MvPolynomial (Fin n) ℂ, p ∈ restrictTotalDegree (Fin n) ℂ N →
        SchwartzMap.seminorm ℂ k' l' (physicalGaussianMode p) ≤ E * ((N : ℝ) + 1) ^ (n + (n + k' + l')) * ‖S p‖)
      (α : Fin n → ℕ) :
      SchwartzMap.seminorm ℂ k' l' (piece α) ≤
        (‖Z₀‖ * E * ((n + 1 : ℝ) ^ 2 / gap)) *
          (‖B.repr (f.toLp 2 volume) α‖ * physicalOccupationHeight α ^ (n + (n + k' + l') + 2)) := by
    have point := bound _ _ (degree α)
    have height : (((∑ i, α i : ℕ) : ℝ) + 1) = physicalOccupationHeight α := by
      simp [physicalOccupationHeight, add_comm]
    rw [height] at point
    change SchwartzMap.seminorm ℂ k' l' (coef α • physicalGaussianMode (inverse α)) ≤ _
    rw [map_smul_eq_mul, show ‖coef α‖ = _ from norm_mul Z₀ (B.repr (f.toLp 2 volume) α)]
    apply (mul_le_mul_of_nonneg_left (point.trans (mul_le_mul_of_nonneg_left (solve α).2
      (mul_nonneg hE (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one α)) _)))) (by positivity)).trans_eq
    rw [pow_add]; ring
  have rapid (q : ℕ) := physical_source_weighted_l1 B f
    (fun v ↦ by obtain ⟨g, h, _⟩ := weighted f v; exact ⟨g, h⟩) q
  have summed (k' l' : ℕ) : Summable (fun α ↦ SchwartzMap.seminorm ℂ k' l' (piece α)) := by
    obtain ⟨E, hE, price⟩ := physical_cut_seminorm_price B S same k' l'
    exact ((rapid _).mul_left _).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (major k' l' E hE price)
  obtain ⟨u, has, sem⟩ := physical_schwartz_hasSum piece summed
  refine ⟨u, ?_, ?_⟩
  · let proj := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Model)
    have basis (α : Fin n → ℕ) : proj (Z₀ • physicalCartesianMode α) = B α := by
      apply Lp.ext
      filter_upwards [(Z₀ • physicalCartesianMode α).coeFn_toLp 2 volume, original α] with x hx h
      change ((Z₀ • physicalCartesianMode α).toLp 2 volume : Model → ℂ) x = _
      rw [hx, h]
      simp [Z₀, Z, physicalCartesianMode, physicalGaussianMode_apply, physicalPolynomialValue, mul_assoc]
    have each (α : Fin n → ℕ) : proj (physicalSchwartzRowCurl m U (piece α)) =
        B.repr (f.toLp 2 volume) α • B α := by
      change proj (physicalSchwartzRowCurl m U (coef α • physicalGaussianMode (inverse α))) = _
      rw [map_smul, physicalSchwartzRowCurl_mode, (solve α).1, ← basis]
      simp only [map_smul, smul_smul]
      dsimp only [coef]; rw [mul_comm]
    have pass := (has.mapL (physicalSchwartzRowCurl m U)).mapL proj
    simp only [each] at pass
    exact SchwartzMap.injective_toLp 2 volume (pass.unique (B.hasSum_repr (f.toLp 2 volume)))
  · intro k l
    let E := ‖Z₀‖ * R k l * ((n + 1 : ℝ) ^ 2 / gap)
    have nonneg : 0 ≤ E := by have := hR k l; dsimp [E]; positivity
    have compare := (summed k l).tsum_le_tsum (major k l (R k l) (hR k l) (read k l)) ((rapid _).mul_left E)
    apply (sem k l).trans (compare.trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (source k l B original f) nonneg).trans_eq (by dsimp [E]; ring)

private theorem exists_ordinary_closed_primitive_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ w j, 0 ≤ C w j) ∧
      ∀ (m : ℝ), 0 < m → ∀ U : Matrix (Fin n) (Fin 2) ℂ, (twoColumnGram U).PosDef →
      ∀ h : Fin 2 → SchwartzMap Model ℂ,
        physicalSchwartzRow m (U.col 0) false (h 1) = physicalSchwartzRow m (U.col 1) false (h 0) →
        ∃ X : SchwartzMap Model ℂ, (∀ i, physicalSchwartzRow m (U.col i) false X = h i) ∧
          ∀ w j, SchwartzMap.seminorm ℂ w j X ≤
            C w j * ordinaryPrimitiveGramPrice m U *
              ∑ i : Fin 2, ((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) (h i) := by
  classical
  let Z := (((Real.sqrt ((Real.sqrt (2 * Real.pi)) ^ n))⁻¹ : ℝ) : ℂ)
  obtain ⟨B, original, weighted⟩ := physical_schwartz_hermite_weighted_squares (n := n)
  obtain ⟨S, inj, actual, _⟩ := physical_hermite_number_symmetric (n := n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((actual (tensorHermiteMode α)).trans (original α).symm)
  choose R hR shell using (fun w j ↦ physical_cut_seminorm_price B S same w j)
  choose s H hH source using (fun (w j : ℕ) ↦
    exists_physical_offset_occupation_price (n := n) (n + (n + w + j)))
  refine ⟨s, fun w j ↦ R w j * (2 : ℝ) ^ (n + (n + w + j)) * ‖Z‖ * H w j, fun w j ↦ by
    have := hR w j; have := hH w j; positivity, ?_⟩
  intro m hm U gram h compatible
  obtain ⟨X, read, _, paid⟩ := physical_schwartz_closed_row_primitive_measured B S inj original actual
    (fun f v ↦ by obtain ⟨g, hg, _⟩ := weighted f v; exact ⟨g, hg⟩) m hm U gram h compatible
  refine ⟨X, read, ?_⟩
  intro w j
  have gramFee : 0 ≤ ordinaryPrimitiveGramPrice m U := by
    dsimp [ordinaryPrimitiveGramPrice]; positivity
  have nonneg : 0 ≤ R w j * (2 : ℝ) ^ (n + (n + w + j)) * ordinaryPrimitiveGramPrice m U * ‖Z‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hR w j) (by positivity)) gramFee) (norm_nonneg _)
  have rows := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 2) _ ↦ source w j B original (h i))
  apply (paid w j (R w j) (hR w j) (shell w j)).trans
    ((mul_le_mul_of_nonneg_left rows nonneg).trans_eq ?_)
  rw [← Finset.mul_sum]
  ring

private theorem ordinary_physical_row_rectangle (s : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) (j : Fin 2) (adj : Bool) (f : SchwartzMap Model ℂ),
        (s.sup (schwartzSeminormFamily ℂ Model ℂ)) (physicalSchwartzRow m (U.col j) adj f) ≤
          ordinaryPhysicalRowPrice m U * A * (r.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let p := s.sup (schwartzSeminormFamily ℂ Model ℂ)
  have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ ↦
    (schwartz_withSeminorms ℂ Model ℂ).continuous_seminorm i
  let T := fun (b : Bool) (i : Fin n) ↦
    let X := SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i : ℂ) / 2)
    let d := lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (EuclideanSpace.single i (1 : ℝ))
    if b then X - d else X + d
  let q := (Finset.univ : Finset (Bool × Fin n)).sup
    (fun a ↦ p.comp (T a.1 a.2).toLinearMap)
  have hq : Continuous q := Seminorm.continuous_finsetSup fun a _ ↦ hp.comp (T a.1 a.2).continuous
  obtain ⟨r, A, _, cost⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Model ℂ) q hq
  refine ⟨r, A, A.property, ?_⟩
  intro m U j adj f
  let lam1 := fun k : Fin n ↦ if adj then starRingEnd ℂ (U k j) else U k j
  have factor (k : Fin n) : ‖lam1 k‖ = ‖U k j‖ := by cases adj <;> simp [lam1]
  have eqn : physicalSchwartzRow m (U.col j) adj f =
      (Real.sqrt (2 * m) : ℂ) • ∑ k : Fin n, lam1 k • T adj k f := by
    cases adj <;> simp [physicalSchwartzRow, lam1, T, _root_.sum_apply, Matrix.col]
  have component (k : Fin n) : p (T adj k f) ≤ q f :=
    Seminorm.le_finset_sup_apply (p := fun a : Bool × Fin n ↦ p.comp (T a.1 a.2).toLinearMap)
      (i := (adj, k)) (Finset.mem_univ _)
  let H := (r.sup (schwartzSeminormFamily ℂ Model ℂ)) f
  have price : q f ≤ (A : ℝ) * H := cost f
  have all : (∑ k : Fin n, ‖U k j‖) ≤ ∑ a : Fin 2, ∑ k : Fin n, ‖U k a‖ :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (U k a)) (Finset.mem_univ j)
  change p _ ≤ _
  rw [eqn, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2 * m) * ∑ k : Fin n, p (lam1 k • T adj k f) :=
      mul_le_mul_of_nonneg_left (Finset.map_sum_le_sum p _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * m) * ∑ k : Fin n, ‖U k j‖ * ((A : ℝ) * H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        rw [map_smul_eq_mul, factor]
        exact mul_le_mul_of_nonneg_left ((component k).trans price) (norm_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt (2 * m) * (∑ a : Fin 2, ∑ k : Fin n, ‖U k a‖)) * ((A : ℝ) * H) := by
      rw [← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right all
        (mul_nonneg A.property (apply_nonneg _ _))) (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [ordinaryPhysicalRowPrice, H]; ring

private theorem ordinary_collect_rectangle
    (s : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (hC : ∀ w j, 0 ≤ C w j)
    (out : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (u f : SchwartzMap Model ℂ) (c : ℝ), 0 ≤ c →
        (∀ w j, SchwartzMap.seminorm ℂ w j u ≤
          C w j * c * ((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) f) →
        (out.sup (schwartzSeminormFamily ℂ Model ℂ)) u ≤
          K * c * (r.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let r := out.biUnion fun q ↦ s q.1 q.2
  let K := ∑ q ∈ out, C q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ ↦ hC q.1 q.2
  refine ⟨r, K, hK, ?_⟩
  intro u f c hc bound
  apply Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg hK hc) (apply_nonneg _ _))
  intro i hi
  have hr : s i.1 i.2 ⊆ r := Finset.subset_biUnion_of_mem (fun q ↦ s q.1 q.2) hi
  have one : C i.1 i.2 ≤ K := Finset.single_le_sum (fun q _ ↦ hC q.1 q.2) hi
  exact (bound i.1 i.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right one hc)
    ((Finset.sup_mono hr : (s i.1 i.2).sup (schwartzSeminormFamily ℂ Model ℂ) ≤
      r.sup (schwartzSeminormFamily ℂ Model ℂ)) f) (apply_nonneg _ _) (mul_nonneg hK hc))

private theorem exists_selected_ordinary_pair_rectangle
    {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε m : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.slotFieldRatio j z t) ε → 0 < m →
        let field := P.original j
        let point := (z, field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := m * (|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ X Y : SchwartzMap Model ℂ,
          (∀ i, physicalSchwartzRow m (U.col i) false X - physicalSchwartzRow m (U.col i) true Y = g i) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l X + SchwartzMap.seminorm ℂ k l Y ≤
            C k l * (1 + ordinaryPrimitiveGramPrice m U) * (1 + ordinaryPhysicalRowPrice m U) ^ 2 * (1 + gap⁻¹) *
              ∑ i : Fin 2, ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  obtain ⟨sx, cx, hx, primitive⟩ := exists_ordinary_closed_primitive_rectangle (n := n)
  obtain ⟨sy, cy, hy, curl⟩ := exists_selected_ordinary_curl_rectangle (n := n) (M := M) (qFrame := qFrame) (Vg := Vg)
  choose ra ca hca adj using (fun k l ↦ ordinary_physical_row_rectangle (n := n) (sx k l))
  let out := fun k l ↦ insert (k, l) (ra k l)
  choose rc cc hcc collect using (fun k l ↦ ordinary_collect_rectangle (n := n) sy cy hy (out k l))
  choose rd cd hcd deriv using (fun k l ↦ ordinary_physical_row_rectangle (n := n) (rc k l))
  let rect := fun k l ↦ sx k l ∪ rd k l
  let C := fun k l ↦ cx k l * (1 + 2 * ca k l * cc k l * cd k l) + cc k l * cd k l
  refine ⟨rect, C, fun k l ↦ by
    have := hx k l; have := hca k l; have := hcc k l; have := hcd k l
    dsimp only [C]; positivity, ?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε m hε selected hm field point pair U gap g
  have gapPos : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr (P.slotPureDrawTransport j z hz t hε selected).1.ne) hε)
  let down := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) false
  let up := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) true
  let f := down 0 (g 1) - down 1 (g 0)
  obtain ⟨Y, hY, yCost⟩ := curl P j z hz t hε selected hm f
  change down 1 (up 0 Y) - down 0 (up 1 Y) = down 0 (g 1) - down 1 (g 0) at hY
  let h := fun i : Fin 2 ↦ g i + up i Y
  have closed : down 0 (h 1) = down 1 (h 0) := by
    dsimp only [h]; rw [map_add, map_add]
    have hY' : down 1 (up 0 Y) + down 1 (g 0) = down 0 (g 1) + down 0 (up 1 Y) :=
      sub_eq_sub_iff_add_eq_add.mp hY
    rw [add_comm] at hY'
    exact hY'.symm
  have data := field.angular.physical point (field.inside z hz t)
  have gram : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  obtain ⟨X, hX, xCost⟩ := primitive m hm U (gram.symm ▸ data.2.2.2.2.2.2.1) h closed
  refine ⟨X, Y, fun i ↦ by rw [hX i]; exact add_sub_cancel_right _ _, ?_⟩
  intro k l
  let L := ordinaryPhysicalRowPrice m U
  let G := ordinaryPrimitiveGramPrice m U
  let total := ∑ i : Fin 2, ((rect k l).sup p) (g i)
  let coeff := cc k l * gap⁻¹ * (L * cd k l)
  have hL : 0 ≤ L := by dsimp only [L, ordinaryPhysicalRowPrice]; positivity
  have hG : 0 ≤ G := by dsimp only [G, ordinaryPrimitiveGramPrice]; positivity
  have hg : 0 ≤ gap⁻¹ := inv_nonneg.mpr gapPos.le
  have ht : 0 ≤ total := Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  have hd (i : Fin 2) : ((rd k l).sup p) (g i) ≤ ((rect k l).sup p) (g i) :=
    (Finset.sup_mono Finset.subset_union_right : (rd k l).sup p ≤ (rect k l).sup p) (g i)
  have hs (i : Fin 2) : ((sx k l).sup p) (g i) ≤ ((rect k l).sup p) (g i) :=
    (Finset.sup_mono Finset.subset_union_left : (sx k l).sup p ≤ (rect k l).sup p) (g i)
  have fCost : ((rc k l).sup p) f ≤ (L * cd k l) * total := by
    apply (map_sub_le_add ((rc k l).sup p) (down 0 (g 1)) (down 1 (g 0))).trans
    have row (i j : Fin 2) : ((rc k l).sup p) (down i (g j)) ≤ L * cd k l * ((rect k l).sup p) (g j) :=
      (deriv k l m U i false (g j)).trans (mul_le_mul_of_nonneg_left (hd j) (mul_nonneg hL (hcd k l)))
    apply (add_le_add (row 0 1) (row 1 0)).trans_eq
    dsimp only [total]; rw [Fin.sum_univ_two]; ring
  have yPaid : ((out k l).sup p) Y ≤ coeff * total := by
    apply (collect k l Y f gap⁻¹ hg (fun a b ↦ by simpa only [div_eq_mul_inv] using yCost a b)).trans
    apply (mul_le_mul_of_nonneg_left fCost (mul_nonneg (hcc k l) hg)).trans_eq
    dsimp only [coeff]; ring
  have yRead : SchwartzMap.seminorm ℂ k l Y ≤ coeff * total :=
    (Seminorm.le_finset_sup_apply (p := p) (Finset.mem_insert_self (k, l) (ra k l))).trans yPaid
  have yAdj : ((ra k l).sup p) Y ≤ coeff * total :=
    ((Finset.sup_mono (Finset.subset_insert _ _) : (ra k l).sup p ≤ (out k l).sup p) Y).trans yPaid
  have hCost (i : Fin 2) : ((sx k l).sup p) (h i) ≤ ((rect k l).sup p) (g i) +
      L * ca k l * (coeff * total) := (map_add_le_add _ _ _).trans
    (add_le_add (hs i) ((adj k l m U i true Y).trans
      (mul_le_mul_of_nonneg_left yAdj (mul_nonneg hL (hca k l)))))
  have both : (∑ i : Fin 2, ((sx k l).sup p) (h i)) ≤ (1 + 2 * (L * ca k l) * coeff) * total := by
    apply (Finset.sum_le_sum (fun (i : Fin 2) _ ↦ hCost i)).trans_eq
    rw [Finset.sum_add_distrib]
    change total + (∑ _ : Fin 2, L * ca k l * (coeff * total)) = _
    rw [Fin.sum_univ_two]; ring
  have xBound := (xCost k l).trans (mul_le_mul_of_nonneg_left both (mul_nonneg (hx k l) hG))
  apply (add_le_add xBound yRead).trans
  calc
    _ = (cx k l * G * (1 + 2 * (L * ca k l) * coeff) + coeff) * total := by ring
    _ ≤ C k l * (1 + G) * (1 + L) ^ 2 * (1 + gap⁻¹) * total := by
      apply mul_le_mul_of_nonneg_right _ ht
      have hx₀ := hx k l
      have ha₀ := hca k l
      have hc₀ := hcc k l
      have hd₀ := hcd k l
      apply sub_nonneg.mp
      dsimp only [C, coeff]
      ring_nf
      positivity

private theorem ordinary_collect_pair_rectangle
    (s : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (hC : ∀ w j, 0 ≤ C w j)
    (out : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (X Y : SchwartzMap Model ℂ) (g : Fin 2 → SchwartzMap Model ℂ) (fee : ℝ), 0 ≤ fee →
        (∀ w j, SchwartzMap.seminorm ℂ w j X + SchwartzMap.seminorm ℂ w j Y ≤
          C w j * fee * ∑ i : Fin 2, ((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i)) →
        (out.sup (schwartzSeminormFamily ℂ Model ℂ)) X + (out.sup (schwartzSeminormFamily ℂ Model ℂ)) Y ≤
          K * fee * ∑ i : Fin 2, (r.sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  let r := out.biUnion fun q ↦ s q.1 q.2
  let K := ∑ q ∈ out, C q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ ↦ hC q.1 q.2
  refine ⟨r, 2 * K, by positivity, ?_⟩
  intro X Y g fee hfee bound
  let H := ∑ i : Fin 2, (r.sup p) (g i)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have terms (i : ℕ × ℕ) (hi : i ∈ out) : p i X + p i Y ≤ K * fee * H := by
    have one : C i.1 i.2 ≤ K := Finset.single_le_sum (fun q _ ↦ hC q.1 q.2) hi
    have incl : (s i.1 i.2).sup p ≤ r.sup p := Finset.sup_mono (Finset.subset_biUnion_of_mem (fun q ↦ s q.1 q.2) hi)
    exact (bound i.1 i.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right one hfee)
      (Finset.sum_le_sum fun j _ ↦ incl (g j)) (Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) (mul_nonneg hK hfee))
  have nonneg := mul_nonneg (mul_nonneg hK hfee) hH
  have XX := Seminorm.finset_sup_apply_le (p := p) (s := out) (x := X) nonneg
    (fun i hi ↦ (le_add_of_nonneg_right (apply_nonneg (p i) Y)).trans (terms i hi))
  have YY := Seminorm.finset_sup_apply_le (p := p) (s := out) (x := Y) nonneg
    (fun i hi ↦ (le_add_of_nonneg_left (apply_nonneg (p i) X)).trans (terms i hi))
  exact (add_le_add XX YY).trans_eq (by dsimp only [H]; ring)

private theorem ordinary_offset_real_complex_rectangle
    (s : Finset (ℕ × ℕ)) (f : SchwartzMap Model ℂ) :
    (s.sup (schwartzSeminormFamily ℝ Model ℂ)) f = (s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
  rfl

/-- Pre-state Schwartz inverse of the two-row physical ordinary Hermite equation at multiplicity 2,
requiring only the pointwise `SlotHessianBounds` `(floor, cap)` and spectral separation `ε`. -/
theorem exists_slot_double_rows_rectangle
    {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.slotFieldRatio j z t) ε →
        P.SlotHessianBounds j z t floor cap →
        let field := P.original j
        let point := (z, field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := 2 * (|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ A B : SchwartzMap Model ℂ,
          (∀ i y, physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
            physicalOrdinaryStressRow 2 (fun a ↦ conj (pair.1 a i)) (fun a ↦ conj (pair.2 a i)) B y = g i y) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
            C k l * (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 * (1 + gap⁻¹) *
              ∑ i : Fin 2, ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  let R := 2 + cap + Real.sqrt (2 * 2 * cap) + (Real.sqrt (2 * 2 * floor))⁻¹
  have nonnegR := inv_nonneg.mpr (Real.sqrt_nonneg (2 * 2 * floor))
  have sqR := Real.sqrt_nonneg (2 * 2 * cap)
  have big : 2 ≤ R :=
    le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right upper) sqR) nonnegR
  have one : 1 ≤ R := by linarith only [big]
  have hcap_le_R : cap ≤ R :=
    le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by norm_num)) sqR) nonnegR
  have hsq_le_R : Real.sqrt (2 * 2 * cap) ≤ R :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (add_nonneg (by norm_num) upper)) nonnegR
  have hinv_le_R : (Real.sqrt (2 * 2 * floor))⁻¹ ≤ R :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg (by norm_num) upper) sqR)
  choose lf cf hf forward using (fun k l ↦ physicalSchwartzTransport_uniform_prices (X := Model) R one k l)
  choose lb cb hb backward using (fun k l ↦ physicalSchwartzUntransport_centered_uniform_prices (X := Model) R one k l)
  obtain ⟨sp, cp, hp, pairSolve⟩ := exists_selected_ordinary_pair_rectangle (n := n) (M := M) (qFrame := qFrame) (Vg := Vg)
  choose s₁ c₁ h₁ middle using (fun k l ↦ ordinary_collect_pair_rectangle (n := n) sp cp hp (Finset.Iic (lf k l + k, l)))
  choose s₂ c₂ h₂ restore using (fun k l ↦ ordinary_collect_rectangle (n := n)
    (fun a b ↦ Finset.Iic (lb a b + a, b)) cb hb (s₁ k l))
  refine ⟨s₂, fun k l ↦ cf k l * c₁ k l * c₂ k l, fun k l ↦
    mul_nonneg (mul_nonneg (hf k l) (h₁ k l)) (h₂ k l), ?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε hε selected paid field point pair U gap g
  let H := field.angular.hessian point
  let S := CFC.sqrt (H.map Complex.im)
  let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
  let imagH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have data := field.angular.physical point (field.inside z hz t)
  obtain ⟨e, read, energy, columns, _⟩ := physical_packet_whitening H data.2.2.1 data.2.2.2.2.1 2 (by norm_num)
  obtain ⟨hfloor, capQ, capB⟩ := paid
  obtain ⟨he, hei⟩ := physical_whitening_norms imagH e 2 floor cap (by norm_num)
    lower upper energy hfloor capQ
  have fwd : ‖e.toContinuousLinearMap‖ ≤ R := he.trans hsq_le_R
  have bwd : ‖e.symm.toContinuousLinearMap‖ ≤ R := hei.trans hinv_le_R
  have parameters : ‖((2 : ℝ), (0 : StrongDual ℝ Model), realH, (0 : Model))‖ ≤ R := by
    have bound : ‖realH‖ ≤ R := capB.trans hcap_le_R
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), max_le_iff]
    exact ⟨big, ⟨by linarith only [big], ⟨bound, by linarith only [big]⟩⟩⟩
  let tr := physicalSchwartzTransport 2 0 realH e (0 : Model)
  let inv := physicalSchwartzUntransport 2 0 realH e (0 : Model)
  obtain ⟨X, Y, eqn, cost⟩ := pairSolve P j z hz t hε selected (m := 2) (by norm_num) (fun i ↦ inv (g i))
  refine ⟨tr X, tr Y, ?_, ?_⟩
  · intro i y
    have first (f : SchwartzMap Model ℂ) :=
      physical_ordinary_whitened_rows H data.2.2.1 pair.1 pair.2 data.2.2.2.1 2 e S read energy i f y
    have actual := congrArg (fun f : SchwartzMap Model ℂ ↦ tr f y) (eqn i)
    change tr (physicalSchwartzRow 2 (U.col i) false X - physicalSchwartzRow 2 (U.col i) true Y) y =
      tr (inv (g i)) y at actual
    have weighted : U = S.map Complex.ofRealHom * pair.1 := columns pair.1
    rw [weighted, map_sub, _root_.sub_apply] at actual
    change _ = physicalSchwartzTransport 2 0 realH e 0 (physicalSchwartzUntransport 2 0 realH e 0 (g i)) y at actual
    rw [physicalSchwartzTransport_untransport] at actual
    exact (by simpa only [tr, realH, (first X).1, (first Y).2, sub_neg_eq_add] using actual)
  · intro k l
    let fee := (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 * (1 + gap⁻¹)
    have gg : 0 ≤ gap⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hε.le))
    have gp : 0 ≤ ordinaryPrimitiveGramPrice 2 U := by dsimp only [ordinaryPrimitiveGramPrice]; positivity
    have hr : 0 ≤ ordinaryPhysicalRowPrice 2 U := by dsimp only [ordinaryPhysicalRowPrice]; positivity
    have nf : 0 ≤ fee := by dsimp only [fee]; positivity
    let sr := Finset.Iic (lf k l + k, l)
    have fCost (f : SchwartzMap Model ℂ) : SchwartzMap.seminorm ℂ k l (tr f) ≤ cf k l * (sr.sup p) f := by
      have h := forward k l 2 0 realH e 0 parameters fwd bwd f
      rw [ordinary_offset_real_complex_rectangle] at h
      change SchwartzMap.seminorm ℂ k l (tr f) ≤ _ at h
      exact h
    have iCost (i : Fin 2) : ((s₁ k l).sup p) (inv (g i)) ≤ c₂ k l * ((s₂ k l).sup p) (g i) := by
      have h := restore k l (inv (g i)) (g i) 1 (by norm_num) (fun a b ↦ by
        have o := backward a b 2 0 realH e parameters fwd bwd (g i)
        rw [ordinary_offset_real_complex_rectangle] at o
        change SchwartzMap.seminorm ℂ a b (inv (g i)) ≤ _ at o
        simpa only [mul_one] using o)
      simpa only [mul_one] using h
    have mid := middle k l X Y (fun i ↦ inv (g i)) fee nf (fun a b ↦ by
      simpa only [fee, mul_assoc] using cost a b)
    apply (add_le_add (fCost X) (fCost Y)).trans
    rw [← mul_add]
    apply (mul_le_mul_of_nonneg_left mid (hf k l)).trans
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 2) _ ↦ iCost i)
    rw [← Finset.mul_sum] at h
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (mul_nonneg (h₁ k l) nf)) (hf k l)).trans_eq
    dsimp only [fee]; ring

end SlotDoubleRowInverse

end CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
