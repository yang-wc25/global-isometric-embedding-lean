import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge
import CriticalEmbedding.Endpoint.NativeOrdinaryRecursionFamily

/-!
# Canonical Global Continuum Transport Menu & Quantitative Strain Bridge

Closes the global continuum transport layer for arbitrary purchased rooms without local
minor/pivot subcovers or existential room compactness:

1. **Section 1 — Canonical Global Smooth Carrier Right-Inverse (`canonicalCarrierRightInverse`)**:
   For any `M : Matrix κ ν ℂ` and `L : Matrix (Fin 2) κ ℂ` satisfying
   `M.mulVecLin.range = L.mulVecLin.ker` (delivered directly by `marked_ordinary_cokernel`),
   `H := M * Mᴴ + Lᴴ * L` is strictly positive definite Hermitian (`carrierCokernelGram_posDef`),
   so `R := Mᴴ * H⁻¹` is globally `ContDiffOn ℝ ∞` and satisfies
   `∀ y ∈ M.mulVecLin.range, M *ᵥ (R *ᵥ y) = y` everywhere — eliminating `probe`, `cols`,
   and minor nonvanishing completely (`canonical_transport_cancellations`,
   `canonical_whitened_material_smooth`).

2. **Section 2 — Global Smooth Kernel Graph on an Entire Purchased Room (`purchasedGlobalKernelGraph`)**:
   Whenever `‖N.row z - N.row x₀‖ * ‖metricRowRightInverse (N.metric x₀) (N.row x₀)‖ ≤ 1 / 2`
   on an open room `O ⊆ N.domain`, constructs an explicit `KernelAtlasChart N.row (N.row x₀).ker x₀`
   with `domain = O` (the entire room, no local shrinking!) together with its global smooth dual
   coordinate frame `purchasedGlobalKernelDual` on `O`.

3. **Section 3 — Exact `d = 0` Ground Agreement (`globalNativeTaylorMark_zero_ground`)**:
   Using `nativeTaylorMark_forward`, proves that at `h = 0` the `globalNativeTaylorMark`
   polynomial collapses identically (independently of `y`) to the `π/2`-rotated ground pair
   `(-N.groundVector z ξ (b 1), N.groundVector z ξ (b 0))`, preserving the exact Hermitian
   squared norm `‖R‖² + ‖B‖²` and `EnergyAgreement` with `groundPacket`.

4. **Section 4 — Global Continuum Transport Menu (`exists_global_room_transport_menu`)**:
   Combines Sections 1–3 on any open `Ω = O ×ˢ Ω_ang` with compact `K ⊆ Ω` to produce
   smooth `S`-order whitened transport columns `fs`, `NativeMaterialBuffer K Ω`, and
   `GrowingPrimaryMenu` (`globalNativeTaylorMark`) with exact `CoefficientsVanish` and
   `d = 0` ground agreement at every point of `K`.

5. **Section 5 — Quantitative `sourceProjection` (`linearStrain`) Bound**:
   Proves `canonical_transport_outer_metric_jet` and `global_transport_sourceProjection_jet`,
   binding the actual `GrowingPrimaryMenu` node's `sourceProjection` directly to
   `d² · (d / b)^S` via `PrimaryArrayPrice`, `exists_compact_native_cut_stress_price`,
   `fixedGaussian_joint_cutoff_projection`, `exists_nativeTaylor_material_lowered_price`,
   and `fixedGaussian_sourceProjection_at_joint_square_reserve`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold IsManifold Bundle Matrix MvPolynomial Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ComplexOrder MatrixOrder ComplexConjugate

namespace CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu

open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Phase1
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Canonical Global Smooth Carrier Right-Inverse -/

section CanonicalRightInverse

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- The Hermitian cokernel Gram matrix `M * Mᴴ + Lᴴ * L` on the row space `κ`. -/
def carrierCokernelGram (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) : Matrix κ κ ℂ :=
  M * M.conjTranspose + L.conjTranspose * L

/-- The canonical global smooth right-inverse `Mᴴ * (M * Mᴴ + Lᴴ * L)⁻¹` of `M` on `range M`. -/
def canonicalCarrierRightInverse (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) : Matrix ν κ ℂ :=
  M.conjTranspose * (carrierCokernelGram M L)⁻¹

omit [Fintype κ] [DecidableEq κ] [DecidableEq ν] in
theorem carrierCokernelGram_isHermitian (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) :
    (carrierCokernelGram M L).IsHermitian := by
  unfold carrierCokernelGram Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma star_dotProduct_mulVec_conjTranspose {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℂ) (u : a → ℂ) (v : b → ℂ) :
    dotProduct (star (A.conjTranspose *ᵥ u)) v = dotProduct (star u) (A *ᵥ v) := by
  have h1 : star (A.conjTranspose *ᵥ u) = (star u) ᵥ* A := by
    ext j
    simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, Matrix.dotProduct_mulVec]

private lemma star_dotProduct_self_re {a : Type*} [Fintype a] (v : a → ℂ) :
    (dotProduct (star v) v).re = ∑ i : a, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma star_dotProduct_self_nonneg {a : Type*} [Fintype a] (v : a → ℂ) :
    0 ≤ (dotProduct (star v) v).re := by
  rw [star_dotProduct_self_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma star_dotProduct_self_eq_zero {a : Type*} [Fintype a] (v : a → ℂ)
    (h : (dotProduct (star v) v).re = 0) : v = 0 := by
  rw [star_dotProduct_self_re] at h
  funext i
  have hi : ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp h i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

private lemma star_dotProduct_self_im {a : Type*} [Fintype a] (v : a → ℂ) :
    (dotProduct (star v) v).im = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]

omit [DecidableEq κ] [DecidableEq ν] in
private lemma carrierCokernelGram_quad (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) (v : κ → ℂ) :
    dotProduct (star v) (carrierCokernelGram M L *ᵥ v) =
      dotProduct (star (M.conjTranspose *ᵥ v)) (M.conjTranspose *ᵥ v) +
        dotProduct (star (L *ᵥ v)) (L *ᵥ v) := by
  unfold carrierCokernelGram
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hM := star_dotProduct_mulVec_conjTranspose M v (M.conjTranspose *ᵥ v)
  have hL : dotProduct (star (L *ᵥ v)) (L *ᵥ v) =
      dotProduct (star v) (L.conjTranspose *ᵥ (L *ᵥ v)) := by
    have := star_dotProduct_mulVec_conjTranspose L.conjTranspose v (L *ᵥ v)
    simpa only [Matrix.conjTranspose_conjTranspose] using this
  rw [hM, hL]

omit [DecidableEq κ] [DecidableEq ν] in
/-- Whenever `range M = ker L`, `M * Mᴴ + Lᴴ * L` is strictly positive definite Hermitian. -/
theorem carrierCokernelGram_posDef (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ)
    (hRange : M.mulVecLin.range = L.mulVecLin.ker) :
    (carrierCokernelGram M L).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨carrierCokernelGram_isHermitian M L, ?_⟩
  intro v hv
  rw [carrierCokernelGram_quad, RCLike.pos_iff]
  refine ⟨?_, ?_⟩
  · change 0 < (dotProduct (star (M.conjTranspose *ᵥ v)) (M.conjTranspose *ᵥ v)).re +
      (dotProduct (star (L *ᵥ v)) (L *ᵥ v)).re
    have hnnM := star_dotProduct_self_nonneg (M.conjTranspose *ᵥ v)
    have hnnL := star_dotProduct_self_nonneg (L *ᵥ v)
    rcases eq_or_lt_of_le (add_nonneg hnnM hnnL) with hzero | hpos
    · exfalso
      have hM0 : (dotProduct (star (M.conjTranspose *ᵥ v)) (M.conjTranspose *ᵥ v)).re = 0 := by
        linarith
      have hL0 : (dotProduct (star (L *ᵥ v)) (L *ᵥ v)).re = 0 := by linarith
      have hMv : M.conjTranspose *ᵥ v = 0 := star_dotProduct_self_eq_zero _ hM0
      have hLv : L *ᵥ v = 0 := star_dotProduct_self_eq_zero _ hL0
      have hvKer : v ∈ L.mulVecLin.ker := by
        change L *ᵥ v = 0; exact hLv
      rw [← hRange] at hvKer
      obtain ⟨w, hw⟩ := hvKer
      have hvv : dotProduct (star v) v = 0 := by
        have hw' : M *ᵥ w = v := hw
        calc
          dotProduct (star v) v = dotProduct (star v) (M *ᵥ w) := by rw [hw']
          _ = dotProduct (star (M.conjTranspose *ᵥ v)) w :=
            (star_dotProduct_mulVec_conjTranspose M v w).symm
          _ = 0 := by rw [hMv, star_zero, zero_dotProduct]
      exact hv (star_dotProduct_self_eq_zero v (by rw [hvv]; rfl))
    · exact hpos
  · change (dotProduct (star (M.conjTranspose *ᵥ v)) (M.conjTranspose *ᵥ v)).im +
      (dotProduct (star (L *ᵥ v)) (L *ᵥ v)).im = 0
    rw [star_dotProduct_self_im, star_dotProduct_self_im, add_zero]

omit [DecidableEq ν] in
theorem carrierCokernelGram_det_ne_zero (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ)
    (hRange : M.mulVecLin.range = L.mulVecLin.ker) :
    (carrierCokernelGram M L).det ≠ 0 := by
  have hpd := carrierCokernelGram_posDef M L hRange
  have hinj : Function.Injective (carrierCokernelGram M L).mulVec := by
    intro u v huv
    have hsub : carrierCokernelGram M L *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    by_contra hne
    have hne0 : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne0
    rw [hsub, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.mulVec_injective_iff_isUnit).mp hinj) |>.ne_zero

omit [DecidableEq ν] in
/-- The canonical global right-inverse satisfies `M *ᵥ (R *ᵥ y) = y` for every `y ∈ range M`. -/
theorem canonicalCarrierRightInverse_section (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ)
    (hRange : M.mulVecLin.range = L.mulVecLin.ker) :
    ∀ y ∈ M.mulVecLin.range, M *ᵥ (canonicalCarrierRightInverse M L *ᵥ y) = y := by
  intro y hy
  have hUnit : IsUnit (carrierCokernelGram M L).det :=
    isUnit_iff_ne_zero.mpr (carrierCokernelGram_det_ne_zero M L hRange)
  let u : κ → ℂ := (carrierCokernelGram M L)⁻¹ *ᵥ y
  have hHu : carrierCokernelGram M L *ᵥ u = y := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
  have hSplit : M *ᵥ (M.conjTranspose *ᵥ u) + L.conjTranspose *ᵥ (L *ᵥ u) = y := by
    simpa only [carrierCokernelGram, Matrix.add_mulVec, Matrix.mulVec_mulVec] using hHu
  have hLy : L *ᵥ y = 0 := by
    have : y ∈ L.mulVecLin.ker := hRange ▸ hy
    exact this
  have hLM : L *ᵥ (M *ᵥ (M.conjTranspose *ᵥ u)) = 0 := by
    have hmem : M *ᵥ (M.conjTranspose *ᵥ u) ∈ L.mulVecLin.ker := by
      rw [← hRange]
      exact ⟨M.conjTranspose *ᵥ u, rfl⟩
    exact hmem
  let z : κ → ℂ := L.conjTranspose *ᵥ (L *ᵥ u)
  have hzEq : z = y - M *ᵥ (M.conjTranspose *ᵥ u) := eq_sub_of_add_eq' hSplit
  have hLz : L *ᵥ z = 0 := by
    rw [hzEq, Matrix.mulVec_sub, hLy, hLM, sub_self]
  have hzz : dotProduct (star z) z = 0 := by
    calc
      dotProduct (star z) z = dotProduct (star (L.conjTranspose *ᵥ (L *ᵥ u))) z := rfl
      _ = dotProduct (star (L *ᵥ u)) (L *ᵥ z) :=
        star_dotProduct_mulVec_conjTranspose L (L *ᵥ u) z
      _ = 0 := by rw [hLz, dotProduct_zero]
  have hz0 : z = 0 := star_dotProduct_self_eq_zero z (by rw [hzz]; rfl)
  have hMain : M *ᵥ (M.conjTranspose *ᵥ u) = y := by
    have : M *ᵥ (M.conjTranspose *ᵥ u) + z = y := hSplit
    rwa [hz0, add_zero] at this
  change M *ᵥ ((M.conjTranspose * (carrierCokernelGram M L)⁻¹) *ᵥ y) = y
  rw [← Matrix.mulVec_mulVec]
  exact hMain

private theorem matrix_entry_product_smooth {Z a b c : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype b] {Ω : Set Z}
    {A : Z → Matrix a b ℂ} {B : Z → Matrix b c ℂ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hb : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) Ω) (i : a) (j : c) :
    ContDiffOn ℝ ∞ (fun z => (A z * B z) i j) Ω :=
  ContDiffOn.sum fun k _ => (ha i k).mul (hb k j)

private theorem matrix_conjTranspose_smooth {Z a b : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}
    {A : Z → Matrix a b ℂ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω) (j : b) (i : a) :
    ContDiffOn ℝ ∞ (fun z => (A z).conjTranspose j i) Ω :=
  Complex.conjCLE.contDiff.comp_contDiffOn (ha i j)

private theorem matrix_det_smooth {Z τ : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype τ] [DecidableEq τ] {Ω : Set Z}
    {A : Z → Matrix τ τ ℂ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω) :
    ContDiffOn ℝ ∞ (fun z => (A z).det) Ω := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem matrix_inv_smooth {Z τ : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype τ] [DecidableEq τ] {Ω : Set Z}
    {A : Z → Matrix τ τ ℂ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hdet : ∀ z ∈ Ω, (A z).det ≠ 0) (r s : τ) :
    ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ r s) Ω := by
  have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate r s) Ω := by
    simp only [Matrix.adjugate_apply]
    apply matrix_det_smooth (A := fun z => (A z).updateRow s (Pi.single r 1))
    intro t u
    by_cases h : t = s
    · subst t; simp only [Matrix.updateRow_self]; fun_prop
    · simp only [Matrix.updateRow_ne h]; exact ha t u
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((matrix_det_smooth ha).inv hdet).mul hadj

omit [DecidableEq ν] in
/-- The canonical global right-inverse is `C^∞` on any set `Ω` where `M, L` are smooth and
`range (M p) = ker (L p)`. -/
theorem canonicalCarrierRightInverse_smoothOn {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}
    {M : Z → Matrix κ ν ℂ} {L : Z → Matrix (Fin 2) κ ℂ}
    (hM : ∀ a i, ContDiffOn ℝ ∞ (fun z => M z a i) Ω)
    (hL : ∀ a i, ContDiffOn ℝ ∞ (fun z => L z a i) Ω)
    (hRange : ∀ z ∈ Ω, (M z).mulVecLin.range = (L z).mulVecLin.ker) (i : ν) (a : κ) :
    ContDiffOn ℝ ∞ (fun z => canonicalCarrierRightInverse (M z) (L z) i a) Ω := by
  have hMt : ∀ j b, ContDiffOn ℝ ∞ (fun z => (M z).conjTranspose j b) Ω :=
    matrix_conjTranspose_smooth hM
  have hLt : ∀ b j, ContDiffOn ℝ ∞ (fun z => (L z).conjTranspose b j) Ω :=
    matrix_conjTranspose_smooth hL
  have hH : ∀ r s, ContDiffOn ℝ ∞ (fun z => carrierCokernelGram (M z) (L z) r s) Ω := fun r s =>
    (matrix_entry_product_smooth hM hMt r s).add (matrix_entry_product_smooth hLt hL r s)
  have hHinv : ∀ r s, ContDiffOn ℝ ∞ (fun z => (carrierCokernelGram (M z) (L z))⁻¹ r s) Ω :=
    matrix_inv_smooth hH (fun z hz => carrierCokernelGram_det_ne_zero (M z) (L z) (hRange z hz))
  exact matrix_entry_product_smooth hMt hHinv i a

/-- Drop-in pivot-free replacement for `ordinary_pivot_transport_cancellations`:
uses `canonicalCarrierRightInverse M₀ L` (zero `probe`/`cols`/minor hypotheses!). -/
theorem canonical_transport_cancellations {n k : ℕ} {M S : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    («D» : NormalMeanChart S k F e μ) (order : ℕ)
    (z : E n) (hz : z ∈ «D».domain) (ξ : StrongDual ℝ (E n))
    (b : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S) (H : Matrix (Fin n) (Fin n) ℂ)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (basis : Module.Basis κ ℝ («D».row z).ker) (dim : Module.finrank ℝ («D».row z).ker = n)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker = 2) :
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    let pair := nativePhysicalPair «D».stress («D».metric z) e₀.toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
    let rows := materialKernelRows «D» z basis
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) basis l (fun i => (sample.2.1 i).1) i a : ℂ)
    let B := nativeRightColumn b
    let car := physicalKernelSymbol «D».stress rows ξ
    let con := physicalConnectionMatrix «D».stress (F ∘ (e.symm : E n → M)) rows
    let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ (E n) (e₀ i))
    let M₀ := Complex.I • car z
    let W := physicalCoframe H sample.2.2.1 sample.2.2.2.2.1
    let U := realMatrixC (nativeRoot H) * pair.1
    let H' := whitenedHessian H
    let P := stressOperators 1 H' (W z) (sourceCoordinates W car) (sourceCoordinates W con)
      (directionCoordinates W (nativeRoot H) dir)
    let R := canonicalCarrierRightInverse M₀ L
    let vs := transportCoefficients P M₀ L B 1 U order R
    (∀ u ≤ 3 * order + n, ∀ v ≤ 3 * order + n,
      ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
        ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0) →
    vs.length = order + 1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs := by
  classical
  intro e₀ pair Z rows L B car con dir M₀ W U H' P R vs reserve
  obtain ⟨base, sm, within⟩ := materialKernelRows_spec «D» z hz basis
  have reg (a : κ) := ((sm a).contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)
  have tables := native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hz) «D».row z
    («D».onto z hz) ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp))
    basis rows base reg within ξ b l sample.1 (fun i => (sample.2.1 i).1)
  have du : (L * symbolColumns (fun i => dir i z) B).transpose = pair.1 := tables.1
  have dt : -(L * symbolColumns (spatialEntries car z) B).transpose = pair.2 := tables.2.1
  have rang : M₀.mulVecLin.range = L.mulVecLin.ker :=
    marked_ordinary_cokernel «D» z hz ξ b l H sample basis dim ordinary
  have right : ∀ y ∈ M₀.mulVecLin.range, M₀ *ᵥ (R *ᵥ y) = y :=
    canonicalCarrierRightInverse_section M₀ L rang
  let car' := sourceCoordinates W car
  let con' := sourceCoordinates W con
  let dir' := directionCoordinates W (nativeRoot H) dir
  have carrier : car' (W z) = car z := congrArg car (W.symm_apply_apply z)
  have directions : (fun i => dir' i (W z)) = directionChange (nativeRoot H) (fun i => dir i z) := by
    funext i
    simp only [dir', directionCoordinates, W.symm_apply_apply]
  have rc (a : κ) (i : Fin n) := (mixedStressCovector «D».stress ξ
    (InnerProductSpace.toDual ℝ (E n) (e₀ i))).differentiableAt.comp z (reg a)
  have spatial := spatialEntries_sourceCoordinates H sample.2.2.1 sample.2.2.2.2.1 car z
    (fun a i => Complex.ofRealCLM.differentiableAt.comp z (rc a i))
  change spatialEntries car' (W z) = directionChange (nativeBack H).transpose (spatialEntries car z) at spatial
  have uEq : (L * symbolColumns (fun i => dir' i (W z)) B).transpose = U := by
    rw [directions, projected_directionChange, du]
  have phase : H' * (L * symbolColumns (fun i => dir' i (W z)) B).transpose =
      -(L * symbolColumns (spatialEntries car' (W z)) B).transpose := by
    rw [spatial, directions]
    apply whitened_projected_interpolation H sample.2.2.1 sample.2.2.2.2.1
    rw [du, dt]; exact sample.2.2.2.1
  have pos : (twoColumnGram U).PosDef := by
    rw [show twoColumnGram U = twoColumnGram Z from nativeRoot_gram H sample.2.2.1 sample.2.2.2.2.1 _,
      show twoColumnGram Z = phaseRowGram pair.1 pair.2 from sqrtWeightedColumns_gram_eq_phaseRowGram H _ _
        sample.2.2.1 sample.2.2.2.1 sample.2.2.2.2.1.posSemidef]
    exact sample.2.2.2.2.2.2.1
  have spec := nativeRoot_spectrum H sample.2.2.1 sample.2.2.2.2.1 pair.1
  have solved := actual_stress_transport_coefficients order 1 zero_lt_one H' (W z) car' con' dir' L B
    (fun _ _ => Complex.conj_ofReal _) (fun i a t => by
      change conj (spatialEntries car' (W z) i a t) = spatialEntries car' (W z) i a t
      rw [spatial]
      exact directionChange_real _ _ (fun l a t => physicalKernelSymbol_fderiv_real «D».stress rows ξ z _ a t (rc a t)) _ _ _)
    (fun i a t => by
      rw [congrArg (fun f : Fin n → Matrix κ (Fin n) ℂ => f i a t) directions]
      exact directionChange_real _ _ (fun _ _ _ => Complex.conj_ofReal _) _ _ _)
    (fun a t => by rw [carrier]; exact Complex.conj_ofReal _)
    (whitenedHessian_symm H sample.2.2.1) (whitenedHessian_imaginary H sample.2.2.1 sample.2.2.2.2.1)
    phase (by rw [carrier]; exact tables.2.2) (by rw [carrier]; exact rang) (by rwa [uEq])
    (by rw [uEq, show gramCross U = gramCross Z from spec.1, show gramDet U = gramDet Z from spec.2.1]
        simpa only [Fintype.card_fin] using reserve)
    R (by rw [carrier]; exact right) order le_rfl
  change (transportCoefficients P (Complex.I • car' (W z)) L B 1
    (L * symbolColumns (fun i => dir' i (W z)) B).transpose order R).length = order + 1 ∧ _ at solved
  rw [carrier, uEq] at solved
  exact ⟨solved.1, solved.2.1, solved.2.2.1⟩

omit [DecidableEq ν] in
/-- Drop-in pivot-free replacement for `native_whitened_material_smooth`:
uses `canonicalCarrierRightInverse` with zero `probe`/`cols` hypotheses! -/
theorem canonical_whitened_material_smooth {n : ℕ} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Ω : Set Z) (opΩ : IsOpen Ω) (O V : Set (E n)) (opV : IsOpen V)
    (s : ℕ) (H : Z → Matrix (Fin n) (Fin n) ℂ) (center : Z → E n)
    (car conn : Z → E n → Matrix κ ν ℂ) (dir : Z → Fin n → E n → Matrix κ ν ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (b : Z → ℂ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (symm : ∀ p ∈ Ω, (H p).transpose = H p) (pos : ∀ p ∈ Ω, (phaseImaginaryWeight (H p)).PosDef)
    (centered : MapsTo (fun p => nativeForwardPoint (H p) (center p)) Ω V)
    (inside : ∀ p ∈ Ω, ∀ y ∈ V, nativeBackPoint (H p) y ∈ O)
    (sc : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z × E n => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z × E n => conn p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ l a i, ContDiffOn ℝ ∞ (fun p : Z × E n => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hL : ∀ a i, ContDiffOn ℝ ∞ (fun p => L p a i) Ω)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun p => B p i) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hRange : ∀ p ∈ Ω, (Complex.I • car p (center p)).mulVecLin.range = (L p).mulVecLin.ker)
    (positive : ∀ p ∈ Ω, (twoColumnGram (nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p))).PosDef)
    (reserve : ∀ p ∈ Ω, ∀ u ≤ 3 * s + n, ∀ v ≤ 3 * s + n,
      let U := nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
      ((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
        ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U) ≠ 0) :
    let Q := fun p => nativeWhitenedOperator (H p) (center p) (car p) (conn p) (dir p) (b p)
    let R := fun p => canonicalCarrierRightInverse (Complex.I • car p (center p)) (L p)
    let U := fun p => nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
    ∀ j ≤ s, ∀ f ∈ materialCoefficients Q R L B 1 U b j, SmoothColumnOn Ω f := by
  intro Q R U
  have original : MapsTo center Ω O := by
    intro p hp
    have h := inside p hp _ (centered hp)
    rwa [nativeBackPoint_forward (H p) (symm p hp) (pos p hp)] at h
  have hR : ∀ i a, ContDiffOn ℝ ∞ (fun p => R p i a) Ω :=
    canonicalCarrierRightInverse_smoothOn
      (fun a i => contDiffOn_const.mul
        ((sc a i).comp (contDiffOn_id.prodMk hc) (fun p hp => ⟨hp, original hp⟩)))
      hL hRange
  have hU (i a) := nativeProjectedColumn_smoothOn Ω O H center dir L B hH hc original symm pos sd hL hB i a
  have hQ (j : ℕ) (f : Z → (ν → MvPolynomial (Fin n) ℂ)) (hf : SmoothColumnOn Ω f) :
      SmoothColumnOn Ω (fun p => Q p j (f p)) := by
    apply nativeMaterialOperator_smoothOn Ω V opΩ opV 1 (fun p => whitenedHessian (H p))
      (fun p => nativeForwardPoint (H p) (center p)) (fun p => nativeSource (H p) (car p))
      (fun p => nativeSource (H p) (conn p)) (fun p => nativeDirections (H p) (dir p)) b
      (whitenedHessian_material_entries H Ω hH symm pos)
      (nativeCoordinatePoint_smoothOn Ω H center hH hc symm pos).1 centered
      (nativeSource_joint Ω O V H car hH symm pos sc inside)
      (nativeSource_joint Ω O V H conn hH symm pos sg inside)
      (nativeDirections_joint Ω O V H dir hH symm pos sd inside) hb j f hf
  exact materialCoefficients_smooth s Q R L B 1 zero_lt_one U b
    (fun j _ _ f hf => hQ j f hf) hR hL hB hU hb positive (by simpa only [Fintype.card_fin] using reserve)

end CanonicalRightInverse

/-! ## Section 2: Global Smooth Kernel Graph on an Entire Purchased Room -/

section PurchasedGlobalKernelGraph

variable {n k : ℕ} {M S : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

private lemma clm_isInvertible_of_sub_id_norm_lt_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →L[ℝ] V) (h : ‖T - ContinuousLinearMap.id ℝ V‖ < 1) :
    T.IsInvertible := by
  have hinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hxPos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : ‖x‖ = ‖(T - ContinuousLinearMap.id ℝ V) x‖ := by
      change ‖x‖ = ‖T x - x‖
      have hx' : T x = 0 := hx
      rw [hx', zero_sub, norm_neg]
    have h2 : ‖(T - ContinuousLinearMap.id ℝ V) x‖ < ‖x‖ :=
      ((T - ContinuousLinearMap.id ℝ V).le_opNorm x).trans_lt (by nlinarith)
    linarith
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eL : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective T.toLinearMap hbij
  refine ⟨eL.toContinuousLinearEquiv, ?_⟩
  ext x; rfl

/-- On any open room `O ⊆ «D».domain` around `x₀` where
`‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1`,
constructs an explicit global `KernelAtlasChart` with `domain = O` (zero local shrinking!). -/
def purchasedGlobalKernelGraph («D» : NormalMeanChart S k F e σ)
    (x₀ : E n) (O : Set (E n)) (opO : IsOpen O) (hx₀ : x₀ ∈ O) (hsub : O ⊆ «D».domain)
    (hSmall : ∀ z ∈ O,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1) :
    KernelAtlasChart «D».row («D».row x₀).ker x₀ := by
  let R₀ : E k →L[ℝ] S := metricRowRightInverse («D».metric x₀) («D».row x₀)
  let T : E n → (E k →L[ℝ] E k) := fun z => («D».row z).comp R₀
  have hRight0 : ∀ w : E k, «D».row x₀ (R₀ w) = w :=
    metricRowRightInverse_rightInverse («D».metric x₀) («D».positive x₀ (hsub hx₀))
      («D».row x₀) («D».onto x₀ (hsub hx₀))
  have hT0 : T x₀ = ContinuousLinearMap.id ℝ (E k) := by
    apply ContinuousLinearMap.ext
    intro w
    exact hRight0 w
  have hTInv (z : E n) (hz : z ∈ O) : (T z).IsInvertible := by
    apply clm_isInvertible_of_sub_id_norm_lt_one (T z)
    have hdiff : T z - ContinuousLinearMap.id ℝ (E k) = («D».row z - «D».row x₀).comp R₀ := by
      rw [← hT0]; ext w; simp [T]
    rw [hdiff]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (hSmall z hz)
  have hTsmooth : ContDiffOn ℝ ∞ T O :=
    («D».rowSmooth.mono hsub).clm_comp contDiffOn_const
  have hTinvSmooth : ContDiffOn ℝ ∞ (fun z => (T z).inverse) O := by
    intro z hz
    exact ((hTInv z hz).contDiffAt_map_inverse.comp z
      (hTsmooth.contDiffAt (opO.mem_nhds hz))).contDiffWithinAt
  let P₀ : S →L[ℝ] («D».row x₀).ker :=
    (ContinuousLinearMap.id ℝ S - R₀.comp («D».row x₀)).codRestrict («D».row x₀).ker (fun v => by
      change «D».row x₀ (v - R₀ («D».row x₀ v)) = 0
      rw [map_sub, hRight0, sub_self])
  let Pz : E n → (S →L[ℝ] S) := fun z =>
    ContinuousLinearMap.id ℝ S - R₀.comp ((T z).inverse.comp («D».row z))
  have hPzSmooth : ContDiffOn ℝ ∞ Pz O :=
    contDiffOn_const.sub (contDiffOn_const.clm_comp (hTinvSmooth.clm_comp («D».rowSmooth.mono hsub)))
  have hPzMem (z : E n) (hz : z ∈ O) (v : S) : Pz z v ∈ («D».row z).ker := by
    change «D».row z (v - R₀ ((T z).inverse («D».row z v))) = 0
    rw [map_sub]
    have hact : «D».row z (R₀ ((T z).inverse («D».row z v))) = T z ((T z).inverse («D».row z v)) := rfl
    rw [hact, (hTInv z hz).self_apply_inverse, sub_self]
  have hP0R0 (u : E k) : P₀ (R₀ u) = 0 := by
    ext
    change R₀ u - R₀ («D».row x₀ (R₀ u)) = 0
    rw [hRight0, sub_self]
  have hPzR0 (z : E n) (hz : z ∈ O) (u : E k) : Pz z (R₀ u) = 0 := by
    change R₀ u - R₀ ((T z).inverse (T z u)) = 0
    rw [(hTInv z hz).inverse_apply_self, sub_self]
  let fiber (z : E n) (hz : z ∈ O) : («D».row x₀).ker ≃L[ℝ] («D».row z).ker :=
    { toFun := fun v => ⟨Pz z v.1, hPzMem z hz v.1⟩
      invFun := fun w => P₀ w.1
      map_add' := fun u v => Subtype.ext (map_add (Pz z) u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul (Pz z) c v.1)
      left_inv := fun v => by
        apply Subtype.ext
        change (P₀ (v.1 - R₀ ((T z).inverse («D».row z v.1))) : S) = v.1
        rw [map_sub, hP0R0, sub_zero]
        change v.1 - R₀ («D».row x₀ v.1) = v.1
        rw [show «D».row x₀ v.1 = 0 from v.2, map_zero, sub_zero]
      right_inv := fun w => by
        apply Subtype.ext
        change Pz z (w.1 - R₀ («D».row x₀ w.1)) = w.1
        rw [map_sub, hPzR0 z hz, sub_zero]
        change w.1 - R₀ ((T z).inverse («D».row z w.1)) = w.1
        rw [show «D».row z w.1 = 0 from w.2, map_zero, map_zero, sub_zero]
      continuous_toFun := ((Pz z).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := P₀.continuous.comp continuous_subtype_val }
  exact
    { domain := O
      isOpen_domain := opO
      center_mem := hx₀
      inclusion := fun z => (Pz z).comp («D».row x₀).ker.subtypeL
      smooth_inclusion := hPzSmooth.clm_comp contDiffOn_const
      coordinates := P₀
      fiberEquiv := fiber
      inclusion_eq := fun _ _ _ => rfl
      coordinates_eq := fun _ _ _ => rfl }

omit [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] in
@[simp] theorem purchasedGlobalKernelGraph_domain («D» : NormalMeanChart S k F e σ)
    (x₀ : E n) (O : Set (E n)) (opO : IsOpen O) (hx₀ : x₀ ∈ O) (hsub : O ⊆ «D».domain)
    (hSmall : ∀ z ∈ O,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1) :
    (purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hsub hSmall).domain = O := rfl

/-- Global smooth dual coordinate frame for `materialKernelRows «D» z₀ basis` on an entire room `O`
where `‖P y - P z₀‖ < 1 / 2` (so `A y = P y ∘ P z₀ + (I - P y) ∘ (I - P z₀)` is globally invertible
on ALL of `O` with `‖(A y)⁻¹‖ ≤ 2`, zero local shrinking!). -/
theorem exists_global_room_kernel_coordinates {κ : Type*} [Fintype κ] [DecidableEq κ]
    («D» : NormalMeanChart S k F e σ) (z₀ : E n) (O : Set (E n))
    (opO : IsOpen O) (hz₀ : z₀ ∈ O) (hsub : O ⊆ «D».domain)
    (basis : Module.Basis κ ℝ («D».row z₀).ker)
    (hProjClose : ∀ y ∈ O,
      let P := fun x => ContinuousLinearMap.id ℝ S -
        (metricRowRightInverse («D».metric x) («D».row x)).comp («D».row x)
      ‖(P y).comp (P z₀) + (ContinuousLinearMap.id ℝ S - P y).comp (ContinuousLinearMap.id ℝ S - P z₀) -
        ContinuousLinearMap.id ℝ S‖ < 1) :
    ∃ dual : κ → E n → StrongDual ℝ S,
      (∀ a, ContDiffOn ℝ ∞ (dual a) O) ∧
      ∀ y ∈ O, ∀ t : S,
        t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
          ∑ a, dual a y t • materialKernelRows «D» z₀ basis y a := by
  classical
  let one : S →L[ℝ] S := ContinuousLinearMap.id ℝ S
  let P : E n → (S →L[ℝ] S) := fun x =>
    one - (metricRowRightInverse («D».metric x) («D».row x)).comp («D».row x)
  let Q : E n → (S →L[ℝ] S) := fun x =>
    one - (metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row x)).comp («D».row x)
  let A : E n → (S →L[ℝ] S) := fun y => (P y).comp (P z₀) + (one - P y).comp (one - P z₀)
  have regP : ContDiffOn ℝ ∞ P O :=
    (nativeKernelProjector_smooth «D»).mono hsub
  have regQ : ContDiffOn ℝ ∞ Q O := by
    have inv := (contMDiffOn_metricRowRightInverse
      (fun _ : E n => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) «D».row contMDiffOn_const
      «D».rowSmooth.contMDiffOn (fun _ _ q hq => real_inner_self_pos.mpr hq) «D».onto).contDiffOn
    exact (contDiffOn_const.sub (inv.clm_comp «D».rowSmooth)).mono hsub
  have regA : ContDiffOn ℝ ∞ A O :=
    (regP.clm_comp contDiffOn_const).add ((contDiffOn_const.sub regP).clm_comp contDiffOn_const)
  have hAInv (y : E n) (hy : y ∈ O) : (A y).IsInvertible :=
    clm_isInvertible_of_sub_id_norm_lt_one (A y) (hProjClose y hy)
  have regAInv : ContDiffOn ℝ ∞ (fun y => (A y).inverse) O := by
    intro y hy
    exact ((hAInv y hy).contDiffAt_map_inverse.comp y
      (regA.contDiffAt (opO.mem_nhds hy))).contDiffWithinAt
  have hPfix (y : E n) (q : S) (hq : q ∈ («D».row y).ker) : P y q = q := by
    change q - metricRowRightInverse («D».metric y) («D».row y) («D».row y q) = q
    rw [show «D».row y q = 0 from hq, map_zero, sub_zero]
  have hPmem (y : E n) (hy : y ∈ «D».domain) (q : S) : P y q ∈ («D».row y).ker :=
    «D».kernelPart_mem hy q
  have hQmem (y : E n) (hy : y ∈ «D».domain) (q : S) : Q y q ∈ («D».row y).ker := by
    change «D».row y (q - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
      («D».row y) («D».row y q)) = 0
    rw [map_sub, metricRowRightInverse_rightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
      (fun t ht => real_inner_self_pos.mpr ht) _ («D».onto y hy), sub_self]
  let atKer : S →L[ℝ] («D».row z₀).ker := (P z₀).codRestrict («D».row z₀).ker (hPmem z₀ (hsub hz₀))
  let dual (a : κ) (y : E n) : StrongDual ℝ S :=
    ((basis.coord a).toContinuousLinearMap.comp atKer).comp ((A y).inverse.comp (Q y))
  refine ⟨dual, fun a => contDiffOn_const.clm_comp (regAInv.clm_comp regQ), ?_⟩
  intro y hy t
  let h := (A y).inverse (Q y t)
  have hIdem (q : S) : P y (P y q) = P y q := hPfix y _ (hPmem y (hsub hy) q)
  have hSplit : P y (A y h) = P y (P z₀ h) := by
    change P y (P y (P z₀ h) + ((h - P z₀ h) - P y (h - P z₀ h))) = P y (P z₀ h)
    rw [map_add, map_sub, hIdem (P z₀ h), hIdem (h - P z₀ h), sub_self, add_zero]
  have hRepr := congrArg ((P y).comp («D».row z₀).ker.subtypeL) (basis.sum_repr (atKer h))
  have hExp : P y (P z₀ h) = ∑ a, dual a y t • materialKernelRows «D» z₀ basis y a := by
    simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hRepr
    exact hRepr.symm
  change Q y t = _
  calc
    Q y t = P y (Q y t) := (hPfix y _ (hQmem y (hsub hy) t)).symm
    _ = P y (A y h) := congrArg (P y) ((hAInv y hy).self_apply_inverse (Q y t)).symm
    _ = _ := hSplit.trans hExp

end PurchasedGlobalKernelGraph

/-! ## Section 3: Exact `d = 0` Ground Agreement for `globalNativeTaylorMark` -/

section ZeroGroundAgreement

variable {n k : ℕ} {M S τ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}

private lemma normalSynthesisMap_mixedStressCovector_eq_groundVector
    («D» : NormalMeanChart S k F e μ)
    {z : E n} (hz : z ∈ «D».domain) (hG : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) z)
    (ξ b : StrongDual ℝ (E n)) (hb : mixedStressPencil «D».stress («D».row z) ξ b = 0) :
    normalSynthesisMap «D».stress μ (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) z (mixedStressCovector «D».stress ξ b) =
      «D».groundVector z ξ b := by
  have hRowEq : physicalMaterialShapeRow «D».stress μ (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) z = «D».row z :=
    (normalChart_physical_shape «D» z hz hG).symm
  have hKer : ∀ s ∈ («D».row z).ker, mixedStressCovector «D».stress ξ b s = 0 := by
    intro s hs
    have hmem : b ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker := hb
    exact (mem_normedMixedStressPencil_ker_iff _ _ _ _).mp hmem s hs
  have hCompEq : (mixedStressCovector «D».stress ξ b).comp
      (metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row z)) =
      metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ b) := by
    have h2 := metricRowCoefficient_comp («D».metric z) («D».positive z hz) («D».row z) («D».onto z hz)
      (mixedStressCovector «D».stress ξ b) hKer
    have hR := metricRowRightInverse_rightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
      (fun v hv => real_inner_self_pos.mpr hv) («D».row z) («D».onto z hz)
    apply ContinuousLinearMap.ext
    intro w
    calc
      (mixedStressCovector «D».stress ξ b)
          (metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row z) w)
        = (metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ b))
            («D».row z (metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row z) w)) :=
          (congrFun (congrArg DFunLike.coe h2) _).symm
      _ = metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ b) w := by
          rw [hR w]
  unfold normalSynthesisMap NormalMeanChart.groundVector
  rw [hRowEq]
  change «D».frame z ((InnerProductSpace.toDual ℝ (E k)).symm
    ((mixedStressCovector «D».stress ξ b).comp
      (metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row z)))) = _
  rw [hCompEq]

private lemma markedReceiverRow_leading_eval_zero {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (basis : Module.Basis τ ℝ S) («D» : NormalMeanChart S k F e μ)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (E n))
    (f : Z → (Fin n → MvPolynomial (Fin n) ℂ)) (dDeg : ℕ)
    (p : Z) (z : E n) (hz : z ∈ «D».domain)
    (hG : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) z)
    (b : Fin 2 → StrongDual ℝ (E n))
    (hb : ∀ j, mixedStressPencil «D».stress («D».row z) (ξ p) (b j) = 0)
    (hf : f p = fun i => C (nativeRightColumn b i))
    (q : ℕ) (y : E n) (a : Fin (criticalDim n)) :
    frozenRead q (n * (dDeg + 1))
      (fun x => markedReceiverRow basis «D».stress μ (F ∘ (e.symm : E n → M)) «D».frame
        (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ f dDeg a (0 : Fin 3) (p, x)) z y 0 =
      (-(«D».groundVector z (ξ p) (b 1) a : ℂ) + Complex.I * («D».groundVector z (ξ p) (b 0) a : ℂ)) := by
  let «G» := F ∘ (e.symm : E n → M)
  let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
  let row := fun x => markedReceiverRow basis «D».stress μ «G» «D».frame idStr H ξ f dDeg a (0 : Fin 3) (p, x)
  have hRead0 : frozenRead q (n * (dDeg + 1)) row z y 0 =
      eval (fun l => (y l : ℂ)) (row z) := by
    rw [frozenRead_eq_taylor]
    have hZ (b' : Fin n → Fin (n * (dDeg + 1) + 1)) :
        frechetTaylor (fun x => (row x).coeff (boundedMomentExponent (n * (dDeg + 1)) b')) q z ((0 : ℝ) • y) =
          (row z).coeff (boundedMomentExponent (n * (dDeg + 1)) b') := by
      rw [zero_smul]
      unfold frechetTaylor
      rw [Finset.sum_range_succ']
      have hSum0 : (∑ k ∈ Finset.range q,
          ((k + 1).factorial : ℝ)⁻¹ •
            (iteratedFDeriv ℝ (k + 1)
              (fun x => (row x).coeff (boundedMomentExponent (n * (dDeg + 1)) b')) z) (fun _ => 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k + 1)) rfl, smul_zero]
      rw [hSum0, zero_add]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply]
    simp_rw [hZ]
    have hDegRow : (row z).totalDegree ≤ n * (dDeg + 1) := rebasePolynomial_degree ..
    rw [eval_physical_box (n * (dDeg + 1)) (row z) hDegRow]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hRead0]
  have hEvalRow : eval (fun l => (y l : ℂ)) (row z) =
      Complex.I * ∑ i : Fin n,
        (physicalKernelSymbol «D».stress (nativeAmbientRows basis «D».stress μ «G» «D».frame idStr) (ξ p) z a i) *
          nativeRightColumn b i := by
    dsimp only [row, markedReceiverRow, nativeReceiverPolynomial, receiverPolynomial, physicalStressArrays]
    simp only [Matrix.cons_val_zero, hf]
    let val : ℂ := Complex.I * ∑ i : Fin n,
      (physicalKernelSymbol «D».stress (nativeAmbientRows basis «D».stress μ «G» «D».frame idStr) (ξ p) z a i) *
        nativeRightColumn b i
    have hIn : ((C Complex.I : MvPolynomial (Fin n) ℂ) * ∑ i : Fin n,
        (C (physicalKernelSymbol «D».stress (nativeAmbientRows basis «D».stress μ «G» «D».frame idStr) (ξ p) z a i) : MvPolynomial (Fin n) ℂ) *
          (C (nativeRightColumn b i) : MvPolynomial (Fin n) ℂ)) = (C val : MvPolynomial (Fin n) ℂ) := by
      simp only [val, map_mul, map_sum]
    have hDegC : (C val : MvPolynomial (Fin n) ℂ).totalDegree ≤ dDeg + 1 := by
      rw [totalDegree_C]; exact Nat.zero_le _
    change eval (fun l => (y l : ℂ)) (rebasePolynomial (dDeg + 1) (normalizedPhysicalMatrix (H p))
      ((C Complex.I : MvPolynomial (Fin n) ℂ) * ∑ i : Fin n,
        (C (physicalKernelSymbol «D».stress (nativeAmbientRows basis «D».stress μ «G» «D».frame idStr) (ξ p) z a i) : MvPolynomial (Fin n) ℂ) *
          (C (nativeRightColumn b i) : MvPolynomial (Fin n) ℂ))) = val
    rw [hIn, rebasePolynomial_eval (dDeg + 1) (normalizedPhysicalMatrix (H p)) (C val) hDegC y, eval_C]
  rw [hEvalRow]
  -- Evaluate the sum `∑ i, physicalKernelSymbol ... a i * nativeRightColumn b i`
  let Nsyn := normalSynthesisMap «D».stress μ «G» «D».frame idStr z
  let amb := nativeAmbientRows basis «D».stress μ «G» «D».frame idStr z a
  have hSumEq (j : Fin 2) :
      (∑ i : Fin n, (mixedStressCovector «D».stress (ξ p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i)) amb) *
        (b j (EuclideanSpace.basisFun (Fin n) ℝ i))) =
      «D».groundVector z (ξ p) (b j) a := by
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    have hcov : mixedStressCovector «D».stress (ξ p) (b j) amb =
        ∑ i : Fin n, mixedStressCovector «D».stress (ξ p) (InnerProductSpace.toDual ℝ (E n) (e₀ i)) amb *
          b j (e₀ i) := by
      have hdecomp : b j = ∑ i : Fin n, (b j (e₀ i)) • InnerProductSpace.toDual ℝ (E n) (e₀ i) := by
        ext v
        have hv : v = ∑ i : Fin n, (v i) • e₀ i := by
          simpa only [e₀, EuclideanSpace.basisFun_repr] using
            ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
          smul_eq_mul, InnerProductSpace.toDual_apply_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : inner ℝ (e₀ i) v = v i := by
          simp [e₀, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
        rw [hinner, mul_comm]
      conv_lhs => rw [hdecomp]
      unfold mixedStressCovector
      rw [ContinuousLinearMap.comp_apply, map_sum]
      simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, smul_eq_mul,
        ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hcov]
    have hRead := ambientStressRow_read basis Nsyn a (mixedStressCovector «D».stress (ξ p) (b j))
    change (mixedStressCovector «D».stress (ξ p) (b j)) (ambientStressRow basis Nsyn a) = _
    rw [hRead]
    exact congrArg (fun v : E (criticalDim n) => v a)
      (normalSynthesisMap_mixedStressCovector_eq_groundVector «D» hz hG (ξ p) (b j) (hb j))
  have hComplexSum :
      (∑ i : Fin n,
        (physicalKernelSymbol «D».stress (nativeAmbientRows basis «D».stress μ «G» «D».frame idStr) (ξ p) z a i) *
          nativeRightColumn b i) =
      («D».groundVector z (ξ p) (b 0) a : ℂ) + Complex.I * («D».groundVector z (ξ p) (b 1) a : ℂ) := by
    have h0 := hSumEq 0
    have h1 := hSumEq 1
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
      change ∑ i : Fin n,
        (mixedStressCovector «D».stress (ξ p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i)) amb *
          (nativeRightColumn b i).re - 0 * (nativeRightColumn b i).im) = _
      simp only [zero_mul, sub_zero, (nativeRightColumn_parts b _).1]
      exact h0
    · simp only [Complex.im_sum, Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
      change ∑ i : Fin n,
        (mixedStressCovector «D».stress (ξ p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i)) amb *
          (nativeRightColumn b i).im + 0 * (nativeRightColumn b i).re) = _
      simp only [zero_mul, add_zero, (nativeRightColumn_parts b _).2]
      exact h1
  rw [hComplexSum]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- At `h = 0`, the `globalNativeTaylorMark` polynomial evaluates identically (independently of `y`)
to the `π/2`-rotated ground vectors `(-«D».groundVector (z p) (ξ p) (b 1), «D».groundVector (z p) (ξ p) (b 0))`.
In particular, its squared norm `‖U‖² + ‖V‖²` equals `‖groundVector (b 0)‖² + ‖groundVector (b 1)‖²`
identically, preserving `EnergyAgreement` with `groundPacket`! -/
theorem globalNativeTaylorMark_zero_ground {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (basis : Module.Basis τ ℝ S) («D» : NormalMeanChart S k F e μ)
    {K Ω : Set Z} (T : NativeMaterialBuffer K Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (E n))
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) (hNonempty : 0 < fs.length)
    (z : Z → E n) (buf weight : Z → ℝ) (q dDeg : ℕ)
    (p : Z) (hp : p ∈ T.body) (hz : z p ∈ «D».domain)
    (hG : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) (z p))
    (b : Fin 2 → StrongDual ℝ (E n))
    (hb : ∀ j, mixedStressPencil «D».stress («D».row (z p)) (ξ p) (b j) = 0)
    (hLast : fs.get ⟨fs.length - 1, Nat.sub_lt hNonempty zero_lt_one⟩ p =
      fun i => C (nativeRightColumn b i))
    (y : E n) :
    let «G» := F ∘ (e.symm : E n → M)
    let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    let Uidx := Fin fs.length × Fin 3
    let cap := n * (dDeg + 1)
    let rows := fun (u : Uidx) a =>
      markedReceiverRow basis «D».stress μ «G» «D».frame idStr H ξ (fs.get u.1) dDeg a u.2
    let grade := fun u : Uidx => positiveGrade fs u.1
    let shift := fun u : Uidx => u.2.val
    let M₀ := globalNativeTaylorMark q cap T rows z grade buf weight ξ H (0, p)
    M₀.polynomial frozenCoordinate (nativeSlotGrade (n := n) cap q shift)
      (nativeSlotPowers (J := Uidx) cap q) M₀.realCoeff y =
        -«D».groundVector (z p) (ξ p) (b 1) ∧
    M₀.polynomial frozenCoordinate (nativeSlotGrade (n := n) cap q shift)
      (nativeSlotPowers (J := Uidx) cap q) M₀.imagCoeff y =
        «D».groundVector (z p) (ξ p) (b 0) := by
  intro «G» idStr Uidx cap rows grade shift M₀
  have hForw (a : Fin (criticalDim n)) :=
    (nativeTaylorMark_forward q cap T rows z grade shift buf weight ξ H p hp 0 y a).2.2.2.2.2
  let lastIdx : Fin fs.length := ⟨fs.length - 1, Nat.sub_lt hNonempty zero_lt_one⟩
  have hPair (a : Fin (criticalDim n)) :
      ((M₀.polynomial frozenCoordinate (nativeSlotGrade (n := n) cap q shift)
          (nativeSlotPowers (J := Uidx) cap q) M₀.realCoeff y a : ℝ) : ℂ) +
        Complex.I * ((M₀.polynomial frozenCoordinate (nativeSlotGrade (n := n) cap q shift)
          (nativeSlotPowers (J := Uidx) cap q) M₀.imagCoeff y a : ℝ) : ℂ) =
      (-(«D».groundVector (z p) (ξ p) (b 1) a : ℂ) +
        Complex.I * («D».groundVector (z p) (ξ p) (b 0) a : ℂ)) := by
    rw [hForw a]
    rw [Finset.sum_eq_single (lastIdx, (0 : Fin 3))]
    · have hg0 : grade (lastIdx, (0 : Fin 3)) = 0 := by
        dsimp only [grade, positiveGrade, lastIdx]; omega
      have hs0 : shift (lastIdx, (0 : Fin 3)) = 0 := rfl
      rw [hg0, hs0]
      simp only [pow_zero, one_mul, zero_mul]
      exact markedReceiverRow_leading_eval_zero basis «D» H ξ (fs.get lastIdx) dDeg p (z p)
        hz hG b hb hLast q y a
    · intro u _ hu
      by_cases h1 : u.1 = lastIdx
      · have h2 : u.2 ≠ (0 : Fin 3) := fun h2' => hu (Prod.ext h1 h2')
        have hsPos : shift u ≠ 0 := fun h => h2 (Fin.ext h)
        simp only [zero_mul, Complex.ofReal_zero, zero_pow hsPos, mul_zero, zero_mul]
      · have hgPos : grade u ≠ 0 := by
          dsimp only [grade, positiveGrade, lastIdx] at h1 ⊢
          have hlt := u.1.isLt
          have hne : u.1.val ≠ fs.length - 1 := fun h => h1 (Fin.ext h)
          omega
        simp only [Complex.ofReal_zero, zero_pow hgPos, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor <;> (ext a; have ha := hPair a)
  · have hre := congrArg Complex.re ha
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.neg_re, PiLp.neg_apply] using hre
  · have him := congrArg Complex.im ha
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, neg_zero, add_zero, zero_add, Complex.neg_im] using him

end ZeroGroundAgreement

/-! ## Section 4: Global Room Transport Menu Constructor -/

section GlobalRoomMenu

variable {n k : ℕ} {M S τ Θ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}

/-- Construct the global `S`-order whitened transport coefficients `fs` and `GrowingPrimaryMenu`
(`globalNativeTaylorMark`) on an entire room product `Ω = O ×ˢ Ω_ang` (no local shrinking,
no `probe`/`cols` pivots!), preserving exact `CoefficientsVanish` and `d = 0` ground agreement
at every point of the compact core `K ⊆ Ω`. -/
theorem exists_global_room_transport_menu
    («D» : NormalMeanChart S k F e μ) (full : Module.Basis τ ℝ S)
    (x₀ : E n) (O : Set (E n)) (opO : IsOpen O) (hx₀ : x₀ ∈ O) (hsub : O ⊆ «D».domain)
    (hSmall : ∀ z ∈ O,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
    (hBalance : Module.finrank ℝ S = Module.finrank ℝ (E k) + n)
    (α : ℝ)
    (hShape : PhysicalShapeRowSource μ α (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (hImm : ∀ y ∈ «D».domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) y))
    (Ω_ang : Set Θ) (_opAng : IsOpen Ω_ang)
    (K_room : Set (E n)) (K_ang : Set Θ)
    (ckRoom : IsCompact K_room) (ckAng : IsCompact K_ang)
    (_hKRoom : K_room ⊆ O) (_hKAng : K_ang ⊆ Ω_ang)
    (H : E n × Θ → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Θ → StrongDual ℝ (E n))
    (bRight : E n × Θ → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Θ → Fin 2 → S)
    (sH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) (O ×ˢ Ω_ang))
    (sξ : ContDiffOn ℝ ∞ ξ (O ×ˢ Ω_ang))
    (sb : ∀ i, ContDiffOn ℝ ∞ (fun p => bRight p i) (O ×ˢ Ω_ang))
    (sl : ∀ i, ContDiffOn ℝ ∞ (fun p => lLeft p i) (O ×ˢ Ω_ang))
    (hSample : ∀ p ∈ O ×ˢ Ω_ang,
      NativePhysicalSampleAt «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p) (H p))
    (hOrdinary : ∀ p ∈ O ×ˢ Ω_ang,
      Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker = 2)
    (order q : ℕ)
    (hReserve : ∀ p ∈ O ×ˢ Ω_ang,
      let pair := nativePhysicalPair «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
      ∀ u ≤ 3 * order + n, ∀ v ≤ 3 * order + n,
        ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
          ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0)
    (buf weight : E n × Θ → ℝ)
    (sBuf : ContDiffOn ℝ ∞ buf (O ×ˢ Ω_ang)) (sWeight : ContDiffOn ℝ ∞ weight (O ×ˢ Ω_ang))
    (χ : E n → ℝ) (regχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    -- Open target `V` containing `nativeForwardPoint (H p) p.1` on `K_room ×ˢ K_ang` with back-image in `O`
    (V : Set (E n)) (opV : IsOpen V)
    (Ω_core : Set (E n × Θ)) (opCore : IsOpen Ω_core)
    (hCoreSub : Ω_core ⊆ O ×ˢ Ω_ang) (hKCore : K_room ×ˢ K_ang ⊆ Ω_core)
    (hCentered : MapsTo (fun p : E n × Θ => nativeForwardPoint (H p) p.1) Ω_core V)
    (hInside : ∀ p ∈ Ω_core, ∀ y ∈ V, nativeBackPoint (H p) y ∈ O) :
    ∃ (basis : Module.Basis (Fin n) ℝ («D».row x₀).ker)
      (fs : List ((E n × Θ) → Fin n → MvPolynomial (Fin n) ℂ)),
      fs.length = order + 1 ∧
      (∀ f ∈ fs, SmoothColumnOn Ω_core f) ∧
      (∀ (p : E n × Θ) (hp : p ∈ Ω_core),
        let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
        let hpO : p.1 ∈ O := (hCoreSub hp).1
        let sample := hSample p (hCoreSub hp)
        let β := nativeGraphFrame «D» (purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hsub hSmall) basis p.1 hpO
        let pair := nativePhysicalPair «D».stress («D».metric p.1) e₀.toBasis
          («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
        let arr := physicalStressArrays «D».stress (F ∘ (e.symm : E n → M)) (materialKernelRows «D» p.1 β) (ξ p)
        let M₀ := Complex.I • arr.carrier p.1
        let L : Matrix (Fin 2) (Fin n) ℂ := fun i a =>
          (actualLeftCoordinates («D».row p.1) β (lLeft p) (fun i => (sample.2.1 i).1) i a : ℂ)
        let W := physicalCoframe (H p) sample.2.2.1 sample.2.2.2.2.1
        let Op := (arr.inCoframe W (nativeRoot (H p))).operators 1 (whitenedHessian (H p)) (W p.1)
        let vs := transportCoefficients Op M₀ L (nativeRightColumn (bRight p)) 1
          (realMatrixC (nativeRoot (H p)) * pair.1) order (canonicalCarrierRightInverse M₀ L)
        fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs ∧
        vs.length = order + 1 ∧ GradedCoefficients vs ∧ CoefficientsVanish Op vs) ∧
      (∀ (hpos : 0 < fs.length) (p : E n × Θ), p ∈ Ω_core →
        fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = fun i => C (nativeRightColumn (bRight p) i)) ∧
      ∃ (T : NativeMaterialBuffer (K_room ×ˢ K_ang) Ω_core)
        (A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot (Fin fs.length × Fin 3) n (n * (3 * order + 1)) q))) (ℝ × (E n × Θ)) n),
        A.mark = globalNativeTaylorMark q (n * (3 * order + 1)) T
          (fun (u : Fin fs.length × Fin 3) a =>
            markedReceiverRow full «D».stress μ (F ∘ (e.symm : E n → M)) «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) (3 * order) a u.2)
          Prod.fst (fun u => positiveGrade fs u.1) buf weight ξ H ∧
        A.parameters = Icc (0 : ℝ) 1 ×ˢ (K_room ×ˢ K_ang) ∧ A.cutoff = χ ∧ A.coordinate = frozenCoordinate ∧
        A.grade = nativeSlotGrade (n := n) (n * (3 * order + 1)) q (fun u : Fin fs.length × Fin 3 => u.2.val) ∧
        A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (n * (3 * order + 1)) q := by
  classical
  let Z₀ := E n × Θ
  let K := K_room ×ˢ K_ang
  let «G» := F ∘ (e.symm : E n → M)
  let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
  let graph := purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hsub hSmall
  have hKerDim : Module.finrank ℝ («D».row x₀).ker = n := by
    have hr := («D».row x₀).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr («D».onto x₀ (hsub hx₀)), finrank_top] at hr
    omega
  let basis : Module.Basis (Fin n) ℝ («D».row x₀).ker :=
    (Module.finBasis ℝ («D».row x₀).ker).reindex (finCongr hKerDim)
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let rows := fun p : Z₀ => nativeGraphRows «D» graph basis p.1
  let car := fun p : Z₀ => physicalKernelSymbol «D».stress (rows p) (ξ p)
  let con := fun p : Z₀ => physicalConnectionMatrix «D».stress «G» (rows p)
  let dir := fun (p : Z₀) i => physicalKernelSymbol «D».stress (rows p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
  let L : Z₀ → Matrix (Fin 2) (Fin n) ℂ := fun p i a => (nativeGraphLeft «D» graph basis (lLeft p) i a : ℂ)
  let B := fun p : Z₀ => nativeRightColumn (bRight p)
  let U := fun p : Z₀ => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
  let R := fun p : Z₀ => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
  let Qop := fun p : Z₀ => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (buf p : ℂ)
  let fs := materialCoefficients Qop R L B 1 U (fun p => (buf p : ℂ)) order
  have hLen : fs.length = order + 1 := materialCoefficients_length ..
  have hCentO : MapsTo (Prod.fst : Z₀ → E n) Ω_core O := fun p hp => (hCoreSub hp).1
  have hGdom : graph.domain ⊆ «D».domain := hsub
  have hSymbol : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => car p.1 p.2 a i) (Ω_core ×ˢ O) := fun a i =>
    (nativeGraphSymbol_joint «D» graph basis Ω_core Prod.fst ξ contDiffOn_fst hCentO
      (sξ.mono hCoreSub) a i).mono (prod_mono Subset.rfl hsub)
  have hConn : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => con p.1 p.2 a i) (Ω_core ×ˢ O) := fun a i =>
    (nativeGraphConnection_joint «D» graph basis Ω_core Prod.fst contDiffOn_fst hCentO «G»
      (fun y hy => (hShape.regular y hy).contDiffWithinAt) hImm a i).mono
        (prod_mono Subset.rfl hsub)
  have hDir (l : Fin n) : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => dir p.1 l p.2 a i) (Ω_core ×ˢ O) := fun a i =>
    (nativeGraphSymbol_joint «D» graph basis Ω_core Prod.fst (fun _ => InnerProductSpace.toDual ℝ (E n) (e₀ l))
      contDiffOn_fst hCentO contDiffOn_const a i).mono (prod_mono Subset.rfl hsub)
  have hLsmooth (i : Fin 2) (a : Fin n) : ContDiffOn ℝ ∞ (fun p => L p i a) Ω_core :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (nativeGraphLeft_smooth «D» graph basis Ω_core lLeft (fun t => (sl t).mono hCoreSub) i a)
  have hBsmooth : ∀ i, ContDiffOn ℝ ∞ (fun p => B p i) Ω_core :=
    nativeRightColumn_smoothOn Ω_core bRight (fun t => (sb t).mono hCoreSub)
  have hRange (p : Z₀) (hp : p ∈ Ω_core) :
      (Complex.I • car p p.1).mulVecLin.range = (L p).mulVecLin.ker := by
    have hpO : p.1 ∈ O := (hCoreSub hp).1
    have hSamp := hSample p (hCoreSub hp)
    let β := nativeGraphFrame «D» graph basis p.1 hpO
    have hDimβ : Module.finrank ℝ («D».row p.1).ker = n := by
      have hr := («D».row p.1).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr («D».onto p.1 (hsub hpO)), finrank_top] at hr
      omega
    have hRowEq : rows p = materialKernelRows «D» p.1 β :=
      nativeGraphRows_same «D» graph basis p.1 hpO
    have hLeftEq : L p = fun i a => (actualLeftCoordinates («D».row p.1) β (lLeft p)
        (fun i => (hSamp.2.1 i).1) i a : ℂ) := by
      ext i a
      exact congrArg Complex.ofReal (congrFun (congrFun
        (nativeGraphLeft_same «D» graph basis p.1 hpO (lLeft p) (fun i => (hSamp.2.1 i).1)) i) a)
    dsimp only [car]
    rw [hRowEq, hLeftEq]
    exact marked_ordinary_cokernel «D» p.1 (hsub hpO) (ξ p) (bRight p) (lLeft p) (H p)
      hSamp β hDimβ (hOrdinary p (hCoreSub hp))
  have hGram (p : Z₀) (hp : p ∈ Ω_core) :=
    nativeGraph_projected_pair «D» graph basis hGdom p.1 (hCoreSub hp).1
      (ξ p) (bRight p) (lLeft p) (H p) (hSample p (hCoreSub hp))
  have hFsSmooth : ∀ f ∈ fs, SmoothColumnOn Ω_core f :=
    canonical_whitened_material_smooth Ω_core opCore O V opV order H Prod.fst car con dir L B
      (fun p => (buf p : ℂ)) (fun i j => (sH i j).mono hCoreSub) contDiffOn_fst
      (fun p hp => (hSample p (hCoreSub hp)).2.2.1)
      (fun p hp => (hSample p (hCoreSub hp)).2.2.2.2.1)
      hCentered hInside hSymbol hConn hDir hLsmooth hBsmooth
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (sBuf.mono hCoreSub))
      hRange (fun p hp => (hGram p hp).2.1)
      (fun p hp u hu v hv => by
        have hG' := hGram p hp
        change ((u : ℝ) + 1) * spectralPlus (gramCross (U p)) (gramDet (U p)) +
          ((v : ℝ) + 1) * spectralMinus (gramCross (U p)) (gramDet (U p)) ≠ 0
        rw [hG'.2.2.1, hG'.2.2.2]
        exact hReserve p (hCoreSub hp) u hu v hv)
      order le_rfl
  have hLastEq : ∀ (hpos : 0 < fs.length) (p : Z₀), p ∈ Ω_core →
      fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = fun i => C (nativeRightColumn (bRight p) i) := by
    intro hpos p hp
    have hSamp := hSample p (hCoreSub hp)
    have hIdx : fs.length - 1 < (fs.map (fun f => f p)).length := by rw [List.length_map]; omega
    have hGet : fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = (fs.map (fun f => f p))[fs.length - 1]'hIdx := by
      simp [List.getElem_map]
    rw [hGet]
    have hSame := native_whitened_same_physical_list H Prod.fst car con dir R L B
      (fun p => (buf p : ℂ)) order p hSamp.2.2.1 hSamp.2.2.2.2.1
    let Wp := physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1
    obtain ⟨rest, hRest⟩ := whitened_seed_retained
      (stressOperators 1 (whitenedHessian (H p)) (Wp p.1)
        (sourceCoordinates Wp (car p)) (sourceCoordinates Wp (con p))
        (directionCoordinates Wp (nativeRoot (H p)) (dir p)))
      (Complex.I • car p p.1) (L p) (bRight p) (U p) order (R p)
    let v₀ : Fin n → MvPolynomial (Fin n) ℂ := fun i => C (nativeRightColumn (bRight p) i)
    have hEqList : fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) (rest ++ [v₀]) := by
      rw [← hRest]; exact hSame
    have hLenR : (rest ++ [v₀]).length = fs.length := by
      have h1 : (fs.map (fun f => f p)).length = (normalizeHistory (buf p : ℂ) (rest ++ [v₀])).length :=
        congrArg List.length hEqList
      rw [List.length_map, normalizeHistory_length] at h1
      exact h1.symm
    have hLastGet : (normalizeHistory (buf p : ℂ) (rest ++ [v₀])).get
        ⟨rest.length, by rw [normalizeHistory_length]; simp⟩ = v₀ := by
      have h1 := normalizeHistory_get (buf p : ℂ) (rest ++ [v₀]) ⟨rest.length, by simp⟩
      have hlen : (rest ++ [v₀]).length = rest.length + 1 := by simp
      have hpg : positiveGrade (rest ++ [v₀]) ⟨rest.length, by simp⟩ = 0 := by
        dsimp only [positiveGrade]; omega
      have hval : (rest ++ [v₀]).get ⟨rest.length, by simp⟩ = v₀ := by simp
      simpa only [hpg, pow_zero, one_smul, hval] using h1
    have hIdxEq : fs.length - 1 = rest.length := by
      have hlen : (rest ++ [v₀]).length = rest.length + 1 := by simp
      omega
    have hElemEq : (fs.map (fun f => f p))[fs.length - 1]'hIdx =
        (normalizeHistory (buf p : ℂ) (rest ++ [v₀]))[rest.length]'(by rw [normalizeHistory_length]; simp) := by
      simp only [hEqList, hIdxEq]
    exact hElemEq.trans hLastGet
  -- Construct `T` and `A` via `exists_globalNativeTaylorMenu`
  let J₀ := Fin fs.length × Fin 3
  let cap := n * (3 * order + 1)
  let row := fun (u : J₀) a =>
    markedReceiverRow full «D».stress μ «G» «D».frame idStr H ξ (fs.get u.1) (3 * order) a u.2
  let grade := fun u : J₀ => positiveGrade fs u.1
  let shift := fun u : J₀ => u.2.val
  have hShapeO : PhysicalShapeRowSource μ α «G» «D».frame idStr O :=
    ⟨hShape.positive, fun y hy => hShape.regular y (hsub hy), fun y hy z => hShape.floor y (hsub hy) z⟩
  have hRowSmooth : ∀ u a, SmoothCoefficientsOn (Ω_core ×ˢ O) (row u a) := fun u a =>
    markedReceiverRow_regular full «D».stress μ α «G» «D».frame idStr H ξ (fs.get u.1) (3 * order)
      Ω_core O opO hShapeO (fun y hy => hImm y (hsub hy)) («D».frameSmooth.mono hsub) contDiffOn_const
      (fun x hx v => «D».normal x (hsub hx) v)
      (fun i l => (sH i l).mono hCoreSub) (fun p hp => (hSample p (hCoreSub hp)).2.2.1)
      (fun p hp => (hSample p (hCoreSub hp)).2.2.2.2.1)
      (sξ.mono hCoreSub) (hFsSmooth _ (fs.get_mem u.1)) a u.2
  obtain ⟨T, A, hMark, hParams, hCut, hCoord, hGrade, hPow⟩ :=
    exists_globalNativeTaylorMenu q cap K Ω_core O (ckRoom.prod ckAng) hKCore opCore opO
      row hRowSmooth Prod.fst contDiffOn_fst hCentO grade shift buf weight ξ H
      (sBuf.mono hCoreSub) (sWeight.mono hCoreSub) (sξ.mono hCoreSub)
      (fun i j => (sH i j).mono hCoreSub)
      (fun p hp => (hSample p (hCoreSub (hKCore hp))).2.2.1)
      (fun p hp => (hSample p (hCoreSub (hKCore hp))).2.2.2.2.1)
      χ regχ compactχ
  refine ⟨basis, fs, hLen, hFsSmooth, ?_, hLastEq, T, A,
    hMark, hParams, hCut, hCoord, hGrade, hPow⟩
  intro p hp
  have hpO : p.1 ∈ O := (hCoreSub hp).1
  have hSamp := hSample p (hCoreSub hp)
  let β := nativeGraphFrame «D» graph basis p.1 hpO
  have hDimβ : Module.finrank ℝ («D».row p.1).ker = n := by
    have hr := («D».row p.1).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr («D».onto p.1 (hsub hpO)), finrank_top] at hr
    omega
  have hRowEq : rows p = materialKernelRows «D» p.1 β :=
    nativeGraphRows_same «D» graph basis p.1 hpO
  have hLeftEq : L p = fun i a => (actualLeftCoordinates («D».row p.1) β (lLeft p)
      (fun i => (hSamp.2.1 i).1) i a : ℂ) := by
    ext i a
    exact congrArg Complex.ofReal (congrFun (congrFun
      (nativeGraphLeft_same «D» graph basis p.1 hpO (lLeft p) (fun i => (hSamp.2.1 i).1)) i) a)
  have hSame := native_whitened_same_physical_list H Prod.fst car con dir R L B
    (fun p => (buf p : ℂ)) order p hSamp.2.2.1 hSamp.2.2.2.2.1
  have hG' := hGram p hp
  have hCanc := canonical_transport_cancellations «D» order p.1 (hsub hpO) (ξ p) (bRight p) (lLeft p)
    (H p) hSamp β hDimβ (hOrdinary p (hCoreSub hp)) (hReserve p (hCoreSub hp))
  have hUEq : U p = realMatrixC (nativeRoot (H p)) *
      (nativePhysicalPair «D».stress («D».metric p.1) e₀.toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)).1 := hG'.1
  refine ⟨?_, hCanc.1, hCanc.2.1, hCanc.2.2⟩
  have hSame' : fs.map (fun f => f p) = normalizeHistory (buf p : ℂ)
      (transportCoefficients
        (stressOperators 1 (whitenedHessian (H p)) ((physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) p.1)
          (sourceCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (car p))
          (sourceCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (con p))
          (directionCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (nativeRoot (H p)) (dir p)))
        (Complex.I • car p p.1) (L p) (B p) 1 (U p) order (R p)) := hSame
  dsimp only [car, con, dir, R, B] at hSame'
  rw [hUEq, hRowEq, hLeftEq] at hSame'
  simpa only [PrimaryStressArrays.inCoframe, PrimaryStressArrays.operators,
    physicalStressArrays] using hSame'

end GlobalRoomMenu

/-! ## Section 5: Quantitative `sourceProjection` (`linearStrain`) Bound -/

section QuantitativeStrainBound

variable {n k : ℕ} {M S τ «ι» P₀ κ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [Fintype «ι»] [Fintype τ] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

omit [T2Space M] in
/-- Quantitative single-node outer metric variation + cutoff stress bound using our
pivot-free `canonicalCarrierRightInverse` and explicit `(C₀, P₁, F₀)` prices (ZERO hidden
existential room compactness!). -/
theorem canonical_transport_outer_metric_jet
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    («D» : NormalMeanChart S k F e μ) (order J : ℕ) (α : ℝ) (hm : 0 < μ)
    (O : Set (E n)) (opO : IsOpen O) (hOsub : O ⊆ «D».domain)
    (hShape : PhysicalShapeRowSource μ α (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (hImm : ∀ x ∈ «D».domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) x))
    (z : E n) (hz : z ∈ «D».domain) (basis : Module.Basis κ ℝ («D».row z).ker)
    (dim : Module.finrank ℝ («D».row z).ker = n)
    (dual : κ → E n → StrongDual ℝ S)
    (hDualExpands : ∀ y ∈ O, ∀ t : S,
      t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
        ∑ a, dual a y t • materialKernelRows «D» z basis y a)
    (P₁ : ℝ) (_hP₁ : 0 ≤ P₁)
    (hDualJet : ∀ a x, x ∈ O → ∀ (v : {r : ℝ // 0 < r}), (v : ℝ) ≤ 1 → ∀ t : S,
      ForcingJet J v O {x} (fun y => dual a y t) (‖t‖ * P₁))
    (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (pd : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ (E n)) (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row z) (fderiv ℝ «D».row z) ξ b₀ l H)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker = 2)
    (hReserve :
      let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row z) (fderiv ℝ «D».row z) ξ b₀ l
      let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
      ∀ u ≤ 3 * order + n, ∀ v ≤ 3 * order + n,
        ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
          ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0)
    (C_arr : ℝ) (hArr : PrimaryArrayPrice n J κ C_arr)
    (x : E n) (hx : x ∈ O) (v d b : {r : ℝ // 0 < r})
    (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ b) (hvd : (v : ℝ) ≤ (d : ℝ) ^ 2)
    (hTrack : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (x - z) ∈ O)
    (C₀ F₀ : ℝ) (hC₀ : 0 ≤ C₀) (hF₀ : 0 ≤ F₀)
    (χ : E n → ℝ) (ρ : ℝ) (cutPrice tailPrice : ℝ)
    (hCutJet : ForcingJet J v O {x} (observationCut χ z d ρ) cutPrice) :
    let «G» := F ∘ (e.symm : E n → M)
    let str := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    let rows := materialKernelRows «D» z basis
    let L : Matrix (Fin 2) κ ℂ := fun i a =>
      (actualLeftCoordinates («D».row z) basis l (fun i => (sample.2.1 i).1) i a : ℂ)
    let B := nativeRightColumn b₀
    let T := physicalStressArrays «D».stress «G» rows ξ
    let M₀ := Complex.I • T.carrier z
    let W := physicalCoframe H symm pd
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let Tw := T.inCoframe W (nativeRoot H)
    let P := Tw.operators 1 H' (W z)
    let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row z) (fderiv ℝ «D».row z) ξ b₀ l
    let vs := transportCoefficients P M₀ L B 1 (realMatrixC (nativeRoot H) * pair.1) order
      (canonicalCarrierRightInverse M₀ L)
    let cov := covectorChannel false (pulledPrimary H symm pd ξ z d vs)
    let θ := observationCut χ z d ρ
    let V := reconstructedPosition «D».stress μ «G» cov «D».frame str
    let y₀ := primaryNormalized 1 (W z) d (W x)
    let cost := (max 1 ‖W.toContinuousLinearMap‖) ^ J *
      physicalPrimaryStressPrice J order 1 H' ξ' (W z) (W x) d v b C_arr C₀ F₀
    Tw.Segment J order 1 (W z) y₀ d b C₀ →
    PrimaryColumnJets J 1 H' y₀ b vs F₀ →
    ForcingJet J v O {x} (cutoffStress «D».stress θ cov) tailPrice →
    ∀ u w : E n, let t := «D».stress.symm (symmetricSquareProduct (E n) u w)
      ForcingJet J v O {x}
        (fun y => θ y * (μ⁻¹ * incrementsCoordinateMetricVariation «G» V y u w) +
          2 * cutoffStress «D».stress θ cov y t)
        ((2 : ℝ) ^ J * cutPrice * (2 * ∑ _a : κ, (2 : ℝ) ^ J * (‖t‖ * P₁) * cost) +
          2 * (‖t‖ * tailPrice)) := by
  classical
  intro «G» str rows L B T M₀ W H' ξ' Tw P pair vs cov θ V y₀ cost hSeg hCol hTail u w t
  have hCanc := canonical_transport_cancellations «D» order z hz ξ b₀ l H sample basis dim ordinary hReserve
  have hGsm : ContDiffOn ℝ ∞ «G» O := fun y hy => (hShape.regular y (hOsub hy)).contDiffWithinAt
  have hRowsSm : ∀ a, ContDiffOn ℝ ∞ (fun y => rows y a) O := fun a =>
    ((materialKernelRows_spec «D» z hz basis).2.1 a).mono hOsub
  have hTreg : T.Regular O :=
    physicalStressArrays_regular «D».stress «G» rows ξ O opO hGsm (fun y hy => hImm y (hOsub hy)) hRowsSm
  have hWopen : IsOpen (W.symm ⁻¹' O) := opO.preimage W.symm.continuous
  have hTwReg : Tw.Regular (W.symm ⁻¹' O) :=
    PrimaryStressArrays.inCoframe_regular T W (nativeRoot H) O hTreg
  have hTrackW : ∀ s ∈ Icc (0 : ℝ) 1,
      W z + (s * (d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ ∈ W.symm ⁻¹' O := by
    intro s hs
    have hIdent : ((d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ = W x - W z := by
      have h := primaryObserver_normalized 1 (W z) d zero_lt_one d.property (W x)
      change W z + ((d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ = W x at h
      exact eq_sub_of_add_eq' h
    change W.symm (W z + (s * (d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀) ∈ O
    have hEq : W z + (s * (d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ =
        W (z + s • (x - z)) := by
      rw [mul_assoc s, mul_smul, hIdent]
      simp only [map_add, map_smul, map_sub]
    rw [hEq, W.symm_apply_apply]
    exact hTrack s hs
  have hd1 : (d : ℝ) ≤ 1 := hdb.trans hb1
  have hStressW (a : κ) :=
    hArr order 1 H' ξ' (W z) (W x) v d b zero_lt_one (whitenedHessian_symm H symm) hd1 hdb hvd
      (W.symm ⁻¹' O) hWopen Tw hTwReg C₀ F₀ hC₀ hF₀ vs hCanc.1 hCanc.2.2 hTrackW hSeg hCol a
  -- Pull back `ForcingJet` from `W.symm ⁻¹' O` to `O` via `W`
  have hStressRow (a : κ) :
      PhysicalStressRowJets «D».stress «G» (pulledPrimary H symm pd ξ z d vs) (fun y => rows y a)
        J v O x cost := by
    have hPull := coframe_forcing_jet W J v (W.symm ⁻¹' O) x _ _ (hStressW a)
    have hPre : W ⁻¹' (W.symm ⁻¹' O) = O := by ext y; simp
    rw [hPre] at hPull
    have hEqMod : EqOn (fun y => complexCovectorStress «D».stress «G» (pulledPrimary H symm pd ξ z d vs) y (rows y a))
        (fun y => Tw.modulated 1 H' ξ' (W z) d vs a (W y)) O := by
      intro y _
      have h1 := finite_whitened_original_trace «D».stress «G» rows H symm pd ξ z y d d.property vs a
      change complexCovectorStress «D».stress «G» (pulledPrimary H symm pd ξ z d vs) y (rows y a) =
        ((d : ℝ) : ℂ) ^ 2 * primaryCarrier H ξ z d y *
          waveValue ((d : ℝ) : ℂ) (fun f => observedStress 1 d H' (W z)
            (primaryNormalized 1 (W z) d (W y)) Tw.carrier Tw.connection Tw.direction f a) vs at h1
      refine h1.trans ?_
      let wave := waveValue ((d : ℝ) : ℂ) (fun f => observedStress 1 d H' (W z)
        (primaryNormalized 1 (W z) d (W y)) Tw.carrier Tw.connection Tw.direction f a) vs
      change ((d : ℝ) : ℂ) ^ 2 * primaryCarrier H ξ z d y * wave =
        primaryCarrier H' ξ' (W z) d (W y) * ((((d : ℝ) ^ 2 : ℝ) : ℂ) * wave)
      have ph : primaryCarrier H' ξ' (W z) d (W y) = primaryCarrier H ξ z d y :=
        primaryCarrier_whitened H symm pd ξ z y d
      rw [ph, Complex.ofReal_pow]
      ring
    exact physicalStressRowJets_of_complex «D».stress «G» _ _ J v O x opO hx cost
      (ForcingJet.congr opO (singleton_subset_iff.mpr hx) hPull (fun y hy => hEqMod hy))
  have hv1 : (v : ℝ) ≤ 1 := hvd.trans (pow_le_one₀ d.property.le hd1)
  have hRealPart := (original_primary_metric_projection «D».stress μ α hm.ne' «G»
    (primaryRealPart (pulledPrimary H symm pd ξ z d vs)) «D».frame str
    «D».openDomain hShape hImm (primaryRealPart_smooth _ (pulledPrimary_smooth H symm pd ξ z d vs)).contDiffOn
    «D».frameSmooth contDiffOn_const «D».normal).2
  have hImagPart := (original_primary_metric_projection «D».stress μ α hm.ne' «G»
    (primaryImagPart (pulledPrimary H symm pd ξ z d vs)) «D».frame str
    «D».openDomain hShape hImm (primaryImagPart_smooth _ (pulledPrimary_smooth H symm pd ξ z d vs)).contDiffOn
    «D».frameSmooth contDiffOn_const «D».normal).2
  have hLive := metricVariation_of_stress_coordinates «D».stress μ «G» «D».frame str
    (pulledPrimary H symm pd ξ z d vs) rows (fun a y => dual a y t) u w x J v O opO hx
    (fun _ => cost) (fun _ => ‖t‖ * P₁) (fun a => hDualJet a x hx v hv1 t) hStressRow
    (fun y hy => by
      have hrow := normalChart_physical_shape «D» y (hOsub hy) (hShape.regular y (hOsub hy))
      simpa only [hrow] using hDualExpands y hy t)
    (fun y hy => by
      simpa only [primaryMetricVariation, complexCovectorStress_re, complexCovectorStress_im] using
        And.intro (hRealPart y (hOsub hy) u w).2.deriv (hImagPart y (hOsub hy) u w).2.deriv)
  have hUncut : ForcingJet J v O {x} (fun y => μ⁻¹ * incrementsCoordinateMetricVariation «G» V y u w)
      (2 * ∑ _a : κ, (2 : ℝ) ^ J * (‖t‖ * P₁) * cost) := by
    have hSc := ForcingJet.scale opO (singleton_subset_iff.mpr hx) μ⁻¹ hLive.1
    apply hSc.increase (le_of_eq ?_)
    change |μ⁻¹| * (|2 * μ| * (∑ _a : κ, ((2 : ℝ) ^ J * (‖t‖ * P₁) * cost))) = _
    rw [abs_of_pos (inv_pos.mpr hm), abs_of_pos (mul_pos (by norm_num) hm), ← mul_assoc,
      show μ⁻¹ * (2 * μ) = 2 by field_simp [hm.ne']]
  have hInside := singleton_subset_iff.mpr hx
  have hPrinc := ForcingJet.product opO hInside hCutJet hUncut
  let read : StrongDual ℝ S →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ t
  have hReadNorm : ‖read‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun f => (f.le_opNorm t).trans_eq (mul_comm _ _))
  have hAppl := (ForcingJet.linear opO hInside read hTail).increase
    (mul_le_mul_of_nonneg_right hReadNorm hTail.budget.2.1)
  have hTot := ForcingJet.add opO hInside hPrinc (ForcingJet.scale opO hInside 2 hAppl)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hTot
  exact ForcingJet.congr opO hInside hTot (fun _ _ => rfl)

/-- Combine `exists_nativeTaylor_material_lowered_price` + `fixedGaussian_joint_cutoff_projection` +
`fixedGaussian_sourceProjection_at_joint_square_reserve` into a single public theorem delivering the
final `sourceProjection` `ForcingJet m obs` bound for any `globalNativeTaylorMark` node `B` at any
buffer `b ≤ 1` and step count `steps` (not hardcoded to `depth + 1` or `b_buf`!). -/
theorem global_transport_sourceProjection_jet
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    (hm : 0 < site.slope) (b d obs cut : {r : ℝ // 0 < r})
    (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ b) (hobs : (obs : ℝ) ≤ (d : ℝ) ^ 2) (hcut1 : (cut : ℝ) ≤ 1)
    (m Q steps dDeg : ℕ) (hmQ : m + 1 ≤ Q)
    (hReserve : ((d : ℝ) / b) ^ (Q + 1) ≤ ((d : ℝ) / b) ^ steps * (d : ℝ) ^ 2)
    (K Ω : Set P₀) (ck : IsCompact K) (opΩ : IsOpen Ω) (ko : K ⊆ Ω)
    (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
    (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f ∈ fs, SmoothColumnOn Ω f)
    (symm : ∀ p ∈ Ω, (H p).transpose = H p)
    (pd : ∀ p ∈ Ω, (phaseImaginaryWeight (H p)).PosDef)
    (χ η : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (frame : E n → E k →L[ℝ] E (criticalDim n)) (str : E n → E k →L[ℝ] E k)
    (O : Set (E n)) (opO : IsOpen O) (hOtarget : O ⊆ (site.chart i).target)
    (α cG G₀ H₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (hR₀ : 0 ≤ R₀) (hRB : 0 ≤ R_B) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) :
    let «G» := (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : E n → M))
    PhysicalShapeRowSource site.slope α «G» frame str O →
    PhysicalSourceRowGeometry j site.slope «G» frame str O O b b (Q + 1) cG G₀ R₀ R_B F₀ E₀ →
    ForcingJet (Q + 1) b O O (site.slope⁻¹ • ShapeResponse.rawHessian «G») H₀ →
    ∃ added : ℝ, 0 ≤ added ∧
      ∀ (T : NativeMaterialBuffer K Ω) (z : P₀ → E n) (buf weight : P₀ → ℝ)
        (p : P₀) (hp : p ∈ K), z p ∈ O → buf p = (b : ℝ) →
        ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
          fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs →
          (∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree ≤ dDeg) →
        let U := Fin fs.length × Fin 3
        let capD := n * (dDeg + 1)
        let rows := fun (u : U) a =>
          markedReceiverRow basis j site.slope «G» frame str H ξ (fs.get u.1) dDeg a u.2
        let grade₁ := fun u : U => positiveGrade fs u.1
        let shift₁ := fun u : U => u.2.val
        ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n capD Q))) (ℝ × P₀) n,
          A.mark = globalNativeTaylorMark Q capD T rows z grade₁ buf weight ξ H →
          A.cutoff = χ → A.coordinate = frozenCoordinate →
          A.grade = nativeSlotGrade (n := n) capD Q shift₁ →
          A.powers = nativeSlotPowers (J := U) capD Q →
        ∀ target : primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ (site.chart i).target,
        ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ site.window i,
        let h := (d : ℝ) / buf p
        let B := (A.material site i (h, p) (z p) d cut target window).spatialSite
        let gain := (d : ℝ) ^ 2 * h ^ steps
        PositiveForwardMaterial site i j site.slope «G» frame str
          (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) vs χ η (cut : ℝ) (z p) d →
        ∀ x ∈ O, ((cut : ℝ) • primaryOffset (z p) d x ∈ tsupport A.cutoff → segment ℝ (z p) x ⊆ O) →
        ∀ u v : E n, ∀ previous : ℝ,
          let cov := covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)
          let θ := observationCut χ (z p) d cut
          let V₀ := reconstructedPosition j site.slope «G» cov frame str
          (∃ U₀ : Set (E n), IsOpen U₀ ∧ x ∈ U₀ ∧
            ForcingJet m obs U₀ {x}
              (fun y => θ y * (site.slope⁻¹ * incrementsCoordinateMetricVariation «G» V₀ y u v) +
                2 * cutoffStress j θ cov y (j.symm (symmetricSquareProduct (E n) u v)))
              (gain * (previous * ‖u‖ * ‖v‖))) →
          ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧ V ⊆ B.chart.target ∧
            ForcingJet m obs V {x} (B.sourceProjection site.reference site.σ u v)
              (gain * ((previous + added) * ‖u‖ * ‖v‖)) := by
  classical
  intro «G» hShape hGeo hHess
  obtain ⟨S₀, hS₀, hPayS⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet_of_divided_hessian
    (k := k) j (Q + 1) H₀ R₀ R_B F₀ E₀ hH₀ hR₀ hRB hF₀ hE₀
  obtain ⟨F₁, hF₁, hPay⟩ := exists_nativeTaylor_material_lowered_price (k := k) (M := M) («ι» := «ι»)
    basis j dDeg Q (m + 1) hmQ K Ω ck opΩ ko H ξ fs sH sξ sc symm pd χ compactχ smoothχ
    cG G₀ H₀ S₀ hcG hG₀ hH₀ hS₀
  let added := (2 * (2 ^ (Q + 1) + 2 ^ Q) + (2 : ℝ) ^ (m + 1)) * H₀ * F₁
  refine ⟨added, by dsimp only [added]; positivity, ?_⟩
  intro T z buf weight p hp hzP hBuf vs hSame hDeg U capD rows grade₁ shift₁ A
    hMark hCut hCoord hGrade hPow target window h B gain forward x hx hTravel u v previous
    cov θ V₀ hJoint
  have hSyn := hPayS b hb1 site.slope cG G₀ «G» frame str O O opO Subset.rfl hGeo (by
    intro y hy
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Pi.smul_apply] using
      hHess.budget.2.2 0 (Nat.zero_le _) y hy)
  have hμ1 : site.slope ≤ 1 := (le_abs_self site.slope).trans site.slope_le
  let ell : {r : ℝ // 0 < r} := ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩
  have hPos := hPay b site.slope hm hμ1 «G» frame str O O opO Subset.rfl R₀ R_B F₀ E₀
    hGeo hHess hSyn T z buf weight p hp hzP d cut ell hBuf hdb hb1 le_rfl hcut1 vs hSame hDeg
    site i {x} (singleton_subset_iff.mpr hx) A hMark hCut hCoord hGrade hPow target window
    (fun y hy hAct => by rcases mem_singleton_iff.mp hy with rfl; exact hTravel hAct) false
  obtain ⟨U₀, opU₀, hxU₀, hTable⟩ := hJoint
  have hInside : ({x} : Set (E n)) ⊆ O ∩ U₀ := singleton_subset_iff.mpr ⟨hx, hxU₀⟩
  let node := forward.placed.spatialSite
  have hChart : node.chart = B.chart := congrArg site.chart forward.source
  have hFitNode : O ⊆ node.chart.target := by rw [hChart]; exact hOtarget
  have hEqn := fixedGaussian_joint_cutoff_projection node site.reference site.smooth site.scale
    site.slope hm j frame str α O opO hFitNode θ cov
    (observationCut_smooth χ smoothχ (z p) d cut).contDiffOn
    (covectorChannel_smooth false _ (pulledPrimary_smooth (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)).contDiffOn
    hGeo.frameSmooth hGeo.strengthSmooth
  dsimp only at hEqn
  have hNormRef : (site.scale : ℝ)⁻¹ • (site.reference ∘ (node.chart.symm : E n → M)) = «G» := by
    rw [hChart]; rfl
  rw [hNormRef] at hEqn
  have hOuterEq : (fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y) =
      (fun y => θ y • V₀ y) := by
    funext y; rw [hCut]; rfl
  have hTableRestr : ForcingJet m obs (O ∩ U₀) {x}
      (fun y => θ y * (site.slope⁻¹ * incrementsCoordinateMetricVariation «G» V₀ y u v) +
        2 * cutoffStress j θ cov y (j.symm (symmetricSquareProduct (E n) u v)))
      (gain * (previous * ‖u‖ * ‖v‖)) :=
    ⟨hTable.smooth.mono inter_subset_right, hTable.budget.1.mono inter_subset_right,
      hTable.budget.2.1, fun k hk y hy => hTable.budget.2.2 k hk y hy⟩
  have hJointComb : ForcingJet m obs (O ∩ U₀) {x}
      (fun y => node.sourceProjection site.reference ((site.scale : ℝ) * site.slope) u v y +
        site.slope⁻¹ * incrementsCoordinateMetricVariation «G»
          ((fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y) - node.localReal) y u v)
      (gain * (previous * ‖u‖ * ‖v‖)) := by
    apply ForcingJet.congr (opO.inter opU₀) hInside hTableRestr
    intro y hy
    rw [hOuterEq]
    exact hEqn hShape hGeo.immersion hGeo.normal forward.realField y hy.1 u v
  have hHessLoc : ForcingJet m obs (O ∩ U₀) {x} (site.slope⁻¹ • ShapeResponse.rawHessian «G») H₀ := by
    have hhm : m ≤ Q + 1 := by omega
    have hobsB : (obs : ℝ) ≤ (b : ℝ) :=
      hobs.trans ((pow_le_of_le_one d.property.le (hdb.trans hb1) (by decide)).trans hdb)
    have hCh := hHess.change_width (v := obs) (U' := O ∩ U₀) (Z' := {x}) hhm
      inter_subset_left (hInside.trans inter_subset_left)
    simpa only [max_eq_left ((div_le_one b.property).mpr hobsB), one_pow, one_mul] using hCh
  have hBeq : (A.material site i ((d : ℝ) / (b : ℝ), p) (z p) d cut target window).spatialSite = B := by
    dsimp only [B, h]; rw [hBuf]
  have hBwidth : B.width = d := rfl
  have hBchart : B.chart = site.chart i := rfl
  have hPosRestr : ForcingJet (m + 1) ell (O ∩ U₀) {x}
      (B.localReal - fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y)
      (F₁ * ((d : ℝ) ^ 2 * ((d : ℝ) / b) ^ (Q + 1))) := by
    have h1 := hPos.1
    dsimp only at h1
    simp only [Bool.false_eq_true, ↓reduceIte, hBuf] at h1
    rw [hBeq] at h1
    exact ⟨h1.smooth.mono inter_subset_left, h1.budget.1.mono inter_subset_left,
      h1.budget.2.1, fun k hk y hy => h1.budget.2.2 k hk y hy⟩
  have hLowRestr : ForcingJet (m + 1) ell (O ∩ U₀) {x}
      (primaryLowered «G» (B.localReal - fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y))
      (site.slope * ((2 ^ (Q + 1) + 2 ^ Q) * H₀ * (F₁ * ((d : ℝ) ^ 2 * ((d : ℝ) / b) ^ (Q + 1))))) := by
    have h2 := hPos.2
    dsimp only at h2
    simp only [Bool.false_eq_true, ↓reduceIte, hBuf] at h2
    rw [hBeq] at h2
    exact ⟨h2.smooth.mono inter_subset_left, h2.budget.1.mono inter_subset_left,
      h2.budget.2.1, fun k hk y hy => h2.budget.2.2 k hk y hy⟩
  have hFin := fixedGaussian_sourceProjection_at_joint_square_reserve B node hChart
    site.reference site.smooth site.scale site.slope hm
    (fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y) x u v m Q steps b obs
    (by rwa [hBwidth]) hb1 (by rwa [hBwidth]) (O ∩ U₀) (opO.inter opU₀) ⟨hx, hxU₀⟩
    (inter_subset_left.trans hOtarget) F₁ H₀ previous hF₁ hH₀
    (by simpa only [hBwidth] using hReserve)
    (by simpa only [hBwidth] using hPosRestr)
    (by simpa only [hBwidth, hBchart] using hLowRestr)
    (by simpa only [hBchart] using hHessLoc)
    (by simpa only [gain, h, hBuf, hBwidth, hBchart] using hJointComb)
  refine ⟨O ∩ U₀, opO.inter opU₀, ⟨hx, hxU₀⟩, inter_subset_left.trans hOtarget, ?_⟩
  have hσEq : (site.scale : ℝ) * site.slope = site.σ := rfl
  simpa only [gain, h, hBuf, added, hBwidth, hσEq] using hFin

end QuantitativeStrainBound

#print axioms carrierCokernelGram_posDef
#print axioms canonicalCarrierRightInverse_section
#print axioms canonicalCarrierRightInverse_smoothOn
#print axioms canonical_transport_cancellations
#print axioms canonical_whitened_material_smooth
#print axioms purchasedGlobalKernelGraph
#print axioms exists_global_room_kernel_coordinates
#print axioms globalNativeTaylorMark_zero_ground
#print axioms exists_global_room_transport_menu
#print axioms canonical_transport_outer_metric_jet
#print axioms global_transport_sourceProjection_jet

end CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
