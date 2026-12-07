import CriticalEmbedding.SignedPencils.P04.PhysicalCubicTables
import CriticalEmbedding.SignedPencils.P04.LocalPositivePhysicalPhase
import CriticalEmbedding.SignedPencils.P04.PositiveConeElection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Electing the physical compatibility test on the fixed-value fiber

At the manuscript's 96-dimensional mark, a single explicit four-table target
has symmetric part equal to the identity and a three-row evaluation minor
equal to the identity. On the line to this target the two determinants have
only finitely many zeros. The local image theorem for the actual sphere
parameterization lifts their joint nonvanishing while fixing all values.
-/

noncomputable section
open Filter Set Matrix Polynomial
open CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Correction.Phase1 Module
open scoped Topology Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise InnerProductSpace BigOperators ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

private abbrev RawCubic := Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ

private def markIndex : Fin 3 → Fin 96 := ![1,2,3]

def physicalEvaluationMinor (w : Matrix (Fin 96) (Fin 96) ℂ × Matrix (Fin 96) (Fin 96) ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  ![(w.1 0 (markIndex j)).re, (w.1 0 (markIndex j)).im, (w.2 0 (markIndex j)).im] i

private def testRow (i : Fin 3) : Matrix (Fin 96) (Fin 96) ℝ :=
  let M : Matrix (Fin 96) (Fin 96) ℝ := fun a b => if a = 0 ∧ b = markIndex i then 1 else 0
  M - M.transpose

private theorem testRow_transpose (i : Fin 3) : (testRow i).transpose = -(testRow i) := by
  let M : Matrix (Fin 96) (Fin 96) ℝ := fun a b => if a = 0 ∧ b = markIndex i then 1 else 0
  apply Matrix.ext
  intro k l
  change M l k - M k l = -(M k l - M l k)
  ring

private def successfulTable : RawCubic :=
  prescribedContractionTables (testRow 0) (testRow 1) (testRow 2) 1

private theorem successfulTable_values :
    ((contractionReadings successfulTable).2.map Complex.re) = 1 ∧
      physicalEvaluationMinor (contractionReadings successfulTable) = 1 := by
  rw [successfulTable, contractionReadings_prescribed _ _ _ _ (testRow_transpose 0)
    (testRow_transpose 1) (testRow_transpose 2) Matrix.transpose_one]
  constructor
  · rfl
  · apply Matrix.ext
    intro i j
    have ht (h : Fin 3) (k : Fin 96) : testRow h 0 k =
        (if (0 : Fin 96) = 0 ∧ k = markIndex h then 1 else 0) - (if k = 0 ∧ 0 = markIndex h then 1 else 0) := rfl
    fin_cases i <;> fin_cases j <;>
      norm_num [physicalEvaluationMinor, markIndex, columnsOfRealImag, ht, Matrix.one_apply]

private def tableLine (R Z : RawCubic) (t : ℝ) : RawCubic := (1-t) • R + t • Z

private theorem contractionReadings_tableLine (R Z : RawCubic) (t : ℝ) :
    contractionReadings (tableLine R Z t) =
      (1-t) • contractionReadings R + t • contractionReadings Z := by
  apply Prod.ext <;> apply Matrix.ext <;> intro i j <;> apply Complex.ext <;>
    simp [tableLine, contractionReadings, columnsOfRealImag, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.real_smul] <;> ring

private theorem eventually_det_to_identity {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((1-t) • M + t • (1 : Matrix κ κ ℝ)).det ≠ 0 := by
  let P : Matrix κ κ (Polynomial ℝ) := fun i j =>
    (1-Polynomial.X) * C (M i j) + Polynomial.X * C ((1 : Matrix κ κ ℝ) i j)
  have heval (t : ℝ) : P.det.eval t = ((1-t) • M + t • (1 : Matrix κ κ ℝ)).det := by
    change (evalRingHom t) P.det = _
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    change (evalRingHom t) (P i j) = _
    simp [P] <;> ring
  have hP : P.det ≠ 0 := by
    intro hz
    have h := heval 1
    simp [hz] at h
  filter_upwards [(eventually_eval_ne_zero_cofinite hP).filter_mono (nhdsNE_le_cofinite 0)] with t ht
  rwa [← heval]

private theorem eventually_compatible_tableLine (R : RawCubic) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      let w := contractionReadings (tableLine R successfulTable t)
      (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0 := by
  obtain ⟨hS,hM⟩ := successfulTable_values
  let w := contractionReadings R
  let z := contractionReadings successfulTable
  filter_upwards [eventually_det_to_identity (w.2.map Complex.re),
    eventually_det_to_identity (physicalEvaluationMinor w)] with t htS htM
  dsimp only
  rw [contractionReadings_tableLine]
  have hsym : (((1-t) • w + t • z).2.map Complex.re) =
      (1-t) • (w.2.map Complex.re) + t • (z.2.map Complex.re) := by
    apply Matrix.ext
    intro i j
    simp [Complex.real_smul, Complex.mul_re]
  have hminor : physicalEvaluationMinor ((1-t) • w + t • z) =
      (1-t) • physicalEvaluationMinor w + t • physicalEvaluationMinor z := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> simp [physicalEvaluationMinor, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  change (((1-t) • w + t • z).2.map Complex.re).det ≠ 0 ∧
    (physicalEvaluationMinor ((1-t) • w + t • z)).det ≠ 0
  rw [hsym,hminor,show z.2.map Complex.re = 1 from hS, show physicalEvaluationMinor z = 1 from hM]
  exact ⟨htS,htM⟩

/-- Lift a successful array in any prescribed neighborhood of the actual
parameter. The first factor of the observation is held exactly fixed.
The four contractions are in position-first, covector-second order. -/
theorem exists_successful_physical_table_at_fixed_values
    {P V G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Fintype G]
    (obs : P → V × (G × Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ))
    (hs : ContDiffAt ℝ ∞ obs 0) (hd : Function.Surjective (fderiv ℝ obs 0)) (g : G)
    {U : Set P} (hU : U ∈ 𝓝 0) :
    ∃ p ∈ U, (obs p).1 = (obs 0).1 ∧
      let w := contractionReadings (fun ν μ => (obs p).2 (g,μ) ν)
      (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0 := by
  classical
  let w₀ := (obs 0).2
  let R : RawCubic := fun ν μ => w₀ (g,μ) ν
  let w₁ := fun (i : G × Fin 2) ν => if i.1 = g then successfulTable ν i.2 else w₀ i ν
  let target (t : ℝ) := ((obs 0).1, (1-t) • w₀ + t • w₁)
  have h0 : target 0 = obs 0 := by simp [target,w₀]
  have hc : Continuous target := by unfold target; fun_prop
  have hmap := (hs.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hd)
  have himage : obs '' U ∈ 𝓝 (obs 0) := hmap ▸ Filter.image_mem_map hU
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, target t ∈ obs '' U :=
    (h0 ▸ (hc.continuousWithinAt (s := {0}ᶜ) (x := (0:ℝ))).tendsto).eventually himage
  obtain ⟨t, ⟨p,hp,heq⟩, hgood⟩ := (hnear.and (eventually_compatible_tableLine R)).exists
  refine ⟨p,hp,(show (obs p).1 = (target t).1 from congrArg Prod.fst heq),?_⟩
  have hpR : (fun ν μ => (obs p).2 (g,μ) ν) = tableLine R successfulTable t := by
    funext ν μ
    rw [heq]
    simp [target, w₁, R, tableLine]
  rw [hpR]
  exact hgood

/-- A single sphere parameter realizes both strict minors at every one
of the finitely many selected groups of a fixed material mark. All value
coordinates are held fixed. -/
theorem exists_simultaneous_physical_tables_at_fixed_values
    {P V G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Fintype G]
    (obs : P → V × (G × Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ))
    (hs : ContDiffAt ℝ ∞ obs 0) (hd : Function.Surjective (fderiv ℝ obs 0)) {U : Set P} (hU : U ∈ 𝓝 0) :
    ∃ p ∈ U, (obs p).1 = (obs 0).1 ∧ ∀ g : G,
      let w := contractionReadings (fun ν μ => (obs p).2 (g,μ) ν)
      (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0 := by
  let w₀ := (obs 0).2
  let goal := fun (i : G × Fin 2) ν => successfulTable ν i.2
  let target := fun t : ℝ => ((obs 0).1,(1-t) • w₀ + t • goal)
  have ht₀ : target 0 = obs 0 := by simp [target,w₀]
  have ht : Continuous target := by unfold target; fun_prop
  have hmap := (hs.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hd)
  have himg : obs '' U ∈ 𝓝 (obs 0) := hmap ▸ Filter.image_mem_map hU
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, target t ∈ obs '' U :=
    (ht₀ ▸ (ht.continuousWithinAt (s := {0}ᶜ) (x := (0:ℝ))).tendsto).eventually himg
  have hall := eventually_all.2 (fun g : G => eventually_compatible_tableLine (fun ν μ => w₀ (g,μ) ν))
  obtain ⟨t,⟨p,hp,heq⟩,hgood⟩ := (hnear.and hall).exists
  refine ⟨p,hp,(show (obs p).1 = (target t).1 from congrArg Prod.fst heq),?_⟩
  intro g
  have hv : (fun ν μ => (obs p).2 (g,μ) ν) = tableLine (fun ν μ => w₀ (g,μ) ν) successfulTable t := by
    funext ν μ
    rw [heq]
    rfl
  rw [hv]
  exact hgood g

/-- The two determinant tests on the raw output give the actual rank and
independent covectors required by the physical spectral chart on the
same four input matrices. -/
theorem physical_compatibility_of_contraction_minors
    {ι : Type*} [Fintype ι] (Xr Xi Fr Fi : Matrix ι (Fin 96) ℝ)
    (h : let w := contractionReadings
            ![![Xr.transpose * Fr, Xr.transpose * Fi], ![Xi.transpose * Fr, Xi.transpose * Fi]]
         (w.2.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor w).det ≠ 0) :
    let X := columnsOfRealImag Xr Xi
    let F := columnsOfRealImag Fr Fi
    9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
      ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a) := by
  dsimp only at h ⊢
  rw [contractionReadings_physical] at h
  let X := columnsOfRealImag Xr Xi
  let F := columnsOfRealImag Fr Fi
  let w := (phaseCompatibilityMatrix X F, phaseRowGram X F)
  refine ⟨?_, Pi.single 0 1, ?_⟩
  · rw [Matrix.rank_of_det_ne_zero h.1]
    decide
  let e : ((Fin 96 → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun j => LinearMap.applyₗ (R := ℝ) (Pi.single (markIndex j) 1)
  apply LinearIndependent.of_comp e
  have heq : (e ∘ fun i => physicalReadingForms X F i (Pi.single 0 1)) = (physicalEvaluationMinor w).row := by
    funext i j
    fin_cases i <;>
      simp [e, w, physicalEvaluationMinor, physicalReadingForms, physicalCompatibilityRealForm,
        physicalCompatibilityImagForm, physicalImagForm, Matrix.row]
  rw [heq]
  exact Matrix.linearIndependent_rows_of_det_ne_zero h.2


variable {ι X E N J G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [Fintype J]
  [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup N] [InnerProductSpace ℝ N]

/-- In the material coordinates dual to the chosen basis of cotangent vectors,
the linear part of the phase is the covector at the very chosen mark. -/
def markedMaterialGradient (e : Basis ι ℝ X) (u : X) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (e.repr u i) • ContinuousLinearMap.proj i

/-- Position on the entire right kernel, linear in the actual right vector. -/
def markedPositionMap (e : Basis ι ℝ X) (V : Submodule ℝ X) (Q : Fin 96 → LinearMap.BilinForm ℝ X) :
    V →ₗ[ℝ] Matrix ι (Fin 96) ℝ :=
  LinearMap.pi fun i => LinearMap.pi fun c => (Q c (e i)).comp V.subtype

/-- The same linear right lift measures the held term and every residual
coefficient. It supplies the physical covectors after right conjugation. -/
def markedCovectorMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis ι ℝ X) (Q : Fin 96 → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (weak : V →ₗ[ℝ] Module.Dual ℝ E) (velocity : J → E) (held : V →ₗ[ℝ] Matrix ι (Fin 96) ℝ) :
    V →ₗ[ℝ] Matrix ι (Fin 96) ℝ := held + (show V →ₗ[ℝ] Matrix ι (Fin 96) ℝ from
  LinearMap.pi fun i => LinearMap.pi fun a =>
    ∑ j, (mask j * Q a (β j) (β j) * e.repr (β j) i) •
      ((LinearMap.applyₗ (R := ℝ) (velocity j)).comp weak))

theorem markedCovectorMap_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis ι ℝ X) (Q : Fin 96 → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (weak : V →ₗ[ℝ] Module.Dual ℝ E) (velocity : J → E) (held : V →ₗ[ℝ] Matrix ι (Fin 96) ℝ) (b : V) :
    markedCovectorMap e Q β mask weak velocity held b =
      held b + residualCovectorTable e Q β mask (weak b) velocity := by
  apply Matrix.ext
  intro i a
  change held b i a + (∑ j, (mask j * Q a (β j) (β j) * e.repr (β j) i) •
    ((LinearMap.applyₗ (R := ℝ) (velocity j)).comp weak)) b =
    held b i a + ∑ j, (mask j * weak b (velocity j) * Q a (β j) (β j)) * e.repr (β j) i
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (mask j * Q a (β j) (β j) * e.repr (β j) i) * weak b (velocity j) = _
  ring

/-- Actual finite-Gaussian correction and scalar two-jet at one elected
physical pair. Both use the same H and its two realized whitened columns. -/
def HasMarkedPhysicalPhase {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X F : V →ₗ[ℝ] Matrix ι (Fin 96) ℝ) (b₁ b₂ : V) (ξ : (ι → ℝ) →L[ℝ] ℝ) : Prop :=
  ∃ d : V, (d = b₂ ∨ d = -b₂) ∧ LinearIndependent ℝ ![b₁,d] ∧
    ∃ a c : Fin 96 → ℝ, ∃ q : ℚ, ∃ H : Matrix ι ι ℂ,
      let U := physicalRightColumns (restrictPhysicalLeftPair X a c) ![b₁,d]
      let T := physicalRightColumns (restrictPhysicalLeftPair F a c) ![b₁,d]
      let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
      let K := twoColumnOperator_isHermitian Z
      let V : Matrix ι ι ℂ := K.eigenvectorUnitary
      let rows := Vᴴ * Z
      let eigen := fun i => (K.eigenvalues i : ℂ)
      let φ := materialScalarPhase ξ H
      H.transpose = H ∧ H * U = T ∧ (phaseImaginaryWeight H).PosDef ∧
      twoColumnGram Z = phaseRowGram U T ∧ (twoColumnGram Z).PosDef ∧
      spectralPlus (gramCross Z) (gramDet Z) / |spectralMinus (gramCross Z) (gramDet Z)| =
        quadraticSurd q ∧ fderiv ℝ φ 0 = Complex.ofRealCLM.comp ξ ∧
      (∀ v, fderiv ℝ (fderiv ℝ φ) v = materialPhaseBilinear H) ∧ (∀ v, v ≠ 0 → 0 < (φ v).im) ∧
      ∀ (D : ℕ) (m : ℝ), 0 < m → ∀ (g₁ g₂ : MvPolynomial ι ℂ)
        (hd : gaussianPolynomialDerivative m (rows.col 0) g₂ - gaussianPolynomialDerivative m (rows.col 1) g₁ ∈
          MvPolynomial.restrictTotalDegree ι ℂ D),
        let Y := (finiteDiagonalCurlInverse D m eigen ⟨_,hd⟩).val
        gaussianPolynomialDerivative m (rows.col 0) (g₂ + gaussianPolynomialAdjoint m (rows.col 1) Y) =
          gaussianPolynomialDerivative m (rows.col 1) (g₁ + gaussianPolynomialAdjoint m (rows.col 0) Y)

/-- Starting with the same chosen groups, normalize their actual right
lifts, elect a genuine sphere parameter in the nominated neighborhood, and
construct the scalar phase and corrected Gaussian at its nominated group.
Every marked coefficient agrees exactly with its original value. -/
theorem exists_fixed_value_normalized_physical_phase
    (e : Basis ι ℝ X) (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (u : G → X) (b : (g : G) → Fin 2 → SignedPencilScratch.rightAt W C (u g))
    (Q : G → Fin 96 → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : LinearIndependent ℝ (fun i : G × Fin 2 =>
      SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)))
    (hspan : ∀ g, Submodule.span ℝ (Set.range (fun j =>
      mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j))) = ⊤)
    (B : W →ₗ[ℝ] N) (P : (g : G) → SignedPencilScratch.rightAt W C (u g) →ₗ[ℝ] N)
    (he : ∀ g ν q, ⟪P g (b g ν), B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) (u g) (b g ν))
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (hrank : ∀ j, 3 ≤ finrank ℝ (A j).range)
    (T : J → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : J → Real.Angle)
    (R : J → ℝ) (hR : ∀ j, 0 < R j) (henergy : ∀ j, ‖fourEnergyColumns (A j)‖ = R j)
    (held : (g : G) → (J → E) → SignedPencilScratch.rightAt W C (u g) →ₗ[ℝ] Matrix ι (Fin 96) ℝ)
    (hh : ∀ g b, ContDiff ℝ ∞ (fun z => held g z b)) (g : G)
    {U : Set (CubicSphereParameters A)} (hU : U ∈ 𝓝 0) :
    ∃ V : G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ), ∃ p ∈ U,
      let v := fun g => reframe (b g) (V g)
      let val := fun p j => fourSlotReading (T j (fourHarmonicColumn (θ j))) (cubicSphereFamily A R p j)
      let vel := fun j => fourSlotReading (T j (fourHarmonicVelocity (θ j))) (cubicSphereFamily A R p j)
      let Xp := markedPositionMap e (SignedPencilScratch.rightAt W C (u g)) (Q g)
      let Fp := markedCovectorMap e (Q g) β mask (SignedPencilScratch.weakReading W C hC (u g)) vel (held g (val p))
      (∀ i, Orthonormal ℝ (P i ∘ v i)) ∧ val p = val 0 ∧
        HasMarkedPhysicalPhase Xp Fp (v g 0) (v g 1) (markedMaterialGradient e (u g)) := by
  classical
  obtain ⟨V,horth,hs,hd,_⟩ := normalized_physical_table_submersion e W C hC u b Q β mask hweak hspan B P he
    A hrank T θ R hR henergy (fun i b z => held i z b) hh
  let v := fun i => reframe (b i) (V i)
  let b' := fun i ν => (v i ν : X)
  let x := fun j => T j (fourHarmonicColumn (θ j))
  let dx := fun j => T j (fourHarmonicVelocity (θ j))
  let weak := fun i : G × Fin 2 => SignedPencilScratch.weakReading W C hC (u i.1) (v i.1 i.2)
  let obs := physicalCubicObservation e Q b' β mask weak A R x dx (fun z i => held i.1 z (v i.1 i.2))
  obtain ⟨p,hp,hv,hmin⟩ := exists_successful_physical_table_at_fixed_values obs hs.contDiffAt hd g hU
  let val := fun (p : CubicSphereParameters A) j => fourSlotReading (x j) (cubicSphereFamily A R p j)
  let vel := fun j => fourSlotReading (dx j) (cubicSphereFamily A R p j)
  let Xp := markedPositionMap e (SignedPencilScratch.rightAt W C (u g)) (Q g)
  let Fp := markedCovectorMap e (Q g) β mask (SignedPencilScratch.weakReading W C hC (u g)) vel (held g (val p))
  let Xr := Xp (v g 0)
  let Xi := Xp (v g 1)
  let Fr := Fp (v g 0)
  let Fi := Fp (v g 1)
  have hraw : (fun ν μ => (obs p).2 (g,μ) ν) =
      ![![Xr.transpose * Fr, Xr.transpose * Fi], ![Xi.transpose * Fr, Xi.transpose * Fi]] := by
    funext ν μ
    fin_cases ν <;> fin_cases μ <;>
      simp [obs, physicalCubicObservation, Xr,Xi,Fr,Fi,Fp,markedCovectorMap_apply, Xp,
        markedPositionMap, markedPositionTable, weak, b', val, vel] <;> rfl
  dsimp only at hmin
  rw [hraw] at hmin
  obtain ⟨hr,hrow⟩ := physical_compatibility_of_contraction_minors Xr Xi Fr Fi hmin
  exact ⟨V,p,hp,horth,hv,exists_elected_scalar_phase_and_correction Xp Fp (v g 0) (v g 1) (markedMaterialGradient e (u g)) hr hrow⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_successful_physical_table_at_fixed_values
#print axioms CriticalEmbedding.SignedPencils.P04.physical_compatibility_of_contraction_minors
#print axioms CriticalEmbedding.SignedPencils.P04.exists_fixed_value_normalized_physical_phase
