import CriticalEmbedding.Coefficients.SymmetricStressCharts
import CriticalEmbedding.Coefficients.HeldInertia
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The real inertia election on the material cotangent fibers

The witness for the ordinary-square incidence is the matrix of the polar
form of the very same material stress. On a chart, its rank is the polar
rank and its quadratic reading is twice the reading of the original
quadratic form. Applying the joint election on the surviving ordinary
lists and polarizing the two provisional batches gives both intrinsic
signature indices at every material point.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Manifold Matrix Module Continuation CriticalEmbedding.Incidence
open scoped ContDiff Topology AtlasParameterInstances

section PolarMatrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}

/-- Coordinates of the polarized stress in the selected cotangent basis. -/
def polarCoordinateMatrix (b : Module.Basis (Fin n) ℝ V) (Q : QuadraticForm ℝ V) :
    Matrix (Fin n) (Fin n) ℝ := LinearMap.BilinForm.toMatrix b Q.polarBilin

theorem polarCoordinateMatrix_symmetric (b : Module.Basis (Fin n) ℝ V) (Q : QuadraticForm ℝ V) :
    (polarCoordinateMatrix b Q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, polarCoordinateMatrix, LinearMap.BilinForm.toMatrix_apply,
    QuadraticMap.polarBilin_apply_apply]
  exact QuadraticMap.polar_comm Q _ _

theorem polarCoordinateMatrix_rank (b : Module.Basis (Fin n) ℝ V) (Q : QuadraticForm ℝ V) :
    (polarCoordinateMatrix b Q).rank = Module.finrank ℝ Q.polarBilin.range := by
  have h : polarCoordinateMatrix b Q = LinearMap.toMatrix b b.dualBasis Q.polarBilin := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]
    simp only [polarCoordinateMatrix, LinearMap.BilinForm.toMatrix_apply,
      QuadraticMap.polarBilin_apply_apply]
    exact QuadraticMap.polar_comm Q _ _
  rw [h, Matrix.rank_eq_finrank_range_toLin _ b.dualBasis b, Matrix.toLin_toMatrix]

theorem polarCoordinateMatrix_reading (b : Module.Basis (Fin n) ℝ V)
    (Q : QuadraticForm ℝ V) (v w : V) :
    coordinateStress n (polarCoordinateMatrix b Q) (b.equivFun v) (b.equivFun w) =
      Q.polarBilin v w := by
  let P := polarCoordinateMatrix b Q
  calc
    _ = ∑ i, ∑ j, b.repr v i * P i j * b.repr w j := by
      rw [coordinateStress_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = Matrix.toBilin b P v w := (Matrix.toBilin_apply b P v w).symm
    _ = _ := by rw [show P = LinearMap.BilinForm.toMatrix b Q.polarBilin from rfl,
      Matrix.toBilin_toMatrix]

theorem polarCoordinateMatrix_ne_zero (b : Module.Basis (Fin n) ℝ V)
    (Q : QuadraticForm ℝ V) (hQ : Q ≠ 0) : polarCoordinateMatrix b Q ≠ 0 := by
  intro hzero
  apply hQ
  ext v
  have h := polarCoordinateMatrix_reading b Q v v
  have hentry (i j : Fin n) : polarCoordinateMatrix b Q i j = 0 :=
    congrFun (congrFun hzero i) j
  rw [coordinateStress_apply, QuadraticMap.polarBilin_apply_apply, Q.polar_self, two_smul] at h
  simp only [hentry,zero_mul,Finset.sum_const_zero] at h
  change (0 : ℝ) = Q v + Q v at h
  change Q v = 0
  linarith

end PolarMatrix

/-- Cotangent coordinates read a functional on the inverse material frame.
The inverse returns a continuous covector on the very same tangent space. -/
def cotangentFrameCoordinates {E V : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (T : V ≃L[ℝ] E) (b : Module.Basis (Fin n) ℝ E) :
    (V →L[ℝ] ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun f i := f (T.symm (b i))
  invFun y := (b.constr ℝ y).toContinuousLinearMap.comp T.toContinuousLinearMap
  left_inv f := by
    have heq : b.constr ℝ (fun i => f (T.symm (b i))) =
        f.toLinearMap.comp T.symm.toContinuousLinearMap.toLinearMap := by
      apply b.ext
      intro i
      exact b.constr_basis ℝ _ i
    ext v
    change b.constr ℝ (fun i => f (T.symm (b i))) (T v) = f v
    rw [heq]
    change f (T.symm (T v)) = f v
    rw [T.symm_apply_apply]
  right_inv y := by
    funext i
    change (b.constr ℝ y) (T (T.symm (b i))) = y i
    rw [T.apply_symm_apply, b.constr_basis]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Material

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]

/-- Recover one symmetric matrix from an intrinsic stress in a material
chart. The formula holds for every smooth scalar function after the matrix
is fixed, so the same witness applies to every retained ordinary name. -/
theorem materialPolarWitness {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (c x : M) (hx : x ∈ (extChartAt I c).source)
    (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)) (hQ : Q ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P ≠ 0 ∧ P.IsSymm ∧
      P.rank = Module.finrank ℝ Q.polarBilin.range ∧
      ∀ f : M → ℝ, MDifferentiableAt I 𝓘(ℝ,ℝ) f x →
        let α := fun i => fderiv ℝ (f ∘ (extChartAt I c).symm) (extChartAt I c x) (b i)
        coordinateStress n P α α = 2 * Q (mvfderiv I f x) := by
  let e := extChartAt I c
  obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt hx
  let T := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x))
  have hT : (T : TangentSpace I x →L[ℝ] E) = mvfderiv I e x := by
    unfold mvfderiv
    rw [← hD]
    rfl
  let C := cotangentFrameCoordinates T b
  let B := Module.Basis.ofEquivFun C
  refine ⟨polarCoordinateMatrix B Q, polarCoordinateMatrix_ne_zero B Q hQ,
    polarCoordinateMatrix_symmetric B Q, polarCoordinateMatrix_rank B Q, ?_⟩
  intro f hf
  let a := mvfderiv I f x
  have ha : B.equivFun a = fun i => fderiv ℝ (f ∘ e.symm) (e x) (b i) := by
    rw [show B.equivFun = C from Module.Basis.equivFun_ofEquivFun C]
    funext i
    change (mvfderiv I f x) (T.symm (b i)) = _
    rw [mvfderiv_eq_chart_first hx hf, ← hT]
    change fderiv ℝ (f ∘ e.symm) (e x) (T (T.symm (b i))) = _
    rw [T.apply_symm_apply]
  have h := polarCoordinateMatrix_reading B Q a a
  rw [ha, QuadraticMap.polarBilin_apply_apply, Q.polar_self, two_smul] at h
  simpa only [two_mul] using h

/-- The chart-based low-rank exclusion now holds on each actual cotangent
fiber, with the same affine election as the two large provisional batches
and the same deletion list at the chosen material point. -/
theorem electMaterialInertiaReserve {n : ℕ} {D : Type*} [Countable D]
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (joint : Fin (2*(n/2)) ↪ N) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hn : 1000 ≤ n) (hinv : ∀ d, 49*n^2 ≤ 200*count d)
    (U : Set (FiniteJetParameters A N)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U, let g := affineGlobalField A f₀ t
      ∀ x : M, (2*(n/2) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
        mvfderiv I (g (joint i)) x)) + Nat.sqrt n) ∧
        ∀ d, ∀ Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ), Q ≠ 0 →
          (∀ i, Q (mvfderiv I (g (live d i)) x) = 0) →
          7*n/25 < Module.finrank ℝ Q.polarBilin.range := by
  let coords := globalAtlasCoordinates (N := N) A
  obtain ⟨s, hs, hspan, hraw⟩ :=
    electRealInertiaReserve A f₀ hf b hdim joint count live hn hinv U hU hne
  let g := affineGlobalField A f₀ (coords s)
  refine ⟨coords s, hs, ?_⟩
  intro fields x
  refine ⟨hspan x, ?_⟩
  intro d Q hQ hkill
  obtain ⟨c, hc, _⟩ := A.covers x
  let e := extChartAt I (c : M)
  obtain ⟨P,hP,hps,hr,hread⟩ := materialPolarWitness (I := I) (M := M) b (c : M) x hc Q hQ
  rw [← hr]
  apply hraw c (e x) (e.map_source hc) d P hP hps
  intro i
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (g (live d i)) :=
    (hf _).add (finiteJetField_contMDiff A _ _)
  have h := hread (g (live d i)) (hsmooth.mdifferentiableAt (by simp))
  dsimp only at h
  rw [hkill i, mul_zero] at h
  exact h

end Material

/-- A single absolute threshold precedes the choice of material manifold,
slow functions, names, erasure lists and perturbation neighborhood. The
only stress conditions are the vanishing of its *actual* ordinary,
singleton and within-batch pair scores. The election supplies both rank
inequalities used by the inertia estimate. -/
theorem electAbsoluteMaterialInertia (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {E H M N D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
      [Fintype N] [Countable D],
      ∀ (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (_ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
        (b : Module.Basis (Fin n) ℝ E) (_ : Module.finrank ℝ E = n)
        (joint : Fin (2*(n/2)) ↪ N) (color : Fin (2*(n/2)) → Bool)
        (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
        (erased : D → Finset (Finset (Fin (2*(n/2))))),
      (∀ d, 49*n^2 ≤ 200*count d) →
      (∀ d, (erased d).card ≤ C*(Nat.sqrt n + 1)) →
      (∀ d name, name ∈ erased d → name.card ≤ 2) →
      ∀ U : Set (FiniteJetParameters A N), IsOpen U → U.Nonempty →
        ∃ t ∈ U, let g := affineGlobalField A f₀ t
          (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (g i)) ∧
          ∀ (x : M) (d : D) (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)), Q ≠ 0 →
            let first := fun i => mvfderiv I (g (joint i)) x
            (∀ i, Q (mvfderiv I (g (live d i)) x) = 0) →
            (∀ i, ({i} : Finset _) ∉ erased d → Q (first i) = 0) →
            (∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ erased d →
              Q (first i + first j) = 0) →
            n/8 ≤ sigPos Q ∧ n/8 ≤ sigNeg Q := by
  obtain ⟨n₁, hsign⟩ := absoluteHeldBatchInertia C
  refine ⟨max 1000 n₁, ?_⟩
  intro n hn E H M N D e₁ e₂ e₃ htop I bnd mtop chart haus man fN cD
      A f₀ hf b hdim joint color count live erased hinv hcard hsize U hU hne
  have hn₀ : 1000 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : n₁ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨t, ht, hall⟩ := electMaterialInertiaReserve A f₀ hf b hdim joint count live
    hn₀ hinv U hU hne
  refine ⟨t, ht, fun i => (hf i).add (finiteJetField_contMDiff A t i), ?_⟩
  intro x d Q hQ first hord hsingle hpair
  obtain ⟨hjoint, hexclude⟩ := hall x
  have hdim' : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = n := by
    obtain ⟨c, hc, _⟩ := A.covers x
    obtain ⟨D, _⟩ := isInvertible_mfderiv_extChartAt hc
    let T := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I (c : M) x))
    exact (cotangentFrameCoordinates T b).finrank_eq.trans (by simp)
  apply hsign n hn₁ Q color (fun i => mvfderiv I (affineGlobalField A f₀ t (joint i)) x)
    (erased d) hdim' _ (hexclude d Q hQ hord) (hcard d) (hsize d) hsingle hpair
  omega

end CriticalEmbedding.Coefficients
