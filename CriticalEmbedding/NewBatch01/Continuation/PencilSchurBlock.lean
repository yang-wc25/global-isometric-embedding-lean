import Upgrade.RankQLegalSchurDerivative
import CriticalEmbedding.NewBatch01.SubmersiveOrdinary
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The analytic Schur block of the same physical operator pencil

The pinned Upgrade library supplies its original kernel/range splitting, Schur residual,
rank identity, and differential. Here these actual operators are put in finite real
coordinates. For the affine angular pencil the transversality hypothesis concerns only
its allowed directions.
-/

noncomputable section

open Module GlobalEmbedding.Upgrade Set Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff

namespace CriticalEmbedding.NewBatch01

variable {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- The actual kernel-to-cokernel operator is real analytic on the invertible-pivot set. -/
theorem analyticAt_rankQSchur (B C : S →L[ℝ] W)
    (hA : (rankQBlockA B C).IsInvertible) : AnalyticAt ℝ (rankQSchur B) C := by
  have hA' : ContDiff ℝ ω (rankQBlockA B) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hN : ContDiff ℝ ω (rankQBlockN B) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hM : ContDiff ℝ ω (rankQBlockM B) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hD : ContDiff ℝ ω (rankQBlockD B) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hInv := hA.contDiffAt_map_inverse.comp C hA'.contDiffAt
  exact (hD.contDiffAt.sub (hM.contDiffAt.clm_comp (hInv.clm_comp hN.contDiffAt))).analyticAt

variable {r : ℕ}

/-- Entry coordinates on the actual reference kernel and orthogonal cokernel. -/
def schurOperatorCoordinates (B : S →L[ℝ] W)
    (b : Basis (Fin r) ℝ B.ker) (c : Basis (Fin r) ℝ B.rangeᗮ) :
    (B.ker →L[ℝ] B.rangeᗮ) ≃L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  (LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix b c)).toContinuousLinearEquiv

/-- The matrix coordinate representation preserves the rank in the original split. -/
theorem rank_schurOperatorCoordinates (B : S →L[ℝ] W)
    (b : Basis (Fin r) ℝ B.ker) (c : Basis (Fin r) ℝ B.rangeᗮ)
    (M : B.ker →L[ℝ] B.rangeᗮ) :
    (schurOperatorCoordinates B b c M).rank = finrank ℝ M.range := by
  change (LinearMap.toMatrix b c M.toLinearMap).rank = _
  rw [Matrix.rank_eq_finrank_range_toLin _ c b, Matrix.toLin_toMatrix]

/-- The full nearby operator's rank is its reference rank plus the coordinate Schur rank. -/
theorem actual_pencil_rank_eq_add_schur_matrix_rank (B C : S →L[ℝ] W)
    (b : Basis (Fin r) ℝ B.ker) (c : Basis (Fin r) ℝ B.rangeᗮ)
    (hA : (rankQBlockA B C).IsInvertible) :
    finrank ℝ C.range = finrank ℝ B.range +
      (schurOperatorCoordinates B b c (rankQSchur B C)).rank := by
  rw [rank_schurOperatorCoordinates]
  exact rankQSchur_finrank_range B C hA

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- Package the centered coordinate map, its exact derivative, and its true analyticity on
the very same parameter pencil. The pencil supplies its allowed linear variations. -/
theorem actual_pencil_schur_data (B : S →L[ℝ] W)
    (b : Basis (Fin r) ℝ B.ker) (c : Basis (Fin r) ℝ B.rangeᗮ)
    (D : P →L[ℝ] (S →L[ℝ] W)) :
    let e := schurOperatorCoordinates B b c
    let K := fun x : P => e (rankQSchur B (B + D x))
    K 0 = 0 ∧ AnalyticAt ℝ K 0 ∧
      HasFDerivAt K (e.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)) 0 := by
  let e : (B.ker →L[ℝ] B.rangeᗮ) ≃L[ℝ] Matrix (Fin r) (Fin r) ℝ := schurOperatorCoordinates B b c
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have ha : AnalyticAt ℝ (fun x : P => B + D x) 0 := analyticAt_const.add (D.analyticAt 0)
  have hs : AnalyticAt ℝ (fun x : P => rankQSchur B (B + D x)) 0 :=
    (analyticAt_rankQSchur B B hi).comp_of_eq ha (by simp)
  have hsu := rankQSchur_hasFDerivAt_add_packet B D
  have he : AnalyticAt ℝ (fun x : P => e (rankQSchur B (B + D x))) 0 :=
    AnalyticAt.comp (g := (e : (B.ker →L[ℝ] B.rangeᗮ) → Matrix (Fin r) (Fin r) ℝ))
      (f := fun x : P => rankQSchur B (B + D x))
      (ContinuousLinearEquiv.analyticAt (𝕜 := ℝ) (E := B.ker →L[ℝ] B.rangeᗮ)
        (F := Matrix (Fin r) (Fin r) ℝ) e (rankQSchur B (B + D 0))) hs
  have heD : HasFDerivAt (fun x : P => e (rankQSchur B (B + D x)))
      (e.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)) 0 := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := P) (F := B.ker →L[ℝ] B.rangeᗮ)
      (G := Matrix (Fin r) (Fin r) ℝ) 0 e.toContinuousLinearMap.hasFDerivAt hsu
  exact ⟨by simp, he, heD⟩

/-- Ordinary nonvanishing in the original parameter space of the actual affine pencil.
The rank on the elected test point is computed from the full operator. -/
theorem ordinary_test_of_transverse_operator_pencil (hr : 4 ≤ r)
    (B : S →L[ℝ] W) (b : Basis (Fin r) ℝ B.ker) (c : Basis (Fin r) ℝ B.rangeᗮ)
    (D : P →L[ℝ] (S →L[ℝ] W)) (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧
      ∀ O : Set P, IsOpen O →
        (∃ x ∈ O ∩ U, finrank ℝ (B + D x).range = finrank ℝ B.range + (r - 2)) →
        ∀ Q : QuadraticForm ℝ (ℝ × P), Q ≠ 0 →
          ∃ x ∈ O ∩ U, finrank ℝ (B + D x).range = finrank ℝ B.range + (r - 2) ∧
            Q (1,x) ≠ 0 := by
  let e := schurOperatorCoordinates B b c
  let K := fun x : P => e (rankQSchur B (B + D x))
  let T := e.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)
  obtain ⟨h0,ha,hder⟩ := actual_pencil_schur_data B b c D
  have ht : Function.Surjective T := e.surjective.comp hD
  obtain ⟨U,hU,hU0,hu⟩ := exists_ordinary_test_neighborhood_of_analytic_submersion hr K T
    h0 ha hder ht
  let V := {x : P | (rankQBlockA B (B + D x)).IsInvertible}
  have hV : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff B).continuous.comp (continuous_const.add D.continuous))
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hV0 : (0 : P) ∈ V := by simpa [V] using hi
  have hrank (x : P) (hx : x ∈ V) :
      finrank ℝ (B + D x).range = finrank ℝ B.range + (K x).rank :=
    actual_pencil_rank_eq_add_schur_matrix_rank B (B + D x) b c hx
  refine ⟨U ∩ V,hU.inter hV,⟨hU0,hV0⟩,?_⟩
  intro O hO hne Q hQ
  obtain ⟨x,hx,hrx⟩ := hne
  have hx' : (K x).rank = r - 2 := Nat.add_left_cancel ((hrank x hx.2.2).symm.trans hrx)
  obtain ⟨z,hz,hrz,hq⟩ := hu (O ∩ V) (hO.inter hV) ⟨x,⟨⟨hx.1,hx.2.2⟩,hx.2.1⟩,hx'⟩ Q hQ
  exact ⟨z,⟨hz.1.1,hz.2,hz.1.2⟩,(hrank z hz.1.2).trans (congrArg _ hrz),hq⟩

/-- For a square pencil the ordinary condition is exactly two-dimensional kernel
of the original operator. The finite bases are selected from rank-nullity. -/
theorem ordinary_test_of_square_pencil (hr : 4 ≤ r) (B : S →L[ℝ] W)
    (hsquare : finrank ℝ S = finrank ℝ W) (hcorank : finrank ℝ B.ker = r)
    (D : P →L[ℝ] (S →L[ℝ] W)) (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧
      ∀ O : Set P, IsOpen O → (∃ x ∈ O ∩ U, finrank ℝ (B + D x).ker = 2) →
        ∀ Q : QuadraticForm ℝ (ℝ × P), Q ≠ 0 →
          ∃ x ∈ O ∩ U, finrank ℝ (B + D x).ker = 2 ∧ Q (1,x) ≠ 0 := by
  have hnull : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ S :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have horth := B.range.finrank_add_finrank_orthogonal
  have hc : finrank ℝ B.rangeᗮ = r := by omega
  let b := finBasisOfFinrankEq ℝ B.ker hcorank
  let c := finBasisOfFinrankEq ℝ B.rangeᗮ hc
  obtain ⟨U,ho,h0,hU⟩ := ordinary_test_of_transverse_operator_pencil hr B b c D hD
  have hi (x : P) : finrank ℝ (B + D x).ker = 2 ↔
      finrank ℝ (B + D x).range = finrank ℝ B.range + (r - 2) := by
    have hx : finrank ℝ (B + D x).range + finrank ℝ (B + D x).ker = finrank ℝ S :=
      (B + D x).toLinearMap.finrank_range_add_finrank_ker
    omega
  refine ⟨U,ho,h0,?_⟩
  intro O hO hn Q hQ
  obtain ⟨x,hx,hk⟩ := hn
  obtain ⟨z,hz,hzR,hq⟩ := hU O hO ⟨x,hx,(hi x).mp hk⟩ Q hQ
  exact ⟨z,hz,(hi z).mpr hzR,hq⟩

end CriticalEmbedding.NewBatch01
