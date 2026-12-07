import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Definite real test planes and their Grassmann graph neighborhoods

A signed inertia index is computed from a Sylvester diagonalization of
the specified quadratic form. It equals the maximum dimension of a
subspace on which that same signed form is positive definite. The signed
condition is open in every Grassmann graph chart.
-/

noncomputable section

open Set Module Metric

namespace CriticalEmbedding.SignedPencils.P03

section Inertia

variable {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]

private def sylvesterWeights (Q : QuadraticForm ℝ A) : Fin (finrank ℝ A) → ℝ :=
  Classical.choose Q.equivalent_one_zero_neg_one_weighted_sum_squared

private def sylvesterEquiv (Q : QuadraticForm ℝ A) :
    Q.IsometryEquiv (QuadraticMap.weightedSumSquares ℝ (sylvesterWeights Q)) :=
  Classical.choice (Classical.choose_spec Q.equivalent_one_zero_neg_one_weighted_sum_squared).2

private abbrev SignedCoordinate (Q : QuadraticForm ℝ A) (s : ℝ) :=
  {i : Fin (finrank ℝ A) // 0 < s*sylvesterWeights Q i}

def signedInertiaIndex (Q : QuadraticForm ℝ A) (s : ℝ) : ℕ :=
  Fintype.card (SignedCoordinate Q s)

private def signedCoordinateInsert (Q : QuadraticForm ℝ A) (s : ℝ) :
    (SignedCoordinate Q s → ℝ) →ₗ[ℝ] (Fin (finrank ℝ A) → ℝ) :=
  LinearMap.pi (fun i => if h : 0 < s*sylvesterWeights Q i then LinearMap.proj ⟨i,h⟩ else 0)

private theorem signedCoordinateInsert_injective (Q : QuadraticForm ℝ A) (s : ℝ) :
    Function.Injective (signedCoordinateInsert Q s) := by
  intro x y h
  funext j
  simpa [signedCoordinateInsert,j.property] using congrFun h j.val

private theorem signedQuadratic_diagonal (Q : QuadraticForm ℝ A) (s : ℝ) (x : A) :
    s*Q x = ∑ i, (s*sylvesterWeights Q i)*((sylvesterEquiv Q x) i)^2 := by
  rw [← (sylvesterEquiv Q).map_app,QuadraticMap.weightedSumSquares_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_eq_mul]
  ring

private theorem inserted_positive (Q : QuadraticForm ℝ A) (s : ℝ)
    (x : SignedCoordinate Q s → ℝ) (hx : x ≠ 0) :
    0 < s*Q ((sylvesterEquiv Q).symm (signedCoordinateInsert Q s x)) := by
  rw [signedQuadratic_diagonal,(sylvesterEquiv Q).apply_symm_apply]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  apply Finset.sum_pos'
  · intro i _
    by_cases h : 0 < s*sylvesterWeights Q i
    · exact mul_nonneg h.le (sq_nonneg _)
    · simp [signedCoordinateInsert,h]
  · refine ⟨j.val,Finset.mem_univ _,?_⟩
    simpa [signedCoordinateInsert,j.property] using mul_pos j.property (sq_pos_of_ne_zero hj)

/-- Keeping the signed diagonal coordinates gives a genuine plane of
every dimension at most the corresponding inertia count. -/
theorem exists_definite_testPlane_of_index (Q : QuadraticForm ℝ A) (s : ℝ) {k : ℕ}
    (hk : k ≤ signedInertiaIndex Q s) :
    ∃ D : Submodule ℝ A, finrank ℝ D = k ∧ ∀ x ∈ D, x ≠ 0 → 0 < s*Q x := by
  let E := SignedCoordinate Q s → ℝ
  have he : finrank ℝ (Fin k → ℝ) ≤ finrank ℝ E := by simpa [E,signedInertiaIndex] using hk
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp he
  let L := (sylvesterEquiv Q).symm.toLinearEquiv.toLinearMap.comp ((signedCoordinateInsert Q s).comp f)
  have hL : Function.Injective L := (sylvesterEquiv Q).symm.injective.comp
    ((signedCoordinateInsert_injective Q s).comp hf)
  refine ⟨L.range,?_,?_⟩
  · simpa using (LinearEquiv.ofInjective L hL).symm.finrank_eq
  · rintro _ ⟨v,rfl⟩ hv
    apply inserted_positive
    intro hz
    apply hv
    change (sylvesterEquiv Q).symm (signedCoordinateInsert Q s (f v)) = 0
    rw [hz,map_zero,map_zero]

/-- Restriction to the signed diagonal coordinates is injective on every
definite plane. In particular the count used above is independent of the
chosen Sylvester decomposition. -/
theorem definite_testPlane_finrank_le_index (Q : QuadraticForm ℝ A) (s : ℝ) (D : Submodule ℝ A)
    (hD : ∀ x ∈ D, x ≠ 0 → 0 < s*Q x) : finrank ℝ D ≤ signedInertiaIndex Q s := by
  let L : D →ₗ[ℝ] (SignedCoordinate Q s → ℝ) := LinearMap.pi (fun i =>
    (LinearMap.proj i.val).comp ((sylvesterEquiv Q).toLinearEquiv.toLinearMap.comp D.subtype))
  have hinj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    by_contra h
    have hp := hD x x.property (fun hv => h (Subtype.ext hv))
    rw [signedQuadratic_diagonal] at hp
    apply (not_lt_of_ge (Finset.sum_nonpos (s := Finset.univ) (fun i _ => ?_))) hp
    by_cases hi : 0 < s*sylvesterWeights Q i
    · have hz := congrFun (show L x = 0 from hx) ⟨i,hi⟩
      change sylvesterEquiv Q (x : A) i = 0 at hz
      simp [hz]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  simpa [signedInertiaIndex] using LinearMap.finrank_le_finrank_of_injective hinj

end Inertia

section Chart

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem continuous_real_quadratic (Q : QuadraticForm ℝ A) : Continuous Q := by
  let e := (sylvesterEquiv Q).toLinearEquiv.toContinuousLinearEquiv
  have h : (fun x => Q x) = fun x => ∑ i, sylvesterWeights Q i * (e x i * e x i) := by
    funext x
    rw [← (sylvesterEquiv Q).map_app,QuadraticMap.weightedSumSquares_apply]
    rfl
  change Continuous (fun x => Q x)
  rw [h]
  fun_prop

def testPlaneGraphLift (D W : Submodule ℝ A) (L : D →L[ℝ] W) : D →L[ℝ] A :=
  D.subtypeL + W.subtypeL.comp L

def testPlaneGraph (D W : Submodule ℝ A) (L : D →L[ℝ] W) : Submodule ℝ A :=
  (testPlaneGraphLift D W L).range

private theorem project_graph (D W : Submodule ℝ A) (h : IsCompl D W)
    (L : D →L[ℝ] W) (x : D) : D.projectionOnto W h (testPlaneGraphLift D W L x) = x := by
  change D.projectionOnto W h ((x : A)+(L x : A)) = x
  rw [map_add,Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_right,add_zero]

theorem testPlaneGraphLift_injective (D W : Submodule ℝ A) (h : IsCompl D W) (L : D →L[ℝ] W) :
    Function.Injective (testPlaneGraphLift D W L) :=
  Function.LeftInverse.injective (project_graph D W h L)

theorem testPlaneGraph_finrank (D W : Submodule ℝ A) (h : IsCompl D W) (L : D →L[ℝ] W) :
    finrank ℝ (testPlaneGraph D W L) = finrank ℝ D :=
  (LinearEquiv.ofInjective (testPlaneGraphLift D W L).toLinearMap (testPlaneGraphLift_injective D W h L)).symm.finrank_eq

theorem testPlaneGraph_zero (D W : Submodule ℝ A) : testPlaneGraph D W 0 = D := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    simpa [testPlaneGraphLift] using y.property
  · intro hx
    exact ⟨⟨x,hx⟩,by simp [testPlaneGraphLift]⟩

theorem testPlaneGraph_injective (D W : Submodule ℝ A) (h : IsCompl D W) :
    Function.Injective (testPlaneGraph D W) := by
  intro L M he
  ext x : 1
  have hx : testPlaneGraphLift D W L x ∈ testPlaneGraph D W M := by rw [← he]; exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hx
  have hxy := congrArg (D.projectionOnto W h) hy
  change D.projectionOnto W h (testPlaneGraphLift D W M y) =
    D.projectionOnto W h (testPlaneGraphLift D W L x) at hxy
  rw [project_graph,project_graph] at hxy
  subst y
  apply Subtype.ext
  change (x : A)+(M x : A) = x+(L x : A) at hy
  exact (add_left_cancel hy).symm

theorem testPlaneGraph_isCompl (D W : Submodule ℝ A) (h : IsCompl D W) (L : D →L[ℝ] W) :
    IsCompl (testPlaneGraph D W L) W := by
  let p := W.projectionOnto D h.symm - L.toLinearMap.comp (D.projectionOnto W h)
  have hp (w : W) : p (w : A) = w := by simp [p]
  suffices hg : testPlaneGraph D W L = p.ker by
    rw [hg]
    exact (LinearMap.isCompl_of_proj hp).symm
  ext x
  constructor
  · rintro ⟨d,rfl⟩
    change p ((d : A)+(L d : A)) = 0
    simp [p]
  · intro hx
    obtain ⟨d,w,hdw,_⟩ := Submodule.existsUnique_add_of_isCompl h x
    have he : p ((d : A)+(w : A)) = 0 := by rw [hdw]; exact hx
    have hw : w = L d := by simpa [p,sub_eq_zero] using he
    exact ⟨d,by change (d : A)+(L d : A) = x; rw [← hw]; exact hdw⟩

/-- The graph parameters cover the entire affine Grassmann chart: every
complement of the fixed `W` is represented by one and only one map. -/
theorem existsUnique_testPlaneGraph (D W : Submodule ℝ A) (h : IsCompl D W)
    (P : Submodule ℝ A) (hP : IsCompl P W) :
    ∃! L : D →L[ℝ] W, testPlaneGraph D W L = P := by
  let L : D →L[ℝ] W := -((W.projectionOnto P hP.symm).comp D.subtype).toContinuousLinearMap
  have hL (d : D) : testPlaneGraphLift D W L d = (P.projectionOnto W hP (d : A) : A) := by
    have he := Submodule.projection_add_projection_eq_self hP (d : A)
    change (P.projectionOnto W hP (d : A) : A)+(W.projectionOnto P hP.symm (d : A) : A) = d at he
    change (d : A) + -(W.projectionOnto P hP.symm (d : A) : A) = _
    simpa only [sub_eq_add_neg] using (eq_sub_of_add_eq he).symm
  have heq : testPlaneGraph D W L = P := by
    ext x
    constructor
    · rintro ⟨d,rfl⟩
      change testPlaneGraphLift D W L d ∈ P
      rw [hL]
      exact (P.projectionOnto W hP (d : A)).property
    · intro hx
      obtain ⟨d,w,hdw,_⟩ := Submodule.existsUnique_add_of_isCompl h x
      have he := congrArg (P.projectionOnto W hP) hdw
      rw [map_add,Submodule.projectionOnto_apply_right,add_zero,
        Submodule.projectionOnto_apply_of_mem_left hP hx] at he
      exact ⟨d,(hL d).trans (congrArg Subtype.val he)⟩
  exact ⟨L,heq,fun M hM => testPlaneGraph_injective D W h (hM.trans heq.symm)⟩

private theorem graph_unit_criterion (Q : QuadraticForm ℝ A) (s : ℝ) (D W : Submodule ℝ A)
    (h : IsCompl D W) (L : D →L[ℝ] W) :
    (∀ v ∈ testPlaneGraph D W L, v ≠ 0 → 0 < s*Q v) ↔
      ∀ x ∈ sphere (0 : D) 1, 0 < s*Q (testPlaneGraphLift D W L x) := by
  constructor
  · intro hp x hx
    have hn : x ≠ 0 := by intro hz; simp [hz,mem_sphere_zero_iff_norm] at hx
    exact hp _ ⟨x,rfl⟩ (fun hz => hn ((testPlaneGraphLift_injective D W h L) (hz.trans (map_zero _).symm)))
  · rintro hp _ ⟨x,rfl⟩ hx
    change testPlaneGraphLift D W L x ≠ 0 at hx
    change 0 < s * Q (testPlaneGraphLift D W L x)
    have hn : x ≠ 0 := by intro hz; exact hx (hz ▸ map_zero _)
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hn
    have hv : ‖x‖⁻¹ • x ∈ sphere (0 : D) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hn
    have hp' := hp _ hv
    rw [map_smul,Q.map_smul,smul_eq_mul] at hp'
    have he : s * (‖x‖⁻¹ * ‖x‖⁻¹ * Q (testPlaneGraphLift D W L x)) =
        (‖x‖⁻¹ * ‖x‖⁻¹) * (s * Q (testPlaneGraphLift D W L x)) := by ring
    rw [he] at hp'
    exact (mul_pos_iff_of_pos_left (mul_pos (inv_pos.mpr hr) (inv_pos.mpr hr))).mp hp'

set_option maxHeartbeats 800000 in
/-- Strict definiteness is an open subset in the entire graph chart,
including planes of dimension zero. -/
theorem isOpen_definite_graphs (Q : QuadraticForm ℝ A) (s : ℝ) (D W : Submodule ℝ A)
    (h : IsCompl D W) :
    IsOpen {L : D →L[ℝ] W | ∀ v ∈ testPlaneGraph D W L, v ≠ 0 → 0 < s*Q v} := by
  let U : Set ((D →L[ℝ] W) × D) := {p | 0 < s*Q (testPlaneGraphLift D W p.1 p.2)}
  have hU : IsOpen U := by
    apply isOpen_lt continuous_const
    change Continuous (fun p : (D →L[ℝ] W) × D => s*Q ((p.2 : A)+(p.1 p.2 : A)))
    have heval : Continuous (fun p : (D →L[ℝ] W) × D => p.1 p.2) :=
      Continuous.clm_apply (𝕜 := ℝ) (E := D) (F := W) continuous_fst continuous_snd
    exact continuous_const.mul ((continuous_real_quadratic Q).comp
      ((continuous_subtype_val.comp continuous_snd).add
        (continuous_subtype_val.comp heval)))
  apply isOpen_iff_mem_nhds.mpr
  intro L hL
  have hprod : ({L} : Set (D →L[ℝ] W)) ×ˢ sphere (0 : D) 1 ⊆ U := by
    rintro ⟨M,x⟩ ⟨hM,hx⟩
    have e : M = L := Set.mem_singleton_iff.mp hM
    subst M
    exact (graph_unit_criterion Q s D W h L).mp hL x hx
  obtain ⟨V,T,hV,_,hLV,hST,hgood⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : D) 1) hU hprod
  apply Filter.mem_of_superset (hV.mem_nhds (hLV (mem_singleton L)))
  intro M hM
  apply (graph_unit_criterion Q s D W h M).mpr
  intro x hx
  exact hgood (show (M,x) ∈ V ×ˢ T from ⟨hM,hST hx⟩)

/-- The index gives both a strictly definite `k`-plane and a nonempty
open graph neighborhood of planes of the same sign and dimension. -/
theorem exists_definite_testPlane_graph_neighborhood (Q : QuadraticForm ℝ A) (s : ℝ) {k : ℕ}
    (hk : k ≤ signedInertiaIndex Q s) :
    ∃ D W : Submodule ℝ A, IsCompl D W ∧ finrank ℝ D = k ∧
      (∀ x ∈ D, x ≠ 0 → 0 < s*Q x) ∧
      ∃ U : Set (D →L[ℝ] W), IsOpen U ∧ 0 ∈ U ∧ ∀ L ∈ U,
        finrank ℝ (testPlaneGraph D W L) = k ∧
        ∀ x ∈ testPlaneGraph D W L, x ≠ 0 → 0 < s*Q x := by
  obtain ⟨D,hD,hpos⟩ := exists_definite_testPlane_of_index Q s hk
  obtain ⟨W,hW⟩ := D.exists_isCompl
  refine ⟨D,W,hW,hD,hpos,_,isOpen_definite_graphs Q s D W hW,?_,?_⟩
  · simpa only [Set.mem_setOf_eq,testPlaneGraph_zero] using hpos
  · intro L hL
    exact ⟨(testPlaneGraph_finrank D W hW L).trans hD,hL⟩

end Chart

end CriticalEmbedding.SignedPencils.P03
