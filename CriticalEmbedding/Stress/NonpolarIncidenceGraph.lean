import CriticalEmbedding.Stress.SphereHemisphereChart
import CriticalEmbedding.Stress.NonpolarHeights
import CriticalEmbedding.Stress.NamedRowDetection
import GlobalEmbedding.Paper.RegularLevelLocalGraph
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Local zero-level parametrization of the physical scalar incidence at a
fixed mark. The variables are radial tangents to the actual energy spheres.
The radius, rows, left-line representative and input columns remain fixed. -/

noncomputable section
open Set
open scoped InnerProductSpace BigOperators ContDiff

namespace CriticalEmbedding.Stress

variable {E W I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I]

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Columns" => PiLp 2 (fun _ : Fin 4 => E)

/-- Recover a whole physical coefficient operator from its four energy columns. -/
def operatorOfEnergyColumns (v : Columns) : D₄ →ₗ[ℝ] E :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr ℝ (fun i => v i)

@[simp] theorem fourEnergyColumns_operatorOfEnergyColumns (v : Columns) :
    fourEnergyColumns (operatorOfEnergyColumns v) = v := by
  ext i
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr_basis ℝ _ i

/-- Product of the true four-column tangent hyperplanes at the supplied coefficients. -/
abbrev fixedMarkTangents (A : I → D₄ →ₗ[ℝ] E) :=
  (i : I) → (innerSL ℝ (fourEnergyColumns (A i))).ker

private def markColumn (A : I → D₄ →ₗ[ℝ] E) (i : I) : fixedMarkTangents A →L[ℝ] Columns :=
  (innerSL ℝ (fourEnergyColumns (A i))).ker.subtypeL.comp (ContinuousLinearMap.proj i)

/-- The same marked rows evaluated on the actual hemispherical coefficient family. -/
def fixedMarkIncidence (row : I → W →L[ℝ] ℝ) (A : I → D₄ →ₗ[ℝ] E) (R : I → ℝ)
    (l : E) (r : I → D₄) (H : fixedMarkTangents A) : W →L[ℝ] ℝ :=
  ∑ i, ⟪heightRieszColumns l (r i),
    hemispherePoint (R i) (fourEnergyColumns (A i)) (markColumn A i H)⟫_ℝ • row i

theorem fixedMarkIncidence_apply (row : I → W →L[ℝ] ℝ) (A : I → D₄ →ₗ[ℝ] E) (R : I → ℝ)
    (l : E) (r : I → D₄) (H : fixedMarkTangents A) (w : W) :
    fixedMarkIncidence row A R l r H w = ∑ i, row i w *
      ⟪l, operatorOfEnergyColumns (hemispherePoint (R i) (fourEnergyColumns (A i)) (H i)) (r i)⟫_ℝ := by
  simp only [fixedMarkIncidence, sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  let P := hemispherePoint (R i) (fourEnergyColumns (A i)) (H i)
  change ⟪heightRieszColumns l (r i), P⟫_ℝ * row i w = row i w * ⟪l, operatorOfEnergyColumns P (r i)⟫_ℝ
  have hid := inner_heightRieszColumns l (r i) (operatorOfEnergyColumns P)
  rw [fourEnergyColumns_operatorOfEnergyColumns] at hid
  rw [hid, mul_comm]

private def markHeight (A : I → D₄ →ₗ[ℝ] E) (l : E) (r : I → D₄) (i : I) :
    fixedMarkTangents A →L[ℝ] ℝ :=
  (innerSL ℝ (heightRieszColumns l (r i))).comp (markColumn A i)

/-- The actual coordinate differential of the fixed-mark equation at the origin. -/
def fixedMarkIncidenceLinear (row : I → W →L[ℝ] ℝ) (A : I → D₄ →ₗ[ℝ] E)
    (l : E) (r : I → D₄) : fixedMarkTangents A →L[ℝ] (W →L[ℝ] ℝ) :=
  ∑ i, (markHeight A l r i).smulRight (row i)

theorem fixedMarkIncidence_contDiff (row : I → W →L[ℝ] ℝ) (A : I → D₄ →ₗ[ℝ] E)
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (l : E) (r : I → D₄) :
    ContDiff ℝ ∞ (fixedMarkIncidence row A R l r) := by
  apply ContDiff.sum
  intro i _
  have h := (hemispherePoint_contDiff (hR i) (fourEnergyColumns (A i)) ∞).comp
    (markColumn A i).contDiff
  exact ((innerSL ℝ (heightRieszColumns l (r i))).contDiff.comp h).smul contDiff_const

theorem fixedMarkIncidence_hasFDerivAt (row : I → W →L[ℝ] ℝ) (A : I → D₄ →ₗ[ℝ] E)
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (l : E) (r : I → D₄) :
    HasFDerivAt (fixedMarkIncidence row A R l r) (fixedMarkIncidenceLinear row A l r) 0 := by
  apply HasFDerivAt.fun_sum
  intro i _
  let p := markColumn A i
  let u := heightRieszColumns l (r i)
  have hp : HasFDerivAt (hemispherePoint (R i) (fourEnergyColumns (A i)))
      (ContinuousLinearMap.id ℝ Columns) (p 0) := by
    rw [map_zero]
    exact hemispherePoint_hasFDerivAt_zero (hR i) _
  have hcol : HasFDerivAt (fun H => hemispherePoint (R i) (fourEnergyColumns (A i)) (p H)) p 0 :=
    hp.comp 0 p.hasFDerivAt
  have hheight : HasFDerivAt (fun H => ⟪u, hemispherePoint (R i) (fourEnergyColumns (A i)) (p H)⟫_ℝ)
      (markHeight A l r i) 0 := (innerSL ℝ u).hasFDerivAt.comp 0 hcol
  exact hheight.smul_const (row i)

theorem fixedMarkIncidenceLinear_surjective [DecidableEq I]
    (row : I → W →L[ℝ] ℝ) (A : I → D₄ →ₗ[ℝ] E) (l : E) (r : I → D₄)
    (hnon : ∀ i, heightRieszColumns l (r i) ∉ Submodule.span ℝ {fourEnergyColumns (A i)})
    (k : ℕ) (hk : k ≤ Fintype.card I) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ s : Finset I, s.card = k → ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row i w) ^ 2) :
    Function.Surjective (fixedMarkIncidenceLinear row A l r) := by
  have hfull := full_row_floor_of_named_lists (fun i => (row i).toLinearMap) k hk κ hfloor
  have hdetect (w : W) (hw : ∀ i, (row i).toLinearMap w = 0) : w = 0 := by
    by_contra hn
    exact (not_le_of_gt (mul_pos hκ (pow_pos (norm_pos_iff.mpr hn) 2))) (by simpa [hw] using hfull w)
  intro T
  obtain ⟨d, hd⟩ := exists_tensor_sum_of_detects (fun i => (row i).toLinearMap) hdetect T.toLinearMap
  choose v htan hvalue using fun i => exists_nonpolar_height_tangent
    (fourEnergyColumns (A i)) (heightRieszColumns l (r i)) (hnon i) (d i)
  let H : fixedMarkTangents A := fun i => ⟨v i, htan i⟩
  refine ⟨H, ?_⟩
  ext w
  have hread (i : I) : markHeight A l r i H = d i := hvalue i
  simpa only [fixedMarkIncidenceLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, hread, ContinuousLinearMap.coe_coe, smul_eq_mul, mul_comm]
    using hd w

/-- At an actual fixed-mark root, the incidence in these coefficient charts
has a smooth local zero-level parametrization of codimension `finrank ℝ W`.
The other marks and their varying fibers do not enter this fixed-mark result. -/
theorem fixedMarkIncidence_regular_level [DecidableEq I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (row : I → W →L[ℝ] ℝ) (A : I → D₄ →ₗ[ℝ] E) (R : I → ℝ)
    (hR : ∀ i, 0 < R i) (henergy : ∀ i, ‖fourEnergyColumns (A i)‖ = R i)
    (l : E) (r : I → D₄)
    (hnon : ∀ i, heightRieszColumns l (r i) ∉ Submodule.span ℝ {fourEnergyColumns (A i)})
    (k : ℕ) (hk : k ≤ Fintype.card I) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ s : Finset I, s.card = k → ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row i w) ^ 2)
    (hroot : ∀ w, ∑ i, row i w * ⟪l, A i (r i)⟫_ℝ = 0) :
    let f := fixedMarkIncidence row A R l r
    let K := (fderiv ℝ f 0).ker
    (∀ H : fixedMarkTangents A, ∀ i, ‖hemispherePoint (R i) (fourEnergyColumns (A i)) (H i)‖ = R i) ∧
      Module.finrank ℝ K + Module.finrank ℝ W = Module.finrank ℝ (fixedMarkTangents A) ∧
      ∃ (U : Set (fixedMarkTangents A)) (V : Set K) (g : K → fixedMarkTangents A),
        IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ ContDiffOn ℝ ∞ g V ∧ g '' V = U ∩ f ⁻¹' {0} := by
  let f := fixedMarkIncidence row A R l r
  have hz : f 0 = 0 := by
    ext w
    simpa only [f, fixedMarkIncidence, map_zero, hemispherePoint_zero (hR _), inner_heightRieszColumns,
      sum_apply, smul_apply, smul_eq_mul, zero_apply, mul_comm]
      using hroot w
  have hd : Function.Surjective (fderiv ℝ f 0) := by
    rw [(fixedMarkIncidence_hasFDerivAt row A R hR l r).fderiv]
    exact fixedMarkIncidenceLinear_surjective row A l r hnon k hk κ hκ hfloor
  obtain ⟨hdim, U, V, g, hU, h0U, _, hV, h0V, hg, him⟩ :=
    GlobalEmbedding.Paper.regular_level_local_graph isOpen_univ
      (fixedMarkIncidence_contDiff row A R hR l r).contDiffOn (mem_univ (0 : fixedMarkTangents A)) hz hd
  have hdual : Module.finrank ℝ (W →L[ℝ] ℝ) = Module.finrank ℝ W :=
    (LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (W →L[ℝ] ℝ)).symm.finrank_eq.trans
      (Subspace.dual_finrank_eq (K := ℝ) (V := W))
  refine ⟨fun H i => (hemispherePoint_mem (hR i) (henergy i) (H i).property).1, ?_,
    U, V, g, hU, h0U, hV, h0V, hg, him⟩
  rwa [hdual] at hdim

#print axioms fourEnergyColumns_operatorOfEnergyColumns
#print axioms fixedMarkIncidence_apply
#print axioms fixedMarkIncidence_contDiff
#print axioms fixedMarkIncidence_hasFDerivAt
#print axioms fixedMarkIncidenceLinear_surjective
#print axioms fixedMarkIncidence_regular_level

end CriticalEmbedding.Stress
