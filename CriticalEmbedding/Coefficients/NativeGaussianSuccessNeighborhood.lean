import CriticalEmbedding.SignedPencils.P04.PhysicalCubicFailureCharts
import CriticalEmbedding.Coefficients.RewrittenIntegerWindow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! Open Gaussian tests on the invariant contraction coordinates of the actual packet. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Matrix CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.SignedPencils.P04
open scoped Topology Matrix.Norms.Elementwise BigOperators Classical

section Targets

local notation "Index" => Fin 96
local notation "Vector" => (Index → ℝ)

private def symFromTriangle (t : CubicSymmetricCoordinates) : CubicRankMatrix := fun i j =>
  if h : i.val≤j.val then t j ⟨i.val,by omega⟩ else t i ⟨j.val,by omega⟩

private def altFromTriangle (t : CubicAlternatingCoordinates) : CubicRankMatrix := fun i j =>
  if h : i.val < j.val then t j ⟨i.val,h⟩
  else if h : j.val < i.val then -(t i ⟨j.val,h⟩) else 0

private theorem symFromTriangle_recovers (A : CubicRankMatrix) (sym : A.IsSymm) :
    symFromTriangle (symmetricCubicEntries A)=A := by
  ext i j
  by_cases h : i.val≤j.val
  · simp only [symFromTriangle,dif_pos h,symmetricCubicEntries]
  · simp only [symFromTriangle,dif_neg h,symmetricCubicEntries]
    exact congrFun (congrFun sym i) j

private theorem altFromTriangle_recovers (A : CubicRankMatrix) (skew : A.transpose= -A) :
    altFromTriangle (alternatingCubicEntries A)=A := by
  ext i j
  have neg (i j : Index) : A j i= -(A i j) := congrFun (congrFun skew i) j
  by_cases lesser : i.val < j.val
  · simp only [altFromTriangle,dif_pos lesser,alternatingCubicEntries]
  by_cases greater : j.val < i.val
  · simp only [altFromTriangle,dif_neg lesser,dif_pos greater,alternatingCubicEntries]
    exact (neg j i).symm
  have eq : i=j := Fin.ext (by omega)
  subst j
  simp only [altFromTriangle,dif_neg lesser]
  linarith only [neg i i]

private theorem symFromTriangle_cont : Continuous symFromTriangle := by
  apply continuous_matrix
  intro i j
  by_cases x : i.val≤j.val
  · simp only [symFromTriangle,dif_pos x]
    exact (continuous_apply (⟨i.val,Nat.lt_succ_of_le x⟩ : Fin (j.val+1))).comp (continuous_apply j)
  · simp only [symFromTriangle,dif_neg x]
    exact (continuous_apply (⟨j.val,by omega⟩ : Fin (i.val+1))).comp (continuous_apply i)

private theorem altFromTriangle_cont : Continuous altFromTriangle := by
  apply continuous_matrix
  intro i j
  by_cases x : i.val < j.val
  · simp only [altFromTriangle,dif_pos x]
    exact (continuous_apply (⟨i.val,x⟩ : Fin j.val)).comp (continuous_apply j)
  by_cases y : j.val < i.val
  · simp only [altFromTriangle,dif_neg x,dif_pos y]
    have hji : Continuous (fun t : CubicAlternatingCoordinates => t i ⟨j.val,y⟩) :=
      (continuous_apply (⟨j.val,y⟩ : Fin i.val)).comp (continuous_apply i)
    exact hji.neg
  · simp only [altFromTriangle,dif_neg x,dif_neg y]
    exact continuous_const

private def evalDual : Module.Dual ℝ Vector →ₗ[ℝ] Vector :=
  LinearMap.pi fun k => LinearMap.applyₗ (R := ℝ) (Pi.single k 1)

private theorem evalDual_injective : Injective evalDual := by
  intro u v eq
  apply (Pi.basisFun ℝ Index).ext
  intro i
  rw [Pi.basisFun_apply]
  exact congrFun eq i

private def altRow (a : CubicAlternatingCoordinates) (v : Vector) : Vector :=
  (altFromTriangle a).transpose.mulVec v

private theorem altRow_cont (v : Vector) : Continuous (fun a => altRow a v) :=
  altFromTriangle_cont.matrix_transpose.matrix_mulVec
    (continuous_const : Continuous (fun _ : CubicAlternatingCoordinates => v))

private theorem altRow_physical {ι : Type*} [Fintype ι] (X F : Matrix ι Index ℂ) (i : Fin 3) (v : Vector) :
    altRow ((physicalCubicTarget X F).2 i) v=evalDual (physicalReadingForms X F i v) := by
  let A := physicalAlternatingMatrices X F i
  let L := evalDual.comp (physicalReadingForms X F i)
  have eq : A.transpose=LinearMap.toMatrix' L := by
    ext j k
    rfl
  change (altFromTriangle (alternatingCubicEntries A)).transpose.mulVec v=_
  rw [altFromTriangle_recovers A (physicalAlternatingMatrices_skew X F i)]
  change Matrix.toLin' A.transpose v=L v
  rw [eq,Matrix.toLin'_toMatrix']

/-- On this open set one and the same nominated vector certifies all three linear readings. -/
def gaussianSuccessWindow (v : Vector) : Set CubicStructuredTarget :=
  {t | 9≤(symFromTriangle t.1).rank ∧ LinearIndependent ℝ (fun i : Fin 3 => altRow (t.2 i) v)}

theorem isOpen_gaussianSuccessWindow (v : Vector) : IsOpen (gaussianSuccessWindow v) := by
  have c : Continuous (fun t : CubicStructuredTarget => fun i : Fin 3 => altRow (t.2 i) v) :=
    continuous_pi (fun i => (altRow_cont v).comp ((continuous_apply i).comp continuous_snd))
  exact (openRealLowerRank (fun t : CubicStructuredTarget => symFromTriangle t.1)
    (symFromTriangle_cont.comp continuous_fst) 9).inter
    ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Vector) (ι := Fin 3)).preimage c)

private theorem gaussian_reading_test (A : CubicRankMatrix) (sym : A.IsSymm)
    (B : Fin 3 → CubicAlternatingCoordinates) (v : Vector) (L : Fin 3 → Module.Dual ℝ Vector)
    (read : ∀ i, altRow (B i) v = evalDual (L i)) :
    (symmetricCubicEntries A,B) ∈ gaussianSuccessWindow v ↔
      9 ≤ A.rank ∧ LinearIndependent ℝ L := by
  have rankEq := congrArg (fun C : CubicRankMatrix => 9 ≤ C.rank)
    (symFromTriangle_recovers A sym)
  have rows : (fun i => altRow (B i) v) = evalDual ∘ L := funext read
  have indEq := congrArg (fun r : Fin 3 → Vector => LinearIndependent ℝ r) rows
  exact and_congr (iff_of_eq rankEq) ((iff_of_eq indEq).trans
    ⟨LinearIndependent.of_comp evalDual,
      fun h => h.map' evalDual (LinearMap.ker_eq_bot.mpr evalDual_injective)⟩)

theorem gaussianSuccessWindow_physical {ι : Type*} [Fintype ι] (X F : Matrix ι Index ℂ) (v : Vector) :
    physicalCubicTarget X F∈gaussianSuccessWindow v ↔
      9≤((phaseRowGram X F).map Complex.re).rank ∧ LinearIndependent ℝ (fun i => physicalReadingForms X F i v) := by
  have sym : ((phaseRowGram X F).map Complex.re).IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mp (physicalRealForm_isSymm X F)
  exact gaussian_reading_test _ sym (physicalCubicTarget X F).2 v
    (fun i => physicalReadingForms X F i v) (fun i => altRow_physical X F i v)

/-- A single vector and a positive perturbation radius suffice for the entire neighborhood
of a successful physical table, including variations of all its four contraction arrays. -/
theorem gaussianSuccessWindow_ball {ι : Type*} [Fintype ι] (X F : Matrix ι Index ℂ)
    (rank : 9≤((phaseRowGram X F).map Complex.re).rank)
    (ind : ∃ v : Vector,LinearIndependent ℝ (fun i => physicalReadingForms X F i v)) :
    ∃ v : Vector,∃ r>0,Metric.closedBall (physicalCubicTarget X F) r⊆gaussianSuccessWindow v := by
  obtain ⟨v,hv⟩ := ind
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_gaussianSuccessWindow v).mem_nhds
    ((gaussianSuccessWindow_physical X F v).2 ⟨rank,hv⟩))
  exact ⟨v,r/2,half_pos hr,(Metric.closedBall_subset_ball (half_lt_self hr)).trans sub⟩

#print axioms gaussianSuccessWindow
#print axioms isOpen_gaussianSuccessWindow
#print axioms gaussianSuccessWindow_physical
#print axioms gaussianSuccessWindow_ball

end Targets
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
