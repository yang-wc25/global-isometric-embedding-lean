import CriticalEmbedding.SignedPencils.P03.CanonicalMaterialCubicCone
import CriticalEmbedding.SignedPencils.P03.MovingSchurGraphPullback

/-!
# The cubic cone for the original measured residual

A successful right-block pivot identifies the measured graph with the
kernel of the original compression. Transporting that one compression
to its material form image gives the residual used in the cubic test.
The cardinality of the completion frame, the dimension of the graph
and the square size of the residual kernel are obtained from the
source and measurement dimensions.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff

section BasicResidual

variable {Z X N : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def supportedMaterialResidual (T : MaterialCubicOperator Z X) (hT : Function.Injective (materialCubicForm T))
    (C : Z →L[ℝ] N) : materialCubicHeld T →ₗ[ℝ] N :=
  C.toLinearMap.comp (materialCubicRowEquiv T hT).symm.toLinearMap

theorem supportedMaterialResidual_row (T : MaterialCubicOperator Z X) (hT : Function.Injective (materialCubicForm T))
    (C : Z →L[ℝ] N) (q : Z) :
    supportedMaterialResidual T hT C (materialCubicRow T q)=C q := by
  let e := materialCubicRowEquiv T hT
  change C (e.symm (e q))=C q
  rw [e.symm_apply_apply]

theorem supportedMaterialResidual_ker (T : MaterialCubicOperator Z X) (hT : Function.Injective (materialCubicForm T))
    (C : Z →L[ℝ] N) : C.ker.map (materialCubicRow T)=(supportedMaterialResidual T hT C).ker := by
  ext q
  constructor
  · rintro ⟨w,hw,rfl⟩
    change supportedMaterialResidual T hT C (materialCubicRow T w)=0
    rw [supportedMaterialResidual_row]; exact hw
  · intro h
    let e := materialCubicRowEquiv T hT
    exact ⟨e.symm q,h,e.apply_symm_apply q⟩

end BasicResidual

section Residual

variable {Z X N : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (B : Z →L[ℝ] N) (hB : Function.Surjective B)

/-- The Grassmann section on the completion slots represents precisely the
actual compression kernel on the right-block domain of the spray. -/
theorem supported_original_material_section {ι : Type*} [Fintype ι] (coord : (ι → ℝ) ≃L[ℝ] B.ker)
    (C : Z →L[ℝ] N)
    (hp : (supportedKernelRightBlock (supportedRankKernelChartOperator B hB C)).IsInvertible)
    (T : MaterialCubicOperator Z X) (hT : Function.Injective (materialCubicForm T)) :
    (originalGrassmannSection (supportedRankKernelCoordinates B) coord (supportedRankKernelGraph B hB C)).range.map
        (materialCubicRow T)=(supportedMaterialResidual T hT C).ker := by
  let A := supportedKernelParametrization B hB C
  have hg : (originalGrassmannSection (supportedRankKernelCoordinates B) coord
      (supportedRankKernelGraph B hB C)).toLinearMap = A.toLinearMap.comp coord.toLinearMap := by
    ext1 w
    exact DFunLike.congr_fun (originalGraphFrame_supported B hB C) (coord w)
  obtain ⟨e,he⟩ := hp
  have hker : A.range=C.ker := supportedKernelParametrization_range B hB C e he.symm
  change (LinearMap.range _).map _=_
  rw [hg,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr coord.surjective),hker]
  exact supportedMaterialResidual_ker T hT C

/-- The original kernel parametrization is injective. Reading its first
coordinate in the original splitting recovers its source vector. -/
theorem supported_original_kernel_dimension (C : Z →L[ℝ] N)
    (hp : (supportedKernelRightBlock (supportedRankKernelChartOperator B hB C)).IsInvertible) :
    finrank ℝ C.ker=finrank ℝ B.ker := by
  let f := supportedKernelParametrization B hB C
  let j := supportedRankKernelCoordinates B
  have hf : Function.Injective f := by
    intro a b h
    have ht : originalGraphFrame j (supportedRankKernelGraph B hB C) a =
        originalGraphFrame j (supportedRankKernelGraph B hB C) b := by
      rw [originalGraphFrame_supported]; exact h
    change j (a,supportedRankKernelGraph B hB C a)=j (b,supportedRankKernelGraph B hB C b) at ht
    exact congrArg Prod.fst (j.injective ht)
  obtain ⟨e,he⟩ := hp
  have hr : f.range=C.ker := supportedKernelParametrization_range B hB C e he.symm
  rw [← hr]
  exact (LinearEquiv.ofInjective f.toLinearMap hf).finrank_eq.symm

end Residual

section Measured

variable {M V X Z N J : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype J] {n p : ℕ}

private local instance mmccSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

private def firstTwoCubicRows : Fin 2 ↪ Fin 96 where
  toFun i := ⟨i.val,by have := i.isLt; omega⟩
  inj' _ _ he := Fin.ext (congrArg (Fin.val : Fin 96 → ℕ) he)

/-- The same raw parameter works at every mark in the actual supported
kernel chart. Both the completion coordinates and the kernel-image
identification are produced from the measured compression. -/
theorem ae_supported_material_cubic_cones
    (B : Z →L[ℝ] N) (hB : Function.Surjective B)
    (T : M × V → MaterialCubicOperator Z X) (β : M × V → J → X) (mask : M × V → J → ℝ)
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1) (hlarge : 100000≤n)
    (hmark : finrank ℝ M ≤ n+1+n/20)
    (U : Set (M × V)) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (Ω : Set (RealChartSpace p × M)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × M → Z →L[ℝ] N) (second : RealChartSpace p × M → V)
    (hpivot : ∀ z ∈ Ω, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),second z)) Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ (fun q => (supportedRankKernelGraph B hB (C (q,z.2)),
      second (q,z.2))) z.1)) (b e l : ℕ) (hl : l ≤ n/20) :
    let d := n-1-96*96
    ∀ᵐ q : RealChartSpace p, ∀ a : M, (q,a) ∈ Ω →
      let s := (a,second (q,a))
      let W := materialCubicHeld (T s)
      s ∈ U → ∀ hM : Function.Injective (materialCubicForm (T s)),
      let D := supportedMaterialResidual (T s) hM (C (q,a))
      ∀ (P : Submodule ℝ X) (v : J → P), (∀ j, (v j : X)=β s j) → finrank ℝ P ≤ l →
      (∀ L : Finset J, L.card=b → span ℝ (v '' (L : Set J))=⊤) →
      e+b ≤ (Finset.univ.filter (fun j => mask s j ≠ 0)).card+1 →
      (∀ L : Finset J, L.card=e → (∀ j ∈ L, mask s j ≠ 0) →
        span ℝ (heldCubicSquare W P v (mask s) '' (L : Set J))=⊤) →
      (∀ q' : W, ∀ x y, (q' : LinearMap.BilinForm ℝ X) x y=(q' : LinearMap.BilinForm ℝ X) y x) →
      ∀ J₀ R : ℕ, (∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J₀) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J₀) →
      (∀ w : D.ker, w ≠ 0 → R ≤ finrank ℝ (kernelForm W D w).range) →
      96*4+finrank ℝ X < d+R → 96*4+J₀ < d →
      MaterialCubicConicCharts W D P (β s) (mask s) 96 := by
  classical
  let k := n-4*96
  have hslots : 4*96+k=n := by dsimp only [k]; omega
  have hnull := B.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB,finrank_top,hZ,hN] at hnull
  have hk : finrank ℝ B.ker=n := by omega
  have horth := B.ker.finrank_add_finrank_orthogonal
  have hcod : finrank ℝ B.kerᗮ=n-1 := by omega
  have hdim : finrank ℝ (B.ker →L[ℝ] B.kerᗮ)=n*(n-1) := by
    let e : (B.ker →ₗ[ℝ] B.kerᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.kerᗮ) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,Module.finrank_linearMap,hk,hcod]
  have hi : finrank ℝ (FourCompletionSlots 96 k → ℝ)=finrank ℝ B.ker := by
    calc
      _ = 4*96+k := by simp [FourCompletionSlots,FourCubicIndex]
      _ = _ := hslots.trans hk.symm
  let coord : (FourCompletionSlots 96 k → ℝ) ≃L[ℝ] B.ker := ContinuousLinearEquiv.ofFinrankEq hi
  let G := fun z => (supportedRankKernelGraph B hB (C z),second z)
  have hall := ae_original_parameter_all_material_cubic_cones (E := N) firstTwoCubicRows
    (supportedRankKernelCoordinates B) coord T β mask hn hZ hslots hlarge hmark hdim
    U hU hT hβ hm Ω hΩ G hΨ hraw b e l hl
  filter_upwards [hall] with q hq
  intro a hΩ'
  dsimp only
  intro hs hM P v hv hp hgen hbudget herase hsym J₀ R hsingle hdouble hrank hleft hright
  let s := (a,second (q,a))
  let D := supportedMaterialResidual (T s) hM (C (q,a))
  have him := supported_original_material_section B hB coord (C (q,a)) (hpivot _ hΩ') (T s) hM
  have hsq : finrank ℝ D.ker=finrank ℝ X := by
    have he := (materialCubicRowEquiv (T s) hM).finrank_map_eq (C (q,a)).ker
    rw [show (C (q,a)).ker.map (materialCubicRowEquiv (T s) hM).toLinearMap=D.ker
      from supportedMaterialResidual_ker (T s) hM (C (q,a))] at he
    exact he.trans ((supported_original_kernel_dimension B hB (C (q,a)) (hpivot _ hΩ')).trans (hk.trans hn.symm))
  exact hq a hΩ' hs hM D him P v hv hp hgen hbudget herase hsq hsym J₀ R hsingle hdouble hrank hleft hright

end Measured

end CriticalEmbedding.SignedPencils.P03
