import CriticalEmbedding.Endpoint.CarriedTerminalPacket
import CriticalEmbedding.SignedPencils.P04.RegisteredCompleteGraphSeed

/-! # The locally smooth complete seed of the carried terminal packet

Both the C51 finite recipe and the C54 terminal packets use the same
graph columns. A complete local reference-normal chart gives all weak
coordinate columns, while the actual principal graph axes give every
measured and spare column. The output formulas retain the original
pointwise common transport.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FiniteInstallationFamily
open scoped Classical InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n d m k q : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

theorem exists_registered_carried_graph_seed (data : Recipe M m k) (P u : M → Eu d)
    (b : M → Eu (m+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u)
    (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b) (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (hP : ContMDiff IM 𝓘(ℝ,Eu d) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) P x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → Eu d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x) = 1)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin (d-n))) (x₀ : M) :
    let F := referenceGraph u b δ
    let cols := actualGraphColumns data P u b δ hi door v hv
    let S := fun x => normalSpace (I:=IM) P x
    let U := {x | ‖(S x).starProjection - (S x₀).starProjection‖ < 1}
    IsOpen U ∧ x₀ ∈ U ∧
    ∃ frame : ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] S x,
    ∃ seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x,
      recipeInitialColumns names F seed cols.weak = cols ∧
      (∀ j, ContMDiffOn IM 𝓘(ℝ,Eu d) ∞
        (fun x => (frame x (EuclideanSpace.basisFun (Fin (d-n)) ℝ j)).val) U) ∧
      (∀ i, ContMDiffOn IM 𝓘(ℝ,Eu (d+(m+1))) ∞
        (fun x => (seed x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) U) ∧
      ∀ (st : State M (d+(m+1))) (carries : Carries (n:=n) F st) x j,
        recipeCarriedAxes F seed st carries x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j)))) =
          st.G x (graphRegisteredResidual data P u b δ hu hb hi door v hv x
            (frame x (EuclideanSpace.basisFun (Fin (d-n)) ℝ j))).val := by
  intro F cols S U
  obtain ⟨op,at₀,frame,A,hA,hfixed⟩ := exists_registered_local_weak_frame P hP hiP x₀
  let incl := graphRegisteredResidual data P u b δ hu hb hi door v hv
  let Q := fun x => (incl x).comp (frame x).toLinearIsometry
  have valid := actualGraphColumns_valid data P u b δ hu hb hi door v hv weight unit
  have norm (x) : Orthonormal ℝ (fun i => initialRegisteredAxis cols i x) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [initialRegisteredAxis, ite_true]
        exact valid.spare_inner x
      | some j =>
        simp only [initialRegisteredAxis, reduceCtorEq, ite_false]
        rw [real_inner_comm]
        exact valid.measured_spare j x
    | some i =>
      cases j with
      | none =>
        simp only [initialRegisteredAxis, reduceCtorEq, ite_false]
        exact valid.measured_spare i x
      | some j =>
        simp only [initialRegisteredAxis, Option.some.injEq]
        exact valid.measured_inner i j x
  have mem (x h) : initialRegisteredAxis cols h x ∈ normalSpace (I:=IM) F x := by
    cases h with
    | none => exact valid.spare_mem x
    | some i => exact valid.measured_mem i x
  obtain ⟨seed,meas,pulse,rest⟩ := exists_registered_split_seed names F cols norm mem Q
  have colsEq : recipeInitialColumns names F seed cols.weak = cols :=
    congrArg₂ (fun f g => InitialColumns.mk f g cols.weak) (funext fun i => funext fun x => meas x i) (funext pulse)
  refine ⟨op,at₀,frame,seed,colsEq,?_,?_,?_⟩
  · intro j
    let ej := EuclideanSpace.basisFun (Fin (d-n)) ℝ j
    apply (hA.clm_apply (contMDiffOn_const (c:=ej))).congr
    intro x hx
    rw [hfixed x hx]
    rfl
  · intro i
    obtain ⟨z,rfl⟩ := names.symm.surjective i
    rcases z with i | (⟨⟩ | j)
    · exact (actualPrincipalGraphAxis_contMDiff u b δ hu hb hi i.castSucc).contMDiffOn.congr (fun x _ => meas x i)
    · exact (actualPrincipalGraphAxis_contMDiff u b δ hu hb hi (Fin.last m)).contMDiffOn.congr (fun x _ => pulse x)
    · let L := fun x => normalSpace (I:=IM) u x
      let B := fun x => actualPolarOperator (L x).starProjection (S x).starProjection
      let ej := EuclideanSpace.basisFun (Fin (d-n)) ℝ j
      let inc := (graphLeft d (m+1)).toContinuousLinearMap
      have hp : ContMDiffOn IM 𝓘(ℝ,Eu d →L[ℝ] Eu d) ∞ B U :=
        contMDiffOn_actualPolarOperator IM _ _ U (smooth_immersion_normal_projection (I:=IM) u hu hi).contMDiffOn
          (smooth_immersion_normal_projection (I:=IM) P hP hiP).contMDiffOn (fun x _ => door x)
      apply (inc.contMDiff.comp_contMDiffOn ((hp.clm_comp hA).clm_apply (contMDiffOn_const (c:=ej)))).congr
      intro x hx
      dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [rest,hfixed x hx]
      change (graphRegisteredResidual data P u b δ hu hb hi door v hv x (frame x ej)).val = _
      rw [graphRegisteredResidual_apply]
      change inc (actualNormalPolarEquiv (L x) (S x) (door x) (frame x ej)).val =
        inc (actualPolarOperator (L x).starProjection (S x).starProjection (frame x ej).val)
      rw [← actualNormalPolarEquiv_operator (L x) (S x) (door x)]
      simp [ContinuousLinearMap.comp_apply]
  · intro st carries x j
    change st.G x (seed x _).val = _
    rw [rest]
    rfl

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_carried_graph_seed
