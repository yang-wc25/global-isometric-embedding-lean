import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood

/-! Read the intrinsic Schur differential in a pair of finite bases. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

section Algebra

variable {L R : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup R] [Module ℝ R]
  {«ι» κ : Type*} [Fintype «ι»] [Fintype κ]

private def readSchurBasis (left : Module.Basis «ι» ℝ L) (right : Module.Basis κ ℝ R) :
    (L →ₗ[ℝ] Module.Dual ℝ R) →ₗ[ℝ] («ι» → κ → ℝ) where
  toFun T i k := T (left i) (right k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem readSchurBasis_bijective (left : Module.Basis «ι» ℝ L) (right : Module.Basis κ ℝ R) :
    Bijective (readSchurBasis left right) := by
  constructor
  · intro T S h
    apply left.ext
    intro i
    apply right.ext
    intro k
    exact congrFun (congrFun h i) k
  · intro v
    refine ⟨left.constr ℝ (fun i => right.constr ℝ (v i)),?_⟩
    funext i k
    change left.constr ℝ (fun j => right.constr ℝ (v j)) (left i) (right k)=v i k
    simp only [Module.Basis.constr_basis]

private theorem schur_spans_from_axes {«D» : Type*} [AddCommGroup «D»] [Module ℝ «D»] {J : Type*}
    (T : «D» →ₗ[ℝ] L →ₗ[ℝ] Module.Dual ℝ R) (left : Module.Basis «ι» ℝ L) (right : Module.Basis κ ℝ R) (axes : J → «D»)
    (hT : Surjective T) (full : Submodule.span ℝ (range axes)=⊤) :
    Submodule.span ℝ (range (fun j i k => T (axes j) (left i) (right k)))=⊤ := by
  let A := (readSchurBasis left right).comp T
  change Submodule.span ℝ (range (A ∘ axes))=⊤
  rw [Set.range_comp,←Submodule.map_span,full,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr ((readSchurBasis_bijective left right).surjective.comp hT)

private theorem schur_onto_from_axes {«D» : Type*} [AddCommGroup «D»] [Module ℝ «D»] {J : Type*}
    (T : «D» →ₗ[ℝ] L →ₗ[ℝ] Module.Dual ℝ R) (left : Module.Basis «ι» ℝ L) (right : Module.Basis κ ℝ R) (axes : J → «D»)
    (full : Submodule.span ℝ (range (fun j i k => T (axes j) (left i) (right k)))=⊤) :
    Surjective T := by
  let e := readSchurBasis left right
  let A := e.comp T
  have le : Submodule.span ℝ (range (fun j i k => T (axes j) (left i) (right k)))≤A.range :=
    Submodule.span_le.mpr (fun _ ⟨j,eq⟩ => ⟨axes j,eq⟩)
  rw [full] at le
  have sur := LinearMap.range_eq_top.mp (top_le_iff.mp le)
  intro v
  obtain ⟨h,hh⟩ := sur (e v)
  exact ⟨h,(readSchurBasis_bijective left right).injective hh⟩

end Algebra

private theorem schurAxisEntry {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ V)) (T : Submodule ℝ V)
    (C : W →ₗ[ℝ] E) (u : V) (d : T)
    (l : leftAt W C u) (r : rightAt W C u) {v : V} {z : C.ker}
    (hr : (r : V) = v) (hl : (l : C.ker) = z) :
    pencilAt W C (d : V) v z = intrinsicTerminalSchur W T C u d l r := by
  rw [← hr, ← hl]
  rfl

private theorem schurTransportBasis {V I : Type*} [AddCommGroup V] [Module ℝ V]
    {K W : Submodule ℝ V} (h : K = W) (r : Module.Basis I ℝ K) (k : I) :
    (r.map (LinearEquiv.ofEq K W h) k : V) = (r k : V) := by
  subst W
  simp only [Module.Basis.map_apply] <;> rfl

-- Algebra of a chart row, independent of any continuation table.
set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1200000 in
theorem representedSchurRows {V E I J : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
    (K : Type*) [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ V)) (T : Submodule ℝ V)
    (C : W →ₗ[ℝ] E) (u : V) (d : J → T)
    (chart : K → C.ker)
    (A : J → V → CubicKernelCoordinates (Module.Dual ℝ K))
    (read : ∀ h v z, (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (A h v) z =
      pencilAt W C (d h : V) v (chart z))
    (l : Fin 96 → CubicKernelCoordinates K) {U₁ : Submodule ℝ V}
    (r : Module.Basis I ℝ U₁) (ker : U₁ = rightAt W C u)
    (frame : ∃ b : Module.Basis (Fin 96) ℝ (leftAt W C u), ∀ i,
      (b i : C.ker) = chart ((cubicKernelCoordinatesEquiv K).symm (l i))) :
    let rows := fun h i k => coefficientPair K (A h (r k : V)) (l i)
    (Surjective (intrinsicTerminalSchur W T C u) → Submodule.span ℝ (range d)=⊤ →
      Submodule.span ℝ (range rows)=⊤) ∧
    (Submodule.span ℝ (range rows)=⊤ → Surjective (intrinsicTerminalSchur W T C u)) := by
  intro rows
  obtain ⟨left, agreement⟩ := frame
  let right := r.map (LinearEquiv.ofEq _ _ ker)
  have entries : rows = (fun h i k => intrinsicTerminalSchur W T C u (d h) (left i) (right k)) := by
    funext h i k
    exact (coefficientPair_apply K (A h (r k : V)) (l i)).trans
      ((read h (r k : V) ((cubicKernelCoordinatesEquiv K).symm (l i))).trans
        (schurAxisEntry W T C u (d h) (left i) (right k)
          (schurTransportBasis ker r k) (agreement i)))
  rw [entries]
  letI : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup (rightAt W C u) := Module.addCommMonoidToAddCommGroup ℝ
  exact ⟨schur_spans_from_axes (intrinsicTerminalSchur W T C u) left right d,
    schur_onto_from_axes (intrinsicTerminalSchur W T C u) left right d⟩

#print axioms representedSchurRows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
