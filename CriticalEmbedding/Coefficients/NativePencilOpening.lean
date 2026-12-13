import CriticalEmbedding.Coefficients.NativeRegularCubicPencil
import CriticalEmbedding.SignedPencils.P04.OpenedPhysicalCrossing

/-!
The two prescribed right vectors and the central path of left stresses
are transported through a corank-two opening of the original pencil.
The argument is independent of the choice of moving Schur window.
-/

noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
  CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

section Pencil

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance openingFormsGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)

local notation "Target" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "encode" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "operator" => originalDirectionOperator W C

/-- The Riesz representative of evaluation at an original stress
in the Euclidean coordinates of the *dual* stress kernel. -/
def originalOpeningRiesz : C.ker ≃ₗ[ℝ] Target :=
  (Module.evalEquiv ℝ C.ker).trans
    (((encode).arrowCongr (LinearEquiv.refl ℝ ℝ)).trans
      (LinearMap.toContinuousLinearMap.trans
        (InnerProductSpace.toDual ℝ Target).symm.toContinuousLinearEquiv.toLinearEquiv))

theorem originalOpeningRiesz_pair (l : C.ker) (v : Target) :
    ⟪originalOpeningRiesz W C l,v⟫_ℝ=(encode).symm v l := by
  let dual := (((encode).arrowCongr (LinearEquiv.refl ℝ ℝ)) ((Module.evalEquiv ℝ C.ker) l)).toContinuousLinearMap
  calc
    _ = dual v := InnerProductSpace.toDual_symm_apply
    _ = _ := rfl

private theorem read_opening_pair (l : C.ker) (u v : X) :
    ⟪originalOpeningRiesz W C l,operator u v⟫_ℝ=kernelForm W C l u v := by
  rw [originalOpeningRiesz_pair,originalDirectionOperator_apply,LinearEquiv.symm_apply_apply] <;> rfl

private def originalLeftCokernel (u : X) : leftAt W C u →ₗ[ℝ] (operator u).rangeᗮ :=
  ((originalOpeningRiesz W C).toLinearMap.comp (leftAt W C u).subtype).codRestrict _ (by
    intro t
    apply ((operator u).range.mem_orthogonal' _).mpr
    rintro y ⟨v,rfl⟩
    change ⟪originalOpeningRiesz W C (t:C.ker),operator u v⟫_ℝ=0
    rw [read_opening_pair]
    exact DFunLike.congr_fun t.property v)

private theorem openingCokernel_injective (u : X) : Injective (originalLeftCokernel W C u) :=
  fun _ _ h => by
    have hv := congrArg Subtype.val h
    exact Subtype.ext ((originalOpeningRiesz W C).injective hv)

private theorem openingImageTest {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (S : Submodule ℝ E) (e : E ≃ₗ[ℝ] F) (v : E) :
    e v ∈ S.map e.toLinearMap ↔ v ∈ S := by
  constructor
  · rintro ⟨v',hv,eq⟩
    exact e.injective eq ▸ hv
  · exact fun h => ⟨v,h,rfl⟩

private theorem opening_dual_nullity (square : finrank ℝ C.ker=finrank ℝ X) (u : X) :
    finrank ℝ (operator u).ker=finrank ℝ (operator u).rangeᗮ := by
  have codim := (operator u).range.finrank_add_finrank_orthogonal
  have nullity : finrank ℝ (operator u).range + finrank ℝ (operator u).ker = finrank ℝ X :=
    (operator u).toLinearMap.finrank_range_add_finrank_ker
  have dim : finrank ℝ Target=finrank ℝ X := (originalOpeningRiesz W C).symm.finrank_eq.trans square
  omega

-- All four assertions move across a single operator equality.
private theorem moveOpeningData {V H P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {B C : V →L[ℝ] H} (eq : B = C) (move : P →L[ℝ] V →L[ℝ] H)
    (r : Fin 2 → V) (l : Fin 2 → H) (nonzero : Prop)
    (normal : Surjective ((rankQNormalBlock B).comp move))
    (right : ∀ i, B (r i) = 0) (left : ∀ i x, ⟪l i,B x⟫_ℝ = 0)
    (rank : nonzero → finrank ℝ B.ker = 2) :
    Surjective ((rankQNormalBlock C).comp move) ∧
      (∀ i, C (r i) = 0) ∧ (∀ i x, ⟪l i,C x⟫_ℝ = 0) ∧
      (nonzero → finrank ℝ C.ker = 2) := by
  subst C
  exact ⟨normal,right,left,rank⟩

private theorem moveOpeningMem {U : Type*} [AddCommGroup U] [Module ℝ U]
    {S T : Submodule ℝ U} (e : S = T) (x : U) (h : x ∈ S) : x ∈ T := e ▸ h

private theorem mappedOpeningPath {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {S : Submodule ℝ V} (T : U →ₗ[ℝ] S) (x y z : U) (t : ℝ) :
    ![(T x : V),((T y + t • T z : S) : V)] =
      ![(T x : V),(T (y + t • z) : V)] := by
  simp only [map_add,map_smul]

-- Transport a two-vector frame before specializing to the cokernel.
private theorem openingFrameImage {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (T : U →ₗ[ℝ] V) (inj : Injective T) (x y : U)
    (h : LinearIndependent ℝ ![x,y]) : LinearIndependent ℝ ![T x,T y] := by
  have image := h.map' T (LinearMap.ker_eq_bot.mpr inj)
  have pair : T ∘ ![x,y]=![T x,T y] := funext fun i => by fin_cases i <;> rfl
  exact pair ▸ image

set_option backward.isDefEq.respectTransparency true in
/-- Open the true directional pencil with a prescribed pair of right
vectors and prescribed central path of left stresses. All the nearby
operators use the original compression. -/
theorem original_pencil_opening (square : finrank ℝ C.ker=finrank ℝ X) («D» : Submodule ℝ X)
    (u : X) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    (onto : Surjective (intrinsicTerminalSchur W «D» C u))
    (r₀ : Fin 2 → rightAt W C u) (indR : LinearIndependent ℝ r₀)
    (a c₀ c₁ : leftAt W C u) (indL : LinearIndependent ℝ ![a,c₀]) :
    ∃ (ψ : ℝ×ℝ → «D») (r : ℝ×ℝ → Fin 2 → X) (l : ℝ×ℝ → Fin 2 → Target),
      let direction (y : ℝ×ℝ) := u+(ψ y : X)
      (∀ t,ψ (0,t)=0 ∧ r (0,t)=fun i => (r₀ i : X)) ∧
      (∀ t,l (0,t)=![originalOpeningRiesz W C a.val,
        originalOpeningRiesz W C (c₀+t • c₁ : leftAt W C u).val]) ∧
      ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ ψ y ∧
        (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ (∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y) ∧
        0<sign*kernelForm W C τ (direction y) (direction y) ∧
        (∀ i,r y i∈rightAt W C (direction y)) ∧
        (∀ i,(originalOpeningRiesz W C).symm (l y i)∈leftAt W C (direction y)) ∧
        Surjective (intrinsicTerminalSchur W «D» C (direction y)) ∧
        (y.1≠0 → finrank ℝ (rightAt W C (direction y))=2) := by
  let B₀ := operator u
  let move := (operator).comp «D».subtypeL
  let r' (i : Fin 2) : B₀.ker := ⟨(r₀ i:X),by
    change (r₀ i:X)∈(operator u).ker
    simpa only [originalDirectionOperator_ker] using (r₀ i).property⟩
  have ri : LinearIndependent ℝ r' := LinearIndependent.of_comp B₀.ker.subtype
    (indR.map' (rightAt W C u).subtype (LinearMap.ker_eq_bot.mpr (rightAt W C u).subtype_injective))
  let φ := originalLeftCokernel W C u
  have li := openingFrameImage φ (openingCokernel_injective W C u) a c₀ indL
  obtain ⟨ψ,r,l,startR,startL,opened⟩ := exists_opened_physical_crossing_frames B₀ move
    ((original_schur_normal_onto_iff W C square «D» u).mpr onto) (opening_dual_nullity W C square u)
    r' ri (φ a) (φ c₀) (φ c₁) li
  let direction (y : ℝ×ℝ) := u+(ψ y:X)
  have identity (y : ℝ×ℝ) : B₀+move (ψ y)=operator (direction y) :=
    ((operator).map_add u (ψ y:X)).symm
  have read (v : X) : sign*⟪originalOpeningRiesz W C τ,operator v v⟫_ℝ=sign*kernelForm W C τ v v :=
    congrArg (fun x : ℝ => sign*x) (read_opening_pair W C τ v v)
  have center : direction (0,0)=u := by simp [direction,(startR 0).1]
  have sm := opened.self_of_nhds.1
  have cont : ContinuousAt direction (0,0) := continuousAt_const.add («D».subtypeL.continuous.continuousAt.comp sm.continuousAt)
  have cs : Continuous (fun v : X => sign*⟪originalOpeningRiesz W C τ,operator v v⟫_ℝ) :=
    continuous_const.mul (continuous_const.inner ((operator).continuous.clm_apply continuous_id))
  have nearby : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),0<sign*⟪originalOpeningRiesz W C τ,operator (direction y) (direction y)⟫_ℝ := by
    have h₀ : 0<sign*⟪originalOpeningRiesz W C τ,operator (direction (0,0)) (direction (0,0))⟫_ℝ := by
      rwa [center,read]
    exact (cs.continuousAt.comp cont) (Ioi_mem_nhds h₀)
  refine ⟨ψ,r,l,startR,?_,?_⟩
  · intro t
    exact (startL t).trans (mappedOpeningPath φ a c₀ c₁ t)
  · filter_upwards [opened,nearby] with y hy hsign
    obtain ⟨smooth,rs,ls,norm,kr,kl,two⟩ := hy
    have data := moveOpeningData (identity y) move (r y) (l y) (y.1≠0) norm kr kl two
    have positive' := lt_of_lt_of_eq hsign (read (direction y))
    have ker := originalDirectionOperator_ker W C (direction y)
    refine ⟨smooth,rs,ls,positive',?_,?_,
      (original_schur_normal_onto_iff W C square «D» (direction y)).mp data.1,?_⟩
    · exact fun i => moveOpeningMem ker (r y i) (data.2.1 i)
    · intro i
      apply LinearMap.ext
      intro v
      change kernelForm W C ((originalOpeningRiesz W C).symm (l y i)) (direction y) v=0
      exact (read_opening_pair W C _ (direction y) v).symm.trans
        ((congrArg (fun a : Target => ⟪a,operator (direction y) v⟫_ℝ)
          ((originalOpeningRiesz W C).apply_symm_apply (l y i))).trans (data.2.2.1 i v))
    · exact fun hn => (congrArg (fun S : Submodule ℝ X => finrank ℝ S) ker.symm).trans
        (data.2.2.2 hn)

end Pencil

#print axioms originalOpeningRiesz
#print axioms originalOpeningRiesz_pair
#print axioms original_pencil_opening

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
