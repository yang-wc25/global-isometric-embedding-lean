import CriticalEmbedding.SignedPencils.P03.MeasuredSignedGroupElection
import CriticalEmbedding.SignedPencils.P03.MovingMeasuredStressForms
import CriticalEmbedding.SignedPencils.P03.PhysicalRegisterSpan

/-!
# Signed groups on the original measured table

The supported graph is expressed in a local coefficient frame, but the
conclusion uses the whole measured held space and its original residual.
The frame is allowed to vary with the material mark and second reading.
Equalities of the full held subspace and of its entire residual transport
the common-parameter election, including the chosen projective chart.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology GlobalEmbedding.Paper CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open SignedPencilScratch
open scoped ContDiff MeasureTheory BigOperators

section Conclusion

variable {I X N : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

/-- All remaining inputs are properties of the actual measured table
and original terminal labels. The plane and common projective image,
with all signed group steps, are supplied by the conclusion. -/
def measuredSignedPatchConclusion
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] N)
    (β : I → X) (mask : I → ℝ) (n J b e l : ℕ) : Prop :=
  let P := span ℝ (range β)
  n/20-1≤finrank ℝ P → finrank ℝ P≤l →
  (∀ L : Finset I, L.card=b → span ℝ (measuredTerminalLabel β '' (L : Set I))=⊤) →
  e+b≤(Finset.univ.filter (fun i => mask i≠0)).card+1 →
  (∀ L : Finset I, L.card=e → (∀ i∈L, mask i≠0) →
    span ℝ (heldCubicSquare W P (measuredTerminalLabel β) mask '' (L : Set I))=⊤) →
  (∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+J) →
  (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J) →
  (∀ v : C.ker, v≠0 → 97*n/100≤finrank ℝ (kernelForm W C v).range) →
  ∃ hC : Function.Surjective C, ∀ (τ : C.ker) (sign : ℝ),
    n/9≤signedInertiaIndex (materialStressQuadratic W C τ) sign →
    let bad := materialAngularFailureCone W C ⊤ ∪ materialAngularFailureCone W C P
    Nonempty (MaterialSignedGroupPatch W C hC τ sign bad β mask 96 (n/(17*96)) (n/9))

/-- Transport through equality of the entire held space and residual,
not merely equality of one selected kernel or matrix evaluation. -/
theorem measured_signed_patch_transport
    {W W' : Submodule ℝ (LinearMap.BilinForm ℝ X)} (hW : W=W')
    (C : W →ₗ[ℝ] N) (D : W' →ₗ[ℝ] N)
    (hD : C.comp (LinearEquiv.ofEq _ _ hW).symm.toLinearMap=D)
    (β : I → X) (mask : I → ℝ) (n J b e l : ℕ) :
    measuredSignedPatchConclusion W C β mask n J b e l ↔
      measuredSignedPatchConclusion W' D β mask n J b e l := by
  subst W'
  have he : C=D := by
    calc
      C = C.comp (LinearEquiv.ofEq W W rfl).symm.toLinearMap := by
        apply LinearMap.ext
        intro q
        rfl
      _ = D := hD
  rw [he]

end Conclusion

section ActualTable

variable {S V X Z N I : Type*} [Fintype I]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

private local instance omsgSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

open GlobalEmbedding.Paper CriticalEmbedding.SignedPencils.P02 in
/-- A frame covering the whole measured kernel is injective at the held
dimension. Rank-nullity for the table and the frame forces its kernel to vanish. -/
theorem measured_frame_injective_of_range {n : ℕ} (hn : 7 ≤ n)
    (hZ : finrank ℝ Z = n + (n-1))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (J : Z →L[ℝ] PencilStressCoordinates n) (hframe : J.range = B.ker) :
    Function.Injective J := by
  have hdim : finrank ℝ (PencilStressCoordinates n) = criticalDim n :=
    (Module.finrank_fin_fun ℝ).trans (stressCoordinateCount n)
  have htable := B.finrank_range_add_finrank_ker
  rw [hdim] at htable
  have hrange : finrank ℝ B.range ≤ verticalSlotCount n := calc
    finrank ℝ B.range ≤ finrank ℝ (Fin (verticalSlotCount n) → ℝ) := B.range.finrank_le
    _ = verticalSlotCount n := Module.finrank_fin_fun ℝ
  have hsplit := (criticalDimensionSplits hn).2.1
  have hrow : finrank ℝ J.range + finrank ℝ J.ker = finrank ℝ Z :=
    J.toLinearMap.finrank_range_add_finrank_ker
  rw [hframe,hZ] at hrow
  change Function.Injective J.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  change finrank ℝ J.ker = 0
  omega

/-- The common raw election on the physical coefficient chart. Every
qualifying material point may use its actual tangent basis and measured
table. The frame covers that table's whole kernel; the conclusion's
residual is the original compression transported by this same frame.

No arbitrary material bilinear family or symmetry hypothesis is supplied.
Both arguments of every stress reading use the actual covector basis,
and the coefficient frame controls the original complete held subspace. -/
theorem ae_original_measured_signed_group_patches {n p J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n)
    (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (anchor : Z →L[ℝ] N) (hanchor : Function.Surjective anchor)
    (frame : S × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : S × V → X →L[ℝ] (Fin n → ℝ))
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hmarks : finrank ℝ S≤n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z∈Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator anchor hanchor (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor hanchor (C z),second z)) Ω)
    (hraw : ∀ z∈Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor hanchor (C (q,z.2)),second (q,z.2))) z.1))
    (hl : l≤n/20) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a)∈Ω →
      let s := (a,second (q,a))
      s∈O → ∀ (basis : Basis (Fin n) ℝ X)
        (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)),
      read s=basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      ∀ hframe : (frame s).range=B.ker, ∀ hi : Function.Injective (frame s),
      let j := measuredStressCoefficientFrame B (frame s) hframe hi
      let D := (C (q,a)).toLinearMap.comp j.symm.toLinearMap
      measuredSignedPatchConclusion (measuredHeldForms basis B) (measuredHeldResidual basis B D)
        (β s) (mask s) n J b e l := by
  classical
  let T := fun s => measuredStressMaterialOperator (frame s) (read s)
  have hall := ae_supported_material_signed_patches_of_double (b := b) (e := e) c hc hn hJ anchor hanchor T β mask hX hZ hN
    hmarks O hO (measuredStressMaterialOperator_smooth O frame read hf hr) hβ hmask Ω hΩ C second
    hpivot hΨ hraw hl
  filter_upwards [hall] with q hq
  intro a haΩ
  dsimp only
  intro hs basis B hread hframe hi
  let s := (a,second (q,a))
  let T₀ := measuredStressMaterialOperator (frame s) basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hTs : T s = T₀ := congrArg (measuredStressMaterialOperator (frame s)) hread
  have hpoint := hq a haΩ hs
  have hT₀ := measuredStressMaterialOperator_injective (frame s)
    basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap hi basis.equivFun.surjective
  have hT : Function.Injective (materialCubicForm (T s)) := hTs.symm ▸ hT₀
  let W := materialCubicHeld (T s)
  let D := supportedMaterialResidual (T s) hT (C (q,a))
  let j := measuredStressCoefficientFrame B (frame s) hframe hi
  let D' := (C (q,a)).toLinearMap.comp j.symm.toLinearMap
  have hactual : measuredSignedPatchConclusion W D (β s) (mask s) n J b e l := by
    dsimp only [measuredSignedPatchConclusion]
    intro hPlower hPupper hlabels hcard herase _ hdouble hrank
    exact hpoint hT hPlower hPupper hlabels hcard herase
      (measuredStressMaterialOperator_symm (frame s) _) hdouble hrank
  have hW₀ : materialCubicHeld T₀ = measuredHeldForms basis B :=
    measuredStressMaterialOperator_held basis B (frame s) hframe
  have hW : W = measuredHeldForms basis B := (congrArg materialCubicHeld hTs).trans hW₀
  have hCj : (D'.comp j.toLinearMap).toContinuousLinearMap = C (q,a) := by
    apply ContinuousLinearMap.ext
    intro z
    change C (q,a) (j.symm (j z)) = C (q,a) z
    rw [j.symm_apply_apply]
  have hD₀ := supportedMaterialResidual_to_measured basis B (frame s) hframe hi D'
  change (supportedMaterialResidual T₀ hT₀ (D'.comp j.toLinearMap).toContinuousLinearMap).comp
    (LinearEquiv.ofEq _ _ hW₀).symm.toLinearMap = measuredHeldResidual basis B D' at hD₀
  rw [hCj] at hD₀
  have hD : D.comp (LinearEquiv.ofEq _ _ hW).symm.toLinearMap = measuredHeldResidual basis B D' := by
    have eq_op : ∀ {M₁ M₂ : MaterialCubicOperator Z X} (_hM : M₁ = M₂)
        (hi₁ : Function.Injective (materialCubicForm M₁))
        (hi₂ : Function.Injective (materialCubicForm M₂))
        (hW₁ : materialCubicHeld M₁ = measuredHeldForms basis B)
        (hW₂ : materialCubicHeld M₂ = measuredHeldForms basis B),
        (supportedMaterialResidual M₁ hi₁ (C (q,a))).comp (LinearEquiv.ofEq _ _ hW₁).symm.toLinearMap =
          (supportedMaterialResidual M₂ hi₂ (C (q,a))).comp (LinearEquiv.ofEq _ _ hW₂).symm.toLinearMap := by
      rintro M₁ _ rfl _ _ _ _; rfl
    exact (eq_op hTs hT hT₀ hW hW₀).trans hD₀
  exact (measured_signed_patch_transport hW D (measuredHeldResidual basis B D') hD
    (β s) (mask s) n J b e l).mp hactual

/-- Covering the measured kernel determines the coefficient equivalence at each mark.
The residual acts on the original coefficients through this very frame. -/
theorem ae_original_measured_signed_group_patches_of_range {n p J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n)
    (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (anchor : Z →L[ℝ] N) (hanchor : Function.Surjective anchor)
    (frame : S × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : S × V → X →L[ℝ] (Fin n → ℝ))
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hmarks : finrank ℝ S≤n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z∈Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator anchor hanchor (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor hanchor (C z),second z)) Ω)
    (hraw : ∀ z∈Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor hanchor (C (q,z.2)),second (q,z.2))) z.1))
    (hl : l≤n/20) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a)∈Ω →
      let s := (a,second (q,a))
      s∈O → ∀ (basis : Basis (Fin n) ℝ X)
        (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)),
      read s=basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      (frame s).range = B.ker → ∃ j : Z ≃ₗ[ℝ] B.ker,
        (∀ z, (j z : PencilStressCoordinates n) = frame s z) ∧
        measuredSignedPatchConclusion (measuredHeldForms basis B)
          (measuredHeldResidual basis B ((C (q,a)).toLinearMap.comp j.symm.toLinearMap))
          (β s) (mask s) n J b e l := by
  have hlarge := (Classical.choose_spec (absolute_measured_group_costs c hc) n hn J hJ).1
  have hall := ae_original_measured_signed_group_patches (b := b) (e := e) c hc hn hJ anchor hanchor frame read
    β mask hX hZ hN hmarks O hO hf hr hβ hmask Ω hΩ C second hpivot hΨ hraw hl
  filter_upwards [hall] with q hq
  intro a haΩ
  dsimp only
  intro hs basis B hread hframe
  let s := (a,second (q,a))
  have hi := measured_frame_injective_of_range (n := n) (by omega) hZ B (frame s) hframe
  exact ⟨measuredStressCoefficientFrame B (frame s) hframe hi,
    measuredStressCoefficientFrame_val B (frame s) hframe hi,
    hq a haΩ hs basis B hread hframe hi⟩

end ActualTable

section PhysicalRegister

open Manifold Matrix

variable {E H M N Deletion Site I X R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold IM ∞ M]
    [Fintype N] [Countable Deletion] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R] {n J : ℕ}
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : Deletion → ℕ}
    {live : ∀ d, Fin (count d) ↪ N} {active : Deletion → Finset Site}
    {name : Site → Finset (Fin (2*(n/2)))}

section MeasuredBound

local instance measuredRegisterSubmoduleGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Evaluation at a second direction in the actual symmetric held table
bounds the radical at each nonzero first direction. -/
theorem measured_single_stress_kernel_bound_of_double_all_dimensions
    (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v) ≤ J) :
    ∀ u : X, u ≠ 0 → finrank ℝ ((measuredHeldForms basis B).subtype.flip u).ker ≤ n-1+J := by
  have hdim : finrank ℝ X = n := by simpa using Module.finrank_eq_card_basis basis
  have hsym (q : measuredHeldForms basis B) (u v : X) :
      (q : LinearMap.BilinForm ℝ X) u v = (q : LinearMap.BilinForm ℝ X) v u := by
    obtain ⟨w,rfl⟩ := (measuredHeldEquiv basis B).surjective q
    exact materialStress_symm (w : PencilStressCoordinates n) _ _
  intro u hu
  simpa only [hdim] using
    single_stress_kernel_bound_of_double_all_dimensions (measuredHeldForms basis B) hsym htwo u hu

/-- The measured single-kernel estimate in dimension at least two. -/
theorem measured_single_stress_kernel_bound_of_double
    (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (hn : 2 ≤ n)
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v) ≤ J) :
    ∀ u : X, u ≠ 0 → finrank ℝ ((measuredHeldForms basis B).subtype.flip u).ker ≤ n-1+J :=
  measured_single_stress_kernel_bound_of_double_all_dimensions basis B htwo

end MeasuredBound

/-- Consume the original scalar register and the measured masked-score
floor at the very same material point. All five label inputs of the
common-parameter patch are discharged here; no terminal-plane basis,
erasure atlas or independent list of square columns is supplied. -/
theorem measured_signed_patch_from_actual_register_of_double
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (x : M) (hg : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X) (A : Matrix I (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ I, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det≠0)
    (hcard : Fintype.card I=4*n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E₀ : V ≃ₗ[ℝ] PencilStressCoordinates n) (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : measuredHeldForms basis B →ₗ[ℝ] R) (mask : I → ℝ)
    (loss cost : ℕ) (hn : 6400*(cost+1)≤n)
    (hcost : loss^2≤cost*n) (hmask : (Finset.univ.filter fun i => mask i=0).card≤loss)
    (κ : ℝ) (hκ : 0<κ)
    (hfloor : let jet := fun i => (g (basic i) x,basis.equivFun (σ (mvfderiv IM (g (basic i)) x)))
      ∀ L : Finset I, L.card=(31*n+9)/10 → ∀ q : V, B (E₀ q)=0 →
      κ*‖q‖^2≤∑ i∈L, (mask i*dotProduct (optionalCharacterRows A id jet i) (E₀ q))^2)
    (hdouble : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v)≤J)
    (hrank : ∀ v : C.ker, v≠0 →
      97*n/100≤finrank ℝ (kernelForm (measuredHeldForms basis B) C v).range) :
    let β := fun i => σ (mvfderiv IM
      (fun y => dotProduct (fun k => (A i k : ℝ)) (fun k => g (basic k) y)) x)
    measuredSignedPatchConclusion (measuredHeldForms basis B) C β mask n J
      (n/20) ((31*n+9)/10) (n/20) →
    ∃ hC : Function.Surjective C, ∀ (τ : C.ker) (sign : ℝ),
      n/9≤signedInertiaIndex (materialStressQuadratic (measuredHeldForms basis B) C τ) sign →
      let P := span ℝ (range β)
      let bad := materialAngularFailureCone (measuredHeldForms basis B) C ⊤ ∪
        materialAngularFailureCone (measuredHeldForms basis B) C P
      Nonempty (MaterialSignedGroupPatch (measuredHeldForms basis B) C hC τ sign bad β mask
        96 (n/(17*96)) (n/9)) := by
  intro β hpatch
  have hsingle := measured_single_stress_kernel_bound_of_double_all_dimensions basis B hdouble
  obtain ⟨hlo,hup,hspan,hcount,herase⟩ := physical_register_signed_inputs hmaterial x hg σ A hdet hcard
    E₀ basis B mask loss cost hn hcost hmask κ hκ hfloor
  exact hpatch hlo hup hspan hcount (fun L hL _ => herase L hL) hsingle hdouble hrank

/-- The physical-register election with both measured radical bounds supplied. -/
theorem measured_signed_patch_from_actual_register
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (x : M) (hg : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X) (A : Matrix I (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ I, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det≠0)
    (hcard : Fintype.card I=4*n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E₀ : V ≃ₗ[ℝ] PencilStressCoordinates n) (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : measuredHeldForms basis B →ₗ[ℝ] R) (mask : I → ℝ)
    (loss cost : ℕ) (hn : 6400*(cost+1)≤n)
    (hcost : loss^2≤cost*n) (hmask : (Finset.univ.filter fun i => mask i=0).card≤loss)
    (κ : ℝ) (hκ : 0<κ)
    (hfloor : let jet := fun i => (g (basic i) x,basis.equivFun (σ (mvfderiv IM (g (basic i)) x)))
      ∀ L : Finset I, L.card=(31*n+9)/10 → ∀ q : V, B (E₀ q)=0 →
      κ*‖q‖^2≤∑ i∈L, (mask i*dotProduct (optionalCharacterRows A id jet i) (E₀ q))^2)
    (hsingle : ∀ u : X, u≠0 → finrank ℝ ((measuredHeldForms basis B).subtype.flip u).ker≤n-1+J)
    (hdouble : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v)≤J)
    (hrank : ∀ v : C.ker, v≠0 →
      97*n/100≤finrank ℝ (kernelForm (measuredHeldForms basis B) C v).range) :
    let β := fun i => σ (mvfderiv IM
      (fun y => dotProduct (fun k => (A i k : ℝ)) (fun k => g (basic k) y)) x)
    measuredSignedPatchConclusion (measuredHeldForms basis B) C β mask n J
      (n/20) ((31*n+9)/10) (n/20) →
    ∃ hC : Function.Surjective C, ∀ (τ : C.ker) (sign : ℝ),
      n/9≤signedInertiaIndex (materialStressQuadratic (measuredHeldForms basis B) C τ) sign →
      let P := span ℝ (range β)
      let bad := materialAngularFailureCone (measuredHeldForms basis B) C ⊤ ∪
        materialAngularFailureCone (measuredHeldForms basis B) C P
      Nonempty (MaterialSignedGroupPatch (measuredHeldForms basis B) C hC τ sign bad β mask
        96 (n/(17*96)) (n/9)) :=
  measured_signed_patch_from_actual_register_of_double hmaterial x hg σ A hdet hcard
    E₀ basis B C mask loss cost hn hcost hmask κ hκ hfloor hdouble hrank

end PhysicalRegister

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.ae_original_measured_signed_group_patches
#print axioms CriticalEmbedding.SignedPencils.P03.measured_signed_patch_from_actual_register

