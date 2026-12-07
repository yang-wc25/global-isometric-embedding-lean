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

open Module Set Submodule Filter Topology CriticalEmbedding.Endpoint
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

local instance (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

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
  have hall := ae_supported_material_signed_patches c hc hn hJ anchor hanchor T β mask hX hZ hN
    hmarks O hO (measuredStressMaterialOperator_smooth O frame read hf hr) hβ hmask Ω hΩ C second
    hpivot hΨ hraw hl
  filter_upwards [hall] with q hq
  intro a haΩ hs basis B hread hframe hi
  let s := (a,second (q,a))
  let W := materialCubicHeld (T s)
  have hreadOnto : Function.Surjective (read s) := by
    rw [hread]
    exact basis.equivFun.surjective
  have hT := measuredStressMaterialOperator_injective (frame s) (read s) hi hreadOnto
  let D := supportedMaterialResidual (T s) hT (C (q,a))
  let j := measuredStressCoefficientFrame B (frame s) hframe hi
  let D' := (C (q,a)).toLinearMap.comp j.symm.toLinearMap
  have hactual : measuredSignedPatchConclusion W D (β s) (mask s) n J b e l := by
    intro hPlower hPupper hlabels hcard herase hsingle hdouble hrank
    exact hq a haΩ hs hT hPlower hPupper hlabels hcard herase
      (measuredStressMaterialOperator_symm (frame s) (read s)) hsingle hdouble hrank
  have hW : W=measuredHeldForms basis B := by
    change materialCubicHeld (measuredStressMaterialOperator (frame s) (read s))=_
    rw [hread]
    exact measuredStressMaterialOperator_held basis B (frame s) hframe
  have hD : D.comp (LinearEquiv.ofEq _ _ hW).symm.toLinearMap=measuredHeldResidual basis B D' := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (measuredHeldEquiv basis B).surjective y
    obtain ⟨z,rfl⟩ := j.surjective v
    let e' := LinearEquiv.ofEq _ _ hW
    have he : e' (materialCubicRow (T s) z)=measuredHeldEquiv basis B (j z) := by
      apply Subtype.ext
      change materialCubicForm (measuredStressMaterialOperator (frame s) (read s)) z=
        pencilStressReading basis (frame s z)
      rw [hread]
      exact measuredStressMaterialOperator_original basis (frame s) z
    have hback : e'.symm (measuredHeldEquiv basis B (j z))=materialCubicRow (T s) z := by
      rw [← he,e'.symm_apply_apply]
    change supportedMaterialResidual (T s) hT (C (q,a)) (e'.symm (measuredHeldEquiv basis B (j z)))=_
    rw [hback,supportedMaterialResidual_row,measuredHeldResidual_apply]
    change C (q,a) z=C (q,a) (j.symm (j z))
    rw [j.symm_apply_apply]
  exact (measured_signed_patch_transport hW D (measuredHeldResidual basis B D') hD
    (β s) (mask s) n J b e l).mp hactual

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

/-- Consume the original scalar register and the measured masked-score
floor at the very same material point. All five label inputs of the
common-parameter patch are discharged here; no terminal-plane basis,
erasure atlas or independent list of square columns is supplied. -/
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
        96 (n/(17*96)) (n/9)) := by
  intro β hpatch
  obtain ⟨hlo,hup,hspan,hcount,herase⟩ := physical_register_signed_inputs hmaterial x hg σ A hdet hcard
    E₀ basis B mask loss cost hn hcost hmask κ hκ hfloor
  exact hpatch hlo hup hspan hcount (fun L hL _ => herase L hL) hsingle hdouble hrank

end PhysicalRegister

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.ae_original_measured_signed_group_patches
#print axioms CriticalEmbedding.SignedPencils.P03.measured_signed_patch_from_actual_register
