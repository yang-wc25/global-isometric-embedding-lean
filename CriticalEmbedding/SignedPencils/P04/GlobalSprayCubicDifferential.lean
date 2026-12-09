import CriticalEmbedding.SignedPencils.P04.InstalledVelocityDifferential
import CriticalEmbedding.SignedPencils.P04.SecondMaterialCubicElection
import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily

/-! # The original global reference-normal spray controls the installed cubic

The parameters are the original ambient four-column tuples. The two
harmonic readings in each actual reference-normal fiber control both the
value and angular velocity. Prescribing zero variation of the first
and an arbitrary variation of the second keeps the physical marked
ancillary data fixed to first order.
-/
noncomputable section
open Manifold Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.SignedPencils.P04

variable {V Z P I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]

def splitGlobalReadings : (I → Fin 2 → V) →L[ℝ] (I → V) × (I → V) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (fun i => z i 0,fun i => z i 1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem splitGlobalReadings_surjective :
    Function.Surjective (splitGlobalReadings (I := I) (V := V)) := by
  rintro ⟨a,b⟩
  exact ⟨fun i => ![a i,b i],rfl⟩

/-- A varying shape and both continued group frames may depend on the
zeroth-order values. On the fixed-value slice the affine velocity law
gives the partial derivative, so all ancillary terms are eliminated
inside the derivative of this one original physical parameter map. -/
theorem global_cubic_submersion_of_double_readings (sample : P → I → Fin 2 → V)
    (hs : DifferentiableAt ℝ sample 0) (honto : Function.Surjective (fderiv ℝ sample 0))
    (F : (I → V) × (I → V) → Z)
    (hF : DifferentiableAt ℝ F (splitGlobalReadings (sample 0)))
    (L : (I → V) →L[ℝ] Z) (hL : Function.Surjective L)
    (haff : ∀ v, F (fun i => sample 0 i 0,v) = F (fun i => sample 0 i 0,0) + L v) :
    Function.Surjective (fderiv ℝ (fun p => F (splitGlobalReadings (sample p))) 0) := by
  let anchor := fun i => sample 0 i 0
  let vel := fun i => sample 0 i 1
  have hpair := splitGlobalReadings.hasFDerivAt.comp 0 hs.hasFDerivAt
  have hsrc : Function.Surjective (splitGlobalReadings.comp (fderiv ℝ sample 0)) :=
    splitGlobalReadings_surjective.comp honto
  have hins : HasFDerivAt (fun v : I → V => (anchor,v)) (ContinuousLinearMap.inr ℝ _ _) vel :=
    hasFDerivAt_prodMk_right anchor vel
  have hpart := hF.hasFDerivAt.comp vel hins
  have ha : HasFDerivAt (fun v => F (anchor,v)) L vel := by
    have he : (fun v => F (anchor,v)) = fun v => F (anchor,0) + L v := funext haff
    rw [he]
    with_unfolding_all exact
      (hasFDerivAt_const_add_iff (𝕜 := ℝ) (f := fun v : I → V => L v)
        (f' := L) (x := vel) (F (anchor,0))).2 L.hasFDerivAt
  have hD := hpart.unique ha
  have hchain : fderiv ℝ (fun p => F (splitGlobalReadings (sample p))) 0 =
      (fderiv ℝ F (splitGlobalReadings (sample 0))).comp (splitGlobalReadings.comp (fderiv ℝ sample 0)) := by
    with_unfolding_all exact (hF.hasFDerivAt.comp 0 hpair).fderiv
  rw [hchain]
  intro t
  obtain ⟨v,hv⟩ := hL t
  obtain ⟨w,hw⟩ := hsrc (0,v)
  refine ⟨w,?_⟩
  change fderiv ℝ F (anchor,vel) (splitGlobalReadings (fderiv ℝ sample 0 w)) = t
  change splitGlobalReadings (fderiv ℝ sample 0 w) = (0,v) at hw
  rw [hw]
  exact (DFunLike.congr_fun hD v).trans hv

variable {E H M T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Ambient" => EuclideanSpace ℝ (Fin N)
local notation "Cols" => D₄ →L[ℝ] Ambient

/-- The same global q and global coefficient field are read at every
material label. Both slots take values in the original reference normal. -/
def globalSprayMarkedPair (ref : M → Ambient) (π : T → M) (R χ : I → T → ℝ)
    (A : I → T → Cols) (y : T) (hn : ∀ i u, A i y u ∈ normalSpace (I := IM) ref (π y))
    (axis : I → Fin 2 → D₄) (q : I → Cols) (i : I) (k : Fin 2) : normalSpace (I := IM) ref (π y) :=
  ⟨referenceNormalSprayGlobalFamily (I := IM) ref π R χ A q y i (axis i k),
    by
      have he : referenceNormalSprayGlobalFamily (I := IM) ref π R χ A q y i (axis i k) =
          referenceNormalSphereSpray (I := IM) ref π (R i) (χ i) (A i) (q i) 1 y (axis i k) := by
        with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) _
      rw [he]
      exact referenceNormalSphereSpray_normal (I := IM) ref π (R i) (χ i) (A i) (q i) 1 y (hn i) (axis i k)⟩

theorem globalSprayMarkedPair_submersive (ref : M → Ambient) (π : T → M) (R χ : I → T → ℝ)
    (A : I → T → Cols) (y : T) (hn : ∀ i u, A i y u ∈ normalSpace (I := IM) ref (π y))
    (hR : ∀ i, 0 < R i y) (hχ : ∀ i, χ i y = 1)
    (basisChange : I → D₄ ≃ₗ[ℝ] D₄) (θ : I → Real.Angle)
    (hrank : ∀ i, 3 ≤ finrank ℝ ((A i y).codRestrict (normalSpace (I := IM) ref (π y)) (hn i)).range) :
    let axis := fun i => ![basisChange i (fourHarmonicColumn (θ i)),basisChange i (fourHarmonicVelocity (θ i))]
    let F := globalSprayMarkedPair (IM := IM) ref π R χ A y hn axis
    HasFDerivAt F (fderiv ℝ F 0) 0 ∧ Function.Surjective (fderiv ℝ F 0) := by
  intro axis F
  let localRead := fun (q : I → Cols) (i : I) (k : Fin 2) =>
    ((referenceNormalSphereSpray (I := IM) ref π (R i) (χ i) (A i) (q i) 1 y).codRestrict
      (normalSpace (I := IM) ref (π y))
      (referenceNormalSphereSpray_normal (I := IM) ref π (R i) (χ i) (A i) (q i) 1 y (hn i))) (axis i k)
  have he : F = localRead := by
    funext q i k
    apply Subtype.ext
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) _
  rw [he]
  exact referenceNormalSphereSpray_hasSurjectiveFDerivAt_doubleReadings (I := IM) ref π R χ A y hn hR hχ
    axis (fun i => (fourHarmonic_energy_coordinates (basisChange i)).2.2.1 (θ i)) hrank

variable {n : ℕ} {X S F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype ι] [DecidableEq ι]

/-- The global spray, the installed right pairs, the metric dual of the
elected left stresses, and the held rows all enter this parameter
derivative. The required fixed-value agreement is an equality of
concrete shape evaluations for arbitrary native velocities. -/
theorem globalSpray_installed_material_cubic_submersive
    (ref : M → Ambient) (π : T → M) (rad χ : I → T → ℝ) (columns : I → T → Cols) (y : T)
    (hn : ∀ i u, columns i y u ∈ normalSpace (I := IM) ref (π y))
    (hR : ∀ i, 0 < rad i y) (hχ : ∀ i, χ i y = 1) (basisChange : I → D₄ ≃ₗ[ℝ] D₄) (θ : I → Real.Angle)
    (hrank : ∀ i, 3 ≤ finrank ℝ ((columns i y).codRestrict (normalSpace (I := IM) ref (π y)) (hn i)).range)
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F} {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] normalSpace (I := IM) ref (π y)} (a : InstalledPencilRows j C b B R)
    {hC : Function.Surjective C} {σ : C.ker} {sign : ℝ} {sheet : Set (StrongDual ℝ X)}
    {β : I → StrongDual ℝ X} {mask : I → ℝ} (grp : InstalledGroupFrames a hC σ sign sheet β mask)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (e : Basis ι ℝ X) (hrows : a.heldTensorEntries) (held : X →L[ℝ] S →L[ℝ] F) :
    let axis := fun i => ![basisChange i (fourHarmonicColumn (θ i)),basisChange i (fourHarmonicVelocity (θ i))]
    let sample := globalSprayMarkedPair (IM := IM) ref π rad χ columns y hn axis
    let Y := normalSpace (I := IM) ref (π y)
    ∀ read : (I → Y) × (I → Y) → Fin (installedGroupCount n) → CubicStructuredTarget,
      DifferentiableAt ℝ read (splitGlobalReadings (sample 0)) →
      (∀ vel, read (fun i => sample 0 i 0,vel) = installedVelocityTarget a metric e grp held vel) →
      Function.Surjective (fderiv ℝ (fun q => read (splitGlobalReadings (sample q))) 0) := by
  intro axis sample Y read hs hfixed
  obtain ⟨hsrc,hon⟩ := globalSprayMarkedPair_submersive (IM := IM) ref π rad χ columns y hn hR hχ basisChange θ hrank
  obtain ⟨L,hL,hA⟩ := installedVelocityTarget_affine_onto a metric hm e hrows grp held
  apply global_cubic_submersion_of_double_readings sample hsrc.differentiableAt hon read hs L hL
  intro v
  rw [hfixed v,hfixed 0,hA v]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.globalSprayMarkedPair_submersive
#print axioms CriticalEmbedding.SignedPencils.P04.globalSpray_installed_material_cubic_submersive
