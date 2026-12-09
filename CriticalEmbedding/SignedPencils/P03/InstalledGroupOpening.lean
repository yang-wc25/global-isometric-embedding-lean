import CriticalEmbedding.SignedPencils.P03.InstalledNestedElection
import CriticalEmbedding.SignedPencils.P04.OpenedMaterialPhase

/-! # Opening the elected physical group at its own signed covector

The basis of the physical left space is the transported elected basis.
The two physical right vectors are the same pair whose full target normals
were orthonormalized. This makes the central data of the ordinary opening
available on every mark of the normalized signed group family.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Correction.Phase1
open scoped ContDiff InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {X S F Y I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} {a : InstalledPencilRows j C b B R}
    {hC : Function.Surjective C} {τ : C.ker} {s : ℝ}
    {sheet : Set (StrongDual ℝ X)} {β : I → StrongDual ℝ X} {mask : I → ℝ}
    (f : InstalledGroupFrames a hC τ s sheet β mask) (g : Fin (installedGroupCount n))

local notation "Cov" => StrongDual ℝ X
local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (R.domRestrict B.ker)

private def installedOpeningRightEquiv :
    rightAt W₀ C₀ (f.mark g).u ≃ₗ[ℝ] (mixedStressRieszPencil j C (f.mark g).u).ker :=
  LinearEquiv.ofEq _ _ ((a.groupRight (f.mark g).u).symm.trans
    (mixedStressRieszPencil_ker j C (f.mark g).u).symm)

private def transportIndependentFrame
    {V W Z : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {v : Fin 2 → V} {L : V →ₗ[ℝ] Z} (h : Orthonormal ℝ (L ∘ v)) (e : V ≃ₗ[ℝ] W) :
    {w : Fin 2 → W // LinearIndependent ℝ w} := by
    refine ⟨e.toLinearMap ∘ v, LinearIndependent.of_comp e.symm.toLinearMap ?_⟩
    have he : e.symm.toLinearMap ∘ (e.toLinearMap ∘ v) = v := by
      funext i
      exact e.symm_apply_apply (v i)
    rw [he]
    exact LinearIndependent.of_comp L h.linearIndependent

set_option maxHeartbeats 800000 in
private def installedOpeningFrame :=
  transportIndependentFrame
    (V := ↥(rightAt W₀ C₀ (f.mark g).u))
    (W := ↥((mixedStressRieszPencil j C (f.mark g).u).ker)) (Z := F)
    (v := reframe (f.mark g).rightPair (f.frame g))
    (L := a.groupNormal hC (f.mark g).u)
    (f.normal g) (installedOpeningRightEquiv f g)

/-- The same enclosed pair in the Riesz kernel of the full shape. -/
def installedOpeningRight : Fin 2 → (mixedStressRieszPencil j C (f.mark g).u).ker :=
  (installedOpeningFrame f g).1

/-- The original elected stress coordinates on the actual physical left
space, with no second choice of basis. -/
def installedOpeningLeft : Basis (Fin 96) ℝ (mixedStressRieszPencil j C (f.mark g).u).rangeᗮ :=
  (f.mark g).leftBasis.map (a.groupLeft (f.mark g).u).symm

set_option maxHeartbeats 800000 in
/-- The full physical normal identity gives independence of the central
right pair, even when the held target has smaller dimension. -/
theorem installedOpeningRight_independent : LinearIndependent ℝ (installedOpeningRight f g) :=
  (installedOpeningFrame f g).2

set_option maxHeartbeats 800000 in
/-- The elected group opens to an ordinary signed corank-two pencil. On
its central line the two right columns are exactly the physical Riesz
vectors selected by the finite group election. -/
theorem installedGroup_signed_opening_frames
    {«D» : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C τ s «D» l ξ) (hsheet : sheet ⊆ P.carrier)
    (hn : fixedDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1)
    (a₀ c₀ c₁ : Fin 96 → ℝ) (hrows : LinearIndependent ℝ ![a₀,c₀]) :
    let u := (f.mark g).u
    let L := installedOpeningLeft f g
    let red := (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
    let row := fun z : Fin 96 → ℝ => (L.dualBasis.equivFun.symm z).toContinuousLinearMap.comp red
    let T : Submodule ℝ Cov := materialChartTangent «D» l
    ∃ ψ : ℝ × ℝ → T, ∃ r : ℝ × ℝ → Fin 2 → Cov,
      ∃ left : ℝ × ℝ → Fin 2 → StrongDual ℝ C.ker,
        let θ := fun z : ℝ × ℝ => u + (ψ z : Cov)
        (∀ t, θ (0,t) = u ∧ r (0,t) = fun ν => (installedOpeningRight f g ν : Cov)) ∧
        (∀ t, left (0,t) = ![row a₀,row (c₀+t • c₁)]) ∧
        ∀ᶠ z in 𝓝 ((0,0):ℝ × ℝ), ContDiffAt ℝ ∞ θ z ∧
          (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) z) ∧ (∀ h, ContDiffAt ℝ ∞ (fun y => left y h) z) ∧
          0 < s*mixedStressPencil j C (θ z) (θ z) τ ∧
          (∀ ν, mixedStressPencil j C (θ z) (r z ν) = 0) ∧
          (∀ h w, left z h (mixedStressRieszPencil j C (θ z) w) = 0) ∧
          (z.1 ≠ 0 → finrank ℝ (mixedStressPencil j C (θ z)).ker = 2) := by
  have pt := P.materialPoint (hsheet (f.mark g).onSheet)
  exact exists_signed_opened_material_frames (P := ↥(materialChartTangent «D» l))
    j C hC (a.dimension hn hY) (f.mark g).u
    (materialChartTangent «D» l).subtypeL τ s pt.sign pt.normal (installedOpeningRight f g)
    (installedOpeningRight_independent f g) (installedOpeningLeft f g) a₀ c₀ c₁ hrows

/-- Use spectral readings on this group's own two physical columns. The
ordinary phase, irrational and finite correction then belong to the very
same elected group and shape derivative. -/
theorem installedGroup_opened_phase_of_rank_and_readings
    {«D» : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C τ s «D» l ξ) (hsheet : sheet ⊆ P.carrier)
    {ν : Type*} [Fintype ν] [DecidableEq ν]
    (hn : fixedDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (dC : X →L[ℝ] S →L[ℝ] F) (basis : Basis ν ℝ X)
    (hread :
      let u := (f.mark g).u
      let L := installedOpeningLeft f g
      let red := (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (L.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C dC basis u (installedOpeningRight f g 0) row
      let B := materialShapeTables j metric C dC basis u (installedOpeningRight f g 1) row
      let X₀ := columnsOfRealImag A.1 B.1
      let F₀ := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X₀ F₀).map Complex.re).rank ∧
        ∃ z : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X₀ F₀ i z))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : (mixedStressRieszPencil j C (f.mark g).u).ker,
      (d = installedOpeningRight f g 1 ∨ d = -installedOpeningRight f g 1) ∧
      SignedOpenedPhysicalPhaseAt j metric C dC basis (f.mark g).u (materialChartTangent «D» l).subtypeL
        τ s ![(installedOpeningRight f g 0 : Cov),(d : Cov)] δ := by
  have pt := P.materialPoint (hsheet (f.mark g).onSheet)
  exact exists_opened_material_phase_of_rank_and_readings j metric C dC basis hC (a.dimension hn hY)
    (f.mark g).u (materialChartTangent «D» l).subtypeL τ s pt.sign pt.normal
    (installedOpeningRight f g 0) (installedOpeningRight f g 1) (installedOpeningLeft f g) hread hδ

end CriticalEmbedding.SignedPencils.P03

