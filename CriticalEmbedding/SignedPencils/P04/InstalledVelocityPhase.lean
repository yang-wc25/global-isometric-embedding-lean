import CriticalEmbedding.SignedPencils.P04.InstalledCubicVelocityElection
import CriticalEmbedding.SignedPencils.P04.MovingSpectralHostHit

/-! # The elected physical velocity gives a moving Gaussian on the installed sheet

At the very same group, its original projective normalizer furnishes
ambient linear coordinates. The tangent of the tested material plane is
included in these coordinates, so the Schur surjectivity already proved on
the installed patch gives exactly the angular slice required by the host.
-/
noncomputable section

open Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radial coordinate is the sheet's original functional, and (1,0)
is its elected covector. -/
def installedAngularCoordinates (l : StrongDual ℝ E) (u : E) (hu : l u = 1) : (ℝ × l.ker) ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => z.1 • u + (z.2 : E)
      invFun := fun v => (l v,⟨v - l v • u,by change l (v - l v • u) = 0; simp [hu]⟩)
      map_add' := by
        rintro ⟨a,v⟩ ⟨b,w⟩
        change (a+b) • u + ((v : E)+(w : E)) = (a • u+(v : E)) + (b • u+(w : E))
        rw [add_smul]
        abel
      map_smul' := by
        rintro c ⟨a,v⟩
        change (c*a) • u + c • (v : E) = c • (a • u + (v : E))
        rw [mul_smul,smul_add]
      left_inv := by
        rintro ⟨a,v⟩
        have hv : l (v : E) = 0 := v.property
        have h : l (a • u+(v : E)) = a := by simp [hu,hv]
        apply Prod.ext
        · exact h
        · apply Subtype.ext
          change a • u + (v : E) - l (a • u+(v : E)) • u = (v : E)
          rw [h]
          abel
      right_inv := by
        intro v
        change l v • u + (v - l v • u) = v
        abel }

def installedMaterialSlice («D» : Submodule ℝ E) (l : StrongDual ℝ E) :
    materialChartTangent «D» l →L[ℝ] l.ker :=
  (Submodule.inclusion (show materialChartTangent «D» l ≤ l.ker from
    fun z hz => ((mem_materialChartTangent «D» l z).mp hz).2)).toContinuousLinearMap

private theorem moving_gaussian_at_radial_center {X S F «ι» K P : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Fintype «ι»] [DecidableEq «ι»] (j : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ X) (C : S →L[ℝ] F)
    (dC : X →L[ℝ] S →L[ℝ] F) (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ X)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ X) (slice : K →L[ℝ] P) (u : StrongDual ℝ X)
    (hu : u = chart (1,0)) (q : C.ker) (s : ℝ) (hs : 0 < s * mixedStressPencil j C u u q)
    (hr : finrank ℝ (mixedStressPencil j C u).ker = 96)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))))
    (w : Fin 2 → (mixedStressRieszPencil j C u).ker) (L : Basis (Fin 96) ℝ (mixedStressRieszPencil j C u).rangeᗮ)
    (hmin :
      let tab := fun ν => materialShapeTables j metric C dC e u (w ν) (fun k =>
        (L.coord k).toContinuousLinearMap.comp (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto)
      HasPhysicalCubicMinors (columnsOfRealImag (tab 0).1 (tab 1).1) (columnsOfRealImag (tab 0).2 (tab 1).2)) :
    MovingGaussianHostHit 96 j metric e C dC chart slice q s := by
  subst u
  exact exists_moving_gaussian_host_hit_of_rank_and_readings (by decide : 4 ≤ 96) j metric hm e C dC
    hC hdim chart slice q s hs hr hn (w 0) (w 1) L (HasPhysicalCubicMinors.election_inputs hmin)

variable {n : ℕ} {X S F Y I «ι» : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)
    [Fintype «ι»] [DecidableEq «ι»]
    {hC : Function.Surjective C} {stress : C.ker} {sign : ℝ} {sheet : Set (StrongDual ℝ X)}
    {β : I → StrongDual ℝ X} {mask : I → ℝ}

theorem installed_cubic_minors_moving_phase (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ X)
    (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ X) (f : InstalledGroupFrames a hC stress sign sheet β mask)
    {«D» : Submodule ℝ (StrongDual ℝ X)} {l : StrongDual ℝ (StrongDual ℝ X)} {ξ : StrongDual ℝ X}
    (P : InstalledGroupChart j C stress sign «D» l ξ) (hsheet : sheet ⊆ P.carrier)
    (dC : X →L[ℝ] S →L[ℝ] F) (g : Fin (installedGroupCount n)) (hmin : installedMaterialCubicMinors a metric e f dC g) :
    let pt := P.materialPoint (hsheet (f.mark g).onSheet)
    MovingGaussianHostHit 96 j metric e C dC (installedAngularCoordinates l (f.mark g).u pt.coordinate)
      (installedMaterialSlice «D» l) stress sign := by
  intro pt
  let u := (f.mark g).u
  let chart := installedAngularCoordinates l u pt.coordinate
  let slice := installedMaterialSlice «D» l
  have hcenter : chart (1,0) = u := by change (1:ℝ) • u + 0 = u; simp
  have hslice : affineAngularSlice chart slice = (materialChartTangent «D» l).subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    change (0:ℝ) • u + (v : StrongDual ℝ X) = v
    simp
  let w : Fin 2 → (mixedStressRieszPencil j C u).ker := fun ν =>
    ⟨installedCubicRight a f g ν,by rw [mixedStressRieszPencil_ker]; exact f.right_mem g ν⟩
  exact moving_gaussian_at_radial_center j metric hm e C dC hC hdim chart slice u hcenter.symm stress sign
    pt.sign pt.right (by rw [hslice]; exact pt.normal) w (installedCubicTarget a f g) hmin

/-- For the chosen point and every group one actual leading jet has one
common reserve for the entire moving marked Gaussian conclusion. -/
theorem elect_installed_velocities_with_moving_phases [Fintype I]
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (e : Basis «ι» ℝ X) (hn : fixedDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1)
    (hrows : a.heldTensorEntries) (f : InstalledGroupFrames a hC stress sign sheet β mask)
    {«D» : Submodule ℝ (StrongDual ℝ X)} {l : StrongDual ℝ (StrongDual ℝ X)} {ξ : StrongDual ℝ X}
    (P : InstalledGroupChart j C stress sign «D» l ξ) (hsheet : sheet ⊆ P.carrier)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Y) (hrank : ∀ i, 3 ≤ finrank ℝ (A i).range)
    (T : I → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : I → Real.Angle)
    (radius : I → ℝ) (hR : ∀ i, 0 < radius i) (henergy : ∀ i, ‖fourEnergyColumns (A i)‖ = radius i)
    (dHeld : (I → Y) → X →L[ℝ] S →L[ℝ] F) (hHeld : ContDiff ℝ ∞ dHeld)
    {U : Set (CubicSphereParameters A)} (hU : U ∈ 𝓝 0) :
    let x := fun i => T i (fourHarmonicColumn (θ i))
    let dx := fun i => T i (fourHarmonicVelocity (θ i))
    let value := fun (p : CubicSphereParameters A) i => fourSlotReading (x i) (cubicSphereFamily A radius p i)
    let velocity := fun (p : CubicSphereParameters A) i => fourSlotReading (dx i) (cubicSphereFamily A radius p i)
    let lead := fun p => dHeld (value p) + residualShapeDerivative j β mask (installedResidualInclusion a) (velocity p)
    ∃ p ∈ U, value p = value 0 ∧ (∀ i, ‖cubicSphereFamily A radius p i‖ = radius i) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ dC : X →L[ℝ] S →L[ℝ] F, ‖dC - lead p‖ < η → ∀ g,
        let pt := P.materialPoint (hsheet (f.mark g).onSheet)
        MovingGaussianHostHit 96 j metric e C dC (installedAngularCoordinates l (f.mark g).u pt.coordinate)
          (installedMaterialSlice «D» l) stress sign := by
  intro x dx value velocity lead
  obtain ⟨p,hp,hv,hE,η,hη,hr⟩ := elect_installed_cubic_velocities a metric hm e hrows f A hrank T θ radius
    hR henergy dHeld hHeld hU
  exact ⟨p,hp,hv,hE,η,hη,fun dC hclose g => installed_cubic_minors_moving_phase a metric hm e
    (a.dimension hn hY) f P hsheet dC g (hr dC hclose g)⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.installed_cubic_minors_moving_phase
#print axioms CriticalEmbedding.SignedPencils.P04.elect_installed_velocities_with_moving_phases
