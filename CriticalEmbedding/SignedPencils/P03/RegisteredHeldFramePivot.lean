import CriticalEmbedding.SignedPencils.P03.OriginalEnergyMaterialAtlas
import CriticalEmbedding.SignedPencils.P03.NativeRegisteredHeldFrames

/-! # Smooth continuation of the registered held frame

A fixed left coordinate for the center frame augments the held matrix to
an invertible square operator. Inverting this operator gives a frame for
the full measured kernel. The construction agrees exactly with the
reference frame wherever its columns already lie in the measured kernel.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule
open scoped ContDiff

section UseRegistered

open MeasureTheory Manifold GlobalEmbedding.Paper CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

variable {ι E H M EY HY Y : Type*} [Fintype ι] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]

variable {n q m s v d p : ℕ} {S F V Reg Lab Donor Copy Z : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]


variable {f : M → Eu N} {π : Y → M} {R χ : ι → Y → ℝ} {A : ι → Y → Col N}
    {hnA : ∀ y i x, A i y x∈normalSpace (I := IM) f (π y)}
    {hΩ : ∀ q y i x, CriticalEmbedding.Stress.referenceNormalSprayGlobalFamily (I := IM) f π R χ A q y i x∈
      normalSpace (I := IM) f (π y)} {b e : ℕ}
    {Mark : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]

/-- Evaluate the registered groups with the actual held operator at the
same mark and second reading. The invertible chart supplies the entire
kernel and frame injectivity; both follow from the defining frame formula. -/
theorem RegisteredEnergyMarkChart.apply_groups_of_held_frame
    (D : RegisteredEnergyMarkChart Reg Lab Donor Copy S F V Z Mark n q m s v d p b e f π R χ A hnA hΩ)
    (J l : ℕ) (t : ℝ) (u : RealChartSpace (finrank ℝ (ι → Col N))) (a : Mark)
    (hg : D.groupsAt J l t u a) (L : PencilStressCoordinates n →L[ℝ] Z)
    (H : PencilStressCoordinates n →L[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (J₀ : Z →L[ℝ] PencilStressCoordinates n) :
    let w := (t,u,a)
    let z := (a,D.vel w)
    D.read t z=(terminalCovectorBasis (D.data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
    H.toLinearMap=(D.data w).held → D.frame (t,z)=registeredHeldFrame L H J₀ → heldFramePivot L H J₀ →
    RegisteredMaterialGroupConclusion (D.data w) D.tensor (D.β t z) (D.mask t z) J b e l := by
  intro w z hread hheld hframe hp
  obtain ⟨hr,hinj⟩ := registeredHeldFrame_range_inj L H J₀ hp
  apply hg hread
  · rw [hframe,← hheld]; exact hr
  · rw [hframe]; exact hinj

end UseRegistered

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.registered_held_frame_scale_chart
#print axioms CriticalEmbedding.SignedPencils.P03.RegisteredEnergyMarkChart.apply_groups_of_held_frame
