import CriticalEmbedding.SignedPencils.P04.RegisteredFourSlotResidual
import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily

/-! # Raw first derivative of the actual masked vector residual

The same normal spray supplies every four-column coefficient, both before
and after differentiation. A fixed finite linear reading performs all
primitive-square contractions in the chosen normal coordinates.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module GlobalEmbedding.Paper CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P03
open CriticalEmbedding.Endpoint CriticalEmbedding.Incidence CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.SlowDebit
open scoped BigOperators InnerProductSpace Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Cols" n:arg => (Eu 4 →L[ℝ] Eu n)
variable {«ι» W : Type*} [Fintype «ι»] [NormedAddCommGroup W] [NormedSpace ℝ W] {N n : ℕ}

/-- Read one physical four-slot direction per label and add the original
primitive coefficients in the specified output coordinates. -/
def registeredRawResidualRead (coord : Eu N →L[ℝ] W) (r : «ι» → Eu 4) (c : «ι» → ℝ) :
    («ι» → Cols N) →L[ℝ] W :=
  ∑ i, c i • (coord.comp ((ContinuousLinearMap.apply ℝ (Eu N) (r i)).comp (ContinuousLinearMap.proj i)))

theorem registeredRawResidualRead_apply (coord : Eu N →L[ℝ] W) (r : «ι» → Eu 4) (c : «ι» → ℝ)
    (B : «ι» → Cols N) : registeredRawResidualRead coord r c B = ∑ i, c i • coord (B i (r i)) := by
  simp only [registeredRawResidualRead,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply] <;> rfl

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The parameter derivative on the original energy sphere fixes the
entire normal tangent table before applying the physical reading. The
same normal frame, label angles and unscaled masked squares occur in
both the vector and its derivative. -/
theorem registered_global_spray_residual_jet (f : M → Eu N) (foot : Y → M)
    (R χ : «ι» → Y → ℝ) (A : «ι» → Y → Cols N)
    (hn : ∀ z i u, A i z u ∈ normalSpace (I := I) f (foot z)) (y : Y)
    (hR : ∀ i, 0 < R i y) (hχ : ∀ i, χ i y = 1)
    (coord : normalSpace (I := I) f (foot y) →L[ℝ] W) (angle : «ι» → Real.Angle)
    (b : Basis (Fin n) ℝ (Eu n)) (β : «ι» → StrongDual ℝ (Eu n)) (mask : «ι» → ℝ) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f foot R χ A
    let S := normalSpace (I := I) f (foot y)
    ∃ normal : ∀ q z i u, Ω q z i u ∈ normalSpace (I := I) f (foot z),
      ∀ h : Fin ((n+1).choose 2),
        let c := fun i => originalMaskedSquareEntry (terminalCovectorBasis b) β mask i h
        let r := fun i => fourHarmonicAccelerationColumn (angle i)
        let read := registeredRawResidualRead (coord.comp S.orthogonalProjectionOnto) r c
        let B := fun q : «ι» → Cols N => Ω q y
        let g := fun q : «ι» → Cols N => ∑ i, c i • coord ⟨B q i (r i),normal q y i (r i)⟩
        g = read ∘ B ∧ HasFDerivAt g (read.comp (fderiv ℝ B 0)) 0 ∧
        ∀ (H₀ : «ι» → Cols N) (hN : ∀ i u, H₀ i u ∈ S),
          (∀ i, (∑ j : Fin 4, ⟪A i y (EuclideanSpace.single j 1),H₀ i (EuclideanSpace.single j 1)⟫_ℝ) = 0) →
          fderiv ℝ g 0 H₀ = ∑ i, c i • coord ⟨H₀ i (r i),hN i (r i)⟩ := by
  intro Ω S
  have normal (q : «ι» → Cols N) (z : Y) (i : «ι») (u : Eu 4) : Ω q z i u ∈ normalSpace (I := I) f (foot z) := by
    have val : Ω q z i u = referenceNormalSphereSpray (I := I) f foot (R i) (χ i) (A i) (q i) 1 z u := by
      with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) u
    rw [val]
    exact referenceNormalSphereSpray_normal (I := I) f foot (R i) (χ i) (A i) (q i) 1 z (hn z i) u
  refine ⟨normal,?_⟩
  intro h c r read B g
  have proj (u : Eu N) (hu : u ∈ S) : S.orthogonalProjectionOnto u = ⟨u,hu⟩ :=
    S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u,hu⟩
  have read_eq (C : «ι» → Cols N) (hc : ∀ i u, C i u ∈ S) :
      read C = ∑ i, c i • coord ⟨C i (r i),hc i (r i)⟩ := by
    rw [show read C = _ from registeredRawResidualRead_apply (coord.comp S.orthogonalProjectionOnto) r c C]
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousLinearMap.comp_apply,proj _ (hc i (r i))]
  have same : g = read ∘ B := funext fun q => (read_eq (B q) (normal q y)).symm
  obtain ⟨hB,hfix⟩ := referenceNormalSprayGlobalFamily_fderiv_fixes_normal_tangents (I := I) f foot R χ A y hR hχ
  have jet : HasFDerivAt g (read.comp (fderiv ℝ B 0)) 0 := by
    rw [same]
    exact read.hasFDerivAt.comp 0 hB
  refine ⟨same,jet,?_⟩
  intro H₀ hN energy
  rw [jet.fderiv,ContinuousLinearMap.comp_apply,show fderiv ℝ B 0 H₀ = H₀ from hfix H₀ hN energy]
  exact read_eq H₀ hN

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_global_spray_residual_jet
