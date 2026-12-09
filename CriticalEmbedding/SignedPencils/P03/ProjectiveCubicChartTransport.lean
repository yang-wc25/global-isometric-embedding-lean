import CriticalEmbedding.SignedPencils.P03.InstalledGroupFrames

/-! # Projective cubic failure charts on an actual installed affine slice

A projective bad chart may present any nonzero representative of a marked
line. Divide that chart by the actual affine chart functional on its
nonvanishing domain. This gives a chart through the elected physical
representative and preserves the dimension of its parameter space.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology SignedPencilScratch
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped TensorProduct

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

def affineRepresentativeDomain (l : StrongDual ℝ X) (γ : P → X) (Z : Set P) : Set P :=
  Z ∩ {z | l (γ z) ≠ 0}

def affineRepresentativeChart (l : StrongDual ℝ X) (γ : P → X) (z : P) : X :=
  (l (γ z))⁻¹ • γ z

theorem affineRepresentativeChart_differentiable (l : StrongDual ℝ X) (γ : P → X)
    (Z : Set P) (hγ : DifferentiableOn ℝ γ Z) :
    DifferentiableOn ℝ (affineRepresentativeChart l γ) (affineRepresentativeDomain l γ Z) := by
  have h : DifferentiableOn ℝ γ (affineRepresentativeDomain l γ Z) :=
    hγ.mono inter_subset_left
  exact ((l.differentiable.comp_differentiableOn h).inv fun _ hz => hz.2).smul h

theorem affineRepresentativeChart_hits (l : StrongDual ℝ X) (γ : P → X) (Z : Set P)
    {u : X} (hu : l u = 1) {z : P} (hz : z ∈ Z) {t : ℝ} (ht : t ≠ 0) (he : t • u = γ z) :
    u ∈ affineRepresentativeChart l γ '' affineRepresentativeDomain l γ Z := by
  have hξ : l (γ z) = t := by rw [←he,map_smul,hu,smul_eq_mul,mul_one]
  refine ⟨z,⟨hz,hξ.trans_ne ht⟩,?_⟩
  change (l (γ z))⁻¹ • γ z = u
  rw [hξ, ← he, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem mem_affineRepresentativeChart_iff (l : StrongDual ℝ X) (γ : P → X) (Z : Set P)
    {u : X} (hu : l u = 1) :
    u ∈ affineRepresentativeChart l γ '' affineRepresentativeDomain l γ Z ↔
      ∃ z ∈ Z, ∃ t : ℝ, t ≠ 0 ∧ t • u = γ z := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z,hz.1,l (γ z),hz.2,?_⟩
    change l (γ z) • ((l (γ z))⁻¹ • γ z) = γ z
    rw [smul_smul, mul_inv_cancel₀ (show l (γ z) ≠ 0 from hz.2), one_smul]
  · rintro ⟨z,hz,t,ht,he⟩
    exact affineRepresentativeChart_hits l γ Z hu hz ht he

/-- Intrinsic all-pairs cubic failure is a predicate on the physical
direction line. Both of its actual kernel subspaces survive a change of
nonzero representative, and the masked cubic tensor is the same. -/
theorem allPairsCubicFailure_smul_iff {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : X) (β : I → X) (mask : I → ℝ) {t : ℝ} (ht : t ≠ 0) :
    allPairsCubicFailure W C (t • u) β mask ↔ allPairsCubicFailure W C u β mask := by
  have hl : leftAt W C (t • u) = leftAt W C u := by
    ext q
    change kernelForm W C q (t • u) = 0 ↔ kernelForm W C q u = 0
    simp [map_smul,ht]
  have hr : rightAt W C (t • u) = rightAt W C u := by
    ext v
    change pencilAt W C (t • u) v = 0 ↔ pencilAt W C u v = 0
    have he : pencilAt W C (t • u) v = t • pencilAt W C u v := by
      ext q
      change kernelForm W C q (t • u) v = t • kernelForm W C q u v
      rw [map_smul] <;> rfl
    simp [he,ht]
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let failure (L : Submodule ℝ C.ker) (R : Submodule ℝ X) : Prop :=
    letI : AddCommGroup L := Module.addCommMonoidToAddCommGroup ℝ
    let F : L →ₗ[ℝ] LinearMap.BilinForm ℝ X := (kernelForm W C).comp L.subtype
    ∀ z : Fin 2 → ℂ ⊗[ℝ] R, Submodule.span ℂ (range (fun i =>
      complexLabelCubicTensor (L := ↥L) R F (β i) (mask i) z)) ≠ ⊤
  change failure (leftAt W C (t • u)) (rightAt W C (t • u)) ↔
    failure (leftAt W C u) (rightAt W C u)
  rw [hl,hr]

/-- A cover of the intrinsic bad lines gives the input to the cubic
group election, retaining exactly the original dimensions of the charts. -/
def intrinsicCubicBadCharts_of_projective_representatives
    {E I ι : Type*} [FiniteDimensional ℝ X] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (β : I → X) (mask : I → ℝ) {d : ℕ} (φ : (Fin d → ℝ) → X) (U : Set (Fin d → ℝ))
    (l : StrongDual ℝ X) (hn : ∀ y ∈ U, l (φ y) = 1)
    (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (γ : ∀ i, (Fin (m i) → ℝ) → X)
    (hγ : ∀ i, DifferentiableOn ℝ (γ i) (Z i)) (hsmall : ∀ i, m i < d)
    (hcover : ∀ y ∈ U, allPairsCubicFailure W C (φ y) β mask →
      ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • φ y = γ i z) :
    IntrinsicCubicBadCharts W C β mask φ U ι where
  m := m
  Z := fun i => affineRepresentativeDomain l (γ i) (Z i)
  bad := fun i => affineRepresentativeChart l (γ i)
  differentiable := fun i => affineRepresentativeChart_differentiable l (γ i) (Z i) (hγ i)
  dim_lt := hsmall
  covers := by
    intro y hy hb
    obtain ⟨i,z,hz,t,ht,he⟩ := hcover y hy hb
    exact ⟨i,affineRepresentativeChart_hits l (γ i) (Z i) (hn y hy) hz ht he⟩

section Physical

variable {n : ℕ} {S F Y I ι : Type*} [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [Fintype I] [Countable ι]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)

local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (R.domRestrict B.ker)

/-- The exact patch and its normalization are chosen before consuming the
projective cubic bad charts. Every physical frame lies off their normalized
images at the actual chart level and keeps its full normal Gram. -/
theorem installed_groups96_of_projective_cubic_cover
    (c : ℝ) (hc : 0 ≤ c) (hn : installedGroupDimensionThreshold c hc ≤ n)
    (hY : finrank ℝ Y = n-1) (hC : Function.Surjective C) (τ : C.ker) (s : ℝ)
    (D T : Submodule ℝ (StrongDual ℝ X)) (hD : finrank ℝ D = n/9) (hTD : T ≤ D)
    (hdef : StressDefiniteOn j C τ s D) (hT : pencilTestDim 96 n+1 ≤ finrank ℝ T)
    (htrans : GoodMaterialTest j C 96 T) (β : I → StrongDual ℝ X) (mask : I → ℝ)
    (hreading : ∀ h (i t : Fin n),
      (b i) (contractionKernelCovectorEval (j (a.source.symm (Pi.single h 1))) (b t)) =
        pencilStressReading b (Pi.single h 1) (b i) (b t))
    (hrank : ∀ q : C.ker, q ≠ 0 → (97*n)/100 ≤ finrank ℝ (physicalStressBilinear j C q).range)
    (J : ℕ) (hJ : (J : ℝ) ≤ c * Real.sqrt (n : ℝ))
    (hdouble : ∀ u v : StrongDual ℝ X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel W₀ u v) ≤ J) :
    ∃ (l : StrongDual ℝ (StrongDual ℝ X)) (ξ : StrongDual ℝ X),
      InstalledSheetPatch a τ s 96 D l ξ ∧
      ∀ (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (γ : ∀ i, (Fin (m i) → ℝ) → StrongDual ℝ X),
        (∀ i, DifferentiableOn ℝ (γ i) (Z i)) → (∀ i, m i+96*96+1 < n/9) →
        (∀ u, PhysicalSheetPoint j C τ s 96 D l u → allPairsCubicFailure W₀ C₀ u β mask →
          ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z) →
        ∃ T₀ : ExactSignedProjectiveSheet W₀ C₀ (installedGroupKernelEquiv a τ) s
            {u | PhysicalSheetPoint j C τ s 96 D l u} 96,
          T₀.d + 96*96 + 1 = finrank ℝ D ∧ T₀.φ 0 = ξ ∧ T₀.ell = l.toLinearMap ∧
          InstalledSignedCubicGroupFrames a hC τ s 96 (n/(17*96)) D l β mask (T₀.φ '' T₀.U)
            (⋃ i, affineRepresentativeChart l (γ i) '' affineRepresentativeDomain l (γ i) (Z i)) := by
  obtain ⟨l,ξ,hp,groups⟩ := installed_testPlane_normalized_groups96 (ι := ι) a c hc hn hY hC τ s
    D T hD hTD hdef hT htrans β mask hreading hrank J hJ hdouble
  refine ⟨l,ξ,hp,?_⟩
  intro m Z γ hγ hsmall hcover
  apply groups m (fun i => affineRepresentativeDomain l (γ i) (Z i))
    (fun i => affineRepresentativeChart l (γ i))
    (fun i => affineRepresentativeChart_differentiable l (γ i) (Z i) (hγ i)) hsmall
  intro u hpoint hbad
  obtain ⟨i,z,hz,t,ht,he⟩ := hcover u hpoint hbad
  exact ⟨i,affineRepresentativeChart_hits l (γ i) (Z i) hpoint.coordinate hz ht he⟩

end Physical
end CriticalEmbedding.SignedPencils.P03
