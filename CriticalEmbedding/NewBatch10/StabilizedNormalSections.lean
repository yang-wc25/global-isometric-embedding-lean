import CriticalEmbedding.Foundations.Phase1.NestedKernel
import CriticalEmbedding.NewBatch10.StabilizedNormalColumns
import CriticalEmbedding.Reference.CriticalSeed
import Mathlib.Tactic.FinCases

/-! # Intrinsic sections as columns of the same zero-extended immersion

Both section hypotheses use the normal atlas of the given immersion. Their
ambient values are obtained through its stabilized fiber inclusion.
-/

noncomputable section
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

-- Section composition uses the given normal fibers and evaluation map.
-- All differential and range calculations have already been proved for them.
attribute [local irreducible] Phase1.immersionNormalPrebundle GlobalEmbedding.Paper.normalSpace
  mfderiv stabilizedNormalFiberMap

private def stabilizedSectionLift {B : Type*} (F : Type*) (ν : B → Type*)
    (s : (x : B) → ν x × ℝ) (x : B) : TotalSpace (F × ℝ) (ν ×ᵇ Bundle.Trivial B ℝ) :=
  TotalSpace.mk' (F × ℝ) (E := ν ×ᵇ Bundle.Trivial B ℝ) x (s x)

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  (i : M → E m)
  (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ i)
  (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) i x))

/-- Two continuous, independent stabilized normal sections give ambient columns
for the zero-extension of the original immersion, with its actual differential. -/
theorem continuous_stabilizedNormalColumns
    (s₁ s₂ : (x : M) → normalSpace (I := 𝓘(ℝ, E n)) i x × ℝ) :
    let p := Phase1.immersionNormalPrebundle (I := 𝓘(ℝ, E n)) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    Continuous (fun x ↦ TotalSpace.mk' (Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n)) × ℝ)
      (E := (fun y : M ↦ ↥(normalSpace (I := 𝓘(ℝ, E n)) i y)) ×ᵇ Bundle.Trivial M ℝ) x (s₁ x)) →
    Continuous (fun x ↦ TotalSpace.mk' (Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n)) × ℝ)
      (E := (fun y : M ↦ ↥(normalSpace (I := 𝓘(ℝ, E n)) i y)) ×ᵇ Bundle.Trivial M ℝ) x (s₂ x)) →
    (∀ x, LinearIndependent ℝ ![s₁ x, s₂ x]) →
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (m + 1)) ∞ (Reference.graphLeft m 1 ∘ i) ∧
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (m + 1)) (Reference.graphLeft m 1 ∘ i) x)) ∧
    Continuous (fun x ↦ stabilizedNormalFiberMap (n := n) i x (s₁ x)) ∧
    Continuous (fun x ↦ stabilizedNormalFiberMap (n := n) i x (s₂ x)) ∧
    (∀ x, LinearIndependent ℝ ![stabilizedNormalFiberMap (n := n) i x (s₁ x),
      stabilizedNormalFiberMap (n := n) i x (s₂ x)]) ∧
    (∀ x, stabilizedNormalFiberMap (n := n) i x (s₁ x) ∈
      normalSpace (I := 𝓘(ℝ, E n)) (Reference.graphLeft m 1 ∘ i) x ∧
      stabilizedNormalFiberMap (n := n) i x (s₂ x) ∈
      normalSpace (I := 𝓘(ℝ, E n)) (Reference.graphLeft m 1 ∘ i) x) := by
  intro p h₁ h₂ hind
  let := p.totalSpaceTopology
  let := p.toFiberBundle
  let := p.toVectorBundle
  let lift := stabilizedSectionLift (Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n)))
    (fun x : M ↦ ↥(normalSpace (I := 𝓘(ℝ, E n)) i x))
  have hJ := contMDiff_stabilizedNormalFiberMap_eval (n := n) i hi hinj
  have hcol₁ := hJ.continuous.comp (f := lift s₁) h₁
  have hcol₂ := hJ.continuous.comp (f := lift s₂) h₂
  refine ⟨(Reference.graphLeft m 1).toContinuousLinearMap.contMDiff.comp hi,
    fun x ↦ Reference.injective_mfderiv_linear_isometry (Reference.graphLeft m 1)
      ((hi x).mdifferentiableAt (by simp)) (hinj x),
    hcol₁, hcol₂, ?_, ?_⟩
  · intro x
    let J := stabilizedNormalFiberMap (n := n) i x
    have hvec : (J ∘ ![s₁ x, s₂ x]) = ![J (s₁ x), J (s₂ x)] := by
      funext j
      fin_cases j <;> rfl
    rw [← hvec]
    exact (hind x).map' J (LinearMap.ker_eq_bot.mpr (stabilizedNormalFiberMap_injective (n := n) i x))
  · intro x
    rw [← stabilizedNormalFiberMap_range (n := n) i x ((hi x).mdifferentiableAt (by simp))]
    exact ⟨⟨s₁ x, rfl⟩, ⟨s₂ x, rfl⟩⟩

/-- Smoothness of the original total-space section gives smoothness of its
very same ambient column. -/
theorem contMDiff_stabilizedNormalSection
    (s : (x : M) → normalSpace (I := 𝓘(ℝ, E n)) i x × ℝ) :
    let p := Phase1.immersionNormalPrebundle (I := 𝓘(ℝ, E n)) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff 𝓘(ℝ, E n)
      ((𝓘(ℝ, E n)).prod 𝓘(ℝ, Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n)) × ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n)) × ℝ)
        (E := (fun y : M ↦ ↥(normalSpace (I := 𝓘(ℝ, E n)) i y)) ×ᵇ Bundle.Trivial M ℝ) x (s x)) →
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (m + 1)) ∞
      (fun x ↦ stabilizedNormalFiberMap (n := n) i x (s x)) := by
  intro p hs
  let := p.totalSpaceTopology
  let := p.toFiberBundle
  let := p.toVectorBundle
  let σ := stabilizedSectionLift (Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n)))
    (fun x : M ↦ ↥(normalSpace (I := 𝓘(ℝ, E n)) i x)) s
  have hcomp := (contMDiff_stabilizedNormalFiberMap_eval (n := n) i hi hinj).comp (f := σ) hs
  exact hcomp

#print axioms continuous_stabilizedNormalColumns
#print axioms contMDiff_stabilizedNormalSection

local notation "IM" => 𝓘(ℝ, E n)
local notation "Kₘ" => Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n))

attribute [local instance] Phase1.normalCotangentModelInner

/-- An ambient smooth vector along a smooth base map lifts smoothly to the actual
normal bundle of the immersion whenever it lies in the corresponding normal fiber. -/
theorem contMDiff_normalLift_of_contMDiff
    {D H B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
    {J : ModelWithCorners ℝ D H}
    (b : B → M) (hb : ContMDiff J IM ∞ b)
    (s : B → E m) (hs : ContMDiff J 𝓘(ℝ, E m) ∞ s)
    (hmem : ∀ z, s z ∈ normalSpace (I := IM) i (b z)) :
    let p := Phase1.immersionNormalPrebundle (I := IM) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff J ((IM).prod 𝓘(ℝ, Kₘ)) ∞ (fun z ↦ TotalSpace.mk' Kₘ
      (E := fun x : M ↦ ↥(normalSpace (I := IM) i x)) (b z) ⟨s z, hmem z⟩) := by
  letI (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace IM x)) :=
    inferInstanceAs (NormedAddCommGroup (StrongDual ℝ (E n)))
  letI (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace IM x)) :=
    inferInstanceAs (NormedSpace ℝ (StrongDual ℝ (E n)))
  have hamb : ContMDiff J ((IM).prod 𝓘(ℝ, E m)) ∞
      (fun z ↦ TotalSpace.mk' (E m) (E := Bundle.Trivial M (E m)) (b z) (s z)) := by
    intro z
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨hb z, hs z⟩
  let lift (S : M → Submodule ℝ (E m)) (h : ∀ z, s z ∈ S (b z)) (z : B) :
      TotalSpace Kₘ (fun x ↦ ↥(S x)) :=
    TotalSpace.mk' Kₘ (b z) ⟨s z, h z⟩
  let P := fun (S : M → Submodule ℝ (E m)) (p : VectorPrebundle ℝ Kₘ (fun x ↦ S x)) ↦
    ∀ h : ∀ z, s z ∈ S (b z),
      letI := p.totalSpaceTopology
      letI := p.toFiberBundle
      ContMDiff J ((IM).prod 𝓘(ℝ, Kₘ)) ∞ (lift S h)
  have hn : P (normalSpace (I := IM) i) (Phase1.immersionNormalPrebundle (I := IM) i hi hinj) := by
    apply Phase1.immersionNormalPrebundle_induction (I := IM) i hi hinj P
    intro h
    exact (Phase1.bundleKernel_param_contMDiff_iff IM (E m) (StrongDual ℝ (E n))
      (Bundle.Trivial M (E m)) (fun x ↦ StrongDual ℝ (TangentSpace IM x))
      (Phase1.immersionNormalRow (I := IM) i) (Phase1.contMDiff_immersionNormalRow i hi)
      (fun x ↦ Phase1.immersionNormalRow_surjective i x (hinj x)) J
      (lift (fun x ↦ (Phase1.immersionNormalRow (I := IM) i x).ker) h)).mpr hamb
  exact hn hmem

end CriticalEmbedding.NewBatch10
