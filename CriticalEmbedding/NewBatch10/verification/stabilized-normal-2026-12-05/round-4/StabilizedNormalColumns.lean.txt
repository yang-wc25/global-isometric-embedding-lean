import CriticalEmbedding.Foundations.Phase1.NormalBundle
import CriticalEmbedding.Foundations.Phase1.KernelSubbundle
import CriticalEmbedding.Reference.GraphSeed
import CriticalEmbedding.NewBatch10.StableBundleRestriction

/-! # The original normal bundle inside the zero-extended immersion -/

noncomputable section

open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

open CriticalEmbedding.Reference

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "j₁" => OrthonormalBasis.repr (OrthonormalBasis.singleton (Fin 1) ℝ)
local notation "K" => Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n))

/-- Embed one stabilized normal fiber using the horizontal and vertical blocks
of the original Euclidean space. -/
def stabilizedNormalFiberMap (i : M → E m) (x : M) :
    (normalSpace (I := IM) i x × ℝ) →ₗ[ℝ] E (m + 1) :=
  (graphConcat m 1).toLinearMap.comp
    ((normalSpace (I := IM) i x).subtype.prodMap (j₁).toLinearEquiv.toLinearMap)

@[simp] theorem stabilizedNormalFiberMap_apply (i : M → E m) (x : M)
    (p : normalSpace (I := IM) i x × ℝ) :
    stabilizedNormalFiberMap (n := n) i x p =
      graphConcat m 1 ((p.1 : E m), j₁ p.2) := rfl

/-- The normal equation of the horizontal zero-extension tests precisely the
horizontal coordinate against the original immersion derivative. -/
theorem mem_normalSpace_graphLeft_iff (i : M → E m) (x : M)
    (hiAt : MDifferentiableAt IM 𝓘(ℝ, E m) i x) (v : E m) (w : E 1) :
    graphConcat m 1 (v, w) ∈ normalSpace (I := IM) (graphLeft m 1 ∘ i) x ↔
      v ∈ normalSpace (I := IM) i x := by
  let L := (graphLeft m 1).toContinuousLinearMap
  change graphConcat m 1 (v, w) ∈ (mvfderiv IM (L ∘ i) x).toLinearMap.rangeᗮ ↔
    v ∈ (mvfderiv IM i x).toLinearMap.rangeᗮ
  rw [mvfderiv_linear_postcomp L hiAt]
  simp only [Submodule.mem_orthogonal]
  have hpair (t : TangentSpace IM x) :
      inner ℝ (L (mvfderiv IM i x t)) (graphConcat m 1 (v, w)) =
        inner ℝ (mvfderiv IM i x t) v := by
    change inner ℝ (graphConcat m 1 (mvfderiv IM i x t, 0)) (graphConcat m 1 (v, w)) = _
    rw [graphConcat_inner, inner_zero_left, add_zero]
  constructor
  · intro h u hu
    obtain ⟨t, rfl⟩ := hu
    exact (hpair t).symm.trans (h _ ⟨t, rfl⟩)
  · intro h u hu
    obtain ⟨t, rfl⟩ := hu
    exact (hpair t).trans (h _ ⟨t, rfl⟩)

theorem stabilizedNormalFiberMap_injective (i : M → E m) (x : M) :
    Function.Injective (stabilizedNormalFiberMap (n := n) i x) := by
  intro p q hpq
  have he : ((p.1 : E m), j₁ p.2) = ((q.1 : E m), j₁ q.2) :=
    (graphConcat m 1).injective hpq
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) ((j₁).injective (congrArg Prod.snd he))

theorem stabilizedNormalFiberMap_range (i : M → E m) (x : M)
    (hiAt : MDifferentiableAt IM 𝓘(ℝ, E m) i x) :
    (stabilizedNormalFiberMap (n := n) i x).range =
      normalSpace (I := IM) (graphLeft m 1 ∘ i) x := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact (mem_normalSpace_graphLeft_iff i x hiAt _ _).mpr p.1.property
  · intro hy
    obtain ⟨⟨v, w⟩, rfl⟩ := (graphConcat m 1).surjective y
    have hv := (mem_normalSpace_graphLeft_iff i x hiAt v w).mp hy
    refine ⟨(⟨v, hv⟩, (j₁).symm w), ?_⟩
    simp only [stabilizedNormalFiberMap_apply, LinearIsometryEquiv.apply_symm_apply]

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

attribute [local instance] Phase1.normalCotangentModelInner

private local instance cotangentNorm (x : M) :
    NormedAddCommGroup (StrongDual ℝ (TangentSpace IM x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ (E n)))

private local instance cotangentSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace IM x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ (E n)))

private theorem contMDiff_normalTotalInclusion (i : M → E m)
    (hi : ContMDiff IM 𝓘(ℝ, E m) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ, E m) i x)) :
    let p := Phase1.immersionNormalPrebundle (I := IM) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff ((IM).prod 𝓘(ℝ, K)) ((IM).prod 𝓘(ℝ, E m)) ∞
      (fun z : TotalSpace K (fun x ↦ normalSpace (I := IM) i x) ↦
        TotalSpace.mk' (E m) (E := Bundle.Trivial M (E m)) z.proj (z.2 : E m)) := by
  let P := fun (S : M → Submodule ℝ (E m)) (p : VectorPrebundle ℝ K (fun x ↦ S x)) ↦
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff ((IM).prod 𝓘(ℝ, K)) ((IM).prod 𝓘(ℝ, E m)) ∞
      (fun z : TotalSpace K (fun x ↦ S x) ↦
        TotalSpace.mk' (E m) (E := Bundle.Trivial M (E m)) z.proj (z.2 : E m))
  apply Phase1.immersionNormalPrebundle_induction (I := IM) i hi hinj P
  exact Phase1.bundleKernelTotalInclusion_contMDiff IM (E m) (StrongDual ℝ (E n))
    (Bundle.Trivial M (E m)) (fun x ↦ StrongDual ℝ (TangentSpace IM x))
    (Phase1.immersionNormalRow (I := IM) i) (Phase1.contMDiff_immersionNormalRow i hi)
    (fun x ↦ Phase1.immersionNormalRow_surjective i x (hinj x))

/-- Evaluation is smooth on the original normal atlas, stabilized by the
trivial real line, and lands in the ordinary ambient Euclidean space. -/
theorem contMDiff_stabilizedNormalFiberMap_eval (i : M → E m)
    (hi : ContMDiff IM 𝓘(ℝ, E m) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ, E m) i x)) :
    let p := Phase1.immersionNormalPrebundle (I := IM) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff ((IM).prod 𝓘(ℝ, K × ℝ)) 𝓘(ℝ, E (m + 1)) ∞
      (fun z : TotalSpace (K × ℝ) ((fun x ↦ ↥(normalSpace (I := IM) i x)) ×ᵇ Bundle.Trivial M ℝ) ↦
        stabilizedNormalFiberMap (n := n) i z.proj z.2) := by
  let p := Phase1.immersionNormalPrebundle (I := IM) i hi hinj
  let _ := p.totalSpaceTopology
  let _ := p.toFiberBundle
  let _ := p.toVectorBundle
  let ν := fun x ↦ ↥(normalSpace (I := IM) i x)
  let D := TotalSpace (K × ℝ) (ν ×ᵇ Bundle.Trivial M ℝ)
  let J := (IM).prod 𝓘(ℝ, K × ℝ)
  have hπ : ContMDiff J IM ∞ (fun z : D ↦ z.proj) := Bundle.contMDiff_proj _
  have hnormal : ContMDiff J ((IM).prod 𝓘(ℝ, K)) ∞
      (fun z : D ↦ TotalSpace.mk' K (E := ν) z.proj z.2.1) := by
    intro z
    have hid : ContMDiffAt J J ∞ (id : D → D) z := contMDiffAt_id
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨hπ z,
      (ContinuousLinearMap.fst ℝ K ℝ).contDiff.comp_contMDiffAt
        (Bundle.contMDiffAt_totalSpace.mp hid).2⟩
  have hval : ContMDiff J 𝓘(ℝ, E m) ∞ (fun z : D ↦ (z.2.1 : E m)) := by
    have ht := (contMDiff_normalTotalInclusion i hi hinj).comp hnormal
    exact fun z ↦ (Bundle.contMDiffAt_totalSpace.mp (ht z)).2
  have hscalar : ContMDiff J 𝓘(ℝ) ∞ (fun z : D ↦ z.2.2) := by
    intro z
    have hid : ContMDiffAt J J ∞ (id : D → D) z := contMDiffAt_id
    exact (ContinuousLinearMap.snd ℝ K ℝ).contDiff.comp_contMDiffAt
      (Bundle.contMDiffAt_totalSpace.mp hid).2
  exact (graphConcat m 1).contDiff.contMDiff.comp
    (hval.prodMk_space ((j₁).toContinuousLinearEquiv.contDiff.contMDiff.comp hscalar))

#print axioms stabilizedNormalFiberMap
#print axioms stabilizedNormalFiberMap_apply
#print axioms mem_normalSpace_graphLeft_iff
#print axioms stabilizedNormalFiberMap_injective
#print axioms stabilizedNormalFiberMap_range
#print axioms contMDiff_stabilizedNormalFiberMap_eval

end CriticalEmbedding.NewBatch10
