import CriticalEmbedding.SignedPencils.P03.MeasuredKernelRankElection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Excluding a zero member of the original measured pencil

The evaluation need not be onto. At a zero restriction to the original
measurement kernel, its rank still gives that many independent equations
for every kernel basis vector. The proof differentiates the actual Schur
kernel graph and projects its zero incidence to the same raw parameter.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module MeasureTheory GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper
open scoped ContDiff

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section KernelGraph

variable {W E Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The upper-right block is a continuous linear reading of the original
operator perturbation, on the original kernel. -/
def kernelUpperReading (B : W →L[ℝ] E) :
    (W →L[ℝ] E) →L[ℝ] (B.ker →L[ℝ] B.range) :=
  (ContinuousLinearMap.compL ℝ B.ker E B.range B.range.orthogonalProjectionOnto).comp
    ((ContinuousLinearMap.compL ℝ B.ker W E).flip B.ker.subtypeL)

@[simp] theorem kernelUpperReading_apply (B A : W →L[ℝ] E) :
    kernelUpperReading B A = rankQBlockN B A := rfl

def kernelGraphDifferential (B : W →L[ℝ] E) :
    (W →L[ℝ] E) →L[ℝ] (B.ker →L[ℝ] W) :=
  -((ContinuousLinearMap.compL ℝ B.ker B.range W (rankQRangeSection B)).comp
    (kernelUpperReading B))

@[simp] theorem kernelGraphDifferential_apply (B A : W →L[ℝ] E) (k : B.ker) :
    kernelGraphDifferential B A k = -(rankQRangeSection B (rankQBlockN B A k)) := rfl

theorem rankKernelGraph_contDiffAt (B A : W →L[ℝ] E)
    (hA : (rankQBlockA B A).IsInvertible) :
    ContDiffAt ℝ ∞ (rankQKernelGraph B) A := by
  have hi := hA.contDiffAt_map_inverse.comp A (rankQBlockA_contDiff B).contDiffAt
  exact contDiffAt_const.sub (contDiffAt_const.clm_comp
    (hi.clm_comp (rankQBlockN_contDiff B).contDiffAt))

/-- Differentiating the inverse block contributes zero at the reference
operator because its upper-right block is exactly zero there. -/
theorem rankKernelGraph_hasFDerivAt_self (B : W →L[ℝ] E) :
    HasFDerivAt (rankQKernelGraph B) (kernelGraphDifferential B) B := by
  have hp : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let inverseBlock := fun A : W →L[ℝ] E => (rankQBlockA B A).inverse
  have hi : DifferentiableAt ℝ inverseBlock B :=
    (hp.contDiffAt_map_inverse.comp B (rankQBlockA_contDiff B).contDiffAt).differentiableAt
      (by simp)
  have hN : HasFDerivAt (rankQBlockN B) (kernelUpperReading B) B :=
    (kernelUpperReading B).hasFDerivAt
  have hprod := hi.hasFDerivAt.clm_comp hN
  have hderiv :
      (ContinuousLinearMap.compL ℝ B.ker B.range B.range (inverseBlock B)).comp
          (kernelUpperReading B) +
        ((ContinuousLinearMap.compL ℝ B.ker B.range B.range).flip (rankQBlockN B B)).comp
          (fderiv ℝ inverseBlock B) = kernelUpperReading B := by
    ext A k
    simp [inverseBlock,rankQBlockA_self,rankQBlockN_self]
  rw [hderiv] at hprod
  have hpost := (hasFDerivAt_const (𝕜 := ℝ) (rankQRangeSection B) B).clm_comp hprod
  have h := (hasFDerivAt_const (𝕜 := ℝ) B.ker.subtypeL B).sub
    hpost
  convert! h using 1 <;>
    simp only [ContinuousLinearMap.comp_zero,add_zero,zero_sub,
      rankQKernelGraph,kernelGraphDifferential,inverseBlock,Pi.sub_apply]

@[simp] theorem rankKernelGraph_self (B : W →L[ℝ] E) :
    rankQKernelGraph B B = B.ker.subtypeL := by
  simp only [rankQKernelGraph,rankQBlockN_self,ContinuousLinearMap.comp_zero,sub_zero]

def kernelRestrictionDifferential (B : W →L[ℝ] E) (R : W →L[ℝ] Z) :
    (W →L[ℝ] E) →L[ℝ] (B.ker →L[ℝ] Z) :=
  (ContinuousLinearMap.compL ℝ B.ker W Z R).comp (kernelGraphDifferential B)

theorem kernelRestriction_hasFDerivAt_self (B : W →L[ℝ] E) (R : W →L[ℝ] Z) :
    HasFDerivAt (fun A => R.comp (rankQKernelGraph B A))
      (kernelRestrictionDifferential B R) B := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) R B).clm_comp
    (rankKernelGraph_hasFDerivAt_self B)
  simpa only [ContinuousLinearMap.comp_zero,add_zero,kernelRestrictionDifferential] using h

/-- Evaluation descends to the original range section when it kills the
actual kernel. Its image is unchanged, even if evaluation is not onto. -/
theorem evaluation_range_section_surjective (B : W →L[ℝ] E) (R : W →L[ℝ] Z)
    (hzero : R.domRestrict B.ker = 0) :
    Function.Surjective (R.rangeRestrict.comp (rankQRangeSection B)) := by
  rintro ⟨z,w,rfl⟩
  refine ⟨B.rangeRestrict w,Subtype.ext ?_⟩
  have h := DFunLike.congr_fun hzero (rankQKernelProjection B w)
  change R (w-rankQRangeSection B (B.rangeRestrict w)) = 0 at h
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- Each map from the original kernel to the actual evaluation image is
realized by an original operator perturbation. -/
theorem kernelRestrictionDifferential_rank_lower (B : W →L[ℝ] E) (R : W →L[ℝ] Z)
    (hzero : R.domRestrict B.ker = 0) :
    finrank ℝ B.ker * finrank ℝ R.range ≤ finrank ℝ (kernelRestrictionDifferential B R).range := by
  let T := R.rangeRestrict.comp (rankQRangeSection B)
  obtain ⟨S,hS⟩ := T.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (evaluation_range_section_surjective B R hzero))
  let embed : (B.ker →L[ℝ] R.range) →L[ℝ] (B.ker →L[ℝ] Z) :=
    ContinuousLinearMap.compL ℝ B.ker R.range Z R.range.subtypeL
  have hinj : Function.Injective embed := by
    intro A D h
    apply ContinuousLinearMap.ext
    intro k
    apply Subtype.ext
    exact DFunLike.congr_fun h k
  have hsub : embed.range ≤ (kernelRestrictionDifferential B R).range := by
    rintro _ ⟨A,rfl⟩
    let perturb := -B.range.subtypeL.comp (S.comp (A.comp (rankQKernelProjection B)))
    refine ⟨perturb,?_⟩
    ext k
    have hA := congrArg Subtype.val (DFunLike.congr_fun hS (A k))
    change R (rankQRangeSection B (S (A k))) = (A k : Z) at hA
    change R (-(rankQRangeSection B (rankQBlockN B perturb k))) = (A k : Z)
    have hN : rankQBlockN B perturb k = -(S (A k)) := by
      change B.range.orthogonalProjectionOnto (-(S (A (rankQKernelProjection B k)) : E)) = _
      rw [rankQKernelProjection_kernel,map_neg]
      exact congrArg Neg.neg (B.range.orthogonalProjectionOnto_mem_subspace_eq_self (S (A k)))
    simpa only [hN,map_neg,neg_neg] using hA
  have he : finrank ℝ (B.ker →L[ℝ] R.range) = finrank ℝ embed.range :=
    (LinearEquiv.ofInjective embed.toLinearMap hinj).finrank_eq
  let e : (B.ker →ₗ[ℝ] R.range) ≃ₗ[ℝ] (B.ker →L[ℝ] R.range) :=
    LinearMap.toContinuousLinearMap
  have hdim : finrank ℝ (B.ker →L[ℝ] R.range) = finrank ℝ B.ker * finrank ℝ R.range := by
    rw [← e.finrank_eq,Module.finrank_linearMap]
  rw [← hdim,he]
  exact Submodule.finrank_mono hsub

end KernelGraph

section OriginalIncidence

variable {W E Z M : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

/-- A frozen material evaluation differentiates through the same original
kernel graph; its parameter derivative includes every graph perturbation. -/
theorem original_kernel_restriction_rank_lower {p : ℕ}
    (C : ((Fin p → ℝ) × M) → W →L[ℝ] E) (R : M → W →L[ℝ] Z)
    (x : (Fin p → ℝ) × M) (hC : DifferentiableAt ℝ C x)
    (hR : DifferentiableAt ℝ (fun y : (Fin p → ℝ) × M => R y.2) x)
    (honto : Function.Surjective ((fderiv ℝ C x).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)))
    (hzero : (R x.2).domRestrict (C x).ker = 0) :
    finrank ℝ (C x).ker * finrank ℝ (R x.2).range ≤
      finrank ℝ (fderiv ℝ
        (fun y : (Fin p → ℝ) × M => (R y.2).comp (rankQKernelGraph (C x) (C y))) x).range := by
  let P := Fin p → ℝ
  let B := C x
  let equation := fun y : P × M => (R y.2).comp (rankQKernelGraph B (C y))
  let T := kernelRestrictionDifferential B (R x.2)
  have hbase : HasFDerivAt (rankQKernelGraph B) (kernelGraphDifferential B) (C x) :=
    rankKernelGraph_hasFDerivAt_self B
  have hgraph : HasFDerivAt (fun y : P × M => rankQKernelGraph B (C y))
      ((kernelGraphDifferential B).comp (fderiv ℝ C x)) x := by
    exact HasFDerivAt.comp (f := C) (g := rankQKernelGraph B)
      (f' := fderiv ℝ C x) (g' := kernelGraphDifferential B) x hbase hC.hasFDerivAt
  have hfull := hR.hasFDerivAt.clm_comp hgraph
  have hi : HasFDerivAt (fun q : P => (q,x.2)) (ContinuousLinearMap.inl ℝ P M) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have hparameter : HasFDerivAt (fun q : P => C (q,x.2))
      ((fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ P M)) x.1 :=
    hC.hasFDerivAt.comp (f := fun q : P => (q,x.2)) x.1 hi
  have hfixed : HasFDerivAt (fun q : P => (R x.2).comp (rankQKernelGraph B (C (q,x.2))))
      (T.comp ((fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ P M))) x.1 := by
    exact HasFDerivAt.comp (f := fun q : P => C (q,x.2))
      (g := fun A : W →L[ℝ] E => (R x.2).comp (rankQKernelGraph B A))
      (f' := (fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ P M)) (g' := T)
      x.1 (kernelRestriction_hasFDerivAt_self B (R x.2)) hparameter
  have he : (fderiv ℝ equation x).comp (ContinuousLinearMap.inl ℝ P M) =
      T.comp ((fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ P M)) := by
    rw [hfull.fderiv]
    exact (hfull.comp (f := fun q : P => (q,x.2)) x.1 hi).unique hfixed
  have hsub : T.range ≤ (fderiv ℝ equation x).range := by
    rintro _ ⟨D,rfl⟩
    obtain ⟨q,hq⟩ := honto D
    refine ⟨ContinuousLinearMap.inl ℝ P M q,?_⟩
    have h := DFunLike.congr_fun he q
    change fderiv ℝ equation x (ContinuousLinearMap.inl ℝ P M q) =
      T (((fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ P M)) q) at h
    exact h.trans (congrArg T hq)
  exact (kernelRestrictionDifferential_rank_lower B (R x.2) hzero).trans
    (Submodule.finrank_mono hsub)

/-- Exclude zero pencil members on all marked charts simultaneously. The
evaluation rank bound is paid without an onto-evaluation assumption. -/
theorem zero_measured_pencil_projection_null {p n a : ℕ}
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (C : ((Fin p → ℝ) × M) → W →L[ℝ] E) (hC : ContDiffOn ℝ ∞ C O)
    (R : M → W →L[ℝ] Z) (hR : ContDiffOn ℝ ∞ (fun y : (Fin p → ℝ) × M => R y.2) O)
    (hCsurj : ∀ y ∈ O, Function.Surjective (C y))
    (hker : ∀ y ∈ O, finrank ℝ (C y).ker = n)
    (hrank : ∀ y ∈ O, a ≤ finrank ℝ (R y.2).range)
    (honto : ∀ y ∈ O, Function.Surjective ((fderiv ℝ C y).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)))
    (hcost : finrank ℝ M < n*a) :
    volume {q : Fin p → ℝ | ∃ t : M, (q,t) ∈ O ∧ (R t).domRestrict (C (q,t)).ker = 0} = 0 := by
  let P := Fin p → ℝ
  let bad := {y : P × M | y ∈ O ∧ (R y.2).domRestrict (C y).ker = 0}
  have hnull : volume (Prod.fst '' bad) = 0 := by
    apply avoidance_image_null_of_locally_null volume bad Prod.fst
    intro x hx
    let B := C x
    let equation := fun y : P × M => (R y.2).comp (rankQKernelGraph B (C y))
    let U := O ∩ {y | (rankQBlockA B (C y)).IsInvertible}
    have hU : IsOpen U :=
      ((rankQBlockA_contDiff B).comp_contDiffOn hC).continuousOn.isOpen_inter_preimage hO
        ContinuousLinearMap.isOpen_setOfPred_isInvertible
    have hxU : x ∈ U := by
      refine ⟨hx.1,?_⟩
      change (rankQBlockA (C x) (C x)).IsInvertible
      rw [rankQBlockA_self]
      exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
    have hgraph : ContDiffOn ℝ ∞ (fun y => rankQKernelGraph B (C y)) U := by
      intro y hy
      exact ((rankKernelGraph_contDiffAt B (C y) hy.2).comp y
        (hC.contDiffAt (hO.mem_nhds hy.1))).contDiffWithinAt
    have hsmooth : ContDiffOn ℝ ∞ equation U :=
      (hR.mono (fun _ hy => hy.1)).clm_comp hgraph
    have hzero : equation x = 0 := by
      change (R x.2).comp (rankQKernelGraph B B) = 0
      rw [rankKernelGraph_self]
      exact hx.2
    have hsize : finrank ℝ (P × M) < p+finrank ℝ (fderiv ℝ equation x).range := by
      have hl := original_kernel_restriction_rank_lower C R x
        ((hC.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp))
        ((hR.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp))
        (honto x hx.1) hx.2
      rw [hker x hx.1] at hl
      change n * finrank ℝ (R x.2).range ≤
        finrank ℝ (fderiv ℝ equation x).range at hl
      have hm := Nat.mul_le_mul_left n (hrank x hx.1)
      have hP : finrank ℝ P = p := by simp [P]
      rw [Module.finrank_prod,hP]
      exact Nat.add_lt_add_left (hcost.trans_le (hm.trans hl)) p
    obtain ⟨T,hT,hxT,hTU,hTN⟩ := avoidance_euclidean_local_projection_null hU hsmooth
      contDiff_fst.contDiffOn hxU hzero hsize
    refine ⟨T,hT,hxT,measure_mono_null ?_ hTN⟩
    rintro q ⟨y,⟨hy,hyT⟩,rfl⟩
    refine ⟨y,⟨hyT,?_⟩,rfl⟩
    change equation y = 0
    ext k
    have hrange : finrank ℝ (C y).range = finrank ℝ B.range := by
      rw [LinearMap.range_eq_top.mpr (hCsurj y hy.1),
        LinearMap.range_eq_top.mpr (hCsurj x hx.1)]
    have hschur : rankQSchur B (C y) = 0 :=
      (rankQSchur_eq_zero_iff_rank B (C y) (hTU hyT).2).mpr hrange
    have hk : C y (rankQKernelGraph B (C y) k) = 0 :=
      (rankQKernelGraph_mem_ker_iff B (C y) (hTU hyT).2 k).mpr
        (by rw [hschur]; rfl)
    exact DFunLike.congr_fun hy.2 ⟨rankQKernelGraph B (C y) k,hk⟩
  apply measure_mono_null _ hnull
  rintro q ⟨t,ht,hzero⟩
  exact ⟨(q,t),⟨ht,hzero⟩,rfl⟩

theorem ae_no_zero_measured_pencil {p n a : ℕ}
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (C : ((Fin p → ℝ) × M) → W →L[ℝ] E) (hC : ContDiffOn ℝ ∞ C O)
    (R : M → W →L[ℝ] Z) (hR : ContDiffOn ℝ ∞ (fun y : (Fin p → ℝ) × M => R y.2) O)
    (hCsurj : ∀ y ∈ O, Function.Surjective (C y))
    (hker : ∀ y ∈ O, finrank ℝ (C y).ker = n)
    (hrank : ∀ y ∈ O, a ≤ finrank ℝ (R y.2).range)
    (honto : ∀ y ∈ O, Function.Surjective ((fderiv ℝ C y).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)))
    (hcost : finrank ℝ M < n*a) :
    ∀ᵐ q : Fin p → ℝ, ∀ t, (q,t) ∈ O → (R t).domRestrict (C (q,t)).ker ≠ 0 := by
  have hz := zero_measured_pencil_projection_null O hO C hC R hR hCsurj hker hrank honto hcost
  have ha : ∀ᵐ q : Fin p → ℝ, ¬ ∃ t, (q,t) ∈ O ∧ (R t).domRestrict (C (q,t)).ker = 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using hz
  filter_upwards [ha] with q hq
  exact fun t ht hzero => hq ⟨t,ht,hzero⟩

end OriginalIncidence

section CountableElection

variable {I : Type*} [Countable I] {p n a : ℕ}
    (W E Z M : I → Type*)
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, FiniteDimensional ℝ (Z i)]
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)] [∀ i, FiniteDimensional ℝ (M i)]

/-- All local material and projective direction charts share the same
original parameter. A previously elected almost-everywhere property is
retained, so high-corank and zero-member exclusions can be combined. -/
theorem exists_common_parameter_without_zero_pencil
    (O : ∀ i, Set ((Fin p → ℝ) × M i)) (hO : ∀ i, IsOpen (O i))
    (C : ∀ i, ((Fin p → ℝ) × M i) → W i →L[ℝ] E i)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (O i))
    (R : ∀ i, M i → W i →L[ℝ] Z i)
    (hR : ∀ i, ContDiffOn ℝ ∞ (fun y : (Fin p → ℝ) × M i => R i y.2) (O i))
    (hCsurj : ∀ i y, y ∈ O i → Function.Surjective (C i y))
    (hker : ∀ i y, y ∈ O i → finrank ℝ (C i y).ker = n)
    (hrank : ∀ i y, y ∈ O i → a ≤ finrank ℝ (R i y.2).range)
    (honto : ∀ i y, y ∈ O i → Function.Surjective ((fderiv ℝ (C i) y).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (M i))))
    (hcost : ∀ i, finrank ℝ (M i) < n*a)
    (U : Set (Fin p → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (prior : (Fin p → ℝ) → Prop) (hprior : ∀ᵐ q : Fin p → ℝ, prior q) :
    ∃ q ∈ U, prior q ∧ ∀ i t, (q,t) ∈ O i → (R i t).domRestrict (C i (q,t)).ker ≠ 0 := by
  have heach (i : I) : ∀ᵐ q : Fin p → ℝ, ∀ t, (q,t) ∈ O i →
      (R i t).domRestrict (C i (q,t)).ker ≠ 0 :=
    ae_no_zero_measured_pencil (O i) (hO i) (C i) (hC i) (R i) (hR i)
      (hCsurj i) (hker i) (hrank i) (honto i) (hcost i)
  have hall : ∀ᵐ q : Fin p → ℝ, ∀ i t, (q,t) ∈ O i →
      (R i t).domRestrict (C i (q,t)).ker ≠ 0 := ae_all_iff.mpr heach
  obtain ⟨q,hq,hgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and hall))
  exact ⟨q,hq,hgood⟩

end CountableElection

/-- The zero-restriction condition is exactly the zero-member condition
for the original bilinear pencil, including its actual kernel subtype. -/
theorem original_pencilAt_zero_iff {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (u : X) :
    SignedPencilScratch.pencilAt W C u = 0 ↔
      (W.subtype.flip u).comp C.ker.subtype = 0 := by
  constructor
  · intro h
    ext q b
    exact DFunLike.congr_fun (DFunLike.congr_fun h b) q
  · intro h
    ext b q
    exact DFunLike.congr_fun (DFunLike.congr_fun h q) b

theorem original_pencilAt_injective {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hzero : ∀ u : X, u ≠ 0 → (W.subtype.flip u).comp C.ker.subtype ≠ 0) :
    Function.Injective (SignedPencilScratch.pencilAt W C) := by
  intro u v h
  by_contra hne
  apply hzero (u-v) (sub_ne_zero.mpr hne)
  apply (original_pencilAt_zero_iff W C (u-v)).mp
  ext b q
  have huv := DFunLike.congr_fun (DFunLike.congr_fun h b) q
  change (q.val.val : LinearMap.BilinForm ℝ X) (u-v) b = 0
  change (q.val.val : LinearMap.BilinForm ℝ X) u b =
    (q.val.val : LinearMap.BilinForm ℝ X) v b at huv
  rw [map_sub,LinearMap.sub_apply,huv,sub_self]

/-- The source marking bill is paid on the same absolute dimension tail. -/
theorem noZeroPencil_mark_budget {n J marks : ℕ} (hn : 0 < n)
    (hgap : J+3 < n) (hmark : marks ≤ 3*n) : marks < n*(n-J) := by
  have hJ : J ≤ n := by omega
  have hg : 3 < n-J := by omega
  nlinarith

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.rankKernelGraph_hasFDerivAt_self
#print axioms CriticalEmbedding.SignedPencils.P03.kernelRestrictionDifferential_rank_lower
#print axioms CriticalEmbedding.SignedPencils.P03.original_kernel_restriction_rank_lower
#print axioms CriticalEmbedding.SignedPencils.P03.zero_measured_pencil_projection_null
#print axioms CriticalEmbedding.SignedPencils.P03.ae_no_zero_measured_pencil
#print axioms CriticalEmbedding.SignedPencils.P03.exists_common_parameter_without_zero_pencil
#print axioms CriticalEmbedding.SignedPencils.P03.original_pencilAt_injective
