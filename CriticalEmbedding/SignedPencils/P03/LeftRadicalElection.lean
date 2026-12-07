import CriticalEmbedding.SignedPencils.P03.SignedSheetAvoidance
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull

/-!
# Exclude the actual radicals of the earlier left stresses

The equation Q(u)=0 is considered on the product of the earlier stress
span with the material space. Its derivative contains the full image of
Q in the material direction. Consequently the previously proved stress
rank bound makes its image under the signed-sheet readout null. This
proof uses the actual equation and derivative, without assuming that the
union of radicals has a dimension bound or a preselected stratification.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology MeasureTheory
open GlobalEmbedding.Paper
open scoped ContDiff

variable {S X : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Use all affine stress and material coordinates. The two harmless
radial dimensions are kept in this version of the strict numerical cost. -/
theorem earlier_left_radicals_readout_null
    (Q : S →L[ℝ] X →L[ℝ] StrongDual ℝ X) (H : Submodule ℝ S)
    {R d : ℕ} (hrank : ∀ q : H, q ≠ 0 → R ≤ finrank ℝ (Q (q : S)).range)
    (hdim : finrank ℝ H + finrank ℝ X < d + R)
    (read : X →L[ℝ] (Fin d → ℝ)) (offset : Fin d → ℝ) :
    volume ((fun p : H × X => read p.2 + offset) ''
      {p : H × X | p.1 ≠ 0 ∧ Q (p.1 : S) p.2 = 0}) = 0 := by
  let f := fun p : H × X => Q (p.1 : S) p.2
  let α := fun p : H × X => read p.2 + offset
  let bad := {p : H × X | p.1 ≠ 0 ∧ f p = 0}
  have hf : ContDiff ℝ ∞ f :=
    (Q.contDiff.comp (H.subtypeL.contDiff.comp contDiff_fst)).clm_apply contDiff_snd
  have hα : ContDiff ℝ ∞ α := (read.contDiff.comp contDiff_snd).add contDiff_const
  apply avoidance_image_null_of_locally_null volume bad α
  intro p hp
  let inc : X →L[ℝ] H × X := ContinuousLinearMap.inr ℝ H X
  have hcomp : (fderiv ℝ f p).comp inc = Q (p.1 : S) := by
    have hemb : HasFDerivAt (fun v : X => (p.1,v)) inc p.2 :=
      (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hd := (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp p.2 hemb
    change HasFDerivAt (fun v : X => Q (p.1 : S) v) ((fderiv ℝ f p).comp inc) p.2 at hd
    exact hd.unique (Q (p.1 : S)).hasFDerivAt
  have hsub : (Q (p.1 : S)).range ≤ (fderiv ℝ f p).range := by
    rintro y ⟨v,rfl⟩
    exact ⟨inc v,DFunLike.congr_fun hcomp v⟩
  have hder : R ≤ finrank ℝ (fderiv ℝ f p).range :=
    (hrank p.1 hp.1).trans (Submodule.finrank_mono hsub)
  have hcost : finrank ℝ (H × X) < d + finrank ℝ (fderiv ℝ f p).range := by
    rw [Module.finrank_prod]
    omega
  obtain ⟨V,hV,hpV,_,hnull⟩ := avoidance_euclidean_local_projection_null
    isOpen_univ hf.contDiffOn hα.contDiffOn (mem_univ p) hp.2 hcost
  refine ⟨V,hV,hpV,measure_mono_null ?_ hnull⟩
  rintro y ⟨z,⟨hz,hzV⟩,rfl⟩
  exact ⟨z,⟨hzV,hz.2⟩,rfl⟩

/-- One point on the same signed sheet simultaneously avoids all earlier
left stresses and every lower-dimensional bad chart for weak readings or
discrete rank failures. -/
theorem sheet_elects_new_left_and_avoids_images
    {ι : Type*} [Countable ι] {d R : ℕ}
    (Q : S →L[ℝ] X →L[ℝ] StrongDual ℝ X) (H : Submodule ℝ S)
    (hrank : ∀ q : H, q ≠ 0 → R ≤ finrank ℝ (Q (q : S)).range)
    (hleft : finrank ℝ H + finrank ℝ X < d + R)
    (φ : (Fin d → ℝ) → X) (read : X →L[ℝ] (Fin d → ℝ)) (offset : Fin d → ℝ)
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hread : ∀ y ∈ U, read (φ y) + offset = y)
    (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (bad : ∀ i, (Fin (m i) → ℝ) → X)
    (hbad : ∀ i, DifferentiableOn ℝ (bad i) (Z i)) (hdim : ∀ i, m i < d) :
    ∃ y ∈ U, (∀ q : H, Q (q : S) (φ y) = 0 → q = 0) ∧
      ∀ i, φ y ∉ bad i '' Z i := by
  let left := (fun p : H × X => read p.2 + offset) ''
    {p : H × X | p.1 ≠ 0 ∧ Q (p.1 : S) p.2 = 0}
  let projected (i : ι) := fun z => read (bad i z) + offset
  let avoid : Option ι → Set (Fin d → ℝ)
    | none => left
    | some i => projected i '' Z i
  have hnull (i : Option ι) : volume (avoid i) = 0 := by
    cases i with
    | none => exact earlier_left_radicals_readout_null Q H hrank hleft read offset
    | some i =>
      apply avoidance_differentiable_image_null (by simpa using hdim i)
      exact (read.differentiable.comp_differentiableOn (hbad i)).add_const offset
  obtain ⟨y,hy,havoid⟩ := Coefficients.Continuation.existsAvoidingCountableNull
    U (hU.measure_pos volume hne) avoid hnull
  refine ⟨y,hy,?_,?_⟩
  · intro q hq
    by_contra hne
    apply havoid none
    exact ⟨(q,φ y),⟨hne,hq⟩,hread y hy⟩
  · intro i hmem
    obtain ⟨z,hz,he⟩ := hmem
    apply havoid (some i)
    exact ⟨z,hz,by change read (bad i z) + offset = y; rw [he]; exact hread y hy⟩

/-- Vanishing against a covector defines the actual new left kernel.
The preceding point election gives its disjointness from the earlier span. -/
theorem disjoint_left_kernel_of_no_earlier_radical
    (Q : S →L[ℝ] X →L[ℝ] StrongDual ℝ X) (H : Submodule ℝ S) (u : X)
    (h : ∀ q : H, Q (q : S) u = 0 → q = 0) :
    Disjoint H (((ContinuousLinearMap.apply ℝ (StrongDual ℝ X) u).comp Q).ker) := by
  rw [Submodule.disjoint_def]
  intro q hq hker
  have hz := h ⟨q,hq⟩ hker
  exact congrArg Subtype.val hz

end CriticalEmbedding.SignedPencils.P03
