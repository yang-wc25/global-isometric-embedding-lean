import CriticalEmbedding.NewBatch05.NamedLineCancellation
import CriticalEmbedding.NewBatch05.ElectedLineCancellation
import CriticalEmbedding.NewBatch05.RieszRowSplitting
import CriticalEmbedding.NewBatch05.HeldRowPrefixes

/-! Independent kernel, row-coordinate and section consumers for one cancellation. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold unitInterval

namespace CriticalEmbedding.NewBatch05.ChecksCancellation

section Riesz

variable {G H B F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] {IB : ModelWithCorners ℝ G H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Each vector is reconstructed from its original row value and its
actual kernel remainder. The lift is perpendicular in the prescribed metric. -/
theorem riesz_split_recovers_coordinates (g : ContMDiffRiemannianMetric IB ∞ F V)
    (L : (x : B) → V x →L[ℝ] ℝ) (ho : ∀ x, Function.Surjective (L x))
    (x : B) (w : (L x).ker) (a : ℝ) (v : V x) :
    (rieszRowSplitting g L ho x).symm ((w : V x) + a • rieszRowLift g L x) = (w, a) ∧
      (∃ k : (L x).ker, (k : V x) = v - L x v • rieszRowLift g L x ∧
        rieszRowSplitting g L ho x (k, L x v) = v) ∧
      g.inner x (w : V x) (rieszRowLift g L x) = 0 := by
  let E := rieszRowSplitting g L ho x
  constructor
  · change E.symm _ = _
    rw [← rieszRowSplitting_apply g L ho x (w, a)]
    exact E.symm_apply_apply _
  constructor
  · obtain ⟨hk, ha⟩ := rieszRowSplitting_symm_apply g L ho x v
    refine ⟨(E.symm v).1, hk, ?_⟩
    rw [← ha]
    exact E.apply_symm_apply v
  · let u := (Phase1.bundleMetricFlat g x).symm (L x)
    have hu : g.inner x u (w : V x) = L x (w : V x) :=
      congrArg (fun A : StrongDual ℝ (V x) => A w)
        ((Phase1.bundleMetricFlat g x).apply_symm_apply (L x))
    change g.inner x (w : V x) ((L x u)⁻¹ • u) = 0
    rw [map_smul, g.symm x (w : V x) u, hu, (show L x w = 0 from w.property), smul_zero]

end Riesz

section Prefixes

variable {q j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The empty and full endpoints impose their advertised conditions on
every original vector, including a row table with no coordinates. -/
theorem original_rows_at_both_endpoints (H : V →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    (∀ v : V, v ∈ (heldPrefixRow H (Nat.zero_le q)).ker) ∧
      (∀ v : V, v ∈ (heldPrefixRow H (Nat.le_refl q)).ker ↔ H v = 0) ∧
      (q = 0 → H.ker = ⊤) := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · rw [heldPrefixRow_zero_ker]
    exact Submodule.mem_top
  · change heldPrefixRow H (Nat.le_refl q) v = 0 ↔ H v = 0
    rw [heldPrefixRow_full]
  · rintro rfl
    exact (heldPrefixRow_full_ker H).symm.trans (heldPrefixRow_zero_ker H)

/-- In the reverse direction, flattening a nested kernel yields exactly
the given ambient vector, so testing any further row gives the same value. -/
theorem inverse_prefix_keeps_all_row_values
    (H : V →L[ℝ] EuclideanSpace ℝ (Fin q)) (hj : j < q)
    (z : (heldPrefixRow H (Nat.succ_le_of_lt hj)).ker) :
    (((heldPrefixNestedIsometry H hj).symm z).val.val : V) = (z : V) ∧
      ∀ L : V →L[ℝ] ℝ, L ((heldPrefixNestedIsometry H hj).symm z).val.val = L (z : V) := by
  have h := congrArg (fun y : (heldPrefixRow H (Nat.succ_le_of_lt hj)).ker => (y : V))
    ((heldPrefixNestedIsometry H hj).apply_symm_apply z)
  rw [heldPrefixNestedIsometry_coe] at h
  exact ⟨h, fun L => congrArg L h⟩

end Prefixes

section Kernels

private abbrev actualKernel {B : Type*} {V : B → Type*}
    [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
    (L : (b : B) → V b →L[ℝ] ℝ) (b : B) : Type _ := (L b).ker

private abbrev sectionSpace {B : Type*} [TopologicalSpace B] (F : Type*) (U : B → Type*)
    [TopologicalSpace (TotalSpace F U)] :=
  {s : (b : B) → U b // Continuous (fun b => TotalSpace.mk' F b (s b))}

variable {G A F S T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] [T2Space A] [CompactSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ,G)] [IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ F E]
  {V W : A × I → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)]
  (L : (b : A × I) → V b →L[ℝ] ℝ) (R : (b : A × I) → W b →L[ℝ] ℝ)
  [TopologicalSpace (TotalSpace S (actualKernel L))] [FiberBundle S (actualKernel L)]
  [VectorBundle ℝ S (actualKernel L)]
  [TopologicalSpace (TotalSpace T (actualKernel R))] [FiberBundle T (actualKernel R)]
  [VectorBundle ℝ T (actualKernel R)]

local notation "P" => (Prod.fst : A × I → A) *ᵖ E
local notation "SL" => actualKernel L ×ᵇ Bundle.Trivial (A × I) ℝ
local notation "SR" => actualKernel R ×ᵇ Bundle.Trivial (A × I) ℝ

/-- The same cancellation transports continuous sections of two genuine row
kernels in opposite directions, with evaluation prescribed in each fiber. -/
theorem continuous_sections_of_two_kernels
    (J : (b : A × I) → (actualKernel L b × ℝ) ≃L[ℝ] E b.1)
    (K : (b : A × I) → (actualKernel R b × ℝ) ≃L[ℝ] E b.1)
    (hJ : Continuous (fun z : TotalSpace (S × ℝ) SL =>
      TotalSpace.mk' F (E := P) z.proj (J z.proj z.snd)))
    (hJi : Continuous (fun z : TotalSpace F P =>
      TotalSpace.mk' (S × ℝ) (E := SL) z.proj ((J z.proj).symm z.snd)))
    (hK : Continuous (fun z : TotalSpace (T × ℝ) SR =>
      TotalSpace.mk' F (E := P) z.proj (K z.proj z.snd)))
    (hKi : Continuous (fun z : TotalSpace F P =>
      TotalSpace.mk' (T × ℝ) (E := SR) z.proj ((K z.proj).symm z.snd)))
    (hdim : Module.finrank ℝ G + 1 < Module.finrank ℝ F) :
    ∃ (D : (b : A × I) → actualKernel L b ≃L[ℝ] actualKernel R b)
      (e : sectionSpace S (actualKernel L) ≃ sectionSpace T (actualKernel R)),
      (∀ s b, (e s).val b = D b (s.val b)) ∧
      ∀ t b, (e.symm t).val b = (D b).symm (t.val b) := by
  obtain ⟨D, hf, hi, _⟩ := exists_elected_line_cancellation (G := G) (F := F) J K
    hJ hJi hK hKi hdim
  let e : sectionSpace S (actualKernel L) ≃ sectionSpace T (actualKernel R) := {
    toFun := fun s => ⟨fun b => D b (s.val b), hf.comp s.property⟩
    invFun := fun t => ⟨fun b => (D b).symm (t.val b), hi.comp t.property⟩
    left_inv := fun s => Subtype.ext (funext fun b => (D b).symm_apply_apply (s.val b))
    right_inv := fun t => Subtype.ext (funext fun b => (D b).apply_symm_apply (t.val b)) }
  exact ⟨D, e, fun _ _ => rfl, fun _ _ => rfl⟩

end Kernels

#print axioms exists_named_line_cancellation
#print axioms exists_elected_line_cancellation
#print axioms rieszRow_pair_pos
#print axioms rieszRowLift
#print axioms rieszRowLift_read
#print axioms rieszRowSplitting
#print axioms rieszRowSplitting_apply
#print axioms rieszRowSplitting_symm_apply
#print axioms contMDiff_rieszRowLift
#print axioms contMDiff_rieszRowSplitting
#print axioms heldPrefixProjection
#print axioms heldPrefixProjection_apply
#print axioms heldPrefixExtension
#print axioms heldPrefixProjection_extension
#print axioms heldPrefixProjection_surjective
#print axioms heldPrefixProjection_comp
#print axioms heldPrefixRow
#print axioms heldNextRow
#print axioms heldPrefixRow_apply
#print axioms heldNextRow_apply
#print axioms heldPrefixRow_surjective
#print axioms mem_heldPrefixRow_ker_iff
#print axioms heldNextRow_on_prefix_surjective
#print axioms heldPrefixRow_succ_ker
#print axioms heldPrefixNestedIsometry
#print axioms heldPrefixNestedIsometry_coe
#print axioms heldPrefixRow_zero
#print axioms heldPrefixRow_zero_ker
#print axioms heldPrefixRow_full
#print axioms heldPrefixRow_full_ker
#print axioms contMDiff_heldPrefixRow
#print axioms contMDiff_heldNextRow
#print axioms riesz_split_recovers_coordinates
#print axioms original_rows_at_both_endpoints
#print axioms inverse_prefix_keeps_all_row_values
#print axioms continuous_sections_of_two_kernels

end CriticalEmbedding.NewBatch05.ChecksCancellation
