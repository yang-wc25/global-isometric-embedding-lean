import CriticalEmbedding.Stress.ReferenceRankSeed
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import GlobalEmbedding.Paper.AvoidanceManifoldLocalNull

/-! # Selection of one rank-three four-column field in the actual normal bundle

Use the constant ambient four-column operator as parameter. At each base point
mark two independent vectors in the four-dimensional input. The two projected
outputs have parameter rank twice the true normal dimension. The space of
marks has dimension `n + 8`, so all projected bad parameters form a null set. -/

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold MeasureTheory GlobalEmbedding.Paper Set
open scoped ContDiff

section Avoidance

variable {P G F Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace G Y]

omit [FiniteDimensional ℝ F] in
/-- Restrict the joint derivative to its parameter slice. The coordinate
identification of the parameter tangent space is a linear equivalence. -/
private theorem parameter_rank_le_joint_rank (L : Y → P →L[ℝ] F)
    (p : P) (y : Y) (hD : MDifferentiableAt (𝓘(ℝ, P).prod 𝓘(ℝ, G)) 𝓘(ℝ, F)
      (fun z : P × Y ↦ L z.2 z.1) (p, y)) :
    Module.finrank ℝ (L y).toLinearMap.range ≤ Module.finrank ℝ
      (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, G)) 𝓘(ℝ, F) (fun z : P × Y ↦ L z.2 z.1) (p,y)).toLinearMap.range := by
  let J := 𝓘(ℝ, P).prod 𝓘(ℝ, G)
  let D := fun z : P × Y ↦ L z.2 z.1
  let i := fun v : P ↦ (v,y)
  have hi : MDifferentiableAt 𝓘(ℝ, P) J i p := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hchain := mvfderiv_comp p (show MDifferentiableAt J 𝓘(ℝ, F) D (i p) from hD) hi
  rw [show D ∘ i = (L y : P → F) from rfl, mvfderiv_eq_fderiv, (L y).fderiv] at hchain
  have hle : (L y).toLinearMap.range ≤ (mvfderiv J D (p,y)).toLinearMap.range := by
    rintro _ ⟨v, rfl⟩
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) p
    refine ⟨mfderiv 𝓘(ℝ, P) J i p (e.symm v), ?_⟩
    change mvfderiv J D (i p) (mfderiv 𝓘(ℝ,P) J i p (e.symm v)) = L y v
    have hv := DFunLike.congr_fun hchain (e.symm v)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, e] using hv.symm
  have hr : Module.finrank ℝ (mvfderiv J D (p,y)).toLinearMap.range =
      Module.finrank ℝ (mfderiv J 𝓘(ℝ, F) D (p,y)).toLinearMap.range := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (D (p,y))
    change Module.finrank ℝ (e.toLinearEquiv.toLinearMap.comp
      (mfderiv J 𝓘(ℝ, F) D (p,y)).toLinearMap).range = _
    rw [LinearMap.range_comp]
    exact e.toLinearEquiv.finrank_map_eq _
  exact (Submodule.finrank_mono hle).trans_eq hr

/-- A finite-dimensional linear family avoids zero at all specified marks
when its actual parameter rank exceeds the mark dimension. -/
theorem exists_parameter_avoiding_linear_marked_family [IsManifold 𝓘(ℝ,G) ∞ Y]
    [SecondCountableTopology Y] (L : Y → P →L[ℝ] F) (B : Set Y)
    (hD : ContMDiff (𝓘(ℝ,P).prod 𝓘(ℝ,G)) 𝓘(ℝ,F) ∞ (fun z : P × Y ↦ L z.2 z.1))
    (hr : ∀ y ∈ B, Module.finrank ℝ G < Module.finrank ℝ (L y).toLinearMap.range) :
    ∃ a : P, ∀ y ∈ B, L y a ≠ 0 := by
  classical
  let D := fun z : P × Y ↦ L z.2 z.1
  let R := {z : P × Y | z.2 ∈ B ∧ D z = 0}
  let c : P ≃L[ℝ] (Fin (Module.finrank ℝ P) → ℝ) :=
    (Module.finBasis ℝ P).equivFun.toContinuousLinearEquiv
  let α := fun z : P × Y ↦ c z.1
  let : ChartedSpace (P × G) (P × Y) := prodChartedSpace P P G Y
  let : IsManifold 𝓘(ℝ, P × G) ∞ (P × Y) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ,P)) (I' := 𝓘(ℝ,G)) (n := ∞) P Y
  have hd : ContMDiff 𝓘(ℝ,P×G) 𝓘(ℝ,F) ∞ D := by
    simpa only [modelWithCornersSelf_prod] using hD
  have hα : ContMDiff 𝓘(ℝ,P×G) 𝓘(ℝ, Fin (Module.finrank ℝ P) → ℝ) ∞ α := by
    rw [modelWithCornersSelf_prod]
    exact c.toContinuousLinearMap.contMDiff.comp contMDiff_fst
  have hn : volume (α '' R) = 0 := by
    apply avoidance_image_null_of_locally_null
    intro z hz
    have h := (hr z.2 hz.1).trans_le
      (parameter_rank_le_joint_rank L z.1 z.2 ((hD (z.1,z.2)).mdifferentiableAt (by simp)))
    have hk : Module.finrank ℝ (P×G) < Module.finrank ℝ P +
        Module.finrank ℝ (mfderiv 𝓘(ℝ,P×G) 𝓘(ℝ,F) D z).toLinearMap.range := by
      rw [Module.finrank_prod, modelWithCornersSelf_prod]
      exact Nat.add_lt_add_left h _
    obtain ⟨W,hW,hw,_,hnull⟩ := avoidance_manifold_local_projection_null isOpen_univ
      hd.contMDiffOn hα.contMDiffOn (Set.mem_univ z) hz.2 hk
    refine ⟨W,hW,hw,measure_mono_null ?_ hnull⟩
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w,⟨hw.2, hw.1.2⟩,rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∉ α '' R := by
    by_contra! h
    rw [Set.eq_univ_of_forall h] at hn
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty hn
  refine ⟨c.symm q, fun y hy hzero ↦ ?_⟩
  exact hq ⟨(c.symm q,y), ⟨hy,hzero⟩, c.apply_symm_apply q⟩

end Avoidance

private abbrev AAmbient (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ACols (n : ℕ) := AAmbient 4 →L[ℝ] AAmbient n
private abbrev AMarks := Fin 2 → AAmbient 4

/-- One ambient parameter whose projected four columns have rank at least
three in every true horizontal normal fiber of the chosen immersion. -/
theorem exists_reference_rank_three_parameter {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,E) M] [SecondCountableTopology M]
    {n : ℕ} (hn : 11 ≤ n) (hdim : Module.finrank ℝ E = n)
    (f : M → AAmbient (2*n-1)) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,AAmbient (2*n-1)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ, AAmbient (2*n-1)) f x)) :
    ∃ a : ACols (2*n-1), ∀ x, 3 ≤ Module.finrank ℝ
      (referenceNormalFourColumns (I := 𝓘(ℝ,E)) f x a).toLinearMap.range := by
  let J := 𝓘(ℝ,E).prod 𝓘(ℝ, AMarks)
  let Q := ACols (2*n-1)
  let L := fun z : M × AMarks ↦ referenceMarkedPair (I := 𝓘(ℝ,E)) f z.1 z.2
  let B := {z : M × AMarks | LinearIndependent ℝ z.2}
  let : ChartedSpace (E × AMarks) (M × AMarks) := prodChartedSpace E M AMarks AMarks
  let : IsManifold 𝓘(ℝ,E×AMarks) ∞ (M×AMarks) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,AMarks)) (n := ∞) M AMarks
  have hs : ContMDiff (𝓘(ℝ,Q).prod 𝓘(ℝ,E×AMarks))
      𝓘(ℝ,AAmbient (2*n-1) × AAmbient (2*n-1)) ∞
      (fun z : Q × (M × AMarks) ↦ L z.2 z.1) := by
    rw [modelWithCornersSelf_prod (E := E) (F := AMarks)]
    let JZ := 𝓘(ℝ,Q).prod J
    have hx : ContMDiff JZ J ∞ (Prod.snd : Q × (M×AMarks) → M×AMarks) := contMDiff_snd
    have hbase : ContMDiff JZ 𝓘(ℝ,E) ∞ (fun z : Q × (M×AMarks) ↦ z.2.1) :=
      contMDiff_fst.comp hx
    have hm : ContMDiff JZ 𝓘(ℝ,AMarks) ∞ (fun z : Q × (M×AMarks) ↦ z.2.2) :=
      contMDiff_snd.comp hx
    have hq := referenceNormalFourColumns_pullback f hf hinj (fun z ↦ z.2.1) hbase
      (Prod.fst : Q × (M×AMarks) → Q) contMDiff_fst
    have hv (i : Fin 2) : ContMDiff JZ 𝓘(ℝ,AAmbient 4) ∞
        (fun z : Q × (M×AMarks) ↦ z.2.2 i) :=
      (ContinuousLinearMap.proj i : AMarks →L[ℝ] AAmbient 4).contMDiff.comp hm
    exact (hq.clm_apply (hv 0)).prodMk_space (hq.clm_apply (hv 1))
  have hr (z : M × AMarks) (hz : z ∈ B) :
      Module.finrank ℝ (E×AMarks) < Module.finrank ℝ (L z).toLinearMap.range := by
    have hd : Module.finrank ℝ AMarks = 8 := by
      simp [AMarks, AAmbient, Module.finrank_pi_fintype]
    rw [Module.finrank_prod, hdim, hd, show L z = referenceMarkedPair (I := 𝓘(ℝ,E)) f z.1 z.2 from rfl,
      referenceMarkedPair_finrank f z.1 z.2 hz (hinj z.1), hdim]
    omega
  obtain ⟨a, ha⟩ := exists_parameter_avoiding_linear_marked_family L B hs hr
  refine ⟨a, fun x ↦ fourColumn_rank_three_of_no_kernel_pair _ ?_⟩
  intro r hr hz
  apply ha (x,r) hr
  exact Prod.ext hz.1 hz.2

/-- The closed-manifold input already implies the second countability needed by
avoidance, including for the empty base. -/
theorem exists_reference_rank_three_parameter_closed {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M]
    {n : ℕ} (hn : 11 ≤ n) (hdim : Module.finrank ℝ E = n)
    (f : M → AAmbient (2*n-1)) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,AAmbient (2*n-1)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ, AAmbient (2*n-1)) f x)) :
    ∃ a : ACols (2*n-1), ∀ x, 3 ≤ Module.finrank ℝ
      (referenceNormalFourColumns (I := 𝓘(ℝ,E)) f x a).toLinearMap.range := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  exact exists_reference_rank_three_parameter hn hdim f hf hinj

#print axioms exists_reference_rank_three_parameter_closed
#print axioms exists_parameter_avoiding_linear_marked_family
#print axioms exists_reference_rank_three_parameter

end CriticalEmbedding.Stress
