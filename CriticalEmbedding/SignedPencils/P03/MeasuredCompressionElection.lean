import CriticalEmbedding.SignedPencils.P03.MeasuredPencilInjectivity
import CriticalEmbedding.Stress.ReferenceNormalSprayCurrentKernelGraph
import Mathlib.Analysis.Real.Sqrt

/-! # The original two-reading parameter pays both pencil exclusions

At a mark, the actual held rows detect the original stress space. Their
tensor sum takes the first readings to the original compression while
retaining all second readings. Its derivative is onto, with no new
coefficient parameter. This supplies the two rank-incidence elections
on a common open domain of the same material family.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology MeasureTheory CriticalEmbedding.Stress GlobalEmbedding.Paper
open scoped ContDiff BigOperators

section TensorReading

variable {ι P W E : Type*} [Fintype ι]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def measuredTableReading (i : ι) (j : Fin 2) : (ι → Fin 2 → E) →L[ℝ] E :=
  (ContinuousLinearMap.proj j : (Fin 2 → E) →L[ℝ] E).comp
    (ContinuousLinearMap.proj i : (ι → Fin 2 → E) →L[ℝ] (Fin 2 → E))

def measuredFirstRows (row : ι → W →L[ℝ] ℝ) :
    (ι → Fin 2 → E) →L[ℝ] (W →L[ℝ] E) :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ W E (row i)).comp (measuredTableReading i 0)

def measuredSecondRows : (ι → Fin 2 → E) →L[ℝ] (ι → E) :=
  ContinuousLinearMap.pi fun i => measuredTableReading i 1

def measuredCompressionAndVelocity (row : ι → W →L[ℝ] ℝ) :
    (ι → Fin 2 → E) →L[ℝ] ((W →L[ℝ] E) × (ι → E)) :=
  (measuredFirstRows row).prod measuredSecondRows

@[simp] theorem measuredFirstRows_apply (row : ι → W →L[ℝ] ℝ) (v : ι → Fin 2 → E) :
    measuredFirstRows row v = ∑ i, (row i).smulRight (v i 0) := by
  simp only [measuredFirstRows,ContinuousLinearMap.sum_apply]
  rfl

/-- The values and all velocities are prescribed by one table. The
tensor representation uses the original detecting held rows. -/
theorem measuredCompressionAndVelocity_surjective (row : ι → W →L[ℝ] ℝ)
    (hdetect : ∀ w : W, (∀ i, row i w = 0) → w = 0) :
    Function.Surjective (measuredCompressionAndVelocity (E := E) row) := by
  classical
  rintro ⟨A,v⟩
  let b := Module.finBasis ℝ W
  have coordinates (k : Fin (finrank ℝ W)) :
      ∃ s : ι → ℝ,∀ w : W,∑ i,row i w * s i = b.repr w k := by
    exact exists_tensor_sum_of_detects (fun i => (row i).toLinearMap) hdetect (b.coord k)
  choose s hs using coordinates
  let a (i : ι) := ∑ k,s k i • A (b k)
  have reconstruct (w : W) : ∑ i,row i w • a i = A w := calc
    _ = ∑ k,(∑ i,row i w * s k i) • A (b k) := by
      simp only [a,Finset.smul_sum,smul_smul,Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = ∑ k,b.repr w k • A (b k) := by simp only [hs]
    _ = A w := by simpa only [map_sum,map_smul] using congrArg A (b.sum_repr w)
  let table (i : ι) : Fin 2 → E := ![a i,v i]
  refine ⟨table,Prod.ext ?_ rfl⟩
  change measuredFirstRows row table = A
  rw [measuredFirstRows_apply]
  ext w
  simpa only [table,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,Matrix.cons_val_zero]
    using reconstruct w

theorem measuredFirstRows_surjective (row : ι → W →L[ℝ] ℝ)
    (hdetect : ∀ w : W, (∀ i, row i w = 0) → w = 0) :
    Function.Surjective (measuredFirstRows (E := E) row) := by
  intro A
  obtain ⟨v,hv⟩ := measuredCompressionAndVelocity_surjective row hdetect (A,0)
  exact ⟨v,congrArg Prod.fst hv⟩

/-- Postcomposition of the actual two-reading derivative also retains
the full velocity table; no separate perturbation is introduced. -/
theorem measuredCompressionAndVelocity_hasSurjectiveFDerivAt
    (row : ι → W →L[ℝ] ℝ) (hdetect : ∀ w : W, (∀ i, row i w = 0) → w = 0)
    (G : P → ι → Fin 2 → E) (q : P) (hG : DifferentiableAt ℝ G q)
    (honto : Function.Surjective (fderiv ℝ G q)) :
    let F := fun p => (∑ i, (row i).smulRight (G p i 0),fun i => G p i 1)
    HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  intro F
  let T := measuredCompressionAndVelocity (E := E) row
  have he : F = T ∘ G := by
    funext p
    apply Prod.ext
    · exact (measuredFirstRows_apply row (G p)).symm
    · rfl
  have hd : HasFDerivAt F (T.comp (fderiv ℝ G q)) q := by
    rw [he]
    exact T.hasFDerivAt.comp q hG.hasFDerivAt
  rw [hd.fderiv]
  exact ⟨hd,(measuredCompressionAndVelocity_surjective row hdetect).comp honto⟩

end TensorReading

section MaterialFamily

variable {ι M W E : Type*} [Fintype ι]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def movingMeasuredCompression {p : ℕ} (row : M → ι → W →L[ℝ] ℝ)
    (G : ((Fin p → ℝ) × M) → ι → Fin 2 → E) (x : (Fin p → ℝ) × M) : W →L[ℝ] E :=
  ∑ i, (row x.2 i).smulRight (G x i 0)

theorem movingMeasuredCompression_smooth {p : ℕ}
    (O : Set ((Fin p → ℝ) × M))
    (row : M → ι → W →L[ℝ] ℝ)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => row x.2 i) O)
    (G : ((Fin p → ℝ) × M) → ι → Fin 2 → E) (hG : ContDiffOn ℝ ∞ G O) :
    ContDiffOn ℝ ∞ (movingMeasuredCompression row G) O := by
  apply ContDiffOn.sum
  intro i _
  have hread : ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => G x i 0) O :=
    (measuredTableReading (E := E) i 0).contDiff.comp_contDiffOn hG
  exact ((ContinuousLinearMap.smulRightL ℝ W E).contDiff.comp_contDiffOn (hrow i)).clm_apply hread

/-- The slow held rows have zero parameter derivative. On the same
parameter slice, the compression derivative is the tensor reading of
the actual first-reading derivative, and is onto. -/
theorem movingMeasuredCompression_parameter_surjective {p : ℕ}
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (row : M → ι → W →L[ℝ] ℝ)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => row x.2 i) O)
    (G : ((Fin p → ℝ) × M) → ι → Fin 2 → E) (hG : ContDiffOn ℝ ∞ G O)
    (x : (Fin p → ℝ) × M) (hx : x ∈ O)
    (hdetect : ∀ w : W, (∀ i, row x.2 i w = 0) → w = 0)
    (honto : Function.Surjective (fderiv ℝ (fun q : Fin p → ℝ => G (q,x.2)) x.1)) :
    Function.Surjective ((fderiv ℝ (movingMeasuredCompression row G) x).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)) := by
  let P := Fin p → ℝ
  let C := movingMeasuredCompression row G
  let g : P → ι → Fin 2 → E := fun q => G (q,x.2)
  let T := measuredFirstRows (E := E) (row x.2)
  have hi : HasFDerivAt (fun q : P => (q,x.2)) (ContinuousLinearMap.inl ℝ P M) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have hgs : DifferentiableAt ℝ g x.1 :=
    (((hG.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x.1 hi).differentiableAt
  have hCs := movingMeasuredCompression_smooth O row hrow G hG
  have hparam := ((hCs.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x.1 hi
  have he : (fun q : P => C (q,x.2)) = T ∘ g := by
    funext q
    exact (measuredFirstRows_apply (row x.2) (G (q,x.2))).symm
  have hactual : HasFDerivAt (fun q : P => C (q,x.2)) (T.comp (fderiv ℝ g x.1)) x.1 := by
    rw [he]
    exact T.hasFDerivAt.comp x.1 hgs.hasFDerivAt
  have hd : (fderiv ℝ C x).comp (ContinuousLinearMap.inl ℝ P M) = T.comp (fderiv ℝ g x.1) :=
    hparam.unique hactual
  rw [hd]
  exact (measuredFirstRows_surjective (row x.2) hdetect).comp honto

end MaterialFamily

section CommonPencilElection

variable {ι M W E Z : Type*} [Fintype ι]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- On one material-direction chart, almost every original parameter
has no zero pencil member anywhere and bounded corank at every onto
evaluation. Both conclusions use the original held-row compression. -/
theorem ae_actual_compression_pencil_bounds {p n a r : ℕ}
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (row : M → ι → W →L[ℝ] ℝ)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => row x.2 i) O)
    (G : ((Fin p → ℝ) × M) → ι → Fin 2 → E) (hG : ContDiffOn ℝ ∞ G O)
    (hdetect : ∀ x ∈ O, ∀ w : W, (∀ i, row x.2 i w = 0) → w = 0)
    (honto : ∀ x ∈ O, Function.Surjective (fderiv ℝ (fun q : Fin p → ℝ => G (q,x.2)) x.1))
    (R : M → W →L[ℝ] Z) (hR : ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => R x.2) O)
    (hsquare : finrank ℝ W = finrank ℝ E+finrank ℝ Z)
    (hCsurj : ∀ x ∈ O, Function.Surjective (movingMeasuredCompression row G x))
    (hker : ∀ x ∈ O, finrank ℝ (movingMeasuredCompression row G x).ker = n)
    (hrank : ∀ x ∈ O, a ≤ finrank ℝ (R x.2).range)
    (hnozeroCost : finrank ℝ M < n*a) (hhighCost : finrank ℝ M < r*r) :
    ∀ᵐ q : Fin p → ℝ, ∀ t : M, (q,t) ∈ O →
      (R t).domRestrict (movingMeasuredCompression row G (q,t)).ker ≠ 0 ∧
      (Function.Surjective (R t) →
        finrank ℝ ((R t).domRestrict (movingMeasuredCompression row G (q,t)).ker).ker < r) := by
  let C := movingMeasuredCompression row G
  have hC := movingMeasuredCompression_smooth O row hrow G hG
  have hpartial (x) (hx : x ∈ O) : Function.Surjective ((fderiv ℝ C x).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) M)) :=
    movingMeasuredCompression_parameter_surjective O hO row hrow G hG x hx (hdetect x hx) (honto x hx)
  have hz := ae_no_zero_measured_pencil O hO C hC R hR hCsurj hker hrank hpartial hnozeroCost
  let U := O ∩ {x | Function.Surjective (R x.2)}
  have hU : IsOpen U := hR.continuousOn.isOpen_inter_preimage hO isOpen_surjective_finite_target
  have hn := measuredKernel_highCorank_projection_null U hU C (hC.mono (fun _ hx => hx.1))
    R (hR.mono (fun _ hx => hx.1)) hsquare (fun _ hx => hx.2) (fun x hx => hpartial x hx.1)
    r hhighCost
  have ha : ∀ᵐ q : Fin p → ℝ, ¬ ∃ t : M, (q,t) ∈ U ∧
      r ≤ finrank ℝ ((R t).domRestrict (C (q,t)).ker).ker := by
    apply ae_iff.mpr
    simpa only [not_not] using hn
  filter_upwards [hz,ha] with q hq hgood
  intro t ht
  refine ⟨hq t ht,?_⟩
  intro hontoR
  exact Nat.lt_of_not_ge (fun h => hgood ⟨t,⟨ht,hontoR⟩,h⟩)

/-- The election can preserve every prior full-measure raw-parameter
condition in an arbitrary nonempty open neighborhood. -/
theorem exists_actual_compression_pencil_bounds {p n a r : ℕ}
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (row : M → ι → W →L[ℝ] ℝ)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => row x.2 i) O)
    (G : ((Fin p → ℝ) × M) → ι → Fin 2 → E) (hG : ContDiffOn ℝ ∞ G O)
    (hdetect : ∀ x ∈ O, ∀ w : W, (∀ i, row x.2 i w = 0) → w = 0)
    (honto : ∀ x ∈ O, Function.Surjective (fderiv ℝ (fun q : Fin p → ℝ => G (q,x.2)) x.1))
    (R : M → W →L[ℝ] Z) (hR : ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => R x.2) O)
    (hsquare : finrank ℝ W = finrank ℝ E+finrank ℝ Z)
    (hCsurj : ∀ x ∈ O, Function.Surjective (movingMeasuredCompression row G x))
    (hker : ∀ x ∈ O, finrank ℝ (movingMeasuredCompression row G x).ker = n)
    (hrank : ∀ x ∈ O, a ≤ finrank ℝ (R x.2).range)
    (hnozeroCost : finrank ℝ M < n*a) (hhighCost : finrank ℝ M < r*r)
    (U : Set (Fin p → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (prior : (Fin p → ℝ) → Prop) (hprior : ∀ᵐ q : Fin p → ℝ, prior q) :
    ∃ q ∈ U, prior q ∧ ∀ t : M, (q,t) ∈ O →
      (R t).domRestrict (movingMeasuredCompression row G (q,t)).ker ≠ 0 ∧
      (Function.Surjective (R t) →
        finrank ℝ ((R t).domRestrict (movingMeasuredCompression row G (q,t)).ker).ker < r) := by
  have ha := ae_actual_compression_pencil_bounds O hO row hrow G hG hdetect honto R hR hsquare
    hCsurj hker hrank hnozeroCost hhighCost
  obtain ⟨q,hq,hgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and ha))
  exact ⟨q,hq,hgood⟩

end CommonPencilElection

section OriginalMaterialMarks

variable {I ι Material : Type*} [Countable I] [Fintype ι] {p n a r : ℕ}
    (W E Z M : I → Type*)
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)] [∀ i, FiniteDimensional ℝ (Z i)]
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)] [∀ i, FiniteDimensional ℝ (M i)]

/-- Different material charts may use unrelated stress spaces and
normal coordinates. Their actual detecting rows and two-reading maps
still share one raw parameter and one full-measure election. -/
theorem ae_all_material_compression_pencil_bounds
    (O : ∀ i, Set ((Fin p → ℝ) × M i)) (hO : ∀ i, IsOpen (O i))
    (row : ∀ i, M i → ι → W i →L[ℝ] ℝ)
    (hrow : ∀ i j, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M i => row i x.2 j) (O i))
    (G : ∀ i, ((Fin p → ℝ) × M i) → ι → Fin 2 → E i)
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (O i))
    (hdetect : ∀ i x, x ∈ O i → ∀ w : W i, (∀ j, row i x.2 j w = 0) → w = 0)
    (honto : ∀ i x, x ∈ O i →
      Function.Surjective (fderiv ℝ (fun q : Fin p → ℝ => G i (q,x.2)) x.1))
    (R : ∀ i, M i → W i →L[ℝ] Z i)
    (hR : ∀ i, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M i => R i x.2) (O i))
    (hsquare : ∀ i, finrank ℝ (W i) = finrank ℝ (E i)+finrank ℝ (Z i))
    (hCsurj : ∀ i x, x ∈ O i → Function.Surjective (movingMeasuredCompression (row i) (G i) x))
    (hker : ∀ i x, x ∈ O i → finrank ℝ (movingMeasuredCompression (row i) (G i) x).ker = n)
    (hrank : ∀ i x, x ∈ O i → a ≤ finrank ℝ (R i x.2).range)
    (hnozeroCost : ∀ i, finrank ℝ (M i) < n*a) (hhighCost : ∀ i, finrank ℝ (M i) < r*r) :
    ∀ᵐ q : Fin p → ℝ, ∀ i (t : M i), (q,t) ∈ O i →
      (R i t).domRestrict (movingMeasuredCompression (row i) (G i) (q,t)).ker ≠ 0 ∧
      (Function.Surjective (R i t) →
        finrank ℝ ((R i t).domRestrict (movingMeasuredCompression (row i) (G i) (q,t)).ker).ker < r) := by
  apply ae_all_iff.mpr
  intro i
  exact ae_actual_compression_pencil_bounds (O i) (hO i) (row i) (hrow i) (G i) (hG i)
    (hdetect i) (honto i) (R i) (hR i) (hsquare i) (hCsurj i) (hker i) (hrank i)
    (hnozeroCost i) (hhighCost i)

/-- The last step returns to the original material marking space.
Only identities of the actual local kernels and their rank are used;
there is no global trivialization, connectedness, or nonemptiness
requirement on the material space. -/
theorem exists_original_material_pencil_bounds
    (marks : Set Material) (chart : ∀ i, M i → Material)
    (zeroMember : (Fin p → ℝ) → Material → Prop)
    (nullity : (Fin p → ℝ) → Material → ℕ) (evaluationOnto : Material → Prop)
    (O : ∀ i, Set ((Fin p → ℝ) × M i)) (hO : ∀ i, IsOpen (O i))
    (row : ∀ i, M i → ι → W i →L[ℝ] ℝ)
    (hrow : ∀ i j, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M i => row i x.2 j) (O i))
    (G : ∀ i, ((Fin p → ℝ) × M i) → ι → Fin 2 → E i)
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (O i))
    (hdetect : ∀ i x, x ∈ O i → ∀ w : W i, (∀ j, row i x.2 j w = 0) → w = 0)
    (honto : ∀ i x, x ∈ O i →
      Function.Surjective (fderiv ℝ (fun q : Fin p → ℝ => G i (q,x.2)) x.1))
    (R : ∀ i, M i → W i →L[ℝ] Z i)
    (hR : ∀ i, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M i => R i x.2) (O i))
    (hsquare : ∀ i, finrank ℝ (W i) = finrank ℝ (E i)+finrank ℝ (Z i))
    (hCsurj : ∀ i x, x ∈ O i → Function.Surjective (movingMeasuredCompression (row i) (G i) x))
    (hker : ∀ i x, x ∈ O i → finrank ℝ (movingMeasuredCompression (row i) (G i) x).ker = n)
    (hrank : ∀ i x, x ∈ O i → a ≤ finrank ℝ (R i x.2).range)
    (hnozeroCost : ∀ i, finrank ℝ (M i) < n*a) (hhighCost : ∀ i, finrank ℝ (M i) < r*r)
    (U : Set (Fin p → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ q ∈ U, ∀ z ∈ marks, ∃ i t, (q,t) ∈ O i ∧ chart i t = z)
    (hzeroActual : ∀ i q t, (q,t) ∈ O i →
      (zeroMember q (chart i t) ↔
        (R i t).domRestrict (movingMeasuredCompression (row i) (G i) (q,t)).ker = 0))
    (hnullityActual : ∀ i q t, (q,t) ∈ O i →
      nullity q (chart i t) =
        finrank ℝ ((R i t).domRestrict (movingMeasuredCompression (row i) (G i) (q,t)).ker).ker)
    (hontoActual : ∀ i t, evaluationOnto (chart i t) ↔ Function.Surjective (R i t))
    (prior : (Fin p → ℝ) → Prop) (hprior : ∀ᵐ q : Fin p → ℝ, prior q) :
    ∃ q ∈ U, prior q ∧ ∀ z ∈ marks,
      ¬ zeroMember q z ∧ (evaluationOnto z → nullity q z < r) := by
  have hall := ae_all_material_compression_pencil_bounds W E Z M O hO row hrow G hG hdetect honto
    R hR hsquare hCsurj hker hrank hnozeroCost hhighCost
  obtain ⟨q,hq,hgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and hall))
  refine ⟨q,hq,hgood.1,?_⟩
  intro z hz
  obtain ⟨i,t,ht,rfl⟩ := hcover q hq z hz
  have hlocal := hgood.2 i t ht
  refine ⟨fun h => hlocal.1 ((hzeroActual i q t ht).mp h),?_⟩
  intro heval
  rw [hnullityActual i q t ht]
  exact hlocal.2 ((hontoActual i t).mp heval)

end OriginalMaterialMarks

section ActualHeldDimensions

variable {W E Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The square residual kernel is derived from the actual held dimensions
and the onto compression. It is not an additional pencil hypothesis. -/
theorem actual_held_kernel_finrank {n : ℕ} (hn : 1 ≤ n)
    (hW : finrank ℝ W = 2*n-1) (hE : finrank ℝ E = n-1)
    (C : W →L[ℝ] E) (hC : Function.Surjective C) : finrank ℝ C.ker = n := by
  have h := C.toLinearMap.finrank_range_add_finrank_ker
  have hr : finrank ℝ C.range = n-1 := by
    rw [LinearMap.range_eq_top.mpr hC,finrank_top,hE]
  rw [hr,hW] at h
  omega

/-- The evaluation rank bound follows from the actual annihilator bound
in W, at every original direction, including directions where evaluation
is not onto. -/
theorem actual_held_evaluation_rank {n J : ℕ} (hn : 1 ≤ n)
    (hW : finrank ℝ W = 2*n-1) (R : W →L[ℝ] Z)
    (hker : finrank ℝ R.ker ≤ n-1+J) : n-J ≤ finrank ℝ R.range := by
  have h := R.toLinearMap.finrank_range_add_finrank_ker
  rw [hW] at h
  omega

end ActualHeldDimensions

/-- Even allowing three n-dimensional blocks of real marking variables,
the actual zero-pencil and high-corank normal costs are strict. -/
theorem actual_marked_pencil_costs {n J marks : ℕ} (hn : 8 ≤ n)
    (hJ : 2*J ≤ n) (hmarks : marks ≤ 3*n) :
    marks < n*(n-J) ∧
      marks < (2*⌈Real.sqrt (n : ℝ)⌉₊)*(2*⌈Real.sqrt (n : ℝ)⌉₊) := by
  have hj : 4 ≤ n-J := by omega
  have hz : 4*n ≤ n*(n-J) := by
    simpa only [mul_comm n 4] using Nat.mul_le_mul_left n hj
  have hs := Nat.le_ceil (Real.sqrt (n : ℝ))
  have hsq := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hnon := Real.sqrt_nonneg (n : ℝ)
  have hc : (n : ℝ) ≤ (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ)*(⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) := by
    nlinarith [sq_nonneg ((⌈Real.sqrt (n : ℝ)⌉₊ : ℝ)-Real.sqrt (n : ℝ))]
  have hnceil : n ≤ ⌈Real.sqrt (n : ℝ)⌉₊*⌈Real.sqrt (n : ℝ)⌉₊ := by exact_mod_cast hc
  have hh : 4*n ≤ (2*⌈Real.sqrt (n : ℝ)⌉₊)*(2*⌈Real.sqrt (n : ℝ)⌉₊) := by
    nlinarith
  constructor <;> omega

/-- This threshold depends only on the absolute coefficient in J=O(sqrt n).
It is fixed before the material manifold, metric, atlas or raw family. -/
theorem absolute_initial_pencil_costs (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ J marks : ℕ,
      (J : ℝ) ≤ C*Real.sqrt (n : ℝ) → marks ≤ 3*n →
        marks < n*(n-J) ∧
          marks < (2*⌈Real.sqrt (n : ℝ)⌉₊)*(2*⌈Real.sqrt (n : ℝ)⌉₊) := by
  obtain ⟨K,hK⟩ := exists_nat_ge ((2*C)^2)
  refine ⟨max K 8,?_⟩
  intro n hn J marks hJ hmarks
  have hKn : K ≤ n := (le_max_left K 8).trans hn
  have hn8 : 8 ≤ n := (le_max_right K 8).trans hn
  have hs : 2*C ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr
      (hK.trans (by exact_mod_cast hKn))
  have hsq := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hmul := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (n : ℝ))
  have hJ' : 2*J ≤ n := by
    have : (2 : ℝ)*J ≤ n := by nlinarith
    exact_mod_cast this
  exact actual_marked_pencil_costs hn8 hJ' hmarks

section OriginalHeldBounds

variable {ι M W E Z : Type*} [Fintype ι]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The original manuscript held hypotheses pay the two pencil elections.
The kernel dimension, evaluation rank, square stack dimension and both
strict codimension costs are all established inside this theorem. -/
theorem ae_original_held_compression_pencil_bounds {p n J : ℕ}
    (hn : 8 ≤ n) (hJ : 2*J ≤ n) (hmarks : finrank ℝ M ≤ 3*n)
    (hW : finrank ℝ W = 2*n-1) (hE : finrank ℝ E = n-1) (hZ : finrank ℝ Z = n)
    (O : Set ((Fin p → ℝ) × M)) (hO : IsOpen O)
    (row : M → ι → W →L[ℝ] ℝ)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => row x.2 i) O)
    (G : ((Fin p → ℝ) × M) → ι → Fin 2 → E) (hG : ContDiffOn ℝ ∞ G O)
    (hdetect : ∀ x ∈ O, ∀ w : W, (∀ i, row x.2 i w = 0) → w = 0)
    (honto : ∀ x ∈ O, Function.Surjective (fderiv ℝ (fun q : Fin p → ℝ => G (q,x.2)) x.1))
    (hCsurj : ∀ x ∈ O, Function.Surjective (movingMeasuredCompression row G x))
    (R : M → W →L[ℝ] Z) (hR : ContDiffOn ℝ ∞ (fun x : (Fin p → ℝ) × M => R x.2) O)
    (hRker : ∀ x ∈ O, finrank ℝ (R x.2).ker ≤ n-1+J) :
    ∀ᵐ q : Fin p → ℝ, ∀ t : M, (q,t) ∈ O →
      (R t).domRestrict (movingMeasuredCompression row G (q,t)).ker ≠ 0 ∧
      (Function.Surjective (R t) →
        finrank ℝ ((R t).domRestrict (movingMeasuredCompression row G (q,t)).ker).ker <
          2*⌈Real.sqrt (n : ℝ)⌉₊) := by
  have hn1 : 1 ≤ n := by omega
  have hsquare : finrank ℝ W = finrank ℝ E+finrank ℝ Z := by
    rw [hW,hE,hZ]
    omega
  have hk (x) (hx : x ∈ O) : finrank ℝ (movingMeasuredCompression row G x).ker = n :=
    actual_held_kernel_finrank hn1 hW hE _ (hCsurj x hx)
  have hr (x) (hx : x ∈ O) : n-J ≤ finrank ℝ (R x.2).range :=
    actual_held_evaluation_rank hn1 hW _ (hRker x hx)
  obtain ⟨hzeroCost,hhighCost⟩ := actual_marked_pencil_costs hn hJ hmarks
  exact ae_actual_compression_pencil_bounds O hO row hrow G hG hdetect honto R hR hsquare
    hCsurj hk hr hzeroCost hhighCost

end OriginalHeldBounds

section OriginalGlobalSpray

open Manifold

universe uW

variable {U H M EY HY Y ι Mark : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ U H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [BoundarylessManifold IM M]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    [Fintype ι] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Ambient" => EuclideanSpace ℝ (Fin N)
local notation "Cols" => D₄ →L[ℝ] Ambient

/-- The raw parameter is exactly the one used by the original normal
sphere spray. The stress domains may be different fibers at every mark;
no global stress frame is assumed. -/
theorem reference_spray_compression_velocity_submersive
    (f : M → Ambient) (π : Y → M) (radius mask : ι → Y → ℝ) (A : ι → Y → Cols)
    (hf : ContMDiff IM 𝓘(ℝ,Ambient) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Ambient) f x))
    (hπ : ContMDiff IY IM ∞ π)
    (hpositive : ∀ i y, 0 < radius i y)
    (hradius : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (radius i))
    (hmask : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (mask i))
    (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Cols) ∞ (A i))
    (hnormal : ∀ y i v, A i y v ∈ normalSpace (I := IM) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2) = radius i y^2)
    (slow : Mark → Y) (axes : Mark → ι → Fin 2 → D₄)
    (haxes : ∀ z i, LinearIndependent ℝ (axes z i))
    (hplateau : ∀ z i, mask i (slow z) = 1)
    (hrank : ∀ z i, 3 ≤ finrank ℝ
      (((A i (slow z)).codRestrict (normalSpace (I := IM) f (π (slow z)))
        (hnormal (slow z) i)).toLinearMap.range))
    (W : Mark → Type uW) [∀ z, NormedAddCommGroup (W z)] [∀ z, NormedSpace ℝ (W z)]
    [∀ z, FiniteDimensional ℝ (W z)]
    (row : ∀ z, ι → W z →L[ℝ] ℝ)
    (hdetect : ∀ z (w : W z), (∀ i, row z i w = 0) → w = 0) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f π radius mask A
    ∃ hn : ∀ q y i v, Ω q y i v ∈ normalSpace (I := IM) f (π y),
      ∀ z : Mark,
        let G : (ι → Cols) → ι → Fin 2 → normalSpace (I := IM) f (π (slow z)) :=
          fun q i j => ⟨Ω q (slow z) i (axes z i j),hn q (slow z) i (axes z i j)⟩
        let F := fun q : ι → Cols =>
          (∑ i, (row z i).smulRight (G q i 0),fun i => G q i 1)
        HasFDerivAt F (fderiv ℝ F 0) 0 ∧ Function.Surjective (fderiv ℝ F 0) := by
  intro Ω
  obtain ⟨_hs,_hzero,_henergy,hn,hread⟩ :=
    referenceNormalSprayGlobalFamily_spec (I := IM) (IY := IY) f π radius mask A
      hf hinj hπ hpositive hradius hmask hA hnormal henergy slow axes haxes hplateau hrank
  refine ⟨hn,?_⟩
  intro z G F
  have hG := hread z
  exact measuredCompressionAndVelocity_hasSurjectiveFDerivAt (row z) (hdetect z) G 0
    hG.1.differentiableAt hG.2

/-- One raw ball works simultaneously at every mark of the same compact
family. Different stress fibers need no common frame or continuous choice
of bases: the uniform ball is inherited from the actual double readings. -/
theorem reference_spray_exists_ball_compression_velocity_submersive
    [IsManifold IY 1 Y] [TopologicalSpace Mark] [CompactSpace Mark]
    (f : M → Ambient) (π : Y → M) (radius mask : ι → Y → ℝ) (A : ι → Y → Cols)
    (hf : ContMDiff IM 𝓘(ℝ,Ambient) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Ambient) f x))
    (hπ : ContMDiff IY IM ∞ π)
    (hpositive : ∀ i y, 0 < radius i y)
    (hradius : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (radius i))
    (hmask : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (mask i))
    (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Cols) ∞ (A i))
    (hnormal : ∀ y i v, A i y v ∈ normalSpace (I := IM) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2) = radius i y^2)
    (slow : Mark → Y) (axes : Mark → ι → Fin 2 → D₄)
    (hslow : Continuous slow) (haxesContinuous : ∀ i k, Continuous (fun z => axes z i k))
    (haxes : ∀ z i, LinearIndependent ℝ (axes z i))
    (hplateau : ∀ z i, mask i (slow z) = 1)
    (hrank : ∀ z i, 3 ≤ finrank ℝ
      (((A i (slow z)).codRestrict (normalSpace (I := IM) f (π (slow z)))
        (hnormal (slow z) i)).toLinearMap.range))
    (W : Mark → Type uW) [∀ z, NormedAddCommGroup (W z)] [∀ z, NormedSpace ℝ (W z)]
    [∀ z, FiniteDimensional ℝ (W z)]
    (row : ∀ z, ι → W z →L[ℝ] ℝ)
    (hdetect : ∀ z (w : W z), (∀ i, row z i w = 0) → w = 0) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f π radius mask A
    ∃ hn : ∀ q y i v, Ω q y i v ∈ normalSpace (I := IM) f (π y),
      ∃ ε > 0, ∀ q ∈ Metric.ball (0 : ι → Cols) ε, ∀ z : Mark,
        let G : (ι → Cols) → ι → Fin 2 → normalSpace (I := IM) f (π (slow z)) :=
          fun b i j => ⟨Ω b (slow z) i (axes z i j),hn b (slow z) i (axes z i j)⟩
        let F := fun b : ι → Cols =>
          (∑ i, (row z i).smulRight (G b i 0),fun i => G b i 1)
        HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  intro Ω
  obtain ⟨hn,ε,hε,hread⟩ :=
    referenceNormalSprayGlobalFamily_exists_ball_surjective_doubleReadings (I := IM) (IY := IY)
      f π radius mask A hf hinj hπ hpositive hradius hmask hA hnormal henergy
      slow axes hslow haxesContinuous haxes hplateau hrank
  refine ⟨hn,ε,hε,?_⟩
  intro q hq z G F
  have hG := hread q hq z
  exact measuredCompressionAndVelocity_hasSurjectiveFDerivAt (row z) (hdetect z) G q
    hG.1.differentiableAt hG.2

end OriginalGlobalSpray

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.measuredCompressionAndVelocity_surjective
#print axioms CriticalEmbedding.SignedPencils.P03.movingMeasuredCompression_parameter_surjective
#print axioms CriticalEmbedding.SignedPencils.P03.ae_actual_compression_pencil_bounds
#print axioms CriticalEmbedding.SignedPencils.P03.exists_actual_compression_pencil_bounds
#print axioms CriticalEmbedding.SignedPencils.P03.reference_spray_compression_velocity_submersive
#print axioms CriticalEmbedding.SignedPencils.P03.exists_original_material_pencil_bounds

#print axioms CriticalEmbedding.SignedPencils.P03.absolute_initial_pencil_costs
#print axioms CriticalEmbedding.SignedPencils.P03.ae_original_held_compression_pencil_bounds

#print axioms CriticalEmbedding.SignedPencils.P03.reference_spray_exists_ball_compression_velocity_submersive
