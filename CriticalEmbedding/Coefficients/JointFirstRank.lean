import CriticalEmbedding.Coefficients.Continuation.IndependentFirstBlocks
import CriticalEmbedding.Coefficients.Continuation.RectangularMinorCover
import CriticalEmbedding.Coefficients.Continuation.RectangularRankIncidence
import CriticalEmbedding.Coefficients.Continuation.CommonElection
import Mathlib.Data.Nat.Sqrt

/-!
# Joint rank of the two inertia batches

A rank failure on a material chart lies in the Schur zero set for an
invertible minor of its *actual* rank. Both pivot orders matter for a
rectangular first-derivative table. All of these charts and rank strata
are eliminated in the original parameter space. The final specialization
uses the actual affine parameter spray on the compact material manifold.
-/

namespace CriticalEmbedding.Coefficients

open Continuation Set MeasureTheory Matrix Manifold CriticalEmbedding.Incidence
open scoped ContDiff Topology AtlasParameterInstances

/-- Complete an ordered pivot by the remaining indices, preserving its exact order. -/
theorem completeFirstPivot {r m : ℕ} (i : Fin r ↪ Fin m) :
    ∃ e : (Fin r ⊕ Fin (m - r)) ≃ Fin m, ∀ a, e (Sum.inl a) = i a := by
  classical
  let s := Set.range i
  let old : Fin r ≃ s := Equiv.ofInjective i i.injective
  have hold : Fintype.card s = r := (Fintype.card_congr old).symm.trans (Fintype.card_fin _)
  let rest : Fin (m - r) ≃ {j : Fin m // j ∉ s} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_fin, hold])
  refine ⟨(Equiv.sumCongr old rest).trans (Equiv.sumCompl (· ∈ s)), ?_⟩
  intro a
  rfl

noncomputable def orderedFirstBlock {r m n : ℕ}
    (e : (Fin r ⊕ Fin (m - r)) ≃ Fin m) (f : (Fin r ⊕ Fin (n - r)) ≃ Fin n) :
    RectBlock m n →L[ℝ] RectangularData r (m-r) (n-r) :=
  (regroupRectangular r (m-r) (n-r)).comp (ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (f j) : (Fin n → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (e i)))

theorem orderedFirstBlock_surjective {r m n : ℕ}
    (e : (Fin r ⊕ Fin (m-r)) ≃ Fin m) (f : (Fin r ⊕ Fin (n-r)) ≃ Fin n) :
    Function.Surjective (orderedFirstBlock e f) := by
  intro y
  obtain ⟨a, ha⟩ := regroupRectangular_surjective r (m-r) (n-r) y
  refine ⟨fun i j => a (e.symm i) (f.symm j), ?_⟩
  change regroupRectangular r (m-r) (n-r)
    (fun i j => a (e.symm (e i)) (f.symm (f j))) = y
  simpa only [Equiv.symm_apply_apply] using ha

theorem orderedFirstBlock_matrix {r m n : ℕ}
    (e : (Fin r ⊕ Fin (m-r)) ≃ Fin m) (f : (Fin r ⊕ Fin (n-r)) ≃ Fin n)
    (A : RectBlock m n) :
    let b := orderedFirstBlock e f A
    Matrix.fromBlocks (Matrix.of b.1.1) (Matrix.of b.1.2.1)
      (Matrix.of b.1.2.2) (Matrix.of b.2) = (Matrix.of A).submatrix e f := by
  ext i j
  cases i <;> cases j <;> rfl

/-- On one material chart, every rank at most `R` is eliminated together.
The submersion is tested on the original matrix reader. The independent
row and column permutations and the Schur normal submersions are produced
here, including for a zero-rank matrix. -/
theorem jointFirstRankProjectionNull {p m n R : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set X) (hU : IsOpen U) (read : (Fin p → ℝ) × X → RectBlock m n)
    (hsmooth : ContDiffOn ℝ ∞ read (univ ×ˢ U))
    (hsub : ∀ t x, x ∈ U → Function.Surjective (fderiv ℝ (fun q => read (q,x)) t))
    (hfee : Module.finrank ℝ X < (m-R)*(n-R)) :
    volume {t : Fin p → ℝ | ∃ x ∈ U, (Matrix.of (read (t,x))).rank ≤ R} = 0 := by
  classical
  let chart (r : Fin (R+1)) (i : Fin r.val ↪ Fin m) (j : Fin r.val ↪ Fin n) :=
    orderedFirstBlock (completeFirstPivot i).choose (completeFirstPivot j).choose
  let bad (r : Fin (R+1)) (i : Fin r.val ↪ Fin m) (j : Fin r.val ↪ Fin n) :=
    rectangularRankBadMarks U (fun z => chart r i j (read z))
  have hnull (r : Fin (R+1)) (i : Fin r.val ↪ Fin m) (j : Fin r.val ↪ Fin n) :
      volume (Prod.fst '' bad r i j) = 0 := by
    apply rectangularRankBadProjectionNull U hU _ ((chart r i j).contDiff.comp_contDiffOn hsmooth)
    · intro z hz
      have hx : z.2 ∈ U := hz.1
      have hdiff := (hsmooth.contDiffAt ((isOpen_univ.prod hU).mem_nhds
        (show z ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
      have hfix := (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
      have hslice : DifferentiableAt ℝ (fun q => read (q,z.2)) z.1 :=
        hdiff.comp z.1 hfix
      change Function.Surjective (fderiv ℝ (fun q => chart r i j (read (q,z.2))) z.1)
      rw [show fderiv ℝ (fun q => chart r i j (read (q,z.2))) z.1 =
        (chart r i j).comp (fderiv ℝ (fun q => read (q,z.2)) z.1) from
        ((chart r i j).hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv]
      exact (orderedFirstBlock_surjective _ _).comp (hsub z.1 z.2 hx)
    · have hr : r.val ≤ R := by omega
      exact hfee.trans_le (Nat.mul_le_mul (by omega) (by omega))
  let cover := ⋃ (r : Fin (R+1)) (i : Fin r.val ↪ Fin m) (j : Fin r.val ↪ Fin n),
    Prod.fst '' bad r i j
  have hcover : {t : Fin p → ℝ | ∃ x ∈ U, (Matrix.of (read (t,x))).rank ≤ R} ⊆ cover := by
    rintro t ⟨x, hx, hr⟩
    let B := Matrix.of (read (t,x))
    let r : Fin (R+1) := ⟨B.rank, by change B.rank ≤ R at hr; omega⟩
    obtain ⟨i, j, hpiv⟩ := existsInvertibleRectangularPivot B
    refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, (t,x), ?_, rfl⟩⟩⟩
    refine ⟨hx, ?_, ?_⟩
    · let e := (completeFirstPivot i).choose
      let f := (completeFirstPivot j).choose
      have hminor : Matrix.of (chart r i j (read (t,x))).1.1 = B.submatrix i j := by
        ext a b
        change B (e (Sum.inl a)) (f (Sum.inl b)) = B (i a) (j b)
        rw [(completeFirstPivot i).choose_spec, (completeFirstPivot j).choose_spec]
      change (Matrix.of (chart r i j (read (t,x))).1.1).det ≠ 0
      rwa [hminor]
    · rw [orderedFirstBlock_matrix]
      exact B.rank_submatrix_le _ _
  apply measure_mono_null hcover
  exact measure_iUnion_null fun r => measure_iUnion_null fun i => measure_iUnion_null (hnull r i)

/-- The actual material chart firsts of the original affine scalar fields on
a named sublist, expressed in a fixed basis of the material model. The
coordinates on parameter space affect only the argument of the fields. -/
noncomputable def affineIndependentFirstMatrix {p m n : ℕ} {E H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [Fintype N]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Module.Basis (Fin m) ℝ E) (names : Fin n ↪ N)
    (c : M) (z : (Fin p → ℝ) × E) : RectBlock m n :=
  independentFirstReadout b names (markedAffineAtlasJets A coords f₀ c id z)

section Material

variable {p m n : ℕ} {E H M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [Fintype N] [T2Space M] [IsManifold I ∞ M]

/-- Rectangular rank avoidance in the actual affine atlas-family. Both the
full matrix submersion and the chart smoothness are obtained from the true
derivatives of the scalar fields and the selected distinct names. -/
theorem affineIndependentRankProjectionNull {R : ℕ}
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin m) ℝ E) (names : Fin n ↪ N) (c : M)
    (hfee : Module.finrank ℝ E < (m-R)*(n-R)) :
    volume {t : Fin p → ℝ | ∃ x ∈ (extChartAt I c).target,
      (Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c (t,x))).rank ≤ R} = 0 := by
  let e := extChartAt I c
  let G := affineGlobalChartJets A f₀ e.symm
  let L := independentFirstReadout b names
  have he := isOpen_extChartAt_target (I := I) c
  have hG := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target he (contMDiffOn_extChartAt_symm c)
  let ren (z : (Fin p → ℝ) × E) := (coords z.1, z.2)
  have hren : ContDiff ℝ ∞ ren := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  apply jointFirstRankProjectionNull e.target he _ _ _ hfee
  · change ContDiffOn ℝ ∞ (fun z => L (G (ren z))) (univ ×ˢ e.target)
    exact L.contDiff.comp_contDiffOn (hG.comp hren.contDiffOn (fun _ hz => ⟨mem_univ _, hz.2⟩))
  · intro t x hx
    have hd : DifferentiableAt ℝ G (coords t,x) := (hG.contDiffAt
      ((isOpen_univ.prod he).mem_nhds (show (coords t,x) ∈ univ ×ˢ e.target from
        ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
    have hfix : HasFDerivAt (fun q : FiniteJetParameters A N => (q,x))
        (ContinuousLinearMap.inl ℝ (FiniteJetParameters A N) E) (coords t) :=
      hasFDerivAt_prodMk_left (coords t) x
    have hs : DifferentiableAt ℝ (G ∘ fun q : FiniteJetParameters A N => (q,x)) (coords t) :=
      hd.comp (coords t) hfix.differentiableAt
    have hls : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => L (G (q,x))) (coords t) :=
      L.differentiableAt.comp (coords t) hs
    have honto := surjective_fderiv_independentAffineFirsts A f₀ hf b names c (e.symm x)
      (e.map_target hx) (coords t)
    change Function.Surjective (fderiv ℝ (fun q => L (G (q, e (e.symm x)))) (coords t)) at honto
    rw [e.right_inv hx] at honto
    have hchain := (hls.hasFDerivAt.comp t coords.toContinuousLinearMap.hasFDerivAt).fderiv
    change Function.Surjective (fderiv ℝ ((fun q => L (G (q,x))) ∘ fun q => coords q) t)
    rw [hchain]
    exact honto.comp coords.surjective

/-- The chart rank is a lower bound for the span of the actual material
covectors. Evaluation on the inverse chart tangent frame is a single
linear map on this intrinsic span. -/
theorem chartRank_le_materialFirstSpan
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin m) ℝ E) (names : Fin n ↪ N)
    (c x : M) (hx : x ∈ (extChartAt I c).source) (t : Fin p → ℝ) :
    (Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c (t, extChartAt I c x))).rank ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin n =>
        mvfderiv I (affineGlobalField A f₀ (coords t) (names i)) x)) := by
  let e := extChartAt I c
  obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt hx
  let T := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x))
  have hT : (T : TangentSpace I x →L[ℝ] E) = mvfderiv I e x := by
    unfold mvfderiv
    rw [← hD]
    rfl
  let first (j : Fin n) := mvfderiv I (affineGlobalField A f₀ (coords t) (names j)) x
  let read : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun g a => g (T.symm (b a))
      map_add' := fun g h => rfl
      map_smul' := fun s g => rfl }
  let B := Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c (t, e x))
  have hcols : B.col = read ∘ first := by
    funext j a
    let f := affineGlobalField A f₀ (coords t) (names j)
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
      (hf _).add (finiteJetField_contMDiff A _ _)
    have hfirst := mvfderiv_eq_chart_first hx (hs.mdifferentiableAt (by simp))
    change fderiv ℝ (f ∘ e.symm) (e x) (b a) =
      mvfderiv I f x (T.symm (b a))
    rw [hfirst, ← hT]
    change _ = fderiv ℝ (f ∘ e.symm) (e x) (T (T.symm (b a)))
    rw [T.apply_symm_apply]
  change B.rank ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range first))
  rw [Matrix.rank_eq_finrank_span_cols, hcols, Set.range_comp, ← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

/-- One conull subset of the original parameters gives the intrinsic rank
at every point of the material manifold. The finite centers used here
belong to the same atlas as the scalar perturbations. -/
theorem ae_affineIndependentFirstSpan {R : ℕ}
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin m) ℝ E) (names : Fin n ↪ N)
    (hfee : Module.finrank ℝ E < (m-R)*(n-R)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x : M,
      R < Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin n =>
        mvfderiv I (affineGlobalField A f₀ (coords t) (names i)) x)) := by
  let bad (c : A.centers) := {t : Fin p → ℝ | ∃ y ∈ (extChartAt I (c : M)).target,
    (Matrix.of (affineIndependentFirstMatrix A coords f₀ b names (c : M) (t,y))).rank ≤ R}
  have hnull (c : A.centers) : volume (bad c) = 0 :=
    affineIndependentRankProjectionNull A coords f₀ hf b names c hfee
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hnull)] with t ht
  intro x
  obtain ⟨c, hx, _⟩ := A.covers x
  let e := extChartAt I (c : M)
  have hr : R < (Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c (t,e x))).rank := by
    apply lt_of_not_ge
    intro h
    exact ht (mem_iUnion.mpr ⟨c, e x, e.map_source hx, h⟩)
  exact hr.trans_le (chartRank_le_materialFirstSpan A coords f₀ hf b names c x hx t)

/-- The joint real span of the two provisional inertia batches is paid
by the rectangular codimension. The integer square-root floor is even
sufficient for this particular exclusion. There is no restriction on
the material chart count, the base scalar functions, or a prior open
window in which the joint parameters may subsequently be chosen. -/
theorem ae_jointInertiaFirstSpan
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (names : Fin (2*(n/2)) ↪ N) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x : M,
      2*(n/2) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin (2*(n/2)) =>
        mvfderiv I (affineGlobalField A f₀ (coords t) (names i)) x)) + Nat.sqrt n := by
  let a := 2*(n/2)
  by_cases hsmall : a ≤ Nat.sqrt n
  · exact Filter.Eventually.of_forall (fun t x => hsmall.trans (Nat.le_add_left _ _))
  let R := a - Nat.sqrt n - 1
  have ha : a ≤ n := by dsimp [a]; omega
  have hcol : a-R = Nat.sqrt n + 1 := by dsimp [R]; omega
  have hrow : Nat.sqrt n + 1 ≤ n-R := by omega
  have hfee : Module.finrank ℝ E < (n-R)*(a-R) := by
    rw [hdim, hcol]
    have hs : n < (Nat.sqrt n + 1)*(Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    exact hs.trans_le (Nat.mul_le_mul_right _ hrow)
  filter_upwards [ae_affineIndependentFirstSpan A coords f₀ hf b names hfee] with t ht
  intro x
  have hx := ht x
  change a ≤ _ + Nat.sqrt n
  dsimp [R] at hx
  omega

/-- The same full rectangular reader supplies the basic-image corank-one
bound in lines 1322–1325 on the same slow map. Named lists can be included
in the same conull election as the two inertia batches. -/
theorem ae_basicFirstSpan
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (names : Fin (n/20) ↪ N) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x : M,
      n/20 - 1 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin (n/20) =>
        mvfderiv I (affineGlobalField A f₀ (coords t) (names i)) x)) := by
  by_cases hsmall : n/20 < 2
  · have hzero : n/20 - 1 = 0 := by omega
    rw [hzero]
    exact Filter.Eventually.of_forall (fun _ _ => Nat.zero_le _)
  let R := n/20 - 2
  have hdiff : n/20 - R = 2 := by dsimp [R]; omega
  have hfee : Module.finrank ℝ E < (n-R)*(n/20-R) := by
    rw [hdim, hdiff]
    dsimp [R]
    omega
  filter_upwards [ae_affineIndependentFirstSpan A coords f₀ hf b names hfee] with t ht
  intro x
  have hx := ht x
  dsimp [R] at hx
  omega

/-- The two batch and public basic tests hold on the same actual fields,
in every prescribed nonempty open region of the original global
parameters. No rank, regularity, or nonemptiness hypothesis about a
rank stratum enters the statement. -/
theorem electJointAndBasicFirsts
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (joint : Fin (2*(Module.finrank ℝ E/2)) ↪ N)
    (basic : Fin (Module.finrank ℝ E/20) ↪ N)
    (U : Set (FiniteJetParameters A N)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U, ∀ x : M,
      (2*(Module.finrank ℝ E/2) ≤ Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i => mvfderiv I (affineGlobalField A f₀ t (joint i)) x)) +
          Nat.sqrt (Module.finrank ℝ E)) ∧
      (Module.finrank ℝ E/20 - 1 ≤ Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i => mvfderiv I (affineGlobalField A f₀ t (basic i)) x))) := by
  let coords := globalAtlasCoordinates (N := N) A
  let b := Module.finBasis ℝ E
  have hjoint := ae_jointInertiaFirstSpan A coords f₀ hf b rfl joint
  have hbasic := ae_basicFirstSpan A coords f₀ hf b rfl basic
  have hopen : IsOpen (coords ⁻¹' U) := hU.preimage coords.continuous
  obtain ⟨u, hu⟩ := hne
  have hmem : (coords ⁻¹' U).Nonempty := ⟨coords.symm u, by simpa using hu⟩
  obtain ⟨t, ht, hj, hb⟩ :=
    ((frequently_ae_mem_iff.mpr (hopen.measure_pos volume hmem).ne').and_eventually
      (hjoint.and hbasic)).exists
  exact ⟨coords t, ht, fun x => ⟨hj x, hb x⟩⟩

/-- A scalar family on any compact boundaryless material manifold with
the two pointwise rank properties used in C04. This includes the empty
manifold and counts ranks on its material cotangent fibers. -/
theorem exists_compactJointAndBasicFirsts [CompactSpace M]
    (joint : Fin (2*(Module.finrank ℝ E/2)) ↪ N)
    (basic : Fin (Module.finrank ℝ E/20) ↪ N) :
    ∃ g : N → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (g i)) ∧
      ∀ x : M,
        (2*(Module.finrank ℝ E/2) ≤ Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun i => mvfderiv I (g (joint i)) x)) + Nat.sqrt (Module.finrank ℝ E)) ∧
        (Module.finrank ℝ E/20 - 1 ≤ Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun i => mvfderiv I (g (basic i)) x))) := by
  obtain ⟨A, _⟩ := exists_subordinate_finiteJetAtlas (I := I)
    (fun _ : M => (univ : Set M)) (fun _ => Filter.univ_mem)
  let f₀ := fun (_ : N) (_ : M) => (0 : ℝ)
  have hs : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i) := fun _ => contMDiff_const
  obtain ⟨t, _, ht⟩ := electJointAndBasicFirsts A f₀ hs joint basic univ isOpen_univ
    ⟨0, mem_univ _⟩
  exact ⟨affineGlobalField A f₀ t,
    fun i => (hs i).add (finiteJetField_contMDiff A t i), ht⟩

end Material

end CriticalEmbedding.Coefficients
