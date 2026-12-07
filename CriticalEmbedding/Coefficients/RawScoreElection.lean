import CriticalEmbedding.Coefficients.ProjectiveScoreCharts
import CriticalEmbedding.Coefficients.JointFirstRank
import CriticalEmbedding.Coefficients.CanonicalPrimeUniformBounds

/-! Raw optional-score election (TeX 1393–1434). All pivot and witness
coordinates below are extracted from the actual retained score matrix.
The rank and pivot may change with both parameter and host. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Continuation Set MeasureTheory Matrix
open scoped ContDiff BigOperators

section Reordering

variable {r d h n s : ℕ}

private def selectScoreBlock (i : Fin r → Fin h) (j : Fin s → Fin n) :
    RectBlock h n →L[ℝ] RectBlock r s :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    (ContinuousLinearMap.proj (j b) : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (i a))

private def reassembleScoreVector (e : (Fin r ⊕ Fin d) ≃ Fin n) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun c =>
    Sum.elim (fun i => (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin d → ℝ)))
      (fun i => (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ))) (e.symm c)

private theorem reassembleScoreVector_left (e : (Fin r ⊕ Fin d) ≃ Fin n)
    (v : (Fin r → ℝ) × (Fin d → ℝ)) (i : Fin r) :
    reassembleScoreVector e v (e (Sum.inl i)) = v.1 i := by
  simp only [reassembleScoreVector, ContinuousLinearMap.pi_apply, e.symm_apply_apply, Sum.elim_inl]
  rfl

private theorem reassembleScoreVector_right (e : (Fin r ⊕ Fin d) ≃ Fin n)
    (v : (Fin r → ℝ) × (Fin d → ℝ)) (i : Fin d) :
    reassembleScoreVector e v (e (Sum.inr i)) = v.2 i := by
  simp only [reassembleScoreVector, ContinuousLinearMap.pi_apply, e.symm_apply_apply, Sum.elim_inr]
  rfl

private theorem reassembleScoreVector_injective (e : (Fin r ⊕ Fin d) ≃ Fin n) :
    Function.Injective (reassembleScoreVector e) := by
  intro u v h
  apply Prod.ext
  · funext i
    simpa only [reassembleScoreVector_left] using congrFun h (e (Sum.inl i))
  · funext i
    simpa only [reassembleScoreVector_right] using congrFun h (e (Sum.inr i))

private theorem reassembleScoreVector_split (e : (Fin r ⊕ Fin d) ≃ Fin n) (v : Fin n → ℝ) :
    reassembleScoreVector e (fun i => v (e (Sum.inl i)), fun j => v (e (Sum.inr j))) = v := by
  funext c
  obtain ⟨t, rfl⟩ := e.surjective c
  cases t with
  | inl i => exact reassembleScoreVector_left e _ i
  | inr j => exact reassembleScoreVector_right e _ j

private theorem selectedScoreBlocks_apply (S : RectBlock h n) (i : Fin r → Fin h)
    (e : (Fin r ⊕ Fin d) ≃ Fin n) (v : Fin n → ℝ) (a : Fin r) :
    ((Matrix.of (selectScoreBlock i (e ∘ Sum.inl) S)).mulVec (fun j => v (e (Sum.inl j))) +
      (Matrix.of (selectScoreBlock i (e ∘ Sum.inr) S)).mulVec (fun j => v (e (Sum.inr j)))) a =
      (Matrix.of S).mulVec v (i a) := by
  have h := e.sum_comp (fun c => S (i a) c * v c)
  rw [Fintype.sum_sum_type] at h
  exact h

private theorem isOpen_scoreMinorDomain (r : ℕ) :
    IsOpen {A : RectBlock r r | (Matrix.of A).det ≠ 0} := by
  let ins (A : RectBlock r r) : RectPivotData r 0 0 × RectBlock 0 0 := ((A, 0, 0), 0)
  exact (isOpen_rectangularPivot r 0 0).preimage (show Continuous ins by dsimp [ins]; fun_prop)

end Reordering

section AllPivots

variable {X E N K J ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype N] [Fintype K] [Fintype J]

/-- All eligible ranks, independent special rows and pivot columns are tested
in a single parameter space. The dimension gate uses the rank of the actual
special table at that parameter and material point. In particular, there
is no uniform constant-rank hypothesis on the nearby matrices. -/
theorem allSpecialScoreRanks_projection_null {h n p : ℕ}
    (basis : Module.Basis ι ℝ E) (names : K ⊕ J ↪ N)
    (pack : (Fin n → ℝ) →L[ℝ] OrdinaryBilinearForm E)
    (hinj : Function.Injective pack) (hsymm : ∀ v x y, pack v x y = pack v y x)
    (raw : (Fin p → ℝ) × X → N → ℝ × E) (special : X × (K → ℝ × E) → RectBlock h n)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hraw : ContDiffOn ℝ ∞ raw U)
    (O : Set (X × (K → ℝ × E))) (hO : IsOpen O) (hS : ContDiffOn ℝ ∞ special O)
    (hmap : ∀ z ∈ U, (z.2, specialJetReadout names (raw z)) ∈ O)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun q => raw (q, z.2)) z.1)) :
    let S := fun z : (Fin p → ℝ) × X => Matrix.of (special (z.2, specialJetReadout names (raw z)))
    let jet := fun z => ordinaryFirstReadout names (raw z)
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z ∈ U ∧
      Module.finrank ℝ X + (n - (S z).rank) ≤ Fintype.card J ∧
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ (S z).mulVec v = 0 ∧
        ∀ i : J, pack v (jet z i) (jet z i) = 0}) = 0 := by
  classical
  let Z := (Fin p → ℝ) × X
  let input (z : Z) := (z.2, specialJetReadout names (raw z))
  let S (z : Z) := Matrix.of (special (input z))
  let jet (z : Z) := ordinaryFirstReadout names (raw z)
  let bad (r : Fin (n+1)) (i : Fin r.val ↪ Fin h) (j : Fin r.val ↪ Fin n) : Set Z :=
    {z | z ∈ U ∧ ((S z).submatrix i j).det ≠ 0 ∧
      Module.finrank ℝ X + (n - r.val) ≤ Fintype.card J ∧
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ (S z).mulVec v = 0 ∧ ∀ k : J, pack v (jet z k) (jet z k) = 0}
  have hnull (r : Fin (n+1)) (i : Fin r.val ↪ Fin h) (j : Fin r.val ↪ Fin n) :
      volume (Prod.fst '' bad r i j) = 0 := by
    by_cases hfee : Module.finrank ℝ X + (n - r.val) ≤ Fintype.card J
    · let e := (completeFirstPivot j).choose
      have he (k : Fin r.val) : e (Sum.inl k) = j k := (completeFirstPivot j).choose_spec k
      let a := selectScoreBlock (i : Fin r.val → Fin h) (e ∘ Sum.inl)
      let b := selectScoreBlock (i : Fin r.val → Fin h) (e ∘ Sum.inr)
      let A := a ∘ special
      let B := b ∘ special
      let U' := U ∩ (A ∘ input) ⁻¹' {W : RectBlock r.val r.val | (Matrix.of W).det ≠ 0}
      have hread : ContDiffOn ℝ ∞ (fun z : Z => specialJetReadout names (raw z)) U := by
        apply contDiffOn_pi.mpr
        intro k
        exact contDiffOn_pi.mp hraw (names (Sum.inl k))
      have hinput : ContDiffOn ℝ ∞ input U := contDiff_snd.contDiffOn.prodMk hread
      have hA : ContDiffOn ℝ ∞ A O := a.contDiff.comp_contDiffOn hS
      have hB : ContDiffOn ℝ ∞ B O := b.contDiff.comp_contDiffOn hS
      have hU' : IsOpen U' := (hA.comp hinput hmap).continuousOn.isOpen_inter_preimage
        hU (isOpen_scoreMinorDomain r.val)
      let Q := pack.comp (reassembleScoreVector e)
      have hn := namedJetSpecialScore_projection_null basis names Q
        (hinj.comp (reassembleScoreVector_injective e)) (fun v => hsymm _)
        raw A B U' hU' (hraw.mono inter_subset_left) O hO hA hB
        (fun z hz => hmap z hz.1) (fun _ hz => hz.2) (fun z hz => hsub z hz.1) hfee
      apply measure_mono_null _ hn
      rintro _ ⟨z, ⟨hz, hminor, _, v, hv, hzero, hquad⟩, rfl⟩
      have hbase : Matrix.of (A (input z)) = (S z).submatrix i j := by
        ext l t
        change S z (i l) (e (Sum.inl t)) = S z (i l) (j t)
        rw [he]
      let w := (fun l : Fin r.val => v (e (Sum.inl l)), fun t : Fin (n-r.val) => v (e (Sum.inr t)))
      have hback : reassembleScoreVector e w = v := reassembleScoreVector_split e v
      refine ⟨z, ⟨⟨hz, ?_⟩, w, ?_, ?_, ?_⟩, rfl⟩
      · change (Matrix.of (A (input z))).det ≠ 0
        rwa [hbase]
      · intro hw
        exact hv (hback.symm.trans ((congrArg (reassembleScoreVector e) hw).trans (map_zero _)))
      · funext k
        exact (selectedScoreBlocks_apply (special (input z)) i e v k).trans (congrFun hzero (i k))
      · intro k
        change pack (reassembleScoreVector e w) (jet z k) (jet z k) = 0
        rw [hback]
        exact hquad k
    · have hempty : bad r i j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hfee hz.2.2.1
      simp [hempty]
  apply measure_mono_null _ (measure_iUnion_null fun r : Fin (n+1) =>
    measure_iUnion_null fun i : Fin r.val ↪ Fin h => measure_iUnion_null (hnull r i))
  rintro _ ⟨z, ⟨hz, hfee, hw⟩, rfl⟩
  obtain ⟨i, j, hpiv⟩ := existsInvertibleRectangularPivot (S z)
  have hk : (S z).rank ≤ n := by simpa only [Fintype.card_fin] using (S z).rank_le_card_width
  let r : Fin (n+1) := ⟨(S z).rank, by omega⟩
  exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, z, ⟨hz, hpiv, hfee, hw⟩, rfl⟩⟩⟩

end AllPivots

section RetainedInventory

variable {q n : ℕ} {K J N : Type*}

abbrev OrdinaryScoreName (protectedNames : Finset (Fin q)) :=
  {i : Fin q // i ∉ protectedNames}

abbrev RetainedOrdinaryName (protectedNames erased : Finset (Fin q)) :=
  {i : Fin q // i ∉ protectedNames ∧ i ∉ erased}

abbrev RetainedSpecialName (protectedNames erased : Finset (Fin q)) (s : Finset J) :=
  (protectedNames \ erased : Finset (Fin q)) ⊕ s

private def undeletedJetNames (protectedNames erased : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) :
    K ⊕ RetainedOrdinaryName protectedNames erased ↪ N where
  toFun := Sum.elim (fun k => names (Sum.inl k))
    (fun j => names (Sum.inr ⟨j.val, j.property.1⟩))
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Sum.inl.inj (names.injective h))
    · cases names.injective h
    · cases names.injective h
    · have hh := Sum.inr.inj (names.injective h)
      apply congrArg Sum.inr
      apply Subtype.ext
      exact congrArg (fun j : OrdinaryScoreName protectedNames => j.val) hh

/-- In this matrix the first part indexes exactly the surviving special
held rows. The second part indexes precisely the nominated optional list.
Repeated *values* on distinct names are kept. -/
def retainedSpecialScoreTable (protectedNames erased : Finset (Fin q)) (s : Finset J)
    (old : Fin q → Fin n → ℝ) (optional : J → Fin n → ℝ) :
    RectBlock (Fintype.card (RetainedSpecialName protectedNames erased s)) n := by
  classical
  exact fun a => Sum.elim (fun i : (protectedNames \ erased : Finset (Fin q)) => old i.val)
    (fun j : s => optional j.val) ((Fintype.equivFin _).symm a)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype K] [Fintype N]

/-- At an ordinary held name the score is the square of that very scalar
first, evaluated on the same form as the old special rows. -/
def actualRawHeldScore (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (pack : (Fin n → ℝ) →L[ℝ] OrdinaryBilinearForm E)
    (raw : N → ℝ × E) (old : Fin q → Fin n → ℝ) (i : Fin q) (v : Fin n → ℝ) : ℝ :=
  if hi : i ∈ protectedNames then dotProduct (old i) v else
    let cov := (raw (names (Sum.inr ⟨i, hi⟩))).2
    pack v cov cov

end RetainedInventory

section Election

variable {X E N K L ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype N] [Fintype K] [Fintype L]

/-- The actual raw deletion test simultaneously for all erased held names,
cardinality-constrained optional lists and material points of a chart.
The output is almost everywhere in the original common perturbation. Its
remaining condition is the explicit dimension bill on the actual matrices.
It is enough for this bill to hold at the elected perturbation itself. -/
theorem ae_rawDeletionExclusion_of_score_ranks {p n q : ℕ}
    (basis : Module.Basis ι ℝ E) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (pack : (Fin n → ℝ) →L[ℝ] OrdinaryBilinearForm E)
    (hinj : Function.Injective pack) (hsymm : ∀ v x y, pack v x y = pack v y x)
    (raw : (Fin p → ℝ) × X → N → ℝ × E)
    (old : X × (K → ℝ × E) → Fin q → Fin n → ℝ)
    (optional : X × (K → ℝ × E) → L → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hraw : ContDiffOn ℝ ∞ raw U)
    (O : Set (X × (K → ℝ × E))) (hO : IsOpen O)
    (hold : ContDiffOn ℝ ∞ old O) (hopt : ContDiffOn ℝ ∞ optional O)
    (hmap : ∀ z ∈ U, (z.2, specialJetReadout names (raw z)) ∈ O)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun a => raw (a, z.2)) z.1))
    (maxErased rawSize : ℕ) :
    let input := fun z : (Fin p → ℝ) × X => (z.2, specialJetReadout names (raw z))
    ∀ᵐ a ∂(volume : Measure (Fin p → ℝ)),
      (∀ x : {x : X // (a, x) ∈ U}, ∀ e : Finset (Fin q), e.card ≤ maxErased →
        ∀ s : Finset L, s.card = rawSize →
          Module.finrank ℝ X + (n - (Matrix.of (retainedSpecialScoreTable protectedNames e s
            (old (input (a, x.val))) (optional (input (a, x.val))))).rank) ≤
              Fintype.card (RetainedOrdinaryName protectedNames e)) →
      RawDeletionExclusion (M := {x : X // (a, x) ∈ U})
        (fun x => actualRawHeldScore protectedNames names pack (raw (a, x.val)) (old (input (a, x.val))))
        (fun x i v => dotProduct (optional (input (a, x.val)) i) v) maxErased rawSize := by
  classical
  let Z := (Fin p → ℝ) × X
  let input (z : Z) := (z.2, specialJetReadout names (raw z))
  let held (z : Z) := actualRawHeldScore protectedNames names pack (raw z) (old (input z))
  let S (e : Finset (Fin q)) (s : Finset L) (u : X × (K → ℝ × E)) :=
    retainedSpecialScoreTable protectedNames e s (old u) (optional u)
  let bad (e : Finset (Fin q)) (s : Finset L) : Set Z :=
    {z | z ∈ U ∧ Module.finrank ℝ X + (n - (Matrix.of (S e s (input z))).rank) ≤
      Fintype.card (RetainedOrdinaryName protectedNames e) ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (∀ i ∉ e, held z i v = 0) ∧ ∀ i ∈ s, dotProduct (optional (input z) i) v = 0}
  have hnull (e : Finset (Fin q)) (s : Finset L) : volume (Prod.fst '' bad e s) = 0 := by
    let labels := undeletedJetNames protectedNames e names
    have hspecial (r : N → ℝ × E) : specialJetReadout labels r = specialJetReadout names r := by
      funext k
      rfl
    have hord (r : N → ℝ × E) (j : RetainedOrdinaryName protectedNames e) :
        ordinaryFirstReadout labels r j = (r (names (.inr ⟨j.val,j.property.1⟩))).2 := rfl
    have hsmooth : ContDiffOn ℝ ∞ (S e s) O := by
      apply contDiffOn_pi.mpr
      intro a
      cases h : (Fintype.equivFin (RetainedSpecialName protectedNames e s)).symm a with
      | inl i => simpa only [S, retainedSpecialScoreTable, h, Sum.elim_inl] using contDiffOn_pi.mp hold i.val
      | inr j => simpa only [S, retainedSpecialScoreTable, h, Sum.elim_inr] using contDiffOn_pi.mp hopt j.val
    have hz := allSpecialScoreRanks_projection_null basis labels pack hinj hsymm raw (S e s)
      U hU hraw O hO hsmooth hmap hsub
    apply measure_mono_null _ hz
    rintro _ ⟨z, ⟨hU', hdim, v, hv, hheld, hoptional⟩, rfl⟩
    refine ⟨z, ⟨hU', hdim, v, hv, ?_, ?_⟩, rfl⟩
    · funext a
      cases h : (Fintype.equivFin (RetainedSpecialName protectedNames e s)).symm a with
      | inl i =>
        have hi := Finset.mem_sdiff.mp i.property
        have holdv := hheld i.val hi.2
        simpa only [S, retainedSpecialScoreTable, Matrix.mulVec, Matrix.of_apply, h, Sum.elim_inl,
          held, actualRawHeldScore, dif_pos hi.1, hspecial, input, Pi.zero_apply] using holdv
      | inr j =>
        simpa only [S, retainedSpecialScoreTable, Matrix.mulVec, Matrix.of_apply, h, Sum.elim_inr, hspecial, input, Pi.zero_apply]
          using hoptional j.val j.property
    · intro j
      simpa only [held, actualRawHeldScore, dif_neg j.property.1, hord] using hheld j.val j.property.2
  have hz := measure_iUnion_null (fun e : Finset (Fin q) =>
    measure_iUnion_null (fun s : Finset L => hnull e s))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with a ha
  intro hfee x e he s hs v holdv hoptv
  by_contra hv
  apply ha
  exact mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨s, (a, x.val),
    ⟨x.property, hfee x e he s hs, v, hv, holdv, hoptv⟩, rfl⟩⟩

end Election

section SparseBudget

/-- Deleted names are counted only once even if they belong to the special
bank. The constant here is the number of *held* names, not the number of
inputs in a formal elementary coefficient matrix. -/
theorem retainedScoreName_count {q : ℕ} {J : Type*} (protectedNames erased : Finset (Fin q))
    (s : Finset J) :
    Fintype.card (RetainedSpecialName protectedNames erased s) +
      Fintype.card (RetainedOrdinaryName protectedNames erased) + erased.card = q + s.card := by
  classical
  let live := (Finset.univ : Finset (Fin q)) \ erased
  let ordinary := live.filter fun i => i ∉ protectedNames
  have hspec : (live.filter fun i => i ∈ protectedNames) = protectedNames \ erased := by
    ext i
    simp [live, and_comm]
  let e : ordinary ≃ RetainedOrdinaryName protectedNames erased :=
    { toFun := fun a => ⟨a.val, (Finset.mem_filter.mp a.property).2,
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp a.property).1).2⟩
      invFun := fun b => ⟨b.val, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, b.property.2⟩, b.property.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ordinary.card = Fintype.card (RetainedOrdinaryName protectedNames erased) := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hsplit := Finset.card_filter_add_card_filter_not (s := live) (fun i => i ∈ protectedNames)
  rw [hspec] at hsplit
  have htotal : live.card = q - erased.card := by
    simp only [live, Finset.card_sdiff_of_subset (Finset.subset_univ erased), Finset.card_univ, Fintype.card_fin]
  have herased : erased.card ≤ q := by simpa only [Fintype.card_fin] using Finset.card_le_univ erased
  change (protectedNames \ erased).card + ordinary.card = live.card at hsplit
  change Fintype.card ((protectedNames \ erased : Finset (Fin q)) ⊕ s) +
    Fintype.card (RetainedOrdinaryName protectedNames erased) + erased.card = _
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

/-- The C01 sparse relation bound discharges the C05 host dimension bill
for each *actual* tested matrix. The coefficients in the transpose kernel
are actual dependencies among the retained special and optional scores. -/
theorem rawScoreDimension_of_sparse_relations {q n v Δ host : ℕ} {J : Type*}
    (protectedNames erased : Finset (Fin q)) (s : Finset J)
    (S : Matrix (Fin (Fintype.card (RetainedSpecialName protectedNames erased s))) (Fin n) ℝ)
    (F : (Fin (Fintype.card (RetainedSpecialName protectedNames erased s)) → ℝ) →ₗ[ℝ]
      Matrix (Fin v) (Fin v) ℝ) (hF : Function.Injective F)
    (star : Fin v → Finset (Fin v)) (hdegree : ∀ i, (star i).card ≤ Δ + 1)
    (hformal : ∀ c ∈ S.transpose.mulVecLin.ker,
      (F c).IsSymm ∧ (F c).rank ≤ 2 ∧ ∀ i j, j ∉ star i → F c i j = 0)
    (hcost : host + n + erased.card + 2 * (Δ + 1) ≤ q + s.card) :
    host + (n - S.rank) ≤ Fintype.card (RetainedOrdinaryName protectedNames erased) := by
  have hloss := sparseHeldRelationBound S F hF star hdegree hformal
  have hr := S.transpose.mulVecLin.finrank_range_add_finrank_ker
  change S.transpose.rank + Module.finrank ℝ S.transpose.mulVecLin.ker =
    Module.finrank ℝ (Fin (Fintype.card (RetainedSpecialName protectedNames erased s)) → ℝ) at hr
  rw [Matrix.rank_transpose, Module.finrank_fin_fun] at hr
  have hrn : S.rank ≤ n := by simpa only [Fintype.card_fin] using S.rank_le_card_width
  have hi := retainedScoreName_count protectedNames erased s
  omega

/-- The joint square-root loss fits the absolute budget for the raw rank test.
The relation N=q+2n-1 comes from the held-row inventory. All losses in
the pointwise theorem are inside the one numerical variable L. -/
theorem rawScoreCost_of_squared_loss {host q N L C : ℕ} (hhost : 80 ≤ host)
    (hinventory : N + 1 = q + 2 * host) (htail : 6400 * (C+1) ≤ host)
    (hloss : L ^ 2 ≤ C * host) :
    host + N + L ≤ q + (123*host + 39)/40 := by
  have hL := maskBudget_of_squared htail hloss
  omega

end SparseBudget

/-- The formal coefficient map on this actual sublist is injective, and
the fixed-plane sparse exclusion applies to every true row relation. -/
def SparseSpecialSynthesis {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (v Δ : ℕ) : Prop :=
  ∃ (F : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin v) (Fin v) ℝ) (star : Fin v → Finset (Fin v)),
    Function.Injective F ∧ (∀ i, (star i).card ≤ Δ + 1) ∧
    ∀ c ∈ S.transpose.mulVecLin.ker,
      (F c).IsSymm ∧ (F c).rank ≤ 2 ∧ ∀ i j, j ∉ star i → F c i j = 0

/-- C01 to C05 on the absolute tail. The material dimension alone enters
the threshold. For almost every common parameter, the actual C01
fixed-plane tests on the retained scores imply the raw spatial deletion
exclusion consumed by the master table. There is no projective witness
cover, prescribed rank table or manifold-dependent dimension bill in the
hypotheses. -/
theorem ae_rawDeletionExclusion_of_sparse_special {p n q v Δ C : ℕ} {X E N K L ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype N] [Fintype K] [Fintype L]
    (basis : Module.Basis ι ℝ E) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (pack : (Fin n → ℝ) →L[ℝ] OrdinaryBilinearForm E)
    (hinj : Function.Injective pack) (hsymm : ∀ z x y, pack z x y = pack z y x)
    (raw : (Fin p → ℝ) × X → N → ℝ × E)
    (old : X × (K → ℝ × E) → Fin q → Fin n → ℝ)
    (optional : X × (K → ℝ × E) → L → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hraw : ContDiffOn ℝ ∞ raw U)
    (O : Set (X × (K → ℝ × E))) (hO : IsOpen O)
    (hold : ContDiffOn ℝ ∞ old O) (hopt : ContDiffOn ℝ ∞ optional O)
    (hmap : ∀ z ∈ U, (z.2, specialJetReadout names (raw z)) ∈ O)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun a => raw (a, z.2)) z.1))
    (maxErased : ℕ) (htail : 6400 * (C+1) ≤ Module.finrank ℝ X)
    (hinventory : n + 1 = q + 2 * Module.finrank ℝ X)
    (hloss : (maxErased + 2 * (Δ+1)) ^ 2 ≤ C * Module.finrank ℝ X) :
    let k₀ := (123 * Module.finrank ℝ X + 39) / 40
    let input := fun z : (Fin p → ℝ) × X => (z.2, specialJetReadout names (raw z))
    ∀ᵐ a ∂(volume : Measure (Fin p → ℝ)),
      (∀ x : {x : X // (a, x) ∈ U}, ∀ e : Finset (Fin q), e.card ≤ maxErased →
        ∀ s : Finset L, s.card = k₀ →
          SparseSpecialSynthesis (Matrix.of (retainedSpecialScoreTable protectedNames e s
            (old (input (a, x.val))) (optional (input (a, x.val))))) v Δ) →
      RawDeletionExclusion (M := {x : X // (a, x) ∈ U})
        (fun x => actualRawHeldScore protectedNames names pack (raw (a, x.val)) (old (input (a, x.val))))
        (fun x i w => dotProduct (optional (input (a, x.val)) i) w) maxErased k₀ := by
  let k₀ := (123 * Module.finrank ℝ X + 39) / 40
  have hbudget := rawScoreCost_of_squared_loss (by omega : 80 ≤ Module.finrank ℝ X)
    hinventory htail hloss
  have hchosen := ae_rawDeletionExclusion_of_score_ranks basis protectedNames names pack hinj
    hsymm raw old optional U hU hraw O hO hold hopt hmap hsub maxErased k₀
  filter_upwards [hchosen] with a ha
  intro htest
  apply ha
  intro x e he s hs
  obtain ⟨F, star, hF, hdegree, hrel⟩ := htest x e he s hs
  apply rawScoreDimension_of_sparse_relations protectedNames e s _ F hF star hdegree hrel
  have hs' : s.card = (123 * Module.finrank ℝ X + 39) / 40 := hs
  omega

end CriticalEmbedding.Coefficients
