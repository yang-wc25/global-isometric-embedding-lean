import CriticalEmbedding.Coefficients.SparseGramWitness
import CriticalEmbedding.Coefficients.Continuation.IndependentFirstBlocks
import CriticalEmbedding.Coefficients.Continuation.FullSparkDensity

/-!
# Elementary firsts in the old and two master registers

An old reading may mix both master inputs and its unused coordinates.
Master readings are evaluated first, then the old contribution from these
same chosen inputs is subtracted and the unused register supplies exactly
the difference. The ordinary point and isolate names have their own inputs.
Only entries on the nominated sparse stars have to be prescribed.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Manifold CriticalEmbedding.Incidence Continuation
open scoped Classical Topology ContDiff AtlasParameterInstances

/-- Order of raw names: first master, second master, unused public axes,
then independent point/ordinary/fallback fields. -/
abbrev RegisteredInputs (L R U J : Type*) := L ⊕ (R ⊕ (U ⊕ J))

/-- Order of elementary firsts in the sparse table. -/
abbrev RegisteredNames (O A B J : Type*) := O ⊕ (A ⊕ (B ⊕ J))

section Algebra

variable {K O A B L R U J : Type*} [Field K] [Fintype L] [Fintype R] [Fintype U]

/-- The two master matrices are on disjoint registers. The old matrix is
given in its three corresponding column blocks, and may use all of them. -/
def registerSynthesis {d : ℕ}
    (oL : Matrix O L K) (oR : Matrix O R K) (oU : Matrix O U K)
    (left : Matrix A L K) (right : Matrix B R K)
    (α : RegisteredInputs L R U J → Fin d → K) :
    RegisteredNames O A B J → Fin d → K :=
  let x : Matrix L (Fin d) K := fun j => α (Sum.inl j)
  let y : Matrix R (Fin d) K := fun j => α (Sum.inr (Sum.inl j))
  let u : Matrix U (Fin d) K := fun j => α (Sum.inr (Sum.inr (Sum.inl j)))
  Sum.elim (oL*x + oR*y + oU*u)
    (Sum.elim (left*x) (Sum.elim (right*y) (fun j => α (Sum.inr (Sum.inr (Sum.inr j))))))

theorem fillRegister {V N : Type*} [Fintype V] [Fintype N] {d : ℕ}
    (P : Matrix N V K) (hP : P.rank = Fintype.card N) (Z : Matrix N (Fin d) K) :
    ∃ X : Matrix V (Fin d) K, P*X = Z := by
  classical
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hP
  choose c hc using fun j : Fin d => hs (Z.col j)
  refine ⟨fun k j => c j k, ?_⟩
  ext i j
  exact congrFun (hc j) i

/-- A concrete square minor on the selected columns supplies all row
readings, including when the selected name list is shorter than a full
register. -/
theorem fullSelectedRowRank {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    (P : Matrix I V K) (j : I ↪ V) (hp : (P.submatrix id j).det ≠ 0) :
    P.rank = Fintype.card I := by
  have hfull := Matrix.rank_of_det_ne_zero hp
  exact le_antisymm P.rank_le_card_height (hfull.symm.le.trans (P.rank_submatrix_le id j))

variable [Fintype O] [Fintype A] [Fintype B]

/-- The three small numerical rank tests suffice on the specified old
and master rows. Unlisted rows do not get an independent choice. -/
theorem registerSynthesis_freeOn {d : ℕ}
    (oL : Matrix O L K) (oR : Matrix O R K) (oU : Matrix O U K)
    (left : Matrix A L K) (right : Matrix B R K)
    (used : Finset (RegisteredNames O A B J))
    (ho : (oU.submatrix (fun i : {i : O // Sum.inl i ∈ used} => i.val) id).rank =
      Fintype.card {i : O // Sum.inl i ∈ used})
    (hl : (left.submatrix (fun i : {i : A // Sum.inr (Sum.inl i) ∈ used} => i.val) id).rank =
      Fintype.card {i : A // Sum.inr (Sum.inl i) ∈ used})
    (hr : (right.submatrix (fun i : {i : B // Sum.inr (Sum.inr (Sum.inl i)) ∈ used} => i.val) id).rank =
      Fintype.card {i : B // Sum.inr (Sum.inr (Sum.inl i)) ∈ used})
    (Z : RegisteredNames O A B J → Fin d → K) :
    ∃ α : RegisteredInputs L R U J → Fin d → K, ∀ i ∈ used,
      registerSynthesis oL oR oU left right α i = Z i := by
  classical
  let SO := {i : O // Sum.inl i ∈ used}
  let SL := {i : A // Sum.inr (Sum.inl i) ∈ used}
  let SR := {i : B // Sum.inr (Sum.inr (Sum.inl i)) ∈ used}
  obtain ⟨x, hx⟩ := fillRegister (left.submatrix (Subtype.val : SL → A) id) hl
    (fun i : SL => Z (Sum.inr (Sum.inl i.val)))
  obtain ⟨y, hy⟩ := fillRegister (right.submatrix (Subtype.val : SR → B) id) hr
    (fun i : SR => Z (Sum.inr (Sum.inr (Sum.inl i.val))))
  let spill := oL*x + oR*y
  obtain ⟨u, hu⟩ := fillRegister (oU.submatrix (Subtype.val : SO → O) id) ho
    (fun i : SO => Z (Sum.inl i.val) - spill i.val)
  let α : RegisteredInputs L R U J → Fin d → K :=
    Sum.elim x (Sum.elim y (Sum.elim u (fun j => Z (Sum.inr (Sum.inr (Sum.inr j))))))
  refine ⟨α, ?_⟩
  rintro (i | (i | (i | j))) hi
  · funext k
    have h := congrFun (congrFun hu (⟨i,hi⟩ : SO)) k
    change (oU*u) i k = Z (Sum.inl i) k - spill i k at h
    change spill i k + (oU*u) i k = Z (Sum.inl i) k
    rw [h]
    abel
  · exact congrFun hx (⟨i,hi⟩ : SL)
  · exact congrFun hy (⟨i,hi⟩ : SR)
  · rfl

end Algebra

section Differential

variable {O A B L R U J : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J]

private def synthesisEntry {I Z : Type*} [Fintype I] [Fintype Z] (a : ℕ) (w : I → ℝ)
    (f : I → Z) (k : Fin a) : (Z → Fin a → ℝ) →L[ℝ] ℝ :=
  ∑ j, w j • (ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj (f j))

private theorem synthesisEntry_apply {I Z : Type*} [Fintype I] [Fintype Z]
    {a : ℕ} (w : I → ℝ) (f : I → Z) (k : Fin a) (x : Z → Fin a → ℝ) :
    synthesisEntry a w f k x = ∑ j, w j * x (f j) k := by
  simp [synthesisEntry, ContinuousLinearMap.sum_apply, smul_eq_mul]

/-- Evaluating the fixed numerical readings is continuous linear in the
whole array of true elementary firsts. -/
def registeredSampleMap (a : ℕ) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (oU : Matrix O U ℝ) (left : Matrix A L ℝ) (right : Matrix B R ℝ) :
    (RegisteredInputs L R U J → Fin a → ℝ) →L[ℝ] (RegisteredNames O A B J → Fin a → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
    Sum.elim (fun o => synthesisEntry a (oL o) Sum.inl k +
        synthesisEntry a (oR o) (fun j => Sum.inr (Sum.inl j)) k +
        synthesisEntry a (oU o) (fun j => Sum.inr (Sum.inr (Sum.inl j))) k)
      (Sum.elim (fun l => synthesisEntry a (left l) Sum.inl k)
        (Sum.elim (fun r => synthesisEntry a (right r) (fun j => Sum.inr (Sum.inl j)) k)
          (fun j => (ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
            (ContinuousLinearMap.proj (Sum.inr (Sum.inr (Sum.inr j))))))) i

theorem registeredSampleMap_apply {a : ℕ} (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (oU : Matrix O U ℝ) (left : Matrix A L ℝ) (right : Matrix B R ℝ)
    (x : RegisteredInputs L R U J → Fin a → ℝ) :
    registeredSampleMap a oL oR oU left right x = registerSynthesis oL oR oU left right x := by
  funext i k
  rcases i with o | (l | (r | j)) <;>
    simp [registeredSampleMap, registerSynthesis, synthesisEntry_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply] <;> rfl

/-- Place the true registered columns in the sparse matrix's own name
order. This is only a permutation of names and a transpose of coordinates. -/
def registeredMaterialOrder {a v : ℕ}
    (e : Fin v ≃ RegisteredNames O A B J) :
    (RegisteredNames O A B J → Fin a → ℝ) →L[ℝ] RectBlock a v :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (e j))

/-- The three genuine small-register ranks and one raw first-jet submersion
supply exactly the variations on the old/master/independent names used by
the sparse witness. The differentiated output is the original effective
frame of that same witness. -/
theorem registeredSparseFrame_submersive {a v r : ℕ} {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (u : SparseWitnessCoordinates ℝ star i z) (e : Fin v ≃ RegisteredNames O A B J)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (oU : Matrix O U ℝ)
    (left : Matrix A L ℝ) (right : Matrix B R ℝ)
    (raw : T → RegisteredInputs L R U J → Fin a → ℝ) (t : T)
    (hdiff : DifferentiableAt ℝ raw t) (hsub : Function.Surjective (fderiv ℝ raw t))
    (hp : ((sparseWitnessRows star i z u).submatrix id i).det ≠ 0)
    (ho : let S := (Finset.univ.biUnion fun q => star (i q)).map e.toEmbedding
          (oU.submatrix (fun j : {j : O // Sum.inl j ∈ S} => j.val) id).rank =
            Fintype.card {j : O // Sum.inl j ∈ S})
    (hl : let S := (Finset.univ.biUnion fun q => star (i q)).map e.toEmbedding
          (left.submatrix (fun j : {j : A // Sum.inr (Sum.inl j) ∈ S} => j.val) id).rank =
            Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S})
    (hr : let S := (Finset.univ.biUnion fun q => star (i q)).map e.toEmbedding
          (right.submatrix (fun j : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S} => j.val) id).rank =
            Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) :
    Function.Surjective (fderiv ℝ
      (fun x => effectiveSampleRead (sparseWitnessRows star i z u)
        (fun k j => registerSynthesis oL oR oU left right (raw x) (e j) k)) t) := by
  let S := (Finset.univ.biUnion fun q => star (i q)).map e.toEmbedding
  let C := (registeredMaterialOrder (a := a) e).comp (registeredSampleMap a oL oR oU left right)
  let sample := fun x => C (raw x)
  have heq : (fun x k j => registerSynthesis oL oR oU left right (raw x) (e j) k) = sample := by
    funext x k j
    exact (congrFun (congrFun (registeredSampleMap_apply oL oR oU left right (raw x)) (e j)) k).symm
  let G : RectBlock a v →L[ℝ] RectBlock a r := effectiveSampleRead (sparseWitnessRows star i z u)
  have hout : (fun x => G (fun k j => registerSynthesis oL oR oU left right (raw x) (e j) k)) =
      (fun x => G (sample x)) := funext fun x => congrArg G (congrFun heq x)
  change Function.Surjective (fderiv ℝ (fun x => G (fun k j => registerSynthesis oL oR oU left right (raw x) (e j) k)) t)
  rw [hout]
  apply surjective_effectiveSparseFrame_fderiv star i z u sample t
    (C.differentiableAt.comp t hdiff) hp
  intro H
  let Z : RegisteredNames O A B J → Fin a → ℝ := fun j k => H k (e.symm j)
  obtain ⟨Y, hY⟩ := registerSynthesis_freeOn oL oR oU left right S ho hl hr Z
  obtain ⟨v₀,hv⟩ := hsub Y
  refine ⟨v₀, ?_⟩
  intro k j hj
  have hchain := (C.hasFDerivAt.comp t hdiff.hasFDerivAt).fderiv
  change fderiv ℝ ((fun y => C y) ∘ raw) t v₀ k j = H k j
  rw [hchain]
  change registeredSampleMap a oL oR oU left right (fderiv ℝ raw t v₀) (e j) k = H k j
  rw [hv, registeredSampleMap_apply]
  have hh := congrFun (hY (e j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)) k
  simpa only [Z, e.symm_apply_apply] using hh

end Differential

section NumericalElection

variable {C T : Type*} [Fintype C] [Fintype T]

/-- The numerical slots can be shared by different minor tests. In a
single minor each table cell still corresponds to a distinct raw scalar. -/
def registerMinor {k : ℕ} (cell : Fin k × Fin k ↪ C) (w : C → ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun i j => w (cell (i,j))

theorem isOpen_registerMinor {k : ℕ} (cell : Fin k × Fin k ↪ C) :
    IsOpen {w : C → ℝ | (registerMinor cell w).det ≠ 0} := by
  apply isOpen_ne_fun _ continuous_const
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j => continuous_apply (cell (i,j))

theorem dense_registerMinor {k : ℕ} (cell : Fin k × Fin k ↪ C) :
    Dense {w : C → ℝ | (registerMinor cell w).det ≠ 0} := by
  classical
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨w,hw⟩
  let δ : Fin k × Fin k → ℝ := fun z => if z.1 = z.2 then 1 else 0
  let d := Function.extend cell δ (fun _ : C => (0 : ℝ))
  have hd (i j : Fin k) : d (cell (i,j)) = δ (i,j) := cell.injective.extend_apply δ _ (i,j)
  let f : ℝ → C → ℝ := fun t => w + t • d
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  let M := -(registerMinor cell w)
  have he (t : ℝ) : registerMinor cell (f t) = Matrix.scalar (Fin k) t - M := by
    ext i j
    change w (cell (i,j)) + t*d (cell (i,j)) =
      Matrix.scalar (Fin k) t i j - -w (cell (i,j))
    rw [hd, Matrix.scalar_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [δ, h, add_comm]
  have hfinite : Set.Finite {t : ℝ | M.charpoly.IsRoot t} :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic M).ne_zero
  have hroot : Dense ({t : ℝ | M.charpoly.IsRoot t}ᶜ : Set ℝ) := by
    rw [Set.compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite hfinite
  have hzero : (0 : ℝ) ∈ f ⁻¹' V := by
    change f 0 ∈ V
    simpa [f] using hw
  obtain ⟨t,htV,ht⟩ := hroot.inter_open_nonempty (f ⁻¹' V) (hV.preimage hf) ⟨0,hzero⟩
  refine ⟨f t,htV,?_⟩
  change (registerMinor cell (f t)).det ≠ 0
  rw [he, ← Matrix.eval_charpoly]
  exact ht

/-- One dense open numerical election for all the designated minors in
all public registers, allowing varying sizes and shared numerical rows. -/
theorem registerMinorsOpenDense (k : T → ℕ) (cell : ∀ τ : T, Fin (k τ) × Fin (k τ) ↪ C) :
    IsOpen {w : C → ℝ | ∀ τ, (registerMinor (cell τ) w).det ≠ 0} ∧
    Dense {w : C → ℝ | ∀ τ, (registerMinor (cell τ) w).det ≠ 0} := by
  classical
  let S (τ : T) := {w : C → ℝ | (registerMinor (cell τ) w).det ≠ 0}
  have he : {w : C → ℝ | ∀ τ, (registerMinor (cell τ) w).det ≠ 0} = ⋂ τ, S τ := by
    ext w
    simp [S]
  rw [he]
  refine ⟨isOpen_iInter_of_finite (fun τ => isOpen_registerMinor (cell τ)), ?_⟩
  rw [← Set.sInter_range]
  exact (Set.finite_range S).dense_sInter
    (Set.forall_mem_range.mpr fun τ => isOpen_registerMinor (cell τ))
    (Set.forall_mem_range.mpr fun τ => dense_registerMinor (cell τ))

/-- Every nonempty open numerical window contains one choice meeting
all finite named minor requirements at once. -/
theorem exists_registerMinors (k : T → ℕ) (cell : ∀ τ : T, Fin (k τ) × Fin (k τ) ↪ C)
    (V : Set (C → ℝ)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, ∀ τ, (registerMinor (cell τ) w).det ≠ 0 :=
  (registerMinorsOpenDense k cell).2.inter_open_nonempty V hV hne

/-- Three numerical tables in a single raw coordinate space. -/
abbrev RegisterCells (O U A L B R : Type*) := (O × U) ⊕ ((A × L) ⊕ (B × R))

/-- A finite library of sublists may use competing minors in the same
table. Every requested sublist obtains full row rank provided it fits in
its own register. All three row matrices come from one numerical tuple. -/
theorem electThreeRegisterRanks
    {O U A L B R T₀ T₁ T₂ : Type*}
    [Fintype O] [Fintype U] [Fintype A] [Fintype L] [Fintype B] [Fintype R]
    [Fintype T₀] [Fintype T₁] [Fintype T₂]
    (k₀ : T₀ → ℕ) (k₁ : T₁ → ℕ) (k₂ : T₂ → ℕ)
    (i₀ : ∀ t, Fin (k₀ t) ↪ O) (j₀ : ∀ t, Fin (k₀ t) ↪ U)
    (i₁ : ∀ t, Fin (k₁ t) ↪ A) (j₁ : ∀ t, Fin (k₁ t) ↪ L)
    (i₂ : ∀ t, Fin (k₂ t) ↪ B) (j₂ : ∀ t, Fin (k₂ t) ↪ R)
    (V : Set (RegisterCells O U A L B R → ℝ)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V,
      (∀ t, (Matrix.of fun s u => w (.inl (i₀ t s,u))).rank = k₀ t) ∧
      (∀ t, (Matrix.of fun s u => w (.inr (.inl (i₁ t s,u)))).rank = k₁ t) ∧
      (∀ t, (Matrix.of fun s u => w (.inr (.inr (i₂ t s,u)))).rank = k₂ t) := by
  classical
  let T := T₀ ⊕ (T₁ ⊕ T₂)
  let C := RegisterCells O U A L B R
  let k : T → ℕ := Sum.elim k₀ (Sum.elim k₁ k₂)
  let cell : (t : T) → Fin (k t) × Fin (k t) ↪ C
    | .inl t => ((i₀ t).prodMap (j₀ t)).trans Function.Embedding.inl
    | .inr (.inl t) => (((i₁ t).prodMap (j₁ t)).trans Function.Embedding.inl).trans
        Function.Embedding.inr
    | .inr (.inr t) => (((i₂ t).prodMap (j₂ t)).trans Function.Embedding.inr).trans
        Function.Embedding.inr
  obtain ⟨w,hw,hm⟩ := exists_registerMinors k cell V hV hne
  refine ⟨w,hw,?_,?_,?_⟩
  · intro t
    have h := fullSelectedRowRank
      (Matrix.of fun s u => w (.inl (i₀ t s,u))) (j₀ t) (hm (.inl t))
    exact h.trans (Fintype.card_fin (k₀ t))
  · intro t
    have h := fullSelectedRowRank
      (Matrix.of fun s u => w (.inr (.inl (i₁ t s,u)))) (j₁ t) (hm (.inr (.inl t)))
    exact h.trans (Fintype.card_fin (k₁ t))
  · intro t
    have h := fullSelectedRowRank
      (Matrix.of fun s u => w (.inr (.inr (i₂ t s,u)))) (j₂ t) (hm (.inr (.inr t)))
    exact h.trans (Fintype.card_fin (k₂ t))

end NumericalElection

section RawAffine

variable {E H M N S : Type*} {a n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype S]

/-- Restrict each independently named covector to selected material basis
vectors. The numerical directions are applied after this restriction. -/
def selectMaterialPlane (plane : Fin a ↪ Fin n) :
    (Fin n → S → ℝ) →L[ℝ] (S → Fin a → ℝ) :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (plane j))

theorem selectMaterialPlane_surjective (plane : Fin a ↪ Fin n) :
    Function.Surjective (selectMaterialPlane (S := S) plane) := by
  intro w
  refine ⟨fun i s => Function.extend plane (w s) (fun _ => 0) i, ?_⟩
  funext s j
  change Function.extend plane (w s) (fun _ : Fin n => (0 : ℝ)) (plane j) = w s j
  exact plane.injective.extend_apply (w s) (fun _ : Fin n => (0 : ℝ)) j

def affineRestrictedElementaryReadings (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (names : S ↪ N) (plane : Fin a ↪ Fin n)
    (c : M) (z : FiniteJetParameters A N × E) : S → Fin a → ℝ :=
  selectMaterialPlane plane (independentFirstReadout b names
    (affineGlobalChartJets A f₀ (extChartAt I c).symm z))

/-- The plane and the sublist of raw names are arbitrary; they use the
same finite-dimensional family of actual global scalar perturbations. -/
theorem affineRestrictedElementaryReadings_regular
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (names : S ↪ N) (plane : Fin a ↪ Fin n) (c : M) :
    let raw := affineRestrictedElementaryReadings A f₀ b names plane c
    ContDiffOn ℝ ∞ raw (univ ×ˢ (extChartAt I c).target) ∧
    ∀ t x, x ∈ (extChartAt I c).target →
      Function.Surjective (fderiv ℝ (fun q => raw (q,x)) t) := by
  let e := extChartAt I c
  let G := affineGlobalChartJets A f₀ e.symm
  let L := independentFirstReadout b names
  let P := selectMaterialPlane (S := S) plane
  have he := isOpen_extChartAt_target (I := I) c
  have hG := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target he (contMDiffOn_extChartAt_symm c)
  have hL := L.contDiff.comp_contDiffOn hG
  refine ⟨P.contDiff.comp_contDiffOn hL, ?_⟩
  intro t x hx
  have hd := (hL.contDiffAt ((isOpen_univ.prod he).mem_nhds
    (show (t,x) ∈ univ ×ˢ e.target from ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
  have hins : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => (q,x)) t :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have hslice := hd.comp t hins
  have hbase := surjective_fderiv_independentAffineFirsts A f₀ hf b names c (e.symm x)
      (e.map_target hx) t
  change Function.Surjective (fderiv ℝ (fun q => L (G (q,e (e.symm x)))) t) at hbase
  rw [e.right_inv hx] at hbase
  have hs : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => L (G (q,x))) t := hslice
  have hchain : HasFDerivAt (fun q : FiniteJetParameters A N => P (L (G (q,x))))
      (P.comp (fderiv ℝ (fun q : FiniteJetParameters A N => L (G (q,x))) t)) t :=
    P.hasFDerivAt.comp t hs.hasFDerivAt
  change Function.Surjective (fderiv ℝ (fun q : FiniteJetParameters A N => P (L (G (q,x)))) t)
  rw [hchain.fderiv]
  exact (selectMaterialPlane_surjective plane).comp hbase

variable {O A B L R U J : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J]

/-- The effective sparse frame on a fixed real plane for the affine
atlas perturbations, after a numerical election of the three restricted
row matrices. No independent variations of derived names are postulated. -/
theorem affineRegisteredSparseFrame_submersive {r v : ℕ}
    (atlas : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N)
    (plane : Fin a ↪ Fin n) (c : M) (x : E) (hx : x ∈ (extChartAt I c).target)
    (t : FiniteJetParameters atlas N)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (u : SparseWitnessCoordinates ℝ star i z) (e : Fin v ≃ RegisteredNames O A B J)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (oU : Matrix O U ℝ)
    (left : Matrix A L ℝ) (right : Matrix B R ℝ)
    (hp : ((sparseWitnessRows star i z u).submatrix id i).det ≠ 0)
    (ho : let S := (Finset.univ.biUnion fun q => star (i q)).map e.toEmbedding
          (oU.submatrix (fun j : {j : O // Sum.inl j ∈ S} => j.val) id).rank =
            Fintype.card {j : O // Sum.inl j ∈ S})
    (hl : let S := (Finset.univ.biUnion fun q => star (i q)).map e.toEmbedding
          (left.submatrix (fun j : {j : A // Sum.inr (Sum.inl j) ∈ S} => j.val) id).rank =
            Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S})
    (hr : let S := (Finset.univ.biUnion fun q => star (i q)).map e.toEmbedding
          (right.submatrix (fun j : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S} => j.val) id).rank =
            Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) :
    let raw := affineRestrictedElementaryReadings atlas f₀ b names plane c
    Function.Surjective (fderiv ℝ
      (fun q => effectiveSampleRead (sparseWitnessRows star i z u)
        (fun k j => registerSynthesis oL oR oU left right (raw (q,x)) (e j) k)) t) := by
  let raw := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let e₀ := extChartAt I c
  have hraw := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hdiff := (hraw.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds
      (show (t,x) ∈ univ ×ˢ e₀.target from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
  apply registeredSparseFrame_submersive star i z u e oL oR oU left right (fun q => raw (q,x)) t
  · have hins : DifferentiableAt ℝ (fun q : FiniteJetParameters atlas N => (q,x)) t :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
    have hslice := hdiff.comp t hins
    exact hslice
  · exact hraw.2 t x hx
  all_goals assumption

end RawAffine

end CriticalEmbedding.Coefficients
