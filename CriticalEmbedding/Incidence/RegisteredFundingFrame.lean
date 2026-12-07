import CriticalEmbedding.Incidence.FundedSparseInventory

/-!
# The physical funded frame in the registered raw-jet election

Old line readings use the numerical old register, the two sets of paid
coordinates use their own master registers, and old points, unrelated
isolates and every fallback read their independent raw scalar columns.
The rectangular and symmetric tests below use these same raw jets, with
only a finite relabelling of the named physical coordinates.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.PhysicalRegister

open Function Matrix Set MeasureTheory Manifold MasterGroup BaselineBlocks FundedBaseline
  SharpBaseline FundedGraph FundedInventory RegisteredShort OldRows OldClassification
  CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators Topology ContDiff AtlasParameterInstances

variable {n q m p v a : ℕ} {I J K L A O Q T : Type*}

abbrev Bank (n : ℕ) := Vertices (Fin (count n)) (Quints n) (Triples n)
abbrev Free (n : ℕ) (I : Type*) := RetainedPlanePoint n ⊕ OldIsolates I (Quints n) (Triples n)

/-- The canonical channel order of the same physical vertices, including
the separate fallback for each possibly disabled paid name. -/
def channel : PhysicalVertices n I ≃ RegisteredNames (OldLine n) (Bank n) (Bank n) (Free n I) where
  toFun
    | .inl (.inl l) => .inl l
    | .inl (.inr j) => .inr (.inr (.inr j))
    | .inr (a,j) => if a = 0 then .inr (.inl j) else .inr (.inr (.inl j))
  invFun
    | .inl l => .inl (.inl l)
    | .inr (.inl j) => .inr (0,j)
    | .inr (.inr (.inl j)) => .inr (1,j)
    | .inr (.inr (.inr j)) => .inl (.inr j)
  left_inv := by
    rintro ((l | j) | ⟨a,j⟩)
    · rfl
    · rfl
    · fin_cases a <;> rfl
  right_inv := by rintro (l | (a | (b | j))) <;> rfl

section Transport

variable {C B V : Type*} [Fintype V] [Fintype B]

/-- Matrix congruence commutes with changing the labels of both the
formal matrix and the physical first frame. -/
theorem congruence_reindex (e : B ≃ V) (P : Matrix C V ℝ) (D : Matrix V V ℝ) :
    P.submatrix id e * D.submatrix e e * (P.submatrix id e).transpose = P*D*P.transpose := by
  change P.submatrix id e * D.submatrix e e * P.transpose.submatrix e id = _
  rw [Matrix.submatrix_mul_equiv P D id e e,Matrix.submatrix_mul_equiv (P*D) P.transpose id e id]
  rfl

theorem columns_reindex (e : B ≃ V) (D : Matrix V V ℝ) :
    columnSet (D.submatrix e e) = e ⁻¹' columnSet D := by
  ext i
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨e.symm j,by simpa [Matrix.submatrix_apply] using hj⟩

/-- Transport of the supported material first kernel as a linear
equivalence, with the exact preimage of the given support. -/
def kernelEquiv (e : B ≃ V) (P : Matrix C V ℝ) (S : Set V) :
    Funded.supportedFirstKernel P S ≃ₗ[ℝ] Funded.supportedFirstKernel (P.submatrix id e) (e ⁻¹' S) where
  toFun u := ⟨fun i => u.val (e i),by
    refine ⟨?_,fun i hi => u.property.2 (e i) hi⟩
    funext i
    exact (e.sum_comp (fun j => P i j * u.val j)).trans (congrFun u.property.1 i)⟩
  invFun z := ⟨fun j => z.val (e.symm j),by
    refine ⟨?_,?_⟩
    · funext a
      have h := e.sum_comp (fun j => P a j * z.val (e.symm j))
      simp only [Equiv.symm_apply_apply] at h
      exact h.symm.trans (congrFun z.property.1 a)
    · intro j hj
      apply z.property.2
      simpa only [Set.mem_preimage,Equiv.apply_symm_apply] using hj⟩
  left_inv u := by ext j; simp
  right_inv u := by ext i; simp
  map_add' u z := by ext i; rfl
  map_smul' c u := by ext i; rfl

theorem kernel_union_finrank (e : B ≃ V) (P : Matrix C V ℝ) (D F : Matrix V V ℝ) :
    Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D ∪ columnSet F)) =
      Module.finrank ℝ (Funded.supportedFirstKernel (P.submatrix id e)
        (columnSet (D.submatrix e e) ∪ columnSet (F.submatrix e e))) := by
  rw [columns_reindex,columns_reindex]
  exact (kernelEquiv e P (columnSet D ∪ columnSet F)).finrank_eq

end Transport

abbrev Cells (n : ℕ) (L R U : Type*) := RegisterCells (OldLine n) U (Bank n) L (Bank n) R
abbrev RawNames (n : ℕ) (I L R U : Type*) := RegisteredInputs L R U (Free n I)

variable {R U : Type*}

section Reading

variable [Fintype L] [Fintype R] [Fintype U]

/-- Actual elementary material firsts in the original physical labels. -/
def frame (w : Cells n L R U → ℝ) (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (α : RawNames n I L R U → Fin a → ℝ) : Matrix (Fin a) (PhysicalVertices n I) ℝ :=
  fun s i => registerSynthesis oL oR (fun j t => w (.inl (j,t))) (fun j t => w (.inr (.inl (j,t))))
    (fun j t => w (.inr (.inr (j,t)))) α (channel i) s

@[simp] theorem frame_independent (w : Cells n L R U → ℝ) (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (α : RawNames n I L R U → Fin a → ℝ) (j : Free n I) :
    (frame w oL oR α).col (.inl (.inr j)) = α (.inr (.inr (.inr j))) := rfl

/-- Filter the actual column support of a formal relation to one named
bank, retaining exactly the same vertices used by the numerical minors. -/
def bankList [Fintype I] (D : Matrix (PhysicalVertices n I) (PhysicalVertices n I) ℝ) (a : Fin 2) : Finset (Bank n) :=
  Finset.univ.filter fun j => (Sum.inr (a,j) : PhysicalVertices n I) ∈ columnSet D

private theorem mem_bankList [Fintype I] (D : Matrix (PhysicalVertices n I) (PhysicalVertices n I) ℝ) (a : Fin 2) (j : Bank n) :
    j ∈ bankList D a ↔ (Sum.inr (a,j) : PhysicalVertices n I) ∈ columnSet D := by simp [bankList]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _

theorem bankList_card [Fintype I] (D : Matrix (PhysicalVertices n I) (PhysicalVertices n I) ℝ) (a : Fin 2) :
    (bankList D a).card ≤ (columns D).card := by
  let emb : Bank n ↪ PhysicalVertices n I := ⟨fun j => .inr (a,j),fun i j he => congrArg Prod.snd (Sum.inr.inj he)⟩
  have hs : (bankList D a).map emb ⊆ columns D := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact (mem_columns D _).mpr ((mem_bankList D a i).mp hi)
  simpa only [Finset.card_map] using Finset.card_le_card hs

private theorem bankColumns_of_native [Fintype I] (P : Matrix (Fin a) (PhysicalVertices n I) ℝ)
    (D : Matrix (PhysicalVertices n I) (PhysicalVertices n I) ℝ) (b : Fin 2)
    (h : LinearIndependent ℝ (fun j : bankList D b => P.col (Sum.inr (b,j.val)))) :
    LinearIndependent ℝ (fun j : {i // i ∈ columnSet D ∧ tag i = some b} => P.col j.val) := by
  have lift (j : {i : PhysicalVertices n I // i ∈ columnSet D ∧ tag i = some b}) : ∃ i : bankList D b, Sum.inr (b,i.val) = j.val := by
    obtain ⟨j,hs,ht⟩ := j
    rcases j with o | ⟨b',i⟩
    · simp [tag] at ht
    · have hb : b' = b := Option.some.inj ht
      subst b'
      exact ⟨⟨i,(mem_bankList D b i).mpr hs⟩,rfl⟩
  choose f hf using lift
  have hinj : Injective f := by
    intro i j e
    exact Subtype.ext ((hf i).symm.trans ((congrArg (fun k : bankList D b => (Sum.inr (b,k.val) : PhysicalVertices n I)) e).trans (hf j)))
  simpa only [Function.comp_def,hf] using h.comp f hinj

/-- An enabled type carries its real full-rank basic map. The elected
numerical minors on both banks then give precisely the column test used
in baseline classification, in the actual labels of that same table. -/
theorem enabled_columns [Fintype I] {K : ℕ} (w : Cells n L R U → ℝ) (hw : SmallRegisterRanks (J := Free n I) K w)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ) (α : RawNames n I L R U → Fin a → ℝ)
    (D : Matrix (PhysicalVertices n I) (PhysicalVertices n I) ℝ) (hcard : (columns D).card ≤ K)
    (enabled : Fin 2 → Prop)
    (hL : enabled 0 → (Matrix.of fun s (l : L) => α (.inl l) s).rank = Fintype.card L)
    (hR : enabled 1 → (Matrix.of fun s (r : R) => α (.inr (.inl r)) s).rank = Fintype.card R) :
    ∀ b, enabled b → LinearIndependent ℝ (fun j : {i // i ∈ columnSet D ∧ tag i = some b} => (frame w oL oR α).col j.val) := by
  let S₀ := bankList D 0
  let S₁ := bankList D 1
  have hnum := bank_numerics w hw S₀ S₁ ((bankList_card D 0).trans hcard) ((bankList_card D 1).trans hcard)
  have hc := true_bank_columns w oL oR α S₀ S₁
  intro b he
  apply bankColumns_of_native
  fin_cases b
  · exact hc.1 hnum.1 (hL he)
  · exact hc.2 hnum.2 (hR he)

end Reading

private theorem actual_combination_zero {Z : Type*} [Fintype Z] (P : Matrix (Fin n) Z ℝ)
    (B : Fin q → Matrix Z Z ℝ) (t : Fin q → ℝ) (null : combination (actualRows P B) t=0) :
    evaluate P (combination B t)=0 := by
  simpa only [actualRows,evaluate,combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using null

section MarkedTables

/-- The data of one actual M1 combination, including its independent
material mark, pulse, both angles and the eventually elected code. -/
structure Mark (n q : ℕ) (hn : 0 < n) (I : Type*) where
  enabled : Fin 2 → Prop
  shift : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ
  shift_ne_zero : ∀ j, shift j ≠ 0
  name : Fin q ≃ FullPositions n hn I
  receiver : Fin q → Fin 2
  pulse : Fin q → ℝ
  amplitude : Fin q → ℝ
  strength : ℝ
  character : Matrix (Fin (count n)) (Fin (colors n)) ℝ
  code : Fin q → Fin (colors n) → ℝ
  angle₁ : Fin 2 → Fin (count n) → ℝ
  angle₂ : Fin 2 → Fin (count n) → ℝ
  relation : Fin q → ℝ

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

def Mark.table [Fintype I] {hn : 0 < n} (mark : Mark n q hn I)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) : Matrix (PhysicalVertices n I) (PhysicalVertices n I) ℝ :=
  tableFormal layout mark.enabled (old mark.shift) (fallback mark.shift) mark.name mark.receiver
    mark.pulse mark.amplitude mark.strength mark.character mark.code mark.angle₁ mark.angle₂ mark.relation

/-- Specialization to a baseline relation, with identity pulse and zero
master strength. The finite representation agrees entrywise with the
unmodified physical baseline. -/
def baselineMark [Fintype I] {hn : 0 < n} (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ i, c i ≠ 0)
    (name : Fin q ≃ FullPositions n hn I) (t : Fin q → ℝ) : Mark n q hn I where
  enabled := enabled
  shift := c
  shift_ne_zero := hc
  name := name
  receiver := fun _ => 0
  pulse := fun _ => 1
  amplitude := 0
  strength := 0
  character := 0
  code := 0
  angle₁ := 0
  angle₂ := 0
  relation := t

theorem baselineMark_table [Fintype I] {hn : 0 < n} (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ i, c i ≠ 0)
    (name : Fin q ≃ FullPositions n hn I) (t : Fin q → ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) :
    (baselineMark enabled c hc name t).table layout = combination (fundedSquares layout enabled c name) t := by
  have zeroEntry (i : Fin (count n)) (j : Fin (colors n)) :
      (0 : Matrix (Fin (count n)) (Fin (colors n)) ℝ) i j=0 := rfl
  simp [baselineMark,Mark.table,tableFormal,fundedSquares,combination,Matrix.mulVec,dotProduct,
    zeroEntry,Matrix.zero_apply,Pi.zero_apply]
  all_goals
    refine (congrArg (fun Z => _ + Z) ?_).trans (add_zero _)
    refine (congrArg₂ (·+·) ?_ ?_).trans (add_zero 0)
    all_goals
      apply Finset.sum_eq_zero
      intro g _
      refine (congrArg (fun c : ℝ => c • _) ?_).trans (zero_smul _ _)
      apply Finset.sum_eq_zero
      intro i _
      exact zero_mul _

end MarkedTables

section Affine

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {model : ModelWithCorners ℝ E H} [model.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold model ∞ M]
  [Fintype I] [Fintype L] [Fintype R] [Fintype U] [Fintype N]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

/-- The genuine scalar jets on the fixed smaller affine-polynomial chart,
before applying the numerical register rows. -/
def rawAt (A : FiniteJetAtlas model M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (names : RawNames n I L R U ↪ N)
    (c : M) (z : (Fin p → ℝ) × E) : RawNames n I L R U → Fin n → ℝ :=
  affineRestrictedElementaryReadings A f₀ b names (Equiv.refl (Fin n)).toEmbedding c (coords z.1,z.2)

theorem physical_order (w : Cells n L R U → ℝ) (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (e : Fin v ≃ PhysicalVertices n I) (A : FiniteJetAtlas model M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (names : RawNames n I L R U ↪ N) (c : M) (z : (Fin p → ℝ) × E) :
    Matrix.of (affineRegisteredPlaneTable A coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c (e.trans channel) oL oR w z) =
      (frame w oL oR (rawAt A coords f₀ b names c z)).submatrix id e := by
  ext i j
  let oU : Matrix (OldLine n) U ℝ := Matrix.of fun j t => w (.inl (j,t))
  let left : Matrix (Bank n) L ℝ := Matrix.of fun j t => w (.inr (.inl (j,t)))
  let right : Matrix (Bank n) R ℝ := Matrix.of fun j t => w (.inr (.inr (j,t)))
  exact congrArg (fun F : RegisteredNames (OldLine n) (Bank n) (Bank n) (Free n I) → Fin n → ℝ => F (channel (e j)) i)
    (registeredSampleMap_apply oL oR oU left right (rawAt A coords f₀ b names c z))

/-- The bounded sparse rank and union-kernel election directly on pairs
of actual funded matrices. Row labels, support graph, symmetry and the
two congruences are all transported here. No external graph presentation
or matrix equality is needed from the consumer. -/
theorem ae_funded_bounded_null_pair {k : ℕ} (hn : 9 ≤ n)
    (w : Cells n L R U → ℝ) (hw : SmallRegisterRanks (J := Free n I) k w)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ) (e : Fin v ≃ PhysicalVertices n I)
    (hfee : (absoluteBoundedSparseGramFee 846).choose ≤ n) (ha : n-2 ≤ a)
    (hK : 10000*(extendedDegree (oldDegree n)+1) ≤ k) (hsize : 2*k ≤ n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a i, l a i ≠ 0) (hr : ∀ a i, r a i ≠ 0)
    (A : FiniteJetAtlas model M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff model 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I L R U ↪ N) (plane : Fin a ↪ Fin n) (c : M) :
    let pos : 0 < n := by omega
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∀ᵐ z ∂(volume : Measure (Fin p → ℝ)), ∀ x ∈ (extChartAt model c).target,
      let P := frame w oL oR (rawAt A coords f₀ b names c (z,x))
      ∀ (s t : Mark n q pos I),
        let D := s.table layout
        let F := t.table layout
        D.rank ≤ 10000 → F.rank ≤ 10000 → evaluate P D = 0 → evaluate P F = 0 →
        D.rank ≤ 2 ∧ F.rank ≤ 2 ∧ Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D ∪ columnSet F)) ≤ 1 := by
  intro pos layout
  obtain ⟨star,_,hdeg,hmarks⟩ := retained_gram_graph (q := q) pos e l r hl hr
  let Δ := extendedDegree (oldDegree n)
  have habs : Δ ≤ 846*(Nat.sqrt n+1) := (Nat.le_succ Δ).trans (closed_star_846 hn)
  have h := ae_bounded_sparse_null_pair w hw oL oR (e.trans channel) hfee ha habs hK hsize star hdeg
    A coords f₀ hf b names plane c
  filter_upwards [h] with z hz
  intro x hx P s t D F hrD hrF hPD hPF
  have marked (s : Mark n q pos I) :
      ((s.table layout).submatrix e e).IsSymm ∧
        ∀ i j, j ∉ star i → (s.table layout).submatrix e e i j = 0 :=
    hmarks s.enabled s.shift s.shift_ne_zero s.name s.receiver s.pulse s.amplitude s.strength s.character
      s.code s.angle₁ s.angle₂ s.relation
  have hr₁ : (D.submatrix e e).rank = D.rank := D.rank_submatrix e e
  have hr₂ : (F.submatrix e e).rank = F.rank := F.rank_submatrix e e
  have hh := hz x hx
  rw [physical_order] at hh
  obtain ⟨hs₁,hs₂,hker⟩ := hh (D.submatrix e e) (F.submatrix e e) (marked s).1 (marked t).1
    (hr₁.le.trans hrD) (hr₂.le.trans hrF) (marked s).2 (marked t).2
    ((congruence_reindex e P D).trans hPD) ((congruence_reindex e P F).trans hPF)
  exact ⟨hr₁.symm.le.trans hs₁,hr₂.symm.le.trans hs₂,(kernel_union_finrank e P D F).le.trans hker⟩

/-- All physical lower-rank and short-kernel inputs to the retained
baseline exit on the same affine choice. The separate unbounded-rank
sparse exclusion enters only as the remaining rank-above-10000 test.
An enabled bank is checked on its two genuine raw basic maps. -/
theorem ae_physical_baseline_exit {k : ℕ} (hn : 9 ≤ n)
    (w : Cells n L R U → ℝ) (hw : SmallRegisterRanks (J := Free n I) k w)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ) (e : Fin v ≃ PhysicalVertices n I)
    (hfee : (absoluteBoundedSparseGramFee 846).choose ≤ n) (ha : n-2 ≤ a)
    (hK : 10000*(extendedDegree (oldDegree n)+1) ≤ k) (hsize : 2*k ≤ n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a i, l a i ≠ 0) (hr : ∀ a i, r a i ≠ 0)
    (A : FiniteJetAtlas model M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff model 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I L R U ↪ N) (plane : Fin a ↪ Fin n) (c : M) :
    let pos : 0 < n := by omega
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∀ᵐ z ∂(volume : Measure (Fin p → ℝ)), ∀ x ∈ (extChartAt model c).target,
      let α := rawAt A coords f₀ b names c (z,x)
      let P := frame w oL oR α
      ∀ (enabled : Fin 2 → Prop) (c₀ : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ),
        (∀ j, c₀ j ≠ 0) → ∀ name : Fin q ≃ FullPositions n pos I,
        let B := fundedSquares layout enabled c₀ name
        let rows := actualRows P B
        let shifts := inverseShifts (O := OldIsolates I (Quints n) (Triples n)) c₀
        (∀ t, combination rows t = 0 → (combination B t).rank ≤ 10000) →
        (∀ j, Issued shifts j → flagReading shifts j (P.submatrix id Sum.inl) ≠ 0) →
        (enabled 0 → (Matrix.of fun i (l : L) => α (.inl l) i).rank = Fintype.card L) →
        (enabled 1 → (Matrix.of fun i (r : R) => α (.inr (.inl r)) i).rank = Fintype.card R) →
        BaselineCorankAtMostOne rows ∧
          (∀ t, t ≠ 0 → combination rows t = 0 →
            JointDetector.ShortWitness (siteColorBound (oldDegree n)) (fun a j => P a (e j))) := by
  intro pos layout
  filter_upwards [ae_funded_bounded_null_pair (q := q) hn w hw oL oR e hfee ha hK hsize l r hl hr
    A coords f₀ hf b names plane c] with z hz
  intro x hx α P enabled c₀ hc name B rows shifts hhigh hflag hbase₀ hbase₁
  let S := fun t => columnSet (combination B t)
  have mat (t : Fin q → ℝ) (ht : combination rows t = 0) : evaluate P (combination B t) = 0 :=
    actual_combination_zero (Z := PhysicalVertices n I) P B t ht
  have pair (t s : Fin q → ℝ) (ht : combination rows t = 0) (hs : combination rows s = 0) :
      (combination B t).rank ≤ 2 ∧ (combination B s).rank ≤ 2 ∧
      Module.finrank ℝ (Funded.supportedFirstKernel P (S t ∪ S s)) ≤ 1 := by
    let t' := baselineMark enabled c₀ hc name t
    let s' := baselineMark enabled c₀ hc name s
    have hnoise := hz x hx t' s'
    have ht' : t'.table layout = combination B t := baselineMark_table _ _ _ _ _ _
    have hs' : s'.table layout = combination B s := baselineMark_table _ _ _ _ _ _
    rw [ht',hs'] at hnoise
    exact hnoise (hhigh t ht) (hhigh s hs) (mat t ht) (mat s hs)
  have hrank (t : Fin q → ℝ) (ht : combination rows t = 0) : (combination B t).rank ≤ 2 := (pair t t ht ht).1
  apply retained_baseline_exit pos layout enabled c₀ hc name e P hrank
    (fun t s ht hs _ _ => (pair t s ht hs).2.2) hflag
  intro t hnull _
  let D := combination B t
  let inc := fun (j : OldLine n) (p : RetainedPlanePoint n) => p ∈ oldRetainedLines n pos j
  let stars : PhysicalVertices n I → Finset (PhysicalVertices n I) := fullStar (oldStar inc) layout
  let Δ := extendedDegree (oldDegree n)
  have hstar (i : PhysicalVertices n I) : (stars i).card ≤ Δ+1 :=
    (named_fullStar_card (Δ := oldDegree n) (fun j => (oldLineDegree pos j).le) (oldPointDegree_le pos) l r hl hr i).trans (Nat.le_succ Δ)
  have hsym : D.IsSymm := by
    let s := baselineMark enabled c₀ hc name t
    have h := actual_table_symm layout s.enabled (old s.shift) (fallback s.shift) s.name s.receiver s.pulse s.amplitude
      s.strength s.character s.code s.angle₁ s.angle₂ s.relation
    change (s.table layout).IsSymm at h
    rwa [show s.table layout = D from baselineMark_table _ _ _ _ _ _] at h
  have hcD := columns_card D hsym stars (baseline_supported layout enabled c₀ hc name t) hstar
  have h₂ : D.rank*(Δ+1) ≤ 2*(Δ+1) := Nat.mul_le_mul_right _ (hrank t hnull)
  have hk : (columns D).card ≤ k := hcD.trans (h₂.trans (by omega))
  exact enabled_columns w hw oL oR α D hk enabled hbase₀ hbase₁

end Affine

/-- The one absolute threshold pays both the purchased sparse fee and
the size of the shared minor and rectangular families at their actual
degree, uniformly in all scalar fields and material manifolds. -/
theorem exists_bounded_frame_tail :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 9 ≤ n ∧ (absoluteBoundedSparseGramFee 846).choose ≤ n ∧
      2*(10000*(extendedDegree (oldDegree n)+1)) ≤ n := by
  obtain ⟨b,hb⟩ := inertiaSquareRootReserve (10000*846)
  refine ⟨max 9 (max b (absoluteBoundedSparseGramFee 846).choose),?_⟩
  intro n hn
  have hn₉ : 9 ≤ n := (Nat.le_max_left _ _).trans hn
  have hm := (Nat.le_max_right _ _).trans hn
  let degree := extendedDegree (oldDegree n)+1
  let S := Nat.sqrt n+1
  have scaled : 10000*degree ≤ (10000*846)*S := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 10000 (closed_star_846 hn₉)
  have he := hb n ((Nat.le_max_left _ _).trans hm) (10000*degree) scaled
  have reserve (s t : ℕ) : 2*t ≤ 80*(1+s+2*t) := by omega
  exact ⟨hn₉,(Nat.le_max_right _ _).trans hm,(reserve S (10000*degree)).trans he⟩

/-- To supply the remaining high-rank input it suffices to exclude large
genuine-support nulls on the full source and small genuine-support
rank-above-10000 nulls on one actual sample plane. No unrelated count
is imposed on matrices before their measured relation has been named. -/
theorem remaining_high_from_plane {Z : Type*} [Fintype Z] (P : Matrix (Fin n) Z ℝ) (plane : Fin a ↪ Fin n)
    (B : Fin q → Matrix Z Z ℝ) (ordinary : Finset (Fin q))
    (hlarge : ∀ t, 3*n < unrelatedCount ordinary t → evaluate P (combination B t) ≠ 0)
    (hsmall : ∀ t, unrelatedCount ordinary t ≤ 3*n → 10000 < (combination B t).rank →
      evaluate (P.submatrix plane id) (combination B t) ≠ 0) :
    ∀ t, combination (actualRows P B) t = 0 → (combination B t).rank ≤ 10000 := by
  intro t ht
  let D := combination B t
  have hz : evaluate P D = 0 := actual_combination_zero P B t ht
  have hs : unrelatedCount ordinary t ≤ 3*n := by by_contra! h; exact hlarge t h hz
  by_contra! h
  apply hsmall t hs h
  have hplane : evaluate (P.submatrix plane id) D = (evaluate P D).submatrix plane plane := by
    change P.submatrix plane (Equiv.refl Z) * D.submatrix (Equiv.refl Z) (Equiv.refl Z) *
      P.transpose.submatrix (Equiv.refl Z) plane = (P*D*P.transpose).submatrix plane plane
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rw [hplane,hz]
  rfl

end CriticalEmbedding.Incidence.PhysicalRegister
