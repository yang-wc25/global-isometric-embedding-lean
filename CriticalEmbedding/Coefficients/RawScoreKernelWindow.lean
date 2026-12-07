import CriticalEmbedding.Coefficients.MaterialRawScores
import CriticalEmbedding.Coefficients.RewrittenIntegerWindow

/-!
# Actual relation windows for the C05 score election

The numerical open condition is a bound on the kernel of the actual
transpose score matrix. It does not assert that a formal coefficient
matrix continues to have rank at most two after changing the numerical
parameters. The real sparse test is used once, at the seed. Compactness
then preserves exactly the relation dimension needed by the raw score
projection, simultaneously for every allowed erased and optional list.

The final section applies this to the original affine material jets and
the genuine integer character covectors. Rowwise nonzero rescaling is
handled on the actual coefficient kernel.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients

open Set Matrix Function MeasureTheory Module Manifold Continuation CriticalEmbedding.Incidence
open scoped BigOperators Classical ContDiff Topology AtlasParameterInstances

section ActualBudget

/-- The host bill only uses the dimension of the actual relation space.
The same loss can therefore be retained on a numerical neighborhood. -/
theorem rawScoreDimension_of_relation_bound {q n host loss : ℕ} {J : Type*}
    (protectedNames erased : Finset (Fin q)) (s : Finset J)
    (S : Matrix (Fin (Fintype.card (RetainedSpecialName protectedNames erased s))) (Fin n) ℝ)
    (hrel : Module.finrank ℝ S.transpose.mulVecLin.ker ≤ loss)
    (hcost : host+n+erased.card+loss ≤ q+s.card) :
    host+(n-S.rank) ≤ Fintype.card (RetainedOrdinaryName protectedNames erased) := by
  have hr := S.transpose.mulVecLin.finrank_range_add_finrank_ker
  change S.transpose.rank + Module.finrank ℝ S.transpose.mulVecLin.ker =
    Module.finrank ℝ (Fin (Fintype.card (RetainedSpecialName protectedNames erased s)) → ℝ) at hr
  rw [Matrix.rank_transpose, Module.finrank_fin_fun] at hr
  have hn : S.rank ≤ n := by simpa only [Fintype.card_fin] using S.rank_le_card_width
  have hi := retainedScoreName_count protectedNames erased s
  omega

/-- The earlier rank-two certificate supplies a real relation bound at
the seed, without becoming a hypothesis at every nearby integer tuple. -/
theorem SparseSpecialSynthesis.relation_bound {m n v Δ : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} (h : SparseSpecialSynthesis S v Δ) :
    Module.finrank ℝ S.transpose.mulVecLin.ker ≤ 2*(Δ+1) := by
  obtain ⟨F,star,hF,hdegree,hformal⟩ := h
  exact sparseHeldRelationBound S F hF star hdegree hformal

/-- C05 projection using only the actual finite matrix relation bound.
The absolute numerical threshold is unchanged when loss=2(Δ+1). -/
theorem ae_rawDeletionExclusion_of_bounded_relations {p n q loss C : ℕ}
    {X E N K L ι : Type*}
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
    (hmap : ∀ z ∈ U, (z.2,specialJetReadout names (raw z)) ∈ O)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun a => raw (a,z.2)) z.1))
    (maxErased : ℕ) (htail : 6400*(C+1) ≤ Module.finrank ℝ X)
    (hinventory : n+1 = q+2*Module.finrank ℝ X)
    (hloss : (maxErased+loss)^2 ≤ C*Module.finrank ℝ X) :
    let k₀ := (123*Module.finrank ℝ X+39)/40
    let input := fun z : (Fin p → ℝ) × X => (z.2,specialJetReadout names (raw z))
    ∀ᵐ a ∂(volume : Measure (Fin p → ℝ)),
      (∀ x : {x : X // (a,x) ∈ U}, ∀ e : Finset (Fin q), e.card ≤ maxErased →
        ∀ s : Finset L, s.card = k₀ → Module.finrank ℝ
          (Matrix.of (retainedSpecialScoreTable protectedNames e s
            (old (input (a,x.val))) (optional (input (a,x.val))))).transpose.mulVecLin.ker ≤ loss) →
      RawDeletionExclusion (M := {x : X // (a,x) ∈ U})
        (fun x => actualRawHeldScore protectedNames names pack (raw (a,x.val)) (old (input (a,x.val))))
        (fun x i w => dotProduct (optional (input (a,x.val)) i) w) maxErased k₀ := by
  let k₀ := (123*Module.finrank ℝ X+39)/40
  have hbudget := rawScoreCost_of_squared_loss (by omega : 80 ≤ Module.finrank ℝ X)
    hinventory htail hloss
  have hchosen := ae_rawDeletionExclusion_of_score_ranks basis protectedNames names pack hinj
    hsymm raw old optional U hU hraw O hO hold hopt hmap hsub maxErased k₀
  filter_upwards [hchosen] with a ha
  intro htest
  apply ha
  intro x e he s hs
  apply rawScoreDimension_of_relation_bound protectedNames e s _ (htest x e he s hs)
  have hs' : s.card = (123*Module.finrank ℝ X+39)/40 := hs
  omega

end ActualBudget

section ScoreWindows

variable {P M A B : Type*} [PseudoMetricSpace P] [TopologicalSpace M]
  [Fintype A] [Fintype B]

/-- An upper bound for the relation dimension is an open condition on
the entries of a finite real matrix, including empty indexing types. -/
theorem isOpen_scoreTransposeKernelBound {Z : Type*} [TopologicalSpace Z]
    (S : Z → Matrix A B ℝ) (hS : ∀ i j, Continuous (fun z => S z i j)) (loss : ℕ) :
    IsOpen {z | Module.finrank ℝ (S z).transpose.mulVecLin.ker ≤ loss} := by
  let k := Fintype.card A-loss
  have count (z : Z) : (S z).rank+Module.finrank ℝ (S z).transpose.mulVecLin.ker =
      Fintype.card A := by
    have h := (S z).transpose.mulVecLin.finrank_range_add_finrank_ker
    change (S z).transpose.rank+Module.finrank ℝ (S z).transpose.mulVecLin.ker =
      Module.finrank ℝ (A → ℝ) at h
    simpa [Matrix.rank_transpose, Module.finrank_pi] using h
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change Module.finrank ℝ (S z).transpose.mulVecLin.ker ≤ loss at hz
  have hr : k ≤ (S z).rank := by
    have hc := count z
    change Fintype.card A-loss ≤ (S z).rank
    omega
  obtain ⟨i,j,hij⟩ := existsRectangularMinorOfLE (S z) hr
  have hs : Continuous S := continuous_pi fun i => continuous_pi fun j => hS i j
  have hopen : IsOpen {y | ((S y).submatrix i j).det ≠ 0} :=
    isOpen_ne_fun ((hs.matrix_submatrix i j).matrix_det) continuous_const
  apply Filter.mem_of_superset (hopen.mem_nhds hij)
  intro y hy
  have hminor := Matrix.rank_of_det_ne_zero hy
  rw [Fintype.card_fin] at hminor
  have hlower := hminor.symm.le.trans ((S y).rank_submatrix_le i j)
  have hc := count y
  change Module.finrank ℝ (S y).transpose.mulVecLin.ker ≤ loss
  dsimp [k] at hlower
  omega

/-- One numerical neighborhood preserves the actual coefficient kernel
bound at every point of a compact material set. -/
theorem compactScoreKernelWindow (S : P × M → Matrix A B ℝ)
    (hS : ∀ i j, Continuous (fun z => S z i j)) (K : Set M) (hK : IsCompact K)
    (p₀ : P) (loss : ℕ)
    (hseed : ∀ x ∈ K, Module.finrank ℝ (S (p₀,x)).transpose.mulVecLin.ker ≤ loss) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x ∈ K,
      Module.finrank ℝ (S (p,x)).transpose.mulVecLin.ker ≤ loss := by
  let U := {z : P × M | Module.finrank ℝ (S z).transpose.mulVecLin.ker ≤ loss}
  have hU : IsOpen U := isOpen_scoreTransposeKernelBound S hS loss
  obtain ⟨δ,hδ,hball⟩ := compactChartParameterNeighborhood K hK (fun _ : Unit => U)
    (fun _ => hU) p₀ (fun _ x hx => hseed x hx)
  refine ⟨Metric.ball p₀ δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,?_⟩
  intro p hp x hx
  exact hball () ⟨Metric.ball_subset_closedBall hp,hx⟩

variable {q n : ℕ} {J : Type*} [Fintype J]

/-- The retained table is assembled from the actual old and optional
score vectors. Dependence between rows is retained in this construction. -/
theorem retainedSpecialScoreTable_continuous {Z : Type*} [TopologicalSpace Z]
    (protectedNames erased : Finset (Fin q)) (s : Finset J)
    (old : Z → Fin q → Fin n → ℝ) (optional : Z → J → Fin n → ℝ)
    (hold : ∀ i j, Continuous (fun z => old z i j))
    (hopt : ∀ i j, Continuous (fun z => optional z i j))
    (a : Fin (Fintype.card (RetainedSpecialName protectedNames erased s))) (j : Fin n) :
    Continuous (fun z => retainedSpecialScoreTable protectedNames erased s (old z) (optional z) a j) := by
  cases h : (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm a with
  | inl i => simpa only [retainedSpecialScoreTable,h,Sum.elim_inl] using hold i.val j
  | inr i => simpa only [retainedSpecialScoreTable,h,Sum.elim_inr] using hopt i.val j

/-- All allowed erasures and optional lists are a finite menu. One open
neighborhood therefore preserves the whole C05 relation bill. -/
theorem compactRetainedScoreKernelWindow (protectedNames : Finset (Fin q))
    (old : P × M → Fin q → Fin n → ℝ) (optional : P × M → J → Fin n → ℝ)
    (hold : ∀ i j, Continuous (fun z => old z i j))
    (hopt : ∀ i j, Continuous (fun z => optional z i j))
    (K : Set M) (hK : IsCompact K) (p₀ : P) (maxErased count loss : ℕ)
    (hseed : ∀ x ∈ K, ∀ e : Finset (Fin q), e.card ≤ maxErased →
      ∀ s : Finset J, s.card = count → Module.finrank ℝ
        (Matrix.of (retainedSpecialScoreTable protectedNames e s (old (p₀,x))
          (optional (p₀,x)))).transpose.mulVecLin.ker ≤ loss) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x ∈ K,
      ∀ e : Finset (Fin q), e.card ≤ maxErased → ∀ s : Finset J, s.card = count →
        Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable protectedNames e s
          (old (p,x)) (optional (p,x)))).transpose.mulVecLin.ker ≤ loss := by
  have each (e : Finset (Fin q)) (s : Finset J) : ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧
      ∀ p ∈ V, ∀ x ∈ K, e.card ≤ maxErased → s.card = count → Module.finrank ℝ
        (Matrix.of (retainedSpecialScoreTable protectedNames e s (old (p,x))
          (optional (p,x)))).transpose.mulVecLin.ker ≤ loss := by
    by_cases he : e.card ≤ maxErased
    · by_cases hs : s.card = count
      · obtain ⟨V,hV,hp,hbound⟩ := compactScoreKernelWindow
          (fun z : P × M => Matrix.of (retainedSpecialScoreTable protectedNames e s (old z) (optional z)))
          (retainedSpecialScoreTable_continuous protectedNames e s old optional hold hopt)
          K hK p₀ loss (fun x hx => hseed x hx e he s hs)
        exact ⟨V,hV,hp,fun p hp x hx _ _ => hbound p hp x hx⟩
      · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ _ _ h => (hs h).elim⟩
    · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ _ h _ => (he h).elim⟩
  choose V hV hp hbound using each
  refine ⟨⋂ e, ⋂ s, V e s,
    isOpen_iInter_of_finite (fun e => isOpen_iInter_of_finite (hV e)),
    mem_iInter.mpr (fun e => mem_iInter.mpr (hp e)),?_⟩
  intro p hp' x hx e he s hs
  exact hbound e s p (mem_iInter.mp (mem_iInter.mp hp' e) s) x hx he hs

end ScoreWindows

section RowScales

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The transpose matrix kernel is the actual row-relation kernel. -/
theorem scoreTransposeKernel_eq_rowRelations (S : Matrix A B ℝ) :
    S.transpose.mulVecLin.ker = (Fintype.linearCombination ℝ (fun i : A => S i)).ker := by
  ext u
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,Fintype.linearCombination_apply]
  have he : S.transpose.mulVec u = ∑ i : A, u i • S i := by
    funext j
    simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]

/-- Each row keeps its own nonzero scale. There is no common scale
assumption on the retained old rows and optional integer characters. -/
theorem scoreTransposeKernel_finrank_scale (S : Matrix A B ℝ) (s : A → ℝ) (hs : ∀ i, s i ≠ 0) :
    Module.finrank ℝ (Matrix.of (fun i j => s i*S i j)).transpose.mulVecLin.ker =
      Module.finrank ℝ S.transpose.mulVecLin.ker := by
  rw [scoreTransposeKernel_eq_rowRelations,scoreTransposeKernel_eq_rowRelations]
  exact scaledRowKernel_finrank s hs (fun i => S i)

end RowScales

section RetainedScales

/-- Restoring the different old and optional integer scales preserves
the relation dimension of every actual retained sublist. -/
theorem retainedScoreKernel_finrank_scale {q n : ℕ} {J : Type*}
    (protectedNames erased : Finset (Fin q)) (s : Finset J)
    (old : Fin q → Fin n → ℝ) (optional : J → Fin n → ℝ)
    (oldScale : Fin q → ℝ) (optionalScale : J → ℝ)
    (ho : ∀ i, oldScale i ≠ 0) (hp : ∀ i, optionalScale i ≠ 0) :
    Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable protectedNames erased s
      (fun i j => oldScale i*old i j) (fun i j => optionalScale i*optional i j))).transpose.mulVecLin.ker =
    Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable protectedNames erased s old optional)).transpose.mulVecLin.ker := by
  let scale (a : Fin (Fintype.card (RetainedSpecialName protectedNames erased s))) : ℝ :=
    Sum.elim (fun i : (protectedNames \ erased : Finset (Fin q)) => oldScale i.val)
      (fun i : s => optionalScale i.val) ((Fintype.equivFin _).symm a)
  have hscale (a) : scale a ≠ 0 := by
    cases h : (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm a with
    | inl i => simpa only [scale,h,Sum.elim_inl] using ho i.val
    | inr i => simpa only [scale,h,Sum.elim_inr] using hp i.val
  have heq : Matrix.of (retainedSpecialScoreTable protectedNames erased s
      (fun i j => oldScale i*old i j) (fun i j => optionalScale i*optional i j)) =
      Matrix.of (fun a j => scale a*retainedSpecialScoreTable protectedNames erased s old optional a j) := by
    ext a j
    cases h : (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm a with
    | inl i => simp only [retainedSpecialScoreTable,Matrix.of_apply,scale,h,Sum.elim_inl]
    | inr i => simp only [retainedSpecialScoreTable,Matrix.of_apply,scale,h,Sum.elim_inr]
  rw [heq]
  exact scoreTransposeKernel_finrank_scale _ scale hscale

end RetainedScales

section MaterialSquares

variable {Z P M J : Type*} [TopologicalSpace Z] [PseudoMetricSpace P] [TopologicalSpace M]
  [Fintype J] {n q : ℕ}

/-- Actual square scores are continuous in their covector entries. -/
theorem continuous_materialSquareRow (α : Z → Fin n → ℝ) (hα : Continuous α)
    (j : Fin ((n+1).choose 2)) : Continuous (fun z => materialSquareRow (α z) j) := by
  change Continuous (fun z => materialStress n (Pi.single j 1) (α z) (α z))
  exact ((materialStress n (Pi.single j 1)).continuous.comp hα).clm_apply hα

theorem materialSquareRow_const_mul (s : ℝ) (α : Fin n → ℝ) :
    materialSquareRow (s • α) = s^2 • materialSquareRow α := by
  funext j
  simp only [materialSquareRow,map_smul,ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A compact numerical window for the real squares of the same actual
covectors. The input bound is needed only at the single seed tuple. -/
theorem compactRetainedMaterialSquareWindow (protectedNames : Finset (Fin q))
    (oldFirst : P × M → Fin q → Fin n → ℝ) (optionalFirst : P × M → J → Fin n → ℝ)
    (hold : ∀ i j, Continuous (fun z => oldFirst z i j))
    (hopt : ∀ i j, Continuous (fun z => optionalFirst z i j))
    (K : Set M) (hK : IsCompact K) (p₀ : P) (maxErased count loss : ℕ)
    (hseed : ∀ x ∈ K, ∀ e : Finset (Fin q), e.card ≤ maxErased →
      ∀ s : Finset J, s.card = count → Module.finrank ℝ
        (Matrix.of (retainedSpecialScoreTable protectedNames e s
          (fun i => materialSquareRow (oldFirst (p₀,x) i))
          (fun i => materialSquareRow (optionalFirst (p₀,x) i)))).transpose.mulVecLin.ker ≤ loss) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x ∈ K,
      ∀ e : Finset (Fin q), e.card ≤ maxErased → ∀ s : Finset J, s.card = count →
        Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable protectedNames e s
          (fun i => materialSquareRow (oldFirst (p,x) i))
          (fun i => materialSquareRow (optionalFirst (p,x) i)))).transpose.mulVecLin.ker ≤ loss := by
  exact compactRetainedScoreKernelWindow protectedNames _ _
    (fun i j => continuous_materialSquareRow _ (continuous_pi (hold i)) j)
    (fun i j => continuous_materialSquareRow _ (continuous_pi (hopt i)) j)
    K hK p₀ maxErased count loss hseed

end MaterialSquares

section AffineMaterial

variable {E H M N K R L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype K] [Fintype R] [Fintype L] {n p q : ℕ}

/-- The stable C05 certificate reads the actual protected and optional
scores in each original material chart. -/
def AffineChartRelationTest (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (c : M) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix L R ℤ) (reg : R → K)
    (old : E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ)
    (loss maxErased : ℕ) (t : Fin p → ℝ) : Prop :=
  ∀ x : (extChartAt I c).target, ∀ e : Finset (Fin q), e.card ≤ maxErased →
    ∀ s : Finset L, s.card = (123*n+39)/40 →
      let jets := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,x.val))
      Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable protectedNames e s
        (old (x.val,jets)) (optionalCharacterRows chars reg jets))).transpose.mulVecLin.ker ≤ loss

theorem AffineChartSparseTest.relations {v Δ maxErased : ℕ}
    {A : FiniteJetAtlas I M} {coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N}
    {f₀ : N → M → ℝ} {b : Module.Basis (Fin n) ℝ E} {c : M}
    {protectedNames : Finset (Fin q)} {names : K ⊕ OrdinaryScoreName protectedNames ↪ N}
    {chars : Matrix L R ℤ} {reg : R → K}
    {old : E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ} {t : Fin p → ℝ}
    (h : AffineChartSparseTest A coords f₀ b c protectedNames names chars reg old v Δ maxErased t) :
    AffineChartRelationTest A coords f₀ b c protectedNames names chars reg old (2*(Δ+1)) maxErased t := by
  intro x e he s hs
  exact (h x e he s hs).relation_bound

/-- The actual affine family gives a common raw election in all material
charts using the stable relation certificate, without reimposing a formal
rank-two assertion on the chosen integer coefficients. -/
theorem ae_affineAtlasRawDeletion_of_relation_bounds {C loss maxErased : ℕ}
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix L R ℤ) (reg : R → K)
    (old : A.centers → E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ)
    (O : A.centers → Set (E × (K → ℝ × (Fin n → ℝ)))) (hO : ∀ c, IsOpen (O c))
    (hold : ∀ c, ContDiffOn ℝ ∞ (old c) (O c))
    (hdom : ∀ (c : A.centers) (t : Fin p → ℝ) (x : E), x ∈ (extChartAt I c.val).target →
      (x,specialJetReadout names (affineMaterialReadings A coords f₀ b c.val (t,x))) ∈ O c)
    (hq : q = (n-1).choose 2) (htail : 6400*(C+1) ≤ n)
    (hloss : (maxErased+loss)^2 ≤ C*n) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ c : A.centers,
      AffineChartRelationTest A coords f₀ b c.val protectedNames names chars reg (old c) loss maxErased t →
      AffineChartRawDeletion A coords f₀ b c.val protectedNames names chars reg (old c) maxErased t := by
  have hdim : Module.finrank ℝ E = n := by
    simpa only [Module.finrank_fin_fun] using b.equivFun.finrank_eq
  have hinventory : (n+1).choose 2+1 = q+2*Module.finrank ℝ E := by
    rw [hq,hdim]
    exact stressHeldCount (by omega)
  apply ae_all_iff.mpr
  intro c
  let e := extChartAt I c.val
  let U := (univ : Set (Fin p → ℝ)) ×ˢ e.target
  let raw := affineMaterialReadings A coords f₀ b c.val
  have hreg := affineMaterialReadings_regular A coords f₀ hf b c.val
  have hopt : ContDiffOn ℝ ∞ (fun z : E × (K → ℝ × (Fin n → ℝ)) =>
      optionalCharacterRows chars reg z.2) (O c) :=
    ((contDiff_optionalCharacterRows chars reg).comp contDiff_snd).contDiffOn
  have hchosen := ae_rawDeletionExclusion_of_bounded_relations (loss := loss)
    (Pi.basisFun ℝ (Fin n)) protectedNames names (materialStress n) (materialStress_injective n)
    (fun _ => materialStress_symm _) raw (old c) _ U
    (isOpen_univ.prod (isOpen_extChartAt_target (I := I) c.val)) hreg.1
    (O c) (hO c) (hold c) hopt (fun z hz => hdom c z.1 z.2 hz.2) hreg.2 maxErased
    (by simpa only [hdim] using htail) hinventory (by simpa only [hdim] using hloss)
  filter_upwards [hchosen] with t ht
  intro htest
  have hraw := ht (by
    intro x erased he s hs
    exact htest ⟨x.val,x.property.2⟩ erased he s (by simpa only [hdim] using hs))
  intro x erased he s hs w ho hr
  exact hraw ⟨x.val,⟨mem_univ _,x.property⟩⟩ erased he s
    (by simpa only [hdim] using hs) w ho hr

/-- A countable numerical library is fixed before the common raw draw.
Its actual relation windows may then be intersected with other strict
material windows at that draw. -/
theorem ae_countableAffineRawDeletion_of_relations {T : Type*} [Countable T]
    {C loss maxErased : ℕ} (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : T → Matrix L R ℤ) (reg : R → K)
    (old : T → A.centers → E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ)
    (O : T → A.centers → Set (E × (K → ℝ × (Fin n → ℝ))))
    (hO : ∀ i c, IsOpen (O i c)) (hold : ∀ i c, ContDiffOn ℝ ∞ (old i c) (O i c))
    (hdom : ∀ i (c : A.centers) (t : Fin p → ℝ) (x : E), x ∈ (extChartAt I c.val).target →
      (x,specialJetReadout names (affineMaterialReadings A coords f₀ b c.val (t,x))) ∈ O i c)
    (hq : q = (n-1).choose 2) (htail : 6400*(C+1) ≤ n) (hloss : (maxErased+loss)^2 ≤ C*n) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ i : T, ∀ c : A.centers,
      AffineChartRelationTest A coords f₀ b c.val protectedNames names (chars i) reg (old i c)
        loss maxErased t →
      AffineChartRawDeletion A coords f₀ b c.val protectedNames names (chars i) reg (old i c) maxErased t := by
  apply ae_all_iff.mpr
  intro i
  exact ae_affineAtlasRawDeletion_of_relation_bounds A coords f₀ hf b protectedNames names (chars i) reg
    (old i) (O i) (hO i) (hold i) (hdom i) hq htail hloss

end AffineMaterial

#print axioms rawScoreDimension_of_relation_bound
#print axioms compactRetainedMaterialSquareWindow
#print axioms ae_countableAffineRawDeletion_of_relations

end CriticalEmbedding.Coefficients
