import CriticalEmbedding.Coefficients.RewrittenBankCores

/-! Simultaneous variation of a frozen basic bank and the complementary
material columns of the old-edge rewrite, at a fixed numerical parameter. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort
  Incidence.LargeSupport Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Complement

variable {O A B U J V D S E H M : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype U] [Fintype J] [Fintype V] [Fintype D] [Fintype S] {n v s K p : ℕ}

def awayFromBank (a : Fin 2) : RegisteredNames O A B J → Prop
  | .inl _ => True
  | .inr (.inl _) => a ≠ 0
  | .inr (.inr (.inl _)) => a = 0
  | .inr (.inr (.inr _)) => True

/-- Rank loss is measured on the elementary register before its numerical
rows are sampled. The order is shared across all complementary sublists. -/
def frozenBasic (a : Fin 2) :
    (RegisteredInputs V V U J → Fin n → ℝ) →L[ℝ] RectBlock n (Fintype.card V) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (if a = 0 then Sum.inl ((Fintype.equivFin V).symm j)
        else Sum.inr (Sum.inl ((Fintype.equivFin V).symm j))))

private theorem fillWithFrozen {L : Type*} [Fintype L] (P : Matrix L V ℝ)
    (hp : P.rank = Fintype.card L) (Y : Matrix L (Fin n) ℝ) (F : Matrix V (Fin n) ℝ)
    (freeze : Prop) (he : freeze → IsEmpty L) :
    ∃ X : Matrix V (Fin n) ℝ, P*X = Y ∧ (freeze → X = F) := by
  by_cases h : freeze
  · refine ⟨F,?_,fun _ => rfl⟩
    ext j
    exact ((he h).false j).elim
  obtain ⟨X,hX⟩ := fillRegister P hp Y
  exact ⟨X,hX,fun hf => (h hf).elim⟩

/-- Prescribe all frozen elementary firsts simultaneously with every
column of a small complement. The unused register absorbs both old-row
contributions after the two basic registers have been filled. -/
theorem frozen_and_away_surjective (a : Fin 2) (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A V B V) (hw : smallNumericalRegisters (J := J) K w)
    (f : Fin s ↪ Fin v) (hs : s ≤ K) (ha : ∀ j, awayFromBank a (ord (f j))) :
    Surjective ((frozenBasic (n := n) (V := V) (U := U) (J := J) a).prod
      ((selectedComplementColumns f).comp (sparseFrame ord w))) := by
  classical
  let g := f.trans ord.toEmbedding
  let nodes := Finset.univ.map g
  obtain ⟨ho,hl,hr⟩ := hw nodes (by simpa [nodes] using hs)
  let OL : Matrix O V ℝ := fun i j => w (.inl (i,j))
  let OR : Matrix O V ℝ := fun i j => w (.inr (.inl (i,j)))
  let old : Matrix O U ℝ := fun i j => w (.inr (.inr (.inl (i,j))))
  let left : Matrix A V ℝ := fun i j => w (.inr (.inr (.inr (.inl (i,j)))))
  let right : Matrix B V ℝ := fun i j => w (.inr (.inr (.inr (.inr (i,j)))))
  let SO := {j : O // Sum.inl j ∈ nodes}
  let SL := {j : A // Sum.inr (Sum.inl j) ∈ nodes}
  let SR := {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ nodes}
  have hn j (h : j ∈ nodes) : awayFromBank a j := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp h
    exact ha k
  have hemptyL (h : a = 0) : IsEmpty SL := ⟨fun j => (hn _ j.property) h⟩
  have hemptyR (h : a ≠ 0) : IsEmpty SR := ⟨fun j => h (hn _ j.property)⟩
  rintro ⟨F,Y⟩
  let fix : Matrix V (Fin n) ℝ := fun i k => F k (Fintype.equivFin V i)
  let Z := Function.extend g (fun i k => Y k i) (fun _ => 0)
  obtain ⟨X,hX,hfixL⟩ := fillWithFrozen (left.submatrix (Subtype.val : SL → A) id) hl
    (fun j : SL => Z (.inr (.inl j.val))) fix (a = 0) hemptyL
  obtain ⟨Y',hY,hfixR⟩ := fillWithFrozen (right.submatrix (Subtype.val : SR → B) id) hr
    (fun j : SR => Z (.inr (.inr (.inl j.val)))) fix (a ≠ 0) hemptyR
  let spill := OL*X + OR*Y'
  obtain ⟨W,hW⟩ := fillRegister (old.submatrix (Subtype.val : SO → O) id) ho
    (fun j : SO => Z (.inl j.val) - spill j.val)
  let raw : RegisteredInputs V V U J → Fin n → ℝ :=
    Sum.elim X (Sum.elim Y' (Sum.elim W (fun j => Z (.inr (.inr (.inr j))))))
  have hZ : ∀ t ∈ nodes, registerSynthesis OL OR old left right raw t = Z t := by
    rintro (i | (i | (i | j))) hi
    · funext k
      have h := congrFun (congrFun hW (⟨i,hi⟩ : SO)) k
      change (old*W) i k = Z (Sum.inl i) k - spill i k at h
      change spill i k + (old*W) i k = Z (Sum.inl i) k
      rw [h]
      abel
    · exact congrFun hX (⟨i,hi⟩ : SL)
    · exact congrFun hY (⟨i,hi⟩ : SR)
    · rfl
  refine ⟨raw,Prod.ext ?_ ?_⟩
  · funext i j
    change raw (if a = 0 then Sum.inl ((Fintype.equivFin V).symm j)
      else Sum.inr (Sum.inl ((Fintype.equivFin V).symm j))) i = F i j
    by_cases h : a = 0
    · rw [if_pos h]
      change X ((Fintype.equivFin V).symm j) i = F i j
      rw [hfixL h]
      exact congrArg (F i) ((Fintype.equivFin V).apply_symm_apply j)
    · rw [if_neg h]
      change Y' ((Fintype.equivFin V).symm j) i = F i j
      rw [hfixR h]
      exact congrArg (F i) ((Fintype.equivFin V).apply_symm_apply j)
  · funext k j
    change registeredSampleMap n OL OR old left right raw (g j) k = Y k j
    rw [registeredSampleMap_apply]
    have hg : g j ∈ nodes := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact (congrFun (hZ _ hg) k).trans (congrFun (g.injective.extend_apply _ _ j) k)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The frozen rank and complementary sample are evaluated on the same
effective firsts in the same chart. Almost every original scalar parameter
works for both banks and all qualifying finite sublists. -/
theorem ae_frozen_complement_columns (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A V B V) (hw : smallNumericalRegisters (J := J) K w)
    (hsize : Fintype.card V + K ≤ n+1)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M)
    (act : S → Prop) (base : ScalarJets D E → S → E →L[ℝ] ℝ) (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs V V U J ↪ D ⊕ S) :
    let T := rewriteOpen (I := I) center act ρ
    let F := fixedFirsts atlas coords f₀ center act base ρ b names
    let P := fun z => Matrix.of (sparseFrame ord w (F z))
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ T, ∀ a : Fin 2,
      (Matrix.of (frozenBasic a (F (t,y)))).rank < Fintype.card V →
      ∀ Z : Finset (Fin v), Z.card ≤ K → (∀ j ∈ Z, awayFromBank a (ord j)) →
        ((P (t,y)).submatrix id (Subtype.val : Z → Fin v)).rank = Z.card := by
  classical
  intro T F P
  let Test := {z : Fin 2 × Finset (Fin v) // z.2.card ≤ K ∧ ∀ j ∈ z.2, awayFromBank z.1 (ord j)}
  let order (u : Test) : Fin u.val.2.card ≃ u.val.2 := Fintype.equivOfCardEq (by simp)
  let sel (u : Test) := (order u).toEmbedding.trans (Function.Embedding.subtype _)
  let read (u : Test) := (frozenBasic (n := n) (V := V) (U := U) (J := J) u.val.1).prod
    ((selectedComplementColumns (sel u)).comp (sparseFrame ord w))
  let bad (u : Test) := {z ∈ (univ : Set (Fin p → ℝ)) ×ˢ T |
    (Matrix.of (read u (F z)).1).rank < Fintype.card V ∧ (Matrix.of (read u (F z)).2).rank < u.val.2.card}
  obtain ⟨hT,hm,hder⟩ := fixedFirsts_regular atlas coords f₀ hf center act base hb ρ hρ b names
  have he : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hnull (u : Test) : volume (Prod.fst '' bad u) = 0 := by
    have hC := frozen_and_away_surjective (n := n) u.val.1 ord w hw (sel u) u.property.1
      (fun j => u.property.2 _ ((order u j).property))
    apply complementaryRankLoss_projection_null (univ ×ˢ T) (isOpen_univ.prod hT) (read u ∘ F)
      ((read u).contDiff.comp_contDiffOn hm) _ he.le (by have := u.property.1; omega)
    intro z hz
    have h := (hm.contDiffAt ((isOpen_univ.prod hT).mem_nhds hz)).differentiableAt (by simp)
    have hs : DifferentiableAt ℝ (fun t => F (t,z.2)) z.1 :=
      DifferentiableAt.comp (f := fun t : Fin p → ℝ => (t,z.2)) (g := F) z.1 h
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
    change Surjective (fderiv ℝ (read u ∘ fun t : Fin p → ℝ => F (t,z.2)) z.1)
    rw [((read u).hasFDerivAt.comp z.1 hs.hasFDerivAt).fderiv]
    exact hC.comp (hder z.1 z.2 hz.2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hnull)] with t ht
  intro y hy a ha Z hK hZ
  let u : Test := ⟨(a,Z),hK,hZ⟩
  let A₁ := (P (t,y)).submatrix id (Subtype.val : Z → Fin v)
  have hh : (Matrix.of (read u (F (t,y))).2).rank = A₁.rank := A₁.rank_submatrix (Equiv.refl _) (order u)
  have hle : A₁.rank ≤ Z.card := by simpa only [Fintype.card_coe] using A₁.rank_le_card_width
  apply le_antisymm hle
  apply le_of_not_gt
  intro hlt
  exact ht (mem_iUnion.mpr ⟨u,(t,y),⟨⟨mem_univ _,hy⟩,ha,hh.trans_lt hlt⟩,rfl⟩)

end Complement

section Physical

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {q n v p : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem padded_square_enumeration {A B : Type*} [Fintype B] {i₁ i₂ : Fintype A}
    (e : A ↪ B) {S T : Matrix A A ℝ} (same : S=T) :
    (letI : Fintype A := i₁; paddedSquare e S)=
      (letI : Fintype A := i₂; paddedSquare e T) := by
  cases Subsingleton.elim i₁ i₂
  cases same
  rfl

private theorem actual_zero_enumeration {A : Type*} {i₁ i₂ : Fintype A} {a q : ℕ}
    {P Q : Matrix (Fin a) A ℝ} {B D : Fin q → Matrix A A ℝ}
    (firsts : P=Q) (rows : B=D) (u : Fin q → ℝ) :
    combination (@actualRows A i₁ a q P B) u=0 ↔
      combination (@actualRows A i₂ a q Q D) u=0 := by
  cases Subsingleton.elim i₁ i₂
  cases firsts
  cases rows
  rfl

private theorem evaluate_zero_enumeration {A : Type*} {i₁ i₂ : Fintype A} {a : ℕ}
    {P Q : Matrix (Fin a) A ℝ} {S T : Matrix A A ℝ} (firsts : P=Q) (matrix : S=T) :
    (letI : Fintype A := i₁; evaluate P S=0) ↔
      (letI : Fintype A := i₂; evaluate Q T=0) := by
  cases Subsingleton.elim i₁ i₂
  cases firsts
  cases matrix
  rfl

private theorem square_rank_enumeration {A : Type*} {i₁ i₂ : Fintype A}
    {S T : Matrix A A ℝ} (matrix : S=T) :
    (letI : Fintype A := i₁; S.rank)=(letI : Fintype A := i₂; T.rank) := by
  cases Subsingleton.elim i₁ i₂
  cases matrix
  rfl

private theorem away_from_other_bank {W : Type*} (a d : Fin 2) (hne : d ≠ a) (k : Bank n) :
    awayFromBank a (channel (.inr (d,k) : PhysicalVertices n W)) := by
  fin_cases d <;> fin_cases a <;> simp_all [channel,awayFromBank]

/-- Removing the paid positions of one bank removes all its genuine
private and public columns. Old rows and fallback coordinates stay in
the complementary vertex set even after moving a line into the isolates. -/
theorem complement_column_zero (pos : 0 < n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (en : Fin 2 → Prop)
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (o : Option (OldLine n)) (a : Fin 2) (u : Fin q → ℝ) (hu : ∀ i ∈ fundedPositions name a, u i = 0) :
    let names := name.trans (fullEquiv o)
    let B := fundedSquares layout en (keptScale c o) names
    let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
    ∀ j : Bank n, (paddedSquare f (combination B u)).col (.inr (a,j)) = 0 := by
  intro names B f j
  let R := fun i : Fin q => Funded.covectorSquare
    (tableFirst layout en (old c) (fallback c) (ambientName o (names i)))
  have padded : paddedSquare f (combination B u) = combination R u :=
    (padded_square_enumeration f rfl).trans
      (padded_funded_combination (m := colors n) layout en c o names u)
  funext k
  change paddedSquare f (combination B u) k (.inr (a,j)) = 0
  apply (congrFun (congrFun padded k) (.inr (a,j))).trans
  change (∑ i, u i • R i) k (.inr (a,j)) = 0
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  cases h : name i with
  | inl oldName =>
    change u i * (_ * tableFirst layout en (old c) (fallback c) (ambientName o (names i)) (.inr (a,j))) = 0
    simp [names,h,fullEquiv,ambientName,Function.Embedding.sumMap,tableFirst]
  | inr paid =>
    obtain ⟨d,t⟩ := paid
    by_cases hd : d = a
    · subst d
      simp [hu i ⟨t,h⟩]
    · change u i * (_ * tableFirst layout en (old c) (fallback c) (ambientName o (names i)) (.inr (a,j))) = 0
      have he : ambientName o (names i) = .inr (d,t) := by simp [names,h,fullEquiv,ambientName,Function.Embedding.sumMap]
      simp [he,tableFirst,hd]

/-- Elimination on the actual graph of a marked old rewrite. The
support of the padded formal relation automatically avoids the frozen
bank, so only the conditional small complementary samples are used. -/
theorem complementary_reduced_zero (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) (a : Fin 2)
    (P : Matrix (Fin n) (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) ℝ)
    (u : Fin q → ℝ) (hu : ∀ i ∈ fundedPositions name a, u i = 0) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun d => namedLayout (count n) (colors n) (l d) (r d) (hl d) (hr d)
    let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
    let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
    let D := combination B u
    (∀ Z : Finset (Fin v), Z.card ≤ 2*(Δ+1) → (∀ j ∈ Z, awayFromBank a (channel (e j))) →
      ((P.submatrix id e).submatrix id (Subtype.val : Z → Fin v)).rank = Z.card) →
    D.rank ≤ 2 → evaluate (P.submatrix id f) D = 0 → u = 0 := by
  intro Δ layout B f D hreg hrank hzero
  let Y := paddedSquare f D
  let Z := Y.submatrix e e
  let support := Phase1Check.nonzeroColumns Z
  obtain ⟨whole,hdeg,hs,_⟩ := rewritten_row_graph hn pos e l r hl hr en c hc name o
  have registered : rewrittenRegisteredMatrix layout en c name o e u=Z := by
    unfold rewrittenRegisteredMatrix
    apply congrArg (fun H : Matrix (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) _ ℝ =>
      H.submatrix e e)
    exact padded_square_enumeration f rfl
  have hsym : Z.IsSymm := by rw [← registered]; exact (hs u).1
  have hsupport (i j : Fin v) (hj : j ∉ whole i) : Z i j=0 := by
    rw [← registered]
    exact (hs u).2 i j hj
  have hZrank : Z.rank ≤ 2 := (Y.rank_submatrix e e).le.trans ((paddedSquare_rank f D).le.trans hrank)
  have hcard : support.card ≤ 2*(Δ+1) :=
    (Phase1Check.nonzeroColumnCardBound Z hsym whole hsupport hdeg).trans (Nat.mul_le_mul_right _ hZrank)
  have haway (j : Fin v) (hj : j ∈ support) : awayFromBank a (channel (e j)) := by
    have nz : Z.col j ≠ 0 := (Finset.mem_filter.mp hj).2
    cases he : e j with
    | inl v₀ =>
      cases v₀ <;> trivial
    | inr pair =>
      obtain ⟨d,k⟩ := pair
      have hne : d ≠ a := by
        intro hda
        subst d
        apply nz
        have hcol := complement_column_zero pos layout en c name o a u hu k
        funext i
        change Y (e i) (e j) = 0
        rw [he]
        exact congrFun hcol (e i)
      exact away_from_other_bank a d hne k
  have hgram : (P.submatrix id e)*Z*(P.submatrix id e).transpose = 0 :=
    (congruence_reindex e P Y).trans ((evaluate_paddedSquare f P D).trans hzero)
  have hz : Z = 0 := sparseGram_injectiveOnSupport (P.submatrix id e) Z hsym support (by
    intro j hj
    by_contra h
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (hreg support hcard haway) hgram
  have hd : D = 0 := by
    ext i j
    have eq := congrFun (congrFun hz (e.symm (f i))) (e.symm (f j))
    simpa only [Z,Y,Matrix.submatrix_apply,Equiv.apply_symm_apply,paddedSquare_inside,Matrix.zero_apply] using eq
  apply fullTable_faithful layout en (keptScale c o) (fun j => hc (wholeEdge o j)) (name.trans (fullEquiv o))
  exact hd.trans (map_zero (combinationLinearMap B)).symm

private theorem independence_by_zero_extension {F : Type*} [AddCommGroup F] [Module ℝ F]
    (s : Set (Fin q)) (R : Fin q → F)
    (h : ∀ u : Fin q → ℝ, (∀ i ∈ s, u i = 0) → (∑ i, u i • R i) = 0 → u = 0) :
    LinearIndependent ℝ (fun j : {i : Fin q // i ∉ s} => R j.val) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz
  let u (i : Fin q) : ℝ := if hi : i ∈ s then 0 else z ⟨i,hi⟩
  have hu (i) (hi : i ∈ s) : u i = 0 := dif_pos hi
  have split := Fintype.sum_subtype_add_sum_subtype (fun i : Fin q => i ∉ s) (fun i => u i • R i)
  have hz' : (∑ i : {j : Fin q // j ∉ s}, u i.val • R i.val) = 0 := by
    have hv (i : {j : Fin q // j ∉ s}) : u i.val = z i := dif_neg i.property
    simpa only [hv] using hz
  have hrest : (∑ i : {j : Fin q // ¬ j ∉ s}, u i.val • R i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hu i.val (Classical.not_not.mp i.property),zero_smul]
  rw [hz',hrest,zero_add] at split
  have hall := h u hu split.symm
  intro i
  simpa only [u,dif_neg i.property,Pi.zero_apply] using congrFun hall i.val

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000 in
/-- At a loss of either raw basic bank the actual remaining scalar
squares are independent. The raw parameter is common to every mark,
every old active-line pattern and both banks. The row tests and long
support exclusion are the same tests used to obtain physical corank. -/
theorem ae_funded_complements_on_bankLoss (pos : 0 < n) (hn : 9 ≤ n)
    (hwidth : Fintype.card V + 2*(extendedDegree (oldDegree n)+1) ≤ n+1)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) w)
    (ρ : OldLine n → M → ℝ) (hρ : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j))
    (θ : Fin 2 → M → ℝ) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hpos : ∀ a x, 0 ≤ θ a x)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let raw := affineGlobalField atlas f₀ (coords t)
      let G := characterPhysicalFields w (fun i => raw (.inl i))
      let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
      let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
      ∀ sf, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
      ∀ center : atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source), ∀ a,
        x ∈ intrinsicBankLoss (I := I) pos raw a →
        programRowTests (I := I) pos l r hl hr c name w ρ θ raw x (materialChartBasis b hx) →
        (∀ u, 3*n < unrelatedCount (ordinarySlots name) u →
          (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) ≠ 0) →
        LinearIndependent ℝ (fun j : {i : Fin q // i ∉ fundedPositions name a} =>
          intrinsicScalarSquare (I := I) (F (name j.val)) x) := by
  classical
  let Δ := extendedDegree (oldDegree n)
  let e := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))).symm
  let ord := e.trans channel
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let g := physicalWeights (I₀ := I₀) (U := U) (V := V) (n := n)
  let act (o : Option (OldLine n)) (d : Fin 2 → Bool) := activeSupply (inc := oldIncidence pos)
    (Q := Quints n) (T := Triples n) o (fun a => d a = true)
  let cut := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) ρ θ
  have hs (i : Supplies pos) : ContDiff ℝ ∞ (fun J : ScalarJets (Original n I₀ V U) E => slotBase layout c g w J i) :=
    (slotBase_smooth layout c g physicalWeights_smooth i).comp (contDiff_const.prodMk contDiff_id)
  have hcut (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut i) := by
    rcases i with j | ⟨a,k⟩
    · exact hρ _
    · exact hθ _
  have hw' : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (2*(Δ+1)) w :=
    fun S h => hw S (by dsimp [Δ] at h; omega)
  let key := (atlas.centers × Option (OldLine n)) × (Fin 2 → Bool)
  let read (k : key) := fixedFirsts atlas coords f₀ (k.1.1 : M) (act k.1.2 k.2) (slotBase layout c g w) cut b names
  have hall (k : key) := ae_frozen_complement_columns ord w hw' hwidth atlas coords f₀ hf
    (k.1.1 : M) (act k.1.2 k.2) (slotBase layout c g w) hs cut hcut b names
  run_tac Lean.logInfo "complement common frozen tests"
  filter_upwards [ae_all_iff.mpr hall] with t ht
  intro raw G layout' F sf prog center x hx a hbank tests hlong
  let y := extChartAt I (center : M) x
  let β := materialChartBasis b hx
  let o := activeLine ρ x
  let en i := θ i x = 0
  let active := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun i => ¬ en i)
  let k : key := ((center,o),fun i => decide (¬ en i))
  have hact : act k.1.2 k.2 = active := by
    funext i
    rcases i with j | z
    · rfl
    · simp [k,act,active,activeSupply]
  have hy : y ∈ rewriteOpen (I := I) (center : M) (act k.1.2 k.2) cut := by
    rw [hact]
    exact activeSupply_at ρ θ hpos (center : M) x hx
  let α := rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _) (center : M) (t,y)
  let baseMat := Matrix.of fun i (j : V) => α (basicInput n I₀ U a j) i
  have hrawloss : baseMat.rank < Fintype.card V := (bankLoss_chart_iff pos atlas coords f₀ hf b (center : M) x hx t a).mp hbank
  have hsame : Matrix.of (frozenBasic a (read k (t,y))) = baseMat.submatrix id (Fintype.equivFin V).symm := by
    ext i j
    by_cases h : a = 0 <;> simp [frozenBasic,basicInput,baseMat,h] <;> rfl
  have hfreeze : (Matrix.of (frozenBasic a (read k (t,y)))).rank < Fintype.card V := by
    rw [hsame]
    exact (baseMat.rank_submatrix (Equiv.refl _) (Fintype.equivFin V).symm).trans_lt hrawloss
  run_tac Lean.logInfo "complement frozen bank identification"
  have hcolTest := ht k y hy a hfreeze
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let supply (j : Edge (oldIncidence pos)) := raw (.inr (.inl j))
  let bank (d : Fin 2) (j : PaidName (Quints n) (Triples n)) := raw (.inr (.inr (d,j)))
  let fields := rewrittenFundedFields layout (starFields o c G ρ supply) θ bank
  let P := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  let atoms := effectiveAtoms layout c (g w) ρ θ active raw
  let effective := characterPhysicalFields w (fun j => atoms (names j))
  let P₁ := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (effective i) x)
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  have hid := physical_effective_table pos atlas coords f₀ hf layout c w ρ θ hρ hθ active (center : M) t x hx b e
  have hsamp : realSparseMaterialColumns ord w (read k (t,y)) = P₁.submatrix id e := by
    dsimp only [read]
    rw [hact]
    exact hid
  have hsample (Z : Finset _) (hc' : Z.card ≤ 2*(Δ+1)) (ha : ∀ j ∈ Z, awayFromBank a (channel (e j))) :
      ((P₁.submatrix id e).submatrix id (Subtype.val : Z → _)).rank = Z.card := by
    rw [← hsamp]
    exact hcolTest Z hc' ha
  run_tac Lean.logInfo "complement physical sample identification"
  have hrw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hrw (.inl j))
  have col i (hi : live en i) : (P₁.submatrix id f).col i = P.col i := by
    have he := live_material_potentials pos w layout c ρ θ o en raw i hi
    exact congrArg (fun φ => fun j => intrinsicScalarFirst (I := I) φ x (β j)) he
  refine independence_by_zero_extension (fundedPositions name a)
    (fun i => intrinsicScalarSquare (I := I) (F (name i)) x) ?_
  intro u huv hsum
  let D := combination B u
  have sym : D.IsSymm := by
    ext i j
    change (∑ s,u s • B s) j i = (∑ s,u s • B s) i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => congrArg (fun m => u s*m) (mul_comm _ _)
  run_tac Lean.logInfo "complement supported symmetric relation"
  have physical := (scalar_square_relation layout c G ρ sf supply θ bank prog hG
    (fun i => hrw _) hθ (fun _ _ => hrw _) hpos name x β u).mp hsum
  have actual : combination (actualRows P B) u = 0 :=
    (actual_zero_enumeration rfl rfl u).mp physical
  have hzero : evaluate P D = 0 := by
    simpa only [D,evaluate,actualRows,combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using actual
  have hz : evaluate (P₁.submatrix id f) D = 0 :=
    (evaluate_on_columns _ _ D sym (fun i hi => col i (funded_columns_live layout en (keptScale c o)
      (name.trans (fullEquiv o)) u hi))).trans hzero
  have hshort : unrelatedCount (ordinarySlots name) u ≤ 3*n := by
    by_contra! h
    exact hlong u h hsum
  run_tac Lean.logInfo "complement actual relation and short support"
  have rank : D.rank ≤ 2 := (square_rank_enumeration rfl).trans_le
    (tests.1 u hshort ((evaluate_zero_enumeration rfl rfl).mp hz))
  exact complementary_reduced_zero hn pos e l r hl hr en c hc name o a P₁ u huv hsample
    ((square_rank_enumeration rfl).trans_le rank) ((evaluate_zero_enumeration rfl rfl).mp hz)

#print axioms ae_funded_complements_on_bankLoss

end Physical

end CriticalEmbedding.Coefficients.FlagStarRows
