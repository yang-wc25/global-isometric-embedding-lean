import CriticalEmbedding.Coefficients.RewrittenMasterLong

/-! The actual rewritten master equation on its short ordinary support.
Both public Hessian blocks embed by the identity, including at a marked
old edge. The ambient graph is trimmed only at inactive ordinary rows. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.LargeSupport Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {L A I₀ Q T O U V E H M : Type*} [Fintype L] [Fintype A] [Fintype I₀] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {m n v f p k h q : ℕ}

/-- The full signed equation allows independent coefficients on all
physical Hessians. This includes a zero spatial amplitude. -/
def masterEquation (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (w : Fin q → ℝ)
    (h u v : Fin 2 → Fin (m+12) → ℝ) :=
  combination (fundedSquares layout en c name) w + ∑ a, combination (tableHessian u v a) (h a)

theorem masterEquation_symm (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (w : Fin q → ℝ)
    (h u v : Fin 2 → Fin (m+12) → ℝ) : (masterEquation layout en c name w h u v).IsSymm := by
  ext i j
  change masterEquation _ _ _ _ _ _ _ _ j i = masterEquation _ _ _ _ _ _ _ _ i j
  simp only [masterEquation,combination,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    change w t * (_ * _) = w t * (_ * _)
    exact congrArg (fun a => w t*a) (mul_comm _ _)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro g _
    rw [(tableHessian_symm (O := OldVertices L A I₀ Q T) (Q := Q) (T := T) u v a g).apply i j]

/-- A discarded elementary vertex is old. Each public vertex in both
banks has exactly the same label in the reduced and ambient graphs. -/
theorem padded_master_hessian (o : Option L) (u v : Fin 2 → Fin (m+12) → ℝ) (a : Fin 2) (g : Fin (m+12)) :
    let f := vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o
    paddedSquare f (tableHessian u v a g) = tableHessian u v a g := by
  intro f
  ext i j
  by_cases hi : i ∈ range f
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ range f
    · obtain ⟨j,rfl⟩ := hj
      rw [paddedSquare_inside]
      rcases i with i | ⟨b,i | i⟩ <;> rcases j with j | ⟨b',j | j⟩ <;> rfl
    · rw [paddedSquare_outside _ _ _ _ (Or.inr hj)]
      rcases j with j | j
      · rcases i with i | ⟨b,i | i⟩ <;> rfl
      · exact (hj ⟨.inr j,rfl⟩).elim
  · rw [paddedSquare_outside _ _ _ _ (Or.inl hi)]
    rcases i with i | i
    · rfl
    · exact (hi ⟨.inr i,rfl⟩).elim

/-- The actual matrix on the enlarged graph is the zero extension of
the reduced equation, including its two genuine public Hessian sums. -/
theorem padded_master_equation (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    {s : ℕ} (allName : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T) (w : Fin q → ℝ)
    (h u v : Fin 2 → Fin (m+12) → ℝ) :
    paddedSquare (vertexEmbedding o) (masterEquation layout en (keptScale c o) name w h u v) =
      masterEquation layout en c allName (ambientCoefficient (nameInclusion o name allName) w) h u v := by
  let f := vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o
  let pad : Matrix _ _ ℝ →ₗ[ℝ] Matrix _ _ ℝ := {
    toFun := paddedSquare f
    map_add' := fun x y => by simp [paddedSquare,Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun a x => by simp [paddedSquare,Matrix.mul_smul,Matrix.smul_mul] }
  change pad (_ + _) = _ + _
  rw [map_add]
  congr 1
  · exact padded_funded_table layout en c o name allName w
  · simp only [combination,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro g _
    exact congrArg (fun z => h a g • z) (padded_master_hessian (inc := inc) (I₀ := I₀) (Q := Q) (T := T) o u v a g)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The sparse menu is built on the ambient graph before specializing
the ordinary coefficients to a padded rewritten table. -/
private theorem ambient_master_support_menu {W : Type*} [Fintype W] {sAll : ℕ}
    (hn : 9≤n) (pos : 0<n) (e : Fin v ≃ PhysicalVertices n W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j,l a j≠0) (hr : ∀ a j,r a j≠0)
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j,c j≠0)
    (full : Fin sAll ≃ FullPositions n pos W) (coeff : Fin sAll → ℝ)
    (small : (activeOrdinary full coeff).card≤39*n) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∃ g : SparseStarMenu n v 6000000000 Δ, ∀ h u v' : Fin 2 → Fin (count n) → ℝ,
      ∀ i j,j∉g.val i → masterEquation layout en c full coeff h u v' (e i) (e j)=0 := by
  intro Δ layout
  let K := activeOrdinary full coeff
  let split : Fin v ≃ W ⊕ PhysicalVertices n Empty := e.trans splitOrdinary
  let rows := retainedRows split K
  let S : PhysicalVertices n W → Finset (PhysicalVertices n W) :=
    fullStar (oldStar (oldIncidence pos)) layout
  let star (i : Fin v) := (S (e i)).map e.symm.toEmbedding
  let g := trim star rows
  have degree (i : Fin v) : (star i).card ≤ Δ+1 := by
    rw [show (star i).card = (S (e i)).card from Finset.card_map _]
    exact (named_fullStar_card (fun j => (oldLineDegree pos j).le)
      (oldPointDegree_le pos) l r hl hr (e i)).trans (Nat.le_succ _)
  have hkeep : K.card≤39*n := small
  have hrows : rows.card≤7000039*n := by
    have h := retainedRows_card split K
    have hs := special_card_le pos
    change rows.card≤K.card+_ at h
    simp only [←Nat.card_eq_fintype_card] at h hs
    omega
  have bill : (∑ i,(g i).card)≤6000000000*n*(Nat.sqrt n+1) := by
    calc
      _≤rows.card*(846*(Nat.sqrt n+1)):=
        trim_sum star rows _ (fun i=>(degree i).trans (closed_star_846 hn))
      _≤(7000039*n)*(846*(Nat.sqrt n+1)):=Nat.mul_le_mul_right _ hrows
      _=(7000039*846)*n*(Nat.sqrt n+1):=by ring
      _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨⟨g,fun i=>(trim_card star rows i).trans (degree i),bill⟩,?_⟩
  intro h u v' i j hj
  by_cases hi : i∈rows
  · apply M1_supported layout en c hc full coeff h u v' (e i) (e j)
    intro hh
    have hs : j∈star i:=Finset.mem_map.mpr ⟨e j,hh,e.symm_apply_apply j⟩
    exact hj (by simpa [g,trim,hi] using hs)
  · obtain ⟨s,hs,hn⟩:=missing_row split K i hi
    rw [show e i=ordinaryVertex s from splitOrdinary.injective hs]
    apply M1_ordinary_zero layout en c full coeff h u v' s _ (e j)
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)

/-- The support cost is proved with an abstract ambient enumeration.
The canonical finite enumeration is substituted only after this proof. -/
private theorem rewritten_ambient_active_card {sAll : ℕ} (pos : 0<n)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) (w : Fin q → ℝ)
    (hw : unrelatedCount (ordinarySlots name) w ≤ 3*n)
    (allName : Fin sAll ≃ FullPositions n pos (I₀ ⊕ Edge (oldIncidence pos))) :
    (activeOrdinary allName
      (ambientCoefficient (nameInclusion o (name.trans (fullEquiv o)) allName) w)).card≤39*n := by
  have hA : Fintype.card (RetainedPlanePoint n)≤36*n := by
    have hp := oldVertexCount_le pos
    rw [Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hp
    omega
  have counts := padded_active_bound o (name.trans (fullEquiv o)) allName w
  rw [genuineActive_original] at counts
  have original : (activeOrdinary name w).card≤3*n :=
    (activeOrdinary_card name w).le.trans hw
  exact counts.trans ((Nat.add_le_add original hA).trans (by omega))

/-- Padding uses a finite sum over the source vertices. Changing that
enumeration preserves the padding of the same matrix. -/
private theorem sparse_padding_enumeration {B V : Type*} [Fintype V] {i₁ i₂ : Fintype B}
    (f : B ↪ V) {P Q : Matrix B B ℝ} (same : P=Q) :
    (letI : Fintype B := i₁; paddedSquare f P)=
      (letI : Fintype B := i₂; paddedSquare f Q) := by
  cases Subsingleton.elim i₁ i₂
  cases same
  rfl

/-- Matrix transport is checked once with an abstract layout and
ambient enumeration, before either is expanded by the sparse-menu proof. -/
private theorem rewritten_padded_master_equation {sAll : ℕ} (pos : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (allName : Fin sAll ≃ FullPositions n pos (I₀ ⊕ Edge (oldIncidence pos)))
    (w : Fin q → ℝ) (h u v' : Fin 2 → Fin (count n) → ℝ) :
    paddedSquare
      (vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n)
        (T := Triples n) (m := colors n) o)
      (masterEquation layout en (keptScale c o) (name.trans (fullEquiv o)) w h u v') =
    masterEquation layout en c allName
      (ambientCoefficient (nameInclusion o (name.trans (fullEquiv o)) allName) w) h u v' := by
  let reduced : Fin q ≃ FullName
      (Name (KeptInc (oldIncidence pos) o) (I₀ ⊕ Moved (oldIncidence pos) o)) (Quints n) (Triples n) :=
    name.trans (fullEquiv (inc:=oldIncidence pos) o)
  have raw := padded_master_equation (L:=OldLine n) (A:=RetainedPlanePoint n)
    (I₀:=I₀) (inc:=oldIncidence pos) (Q:=Quints n) (T:=Triples n) (m:=colors n)
    (q:=q) (s:=sAll) layout en c o reduced allName w h u v'
  refine Eq.trans ?_ raw
  apply sparse_padding_enumeration (vertexEmbedding (inc:=oldIncidence pos) (I₀:=I₀)
    (Q:=Quints n) (T:=Triples n) (m:=colors n) o)
  rfl

/-- The sparse padded equation is independent of the choice of ambient
enumeration. Keeping that enumeration abstract isolates all matrix transport
from the reduction of the canonical finite-type equivalence. -/
private theorem rewritten_master_graph_named {sAll : ℕ} (hn : 9≤n) (pos : 0<n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) (w : Fin q → ℝ)
    (hw : unrelatedCount (ordinarySlots name) w ≤ 3*n)
    (allName : Fin sAll ≃ FullPositions n pos (I₀ ⊕ Edge (oldIncidence pos))) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
    ∃ g : SparseStarMenu n v 6000000000 Δ, ∀ h u v' : Fin 2 → Fin (count n) → ℝ,
      let Z := masterEquation layout en (keptScale c o) (name.trans (fullEquiv o)) w h u v'
      ∀ i j, j ∉ g.val i → paddedSquare f Z (e i) (e j) = 0 := by
  intro Δ layout f
  let W := I₀ ⊕ Edge (oldIncidence pos)
  let reduced := name.trans (fullEquiv (inc := oldIncidence pos) o)
  let z := ambientCoefficient (nameInclusion o reduced allName) w
  have hkeep : (activeOrdinary allName z).card≤39*n :=
    rewritten_ambient_active_card pos name o w hw allName
  obtain ⟨g,support⟩:=ambient_master_support_menu (W:=W) hn pos e l r hl hr en c hc allName z hkeep
  refine ⟨g,?_⟩
  intro h u v' Z i j hj
  have matrixEq := rewritten_padded_master_equation pos layout en c name o allName w h u v'
  have entry : paddedSquare f Z (e i) (e j)=masterEquation layout en c allName z h u v' (e i) (e j) :=
    congrArg (fun B : Matrix (PhysicalVertices n W) (PhysicalVertices n W) ℝ => B (e i) (e j)) matrixEq
  exact entry.trans (support h u v' i j hj)

/-- One menu element works for all two-bank coefficients and all angles
when the ordinary support is fixed. Moved edges consume at most the
points of one line in addition to the genuine three-n allowance. -/
theorem rewritten_master_graph (hn : 9≤n) (pos : 0<n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) (w : Fin q → ℝ)
    (hw : unrelatedCount (ordinarySlots name) w ≤ 3*n) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
    ∃ g : SparseStarMenu n v 6000000000 Δ, ∀ h u v' : Fin 2 → Fin (count n) → ℝ,
      let Z := masterEquation layout en (keptScale c o) (name.trans (fullEquiv o)) w h u v'
      ∀ i j, j ∉ g.val i → paddedSquare f Z (e i) (e j) = 0 := by
  let allName : Fin (Fintype.card (FullPositions n pos (I₀ ⊕ Edge (oldIncidence pos)))) ≃
      FullPositions n pos (I₀ ⊕ Edge (oldIncidence pos)) := (Fintype.equivFin _).symm
  exact rewritten_master_graph_named hn pos e l r hl hr en c hc name o w hw allName

/-- Every nonzero column of the signed master equation is physical on
the current rewrite pattern. In particular the two public blocks need
no derivative agreement on the arbitrary inactive fallback placeholders. -/
theorem master_columns_live (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (w : Fin q → ℝ)
    (h u v : Fin 2 → Fin (m+12) → ℝ) : columnSet (masterEquation layout en c name w h u v) ⊆ {i | live en i} := by
  rintro j ⟨i,hi⟩
  by_contra hn
  have hbase := zero_off_columnSet (combination (fundedSquares layout en c name) w)
    (fun hj => hn (funded_columns_live layout en c name w hj)) i
  have hess (a : Fin 2) (g : Fin (m+12)) : tableHessian (Q := Q) (T := T) u v a g i j = 0 := by
    rcases j with j | j
    · rcases i with i | ⟨a,p | p⟩ <;> rfl
    · exact (hn trivial).elim
  apply hi
  unfold masterEquation
  rw [Matrix.add_apply,hbase,zero_add,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  simp [combination,Matrix.sum_apply,Matrix.smul_apply,hess]

/-- Pull the ambient sparse numerical test back to the marked old graph,
keeping these same public coefficients in the matrix whose rank is bounded. -/
theorem reduced_master_rank (hn : 9≤n) (pos : 0<n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (P : Matrix (Fin n) (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) ℝ) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
    let sample := P.submatrix id e
    (∀ g : SparseStarMenu n v 6000000000 Δ, ∀ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm →
      (∀ i j, j ∉ g.val i → Z i j = 0) → sample*Z*sample.transpose = 0 → Z.rank ≤ 2) →
    ∀ (w : Fin q → ℝ), unrelatedCount (ordinarySlots name) w ≤ 3*n → ∀ h u v' : Fin 2 → Fin (count n) → ℝ,
    let D := masterEquation layout en (keptScale c o) (name.trans (fullEquiv o)) w h u v'
    evaluate (P.submatrix id f) D = 0 → D.rank ≤ 2 := by
  intro Δ layout f sample tested w hw h u v' D hzero
  obtain ⟨g,hg⟩ := rewritten_master_graph hn pos e l r hl hr en c hc name o w hw
  let Z := paddedSquare f D
  have sym : D.IsSymm := masterEquation_symm _ _ _ _ _ _ _ _
  have hZ : Z.IsSymm := by
    change (selection f * D * (selection f).transpose).transpose =
      selection f * D * (selection f).transpose
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sym.eq,Matrix.mul_assoc]
  have hz := (congruence_reindex e P Z).trans ((evaluate_paddedSquare f P D).trans hzero)
  have rank := tested g (Z.submatrix e e) (hZ.submatrix e) (hg h u v') hz
  have unchanged : (Z.submatrix e e).rank = D.rank :=
    (Z.rank_submatrix e e).trans (paddedSquare_rank f D)
  exact unchanged.ge.trans rank

section Material

variable [Fintype U] [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- At this material mark, use the actual differential of each funded
field including every supplementary scalar on its positive pattern. -/
def materialMasterPlane (pos : 0<n) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (num : CharacterNumbers n U V (Bank n))
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (x : M) (β : Module.Basis (Fin n) ℝ (TangentSpace I x)) :=
  let G := characterPhysicalFields num (fun i => raw (.inl i))
  let S := starFields (activeLine ρ x) c G ρ (fun z => raw (.inr (.inl z)))
  let fields := rewrittenFundedFields layout S θ (fun a z => raw (.inr (.inr (a,z))))
  basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (fields i) x)

/-- All small-support full equations with arbitrary signed coefficients
of the two banks satisfy the rank bound on the true material frame.
All patterns use one original raw parameter and one numerical table. -/
theorem ae_short_master_rank {J : Type*} [Countable J]
    (pos : 0<n) (hn : 9 ≤ n)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose
      (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (ρ : J → OldLine n → M → ℝ) (θ : J → Fin 2 → M → ℝ)
    (hρ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j a)) (hθ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ j a))
    (hnn : ∀ j a x, 0 ≤ θ j a x) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        let raw := affineGlobalField atlas f₀ (coords t)
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        ∀ j : J, ∀ center : atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source),
        let P := materialMasterPlane pos layout c (num u) raw (ρ j) (θ j) x (materialChartBasis b hx)
        let o := activeLine (ρ j) x
        let en := fun a => θ j a x = 0
        ∀ w : Fin (f+1) → ℝ, unrelatedCount (ordinarySlots name) w ≤ 3*n → ∀ h τ φ : Fin 2 → Fin (count n) → ℝ,
        let Z := masterEquation layout en (keptScale c o) (name.trans (fullEquiv o)) w h τ φ
        evaluate P Z = 0 → Z.rank ≤ 2 := by
  classical
  let K := J × Option (OldLine n) × (Fin 2 → Bool)
  let act (k : K) := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) k.2.1 (fun a => k.2.2 a = true)
  let cut (k : K) := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) (ρ k.1) (θ k.1)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let g := physicalWeights (I₀ := I₀) (V := V) (U := U) (n := n)
  let Δ := extendedDegree (oldDegree n)
  have hΔ : Δ ≤ 6000000000*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num))
  have hcut (k : K) (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut k i) := by
    cases i <;> first | exact hρ _ _ | exact hθ _ _
  have main := ae_joint_rewritten_sparse_sections 6000000000 hnL hnS Δ hΔ hsize idx (e.trans channel)
    u₀ v₀ v₀ atlas coords num f₀ hf b names act (fun _ => slotBase layout c g)
    (fun _ i => slotBase_smooth layout c g physicalWeights_smooth i) cut hcut
  filter_upwards [main] with u hu
  intro hw
  filter_upwards [hu hw] with t hrank
  intro raw layout' j center x hx realPlane o' en' wt hsmall coeff τ φ Z hz
  let o := activeLine (ρ j) x
  let en a := θ j a x = 0
  let k : K := (j,o,fun a => decide (¬ en a))
  have ha : act k = activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a) := by
    funext i
    rcases i with z | z
    · rfl
    · simp [act,k,activeSupply]
  have hy : extChartAt I (center : M) x ∈ rewriteOpen (I := I) (center : M) (act k) (cut k) := by
    rw [ha]
    exact activeSupply_at (ρ j) (θ j) (hnn j) (center : M) x hx
  let atoms := effectiveAtoms layout c (g (num u)) (ρ j) (θ j) (act k) raw
  let fields := characterPhysicalFields (num u) (fun j => atoms (names j))
  let P := basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  have h := hrank k center _ hy
  have he := physical_effective_table pos atlas coords f₀ hf layout c (num u) (ρ j) (θ j)
    (hρ j) (hθ j) (act k) (center : M) t x hx b e
  dsimp only at h
  rw [he] at h
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  have same (i) (hi : i ∈ columnSet Z) : (P.submatrix id f).col i = realPlane.col i := by
    have live := master_columns_live layout en (keptScale c o) (name.trans (fullEquiv o)) wt coeff τ φ hi
    change (fun s => intrinsicScalarFirst (I := I) (fields (f i)) x (materialChartBasis b hx s)) = _
    let α := fun (g : M → ℝ) s => intrinsicScalarFirst (I := I) g x (materialChartBasis b hx s)
    apply congrArg α
    simpa only [fields,atoms,ha] using live_material_potentials pos (num u) layout c (ρ j) (θ j) o en raw i live
  exact reduced_master_rank hn pos e l r hl hr en c hc name o P h.1 wt hsmall coeff τ φ
    ((evaluate_on_columns _ _ Z (masterEquation_symm _ _ _ _ _ _ _ _) same).trans hz)

end Material

#print axioms padded_master_equation
#print axioms ae_short_master_rank

end CriticalEmbedding.Coefficients.FlagStarRows
