import CriticalEmbedding.Coefficients.FundedScoreRelations
import CriticalEmbedding.Coefficients.RewrittenLiveRows

/-! # Material election of the retained special and optional score ranks

For a prescribed real restriction, all rows below are values of the
actual differentials of globally defined scalars. The active old line,
bank pattern and retained optional sublist can be selected after the
single numerical and material election. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.JointDetector Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ U V M E H : Type*} [Fintype I₀] [Fintype U] [Fintype V] {n a q v p h k : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-- The actual transposed matrix consists of retained protected scores
and the nominated optional squares of globally defined old lines. -/
def issuedScoreKernelBound {pos : 0 < n} (name : Fin q ≃ FullPositions n pos I₀)
    (F : FullPositions n pos I₀ → M → ℝ) (lines : OldLine n → M → ℝ)
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (G : Matrix (Fin a) (Fin n) ℝ) : Prop :=
  let score (f : M → ℝ) := materialSquareRow (G.mulVec (fun i => intrinsicScalarFirst (I := I) f x (b i)))
  ∀ (erased : Finset (Fin q)) (s : Finset (OldLine n)),
    Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable (ordinarySlots name)ᶜ erased s
      (fun i => score (F (name i))) (fun j => score (lines j)))).transpose.mulVecLin.ker ≤
      2*(extendedDegree (oldDegree n)+1)

/-- Reindexing the ambient elementary coordinates gives the first of the
reduced row even when the old edge is an independent new isolate. -/
private theorem ambient_mulVec_reduced {I₀ L A Q T J : Type*} [Fintype I₀] [Fintype L] [Fintype A]
    [Fintype Q] [Fintype T] [Fintype J] {inc : L → A → Prop} [Fintype (Edge inc)] {m : ℕ}
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (o : Option L) (e : Fin v ≃ FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
    (P : Matrix J (FundingVertex L A (I₀ ⊕ Edge inc) Q T m) ℝ)
    (j : FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T) :
    let r := tableFirst layout en (old (keptScale c o)) (fallback (keptScale c o)) j
    let d := tableFirst layout en (old c) (fallback c) (ambientName o j)
    let f := vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o
    (P.submatrix id e).mulVec (d ∘ e) = (P.submatrix id f).mulVec r := by
  intro r d f
  have hz : (selection f).mulVec r = d := by
    funext z
    by_cases h : z ∈ range f
    · obtain ⟨i,rfl⟩ := h
      rw [selection_vec_inside]
      exact (tableFirst_embedding layout en c o j i).symm
    · exact (selection_vec_outside f r z h).trans (tableFirst_zero_outside layout en c o j z h).symm
  calc
    _ = P.mulVec d := by
      funext i
      exact e.sum_comp (fun j => P i j*d j)
    _ = (P*selection f).mulVec r := by rw [← Matrix.mulVec_mulVec,hz]
    _ = _ := by rw [mul_selection]

/-- Sum over either enumeration of the same retained vertices. -/
private theorem mulVec_read_enumeration {K J : Type*} {ei ej : Fintype J}
    (P : Matrix K J ℝ) {u v : J → ℝ} (same : u=v) :
    @Matrix.mulVec K J ℝ _ ei P u=@Matrix.mulVec K J ℝ _ ej P v := by
  cases Subsingleton.elim ei ej
  cases same
  rfl

/-- Reindex just the finite row and the arbitrary coordinate matrix.
The matrix of material derivatives is substituted after both index
families have been identified. -/
private theorem issued_reduced_read (pos : 0<n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (layout : Fin 2 → Layout (Fin (colors n+12)) (Quints n) (Triples n))
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (P : Matrix (Fin n) (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) ℝ)
    (j : Fin q) :
    let f := vertexEmbedding (inc:=oldIncidence pos) (I₀:=I₀) (Q:=Quints n) (T:=Triples n)
      (m:=colors n) o
    (P.submatrix id e).mulVec (rewrittenScoreFirst pos e layout en c name o j)=
      (P.submatrix id f).mulVec (tableFirst layout en (old (keptScale c o))
        (fallback (keptScale c o)) (fullEquiv o (name j))) := by
  intro f
  have raw := ambient_mulVec_reduced (I₀:=I₀) (L:=OldLine n) (A:=RetainedPlanePoint n)
    (Q:=Quints n) (T:=Triples n) (J:=Fin n) (inc:=oldIncidence pos) (m:=colors n)
    layout en c o e P (fullEquiv o (name j))
  refine Eq.trans ?_ (Eq.trans raw ?_)
  · apply mulVec_read_enumeration (P.submatrix id e)
    rfl
  · apply mulVec_read_enumeration (P.submatrix id f)
    rfl

/-- The effective and uneffected elementary old-line potentials agree
globally, including the line selected by `activeLine`. -/
private theorem effective_original_line (pos : 0 < n) (w : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (act : Supplies pos → Prop)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (l : OldLine n) :
    let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
    let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ act raw
    characterPhysicalFields w (fun i => atoms (names i)) (.inl (.inl l)) =
      characterPhysicalFields w (fun i => raw (.inl i)) (.inl (.inl l)) := by
  intro names atoms
  funext y
  simp [names,atoms,characterPhysicalFields,numericalScalar,linearMaterialPotential,channel,
    characterReadingMatrix,registerCoefficientMatrix,Fintype.sum_sum_type,materialInputOrder,supplyRawOrder,
    baseNameInclusion,effectiveAtoms,Function.Embedding.sumMap]

private theorem mul_col (G : Matrix (Fin a) (Fin n) ℝ) {J : Type*} (P : Matrix (Fin n) J ℝ) (j : J) :
    (G*P).col j = G.mulVec (P.col j) := rfl

private theorem mulVec_live_columns {J : Type*} [Fintype J] (P Q : Matrix (Fin n) J ℝ)
    (active : J → Prop) (v : J → ℝ) (columns : ∀ j,active j → P.col j=Q.col j)
    (zero : ∀ j,¬active j → v j=0) : P.mulVec v=Q.mulVec v := by
  funext k
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : active j
  · exact congrArg (fun z : ℝ => z*v j) (congrFun (columns j h) k)
  · simp only [zero j h,mul_zero]

/-- Every projected ordered material first agrees with the actual
globally rewritten potential, including the value term from each cutoff. -/
theorem effective_issued_first (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (w : CharacterNumbers n U V (Bank n)) (l r : Fin 2 → Triples n → ℝ)
    (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hnρ : ∀ l y, 0 ≤ ρ l y) (hd : ∀ j k, j ≠ k → Disjoint (tsupport (ρ j)) (tsupport (ρ k)))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hnθ : ∀ a y, 0 ≤ θ a y)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (plane : Matrix (Fin a) (Fin n) ℝ) :
    let o := activeLine ρ x
    let en a := θ a x = 0
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
    let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ (activeSupply o (fun a => ¬ en a)) raw
    let eff := characterPhysicalFields w (fun i => atoms (names i))
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (eff j) x)
    let Y := plane*(P.submatrix id e)
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
    ∀ j : Fin q, Y.mulVec (rewrittenScoreFirst pos e layout en c name o j) =
      plane.mulVec (fun k => intrinsicScalarFirst (I := I) (F (name j)) x (b k)) := by
  intro o en layout names atoms eff P Y G F
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let supp := fun j => raw (.inr (.inl j))
  let bank := fun a j => raw (.inr (.inr (a,j)))
  let S := starFields o c G ρ supp
  let fields := rewrittenFundedFields layout S θ bank
  let α := fun j => intrinsicScalarFirst (I := I) (fields j) x
  let read := rewrittenScoreFirst pos e layout en c name o
  let reduced (j : Fin q) := tableFirst layout en (old (keptScale c o)) (fallback (keptScale c o)) (fullEquiv o (name j))
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hraw (.inl j))
  have hS := starFields_smooth o c G ρ supp hG hρ (fun i => hraw (.inr (.inl i)))
  have hcol j (hj : live en j) : (P.submatrix id f).col j = (basisFirstMatrix b α).col j :=
    congrArg (fun φ => fun k => intrinsicScalarFirst (I := I) φ x (b k))
      (live_material_potentials pos w layout c ρ θ o en raw j hj)
  have hfirst (j : Fin q) : intrinsicScalarFirst (I := I) (F (name j)) x = linearMaterialFirst (reduced j) α :=
    (scalar_first_on_graph_of_cutoffs layout c G ρ supp θ bank hρ hnρ hd hG (fun _ => hraw _) x (name j)).trans
      (rewrittenFundedScalar_first layout (keptScale c o) S θ bank hS hθ (fun _ _ => hraw _) hnθ x
        ((name.trans (fullEquiv o)) j))
  intro j
  have hred := issued_reduced_read pos e layout en c name o P j
  have hlive := mulVec_live_columns (P.submatrix id f) (basisFirstMatrix b α) (live en)
    (reduced j) hcol (first_zero_outside_live layout en (keptScale c o) (fullEquiv o (name j)))
  have hphys : (basisFirstMatrix b α).mulVec (reduced j)=
      fun k => intrinsicScalarFirst (I:=I) (F (name j)) x (b k) := by
    funext k
    exact (basisFirstMatrix_mulVec b α (reduced j) k).trans
      (congrArg (fun (form : TangentSpace I x →ₗ[ℝ] ℝ) => form (b k)) (hfirst j).symm)
  exact (Matrix.mulVec_mulVec (read j) plane (P.submatrix id e)).symm.trans
    (congrArg plane.mulVec (hred.trans (hlive.trans hphys)))

/-- Material realization of all score coordinates. This uses the actual
cutoffs only through smoothness, nonnegativity and pairwise disjoint old
supports. No new critical-set hypothesis is imposed on the chosen rows. -/
theorem issued_score_bound_of_effective_test (pos : 0 < n) (hn : 9 ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (w : CharacterNumbers n U V (Bank n)) (l r : Fin 2 → Triples n → ℝ)
    (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hnρ : ∀ l y, 0 ≤ ρ l y) (hd : ∀ j k, j ≠ k → Disjoint (tsupport (ρ j)) (tsupport (ρ k)))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hnθ : ∀ a y, 0 ≤ θ a y)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (plane : Matrix (Fin a) (Fin n) ℝ) :
    let o := activeLine ρ x
    let en a := θ a x = 0
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
    let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ (activeSupply o (fun a => ¬ en a)) raw
    let eff := characterPhysicalFields w (fun i => atoms (names i))
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (eff j) x)
    let Y := plane*(P.submatrix id e)
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
    (∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)), ∀ Z : Matrix (Fin v) (Fin v) ℝ,
      Z.IsSymm → (∀ i j, j ∉ g.val i → Z i j = 0) → Y*Z*Y.transpose = 0 → Z.rank ≤ 2) →
      issuedScoreKernelBound (I := I) name F (fun j => G (.inl (.inl j))) x b plane := by
  intro o en layout names atoms eff P Y G F htest
  let read := rewrittenScoreFirst pos e layout en c name o
  have hold (j : Fin q) : Y.mulVec (read j) =
      plane.mulVec (fun k => intrinsicScalarFirst (I:=I) (F (name j)) x (b k)) :=
    effective_issued_first pos e w l r hl hr c name ρ θ hρ hnρ hd hθ hnθ raw hraw x b plane j
  have hopt (j : OldLine n) : Y.col (e.symm (.inl (.inl j))) =
      plane.mulVec (fun k => intrinsicScalarFirst (I := I) (G (.inl (.inl j))) x (b k)) := by
    change (plane*(P.submatrix id e)).col _ = _
    rw [mul_col]
    apply congrArg plane.mulVec
    funext k
    change intrinsicScalarFirst (I := I) (eff (e (e.symm (.inl (.inl j))))) x (b k) = _
    rw [e.apply_symm_apply]
    exact congrArg (fun z => intrinsicScalarFirst (I := I) z x (b k))
      (effective_original_line pos w layout c ρ θ (activeSupply o (fun a => ¬ en a)) raw j)
  intro erased s
  have h := rewrittenFundedScoreKernel_bound hn pos e l r hl hr en c hc name o erased s Y htest
  let budget (u : Fin q → Fin a → ℝ) (v : OldLine n → Fin a → ℝ) : Prop :=
    Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable (ordinarySlots name)ᶜ erased s
      (fun i => materialSquareRow (u i)) (fun j => materialSquareRow (v j)))).transpose.mulVecLin.ker ≤
        2*(extendedDegree (oldDegree n)+1)
  have before : budget (fun i => Y.mulVec (read i)) (fun j : OldLine n => Y.col (e.symm (.inl (.inl j)))) := h
  exact (congrArg₂ budget (funext hold) (funext hopt)).mp before

/-- Conull numerical and raw sections on prescribed real planes. All
cutoffs in the two countable menus, all chart centers and all deletions
are tested before the actual marked point is chosen. -/
theorem ae_issuedScoreKernel_bounds {K : Type*} [Countable K] (pos : 0 < n)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (planes : K → Matrix (Fin a) (Fin n) ℝ) (hplanes : ∀ k, (planes k).rank = a) (ha : n-2 ≤ a) (ha' : a ≤ n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable) (bank : Set (Fin 2 → M → ℝ)) (hbank : bank.Countable) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ ρ ∈ old, ∀ θ ∈ bank,
        (∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) → (∀ l y, 0 ≤ ρ l y) →
        (∀ j k, j ≠ k → Disjoint (tsupport (ρ j)) (tsupport (ρ k))) →
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) → (∀ a y, 0 ≤ θ a y) →
        let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
        ∀ center : atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source), ∀ k : K,
          issuedScoreKernelBound (I := I) name F (fun j => G (.inl (.inl j))) x (materialChartBasis b hx) (planes k) := by
  let C : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  have ht : sparseCommonTail C ≤ n := (le_max_left _ _).trans hg
  have hL : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n := by
    dsimp [sparseCommonTail] at ht
    omega
  have hS : (absoluteBoundedSparseGramFee C).choose ≤ n := (le_max_right _ _).trans hg
  have hΔ : Δ ≤ C*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num [C]))
  let O := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)}
  let B₀ := {θ : Fin 2 → M → ℝ | θ ∈ bank ∧ ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)}
  letI : Countable O := (hold.mono (fun _ hi => hi.1)).to_subtype
  letI : Countable B₀ := (hbank.mono (fun _ hi => hi.1)).to_subtype
  let Fam := (O × B₀) × (Option (OldLine n) × (Fin 2 → Bool))
  let act (j : Fam) := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n)
    j.2.1 (fun a => j.2.2 a = true)
  let cut (j : Fam) := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) j.1.1.val j.1.2.val
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let g (w : CharacterNumbers n U V (Bank n)) := physicalWeights (I₀ := I₀) w
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let ord := e.trans channel
  have allTests := ae_rewrittenFixedPlaneRankTwo C hL hS Δ hΔ planes hplanes ha ha' idx ord u₀ v₀ v₀
    atlas coords num f₀ hf b names act (fun _ => slotBase layout c g)
    (fun _ i => slotBase_smooth layout c g physicalWeights_smooth i) cut (by
      rintro j (i|⟨a,k⟩)
      · exact j.1.1.property.2 _
      · exact j.1.2.property.2 a)
  filter_upwards [allTests] with u hu
  intro hw
  filter_upwards [hu hw] with t ht'
  intro ρ hρ₀ θ hθ₀ hρ hnρ hd hθ hnθ raw G lay F center x hx k
  let o := activeLine ρ x
  let en a := θ a x = 0
  let j : Fam := ((⟨ρ,hρ₀,hρ⟩,⟨θ,hθ₀,hθ⟩),(o,fun a => decide (¬ en a)))
  have hact : act j = activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a) := by
    funext i
    rcases i with edge | paid
    · rfl
    · simp [act,j,activeSupply]
  let y := extChartAt I (center : M) x
  have hy : y ∈ rewriteOpen (I := I) (center : M) (act j) (cut j) := by
    rw [hact]
    exact activeSupply_at ρ θ hnθ (center : M) x hx
  have htest := ht' j center y hy k
  let atoms := effectiveAtoms layout c (physicalWeights (num u)) ρ θ (act j) raw
  let eff := characterPhysicalFields (num u) (fun i => atoms (names i))
  let P := basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (eff i) x)
  have hs := physical_effective_table pos atlas coords f₀ hf layout c (num u) ρ θ hρ hθ (act j) (center : M) t x hx b e
  change realSparseMaterialColumns ord (num u) (fixedFirsts atlas coords f₀ (center : M) (act j)
    (slotBase layout c g (num u)) (cut j) b names (t,y)) = P.submatrix id e at hs
  dsimp only at htest
  rw [hs] at htest
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  apply issued_score_bound_of_effective_test pos (by omega) e (num u) l r hl hr c hc name ρ θ
    hρ hnρ hd hθ hnθ raw hraw x (materialChartBasis b hx) (planes k)
  simpa only [P,eff,atoms,hact] using htest

/-- The full tangent-space case for the raw C05 relation budget. -/
theorem issuedScoreKernelBound_identity {pos : 0 < n} (name : Fin q ≃ FullPositions n pos I₀)
    (F : FullPositions n pos I₀ → M → ℝ) (lines : OldLine n → M → ℝ)
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hF : issuedScoreKernelBound (I := I) name F lines x b (1 : Matrix (Fin n) (Fin n) ℝ))
    (erased : Finset (Fin q)) (s : Finset (OldLine n)) :
    Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable (ordinarySlots name)ᶜ erased s
      (fun i => materialSquareRow (fun k => intrinsicScalarFirst (I := I) (F (name i)) x (b k)))
      (fun i => materialSquareRow (fun k => intrinsicScalarFirst (I := I) (lines i) x (b k))))).transpose.mulVecLin.ker ≤
      2*(extendedDegree (oldDegree n)+1) := by
  let rows (i : Fin q) (k : Fin n) := intrinsicScalarFirst (I:=I) (F (name i)) x (b k)
  let opts (j : OldLine n) (k : Fin n) := intrinsicScalarFirst (I:=I) (lines j) x (b k)
  let budget (u : Fin q → Fin n → ℝ) (v : OldLine n → Fin n → ℝ) : Prop :=
    Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable (ordinarySlots name)ᶜ erased s
      (fun i => materialSquareRow (u i)) (fun j => materialSquareRow (v j)))).transpose.mulVecLin.ker ≤
        2*(extendedDegree (oldDegree n)+1)
  let A : Matrix (Fin n) (Fin n) ℝ := 1
  have before : budget (fun i => A.mulVec (rows i)) (fun j => A.mulVec (opts j)) := hF erased s
  have hr : (fun i => A.mulVec (rows i))=rows := funext fun i => Matrix.one_mulVec (rows i)
  have ho : (fun j => A.mulVec (opts j))=opts := funext fun j => Matrix.one_mulVec (opts j)
  exact (congrArg₂ budget hr ho).mp before

#print axioms issued_score_bound_of_effective_test
#print axioms ae_issuedScoreKernel_bounds
#print axioms issuedScoreKernelBound_identity

end CriticalEmbedding.Coefficients.FlagStarRows
