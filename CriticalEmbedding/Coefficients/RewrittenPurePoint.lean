import CriticalEmbedding.Coefficients.RewrittenShortWitness

/-! A point-supported relation reads only original unweighted scalar
fields. Its old formal matrix is a submatrix of the reduced funded
matrix even at a deleted line, since all nonpoint coordinates of
this particular combination vanish. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort
  Incidence.JointDetector Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Algebra

variable {L A O Q T : Type*} [Fintype L] [Fintype A] [Fintype O] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {q m : ℕ}

private def pointReadIndex (o : Option L) :
    OldVertices L A O Q T → FundingVertex (Kept o) A (O ⊕ Moved inc o) Q T m
  | .inr (.inl a) => .inl (.inr (.inl a))
  | _ => .inr (0,.inr (⟨0,by omega⟩,0))

private theorem pointRead_first (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c c' : Edge inc → ℝ) (o : Option L) (a : A) (j : OldVertices L A O Q T) :
    namedFirst c' (.inl a) j =
      tableFirst layout en (old (I := O ⊕ Moved inc o) (keptScale c o))
        (fallback (I := O ⊕ Moved inc o) (keptScale c o)) (.inl (.inl a))
        (pointReadIndex (inc := inc) (m := m) o j) := by
  rcases j with z | (b | y)
  · change elementaryCoordinate (.inr (.inl a) : OldVertices L A O Q T) (.inl z) = 0
    simp [elementaryCoordinate]
  · change elementaryCoordinate (.inr (.inl a) : OldVertices L A O Q T) (.inr (.inl b)) =
      elementaryCoordinate (.inr (.inl a) : OldVertices (Kept o) A (O ⊕ Moved inc o) Q T)
        (.inr (.inl b))
    simp [elementaryCoordinate]
  · change elementaryCoordinate (.inr (.inl a) : OldVertices L A O Q T) (.inr (.inr y)) = 0
    simp [elementaryCoordinate]

/-- No active line or disabled bank can change a pure point formal
rank. The original old matrix is pulled back from the tested funded
matrix even though the full old vertices need not embed in the reduced
old vertices. All omitted indices read a single zero row and column. -/
theorem purePoint_reduced_rank (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c c' : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc O) Q T) (o : Option L) (u : Fin q → ℝ) :
    let ren := name.trans expandName
    (∀ i ∉ range (oldPointSlot ren), u i = 0) →
    (combination (fun i => formalRow c' (ren i)) u).rank ≤
      (combination (fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))) u).rank := by
  intro ren hp
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  let read := pointReadIndex (A := A) (O := O) (Q := Q) (T := T) (inc := inc) (m := m) o
  have he : combination (fun i => formalRow c' (ren i)) u = (combination B u).submatrix read read := by
    ext j k
    simp only [combination,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ range (oldPointSlot ren)
    · obtain ⟨a,ha⟩ := hi
      have hname : name i = .inl (.inl a) := by
        rw [← ha]
        exact name.apply_symm_apply _
      have hren : ren i = .inl a := by
        rw [← ha]
        exact ren.apply_symm_apply _
      rw [hren,formalRow_eq_square]
      change u i * (namedFirst c' (.inl a) j * namedFirst c' (.inl a) k) =
        u i * (tableFirst layout en (old (keptScale c o)) (fallback (keptScale c o)) (fullEquiv o (name i)) (read j) *
          tableFirst layout en (old (keptScale c o)) (fallback (keptScale c o)) (fullEquiv o (name i)) (read k))
      rw [hname,pointRead_first layout en c c' o a j,pointRead_first layout en c c' o a k] <;> rfl
    · simp [hp i hi]
  rw [he]
  exact (combination B u).rank_submatrix_le read read

theorem purePoint_unrelated_zero (name : Fin q ≃ FullName (Name inc O) Q T) (u : Fin q → ℝ)
    (hp : ∀ i ∉ range (oldPointSlot (name.trans expandName)), u i = 0) :
    unrelatedCount (ordinarySlots name) u = 0 := by
  rw [← activeOrdinary_card]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply (Finset.mem_filter.mp hi).2
  apply hp
  rintro ⟨a,ha⟩
  have h : name.symm (.inl (.inl a)) = name.symm (.inl (.inr (.inr i))) := ha
  have different := name.symm.injective h
  change (Sum.inl (Sum.inl a) : (A ⊕ (Edge inc ⊕ O)) ⊕ (Fin 2 × PaidName Q T)) =
    Sum.inl (Sum.inr (Sum.inr i)) at different
  cases different

private theorem purePoint_square_symmetric {J : Type*} (row : Fin q → J → ℝ) (u : Fin q → ℝ) :
    (combination (fun i => Funded.covectorSquare (row i)) u).IsSymm := by
  ext i j
  change combination (fun i => Funded.covectorSquare (row i)) u j i =
    combination (fun i => Funded.covectorSquare (row i)) u i j
  simp only [combination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Funded.covectorSquare, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun t : ℝ => u k*t) (mul_comm _ _)

/-- The finite enumerations used for the named square relation, the
reduced row test and the old rank all enumerate the same vertex type.
Transport them while the vertex type and the matrices are abstract. -/
private theorem purePoint_rank_from_live {J : Type*} {rawEnum evalEnum testEnum finalEnum : Fintype J}
    {n : ℕ} (P R : Matrix (Fin n) J ℝ) (B : Fin q → Matrix J J ℝ) (u : Fin q → ℝ)
    (sym : (combination B u).IsSymm)
    (cols : ∀ i∈columnSet (combination B u),R.col i=P.col i)
    (relation : combination (@actualRows J rawEnum n q P B) u=0)
    (test : (letI : Fintype J := evalEnum; evaluate R (combination B u)=0) →
      (letI : Fintype J := testEnum; (combination B u).rank≤2)) :
    (letI : Fintype J := finalEnum; (combination B u).rank≤2) := by
  cases Subsingleton.elim rawEnum evalEnum
  cases Subsingleton.elim rawEnum testEnum
  cases Subsingleton.elim rawEnum finalEnum
  letI : Fintype J := rawEnum
  have expand : evaluate P (combination B u) = combination (actualRows P B) u := by
    simp only [evaluate,actualRows,combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  exact test ((evaluate_on_columns R P (combination B u) sym cols).trans (expand.trans relation))

end Algebra

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p q v h k : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The raw point field is the same global function in every numerical
realization and for every old-line or bank intervention. -/
theorem scalar_point_raw (pos : 0<n) (w : CharacterNumbers n U V (Bank n))
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (a : RetainedPlanePoint n) :
    scalar layout c (characterPhysicalFields w (fun i => raw (.inl i))) ρ (fun z => raw (.inr (.inl z)))
        θ (fun d z => raw (.inr (.inr (d,z)))) (.inl (.inl a)) =
      raw (.inl (.inr (.inr (.inr (.inl a))))) :=
  physical_free_scalar w _ (.inl a)

/-- This property mentions the original raw tuple only. A recipient
may substitute any material scalar table with these point fields,
including a later integer or rescaled table. -/
def PurePointRank (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) : Prop :=
  ∀ (c' : Edge (oldIncidence pos) → ℝ) (F : Fin q → M → ℝ),
    (∀ a, F (oldPointSlot (name.trans expandName) a) = raw (.inl (.inr (.inr (.inr (.inl a)))))) →
    ∀ x u, (∑ i, u i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
      (∀ i ∉ range (oldPointSlot (name.trans expandName)), u i = 0) →
      (combination (fun i => formalRow c' ((name.trans expandName) i)) u).rank ≤ 2

/-- A single original numerical test proves the statement uniformly in
every later set of bank strengths, line shifts, and edge scales. -/
theorem purePoint_of_tests (pos : 0<n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (w : CharacterNumbers n U V (Bank n)) (ρ sf : OldLine n → M → ℝ)
    (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (prog : MaterialFlagProgram (I := I) (pointShift c) (originalFields (characterPhysicalFields w (fun i => raw (.inl i)))) ρ sf)
    (tests : ∀ (z : atlas.centers) x (hx : x ∈ (extChartAt I (z : M)).source),
      programRowTests (I := I) pos l r hl hr c name w ρ 0 raw x (materialChartBasis b hx)) :
    PurePointRank (I := I) pos name raw := by
  intro c' F hF x u hrel hp
  obtain ⟨z,hx,_⟩ := atlas.covers x
  let o := activeLine ρ x
  let θ : Fin 2 → M → ℝ := 0
  let en (a : Fin 2) := θ a x = 0
  let β := materialChartBasis b hx
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let G := characterPhysicalFields w (fun i => raw (.inl i))
  let supp (j : Edge (oldIncidence pos)) := raw (.inr (.inl j))
  let bank (a : Fin 2) (j : PaidName (Quints n) (Triples n)) := raw (.inr (.inr (a,j)))
  let F₀ := scalar layout c G ρ supp θ bank
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  let D := combination B u
  let fields := rewrittenFundedFields layout (starFields o c G ρ supp) θ bank
  let P := basisFirstMatrix β (fun j => intrinsicScalarFirst (I := I) (fields j) x)
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let act := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a)
  let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ act raw
  let eff := characterPhysicalFields w (fun i => atoms (names i))
  let P₁ := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (eff i) x)
  have hsum : (∑ i, u i • intrinsicScalarSquare (I := I) (F₀ (name i)) x) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hrel
    intro i _
    by_cases hi : i ∈ range (oldPointSlot (name.trans expandName))
    · obtain ⟨a,rfl⟩ := hi
      have he : name (oldPointSlot (name.trans expandName) a) = .inl (.inl a) := name.apply_symm_apply _
      rw [he,hF,show F₀ (.inl (.inl a)) = _ from scalar_point_raw pos w raw layout c ρ θ a]
    · simp [hp i hi]
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hraw (.inl j))
  have hz := (scalar_square_relation layout c G ρ sf supp θ bank prog hG (fun j => hraw _)
    (fun _ => contMDiff_const) (fun _ _ => hraw _) (fun _ _ => le_rfl) name x β u).mp hsum
  have sym : D.IsSymm := purePoint_square_symmetric _ u
  have col (i) (hi : i ∈ columnSet D) : (P₁.submatrix id f).col i = P.col i := by
    exact congrArg (fun φ => fun j => intrinsicScalarFirst (I := I) φ x (β j))
      (live_material_potentials pos w layout c ρ θ o en raw i
        (funded_columns_live layout en (keptScale c o) (name.trans (fullEquiv o)) u hi))
  have ht := tests z x hx
  have hshort : unrelatedCount (ordinarySlots name) u ≤ 3*n := by rw [purePoint_unrelated_zero name u hp]; omega
  apply (purePoint_reduced_rank layout en c c' name o u hp).trans
  exact purePoint_rank_from_live P (P₁.submatrix id f) B u sym col hz (ht.1 u hshort)

/-- The interface used by donor selection. Neither the cutoffs nor the
edge coefficients or numerical table need coincide with those used to
establish the raw point property. -/
theorem PurePointRank.on_scalar {pos : 0<n} {name : Fin q ≃ FullPositions n pos I₀}
    {raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ} (good : PurePointRank (I := I) pos name raw)
    (w : CharacterNumbers n U V (Bank n)) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) :
    let F := scalar layout c (characterPhysicalFields w (fun i => raw (.inl i))) ρ (fun z => raw (.inr (.inl z)))
      θ (fun a z => raw (.inr (.inr (a,z))))
    ∀ x u, (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) = 0 →
      (∀ i ∉ range (oldPointSlot (name.trans expandName)), u i = 0) →
      (combination (fun i => formalRow c ((name.trans expandName) i)) u).rank ≤ 2 := by
  intro F
  apply good c (fun i => F (name i))
  intro a
  have h : name (oldPointSlot (name.trans expandName) a) = .inl (.inl a) := name.apply_symm_apply _
  rw [h]
  exact scalar_point_raw pos w raw layout c ρ θ a

/-- Full measure on the same affine parameter conditional on any of the
original generic numerical slices. Only the unweighted original point
fields occur in the conclusion. -/
theorem ae_purePoint_rank [CompactSpace M] (pos : 0<n) (hn : 12 ≤ n)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (name : Fin q ≃ FullPositions n pos I₀) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), PurePointRank (I := I) pos name (affineGlobalField atlas f₀ (coords t)) := by
  let l (_ : Fin 2) (_ : Triples n) := (1:ℝ)
  let c (_ : Edge (oldIncidence pos)) := (1:ℝ)
  have hl (a j) : l a j ≠ 0 := one_ne_zero
  have hc (j) : c j ≠ 0 := one_ne_zero
  obtain ⟨old,_,bank,_,lib,main⟩ := ae_funded_rewritten_sections pos hn hnL hnS hsize e idx u₀ v₀
    atlas coords num f₀ hf b l l hl hl c hc name
  filter_upwards [main] with u hu
  intro hw
  filter_upwards [hu hw] with t ht
  obtain ⟨ρ,_,sf,_,prog,tests⟩ := ht
  exact purePoint_of_tests pos l l hl hl c name (num u) ρ sf atlas b _
    (fun j => (hf j).add (finiteJetField_contMDiff atlas (coords t) j))
    prog (tests 0 lib.zero_mem)

/-- On the absolute numerical capacity tail the raw-only full-measure
election can be made before even the numerical tuple is selected. -/
theorem ae_raw_purePoint_rank [CompactSpace M] (pos : 0<n) (hn : 12 ≤ n)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (hcap : (absoluteSmallPivotRegisterCapacity 6000000000).choose ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (name : Fin q ≃ FullPositions n pos I₀) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), PurePointRank (I := I) pos name (affineGlobalField atlas f₀ (coords t)) := by
  let Δ := extendedDegree (oldDegree n)
  let K := 10000*(Δ+1)
  have hall := ae_purePoint_rank pos hn hnL hnS hsize e idx u₀ v₀ atlas coords num f₀ hf b name
  have hΔ : Δ ≤ 6000000000*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num))
  have hK : K ≤ selectedRegisterWidth n :=
    ((absoluteSmallPivotRegisterCapacity 6000000000).choose_spec n hcap Δ hΔ).trans (min_le_left _ _)
  let W := {w : CharacterNumbers n U V (Bank n) | smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) K w}
  have hopen : IsOpen (num ⁻¹' W) := (smallNumericalRegisters_open K).preimage num.continuous
  let whole : Set (CharacterNumbers n U V (Bank n)) := Set.univ
  have wholeOpen : IsOpen whole := isOpen_univ
  have wholeNonempty : whole.Nonempty := ⟨0,Set.mem_univ _⟩
  have enoughU : K ≤ Fintype.card U := hK.trans (by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective u₀ u₀.injective)
  have enoughV : K ≤ Fintype.card V := hK.trans (by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective v₀ v₀.injective)
  have chosen : (whole ∩ W).Nonempty := smallNumericalRegisters_in_open
    (O := OldLine n) (U := U) (A := Bank n) (L := V) (B := Bank n) (R := V)
    (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) K enoughU enoughV enoughV
    whole wholeOpen wholeNonempty
  obtain ⟨w,_,hw⟩ := chosen
  have hne : (num ⁻¹' W).Nonempty := ⟨num.symm w,by simpa [W] using hw⟩
  obtain ⟨u,hu,he⟩ := ((frequently_ae_mem_iff.mpr (hopen.measure_pos volume hne).ne').and_eventually hall).exists
  exact he hu

#print axioms purePoint_reduced_rank
#print axioms ae_raw_purePoint_rank

end CriticalEmbedding.Coefficients.FlagStarRows
