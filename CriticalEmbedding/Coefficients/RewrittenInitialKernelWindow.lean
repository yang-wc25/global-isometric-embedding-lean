import CriticalEmbedding.Coefficients.RewrittenPrefixElection
import CriticalEmbedding.Coefficients.RewrittenComplexSection
import CriticalEmbedding.Coefficients.FundedReserveMenu
import CriticalEmbedding.Coefficients.IntegerMasterRows

/-! # Compact all-plane bounds for the initial rewritten rows

The incidence estimate is applied to the elementary frame at the active
flag. The initial row relation bound is then transported through the
globally defined scalar functions, so the numerical neighborhood also
covers points at which the flag and bank cutoffs turn off. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.RewrittenPrefix

open Matrix Set Function Manifold ComplexPrefix PhysicalPrefix MaterialDirection FundedRestricted FundedDirection
  FundedPrefixInventory Continuation Incidence FlagStarRows DenseRewrittenFunding DenseFundedCharacters
  Incidence.LargeSupport Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph Incidence.MasterGroup
  Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.PhysicalRegister
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Rows

variable {a n h q : ℕ}

def firstTable (T : Matrix (Fin a) (Fin n) ℂ) (α : Fin h → Fin n → ℝ) :=
  Matrix.of (restrictedInitial T (fun j => ordinaryRow (realCoefficientSlice n (α j))))

private def firstDecode (α : Fin h → Fin n → ℝ) : (Fin h → ℂ) →ₗ[ℂ] Ambient n :=
  Fintype.linearCombination ℂ (fun j => ordinaryRow (realCoefficientSlice n (α j)))

private theorem firstDecode_rows (α : Fin h → Fin n → ℝ) :
    materialRows (1 : Ambient n) (firstDecode α) = fun j => ordinaryRow (realCoefficientSlice n (α j)) := by
  funext j
  simp only [materialRows,firstDecode,Fintype.linearCombination_apply_single,one_smul,push_apply,
    Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

private theorem firstDecode_symm (α : Fin h → Fin n → ℝ) (u : Fin h → ℂ) : (firstDecode α u).IsSymm := by
  ext i j
  change (∑ k, u k • ordinaryRow (realCoefficientSlice n (α k))) j i =
    (∑ k, u k • ordinaryRow (realCoefficientSlice n (α k))) i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,ordinaryRow,Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun t : ℂ => u k • t) (mul_comm _ _)

theorem firstTable_kernel (T : Matrix (Fin a) (Fin n) ℂ) (α : Fin h → Fin n → ℝ) :
    (firstTable T α).transpose.mulVecLin.ker = (materialCoefficientTable T (firstDecode α)).mulVecLin.ker := by
  unfold firstTable
  rw [← firstDecode_rows α,transpose_kernel_eq_namedGram _ _ _ (firstDecode_symm α),Matrix.mul_one]

/-- A single ball for the actual restricted initial table on a compact
spatial host. Its seed may have different graph representations on
different strata of that host. -/
theorem compactFirstTable {P X : Type*} [PseudoMetricSpace P] [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (base : P) (α : P × X → Fin h → Fin n → ℝ)
    (hα : ∀ i j, Continuous (fun y => α y i j)) (loss : ℕ)
    (seed : ∀ x ∈ K, ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank = a →
      Module.finrank ℂ (firstTable T (α (base,x))).transpose.mulVecLin.ker ≤ loss) :
    ∃ U : Set P, IsOpen U ∧ base ∈ U ∧ ∀ w ∈ U, ∀ x ∈ K, ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank=a →
      Module.finrank ℂ (firstTable T (α (w,x))).transpose.mulVecLin.ker ≤ loss := by
  let A (_ : P × X) := (1 : Ambient n)
  let F (y : P × X) := firstDecode (α y)
  have hF (j : Fin h) : Continuous (fun y => F y (Pi.single j 1)) := by
    simp only [F,firstDecode,Fintype.linearCombination_apply_single,one_smul]
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    exact (Complex.continuous_ofReal.comp (hα j i)).mul (Complex.continuous_ofReal.comp (hα j k))
  have dim (y : P × X) (H₀ : Matrix (Fin a) (Fin n) ℂ) :
      Module.finrank ℂ (firstTable H₀ (α y)).transpose.mulVecLin.ker =
      Module.finrank ℂ (materialCoefficientTable (H₀ * A y) (F y)).mulVecLin.ker := by
    let size (V : Submodule ℂ (Fin h → ℂ)) := Module.finrank ℂ V
    let tableSize (B : Matrix (Fin a) (Fin n) ℂ) := size (materialCoefficientTable B (F y)).mulVecLin.ker
    have right : H₀ * A y = H₀ := Matrix.mul_one H₀
    exact (congrArg size (firstTable_kernel H₀ (α y))).trans (congrArg tableSize right.symm)
  obtain ⟨δ,hδ,good⟩ := compactAllPlanes_relationDimensionWindow (a := a) K hK base A continuous_const F hF loss (by
    intro x hx T hT
    exact (dim (base,x) T).ge.trans (seed x hx T hT))
  refine ⟨Metric.ball base δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,?_⟩
  intro w hw x hx T hT
  exact (dim (w,x) T).le.trans (good w (Metric.ball_subset_closedBall hw) x hx T hT)

/-- Scaling each row by its own nonzero real factor preserves the actual
complex relation dimension after restriction to an arbitrary plane. -/
theorem firstTable_scale (T : Matrix (Fin a) (Fin n) ℂ) (α : Fin h → Fin n → ℝ)
    (s : Fin h → ℝ) (hs : ∀ i, s i ≠ 0) :
    Module.finrank ℂ (firstTable T (fun i k => s i*α i k)).transpose.mulVecLin.ker =
      Module.finrank ℂ (firstTable T α).transpose.mulVecLin.ker := by
  let d : Fin h → ℂ := fun i => (s i : ℂ)^2
  have hd : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hs i))
  have row (i : Fin h) : ordinaryRow (realCoefficientSlice n (fun j => s i*α i j)) =
      d i • ordinaryRow (realCoefficientSlice n (α i)) := by
    ext k j
    change ((s i*α i k : ℝ) : ℂ)*((s i*α i j : ℝ) : ℂ) = (s i : ℂ)^2*((α i k : ℂ)*(α i j : ℂ))
    push_cast
    ring
  have mat : firstTable T (fun i k => s i*α i k) = Matrix.diagonal d * firstTable T α := by
    ext i j
    simp only [firstTable,Matrix.diagonal_mul,Matrix.of_apply,restrictedInitial,row]
    let Q := liftStress T (Pi.single j 1)
    rw [FundedRestricted.pair_comm _ Q,map_smul,FundedRestricted.pair_comm Q]
    rfl
  have hr := Matrix.rank_mul_eq_left_of_det_ne_zero (Matrix.diagonal d) (firstTable T α).transpose hd
  have hrank : (firstTable T (fun i k => s i*α i k)).transpose.rank = (firstTable T α).transpose.rank := by
    rw [mat,Matrix.transpose_mul,Matrix.diagonal_transpose]
    exact hr
  have h₁ := (firstTable T (fun i k => s i*α i k)).transpose.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (firstTable T α).transpose.mulVecLin.finrank_range_add_finrank_ker
  change (firstTable T (fun i k => s i*α i k)).transpose.rank + _ = _ at h₁
  change (firstTable T α).transpose.rank + _ = _ at h₂
  omega

end Rows

section PhysicalSeed

variable {I₀ U V E H M Mark : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Fintype Mark]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n q a v : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private def augmentedReserve (pos : 0<n) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) :
    (Fin (2*n*(Nat.sqrt n+1)) ⊕ Edge (oldIncidence pos)) ↪ (I₀ ⊕ Edge (oldIncidence pos)) :=
  reserve.sumMap (Function.Embedding.refl _)

/-- The reserve diagonals and every possible moved edge fit in the
elected sparse menu. Only one diagonal is used in each augmented
ordinary row, all of which were empty in the special graph. -/
theorem rewritten_reserve_menu (hn : 9 ≤ n) (pos : 0<n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) :
    let W := I₀ ⊕ Edge (oldIncidence pos)
    let allName := (Fintype.equivFin (FullPositions n pos W)).symm
    let L := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ), (∀ i, c i ≠ 0) →
      ∀ j, (j ∉ ordinarySlots allName ∨ ∃ u, j = ordinarySlot allName (augmentedReserve pos reserve u)) →
      ((fundedSquares L en c allName j).submatrix e e).map (algebraMap ℝ ℂ) ∈ graphStressSpace g.val := by
  intro W allName L
  let R := augmentedReserve pos reserve
  let idx := (Fintype.equivFin (Fin (2*n*(Nat.sqrt n+1)) ⊕ Edge (oldIncidence pos))).symm
  let order := idx.toEmbedding.trans R
  let own := reserveOwner e order
  let Z := Finset.univ.map own
  obtain ⟨g,hzero,hsp⟩ := special_menu_with_empty_ordinary (k := Fintype.card (FullPositions n pos W)) hn e l r hl hr
  have hedge : Fintype.card (Edge (oldIncidence pos)) ≤ 20*n*(Nat.sqrt n+1) := by
    rw [← Nat.card_eq_fintype_card,oldFlagCount pos]
    have hp := order_le_sqrt pos
    calc
      4*n*(2^retainedPlaneExponent n+1) ≤ 4*n*(5*(Nat.sqrt n+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hZ : Z.card ≤ 22*n*(Nat.sqrt n+1) := by
    simp only [Z,Finset.card_map,Finset.card_univ,Fintype.card_fin,Fintype.card_sum]
    have h : 22*n*(Nat.sqrt n+1) = 2*n*(Nat.sqrt n+1)+20*n*(Nat.sqrt n+1) := by ring
    omega
  let stars := includeIsolatedDiagonals g.val Z
  have degree (j : Fin v) : (stars j).card ≤ extendedDegree (oldDegree n)+1 := by
    by_cases hj : j ∈ Z
    · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hj
      have he : g.val (own t) = ∅ := hzero (order t)
      simp [stars,includeIsolatedDiagonals,hj,he]
    · simpa only [stars,includeIsolatedDiagonals,if_neg hj] using g.property.1 j
  have area : (∑ j, (stars j).card) ≤ 6000000000*n*(Nat.sqrt n+1) := by
    calc
      _ ≤ (∑ j, (g.val j).card)+Z.card := (includeIsolatedDiagonals_bill g.val Z).2
      _ ≤ 5922000000*n*(Nat.sqrt n+1)+22*n*(Nat.sqrt n+1) := Nat.add_le_add g.property.2 hZ
      _ = 5922000022*n*(Nat.sqrt n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨⟨stars,degree,area⟩,?_⟩
  rintro en c hc j (hj | ⟨u,rfl⟩)
  · exact previous_mem _ _ (hsp en c hc allName j hj)
  · have matrixEq := ordinary_row_matrix (b := colors n) L en c allName e (R u)
    apply (congrArg (fun A : Ambient v => A ∈ graphStressSpace stars) matrixEq).mpr
    apply single_isolate_mem g.val Z
    exact Finset.mem_map.mpr ⟨idx.symm u,Finset.mem_univ _,congrArg (fun i => e.symm (ordinaryVertex (R i))) (idx.apply_symm_apply u)⟩

private theorem paid_in_ambient (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) (erased : Finset (Fin q)) (o : Option (OldLine n)) :
    let allName := (Fintype.equivFin (FullPositions n pos (I₀ ⊕ Edge (oldIncidence pos)))).symm
    let idx := nameInclusion o (name.trans (fullEquiv o)) allName
    let src := initial (ordinarySlot name) reserve erased
    ∀ j, idx (src j) ∉ ordinarySlots allName ∨ ∃ u, idx (src j) = ordinarySlot allName (augmentedReserve pos reserve u) := by
  intro allName idx src j
  by_cases h : idx (src j) ∈ ordinarySlots allName
  · obtain ⟨w,_,hw⟩ := Finset.mem_map.mp h
    right
    cases w with
    | inr k => exact ⟨.inr k,hw.symm⟩
    | inl i =>
      have ord (i : I₀) : idx (ordinarySlot name i) = ordinarySlot allName (.inl i) := by
        apply allName.injective
        simp [idx,nameInclusion,ordinarySlot,ordinaryName,fullEquiv,nameEquiv,ambientName,isolateEmbedding]
      have hi := idx.injective (hw.symm.trans (ord i).symm)
      rcases initial_paid (ordinarySlot name) reserve erased j with hn | ⟨k,hk⟩
      · apply False.elim
        apply hn
        rw [show initial (ordinarySlot name) reserve erased j = ordinarySlot name i from hi]
        exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · have he := (ordinarySlot name).injective (hi.symm.trans hk)
        exact ⟨.inl k,hw.symm.trans (congrArg (fun z : I₀ => ordinarySlot allName (.inl z)) he)⟩
  · exact Or.inl h

/-- Read the seed directly on the physical scalar list. Its rows are the
special entries and the reserved ordinary entries in their true order,
after any of the allowed deletions. -/
theorem initial_bound_of_program (hn : 9 ≤ n) (pos : 0<n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (w : CharacterNumbers n U V (Bank n)) (m : MasterChoices n)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) (erased : Finset (Fin q))
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hnρ : ∀ l y, 0 ≤ ρ l y) (hd : ∀ j k, j ≠ k → Disjoint (tsupport (ρ j)) (tsupport (ρ k)))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hnθ : ∀ a y, 0 ≤ θ a y)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (β : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (test : programSparseTests (I := I) pos e m.val.1 m.val.2 (fun a j => (m.property a j).1)
      (fun a j => (m.property a j).2) c w ρ θ raw x β) (T : Matrix (Fin a) (Fin n) ℂ) (ha : n-2 ≤ a) (hT : T.rank=a) :
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let F := scalar (layout m) c G ρ (fun j => raw (.inr (.inl j))) θ (fun i j => raw (.inr (.inr (i,j))))
    let src := initial (ordinarySlot name) reserve erased
    let α j k := intrinsicScalarFirst (I := I) (F (name (src j))) x (β k)
    Module.finrank ℂ (firstTable T α).transpose.mulVecLin.ker ≤ 16*(extendedDegree (oldDegree n)+1) := by
  intro G F src α
  let L := layout m
  let o := activeLine ρ x
  let en (a : Fin 2) := θ a x = 0
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let atoms := effectiveAtoms L c (physicalWeights w) ρ θ (activeSupply o (fun a => ¬ en a)) raw
  let fields := characterPhysicalFields w (fun i => atoms (names i))
  let P := (basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (fields i) x)).submatrix id e
  let allName := (Fintype.equivFin (FullPositions n pos (I₀ ⊕ Edge (oldIncidence pos)))).symm
  let incl := nameInclusion o (name.trans (fullEquiv o)) allName
  let live := src.trans incl
  let row := fundedSquares L en c allName
  let B := namedDecode e row live
  let read := rewrittenScoreFirst pos e L en c name o
  let φ := algebraMap ℝ ℂ
  have first (j) : P.mulVec (read (src j)) = α j := by
    have h := effective_issued_first pos e w m.val.1 m.val.2 (fun a j => (m.property a j).1)
      (fun a j => (m.property a j).2) c name ρ θ hρ hnρ hd hθ hnθ raw hraw x β (1 : Matrix (Fin n) (Fin n) ℝ)
    have prescribed : ((1 : Matrix (Fin n) (Fin n) ℝ) * P).mulVec (read (src j)) =
        (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (α j) := by
      dsimp only [P,fields,atoms,names,read,α,F,G,L,o,en,DenseRewrittenFunding.layout]
      exact h (src j)
    simpa only [Matrix.one_mul,Matrix.one_mulVec] using prescribed
  have rows : materialRows (P.map φ) B = fun j => ordinaryRow (realCoefficientSlice n (α j)) := by
    funext j
    let r₀ := read (src j)
    have hr : (row (live j)).submatrix e e = Funded.covectorSquare r₀ := by
      ext i k
      simp only [row,live,src,incl,nameInclusion,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
        fundedSquares,Equiv.apply_symm_apply,Funded.covectorSquare,Matrix.submatrix_apply,Matrix.of_apply]
      rfl
    have hgram : P*Funded.covectorSquare r₀*P.transpose = Funded.covectorSquare (P.mulVec r₀) :=
      FundedMaterial.evaluate_square P r₀
    let readGram (Q : Matrix (Fin v) (Fin v) ℝ) := (P * Q * P.transpose).map φ
    have expand (Q : Matrix (Fin v) (Fin v) ℝ) :
        P.map φ * Q.map φ * (P.map φ).transpose = readGram Q := by
      simp only [readGram,Matrix.map_mul] <;> rfl
    have readSquare := (congrArg readGram hr).trans (congrArg (fun D₁ : Matrix (Fin n) (Fin n) ℝ =>
      D₁.map φ) hgram)
    have value := congrArg (fun q₁ : Fin n → ℝ => (Funded.covectorSquare q₁).map φ) (first j)
    simp only [materialRows,B,namedDecode,Fintype.linearCombination_apply_single,one_smul,push_apply]
    refine (((expand _).trans readSquare).trans value).trans ?_
    ext i k
    change (algebraMap ℝ ℂ) (α j i * α j k) =
      (algebraMap ℝ ℂ) (α j i) * (algebraMap ℝ ℂ) (α j k)
    exact map_mul _ _ _
  obtain ⟨g,hg⟩ := rewritten_reserve_menu hn pos e m.val.1 m.val.2
    (fun a j => (m.property a j).1) (fun a j => (m.property a j).2) reserve
  have mem (u) : B u ∈ graphStressSpace g.val := by
    change (∑ j, u j • ((row (live j)).submatrix e e).map φ) ∈ graphStressSpace g.val
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hg en c hc _ (paid_in_ambient pos name reserve erased o j))
  have inj := namedDecode_injective e row live (fullTable_faithful L en c hc allName)
  have small := (test g).2 a ha T hT
  have upper := (actualSparseRelationDimension (T*P.map φ) B inj g.val (extendedDegree (oldDegree n))
    g.property.1 (fun u => (mem u).1) (fun u => (mem u).2) small).1
  unfold firstTable
  rw [← rows,transpose_kernel_eq_namedGram T (P.map φ) B (fun u => (mem u).1)]
  exact upper

/-- A plateau chart uses its actual coordinate basis, without a
position-dependent cutoff factor on the first. -/
def plateauInitialBound (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) (A : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (F : Fin q → M → ℝ) : Prop :=
  ∀ (c : A.centers) (x : M), A.bump c x = 1 → ∀ (erased : Finset (Fin q))
    (a : ℕ), n-2 ≤ a → ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank=a →
    let src := initial (ordinarySlot name) reserve erased
    Module.finrank ℂ (firstTable T (fun i j => atlasScalarFirst A b (F (src i)) x (c,j))).transpose.mulVecLin.ker ≤
      16*(extendedDegree (oldDegree n)+1)

theorem compactPlateauInitialBound {P : Type*} [PseudoMetricSpace P] [CompactSpace M]
    (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : P → Fin q → M → ℝ) (hF : ∀ i, AtlasFirstFamily A b (fun w => F w i))
    (base : P) (seed : plateauInitialBound pos name reserve A b (F base)) :
    ∃ J : Set P, IsOpen J ∧ base ∈ J ∧ ∀ w ∈ J, plateauInitialBound pos name reserve A b (F w) := by
  let Mark := A.centers × Finset (Fin q) × Fin (n+1)
  let stack (k : Mark) (w : P) := ∀ x : M, A.bump k.1 x = 1 → n-2 ≤ k.2.2.val →
    ∀ T : Matrix (Fin k.2.2.val) (Fin n) ℂ, T.rank=k.2.2.val →
    let src := initial (ordinarySlot name) reserve k.2.1
    Module.finrank ℂ (firstTable T (fun i j => atlasScalarFirst A b (F w (src i)) x (k.1,j))).transpose.mulVecLin.ker ≤
      16*(extendedDegree (oldDegree n)+1)
  have each (k : Mark) : ∃ J : Set P, IsOpen J ∧ base ∈ J ∧ ∀ w ∈ J, stack k w := by
    let K := {x : M | A.bump k.1 x = 1}
    have hK : IsCompact K := (isClosed_eq (A.bump k.1).continuous continuous_const).isCompact
    let src := initial (ordinarySlot name) reserve k.2.1
    let read (y : P × M) i j := atlasScalarFirst A b (F y.1 (src i)) y.2 (k.1,j)
    by_cases ha : n-2 ≤ k.2.2.val
    · obtain ⟨J,hJ,hb,ok⟩ := compactFirstTable (a := k.2.2.val) K hK base read
        (fun i j => (hF (src i)).2 (k.1,j)) (16*(extendedDegree (oldDegree n)+1))
        (fun x hx => seed k.1 x hx k.2.1 k.2.2.val ha)
      exact ⟨J,hJ,hb,fun w hw x hx _ => ok w hw x hx⟩
    · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ _ h => (ha h).elim⟩
  choose J hJ hb ok using each
  refine ⟨⋂ k, J k,isOpen_iInter_of_finite hJ,mem_iInter.mpr hb,?_⟩
  intro w hw c x hx del a ha T hT
  have hle : a ≤ n := by simpa only [hT,Fintype.card_fin] using T.rank_le_card_width
  let k : Mark := (c,del,⟨a,by omega⟩)
  exact ok k w (mem_iInter.mp hw k) x hx ha T hT

theorem plateauInitialBound.scale (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : Fin q → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) (s : Fin q → ℝ) (hs : ∀ i, s i ≠ 0)
    (pass : plateauInitialBound pos name reserve A b F) :
    plateauInitialBound pos name reserve A b (fun i x => s i*F i x) := by
  intro c x hx del a ha T hT
  let src := initial (ordinarySlot name) reserve del
  let α i j := atlasScalarFirst A b (F (src i)) x (c,j)
  have rows (i) (j : Fin n) : atlasScalarFirst A b (fun y => s (src i)*F (src i) y) x (c,j) = s (src i)*α i j := by
    have hsm : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => s (src i)*F (src i) y) := contMDiff_const.mul (hf _)
    rw [atlasScalarFirst_intrinsic A b _ hsm]
    change intrinsicScalarFirst (I := I) (fun y => s (src i)*F (src i) y) x _ = _
    rw [intrinsicFirst_const_mul _ (hf _) _ x]
    change _ = s (src i)*atlasScalarFirst A b (F (src i)) x (c,j)
    rw [atlasScalarFirst_intrinsic A b _ (hf _)]
    rfl
  dsimp only
  change Module.finrank ℂ (firstTable T (fun i j => atlasScalarFirst A b (fun y => s (src i)*F (src i) y) x (c,j))).transpose.mulVecLin.ker ≤ _
  let size := fun α₀ : Fin ((specials (ordinarySlot name) del).card+
    (isolates (ordinarySlot name) reserve del).card) → Fin n → ℝ =>
    Module.finrank ℂ (firstTable T α₀).transpose.mulVecLin.ker
  have scaled := congrArg size (funext fun i => funext (rows i))
  exact scaled.le.trans ((firstTable_scale T α (fun i => s (src i)) (fun i => hs _)).le.trans
    (pass c x hx del a ha T hT))

/-- One numerical neighborhood for the restored scalar list, obtained
from the actual rewritten complex section at the real numerical seed.
The old and bank cutoffs, the raw fields and the ordered reserve stay
fixed for every candidate in this neighborhood. -/
theorem integer_initial_window [CompactSpace M] (hn : 9 ≤ n) (pos : 0<n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (name : Fin q ≃ FullPositions n pos I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hnρ : ∀ l y, 0 ≤ ρ l y) (hd : ∀ j k, j ≠ k → Disjoint (tsupport (ρ j)) (tsupport (ρ k)))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hnθ : ∀ a y, 0 ≤ θ a y)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (base : AllCoordinates n pos U V) (hc : ∀ i, base.1.2 i ≠ 0)
    (test : ∀ c : A.centers, ∀ x (hx : x ∈ (extChartAt I (c : M)).source),
      programSparseTests (I := I) pos e base.2.val.1 base.2.val.2
        (fun a j => (base.2.property a j).1) (fun a j => (base.2.property a j).2)
        base.1.2 base.1.1 ρ θ raw x (materialChartBasis b hx)) :
    ∃ J : Set (AllCoordinates n pos U V), IsOpen J ∧ base ∈ J ∧
      ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
        ((z.normalized axis,z.normalizedShift),m) ∈ J →
        plateauInitialBound pos name reserve A b (restoredScalarList pos axis z m name ρ θ raw) := by
  let W := AllCoordinates n pos U V
  let atoms (i : Original n I₀ V U) := raw (.inl i)
  let G (v : W) := characterPhysicalFields v.1.1 atoms
  let sh (v : W) := v.1.2
  let F (v : W) (i : Fin q) := scalar (layout v.2) (sh v) (G v) ρ (fun j => raw (.inr (.inl j))) θ
    (fun a j => raw (.inr (.inr (a,j)))) (name i)
  have hG (i) : AtlasFirstFamily A b (fun v : W => G v i) := numericalScalar_atlasFirstFamily A b
    (fun v : W => v.1.1) (continuous_fst.comp continuous_fst) atoms (fun j => hraw _) (channel i)
  have hsh (j) : Continuous (fun v : W => sh v j) := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have fam := rewritten_family pos A b (fun v : W => v.2) continuous_snd sh hsh (fun i v => G v i) hG ρ
    (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) hρ (fun _ => hraw _) hθ (fun _ _ => hraw _)
  have seed : plateauInitialBound pos name reserve A b (F base) := by
    intro c x hplateau erased a ha H₀ hH
    have hx := (A.bump c).tsupport_subset_extChartAt_source
      (subset_tsupport _ (show A.bump c x ≠ 0 by rw [hplateau]; norm_num))
    let src := initial (ordinarySlot name) reserve erased
    have equality (i : Fin q) (j : Fin n) : atlasScalarFirst A b (F base i) x (c,j) =
        intrinsicScalarFirst (I := I) (F base i) x (materialChartBasis b hx j) := by
      rw [atlasScalarFirst_intrinsic A b _ ((fam (name i)).1 base)]
      change _ = mvfderiv I (F base i) x _
      simp only [atlasDirectionVector,dif_pos hx,hplateau,one_smul,materialChartBasis,Module.Basis.map_apply]
      rfl
    dsimp only
    let size := fun α₀ : Fin ((specials (ordinarySlot name) erased).card+
      (isolates (ordinarySlot name) reserve erased).card) → Fin n → ℝ =>
      Module.finrank ℂ (firstTable H₀ α₀).transpose.mulVecLin.ker
    have points := congrArg size (funext fun i => funext (equality (src i)))
    exact points.le.trans (initial_bound_of_program hn pos e base.1.1 base.2 base.1.2 hc name reserve erased
      ρ θ hρ hnρ hd hθ hnθ raw hraw x (materialChartBasis b hx) (test c x hx) H₀ ha hH)
  obtain ⟨J,hJ,hbase,good⟩ := compactPlateauInitialBound pos name reserve A b F (fun i => fam (name i)) base seed
  refine ⟨J,hJ,hbase,?_⟩
  intro z m hz
  let v : W := ((z.normalized axis,z.normalizedShift),m)
  let s : OldLine n → ℝ := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂
  let scale (a : Fin 2) := (z.masterScale a : ℝ)
  let sc (i : Fin q) := heldScalarScale s scale (name i)
  have hsc (i : Fin q) : sc i ≠ 0 := by
    rcases hi : name i with (pt | (j | k)) | ⟨a,k⟩
    · simp [sc,hi,heldScalarScale]
    · simpa [sc,hi,heldScalarScale,s] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
    · simp [sc,hi,heldScalarScale]
    · simpa only [sc,hi,heldScalarScale,scale] using
        (Nat.cast_ne_zero.mpr (z.masterPositive a).1.ne' : (z.masterScale a : ℝ) ≠ 0)
  have hshift : z.actualShift = fun j => s j.val.1*z.normalizedShift j := funext z.restored
  have he : characterPhysicalFields (Iso := I₀) (z.integerRead axis) atoms =
      fun i x => vertexScalarScale s scale i * G v i x := by
    funext i x
    let singlePoint (k : Original n I₀ V U) (_ : Unit) := atoms k x
    exact congrFun (characterPhysicalFields_integer z axis singlePoint i) ()
  have restore : restoredScalarList pos axis z m name ρ θ raw = fun i x => sc i*F v i x := by
    funext i
    let assemble (c : PhysicalShift n pos) (fields : PhysicalVertices n I₀ → M → ℝ) : M → ℝ :=
      scalar (m := codeDimension (oldDegree n)) (layout m) c fields ρ
        (fun j x => s j.val.1 * raw (.inr (.inl j)) x) θ
        (fun a j x => scale a * raw (.inr (.inr (a,j))) x) (name i)
    exact (congrArg₂ assemble hshift he).trans (rewrittenScalar_scaled (layout m) z.normalizedShift (G v) ρ
      (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j)))) s scale (name i))
  rw [restore]
  exact plateauInitialBound.scale pos name reserve A b (F v) (fun i => (fam (name i)).1 v) sc hsc (good v hz)

end PhysicalSeed

#print axioms compactFirstTable
#print axioms rewritten_reserve_menu
#print axioms initial_bound_of_program
#print axioms compactPlateauInitialBound
#print axioms integer_initial_window

end CriticalEmbedding.Coefficients.RewrittenPrefix
