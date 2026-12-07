import CriticalEmbedding.Coefficients.RewrittenLiveRows
import CriticalEmbedding.Incidence.ActualProtectedCopies

/-! Pointwise corank of the actual funded scalar map, shared by the
short/long and union tests and by both bank rank tests. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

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

private theorem supported_kernel_enumeration {A : Type*} {i₁ i₂ : Fintype A} {a : ℕ}
    {P Q : Matrix (Fin a) A ℝ} {S T : Set A} (firsts : P=Q) (columns : S=T) :
    (letI : Fintype A := i₁; Module.finrank ℝ (Funded.supportedFirstKernel P S))=
      (letI : Fintype A := i₂; Module.finrank ℝ (Funded.supportedFirstKernel Q T)) := by
  cases Subsingleton.elim i₁ i₂
  cases firsts
  cases columns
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

/-- The physically enabled-bank test for a reduced matrix is inherited
from its padded original support and the unchanged basic columns. -/
theorem enabled_reduced (pos : 0 < n) (hn : 9 ≤ n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (o : Option (OldLine n)) (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) w)
    (α : RawNames n (I₀ ⊕ Edge (oldIncidence pos)) V V U → Fin n → ℝ)
    (hL : en 0 → (Matrix.of fun k (j : V) => α (.inl j) k).rank = Fintype.card V)
    (hR : en 1 → (Matrix.of fun k (j : V) => α (.inr (.inl j)) k).rank = Fintype.card V) :
    let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
    let P := frame (fun j => w (.inr (.inr j))) (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j)))) α
    ∀ u, (combination B u).rank ≤ 2 → ∀ a, en a →
      LinearIndependent ℝ (fun j : {i // i ∈ columnSet (combination B u) ∧ tag i = some a} => P.col (f j.val)) := by
  intro emb layout B P u hu a ha
  let D := combination B u
  let Z := paddedSquare emb D
  let v' := PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))
  let e := (Fintype.equivFin v').symm
  obtain ⟨whole,hdeg,hsup,_⟩ := rewritten_row_graph hn pos e l r hl hr en c hc name o
  let S (i : v') := (whole (e.symm i)).map e.toEmbedding
  have registered : rewrittenRegisteredMatrix layout en c name o e u=Z.submatrix e e := by
    unfold rewrittenRegisteredMatrix
    apply congrArg (fun H : Matrix v' v' ℝ => H.submatrix e e)
    exact padded_square_enumeration emb rfl
  have hZsym : Z.IsSymm := by
    ext i j
    change Z j i=Z i j
    have eq := (hsup u).1.apply (e.symm i) (e.symm j)
    rw [registered] at eq
    simpa only [Matrix.submatrix_apply,e.apply_symm_apply] using eq
  have hZsupported (i j : v') (hj : j ∉ S i) : Z i j = 0 := by
    have h := (hsup u).2 (e.symm i) (e.symm j) (fun h => hj (Finset.mem_map.mpr ⟨_,h,e.apply_symm_apply _⟩))
    rw [registered] at h
    simpa only [Matrix.submatrix_apply,e.apply_symm_apply] using h
  have hdeg' (i : v') : (S i).card ≤ extendedDegree (oldDegree n)+1 := by simpa [S] using hdeg (e.symm i)
  have hcard := (columns_card Z hZsym S hZsupported hdeg').trans
    (Nat.mul_le_mul_right _ ((paddedSquare_rank emb D).le.trans hu))
  have bank := enabled_columns (fun j => w (.inr (.inr j))) hw (fun i j => w (.inl (i,j)))
    (fun i j => w (.inr (.inl (i,j)))) α Z (hcard.trans (by omega)) en hL hR a ha
  let sub (i : {j // j ∈ columnSet D ∧ tag j = some a}) : {j // j ∈ columnSet Z ∧ tag j = some a} :=
    ⟨emb i.val,by
      refine ⟨?_,?_⟩
      · change emb i.val ∈ columnSet (paddedSquare emb D)
        rw [paddedSquare_columns]
        exact ⟨i.val,i.property.1,rfl⟩
      · rcases i with ⟨x | ⟨a',j⟩,hv,ht⟩
        · cases ht
        · exact ht⟩
  have inj : Injective sub := by
    intro i j he
    exact Subtype.ext (emb.injective (congrArg Subtype.val he))
  exact bank.comp sub inj

set_option maxHeartbeats 800000 in
/-- Once the active program covers the basic rank losses, the actual
measured tensor family has corank at most one. The auxiliary sample is
identified on the full support of every nonzero row. -/
theorem material_corank_and_paid_group_at (pos : 0 < n) (hn : 9 ≤ n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) w)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hpos : ∀ a x, 0 ≤ θ a x)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (center : M) (t : Fin p → ℝ) (x : M) (hx : x ∈ (extChartAt I center).source) :
    let raw := affineGlobalField atlas f₀ (coords t)
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
    let y := extChartAt I center x
    let α := rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _) center (t,y)
    MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
    programRowTests (I := I) pos l r hl hr c name w ρ θ raw x (materialChartBasis b hx) →
    (∀ u, 3*n < unrelatedCount (ordinarySlots name) u → (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) ≠ 0) →
    (θ 0 x = 0 → (Matrix.of fun k (j : V) => α (.inl j) k).rank = Fintype.card V) →
    (θ 1 x = 0 → (Matrix.of fun k (j : V) => α (.inr (.inl j)) k).rank = Fintype.card V) →
    Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F (name i)) x)).ker ≤ 1 ∧
    ∀ u : Fin q → ℝ, u ≠ 0 → (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) = 0 →
      ∀ a, θ a x = 0 → ActualCopies.OnePaidGroup (fun j => u (name.symm (.inr (a,j)))) := by
  intro raw G layout F y α prog tests hlong hL hR
  let o := activeLine ρ x
  let en a := θ a x = 0
  let β := materialChartBasis b hx
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let supp (s : Edge (oldIncidence pos)) := raw (.inr (.inl s))
  let bank (a : Fin 2) (j : PaidName (Quints n) (Triples n)) := raw (.inr (.inr (a,j)))
  let fields := rewrittenFundedFields layout (starFields o c G ρ supp) θ bank
  let P := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let act := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a)
  let read := fixedFirsts atlas coords f₀ center act (slotBase layout c physicalWeights w) (slotCutoff ρ θ) b names (t,y)
  let T := effectiveAtoms layout c (physicalWeights w) ρ θ act raw
  let eff := characterPhysicalFields w (fun i => T (names i))
  let P₁ := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (eff i) x)
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  let Z (u : Fin q → ℝ) := combination B u
  run_tac Lean.logInfo "material_corank inputs"
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hraw (.inl j))
  have hcol i (hi : live en i) : (P₁.submatrix id f).col i = P.col i := by
    have he := live_material_potentials pos w layout c ρ θ o en raw i hi
    exact congrArg (fun φ => fun k => intrinsicScalarFirst (I := I) φ x (β k)) he
  have hs u := funded_columns_live layout en (keptScale c o) (name.trans (fullEquiv o)) u
  have sym (u : Fin q → ℝ) : (Z u).IsSymm := by
    ext i j
    change (∑ s,u s • B s) j i = (∑ s,u s • B s) i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => congrArg (fun x => u s*x) (mul_comm _ _)
  have hnull u (hz : combination (actualRows P B) u = 0) : evaluate P (Z u) = 0 := by
    simpa only [Z,evaluate,combination,actualRows,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using hz
  run_tac Lean.logInfo "material_corank column identities"
  have actual (u : Fin q → ℝ) :
      (∑ i,u i • intrinsicScalarSquare (I := I) (F (name i)) x)=0 ↔
        combination (actualRows P B) u=0 := by
    have physical := scalar_square_relation layout c G ρ sf supp θ bank prog hG
      (fun i => hraw _) hθ (fun _ _ => hraw _) hpos name x β u
    refine physical.trans ?_
    exact actual_zero_enumeration rfl rfl u
  run_tac Lean.logInfo "material_corank original relation"
  have bound (u : Fin q → ℝ) (hz : combination (actualRows P B) u = 0) : (Z u).rank ≤ 2 := by
    have hshort : unrelatedCount (ordinarySlots name) u ≤ 3*n := by
      by_contra! hl
      exact hlong u hl ((actual u).mpr hz)
    have projected : evaluate (P₁.submatrix id f) (Z u)=0 :=
      (evaluate_on_columns _ _ (Z u) (sym u) (fun i hi => hcol i (hs u hi))).trans (hnull u hz)
    have tested := tests.1 u hshort ((evaluate_zero_enumeration rfl rfl).mp projected)
    exact (square_rank_enumeration rfl).trans_le tested
  run_tac Lean.logInfo "material_corank rank bound"
  let e := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))).symm
  let native := frame (fun j => w (.inr (.inr j))) (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j)))) read
  let Y := realSparseMaterialColumns (e.trans channel) w read
  have hphys : Y=P₁.submatrix id e :=
    physical_effective_table pos atlas coords f₀ hf layout c w ρ θ prog.smooth hθ act center t x hx b e
  have hframe : Y=native.submatrix id e := realSparseColumns_physicalFrame e w read
  have table : native.submatrix id e=P₁.submatrix id e := hframe.symm.trans hphys
  have he : native = P₁ := by
    ext i j
    simpa only [Matrix.submatrix_apply,id_eq,e.apply_symm_apply] using
      congrFun (congrFun table i) (e.symm j)
  run_tac Lean.logInfo "material_corank original physical table"
  have pair (u z : Fin q → ℝ) (hu : combination (actualRows P B) u = 0)
      (hz : combination (actualRows P B) z = 0) :
      Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet (Z u) ∪ columnSet (Z z))) ≤ 1 := by
    have hρk := kernel_on_columns (P₁.submatrix id f) P (columnSet (Z u) ∪ columnSet (Z z)) (by
      intro i hi
      exact hcol i (hi.elim (fun h => hs u h) (fun h => hs z h)))
    rw [← hρk]
    exact (supported_kernel_enumeration rfl rfl).trans_le
      (tests.2 u z ((square_rank_enumeration rfl).trans_le (bound u hu))
        ((square_rank_enumeration rfl).trans_le (bound z hz)))
  run_tac Lean.logInfo "material_corank union support"
  have bankLI (u : Fin q → ℝ) (hu : combination (actualRows P B) u = 0) (a : Fin 2) (ha : en a) :
      LinearIndependent ℝ (fun j : {i // i ∈ columnSet (Z u) ∧ tag i = some a} => P.col j.val) := by
    have bank' := enabled_reduced pos hn l r hl hr en c hc name o w hw read hL hR u
      ((square_rank_enumeration rfl).trans_le (bound u hu)) a ha
    change LinearIndependent ℝ (fun j : {i // i ∈ columnSet (Z u) ∧ tag i = some a} => native.col (f j.val)) at bank'
    rw [he] at bank'
    have hc' (j : {i // i ∈ columnSet (Z u) ∧ tag i = some a}) : P₁.col (f j.val) = P.col j.val := hcol _ (hs u j.property.1)
    simpa only [hc'] using bank'
  run_tac Lean.logInfo "material_corank enabled banks"
  constructor
  · apply scalar_corank_of_three_tests layout c hc (fun hij hab h₁ h₂ h₃ h₄ => hab (oldLines_noFourCycle pos hij h₁ h₂ h₃ h₄))
      G ρ sf supp θ bank prog hG (fun _ => hraw _) hθ (fun _ _ => hraw _) hpos name x β
    · intro u hu
      exact (square_rank_enumeration rfl).trans_le (bound u ((actual_zero_enumeration rfl rfl u).mp hu))
    · intro u z hu hz _ _
      have hu' : combination (actualRows P B) u=0 := (actual_zero_enumeration rfl rfl u).mp hu
      have hz' : combination (actualRows P B) z=0 := (actual_zero_enumeration rfl rfl z).mp hz
      exact (supported_kernel_enumeration rfl rfl).trans_le (pair u z hu' hz')
    · intro u hu _
      exact bankLI u ((actual_zero_enumeration rfl rfl u).mp hu)
  · intro u hne hsum a ha
    have hu := (actual u).mp hsum
    exact ActualCopies.actual_one_paid_group layout en (keptScale c o) (fun e => hc (wholeEdge o e))
      (name.trans (fullEquiv o)) P u hne hu (bound u hu)
      ((supported_kernel_enumeration rfl (Set.union_self (columnSet (Z u)))).symm.trans_le (pair u u hu hu))
      (bankLI u hu) a ha

/-- Once the active program covers the basic rank losses, the actual
measured tensor family has corank at most one. The auxiliary sample is
identified on the full support of every nonzero row. -/
theorem material_corank_at (pos : 0 < n) (hn : 9 ≤ n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) w)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hpos : ∀ a x, 0 ≤ θ a x)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (center : M) (t : Fin p → ℝ) (x : M) (hx : x ∈ (extChartAt I center).source) :
    let raw := affineGlobalField atlas f₀ (coords t)
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
    let y := extChartAt I center x
    let α := rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _) center (t,y)
    MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
    programRowTests (I := I) pos l r hl hr c name w ρ θ raw x (materialChartBasis b hx) →
    (∀ u, 3*n < unrelatedCount (ordinarySlots name) u → (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) ≠ 0) →
    (θ 0 x = 0 → (Matrix.of fun k (j : V) => α (.inl j) k).rank = Fintype.card V) →
    (θ 1 x = 0 → (Matrix.of fun k (j : V) => α (.inr (.inl j)) k).rank = Fintype.card V) →
    Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F (name i)) x)).ker ≤ 1 := by
  intro raw G layout F y α prog tests hlong hL hR
  exact (material_corank_and_paid_group_at pos hn l r hl hr c hc name w hw ρ sf θ hθ hpos atlas coords f₀ hf b
    center t x hx prog tests hlong hL hR).1

#print axioms material_corank_at

end CriticalEmbedding.Coefficients.FlagStarRows
