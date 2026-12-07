import CriticalEmbedding.Coefficients.RewrittenMaterialFrame

/-! A fixed countable old-line and bank-cutoff library precedes the
joint numerical/affine election. For the same elected tuple, each
material point uses its own active line and disabled pattern. Its
short-square and two-support tests use the actual reduced row labels. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.JointDetector Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {q n v p h k : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-- The rectangular first matrix and the two reduced support kernels
transform together under padding followed by reindexing. -/
private theorem reduce_padded_tests {X Y : Type*} [Fintype X] [Fintype Y] (Δ : ℕ)
    (e : Fin v ≃ Y) (f : X ↪ Y) (P : Matrix (Fin n) Y ℝ)
    (D : (Fin q → ℝ) → Matrix X X ℝ) (small : (Fin q → ℝ) → Prop) :
    let sample := P.submatrix id e
    let R := fun u => (paddedSquare f (D u)).submatrix e e
    (∃ whole : Fin v → Finset (Fin v),(∀ i,(whole i).card≤Δ+1) ∧
      (∀ u,(R u).IsSymm ∧ ∀ i j,j∉whole i → R u i j=0) ∧
      ∀ u,small u → ∃ g : SparseStarMenu n v 6000000000 Δ,∀ i j,j∉g.val i → R u i j=0) →
    (∀ g : SparseStarMenu n v 6000000000 Δ,∀ Z : Matrix (Fin v) (Fin v) ℝ,Z.IsSymm →
      (∀ i j,j∉g.val i → Z i j=0) → sample*Z*sample.transpose=0 → Z.rank≤2) →
    (∀ g : Fin v → Finset (Fin v),(∀ i,(g i).card≤Δ+1) → ∀ Z Y : Matrix (Fin v) (Fin v) ℝ,
      Z.IsSymm → Y.IsSymm → Z.rank≤2 → Y.rank≤2 → (∀ i j,j∉g i → Z i j=0) →
      (∀ i j,j∉g i → Y i j=0) →
      Module.finrank ℝ (Funded.supportedFirstKernel sample (columnSet Z∪columnSet Y))≤1) →
    (∀ u,small u → evaluate (P.submatrix id f) (D u)=0 → (D u).rank≤2) ∧
    (∀ u w,(D u).rank≤2 → (D w).rank≤2 →
      Module.finrank ℝ (Funded.supportedFirstKernel (P.submatrix id f) (columnSet (D u)∪columnSet (D w)))≤1) := by
  intro sample R graph hshort hpair
  obtain ⟨whole,hdeg,hfull,hsparse⟩ := graph
  let Z (u : Fin q → ℝ) := paddedSquare f (D u)
  have rank (u : Fin q → ℝ) : (R u).rank=(D u).rank :=
    ((Z u).rank_submatrix e e).trans (paddedSquare_rank f (D u))
  constructor
  · intro u hu hz
    obtain ⟨g,hg⟩ := hsparse u hu
    have he : sample*(R u)*sample.transpose=0 :=
      (congruence_reindex e P (Z u)).trans ((evaluate_paddedSquare f P (D u)).trans hz)
    exact (rank u).ge.trans (hshort g (R u) (hfull u).1 hg he)
  · intro u w hu hw
    have hp := hpair whole hdeg (R u) (R w) (hfull u).1 (hfull w).1
      ((rank u).le.trans hu) ((rank w).le.trans hw) (hfull u).2 (hfull w).2
    exact (kernel_finrank_le f P (D u) (D w)).trans ((kernel_union_finrank e P (Z u) (Z w)).le.trans hp)

/-- The reduced tests use the common full first matrix. Restriction to the
retained vertices and all dependent labels are computed here. -/
private def registeredRowResult {L A O Q T : Type*}
    [Fintype L] [Fintype A] [Fintype O] [Fintype Q] [Fintype T]
    {inc : L → A → Prop} [Fintype (Edge inc)] {m : ℕ}
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc O) Q T) (o : Option L)
    (P : Matrix (Fin n) (FundingVertex L A (O ⊕ Edge inc) Q T m) ℝ)
    (small : (Fin q → ℝ) → Prop) : Prop :=
    let f := vertexEmbedding (inc := inc) (I₀ := O) (Q := Q) (T := T) (m := m) o
    let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
    let D := fun u => combination B u
    (∀ u,small u → evaluate (P.submatrix id f) (D u)=0 → (D u).rank≤2) ∧
    (∀ u w,(D u).rank≤2 → (D w).rank≤2 →
      Module.finrank ℝ (Funded.supportedFirstKernel (P.submatrix id f) (columnSet (D u)∪columnSet (D w)))≤1)

/-- The two registered rank tests on the actual reduced vertex table. The generic
incidence indices keep the physical specialization independent of their encoding. -/
def registeredReducedTests {L A O Q T : Type*}
    [Fintype L] [Fintype A] [Fintype O] [Fintype Q] [Fintype T]
    {inc : L → A → Prop} [Fintype (Edge inc)] {m : ℕ} (Δ : ℕ)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc O) Q T) (o : Option L)
    (e : Fin v ≃ FundingVertex L A (O ⊕ Edge inc) Q T m)
    (P : Matrix (Fin n) (FundingVertex L A (O ⊕ Edge inc) Q T m) ℝ)
    (small : (Fin q → ℝ) → Prop) : Prop :=
    let sample := P.submatrix id e
    (∀ g : SparseStarMenu n v 6000000000 Δ,∀ Z : Matrix (Fin v) (Fin v) ℝ,Z.IsSymm →
      (∀ i j,j∉g.val i → Z i j=0) → sample*Z*sample.transpose=0 → Z.rank≤2) →
    (∀ g : Fin v → Finset (Fin v),(∀ i,(g i).card≤Δ+1) → ∀ Z Y : Matrix (Fin v) (Fin v) ℝ,
      Z.IsSymm → Y.IsSymm → Z.rank≤2 → Y.rank≤2 → (∀ i j,j∉g i → Z i j=0) →
      (∀ i j,j∉g i → Y i j=0) →
      Module.finrank ℝ (Funded.supportedFirstKernel sample (columnSet Z∪columnSet Y))≤1) →
    registeredRowResult (inc := inc) layout en c name o P small

private theorem reduced_of_registered_graph {L A O Q T : Type*}
    [Fintype L] [Fintype A] [Fintype O] [Fintype Q] [Fintype T]
    {inc : L → A → Prop} [Fintype (Edge inc)] {m : ℕ} (Δ : ℕ)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc O) Q T) (o : Option L)
    (e : Fin v ≃ FundingVertex L A (O ⊕ Edge inc) Q T m)
    (P : Matrix (Fin n) (FundingVertex L A (O ⊕ Edge inc) Q T m) ℝ)
    (small : (Fin q → ℝ) → Prop) (diag : L → Fin v)
    (graph : rewrittenLineGraph n Δ diag (rewrittenRegisteredMatrix layout en c name o e) small) :
    registeredReducedTests (inc := inc) Δ layout en c name o e P small := by
  let f := vertexEmbedding (inc := inc) (I₀ := O) (Q := Q) (T := T) (m := m) o
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  let D := fun u => combination B u
  obtain ⟨whole,degree,_,full,sparse⟩ := graph
  exact reduce_padded_tests Δ e f P D small (by
    refine ⟨whole,degree,full,?_⟩
    intro u hu
    obtain ⟨g,_,zero⟩ := sparse u hu
    exact ⟨g,zero⟩)

/-- On the canonical full material sample, the formal rank and pair
tests descend to the actual reduced graph with the identical coefficients. -/
theorem reduced_sections (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (P : Matrix (Fin n) (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) ℝ) :
    registeredReducedTests (n := n) (v := v) (q := q) (L := OldLine n)
      (A := RetainedPlanePoint n) (O := I₀) (Q := Quints n) (T := Triples n)
      (inc := oldIncidence pos) (m := colors n)
      (extendedDegree (oldDegree n))
      (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)) en c name o e P
      (fun w => unrelatedCount (ordinarySlots name) w≤3*n) :=
  reduced_of_registered_graph (n := n) (v := v) (q := q) (L := OldLine n)
    (A := RetainedPlanePoint n) (O := I₀) (Q := Quints n) (T := Triples n)
    (inc := oldIncidence pos) (m := colors n) (extendedDegree (oldDegree n))
    (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)) en c name o e P
    (fun w => unrelatedCount (ordinarySlots name) w≤3*n)
    (fun j : OldLine n => e.symm (.inl (.inl j)))
    (rewritten_row_graph_with_line_diagonals (n := n) (v := v) (q := q) (I₀ := I₀)
      hn pos e l r hl hr en c hc name o)

/-- Outputs on a fixed pair of selected cutoff arrays. The first matrix
is expressed entirely through the same smooth effective material fields. -/
def programRowTests (pos : 0 < n) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (w : CharacterNumbers n U V (Bank n)) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (x : M) (β : Module.Basis (Fin n) ℝ (TangentSpace I x)) : Prop :=
  let o := activeLine ρ x
  let en a := θ a x = 0
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let F := effectiveAtoms layout c (physicalWeights w) ρ θ (activeSupply o (fun a => ¬ en a)) raw
  let fields := characterPhysicalFields w (fun j => F (names j))
  let P := basisFirstMatrix β (fun j => intrinsicScalarFirst (I := I) (fields j) x)
  registeredRowResult (inc := oldIncidence pos) (O := I₀) (m := colors n)
    layout en c name o P (fun u => unrelatedCount (ordinarySlots name) u≤3*n)

variable [CompactSpace M]

/-- A countable menu for the two banks supplies a common smooth
nonnegative cutoff for every subsequent pair of compact funding cores
inside their permitted open neighborhoods. -/
def BankCutoffLibrary (bank : Set (Fin 2 → M → ℝ)) : Prop :=
  (∀ θ ∈ bank, ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1) ∧
  ∀ K U : Fin 2 → Set M, (∀ a, IsCompact (K a) ∧ IsOpen (U a) ∧ K a ⊆ U a) →
    ∃ θ ∈ bank, (∀ a, K a ⊆ interior {x | θ a x = 1} ∧ tsupport (θ a) ⊆ U a) ∧
      (Disjoint (K 0) (K 1) → Disjoint (tsupport (θ 0)) (tsupport (θ 1)))

theorem exists_bank_cutoff_library : ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank := by
  obtain ⟨menu,hc,hs,he⟩ := existsPreselectedIncidenceSiteCutoffs (D := Fin 2) (M := M) I
  refine ⟨menu,hc,fun θ h a => ⟨(hs θ h a).1,(hs θ h a).2.1⟩,?_⟩
  intro K U h
  obtain ⟨V,θ,hθ,hV,_,hcut,hinc⟩ := he K U h
  refine ⟨θ,hθ,fun a => ⟨(hcut a).1,(hcut a).2.1.trans (subset_closure.trans (hV a).2.2.1)⟩,?_⟩
  intro hd
  let t : Finset (Fin 2) := {0,1}
  have hk : (⋂ i ∈ t, K i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hd (mem_iInter₂.mp hx 0 (by simp [t])) (mem_iInter₂.mp hx 1 (by simp [t]))
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply eq_empty_iff_forall_notMem.mp ((hinc t).mpr hk) x
  apply mem_iInter₂.mpr
  intro i _
  fin_cases i <;> assumption

def linePointKey (pos : 0 < n) :
    OldLine n ⊕ RetainedPlanePoint n ↪
      RegisteredNames (OldLine n) (Bank n) (Bank n) (Free n (I₀ ⊕ Edge (oldIncidence pos))) :=
  (Equiv.refl _).toEmbedding.sumMap
    ((Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr)

/-- Flags read precisely the original old lines and points even when
their numerical first tests are issued in the larger inventory. -/
theorem original_flag_read (pos : 0 < n) (w : CharacterNumbers n U V (Bank n))
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (j : OldLine n ⊕ RetainedPlanePoint n) :
    originalFields (characterPhysicalFields w (fun i => raw (.inl i))) j =
      registeredScalarFields (fun i k => w (.inl (i,k))) (fun i k => w (.inr (.inl (i,k)))) (fun k => w (.inr (.inr k)))
        (materialInputOrder (inc := oldIncidence pos)) raw (linePointKey (I₀ := I₀) pos j) := by
  rw [← numericalScalar_registered]
  funext x
  rcases j with l | a <;> simp [originalFields,characterPhysicalFields,numericalScalar,linearMaterialPotential,
    characterReadingMatrix,registerCoefficientMatrix,Fintype.sum_sum_type,channel,linePointKey,
    materialInputOrder,supplyRawOrder,baseNameInclusion,Function.Embedding.sumMap,Pi.single_apply]

set_option diagnostics true in
set_option maxHeartbeats 800000 in
/-- The order of choices is explicit. Both countable libraries and the
numerical generic section precede the material tuple, then the actual
closed old critical sets elect their cutoffs. All qualifying later bank
choices and all later marks are covered on this same tuple. -/
theorem ae_funded_rewritten_sections (pos : 0 < n) (hn : 12 ≤ n)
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
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin q ≃ FullPositions n pos I₀) :
    ∃ oldMenu : Set (OldLine n → M → ℝ), oldMenu.Countable ∧ ∃ bankMenu : Set (Fin 2 → M → ℝ),
      bankMenu.Countable ∧ BankCutoffLibrary (I := I) bankMenu ∧
      ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
        smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
        ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
          let raw := affineGlobalField atlas f₀ (coords t)
          let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
          ∃ ρ ∈ oldMenu, ∃ sf ∈ oldMenu, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf ∧
            ∀ θ ∈ bankMenu, ∀ center : atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source),
              programRowTests (I := I) pos l r hl hr c name (num u) ρ θ raw x (materialChartBasis b hx) := by
  run_tac Lean.logInfo "ae_funded_rewritten_sections start"
  obtain ⟨old,hold,hselect⟩ := exists_material_flag_program (L := OldLine n) (A := RetainedPlanePoint n) atlas b
  obtain ⟨bank,hbank,banklib⟩ := exists_bank_cutoff_library (I := I) (M := M)
  refine ⟨old,hold,bank,hbank,banklib,?_⟩
  let F := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)}
  letI : Countable F := (hold.mono (fun _ h => h.1)).to_subtype
  letI : Countable bank := hbank.to_subtype
  let T := (F × bank) × (Option (OldLine n) × (Fin 2 → Bool))
  let act (j : T) := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) j.2.1 (fun a => j.2.2 a = true)
  let cut (j : T) := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) j.1.1.val j.1.2.val
  let allNames := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let Δ := extendedDegree (oldDegree n)
  let g (w : CharacterNumbers n U V (Bank n)) := physicalWeights (I₀ := I₀) w
  let ord := e.trans channel
  have hΔ : Δ ≤ 6000000000*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by decide))
  have joint := ae_joint_rewritten_sparse_sections 6000000000 hnL hnS Δ hΔ hsize idx ord u₀ v₀ v₀ atlas coords num f₀ hf b
    allNames act (fun _ => slotBase layout c g) (fun _ i => slotBase_smooth layout c g physicalWeights_smooth i) cut (by
      intro j i
      rcases i with t | z
      · exact j.1.1.property.2 _
      · exact (banklib.1 _ j.1.2.property _).1)
  run_tac Lean.logInfo "ae_funded_rewritten_sections joint"
  filter_upwards [joint] with u hu
  intro hw
  let w := num u
  let reg := fun j => w (.inr (.inr j))
  let oL := fun i k => w (.inl (i,k))
  let oR := fun i k => w (.inr (.inl (i,k)))
  let key := (linePointKey (I₀ := I₀) pos).trans ord.symm.toEmbedding
  have six : 6 ≤ 10000*(Δ+1) := (show 6 ≤ 10000 by decide).trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 10000 (Nat.succ_le_succ (Nat.zero_le Δ)))
  have short := ae_registered_firsts_proportional hn atlas coords f₀ hf b oL oR reg (d := 10000*(Δ+1))
    six hw allNames ord key
  run_tac Lean.logInfo "ae_funded_rewritten_sections short"
  filter_upwards [hu hw,short] with t hrow hshort
  intro raw G
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have heq : originalFields G = fun j => registeredScalarFields oL oR reg allNames raw (ord (key j)) := by
    funext j
    simpa only [key,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.apply_symm_apply] using original_flag_read pos w raw j
  obtain ⟨ρ,hρ,sf,hsf,prog⟩ := hselect (pointShift c) (originalFields G)
    (pointShift_noRectangle c (fun hij hab h₁ h₂ h₃ h₄ => hab (oldLines_noFourCycle pos hij h₁ h₂ h₃ h₄)))
    (by rw [heq]; exact fun i => registeredScalarFields_smooth _ _ _ _ _ hraw _) (by rw [heq]; exact hshort)
  refine ⟨ρ,hρ,sf,hsf,prog,?_⟩
  intro θ hθ center x hx
  let o := activeLine ρ x
  let en a := θ a x = 0
  let j : T := ((⟨ρ,hρ,prog.smooth⟩,⟨θ,hθ⟩),(o,fun a => decide (¬ en a)))
  have ha : act j = activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a) := by
    funext i
    rcases i with e | z
    · rfl
    · simp [act,j,activeSupply]
  have hb a := (banklib.1 θ hθ a).1
  have hy : extChartAt I (center : M) x ∈ rewriteOpen (I := I) (center : M) (act j) (cut j) := by
    rw [ha]
    exact activeSupply_at ρ θ (fun a z => ((banklib.1 θ hθ a).2 ⟨z,rfl⟩).1) (center : M) x hx
  have h := hrow j center _ hy
  run_tac Lean.logInfo "ae_funded_rewritten_sections atPattern"
  let atPattern (pattern : Supplies pos → Prop) :=
    let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ pattern raw
    let fields := characterPhysicalFields w (fun i => atoms (allNames i))
    basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  let P := atPattern (act j)
  have hid := physical_effective_table pos atlas coords f₀ hf layout c w ρ θ prog.smooth hb (act j) (center : M) t x hx b e
  change realSparseMaterialColumns ord w (fixedFirsts atlas coords f₀ (center : M) (act j) (slotBase layout c g w)
      (cut j) b allNames (t,extChartAt I (center : M) x)) = P.submatrix id e at hid
  let actual := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a)
  have same : P=atPattern actual := congrArg atPattern ha
  have table := hid.trans (congrArg (fun A => Matrix.submatrix A id e) same)
  dsimp only at h
  rw [table] at h
  run_tac Lean.logInfo "ae_funded_rewritten_sections reduced"
  have rule := reduced_sections (n := n) (v := v) (q := q) (I₀ := I₀)
    ((show 9 ≤ 12 by decide).trans hn) pos e l r hl hr en c hc name o (atPattern actual)
  run_tac Lean.logInfo "ae_funded_rewritten_sections rule"
  have out := rule h.1 h.2
  run_tac Lean.logInfo "ae_funded_rewritten_sections ruled"
  dsimp only [programRowTests] at ⊢
  exact out

#print axioms ae_funded_rewritten_sections

end CriticalEmbedding.Coefficients.FlagStarRows
