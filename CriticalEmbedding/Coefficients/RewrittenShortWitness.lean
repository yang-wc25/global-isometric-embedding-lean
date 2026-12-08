import CriticalEmbedding.Coefficients.RewrittenCommonSeed
import CriticalEmbedding.Coefficients.JointSiteOffsets

/-! The funded baseline defect in the material chart after an actual
old-line intervention. Its deficient elementary list is bounded by the
old incidence degree, including when a whole old star has been rewritten. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort
  Incidence.JointDetector Incidence.LargeSupport Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- Renumbering a genuinely dependent ordered sublist by a vertex
inclusion preserves its length and the entire rectangular matrix. -/
theorem shortWitness_embedding {C B : Type*} [Fintype C] [Fintype B] {K v' : ℕ}
    (e₀ : Fin v' ≃ C) (e : Fin v ≃ B) (i : C ↪ B) (P : Matrix (Fin n) B ℝ) :
    ShortWitness K (fun a j => P a (i (e₀ j))) → ShortWitness K (fun a j => P a (e j)) := by
  rintro ⟨s,ix,hs⟩
  let j := ((ix.trans e₀.toEmbedding).trans i).trans e.symm.toEmbedding
  refine ⟨s,j,?_⟩
  have he : Matrix.of (selectedComplementColumns j (fun a t => P a (e t))) =
      Matrix.of (selectedComplementColumns ix (fun a t => P a (i (e₀ t)))) := by
    ext a t
    change P a (e (e.symm (i (e₀ (ix t))))) = _
    exact congrArg (P a) (e.apply_symm_apply _)
  rw [he]
  exact hs


/-- Enumerate the retained vertex type only inside this abstract
finite-dimensional proof, before inserting its physical realization. -/
private theorem shortWitness_whole_of_embedded {C B : Type*} [Fintype C] [Fintype B]
    {a v K : ℕ} (e : Fin v ≃ B) (f : C ↪ B) (P : Matrix (Fin a) B ℝ)
    (h : ∀ (v₀ : ℕ) (e₀ : Fin v₀ ≃ C),ShortWitness K (fun k j => P k (f (e₀ j)))) :
    ShortWitness K (fun k j => P k (e j)) := by
  let e₀ : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  exact shortWitness_embedding e₀ e f P (h _ e₀)

/-- The old graph of the selected branch keeps its actual original
degrees. Each deleted incidence becomes an independent isolate. -/
theorem reduced_old_degrees (pos : 0<n) (o : Option (OldLine n)) :
    (∀ l : Kept o, Nat.card {a : RetainedPlanePoint n // KeptInc (oldIncidence pos) o l a} ≤ oldDegree n) ∧
      ∀ a : RetainedPlanePoint n, Nat.card {l : Kept o // KeptInc (oldIncidence pos) o l a} ≤ oldDegree n := by
  refine ⟨fun l => (oldLineDegree pos l.val).le,?_⟩
  intro a
  let embed : {l : Kept o // KeptInc (oldIncidence pos) o l a} →
      {l : OldLine n // oldIncidence pos l a} := fun l => ⟨l.val.val,l.property⟩
  have injective : Function.Injective embed := by
    intro l t h
    have values : l.val.val=t.val.val :=
      congrArg (fun r : {l : OldLine n // oldIncidence pos l a} => r.val) h
    exact Subtype.ext (Subtype.ext values)
  exact (Nat.card_le_card_of_injective embed injective).trans (oldPointDegree_le pos a)

/-- The material sample to which dependent lists, color offsets and code
election are applied. `o` and `d` specify one smooth branch, not a new
choice of the raw parameter or of its perturbation polynomials. -/
def patternPlane (pos : 0<n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (w : CharacterNumbers n U V (Bank n)) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (center : M) (o : Option (OldLine n)) (d : Fin 2 → Prop) (t : (Fin p → ℝ) × E) : RectBlock n v :=
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let act := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o d
  sparseFrame (e.trans channel) w (fixedFirsts atlas coords f₀ center act (slotBase layout c physicalWeights w)
    (slotCutoff ρ θ) b names t)

private theorem squareCombination_isSymm {J : Type*}
    (F : Fin q → J → ℝ) (u : Fin q → ℝ) :
    (combination (fun i => Funded.covectorSquare (F i)) u).IsSymm := by
  ext i j
  change combination (fun k => Funded.covectorSquare (F k)) u j i =
    combination (fun k => Funded.covectorSquare (F k)) u i j
  simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Funded.covectorSquare,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem evaluate_combination {J : Type*} [Fintype J]
    (P : Matrix (Fin n) J ℝ) (B : Fin q → Matrix J J ℝ) (u : Fin q → ℝ) :
    evaluate P (combination B u)=combination (actualRows P B) u := by
  simp only [evaluate,actualRows,combination,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]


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

/-- A fixed linear reader preserves the short-list submersion tests
when each selected linear read is onto. This proof is independent of
the material jet formula subsequently supplied as its argument. -/
private theorem short_regular_of_submersion {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : A →L[ℝ] RectBlock n v) (K : ℕ)
    (onto : ∀ s≤K,∀ i : Fin s ↪ Fin v,Surjective ((selectedComplementColumns i).comp T))
    (V₀ : Set E) (opened : IsOpen V₀) (F : (Fin p → ℝ)×E → A)
    (smooth : ContDiffOn ℝ ∞ F (univ×ˢV₀))
    (sub : ∀ t x,x∈V₀ → Surjective (fderiv ℝ (fun u => F (u,x)) t)) :
    ShortListRegular (univ×ˢV₀) (fun z => T (F z)) K := by
  refine ⟨T.contDiff.comp_contDiffOn smooth,?_⟩
  intro s hs i z hz
  let L := (selectedComplementColumns i).comp T
  have differentiable := (smooth.contDiffAt ((isOpen_univ.prod opened).mem_nhds hz)).differentiableAt (by simp)
  have slice : DifferentiableAt ℝ (fun t => F (t,z.2)) z.1 :=
    differentiable.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
  change Surjective (fderiv ℝ (fun t => L (F (t,z.2))) z.1)
  have derivative : fderiv ℝ (fun t => L (F (t,z.2))) z.1=
      L.comp (fderiv ℝ (fun t => F (t,z.2)) z.1) :=
    (L.hasFDerivAt.comp z.1 slice.hasFDerivAt).fderiv
  rw [derivative]
  exact (onto s hs i).comp (sub z.1 z.2 hz.2)

set_option diagnostics true in
set_option maxHeartbeats 800000 in
/-- The deficient list depends on the effective first matrix at one
material point. The affine parameterization is not expanded in the
finite incidence and baseline argument. -/
private theorem rewritten_relation_short
    (pos : 0<n) (hn : 9≤n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j,l a j≠0) (hr : ∀ a j,r a j≠0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j,c j≠0) (name : Fin q ≃ FullPositions n pos I₀)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) w)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hθ : ∀ a,ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hpos : ∀ a x,0≤θ a x)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hsraw : ∀ i,ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (β : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (read : Original n (I₀ ⊕ Edge (oldIncidence pos)) V U → Fin n → ℝ) :
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
    let o := activeLine ρ x
    let en := fun a => θ a x=0
    let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
    let act := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬en a)
    let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ act raw
    let eff := characterPhysicalFields w (fun j => atoms (names j))
    let P₁ := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (eff i) x)
    MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
    programRowTests (I := I) pos l r hl hr c name w ρ θ raw x β →
    (∀ u,3*n<unrelatedCount (ordinarySlots name) u →
      (∑ i,u i • intrinsicScalarSquare (I := I) (F (name i)) x)≠0) →
    frame (fun i => w (.inr (.inr i))) (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j)))) read=P₁ →
    (en 0 → (Matrix.of fun k (j : V) => read (.inl j) k).rank=Fintype.card V) →
    (en 1 → (Matrix.of fun k (j : V) => read (.inr (.inl j)) k).rank=Fintype.card V) →
    ∀ u : Fin q → ℝ,u≠0 → (∑ i,u i • intrinsicScalarSquare (I := I) (F (name i)) x)=0 →
      ShortWitness (siteColorBound (oldDegree n)) (P₁.submatrix id e) := by
  intro G layout F o en names act atoms eff P₁ prog tests hlong hnative left right u hne hsum
  run_tac Lean.logInfo "rewritten_relation_short: material firsts"
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let supply (s : Edge (oldIncidence pos)) := raw (.inr (.inl s))
  let bank (a : Fin 2) (j : PaidName (Quints n) (Triples n)) := raw (.inr (.inr (a,j)))
  let fields := rewrittenFundedFields layout (starFields o c G ρ supply) θ bank
  let P := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  let D := combination B u
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hsraw (.inl j))
  have sym : D.IsSymm := squareCombination_isSymm _ u
  run_tac Lean.logInfo "rewritten_relation_short: symmetric combination"
  have col (i) (hi : i∈columnSet D) : (P₁.submatrix id f).col i=P.col i := by
    have live := funded_columns_live layout en (keptScale c o) (name.trans (fullEquiv o)) u hi
    exact congrArg (fun φ => fun j => intrinsicScalarFirst (I := I) φ x (β j))
      (live_material_potentials pos w layout c ρ θ o en raw i live)
  run_tac Lean.logInfo "rewritten_relation_short: live columns"
  have physical := scalar_square_relation layout c G ρ sf supply θ bank prog hG
    (fun i => hsraw _) hθ (fun _ _ => hsraw _) hpos name x β u
  run_tac Lean.logInfo "rewritten_relation_short: original square relation"
  have actual : combination (actualRows P B) u=0 :=
    (actual_zero_enumeration rfl rfl u).mp (physical.mp hsum)
  have h0 : evaluate P D=0 := (evaluate_combination P B u).trans actual
  have hv : evaluate (P₁.submatrix id f) D=0 :=
    (evaluate_on_columns (P₁.submatrix id f) P D sym col).trans h0
  run_tac Lean.logInfo "rewritten_relation_short: physical relation"
  have hshort : unrelatedCount (ordinarySlots name) u≤3*n := by
    by_contra! h
    exact hlong u h hsum
  have tested := tests.1 u hshort ((evaluate_zero_enumeration rfl rfl).mp hv)
  have hrank : D.rank≤2 := (square_rank_enumeration rfl).trans_le tested
  have hkernel : Module.finrank ℝ
      (Funded.supportedFirstKernel (P₁.submatrix id f) (columnSet D∪columnSet D))≤1 :=
    (supported_kernel_enumeration rfl rfl).trans_le
      (tests.2 u u ((square_rank_enumeration rfl).trans_le hrank)
        ((square_rank_enumeration rfl).trans_le hrank))
  have hz : combination (actualRows (P₁.submatrix id f) B) u=0 :=
    (evaluate_combination (P₁.submatrix id f) B u).symm.trans hv
  have banks := enabled_reduced pos hn l r hl hr en c hc name o w hw read left right u
    ((square_rank_enumeration rfl).trans_le hrank)
  obtain ⟨hL,hA⟩ := reduced_old_degrees pos o
  apply shortWitness_whole_of_embedded e f P₁
  intro v₀ e₀
  apply funded_short_witness layout en (keptScale c o) (fun j => hc (wholeEdge o j)) (name.trans (fullEquiv o))
    e₀ (P₁.submatrix id f) hL hA u hne
    ((actual_zero_enumeration rfl rfl u).mp hz)
    ((square_rank_enumeration rfl).trans_le hrank)
    ((supported_kernel_enumeration rfl (Set.union_self (columnSet D))).symm.trans_le hkernel)
  intro a ha
  have hh := banks a ha
  change LinearIndependent ℝ (fun j : columnSet D ∩ {i | tag i=some a} =>
    (frame (fun i => w (.inr (.inr i))) (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j)))) read).col (f j.val)) at hh
  rw [hnative] at hh
  exact hh


set_option diagnostics true in
set_option maxHeartbeats 800000 in
/-- Every nonzero dependence of the actual rewritten held squares
produces a dependent list in the very same smooth chart reader.
The public/private and moved-edge components use the enabled basic
rank and the ordinary nonzero coefficients of that relation. -/
theorem short_on_rewritten_loss (pos : 0 < n) (hn : 9 ≤ n)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n pos I₀)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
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
    MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
    programRowTests (I := I) pos l r hl hr c name w ρ θ raw x (materialChartBasis b hx) →
    (∀ u, 3*n < unrelatedCount (ordinarySlots name) u → (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) ≠ 0) →
    (∀ a, θ a x = 0 → x ∉ intrinsicBankLoss (I := I) pos raw a) →
    ∀ u : Fin q → ℝ, u ≠ 0 → (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) = 0 →
      ShortWitness (siteColorBound (oldDegree n)) (patternPlane pos atlas coords f₀ b e layout c w ρ θ center
        (activeLine ρ x) (fun a => θ a x ≠ 0) (t,extChartAt I center x)) := by
  intro raw G layout F prog tests hlong hbasic u hne hsum
  run_tac Lean.logInfo "short_on_rewritten_loss: affine identification"
  let o := activeLine ρ x
  let en a := θ a x=0
  let y := extChartAt I center x
  let β := materialChartBasis b hx
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let act := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬en a)
  let read := fixedFirsts atlas coords f₀ center act (slotBase layout c physicalWeights w) (slotCutoff ρ θ) b names (t,y)
  let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ act raw
  let eff := characterPhysicalFields w (fun j => atoms (names j))
  let P₁ := basisFirstMatrix β (fun i => intrinsicScalarFirst (I := I) (eff i) x)
  have hsraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have same : realSparseMaterialColumns (e.trans channel) w read=P₁.submatrix id e :=
    physical_effective_table pos atlas coords f₀ hf layout c w ρ θ prog.smooth hθ act center t x hx b e
  have hnative : frame (fun i => w (.inr (.inr i))) (fun i j => w (.inl (i,j)))
      (fun i j => w (.inr (.inl (i,j)))) read=P₁ := by
    have hframe := realSparseColumns_physicalFrame e w read
    have columns := hframe.symm.trans same
    ext k j
    simpa only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply] using
      congrFun (congrFun columns k) (e.symm j)
  let α := rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _) center (t,y)
  have basic (a : Fin 2) (ha : en a) : (Matrix.of fun k (j : V) => α (basicInput n I₀ U a j) k).rank=Fintype.card V := by
    have h := (bankLoss_chart_iff pos atlas coords f₀ hf b center x hx t a).not.mp (hbasic a ha)
    exact le_antisymm (Matrix.rank_le_card_width _) (le_of_not_gt h)
  have left (ha : en 0) : (Matrix.of fun k (j : V) => read (.inl j) k).rank=Fintype.card V := by
    change (Matrix.of fun k (j : V) => α (.inl j) k).rank=Fintype.card V
    simpa [basicInput] using basic 0 ha
  have right (ha : en 1) : (Matrix.of fun k (j : V) => read (.inr (.inl j)) k).rank=Fintype.card V := by
    change (Matrix.of fun k (j : V) => α (.inr (.inl j)) k).rank=Fintype.card V
    simpa [basicInput] using basic 1 ha
  have short := rewritten_relation_short pos hn l r hl hr c hc name e w hw ρ sf θ hθ hpos
    raw hsraw x β read prog tests hlong hnative left right u hne hsum
  change ShortWitness (siteColorBound (oldDegree n)) (realSparseMaterialColumns (e.trans channel) w read)
  rw [same]
  exact short

set_option diagnostics true in
set_option maxHeartbeats 800000 in
/-- The original numerical minors control the partial derivatives of
every short vertex sublist, on each old and bank activation branch.
The lift varies the original raw affine scalar parameter. -/
theorem patternPlane_regular (pos : 0<n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (siteColorBound (oldDegree n)) w)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i))
    (center : M) (o : Option (OldLine n)) (d : Fin 2 → Prop) :
    let act := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o d
    let cut := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) ρ θ
    let dom := rewriteOpen (I := I) center act cut
    IsOpen dom ∧ ShortListRegular (univ ×ˢ dom) (patternPlane pos atlas coords f₀ b e layout c w ρ θ center o d)
      (siteColorBound (oldDegree n)) := by
  intro act cut dom
  let g := physicalWeights (I₀ := I₀) (V := V) (U := U) (n := n)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let F := fixedFirsts atlas coords f₀ center act (slotBase layout c g w) cut b names
  have hcut (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut i) := by
    rcases i with z | ⟨a,j⟩
    · exact hρ _
    · exact hθ _
  have hbase (i : Supplies pos) : ContDiff ℝ ∞ (fun j : ScalarJets (Original n I₀ V U) E => slotBase layout c g w j i) :=
    (slotBase_smooth layout c g physicalWeights_smooth i).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hopen,hs,hsub⟩ := fixedFirsts_regular atlas coords f₀ hf center act (slotBase layout c g w)
    hbase cut hcut b names
  let ord := e.trans channel
  refine ⟨hopen,short_regular_of_submersion (sparseFrame (n := n) ord w)
    (siteColorBound (oldDegree n)) ?_ dom hopen F hs hsub⟩
  intro s hK i
  exact RegisteredShort.selectedRead_surjective
    (fun j => w (.inr (.inr j))) hw (fun k j => w (.inl (k,j)))
    (fun k j => w (.inr (.inl (k,j)))) ord i hK

/-- The countable domain menu can be furnished by the subsequent cutoff
selection. On each of its charts the actual sparse and long exclusions
supply the sharp witness of every actual relation, independently of
which flag program and pair of surrounding tubes are picked afterwards. -/
theorem ae_menu_short_witness {J : Type*} [Countable J]
    (pos : 0<n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2)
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
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        ∀ j : J, ∀ sf, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) (ρ j) sf →
        ∀ center : atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source),
          (∀ a, θ j a x = 0 → x ∉ intrinsicBankLoss (I := I) pos raw a) →
          let F := scalar layout c G (ρ j) (fun z => raw (.inr (.inl z))) (θ j) (fun a z => raw (.inr (.inr (a,z))))
          x ∈ intrinsicSquareLoss (I := I) (fun i => F (name i)) →
          ShortWitness (siteColorBound (oldDegree n)) (patternPlane pos atlas coords f₀ b e layout c (num u) (ρ j) (θ j)
            (center : M) (activeLine (ρ j) x) (fun a => θ j a x ≠ 0) (t,extChartAt I (center : M) x)) := by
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
  have long (j : J) := ae_rewritten_long pos (by omega) hq b (num u) layout c name (ρ j) (θ j)
    (hρ j) (hθ j) atlas coords f₀ hf
  filter_upwards [hu hw,ae_all_iff.mpr long] with t hrank hlonge
  intro raw G layout' j sf prog center x hx hbank F hbad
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
  have tests := reduced_sections (by omega) pos e l r hl hr en c hc name o P h.1 h.2
  obtain ⟨z,hz,hrel⟩ := hbad
  exact short_on_rewritten_loss pos (by omega) l r hl hr c hc name e (num u) hw (ρ j) sf (θ j) (hθ j)
    (hnn j) atlas coords f₀ hf b (center : M) t x hx prog (by
      simpa only [programRowTests,P,fields,atoms,ha] using tests) (hlonge j x) hbank z hz hrel

/-- The actual incidence reader of all candidate programs feeds the
simultaneous tie/offset theorem. The compact set is supplied only after
the raw fields are fixed; its eligible cover may then be refined. -/
theorem ae_pattern_colored_sites [CompactSpace M] {J : Type*} [Countable J]
    (pos : 0<n) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (siteColorBound (oldDegree n)) w)
    (ρ : J → OldLine n → M → ℝ) (θ : J → Fin 2 → M → ℝ)
    (hρ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j a)) (hθ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ j a))
    (hnn : ∀ j a x, 0 ≤ θ j a x) (q : ℕ) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ Z : Set M, IsCompact Z →
      (∀ x ∈ Z, ∃ (j : J) (z : atlas.centers), x ∈ (extChartAt I (z : M)).source ∧
        ShortWitness (siteColorBound (oldDegree n)) (patternPlane pos atlas coords f₀ b e layout c w
          (ρ j) (θ j) (z : M) (activeLine (ρ j) x) (fun a => θ j a x ≠ 0) (t,extChartAt I (z : M) x))) →
      HasColoredMaterialSites q (siteColorBound (oldDegree n)) Z := by
  let T := (J × atlas.centers) × Option (OldLine n) × (Fin 2 → Bool)
  let cut (i : T) := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) (ρ i.1.1) (θ i.1.1)
  let act (i : T) := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) i.2.1 (fun d => i.2.2 d = true)
  let V₀ (i : T) := rewriteOpen (I := I) (i.1.2 : M) (act i) (cut i)
  let dom (i : T) := (univ : Set (Fin p → ℝ)) ×ˢ V₀ i
  let P (i : T) := patternPlane pos atlas coords f₀ b e layout c w (ρ i.1.1) (θ i.1.1) (i.1.2 : M) i.2.1 (fun a => i.2.2 a = true)
  let mark (i : T) (z : (Fin p → ℝ) × E) := (extChartAt I (i.1.2 : M)).symm z.2
  have reg (i : T) := patternPlane_regular pos atlas coords f₀ hf b e layout c w hw (ρ i.1.1) (θ i.1.1)
    (hρ _) (hθ _) (i.1.2 : M) i.2.1 (fun a => i.2.2 a = true)
  have hm (i : T) : ContMDiffOn 𝓘(ℝ,(Fin p → ℝ) × E) I ∞ (mark i) (dom i) :=
    (contMDiffOn_extChartAt_symm (i.1.2 : M)).comp contDiff_snd.contMDiff.contMDiffOn (fun _ hx => hx.2.1)
  let K := siteColorBound (oldDegree n)
  have election := ae_short_incidence_has_colored_sites I p n q K K (fun _ : T => v) dom
    (fun i => isOpen_univ.prod (reg i).1) P (fun i => (reg i).2) mark hm (by
      have hd : Module.finrank ℝ E = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
      dsimp [K,siteColorBound]
      omega)
  filter_upwards [election] with t ht
  intro Z hZ hcovered
  apply ht Z hZ
  intro x hx
  obtain ⟨j,z,hsource,hs⟩ := hcovered x hx
  let i : T := ((j,z),activeLine (ρ j) x,fun a => decide (θ j a x ≠ 0))
  have he : (fun a => i.2.2 a = true) = (fun a => θ j a x ≠ 0) := by funext a; simp [i]
  refine ⟨i,extChartAt I (z : M) x,⟨mem_univ _,?_⟩,(extChartAt I (z : M)).left_inv hsource,?_⟩
  · change _ ∈ rewriteOpen (I := I) _ (activeSupply _ (fun a => i.2.2 a = true)) _
    rw [he]
    exact activeSupply_at (ρ j) (θ j) (hnn j) (z : M) x hsource
  · change ShortWitness K (patternPlane pos atlas coords f₀ b e layout c w (ρ j) (θ j) (z : M) _
      (fun a => i.2.2 a = true) _)
    rwa [he]

/-- The same rewritten scalar seed supplies colorable physical sites
and both independent disabled complements. No short witness, host map,
point list or transversality data are inputs of this election. -/
theorem ae_colored_rewritten_seed [CompactSpace M]
    (pos : 0<n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2) (hwidth : 2*Fintype.card V ≤ n+1)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin (f+1) ≃ FullPositions n pos I₀) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧ ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧
      BankCutoffLibrary (I := I) bank ∧ ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        let K := intrinsicBankLoss (I := I) pos raw
        ∃ ρ ∈ old, ∃ sf ∈ old, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf ∧
        ∃ θ ∈ bank, ∃ sw ∈ bank, NestedBankTubes K (fun _ => univ) θ sw ∧
          let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
          rewrittenRowsGood (I := I) (fun i => F (name i)) name (fun a => tsupport (sw a)) ∧
          HasColoredMaterialSites (f+1) (siteColorBound (oldDegree n)) (intrinsicSquareLoss (I := I) (fun i => F (name i))) := by
  classical
  obtain ⟨old,ho,bank,hb,lib,main⟩ := ae_rewritten_rows_good pos hn hq hwidth hnL hnS hsize e idx u₀ v₀
    atlas coords num f₀ hf b l r hl hr c hc name
  let S := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)}
  letI : Countable S := (ho.mono (fun _ h => h.1)).to_subtype
  letI : Countable bank := hb.to_subtype
  let J := S × bank
  let ρ (j : J) := j.1.val
  let θ (j : J) := j.2.val
  have hs (j : J) := j.1.property.2
  have hp (j : J) a := (lib.1 _ j.2.property a).1
  have hnpos (j : J) a x := ((lib.1 _ j.2.property a).2 ⟨x,rfl⟩).1
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  have witness := ae_menu_short_witness pos hn hq hnL hnS hsize e idx u₀ v₀ atlas coords num f₀ hf b
    l r hl hr c hc name ρ θ hs hp hnpos
  refine ⟨old,ho,bank,hb,lib,?_⟩
  filter_upwards [main,witness] with u hgood hshort
  intro hw
  have hlow : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (siteColorBound (oldDegree n)) (num u) :=
    fun S hS => hw S (by rw [extendedDegree_formula]; unfold siteColorBound at hS; omega)
  have hsites := ae_pattern_colored_sites pos atlas coords f₀ hf b e layout c (num u) hlow ρ θ hs hp hnpos (f+1)
  filter_upwards [hgood hw,hshort hw,hsites] with t seed short sites
  intro raw G layout' K
  obtain ⟨ρ₀,hρ,sf,hsf,prog,θ₀,hθ,sw,hsw,tubes,hrows⟩ := seed
  let j : J := (⟨ρ₀,hρ,prog.smooth⟩,⟨θ₀,hθ⟩)
  refine ⟨ρ₀,hρ,sf,hsf,prog,θ₀,hθ,sw,hsw,tubes,?_⟩
  intro F
  refine ⟨hrows,sites _ (intrinsicSquareLoss_compact atlas b _ ?_) ?_⟩
  · intro i
    have hraw k : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw k) := (hf k).add (finiteJetField_contMDiff atlas (coords t) k)
    have hG k : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G k) := linearMaterialPotential_smooth _ _ (fun _ => hraw _)
    exact (rewrittenScalar_atlasFirstFamily atlas b layout (fun _ : ℝ => c) (fun _ => continuous_const)
      (fun i _ => G i) (fun i => AtlasFirstFamily.fixed atlas b _ (hG i)) ρ₀ (fun s => raw (.inr (.inl s)))
      θ₀ (fun a s => raw (.inr (.inr (a,s)))) prog.smooth (fun s => hraw _) (hp j) (fun _ _ => hraw _) (name i)).1 0
  · intro x hx
    obtain ⟨z,hxz,_⟩ := atlas.covers x
    refine ⟨j,z,hxz,short j sf prog z x hxz ?_ hx⟩
    intro a haz hk
    have one : x∈{y : M | θ₀ a y=1} := interior_subset (tubes.core a hk)
    have zero : θ₀ a x=0 := haz
    exact zero_ne_one (zero.symm.trans one)

#print axioms short_on_rewritten_loss
#print axioms ae_colored_rewritten_seed

end CriticalEmbedding.Coefficients.FlagStarRows
