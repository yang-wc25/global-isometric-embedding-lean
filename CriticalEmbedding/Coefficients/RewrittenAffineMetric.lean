import CriticalEmbedding.Coefficients.FixedMetricCongruence
import CriticalEmbedding.Coefficients.RewrittenSparseTests
import CriticalEmbedding.Coefficients.RewrittenMaterialFrame

/-!
# Affine metric comparison on the issued flag-star table

On an active buffer the firsts are those of the actual rewrite. The
inactive choice at a zero cutoff uses the original first. A countable
menu can correlate each numerical table, scalar cutoff and frozen
first prescription. A plane and the coefficients of a sparse funded
combination may be selected after the common raw perturbation.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold MeasureTheory Incidence Incidence.LargeSupport Incidence.FundedBaseline Incidence.OldRows
  Incidence.OldClassification Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

private local instance affineRewriteMatrixNorm {A B : Type*} [Fintype A] [Fintype B] :
    NormedAddCommGroup (Matrix A B ℝ) := inferInstanceAs (NormedAddCommGroup (A → B → ℝ))

private local instance affineRewriteMatrixSpace {A B : Type*} [Fintype A] [Fintype B] :
    NormedSpace ℝ (Matrix A B ℝ) := inferInstanceAs (NormedSpace ℝ (A → B → ℝ))

section RawSection

variable {D S O U A L B R J E H M K : Type*} [Fintype D] [Fintype S] [Fintype O] [Fintype U]
  [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Countable K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n p d v a : ℕ}

/-- A fixed menu member is tested on its actual smooth open chart.
The uncovered host directions are the material coordinates and the
real Grassmann chart. The fixed right side adds no further directions. -/
theorem fixedRewrittenMetric_null (C : ℕ) (hn : max 600 (largeProjectedSparseRealBill (C+3)).choose ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (ord : Fin v ≃ RegisteredNames O A B J)
    (e : Fin d ≃ RegisteredInputs L R U J) (w : JointNumberSpace O U A L B R)
    (star : Fin v → Finset (Fin v)) (hstar : (∑ i, (star i).card) ≤ C*n*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (center : M) (act : S → Prop) (base : ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i)) (ρ : S → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ D ⊕ S) (g : E → Matrix (Fin n) (Fin n) ℝ)
    (hgs : ∀ x, (g x).IsSymm) (hg : ContDiffOn ℝ ∞ g (extChartAt I center).target)
    (hpos : ∀ x ∈ (extChartAt I center).target, (g x).PosDef) :
    let V := rewriteOpen (I := I) center act ρ
    let first := fixedFirsts atlas coords f₀ center act base ρ b names
    let P := fun z => realSparseMaterialColumns ord w (first z)
    volume (Prod.fst '' {z ∈ univ ×ˢ V | ∃ H₀ : Matrix (Fin a) (Fin n) ℝ, H₀.rank = a ∧
      ∃ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm ∧ (∀ i j, j ∉ star i → Z i j = 0) ∧
        (H₀*P z)*Z*(H₀*P z).transpose = -(H₀*g z.2*H₀.transpose)}) = 0 := by
  intro V F P
  let raw := fun z : (Fin p → ℝ) × E => rawElementaryMatrix e (F z)
  let C₀ := physicalCoefficientColumns e ord w
  have hh := fixedFirsts_regular atlas coords f₀ hf center act base hb ρ hρ b names
  have hraw := (rawElementaryMatrix (n := n) e).contDiff.comp_contDiffOn hh.2.1
  have hsub (t : Fin p → ℝ) (x : E) (hx : x ∈ V) : Surjective (fderiv ℝ (fun u => raw (u,x)) t) := by
    have hd := (hh.2.1.contDiffAt ((isOpen_univ.prod hh.1).mem_nhds
      (show (t,x) ∈ univ ×ˢ V from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
    have hs : DifferentiableAt ℝ (fun u => F (u,x)) t :=
      DifferentiableAt.comp (g := F) (f := fun u : Fin p → ℝ => (u,x)) t hd
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
    have he := ((rawElementaryMatrix (n := n) e).hasFDerivAt.comp t hs.hasFDerivAt).fderiv
    change Surjective (fderiv ℝ (fun u => rawElementaryMatrix e (F (u,x))) t)
    rw [show fderiv ℝ (fun u => rawElementaryMatrix e (F (u,x))) t = _ from he]
    exact (rawElementaryMatrix_onto e).comp (hh.2.2 t x hx)
  have hn' : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hbudget := fixedMetricAllPlaneBill C n a hn ha han
  have hnull := fixedMetric_allRealPlanes_projection_null (a := a) C₀ star V hh.1 g hgs
    (fun x hx => hpos x hx.1) (hg.mono inter_subset_left) raw hraw hsub (by omega)
  apply measure_mono_null _ hnull
  rintro _ ⟨z,⟨hz,H₀,hH,Z,hZ,hS,hzero⟩,rfl⟩
  refine ⟨z,⟨hz,H₀,hH,Z,hZ,hS,?_⟩,rfl⟩
  simpa only [P,raw,C₀,rawElementary_physicalColumns] using hzero

/-- The library may be indexed by a product of a prospective buffered
program and a subsequently chosen integer-character candidate. The
cutoff and old shifts may depend on that same index. -/
theorem ae_rewrittenAffineMetric (C : ℕ) (hn : max 600 (largeProjectedSparseRealBill (C+3)).choose ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (ord : Fin v ≃ RegisteredNames O A B J)
    (e : Fin d ≃ RegisteredInputs L R U J) (w : K → JointNumberSpace O U A L B R)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (act : K → S → Prop) (base : K → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ k i, ContDiff ℝ ∞ (fun j => base k j i)) (ρ : K → S → M → ℝ)
    (hρ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ k i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ D ⊕ S) (g : atlas.centers → E → Matrix (Fin n) (Fin n) ℝ)
    (hgs : ∀ c x, (g c x).IsSymm) (hg : ∀ c : atlas.centers, ContDiffOn ℝ ∞ (g c) (extChartAt I (c : M)).target)
    (hpos : ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, (g c x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : K, ∀ c : atlas.centers,
      ∀ x ∈ rewriteOpen (I := I) (c : M) (act k) (ρ k), ∀ H₀ : Matrix (Fin a) (Fin n) ℝ, H₀.rank = a →
        let P := realSparseMaterialColumns ord (w k) (fixedFirsts atlas coords f₀ (c : M) (act k)
          (base k) (ρ k) b names (t,x))
        ∀ star : Fin v → Finset (Fin v), (∑ i, (star i).card) ≤ C*n*(Nat.sqrt n+1) →
          ∀ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm → (∀ i j, j ∉ star i → Z i j = 0) →
            (H₀*P)*Z*(H₀*P).transpose ≠ -(H₀*g c x*H₀.transpose) := by
  let Graph := {s : Fin v → Finset (Fin v) // (∑ i, (s i).card) ≤ C*n*(Nat.sqrt n+1)}
  let first := fun (k : K) (c : atlas.centers) => fixedFirsts atlas coords f₀ (c : M) (act k) (base k) (ρ k) b names
  let P := fun (k : K) (c : atlas.centers) z => realSparseMaterialColumns ord (w k) (first k c z)
  let bad := fun (k : K) (c : atlas.centers) (s : Graph) => Prod.fst '' {z ∈ univ ×ˢ
    rewriteOpen (I := I) (c : M) (act k) (ρ k) | ∃ H₀ : Matrix (Fin a) (Fin n) ℝ, H₀.rank = a ∧
      ∃ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm ∧ (∀ i j, j ∉ s.val i → Z i j = 0) ∧
        (H₀*P k c z)*Z*(H₀*P k c z).transpose = -(H₀*g c z.2*H₀.transpose)}
  have hnul (k : K) (c : atlas.centers) (s : Graph) : volume (bad k c s) = 0 :=
    fixedRewrittenMetric_null C hn ha han ord e (w k) s.val s.property atlas coords f₀ hf (c : M)
      (act k) (base k) (hb k) (ρ k) (hρ k) b names (g c) (hgs c) (hg c) (hpos c)
  have hall := measure_iUnion_null fun k => measure_iUnion_null fun c => measure_iUnion_null (hnul k c)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hall] with t ht
  intro k c x hx H₀ hH row star hstar Z hZ hs hzero
  exact ht (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨⟨star,hstar⟩,(t,x),
    ⟨⟨mem_univ _,hx⟩,H₀,hH,Z,hZ,hs,hzero⟩,rfl⟩⟩⟩)

end RawSection

section Sublist

variable {ι V J₀ : Type*} [Fintype ι] [Fintype V] [Fintype J₀] {a q v : ℕ}

/-- Relabel the ambient firsts once, then delete the unused elementary
columns. The result is the true reduced physical square evaluation. -/
theorem evaluate_reindexed_padding (e : Fin v ≃ V) (f : ι ↪ V) (P : Matrix (Fin a) (Fin v) ℝ)
    (Z : Matrix ι ι ℝ) :
    P*(paddedSquare f Z).submatrix e e*P.transpose =
      ((P.submatrix id e.symm).submatrix id f)*Z*((P.submatrix id e.symm).submatrix id f).transpose := by
  let Q := P.submatrix id e.symm
  have he : Q.submatrix id e = P := by
    ext i j
    simp [Q]
  have h := congruence_reindex e Q (paddedSquare f Z)
  rw [he] at h
  exact h.trans (evaluate_paddedSquare f Q Z)

theorem combination_actualRows (P : Matrix (Fin a) ι ℝ) (rows : Fin q → Matrix ι ι ℝ) (u : Fin q → ℝ) :
    combination (actualRows P rows) u = P*combination rows u*P.transpose := by
  simp only [actualRows,evaluate,combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- A sublist containing at most b genuinely unrelated names contributes
at most b active unrelated coefficients when its weights are put back
in the full physical order. -/
theorem unrelatedCount_extension_bound (j : J₀ ↪ Fin q) (ordinary : Finset (Fin q)) (u : J₀ → ℝ) :
    unrelatedCount ordinary (ambientCoefficient j u) ≤ (ordinary ∩ Finset.univ.map j).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ho,hn⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_inter.mpr
  refine ⟨ho,?_⟩
  by_contra hnmem
  have hout : i ∉ Set.range j := by
    rintro ⟨a,rfl⟩
    exact hnmem (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  exact hn (ambientCoefficient_outside j u i hout)

/-- An affine exclusion for all short actual combinations excludes the
right side from the ordinary real span of every admissible sublist. -/
theorem shortRows_not_mem_span (rows : Fin q → Matrix (Fin a) (Fin a) ℝ)
    (g : Matrix (Fin a) (Fin a) ℝ) (ordinary : Finset (Fin q)) (bound : ℕ)
    (hex : ∀ u : Fin q → ℝ, unrelatedCount ordinary u ≤ bound → combination rows u ≠ -g)
    (j : J₀ ↪ Fin q) (hj : (ordinary ∩ Finset.univ.map j).card ≤ bound) :
    g ∉ Submodule.span ℝ (Set.range (fun i : J₀ => rows (j i))) := by
  intro h
  have hneg : -g ∈ Submodule.span ℝ (Set.range (fun i : J₀ => rows (j i))) :=
    Submodule.neg_mem _ h
  rw [← Fintype.range_linearCombination] at hneg
  obtain ⟨u,hu⟩ := hneg
  apply hex (ambientCoefficient j u) ((unrelatedCount_extension_bound j ordinary u).trans hj)
  change (∑ i, ambientCoefficient j u i • rows i) = -g
  rw [sum_ambientCoefficient]
  simpa only [Fintype.linearCombination_apply] using hu

private theorem affine_rows_from_padded_graph {n Δ a : ℕ} {L : Type*}
    (e : Fin v ≃ V) (f : ι ↪ V) (P : Matrix (Fin a) (Fin v) ℝ)
    (g : Matrix (Fin a) (Fin a) ℝ) (rows : Fin q → Matrix ι ι ℝ)
    (M : (Fin q → ℝ) → Matrix (Fin v) (Fin v) ℝ) (accept : (Fin q → ℝ) → Prop)
    (same : ∀ u,M u=(paddedSquare f (combination rows u)).submatrix e e)
    (diag : L → Fin v) (graph : rewrittenLineGraph n Δ diag M accept)
    (he : ∀ star : Fin v → Finset (Fin v),(∑ i,(star i).card)≤6000000000*n*(Nat.sqrt n+1) →
      ∀ Z : Matrix (Fin v) (Fin v) ℝ,Z.IsSymm → (∀ i j,j∉star i → Z i j=0) →
        P*Z*P.transpose≠ -g) :
    ∀ u,accept u → combination (actualRows ((P.submatrix id e.symm).submatrix id f) rows) u≠ -g := by
  obtain ⟨_,_,_,full,small⟩ := graph
  intro u hu hzero
  obtain ⟨s,_,support⟩ := small u hu
  apply he s.val s.property.2 (M u) (full u).1 support
  rw [same,evaluate_reindexed_padding,←combination_actualRows]
  exact hzero

end Sublist

section RegisteredGraph

variable {A L I₀ Q T : Type*} [Fintype A] [Fintype L] [Fintype I₀] [Fintype Q] [Fintype T]
    {inc : L → A → Prop} [Fintype (Edge inc)] {m q n v a Δ : ℕ}

def rewrittenRegisteredActualRows
    (e : Fin v ≃ FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (P : Matrix (Fin a) (Fin v) ℝ) : Fin q → Matrix (Fin a) (Fin a) ℝ :=
  let j := vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  let Y := (P.submatrix id e.symm).submatrix id j
  actualRows Y B

def rewrittenShortAvoidance
    (e : Fin v ≃ FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (P : Matrix (Fin a) (Fin v) ℝ) (g : Matrix (Fin a) (Fin a) ℝ) (n : ℕ) : Prop :=
  ∀ u : Fin q → ℝ,unrelatedCount (ordinarySlots name) u≤3*n →
    combination (rewrittenRegisteredActualRows e layout en c name o P) u≠ -g

def rewrittenSpanAvoidance
    (e : Fin v ≃ FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (P : Matrix (Fin a) (Fin v) ℝ) (g : Matrix (Fin a) (Fin a) ℝ) {J₀ : Type*} (j : J₀ ↪ Fin q) : Prop :=
  g ∉ Submodule.span ℝ (Set.range (fun i : J₀ => rewrittenRegisteredActualRows e layout en c name o P (j i)))

/-- Physical vertex order after projection, with no registered-coordinate
matrix or jet expression in the head. -/
private def physicalSpanOutside (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (en : Fin 2 → Prop) (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (N : Matrix (Fin a) (FundingVertex L A (I₀ ⊕ Edge inc) Q T m) ℝ)
    (g : Matrix (Fin a) (Fin a) ℝ) {J₀ : Type*} (j : J₀ ↪ Fin q) : Prop :=
  let segment := vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o
  let rows := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  g ∉ Submodule.span ℝ (Set.range (fun i : J₀ => actualRows (N.submatrix id segment) rows (j i)))

/-- Once the rows agree pointwise, the sublist has exactly the same
span. Only the abstract row matrices occur in this transport. -/
private theorem physical_span_to_rows (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (en : Fin 2 → Prop) (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (N : Matrix (Fin a) (FundingVertex L A (I₀ ⊕ Edge inc) Q T m) ℝ)
    (g : Matrix (Fin a) (Fin a) ℝ) {J₀ : Type*} (j : J₀ ↪ Fin q) (R : J₀ → Matrix (Fin a) (Fin a) ℝ)
    (outside : physicalSpanOutside layout en c name o N g j)
    (same : let f := vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o
            let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
            ∀ i,actualRows (N.submatrix id f) B (j i)=R i) :
    g∉Submodule.span ℝ (Set.range R) := by
  rw [←funext same]
  exact outside

private theorem actual_rows_change_enumeration {ι : Type*} {i₁ i₂ : Fintype ι} {a q : ℕ}
    {P : Matrix (Fin a) ι ℝ} {B D : Fin q → Matrix ι ι ℝ} (eq : B=D) :
    @actualRows ι i₁ a q P B=@actualRows ι i₂ a q P D := by
  cases Subsingleton.elim i₁ i₂
  cases eq
  rfl

private theorem transport_registered_span
    (e : Fin v ≃ FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (C₁ : Matrix (Fin a) (Fin v) ℝ) (N : Matrix (Fin a) (FundingVertex L A (I₀ ⊕ Edge inc) Q T m) ℝ)
    (g : Matrix (Fin a) (Fin a) ℝ) {J₀ : Type*} (j : J₀ ↪ Fin q)
    (relabel : C₁.submatrix id e.symm=N) (h : rewrittenSpanAvoidance e layout en c name o C₁ g j) :
    physicalSpanOutside layout en c name o N g j := by
  subst N
  exact h

private theorem registered_span_of_short {J₀ : Type*} [Fintype J₀]
    (e : Fin v ≃ FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (P : Matrix (Fin a) (Fin v) ℝ) (g : Matrix (Fin a) (Fin a) ℝ)
    (j : J₀ ↪ Fin q) (size : (ordinarySlots name ∩ Finset.univ.map j).card≤3*n)
    (h : rewrittenShortAvoidance e layout en c name o P g n) :
    rewrittenSpanAvoidance e layout en c name o P g j :=
  shortRows_not_mem_span (rewrittenRegisteredActualRows e layout en c name o P)
    g (ordinarySlots name) (3*n) h j size

private theorem registered_affine_short_of_line_graph
    (e : Fin v ≃ FundingVertex L A (I₀ ⊕ Edge inc) Q T m)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (o : Option L)
    (P : Matrix (Fin a) (Fin v) ℝ) (g : Matrix (Fin a) (Fin a) ℝ)
    (he : ∀ star : Fin v → Finset (Fin v),(∑ i,(star i).card)≤6000000000*n*(Nat.sqrt n+1) →
      ∀ Z : Matrix (Fin v) (Fin v) ℝ,Z.IsSymm → (∀ i j,j∉star i → Z i j=0) → P*Z*P.transpose≠ -g)
    (diag : L → Fin v) (graph : rewrittenLineGraph n Δ diag
      (rewrittenRegisteredMatrix (m := m) layout en c name o e)
      (fun u => unrelatedCount (ordinarySlots name) u≤3*n)) :
    rewrittenShortAvoidance e layout en c name o P g n :=
  affine_rows_from_padded_graph (n := n) (Δ := Δ) e
    (vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o) P g
    (fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o)))
    (rewrittenRegisteredMatrix (m := m) layout en c name o e)
    (fun u => unrelatedCount (ordinarySlots name) u≤3*n) (fun _ => rfl) diag graph he

end RegisteredGraph

section IssuedTable

variable {I₀ J₀ : Type*} [Fintype I₀] [Fintype J₀] {n a v q : ℕ}

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-- Every sparse test at the actual physical first table gives the
affine comparison for each real combination of the issued funded rows
having at most 3n nonzero genuine unrelated coefficients. -/
theorem rewrittenFundedAffine_short (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (P : Matrix (Fin a) (Fin v) ℝ) (g : Matrix (Fin a) (Fin a) ℝ)
    (he : ∀ star : Fin v → Finset (Fin v), (∑ i, (star i).card) ≤ 6000000000*n*(Nat.sqrt n+1) →
      ∀ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm → (∀ i j, j ∉ star i → Z i j = 0) →
        P*Z*P.transpose ≠ -g) :
    rewrittenShortAvoidance (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n)
      (m := colors n) e (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a))
      enabled c name o P g n :=
  registered_affine_short_of_line_graph (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n)
    (m := colors n) (n := n) (Δ := extendedDegree (oldDegree n)) e
    (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)) enabled c name o P g he
    (fun j : OldLine n => e.symm (.inl (.inl j)))
    (rewritten_row_graph_with_line_diagonals hn pos e l r hl hr enabled c hc name o)

/-- The number of all funded positions need not be small. Only the
number of ordinary positions belonging to the requested sublist is
bounded when passing from its physical row map to its span. -/
theorem rewrittenFundedAffine_span (hn : 9 ≤ n) (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (P : Matrix (Fin a) (Fin v) ℝ) (g : Matrix (Fin a) (Fin a) ℝ)
    (he : ∀ star : Fin v → Finset (Fin v), (∑ i, (star i).card) ≤ 6000000000*n*(Nat.sqrt n+1) →
      ∀ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm → (∀ i j, j ∉ star i → Z i j = 0) →
        P*Z*P.transpose ≠ -g)
    (j : J₀ ↪ Fin q) (hsize : (ordinarySlots name ∩ Finset.univ.map j).card ≤ 3*n) :
    rewrittenSpanAvoidance (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n)
      (m := colors n) e (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a))
      enabled c name o P g j :=
  registered_span_of_short (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n)
    (n := n) (m := colors n) e (fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a))
    enabled c name o P g j hsize (rewrittenFundedAffine_short (I₀ := I₀) (n := n) (a := a) (v := v) (q := q)
      hn pos e l r hl hr enabled c hc name o P g he)

private theorem physical_span_of_sparse
    (hn : 9 ≤ n) (pos : 0 < n) (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j,l a j≠0) (hr : ∀ a j,r a j≠0)
    (enabled : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ j,c j≠0)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n))
    (C₁ : Matrix (Fin a) (Fin v) ℝ) (N : Matrix (Fin a) (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) ℝ)
    (g : Matrix (Fin a) (Fin a) ℝ) (j : J₀ ↪ Fin q)
    (hsize : (ordinarySlots name ∩ Finset.univ.map j).card ≤ 3*n) (relabel : C₁.submatrix id e.symm=N)
    (bad : ∀ star : Fin v → Finset (Fin v), (∑ i,(star i).card) ≤ 6000000000*n*(Nat.sqrt n+1) →
      ∀ Z : Matrix (Fin v) (Fin v) ℝ,Z.IsSymm → (∀ i j,j∉star i → Z i j=0) → C₁*Z*C₁.transpose ≠ -g) :
    physicalSpanOutside (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n)
      (fun s => namedLayout (count n) (colors n) (l s) (r s) (hl s) (hr s)) enabled c name o N g j :=
  transport_registered_span (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n)
    e (fun s => namedLayout (count n) (colors n) (l s) (r s) (hl s) (hr s)) enabled c name o C₁ N g j relabel
    (rewrittenFundedAffine_span (I₀ := I₀) (J₀ := J₀) (n := n) (a := a) (v := v) (q := q)
      hn pos e l r hl hr enabled c hc name o C₁ g bad j hsize)

end IssuedTable

private theorem project_reindexed_columns {ι : Type*} {n a v : ℕ} (e : Fin v ≃ ι)
    (H : Matrix (Fin a) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin v) ℝ) (P : Matrix (Fin n) ι ℝ)
    (relabel : Y=P.submatrix id e) : (H*Y).submatrix id e.symm=H*P := by
  subst Y
  have hh := (Matrix.submatrix_mul_equiv H (P.submatrix id e) id (Equiv.refl _) e.symm).symm
  rw [hh]
  congr 1
  ext i s
  simp

section GlobalMaterial

variable {I₀ U V J₀ K M E H : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Fintype J₀] [Countable K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n a d q v p : ℕ}

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-- Compare the two enumerations of kept vertices before a material
matrix is substituted. Finite enumerations of a fixed type agree, as
do the decision procedures used to enumerate the kept subtypes. -/
private theorem issued_span_to_actual (pos : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (en : Fin 2 → Prop) (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (o : Option (OldLine n)) (N : Matrix (Fin a) (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) ℝ)
    (g : Matrix (Fin a) (Fin a) ℝ) (j : J₀ ↪ Fin q)
    (outside : physicalSpanOutside (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n)
      (m := colors n) layout en c name o N g j) :
    let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
    let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
    g∉Submodule.span ℝ (Set.range (fun i : J₀ => actualRows (N.submatrix id f) B (j i))) := by
  intro f B
  refine physical_span_to_rows (m := colors n) layout en c name o N g j
    (fun i => actualRows (N.submatrix id f) B (j i)) outside ?_
  intro f' B' i
  refine congrFun (actual_rows_change_enumeration (P := N.submatrix id f) (B := B') (D := B) ?_) (j i)
  dsimp only [B',B]
  with_reducible congr! <;> first | exact Subsingleton.elim _ _ | rfl

set_option diagnostics true in
set_option maxHeartbeats 800000 in
/-- Pointwise transfer of the affine incidence exclusion to the exact
table occurring in the final span. The first-table binders below are
the same ones used in the conclusion. -/
private theorem span_at_material_table
    (pos : 0<n) (hn : 9≤n) (ord : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j,l a j≠0) (hr : ∀ a j,r a j≠0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i,c i≠0)
    (w : CharacterNumbers n U V (Bank n)) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i,ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ i,ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i))
    (act : Supplies pos → Prop) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i,ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (center x : M) (hx : x∈(extChartAt I center).source)
    (t : Fin p → ℝ) (H₀ : Matrix (Fin a) (Fin n) ℝ) (g : Matrix (Fin a) (Fin a) ℝ)
    (name : Fin q ≃ FullPositions n pos I₀) (o : Option (OldLine n)) (enabled : Fin 2 → Prop)
    (j : J₀ ↪ Fin q) (size : (ordinarySlots name ∩ Finset.univ.map j).card≤3*n)
    (paid :
      let layout := fun s => namedLayout (count n) (colors n) (l s) (r s) (hl s) (hr s)
      let inputs := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U)
        (Q := Quints n) (T := Triples n)
      let read := fixedFirsts atlas coords f₀ center act (slotBase layout c physicalWeights w) (slotCutoff ρ θ) b inputs
      let Y := realSparseMaterialColumns (ord.trans channel) w (read (t,extChartAt I center x))
      ∀ star : Fin v → Finset (Fin v),(∑ i,(star i).card)≤6000000000*n*(Nat.sqrt n+1) →
        ∀ Z : Matrix (Fin v) (Fin v) ℝ,Z.IsSymm → (∀ i k,k∉star i → Z i k=0) →
          (H₀*Y)*Z*(H₀*Y).transpose≠ -g) :
      let layout := fun s => namedLayout (count n) (colors n) (l s) (r s) (hl s) (hr s)
      let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
      let B := fundedSquares layout enabled (keptScale c o) (name.trans (fullEquiv o))
      let inputs := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U)
        (Q := Quints n) (T := Triples n)
      let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ act
        (affineGlobalField atlas f₀ (coords t))
      let fields := characterPhysicalFields w (fun j => atoms (inputs j))
      let P := basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (fields i) x)
      let Y := (H₀*P).submatrix id f
      g ∉
        Submodule.span ℝ (Set.range (fun i : J₀ => actualRows Y B (j i))) := by
  intro layout segment B inputs atoms fields P target
  let read := fixedFirsts atlas coords f₀ center act (slotBase layout c physicalWeights w) (slotCutoff ρ θ) b inputs
  let Y := realSparseMaterialColumns (ord.trans channel) w (read (t,extChartAt I center x))
  have relabel : Y=P.submatrix id ord :=
    physical_effective_table pos atlas coords f₀ hf layout c w ρ θ hρ hθ act center t x hx b ord
  have projected := project_reindexed_columns ord H₀ Y P relabel
  have span := physical_span_of_sparse (I₀ := I₀) (J₀ := J₀) (n := n) (a := a) (v := v) (q := q)
    hn pos ord l r hl hr enabled c hc name o (H₀*Y) (H₀*P) g j size projected paid
  run_tac Lean.logInfo "span_at_material_table physical span"
  exact issued_span_to_actual pos layout enabled c name o (H₀*P) g j span

set_option diagnostics true in
set_option maxHeartbeats 800000 in
/-- At every admitted material point the physical fields are the globally
rewritten scalar fields from the elected perturbation. The metric leaves
the span of the actual retained row sublist in every real test plane.
The parameter event is common to all the prescribed candidate programs. -/
theorem ae_materialRewrittenMetricOutsideSpan (pos : 0 < n)
    (hn : max 600 (largeProjectedSparseRealBill (6000000000+3)).choose ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n)
    (ord : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (input : Fin d ≃ Original n (I₀ ⊕ Edge (oldIncidence pos)) V U)
    (weights : K → CharacterNumbers n U V (Bank n))
    (l r : K → Fin 2 → Triples n → ℝ) (hl : ∀ k a j, l k a j ≠ 0) (hr : ∀ k a j, r k a j ≠ 0)
    (c : K → Edge (oldIncidence pos) → ℝ) (hc : ∀ k i, c k i ≠ 0)
    (ρ : K → OldLine n → M → ℝ) (θ : K → Fin 2 → M → ℝ)
    (hρ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ k i)) (hθ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ k i))
    (act : K → Supplies pos → Prop) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (metric : atlas.centers → E → Matrix (Fin n) (Fin n) ℝ)
    (hgs : ∀ c x, (metric c x).IsSymm) (hg : ∀ c : atlas.centers, ContDiffOn ℝ ∞ (metric c) (extChartAt I (c : M)).target)
    (hpos : ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, (metric c x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : K, ∀ center : atlas.centers, ∀ x : M,
      ∀ hx : x ∈ (extChartAt I (center : M)).source,
      extChartAt I (center : M) x ∈ rewriteOpen (I := I) (center : M) (act k) (slotCutoff (ρ k) (θ k)) →
      ∀ H₀ : Matrix (Fin a) (Fin n) ℝ, H₀.rank = a → ∀ (name : Fin q ≃ FullPositions n pos I₀)
        (o : Option (OldLine n)) (enabled : Fin 2 → Prop) (j : J₀ ↪ Fin q),
      (ordinarySlots name ∩ Finset.univ.map j).card ≤ 3*n →
      let layout := fun s => namedLayout (count n) (colors n) (l k s) (r k s) (hl k s) (hr k s)
      let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
      let B := fundedSquares layout enabled (keptScale (c k) o) (name.trans (fullEquiv o))
      let inputs := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U)
        (Q := Quints n) (T := Triples n)
      let atoms := effectiveAtoms layout (c k) (physicalWeights (weights k)) (ρ k) (θ k) (act k)
        (affineGlobalField atlas f₀ (coords t))
      let fields := characterPhysicalFields (weights k) (fun j => atoms (inputs j))
      let P := basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (fields i) x)
      let Y := (H₀*P).submatrix id f
      H₀*metric center (extChartAt I (center : M) x)*H₀.transpose ∉
        Submodule.span ℝ (Set.range (fun i : J₀ => actualRows Y B (j i))) := by
  run_tac Lean.logInfo "ae_materialRewrittenMetricOutsideSpan start"
  let layout := fun (k : K) s => namedLayout (count n) (colors n) (l k s) (r k s) (hl k s) (hr k s)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let cutoff := fun k => slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) (ρ k) (θ k)
  let g₀ := physicalWeights (n := n) (I₀ := I₀) (U := U) (V := V)
  let base (k : K) := slotBase (E := E) (layout k) (c k) g₀ (weights k)
  have hbase (k : K) (s : Supplies pos) : ContDiff ℝ ∞ (fun z : ScalarJets (Original n I₀ V U) E => base k z s) :=
    (slotBase_smooth (layout k) (c k) g₀ physicalWeights_smooth s).comp (contDiff_const.prodMk contDiff_id)
  run_tac Lean.logInfo "ae_materialRewrittenMetricOutsideSpan base smoothness"
  have hcut (k : K) (s : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cutoff k s) := by
    rcases s with i | ⟨a,j⟩
    · exact hρ k i.val.1
    · exact hθ k a
  have hall := ae_rewrittenAffineMetric 6000000000 hn ha han (ord.trans channel) input weights atlas coords
    f₀ hf act base hbase cutoff hcut b names metric hgs hg hpos
  run_tac Lean.logInfo "ae_materialRewrittenMetricOutsideSpan raw exclusion"
  filter_upwards [hall] with t ht
  intro k center x hx hallowed H₀ hH name o enabled j hj
  have h₀ : 9 ≤ n := (show 9 ≤ 600 by decide).trans ((le_max_left _ _).trans hn)
  let y := extChartAt I (center : M) x
  have paid := ht k center y hallowed H₀ hH
  run_tac Lean.logInfo "ae_materialRewrittenMetricOutsideSpan raw matrix specialization"
  exact span_at_material_table (I₀ := I₀) (J₀ := J₀) (n := n) (a := a) (v := v) (q := q)
    pos h₀ ord (l k) (r k) (hl k) (hr k) (c k) (hc k) (weights k) (ρ k) (θ k) (hρ k) (hθ k)
    (act k) atlas coords f₀ hf b (center : M) x hx t H₀ (H₀*metric center y*H₀.transpose)
    name o enabled j hj paid

end GlobalMaterial

end CriticalEmbedding.Coefficients.FlagStarRows
