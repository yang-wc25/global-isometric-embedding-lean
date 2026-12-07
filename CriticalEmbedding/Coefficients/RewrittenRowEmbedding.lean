import CriticalEmbedding.Coefficients.RewrittenSectionElection
import CriticalEmbedding.Coefficients.PhysicalBaselineRelations

/-! Inclusion of a rewritten graph in the ambient retained plane with
one additional independent scalar name per old edge. Selection, padding,
and the symmetric evaluation commute with the same inclusion. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {A L I₀ Q T : Type*} [Fintype A] [Fintype L] [Fintype I₀] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {m q n : ℕ}

def isolateEmbedding (o : Option L) : I₀ ⊕ Moved inc o ↪ I₀ ⊕ Edge inc :=
  (Equiv.refl I₀).toEmbedding.sumMap (Function.Embedding.subtype _)

def oldVertexEmbedding (o : Option L) : OldVertices (Kept o) A (I₀ ⊕ Moved inc o) Q T ↪
    OldVertices L A (I₀ ⊕ Edge inc) Q T :=
  (Function.Embedding.subtype _).sumMap ((Equiv.refl A).toEmbedding.sumMap
    ((isolateEmbedding o).sumMap (Equiv.refl _).toEmbedding))

def vertexEmbedding (o : Option L) :
    FundingVertex (Kept o) A (I₀ ⊕ Moved inc o) Q T m ↪ FundingVertex L A (I₀ ⊕ Edge inc) Q T m :=
  (oldVertexEmbedding o).sumMap (Equiv.refl _).toEmbedding

def edgeEmbedding (o : Option L) : Edge (KeptInc inc o) ↪ Edge inc :=
  ⟨wholeEdge o,by
    intro i j he
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun e : Edge inc => e.val.1) he))
      (congrArg (fun e : Edge inc => e.val.2) he)⟩

def ambientName (o : Option L) :
    FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T ↪ FullName (Name inc (I₀ ⊕ Edge inc)) Q T :=
  ((Equiv.refl A).toEmbedding.sumMap ((edgeEmbedding o).sumMap (isolateEmbedding o))).sumMap (Equiv.refl _).toEmbedding

/-- Pulling each complete ambient row into the selected graph recovers
the reduced funded row, both on a paid bank and on its fallback. -/
theorem tableFirst_embedding (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (o : Option L) (j : FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (v : FundingVertex (Kept o) A (I₀ ⊕ Moved inc o) Q T m) :
    tableFirst layout en (old c) (fallback c) (ambientName o j) (vertexEmbedding o v) =
      tableFirst layout en (old (keptScale c o)) (fallback (keptScale c o)) j v := by
  rcases j with (a | (e | (i | f))) | ⟨a,j⟩ <;>
    rcases v with (l | (p | ((k | t) | z))) | u <;>
    simp [ambientName,vertexEmbedding,oldVertexEmbedding,isolateEmbedding,edgeEmbedding,wholeEdge,
      keptScale,tableFirst,old,fallback,oldReading,expandName,namedFirst,elementaryCoordinate,
      Function.Embedding.sumMap,Subtype.ext_iff] <;> rfl

/-- No square in the embedded list sees an omitted elementary vertex.
This includes the deleted line itself and the extra slots belonging to
other edges. -/
theorem tableFirst_zero_outside (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (o : Option L) (j : FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (v : FundingVertex L A (I₀ ⊕ Edge inc) Q T m) (hv : v ∉ range (vertexEmbedding o)) :
    tableFirst layout en (old c) (fallback c) (ambientName o j) v = 0 := by
  rcases v with (l | (p | ((k | t) | z))) | u
  · have hout : ¬ some l ≠ o := by
      intro hi
      exact hv ⟨.inl (.inl ⟨l,hi⟩),rfl⟩
    have hi (i : Kept o) : i.val ≠ l := by
      intro he
      exact hout (he ▸ i.property)
    rcases j with (a | (e | (i | f))) | ⟨a,j⟩ <;>
      simp [ambientName,edgeEmbedding,wholeEdge,tableFirst,old,fallback,oldReading,expandName,namedFirst,
        elementaryCoordinate,hi,Function.Embedding.sumMap]
    exact hi e.val.1
  · exact (hv ⟨.inl (.inr (.inl p)),rfl⟩).elim
  · exact (hv ⟨.inl (.inr (.inr (.inl (.inl k)))),rfl⟩).elim
  · have hout : some t.val.1 ≠ o := fun h => hv ⟨.inl (.inr (.inr (.inl (.inr ⟨t,h⟩)))),rfl⟩
    have hi (i : Moved inc o) : i.val ≠ t := by rintro rfl; exact hout i.property
    rcases j with (a | (e | (i | f))) | ⟨a,j⟩ <;>
      simp [ambientName,edgeEmbedding,wholeEdge,isolateEmbedding,tableFirst,old,fallback,oldReading,
        expandName,namedFirst,elementaryCoordinate,hi,Function.Embedding.sumMap]
  · exact (hv ⟨.inl (.inr (.inr (.inr z))),rfl⟩).elim
  · exact (hv ⟨.inr u,rfl⟩).elim

section Inclusion

variable {B V K : Type*} [Fintype B] [Fintype V] [Fintype K]

def selection (f : B ↪ V) : Matrix V B ℝ := fun v i => if v = f i then 1 else 0

theorem mul_selection (f : B ↪ V) (P : Matrix K V ℝ) : P * selection f = P.submatrix id f := by
  ext k i
  simp [Matrix.mul_apply,selection,mul_ite]

theorem selection_mul (f : B ↪ V) (F : Matrix B K ℝ) (i : B) (k : K) :
    (selection f * F) (f i) k = F i k := by
  simp [Matrix.mul_apply,selection,ite_mul,f.injective.eq_iff]

theorem selection_mul_outside (f : B ↪ V) (F : Matrix B K ℝ) (v : V) (hv : v ∉ range f) (k : K) :
    (selection f * F) v k = 0 := by
  have hne (i : B) : v ≠ f i := fun h => hv ⟨i,h.symm⟩
  simp [Matrix.mul_apply,selection,hne]

def paddedSquare (f : B ↪ V) (Z : Matrix B B ℝ) := selection f * Z * (selection f).transpose

theorem paddedSquare_inside (f : B ↪ V) (Z : Matrix B B ℝ) (i j : B) :
    paddedSquare f Z (f i) (f j) = Z i j := by
  simp [paddedSquare,Matrix.mul_apply,Matrix.transpose_apply,selection,mul_ite,ite_mul,f.injective.eq_iff]

theorem paddedSquare_outside (f : B ↪ V) (Z : Matrix B B ℝ) (u v : V) (h : u ∉ range f ∨ v ∉ range f) :
    paddedSquare f Z u v = 0 := by
  rcases h with hu | hv
  · change ∑ i, (selection f * Z) u i * (selection f).transpose i v = 0
    exact Finset.sum_eq_zero fun i _ => by rw [selection_mul_outside f Z u hu,zero_mul]
  · have hne (i : B) : v ≠ f i := fun h => hv ⟨i,h.symm⟩
    simp [paddedSquare,Matrix.mul_apply,Matrix.transpose_apply,selection,hne]

theorem rank_le_paddedSquare (f : B ↪ V) (Z : Matrix B B ℝ) : Z.rank ≤ (paddedSquare f Z).rank := by
  have he : (paddedSquare f Z).submatrix f f = Z := by ext i j; exact paddedSquare_inside f Z i j
  exact (congrArg Matrix.rank he).symm.le.trans ((paddedSquare f Z).rank_submatrix_le f f)

theorem evaluate_paddedSquare (f : B ↪ V) (P : Matrix K V ℝ) (Z : Matrix B B ℝ) :
    P * paddedSquare f Z * P.transpose = (P.submatrix id f)*Z*(P.submatrix id f).transpose := by
  rw [← mul_selection f P,Matrix.transpose_mul]
  simp only [paddedSquare,Matrix.mul_assoc]

end Inclusion

/-- Padding the reduced square combination yields exactly the sum of
the ambient named rows with the same original coefficients. -/
theorem padded_funded_combination (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (o : Option L) (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (w : Fin q → ℝ) :
    let B := fundedSquares layout en (keptScale c o) name
    let A := fun j => Funded.covectorSquare (tableFirst layout en (old c) (fallback c) (ambientName o (name j)))
    paddedSquare (vertexEmbedding o) (combination B w) = combination A w := by
  intro B R
  ext u v
  by_cases hu : u ∈ range (vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o)
  · by_cases hv : v ∈ range (vertexEmbedding (inc := inc) (I₀ := I₀) (Q := Q) (T := T) (m := m) o)
    · obtain ⟨i,rfl⟩ := hu
      obtain ⟨k,rfl⟩ := hv
      rw [paddedSquare_inside]
      simp [B,R,fundedSquares,combination,Matrix.sum_apply,Matrix.smul_apply,Funded.covectorSquare,tableFirst_embedding]
    · rw [paddedSquare_outside _ _ _ _ (Or.inr hv)]
      simp [R,combination,Matrix.sum_apply,Matrix.smul_apply,Funded.covectorSquare,fun j => tableFirst_zero_outside layout en c o (name j) v hv]
  · rw [paddedSquare_outside _ _ _ _ (Or.inl hu)]
    simp [R,combination,Matrix.sum_apply,Matrix.smul_apply,Funded.covectorSquare,
      fun j => tableFirst_zero_outside layout en c o (name j) u hu]

section Kernel

variable {B V K : Type*} [Fintype B] [Fintype V] [Fintype K]

theorem paddedSquare_rank (f : B ↪ V) (Z : Matrix B B ℝ) : (paddedSquare f Z).rank = Z.rank := by
  apply le_antisymm _ (rank_le_paddedSquare f Z)
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem paddedSquare_columns (f : B ↪ V) (Z : Matrix B B ℝ) :
    columnSet (paddedSquare f Z) = f '' columnSet Z := by
  ext v
  constructor
  · rintro ⟨u,hu⟩
    by_cases hi : u ∈ range f
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : v ∈ range f
      · obtain ⟨j,rfl⟩ := hj
        exact ⟨j,⟨i,by simpa only [paddedSquare_inside] using hu⟩,rfl⟩
      · exact (hu (paddedSquare_outside _ _ _ _ (Or.inr hj))).elim
    · exact (hu (paddedSquare_outside _ _ _ _ (Or.inl hi))).elim
  · rintro ⟨j,⟨i,hi⟩,rfl⟩
    exact ⟨f i,by simpa only [paddedSquare_inside] using hi⟩

theorem selection_vec_inside (f : B ↪ V) (a : B → ℝ) (i : B) :
    (selection f).mulVec a (f i) = a i := by
  simp [selection,Matrix.mulVec,dotProduct,ite_mul,f.injective.eq_iff]

theorem selection_vec_outside (f : B ↪ V) (a : B → ℝ) (v : V) (hv : v ∉ range f) :
    (selection f).mulVec a v = 0 := by
  have hn (i : B) : v ≠ f i := fun he => hv ⟨i,he.symm⟩
  simp [selection,Matrix.mulVec,dotProduct,hn]

/-- The zero extension of a null first coefficient is supported on the
image of exactly the original columns. -/
def extendKernel (f : B ↪ V) (P : Matrix K V ℝ) (S : Set B) :
    Funded.supportedFirstKernel (P.submatrix id f) S →ₗ[ℝ] Funded.supportedFirstKernel P (f '' S) where
  toFun z := ⟨(selection f).mulVec z.val,by
    refine ⟨?_,?_⟩
    · rw [Matrix.mulVec_mulVec,mul_selection]
      exact z.property.1
    · intro v hv
      by_cases hr : v ∈ range f
      · obtain ⟨i,rfl⟩ := hr
        rw [selection_vec_inside]
        exact z.property.2 i fun hi => hv ⟨i,hi,rfl⟩
      · exact selection_vec_outside _ _ _ hr⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul _ _ _)

theorem kernel_finrank_le (f : B ↪ V) (P : Matrix K V ℝ) (X Y : Matrix B B ℝ) :
    Module.finrank ℝ (Funded.supportedFirstKernel (P.submatrix id f) (columnSet X ∪ columnSet Y)) ≤
      Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet (paddedSquare f X) ∪ columnSet (paddedSquare f Y))) := by
  rw [paddedSquare_columns,paddedSquare_columns,← Set.image_union]
  apply LinearMap.finrank_le_finrank_of_injective (f := extendKernel f P _)
  intro a b he
  apply Subtype.ext
  funext i
  have underlying := congrArg Subtype.val he
  have hi := congrFun underlying (f i)
  change (selection f).mulVec a.val (f i) = (selection f).mulVec b.val (f i) at hi
  simpa only [selection_vec_inside] using hi

end Kernel

section Coefficients

variable {J N : Type*} [Fintype J] [Fintype N]

def ambientCoefficient (f : J ↪ N) (w : J → ℝ) : N → ℝ := Function.extend f w (fun _ => 0)

theorem ambientCoefficient_at (f : J ↪ N) (w : J → ℝ) (j : J) : ambientCoefficient f w (f j) = w j :=
  f.injective.extend_apply w _ j

theorem ambientCoefficient_outside (f : J ↪ N) (w : J → ℝ) (j : N) (hj : j ∉ range f) :
    ambientCoefficient f w j = 0 := Function.extend_apply' w _ _ hj

theorem sum_ambientCoefficient {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (f : J ↪ N) (w : J → ℝ) (r : N → W) :
    ∑ j, ambientCoefficient f w j • r j = ∑ i, w i • r (f i) := by
  let s := Finset.univ.map f
  calc
    _ = ∑ j ∈ s, ambientCoefficient f w j • r j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j _ hj
      have hout : j ∉ range f := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      simp only [ambientCoefficient_outside _ _ _ hout,zero_smul]
    _ = _ := by simp [s,Finset.sum_map,ambientCoefficient_at]

end Coefficients

/-- The actual coefficients in a reduced table are put back at the same
named rows. Every remaining old edge and its unused extra isolate have
coefficient zero if absent from the reduced inventory. -/
def nameInclusion {s : ℕ} (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (allName : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T) : Fin q ↪ Fin s :=
  (name.toEmbedding.trans (ambientName o)).trans allName.symm.toEmbedding

theorem padded_funded_table {s : ℕ} (layout : Fin 2 → Layout (Fin (m+12)) Q T) (en : Fin 2 → Prop)
    (c : Edge inc → ℝ) (o : Option L)
    (name : Fin q ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T)
    (allName : Fin s ≃ FullName (Name inc (I₀ ⊕ Edge inc)) Q T) (w : Fin q → ℝ) :
    paddedSquare (vertexEmbedding o) (combination (fundedSquares layout en (keptScale c o) name) w) =
      combination (fundedSquares layout en c allName) (ambientCoefficient (nameInclusion o name allName) w) := by
  rw [padded_funded_combination]
  change _ = ∑ j, ambientCoefficient (nameInclusion o name allName) w j • fundedSquares layout en c allName j
  rw [sum_ambientCoefficient]
  change (∑ i, _) = _
  apply Finset.sum_congr rfl
  intro j _
  simp only [nameInclusion,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.apply_symm_apply,fundedSquares]
  
theorem moved_card_le_points (o : Option L) : Fintype.card (Moved inc o) ≤ Fintype.card A := by
  apply Fintype.card_le_of_injective (fun e : Moved inc o => e.val.val.2)
  intro i j he
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (Option.some.inj (i.property.trans j.property.symm)) he

#print axioms padded_funded_table
#print axioms kernel_finrank_le

end CriticalEmbedding.Coefficients.FlagStarRows
