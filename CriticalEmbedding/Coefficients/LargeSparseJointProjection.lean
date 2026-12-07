import CriticalEmbedding.Coefficients.LargeSparseRankNormals

/-!
# Projecting the large sparse incidence in the joint real parameters

Basic firsts, the two remaining components of an original numerical
row, and the numerical and scalar entries used by the projected
submersion are coordinates of the same finite array. The proof lifts
the fixed-basic slice into that array before applying real parameter
avoidance. The moving material plane and the sparse coefficients are
marked variables with their full real dimensions.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation
open scoped Classical BigOperators ContDiff Topology

private local instance jointMatrixNorm {a b : ℕ} : NormedAddCommGroup (Matrix (Fin a) (Fin b) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin a → Fin b → ℂ))

private local instance jointMatrixComplex {a b : ℕ} : NormedSpace ℂ (Matrix (Fin a) (Fin b) ℂ) :=
  inferInstanceAs (NormedSpace ℂ (Fin a → Fin b → ℂ))

private local instance jointMatrixReal {a b : ℕ} : NormedSpace ℝ (Matrix (Fin a) (Fin b) ℂ) :=
  inferInstanceAs (NormedSpace ℝ (Fin a → Fin b → ℂ))

abbrev FrozenJointCells (O U L R : Type*) (n : ℕ) :=
  (O × L) ⊕ ((O × R) ⊕ ((U × Fin n) ⊕ ((L × Fin n) ⊕ (R × Fin n))))

abbrev FullJointCells (O U A L B R J : Type*) (n : ℕ) :=
  FrozenJointCells O U L R n ⊕ ProjectedJointCells O U A L B R J n

section JointArray

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] {n q v k : ℕ}

def frozenOldLeft {K : Type*} (x : FrozenJointCells O U L R n → K) : Matrix O L K :=
  fun i j => x (.inl (i,j))
def frozenOldRight {K : Type*} (x : FrozenJointCells O U L R n → K) : Matrix O R K :=
  fun i j => x (.inr (.inl (i,j)))
def frozenOldBasic {K : Type*} (x : FrozenJointCells O U L R n → K) : Matrix (Fin n) U K :=
  fun i j => x (.inr (.inr (.inl (j,i))))
def frozenLeftBasic {K : Type*} (x : FrozenJointCells O U L R n → K) : Matrix (Fin n) L K :=
  fun i j => x (.inr (.inr (.inr (.inl (j,i)))))
def frozenRightBasic {K : Type*} (x : FrozenJointCells O U L R n → K) : Matrix (Fin n) R K :=
  fun i j => x (.inr (.inr (.inr (.inr (j,i)))))

def frozenPart {K : Type*} (idx : FullJointCells O U A L B R J n ≃ Fin q) (t : Fin q → K) :
    FrozenJointCells O U L R n → K := fun j => t (idx (.inl j))

def operativePart {K : Type*} (idx : FullJointCells O U A L B R J n ≃ Fin q) (t : Fin q → K) :
    ProjectedJointCells O U A L B R J n → K := fun j => t (idx (.inr j))

def freezeJoint {K : Type*} (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (base : Fin q → K) (w : ProjectedJointCells O U A L B R J n → K) : Fin q → K :=
  fun j => Sum.elim (frozenPart idx base) w (idx.symm j)

theorem frozenPart_freezeJoint {K : Type*} (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (base : Fin q → K) (w : ProjectedJointCells O U A L B R J n → K) :
    frozenPart idx (freezeJoint idx base w) = frozenPart idx base := by
  funext j
  simp [frozenPart,freezeJoint]

theorem operativePart_freezeJoint {K : Type*} (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (base : Fin q → K) (w : ProjectedJointCells O U A L B R J n → K) :
    operativePart idx (freezeJoint idx base w) = w := by
  funext j
  simp [operativePart,freezeJoint]

theorem freezeJoint_self {K : Type*} (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (base : Fin q → K) : freezeJoint idx base (operativePart idx base) = base := by
  funext j
  obtain ⟨u,rfl⟩ := idx.surjective j
  cases u <;> simp [freezeJoint,frozenPart,operativePart]

theorem contDiff_freezeJoint (idx : FullJointCells O U A L B R J n ≃ Fin q) (base : Fin q → ℂ) :
    ContDiff ℂ ∞ (freezeJoint idx base) := by
  apply contDiff_pi.mpr
  intro j
  obtain ⟨u,rfl⟩ := idx.surjective j
  cases u with
  | inl i =>
    simp only [freezeJoint,Equiv.symm_apply_apply,Sum.elim_inl]
    exact contDiff_const
  | inr i =>
    simp only [freezeJoint,Equiv.symm_apply_apply,Sum.elim_inr]
    exact contDiff_apply ℂ (fun _ : ProjectedJointCells O U A L B R J n => ℂ) i

/-- Material columns are synthesized without any free column assigned
to an old or master row. The values on the three basic registers are
shared by all the rows using them. -/
def jointFullMaterial (idx : FullJointCells O U A L B R J n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (t : Fin q → ℂ) : Matrix (Fin n) (Fin v) ℂ :=
  let x := frozenPart idx t
  let w := operativePart idx t
  Matrix.of fun i j => projectedJointRegisterValues 1 (frozenOldBasic x) (frozenLeftBasic x)
    (frozenRightBasic x) (frozenOldLeft x) (frozenOldRight x) w (ord j) i

/-- The actual free slice gives precisely the projection of the full
material columns, even when the chosen common matrix is nonreal. -/
theorem jointFullMaterial_freeze_projection (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (H : Matrix (Fin k) (Fin n) ℂ) (t : Fin q → ℂ)
    (w : ProjectedJointCells O U A L B R J n → ℂ) :
    let x := frozenPart idx t
    H * jointFullMaterial idx ord (freezeJoint idx t w) = Matrix.of (fun i j =>
      projectedJointRegisterValues H (frozenOldBasic x) (frozenLeftBasic x) (frozenRightBasic x)
        (frozenOldLeft x) (frozenOldRight x) w (ord j) i) := by
  let x := frozenPart idx t
  ext i j
  simp only [jointFullMaterial, frozenPart_freezeJoint, operativePart_freezeJoint,Matrix.of_apply]
  exact (congrFun (projectedJointRegisterValues_natural H (frozenOldBasic x) (frozenLeftBasic x)
    (frozenRightBasic x) (frozenOldLeft x) (frozenOldRight x) w (ord j)) i).symm

/-- Each full material entry is a sum of products of its own numerical
row coordinates with the common basic firsts, or a single scalar first. -/
theorem contDiff_jointFullMaterial (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) : ContDiff ℂ ∞ (jointFullMaterial idx ord) := by
  apply contDiff_pi.mpr
  intro b
  apply contDiff_pi.mpr
  intro j
  obtain ⟨v,rfl⟩ := ord.symm.surjective j
  simp only [jointFullMaterial,Matrix.of_apply,Equiv.apply_symm_apply]
  have hcoord (t : FullJointCells O U A L B R J n) :
      ContDiff ℂ ∞ (fun x : Fin q → ℂ => x (idx t)) := contDiff_apply ℂ (fun _ : Fin q => ℂ) _
  rcases v with o | (a | (b' | j))
  · simp only [projectedJointRegisterValues,Pi.add_apply,Sum.elim_inl,projectedJointRegisterRead,
      ContinuousLinearMap.pi_apply,gridRowRead_apply,Matrix.one_mul,Matrix.mulVec,dotProduct]
    apply ContDiff.add
    · apply ContDiff.add
      · exact ContDiff.sum fun l _ => (hcoord (.inl (.inr (.inr (.inr (.inl (l,b))))))).mul
          (hcoord (.inl (.inl (o,l))))
      · exact ContDiff.sum fun r _ => (hcoord (.inl (.inr (.inr (.inr (.inr (r,b))))))).mul
          (hcoord (.inl (.inr (.inl (o,r)))))
    · exact ContDiff.sum fun u _ => (hcoord (.inl (.inr (.inr (.inl (u,b)))))).mul (hcoord (.inr (.inl (o,u))))
  · simp only [projectedJointRegisterValues,Pi.add_apply,Sum.elim_inl,Sum.elim_inr,projectedJointRegisterRead,
      ContinuousLinearMap.pi_apply,gridRowRead_apply,Matrix.one_mul,Matrix.mulVec,dotProduct,Pi.zero_apply,zero_add]
    exact ContDiff.sum fun l _ => (hcoord (.inl (.inr (.inr (.inr (.inl (l,b))))))).mul
      (hcoord (.inr (.inr (.inl (a,l)))))
  · simp only [projectedJointRegisterValues,Pi.add_apply,Sum.elim_inl,Sum.elim_inr,projectedJointRegisterRead,
      ContinuousLinearMap.pi_apply,gridRowRead_apply,Matrix.one_mul,Matrix.mulVec,dotProduct,Pi.zero_apply,zero_add]
    exact ContDiff.sum fun r _ => (hcoord (.inl (.inr (.inr (.inr (.inr (r,b))))))).mul
      (hcoord (.inr (.inr (.inr (.inl (b',r))))))
  · simp only [projectedJointRegisterValues,Pi.add_apply,Sum.elim_inr,projectedJointRegisterRead,
      ContinuousLinearMap.pi_apply,gridRowRead_apply,Matrix.one_mulVec,Pi.zero_apply,zero_add]
    exact hcoord (.inr (.inr (.inr (.inr (j,b)))))

end JointArray

section Normal

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] {n q v a r k : ℕ}

abbrev LargeSparseMarks (n a : ℕ) (star : Fin v → Finset (Fin v))
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :=
  Matrix (Fin a) (Fin (n-a)) ℂ × SparseWitnessCoordinates ℂ star i z

theorem contDiff_complexCentralForm (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (z : SparsePivotSlots star i) :
    ContDiff ℂ ∞ (fun u : SparseWitnessCoordinates ℂ star i z => sparseCentralForm i (sparseWitnessRows star i z u)) := by
  let A := fun u : SparseWitnessCoordinates ℂ star i z => sparseCentralPivot i (sparseWitnessRows star i z u)
  have hR := contDiff_complexSparseRows star i z
  have hA (x y : Fin r) : ContDiff ℂ ∞ (fun u => A u x y) := by
    by_cases h : x ≤ y
    · simpa only [A,sparseCentralPivot,if_pos h] using contDiff_pi.mp (contDiff_pi.mp hR x) (i y)
    · simpa only [A,sparseCentralPivot,if_neg h] using contDiff_pi.mp (contDiff_pi.mp hR y) (i x)
  apply contDiff_pi.mpr
  intro x
  apply contDiff_pi.mpr
  intro y
  change ContDiff ℂ ∞ (fun u => (A u).adjugate x y)
  simp_rw [Matrix.adjugate_apply]
  apply smoothComplexDet
  intro l j
  by_cases h : l=y
  · subst l
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne h] using hA l j

/-- The complete normal on full, unfrozen raw coordinates with the
canonical material-graph, integer projection, sparse-pivot and rank
branch specified. -/
def largeJointNormal (idx : FullJointCells O U A L B R J n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n) (Q : Matrix (Fin k) (Fin a) ℂ)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (s : LargeSparseRankChart k r) (m : LargeSparseMarks n a star i z) (t : Fin q → ℂ) :
    Matrix (Fin (largeChartHeight s)) (Fin (largeChartWidth s)) ℂ :=
  let S := sparseWitnessRows star i z m.2
  let T := Q * materialGraphPlane e m.1
  largeSparseNormal s (sparseCentralForm i S) (T * jointFullMaterial idx ord t * S.transpose)

private theorem smooth_joint_product {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {l b h : ℕ} (A : D → Fin l → Fin b → ℂ) (B : D → Fin b → Fin h → ℂ)
    (hA : ContDiff ℂ ∞ A) (hB : ContDiff ℂ ∞ B) :
    ContDiff ℂ ∞ (fun t i j => ((Matrix.of (A t)) * (Matrix.of (B t))) i j) :=
  contDiff_complexProduct (fun t => Matrix.of (A t)) (fun t => Matrix.of (B t)) hA hB

private theorem smooth_joint_product_t {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {l b h : ℕ} (A : D → Fin l → Fin b → ℂ) (B : D → Fin h → Fin b → ℂ)
    (hA : ContDiff ℂ ∞ A) (hB : ContDiff ℂ ∞ B) :
    ContDiff ℂ ∞ (fun t i j => ((Matrix.of (A t)) * (Matrix.of (B t)).transpose) i j) :=
  smooth_joint_product A (fun t i j => B t j i) hA
    (contDiff_pi.mpr fun j => contDiff_pi.mpr fun i => contDiff_pi.mp (contDiff_pi.mp hB i) j)

private theorem smooth_joint_data {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Q : Matrix (Fin k) (Fin a) ℂ) (T : D → Fin a → Fin n → ℂ)
    (P : D → Fin n → Fin v → ℂ) (S : D → Fin r → Fin v → ℂ)
    (ht : ContDiff ℂ ∞ T) (hp : ContDiff ℂ ∞ P) (hs : ContDiff ℂ ∞ S) :
    ContDiff ℂ ∞ (fun t i j => ((Q * Matrix.of (T t)) * Matrix.of (P t) * (Matrix.of (S t)).transpose) i j) :=
  smooth_joint_product_t (fun t => (Q * Matrix.of (T t)) * Matrix.of (P t)) S
    (smooth_joint_product (fun t => Q * Matrix.of (T t)) P
      (smooth_joint_product (fun _ => Q) T contDiff_const ht) hp) hs

private theorem smooth_pair_composition {D E F V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : E × F → V) (h : ContDiff ℂ ∞ f) (u : D → E) (v : D → F)
    (hu : ContDiff ℂ ∞ u) (hv : ContDiff ℂ ∞ v) :
    ContDiff ℂ ∞ (fun t => f (u t,v t)) :=
  h.comp (hu.prodMk hv)

private theorem smooth_normal_on_data {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (s : LargeSparseRankChart k r) (C : D → Fin r → Fin r → ℂ) (A : D → Fin k → Fin r → ℂ)
    (hc : ContDiff ℂ ∞ C) (ha : ContDiff ℂ ∞ A) :
    ContDiff ℂ ∞ (fun t i j => largeSparseNormal s (C t) (A t) i j) :=
  @smooth_pair_composition D (Matrix (Fin r) (Fin r) ℂ) (Matrix (Fin k) (Fin r) ℂ)
    (Matrix (Fin (largeChartHeight s)) (Fin (largeChartWidth s)) ℂ) _ _
    jointMatrixNorm jointMatrixComplex jointMatrixNorm jointMatrixComplex jointMatrixNorm jointMatrixComplex
    (fun z => largeSparseNormal s z.1 z.2) (contDiff_largeSparseNormal s) C A hc ha

private theorem smooth_full_normal_formula {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (s : LargeSparseRankChart k r) (Q : Matrix (Fin k) (Fin a) ℂ)
    (C : D → Matrix (Fin r) (Fin r) ℂ) (T : D → Matrix (Fin a) (Fin n) ℂ)
    (P : D → Matrix (Fin n) (Fin v) ℂ) (S : D → Matrix (Fin r) (Fin v) ℂ)
    (hc : ContDiff ℂ ∞ C) (ht : ContDiff ℂ ∞ T) (hp : ContDiff ℂ ∞ P) (hs : ContDiff ℂ ∞ S) :
    ContDiff ℂ ∞ (fun t => largeSparseNormal s (C t) ((Q*T t)*P t*(S t).transpose)) :=
  smooth_normal_on_data s C (fun t => (Q*T t)*P t*(S t).transpose) hc
    (smooth_joint_data Q T P S ht hp hs)

private theorem smooth_full_normal_inputs {D F W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (s : LargeSparseRankChart k r) (Q : Matrix (Fin k) (Fin a) ℂ)
    (C : F → Matrix (Fin r) (Fin r) ℂ) (T : D → Matrix (Fin a) (Fin n) ℂ)
    (P : W → Matrix (Fin n) (Fin v) ℂ) (S : F → Matrix (Fin r) (Fin v) ℂ)
    (hc : ContDiff ℂ ∞ C) (ht : ContDiff ℂ ∞ T) (hp : ContDiff ℂ ∞ P) (hs : ContDiff ℂ ∞ S) :
    ContDiff ℂ ∞ (fun t : (D × F) × W =>
      largeSparseNormal s (C t.1.2) ((Q*T t.1.1)*P t.2*(S t.1.2).transpose)) :=
  smooth_full_normal_formula s Q (fun t : (D × F) × W => C t.1.2) (fun t => T t.1.1)
    (fun t => P t.2) (fun t => S t.1.2) (hc.comp (contDiff_snd.comp contDiff_fst))
    (ht.comp (contDiff_fst.comp contDiff_fst)) (hp.comp contDiff_snd) (hs.comp (contDiff_snd.comp contDiff_fst))

theorem contDiff_largeJointNormal (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n)
    (Q : Matrix (Fin k) (Fin a) ℂ) (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (z : SparsePivotSlots star i) (s : LargeSparseRankChart k r) :
    ContDiff ℂ ∞ (fun x : LargeSparseMarks n a star i z × (Fin q → ℂ) =>
      largeJointNormal idx ord e Q star i z s x.1 x.2) := by
  exact smooth_full_normal_inputs (D := Fin a → Fin (n-a) → ℂ) (F := SparseWitnessCoordinates ℂ star i z)
    (W := Fin q → ℂ) s Q (fun u => sparseCentralForm i (sparseWitnessRows star i z u))
    (materialGraphPlane e) (jointFullMaterial idx ord) (sparseWitnessRows star i z)
    (contDiff_complexCentralForm star i z) (contDiff_complexGraph e) (contDiff_jointFullMaterial idx ord)
    (contDiff_complexSparseRows star i z)

end Normal

section ChartAtZero

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] {n q v a : ℕ}

abbrev selectedRegisterWidth (n : ℕ) := (n/20)/5
abbrev commonProjectionWidth (n : ℕ) := selectedRegisterWidth n / 2
abbrev commonGrid (n a : ℕ) := Matrix (Fin (commonProjectionWidth n)) (Fin a)
  (Fin (3*commonProjectionWidth n+1))

def complexGrid {n a : ℕ} (Q : commonGrid n a) : Matrix (Fin (commonProjectionWidth n)) (Fin a) ℂ :=
  fun i j => ((Q i j).val : ℂ)

def regularBasicRegisters (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R) (t : Fin q → ℝ) : Prop :=
  let f := frozenPart idx t
  selectedRegisterWidth n-1 ≤ ((frozenOldBasic f).submatrix id o).rank ∧
  selectedRegisterWidth n-1 ≤ ((frozenLeftBasic f).submatrix id l).rank ∧
  selectedRegisterWidth n-1 ≤ ((frozenRightBasic f).submatrix id s).rank

private theorem regular_on_free_slice {E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (G : F → Z) (embed : E → F) (g : E → Z)
    (u : E) (v : F) (point : embed u = v) (eqn : G ∘ embed = g)
    (dG : DifferentiableAt ℂ G v) (de : DifferentiableAt ℂ embed u)
    (zero : g u = 0) (onto : Function.Surjective (fderiv ℂ g u)) :
    G v = 0 ∧ Function.Surjective (fderiv ℂ G v) := by
  subst v
  have dg := fderiv_comp (𝕜 := ℂ) u dG de
  rw [eqn] at dg
  refine ⟨(congrFun eqn u).trans zero,?_⟩
  intro z
  obtain ⟨x,hx⟩ := onto z
  exact ⟨fderiv ℂ embed u x,(DFunLike.congr_fun dg x).symm.trans hx⟩

private theorem choose_material_grid_for_gram
    (old : Matrix (Fin n) U ℝ) (left : Matrix (Fin n) L ℝ) (right : Matrix (Fin n) R ℝ)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s₀ : Fin (selectedRegisterWidth n) ↪ R)
    (ho : selectedRegisterWidth n-1 ≤ (old.submatrix id o).rank)
    (hl : selectedRegisterWidth n-1 ≤ (left.submatrix id l).rank)
    (hr : selectedRegisterWidth n-1 ≤ (right.submatrix id s₀).rank)
    (hℓ : 6 ≤ selectedRegisterWidth n) (ha : n-2 ≤ a) (H : Matrix (Fin a) (Fin n) ℂ)
    (hH : H.rank = a) (P : Matrix (Fin n) (Fin v) ℂ) (D : Matrix (Fin v) (Fin v) ℂ)
    (zero : (H*P)*D*(H*P).transpose = 0) :
    ∃ (j : Fin a ↪ Fin n) (V : Matrix (Fin a) (Fin (n-a)) ℂ) (Q : commonGrid n a),
      let T := complexGrid Q * materialGraphPlane (completeFirstPivot j).choose V
      (T*old.map (algebraMap ℝ ℂ)).rank = commonProjectionWidth n ∧
      (T*left.map (algebraMap ℝ ℂ)).rank = commonProjectionWidth n ∧
      (T*right.map (algebraMap ℝ ℂ)).rank = commonProjectionWidth n ∧
      (T*P)*D*(T*P).transpose = 0 := by
  obtain ⟨j,V,hp,hbasis⟩ := exists_materialGraphPlane H hH
  let H₀ := materialGraphPlane (completeFirstPivot j).choose V
  have hHr : H₀.rank = a := by
    have hh := Matrix.rank_mul_le_right (H.submatrix id j) H₀
    change (H.submatrix id j * H₀).rank ≤ H₀.rank at hh
    rw [← hbasis,hH] at hh
    exact le_antisymm (by simpa using H₀.rank_le_card_height) hh
  have hgram : (H₀*P)*D*(H₀*P).transpose = 0 := by
    apply (replaceMaterialPlaneInGram (H.submatrix id j) hp H₀ P D).mp
    rw [← hbasis]
    exact zero
  obtain ⟨Q,h₀,h₁,h₂⟩ := threeRegisters_projectedRanks old left right o l s₀ ho hl hr H₀ hHr ha hℓ
  refine ⟨j,V,Q,h₀,h₁,h₂,?_⟩
  change ((complexGrid Q * H₀)*P)*D*((complexGrid Q * H₀)*P).transpose = 0
  calc
    _ = complexGrid Q * ((H₀*P)*D*(H₀*P).transpose) * (complexGrid Q).transpose := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = 0 := by rw [hgram, Matrix.mul_zero, Matrix.zero_mul]

private def frozen_registers {k : ℕ} (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (T : Matrix (Fin k) (Fin n) ℂ) (t : Fin q → ℂ) :
    (ProjectedJointCells O U A L B R J n → ℂ) → RegisteredNames O A B J → Fin k → ℂ :=
  let f := frozenPart idx t
  projectedJointRegisterValues T (frozenOldBasic f) (frozenLeftBasic f) (frozenRightBasic f) (frozenOldLeft f) (frozenOldRight f)

private theorem frozen_register_gram {k : ℕ} (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℂ)
    (t : Fin q → ℂ) (D : Matrix (Fin v) (Fin v) ℂ)
    (zero : let P := T * jointFullMaterial idx ord t
            P * D * P.transpose = 0) :
    let X := frozen_registers idx T t (operativePart idx t)
    let P := Matrix.of fun u j => X (ord j) u
    P*D*P.transpose = 0 := by
  have proj := jointFullMaterial_freeze_projection idx ord T t (operativePart idx t)
  rw [freezeJoint_self] at proj
  change (let P := Matrix.of fun u j => frozen_registers idx T t (operativePart idx t) (ord j) u
          P*D*P.transpose = 0)
  exact (congrArg (fun P : Matrix (Fin k) (Fin v) ℂ => P*D*P.transpose) proj).symm.trans zero

private theorem frozen_normal_pullback {k r : ℕ} (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n)
    (V : Matrix (Fin a) (Fin (n-a)) ℂ) (Q : Matrix (Fin k) (Fin a) ℂ)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (s : LargeSparseRankChart k r) (u : SparseWitnessCoordinates ℂ star i z) (t : Fin q → ℂ) :
    let S := sparseWitnessRows star i z u
    let X := frozen_registers idx (Q*materialGraphPlane e V) t
    let small := fun w => largeSparseNormal s (sparseCentralForm i S) (projectedEffectiveFrame ord S (X w))
    let G := largeJointNormal idx ord e Q star i z s (V,u)
    small (operativePart idx t) = 0 → Function.Surjective (fderiv ℂ small (operativePart idx t)) →
      G t = 0 ∧ Function.Surjective (fderiv ℂ G t) := by
  intro S X small G zero onto
  have hslice : G ∘ freezeJoint idx t = small := by
    funext w
    let T := Q * materialGraphPlane e V
    change largeSparseNormal s (sparseCentralForm i S)
      ((T*jointFullMaterial idx ord (freezeJoint idx t w))*S.transpose) = _
    have eq : T*jointFullMaterial idx ord (freezeJoint idx t w) = Matrix.of (fun h j => X w (ord j) h) :=
      jointFullMaterial_freeze_projection idx ord T t w
    rw [eq]
    exact congrArg (largeSparseNormal s (sparseCentralForm i S)) (projectedEffectiveFrame_apply ord S (X w)).symm
  have joint := contDiff_largeJointNormal idx ord e Q star i z s
  have hpartial : DifferentiableAt ℂ G t :=
    (joint.differentiable (by simp) ((V,u),t)).comp t
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (V,u) t).differentiableAt
  exact regular_on_free_slice G (freezeJoint idx t) small (operativePart idx t) t (freezeJoint_self idx t)
    hslice hpartial ((contDiff_freezeJoint idx t).differentiable (by simp) _) zero onto

/-- Recover the full holomorphic normal rank by differentiating the
explicit embedding of the free coordinates into the original joint array. -/
theorem largeJointChartAtZero (C : ℕ) (hn : (largeProjectedSparseRealBill C).choose ≤ n)
    (hℓ : 6 ≤ selectedRegisterWidth n) (ha : n-2 ≤ a)
    (idx : FullJointCells O U A L B R J n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s₀ : Fin (selectedRegisterWidth n) ↪ R) (t₀ : Fin q → ℝ) (hreg : regularBasicRegisters idx o l s₀ t₀)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1) (htotal : (∑ j : Fin v, (star j).card) ≤ C*n*(Nat.sqrt n+1))
    (H : Matrix (Fin a) (Fin n) ℂ) (hH : H.rank = a)
    (D : Matrix (Fin v) (Fin v) ℂ) (hD : D.IsSymm) (hlarge : 10000 < D.rank)
    (hsupp : ∀ i j, j ∉ star i → D i j = 0)
    (hzero : let P := jointFullMaterial idx ord (realCoefficientSlice q t₀)
             (H*P)*D*(H*P).transpose = 0) :
    ∃ (j : Fin a ↪ Fin n) (Q : commonGrid n a) (i : Fin D.rank ↪ Fin v) (z : SparsePivotSlots star i)
      (s : LargeSparseRankChart (commonProjectionWidth n) D.rank) (m : LargeSparseMarks n a star i z),
      let G := largeJointNormal idx ord (completeFirstPivot j).choose (complexGrid Q) star i z s m
      G (realCoefficientSlice q t₀) = 0 ∧ Function.Surjective (fderiv ℂ G (realCoefficientSlice q t₀)) ∧
      n+n/20+C*(Nat.sqrt n+1)+4*n+2*Module.finrank ℂ (SparseWitnessCoordinates ℂ star i z) <
        largeChartHeight s * largeChartWidth s := by
  let t := realCoefficientSlice q t₀
  let f₀ := frozenPart idx t₀
  let f := frozenPart idx t
  obtain ⟨j,V,Q,ho,hl,hr,hgram⟩ := choose_material_grid_for_gram (frozenOldBasic f₀)
    (frozenLeftBasic f₀) (frozenRightBasic f₀) o l s₀ hreg.1 hreg.2.1 hreg.2.2 hℓ ha H hH
    (jointFullMaterial idx ord t) D hzero
  let e := (completeFirstPivot j).choose
  let T := complexGrid Q * materialGraphPlane e V
  have proj := frozen_register_gram idx ord T t D hgram
  obtain ⟨i,z,u,s,hz,hsub,hfee⟩ := projectedJointLargeSparseChart C hn Δ hΔ star hdegree htotal ord
    T (frozenOldBasic f) (frozenLeftBasic f) (frozenRightBasic f) ho hl hr
    (frozenOldLeft f) (frozenOldRight f) (operativePart idx t) D hD hlarge hsupp proj
  have out := frozen_normal_pullback idx ord e V (complexGrid Q) star i z s u t hz hsub
  exact ⟨j,Q,i,z,s,(V,u),out.1,out.2,hfee⟩

end ChartAtZero

section Projection

variable {O U A L B R J X : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {n p q v a : ℕ}

private theorem marked_chart_null {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℝ Y] {b d : ℕ}
    (W : Set ((Fin p → ℝ) × X)) (hW : IsOpen W)
    (raw : (Fin p → ℝ) × X → Fin q → ℝ) (hs : ContDiffOn ℝ ∞ raw W)
    (hsub : ∀ z ∈ W, Function.Surjective (fderiv ℝ (fun t => raw (t,z.2)) z.1))
    (G : Y → (Fin q → ℂ) → Fin b → Fin d → ℂ)
    (hg : ContDiff ℂ ∞ (fun v : Y × (Fin q → ℂ) => G v.1 v.2))
    (bad : Set ((Fin p → ℝ) × (X × Y)))
    (hbad : ∀ z ∈ bad, let w := realCoefficientSlice q (raw (z.1,z.2.1))
      (z.1,z.2.1) ∈ W ∧ G z.2.2 w = 0 ∧ Function.Surjective (fderiv ℂ (G z.2.2) w) ∧
      Module.finrank ℝ (X × Y) < b*d) :
    volume (Prod.fst '' bad) = 0 := by
  let π := fun z : (Fin p → ℝ) × (X × Y) => (z.1,z.2.1)
  have hp : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hr : ContDiffOn ℝ ∞ (raw ∘ π) (π ⁻¹' W) :=
    hs.comp hp.contDiffOn (fun _ hz => hz)
  have hm : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × (X × Y) => z.2.2) := contDiff_snd.comp contDiff_snd
  have hG : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × (X × Y) =>
      G z.2.2 (realCoefficientSlice q (raw (π z)))) (π ⁻¹' W) :=
    (hg.restrict_scalars ℝ).comp_contDiffOn (hm.contDiffOn.prodMk ((realCoefficientSlice q).contDiff.comp_contDiffOn hr))
  apply complexMarked_realParameter_projection_null (X := X × Y) (F := Fin b → Fin d → ℂ)
    (π ⁻¹' W) (hW.preimage hp.continuous) (raw ∘ π) hr (fun v => G v.2) hG bad
  · intro z hz
    exact ⟨(hbad z hz).1,(hbad z hz).2.1⟩
  · intro z hz
    exact hsub (π z) (hbad z hz).1
  · intro z _
    have hf : ContDiff ℂ ∞ (G z.2.2) := hg.comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℂ ∞ (fun t : Fin q → ℂ => (z.2.2,t)))
    exact hf.differentiable (by simp) _
  · intro z hz
    have h := hbad z hz
    change Module.finrank ℝ (X × Y) <
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (G z.2.2) (realCoefficientSlice q (raw (z.1,z.2.1)))).toLinearMap)
    rw [LinearMap.range_eq_top.mpr h.2.2.1,finrank_top,Module.finrank_pi_fintype]
    simpa [Module.finrank_fin_fun] using h.2.2.2

private theorem sparse_mark_dimension (star : Fin v → Finset (Fin v)) {r : ℕ}
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) (C : ℕ) (ha : n-2 ≤ a) (han : a ≤ n)
    (hX : Module.finrank ℝ X ≤ n+n/20+C*(Nat.sqrt n+1)) :
    Module.finrank ℝ (X × LargeSparseMarks n a star i z) ≤
      n+n/20+C*(Nat.sqrt n+1)+4*n+2*Module.finrank ℂ (SparseWitnessCoordinates ℂ star i z) := by
  change Module.finrank ℝ (X × ((Fin a → Fin (n-a) → ℂ) × SparseWitnessCoordinates ℂ star i z)) ≤ _
  rw [Module.finrank_prod,Module.finrank_prod,finrank_real_of_complex (Fin a → Fin (n-a) → ℂ),
    finrank_real_of_complex (SparseWitnessCoordinates ℂ star i z)]
  have hmat : Module.finrank ℂ (Fin a → Fin (n-a) → ℂ) = a*(n-a) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  rw [hmat]
  have hgrass := Nat.mul_le_mul han (by omega : n-a ≤ 2)
  omega

/-- On the regular basic-register locus the full real joint parameter
exception is null after eliminating every complex material plane and
every sparse formal matrix of rank greater than 10000. The real
parameters remain outside the projection; the normal is charged only
once per complex rank. -/
theorem jointLargeAllPlanes_regular_projection_null
    (C : ℕ) (hn : (largeProjectedSparseRealBill C).choose ≤ n) (hℓ : 6 ≤ selectedRegisterWidth n)
    (ha : n-2 ≤ a) (han : a ≤ n) (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s₀ : Fin (selectedRegisterWidth n) ↪ R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (htotal : (∑ j : Fin v, (star j).card) ≤ C*n*(Nat.sqrt n+1))
    (W : Set ((Fin p → ℝ) × X)) (hW : IsOpen W)
    (raw : (Fin p → ℝ) × X → Fin q → ℝ) (hs : ContDiffOn ℝ ∞ raw W)
    (hsub : ∀ z ∈ W, Function.Surjective (fderiv ℝ (fun t => raw (t,z.2)) z.1))
    (hX : Module.finrank ℝ X ≤ n+n/20+C*(Nat.sqrt n+1)) :
    let P := fun y => jointFullMaterial idx ord (realCoefficientSlice q (raw y))
    volume (Prod.fst '' {y ∈ W | regularBasicRegisters idx o l s₀ (raw y) ∧
      ∃ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ,
        D.IsSymm ∧ 10000 < D.rank ∧ (∀ i j, j ∉ star i → D i j = 0) ∧ (H*P y)*D*(H*P y).transpose = 0}) = 0 := by
  let M (r : Fin (v+1)) (i : Fin r.val ↪ Fin v) (z : SparsePivotSlots star i) := LargeSparseMarks n a star i z
  let G (r : Fin (v+1)) (j : Fin a ↪ Fin n) (Q : commonGrid n a) (i : Fin r.val ↪ Fin v)
      (z : SparsePivotSlots star i) (s : LargeSparseRankChart (commonProjectionWidth n) r.val) :=
    largeJointNormal idx ord (completeFirstPivot j).choose (complexGrid Q) star i z s
  let bad (r : Fin (v+1)) (j : Fin a ↪ Fin n) (Q : commonGrid n a) (i : Fin r.val ↪ Fin v)
      (z : SparsePivotSlots star i) (s : LargeSparseRankChart (commonProjectionWidth n) r.val) :
      Set ((Fin p → ℝ) × (X × M r i z)) :=
    {y | let t := realCoefficientSlice q (raw (y.1,y.2.1))
         let g := G r j Q i z s y.2.2
         (y.1,y.2.1) ∈ W ∧ g t = 0 ∧ Function.Surjective (fderiv ℂ g t) ∧
           n+n/20+C*(Nat.sqrt n+1)+4*n+2*Module.finrank ℂ (SparseWitnessCoordinates ℂ star i z) <
             largeChartHeight s * largeChartWidth s}
  have hnul (r : Fin (v+1)) (j : Fin a ↪ Fin n) (Q : commonGrid n a) (i : Fin r.val ↪ Fin v)
      (z : SparsePivotSlots star i) (s : LargeSparseRankChart (commonProjectionWidth n) r.val) :
      volume (Prod.fst '' bad r j Q i z s) = 0 := by
    apply marked_chart_null (X := X) (Y := LargeSparseMarks n a star i z) (b := largeChartHeight s)
      (d := largeChartWidth s) W hW raw hs hsub (G r j Q i z s)
      (contDiff_largeJointNormal idx ord (completeFirstPivot j).choose (complexGrid Q) star i z s)
    intro y hy
    exact ⟨hy.1,hy.2.1,hy.2.2.1,(sparse_mark_dimension star i z C ha han hX).trans_lt hy.2.2.2⟩
  apply measure_mono_null (t := ⋃ (r : Fin (v+1)) (j : Fin a ↪ Fin n) (Q : commonGrid n a)
    (i : Fin r.val ↪ Fin v) (z : SparsePivotSlots star i) (s : LargeSparseRankChart (commonProjectionWidth n) r.val),
    Prod.fst '' bad r j Q i z s)
  · rintro _ ⟨y,⟨hy,hreg,H,hH,D,hD,hr,hstar,hzero⟩,rfl⟩
    obtain ⟨j,Q,i,z,s,m,h₀,h₁,h₂⟩ := largeJointChartAtZero C hn hℓ ha idx ord o l s₀ (raw y) hreg
      star Δ hΔ hdegree htotal H hH D hD hr hstar hzero
    let r : Fin (v+1) := ⟨D.rank,by have := D.rank_le_width; omega⟩
    exact mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Q,mem_iUnion.mpr ⟨i,mem_iUnion.mpr
      ⟨z,mem_iUnion.mpr ⟨s,(y.1,y.2,m),⟨hy,h₀,h₁,h₂⟩,rfl⟩⟩⟩⟩⟩⟩
  · exact measure_iUnion_null fun r => measure_iUnion_null fun j => measure_iUnion_null fun Q =>
      measure_iUnion_null fun i => measure_iUnion_null fun z => measure_iUnion_null (hnul r j Q i z)

end Projection

section BadRegisters

variable {O U A L B R J X : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {n p q v a ℓ : ℕ}

private def matrixCoordinates (i : Fin n × Fin ℓ ↪ Fin q) : (Fin q → ℝ) →L[ℝ] RectBlock n ℓ :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (i (j,k))

private theorem matrixCoordinates_onto (i : Fin n × Fin ℓ ↪ Fin q) : Function.Surjective (matrixCoordinates i) := by
  intro Y
  let f := fun t : Fin n × Fin ℓ => Y t.1 t.2
  refine ⟨Function.extend i f (fun _ => 0),?_⟩
  funext j k
  exact i.injective.extend_apply f (fun _ => 0) (j,k)

private theorem matrixCoordinateRankLoss_null (R₀ : ℕ) (i : Fin n × Fin ℓ ↪ Fin q)
    (V : Set X) (hV : IsOpen V) (raw : (Fin p → ℝ) × X → Fin q → ℝ)
    (hs : ContDiffOn ℝ ∞ raw (univ ×ˢ V))
    (hsub : ∀ t x, x ∈ V → Function.Surjective (fderiv ℝ (fun u => raw (u,x)) t))
    (hfee : Module.finrank ℝ X < (n-R₀)*(ℓ-R₀)) :
    volume {t : Fin p → ℝ | ∃ x ∈ V, (Matrix.of (matrixCoordinates i (raw (t,x)))).rank ≤ R₀} = 0 := by
  let C := matrixCoordinates i
  apply jointFirstRankProjectionNull V hV (fun y => C (raw y)) (C.contDiff.comp_contDiffOn hs) _ hfee
  intro t x hx
  have hd := (hs.contDiffAt ((isOpen_univ.prod hV).mem_nhds
    (show (t,x) ∈ univ ×ˢ V from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
  have hfix : HasFDerivAt (fun u : Fin p → ℝ => (u,x)) (ContinuousLinearMap.inl ℝ (Fin p → ℝ) X) t :=
    hasFDerivAt_prodMk_left t x
  have hslice : DifferentiableAt ℝ (raw ∘ fun u : Fin p → ℝ => (u,x)) t := hd.comp t hfix.differentiableAt
  have hchain := (C.hasFDerivAt.comp t hslice.hasFDerivAt).fderiv
  change Function.Surjective (fderiv ℝ ((fun y => C y) ∘ raw ∘ fun u : Fin p → ℝ => (u,x)) t)
  rw [hchain]
  exact (matrixCoordinates_onto i).comp (hsub t x hx)

private def axisPositions {S : Type*} (i : Fin ℓ ↪ S) : Fin n × Fin ℓ ↪ S × Fin n :=
  (Equiv.prodComm (Fin n) (Fin ℓ)).toEmbedding.trans (i.prodMap (Equiv.refl (Fin n)).toEmbedding)

/-- Failures of the three real basic ranks are removed in the very
same real parameter space on which the complex moving planes will be
tested. The finite union is independent of the moving plane. -/
theorem jointBasicRegisterFailure_projection_null
    (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R) (hℓ : 2 ≤ selectedRegisterWidth n)
    (V : Set X) (hV : IsOpen V) (raw : (Fin p → ℝ) × X → Fin q → ℝ)
    (hs : ContDiffOn ℝ ∞ raw (univ ×ˢ V))
    (hsub : ∀ t x, x ∈ V → Function.Surjective (fderiv ℝ (fun u => raw (u,x)) t))
    (hfee : Module.finrank ℝ X < (n-(selectedRegisterWidth n-2))*2) :
    volume {t : Fin p → ℝ | ∃ x ∈ V, ¬ regularBasicRegisters idx o l s (raw (t,x))} = 0 := by
  let width := selectedRegisterWidth n
  let e₀ : Fin n × Fin width ↪ FrozenJointCells O U L R n :=
    ((((axisPositions o).trans Function.Embedding.inl).trans Function.Embedding.inr).trans Function.Embedding.inr)
  let e₁ : Fin n × Fin width ↪ FrozenJointCells O U L R n :=
    (((((axisPositions l).trans Function.Embedding.inl).trans Function.Embedding.inr).trans
      Function.Embedding.inr).trans Function.Embedding.inr)
  let e₂ : Fin n × Fin width ↪ FrozenJointCells O U L R n :=
    (((((axisPositions s).trans Function.Embedding.inr).trans Function.Embedding.inr).trans
      Function.Embedding.inr).trans Function.Embedding.inr)
  let pos := fun e : Fin n × Fin width ↪ FrozenJointCells O U L R n =>
    (e.trans Function.Embedding.inl).trans idx.toEmbedding
  let bad := fun e : Fin n × Fin width ↪ FrozenJointCells O U L R n =>
    {t : Fin p → ℝ | ∃ x ∈ V, (Matrix.of (matrixCoordinates (pos e) (raw (t,x)))).rank ≤ width-2}
  have hnul (e : Fin n × Fin width ↪ FrozenJointCells O U L R n) : volume (bad e) = 0 := by
    apply matrixCoordinateRankLoss_null (width-2) (pos e) V hV raw hs hsub
    have hwidth : width-(width-2) = 2 := by dsimp [width]; omega
    rw [hwidth]
    exact hfee
  apply measure_mono_null (t := bad e₀ ∪ (bad e₁ ∪ bad e₂))
  · rintro t ⟨x,hx,hfail⟩
    by_contra hnot
    have h₀ : ¬ (Matrix.of (matrixCoordinates (pos e₀) (raw (t,x)))).rank ≤ width-2 :=
      fun hh => hnot (Or.inl ⟨x,hx,hh⟩)
    have h₁ : ¬ (Matrix.of (matrixCoordinates (pos e₁) (raw (t,x)))).rank ≤ width-2 :=
      fun hh => hnot (Or.inr (Or.inl ⟨x,hx,hh⟩))
    have h₂ : ¬ (Matrix.of (matrixCoordinates (pos e₂) (raw (t,x)))).rank ≤ width-2 :=
      fun hh => hnot (Or.inr (Or.inr ⟨x,hx,hh⟩))
    apply hfail
    change width-1 ≤ (Matrix.of (matrixCoordinates (pos e₀) (raw (t,x)))).rank ∧
      width-1 ≤ (Matrix.of (matrixCoordinates (pos e₁) (raw (t,x)))).rank ∧
      width-1 ≤ (Matrix.of (matrixCoordinates (pos e₂) (raw (t,x)))).rank
    omega
  · exact measure_union_null (hnul e₀) (measure_union_null (hnul e₁) (hnul e₂))

/-- The large-rank joint exclusion on all complex material planes, with
the three real register failures integrated. The sole differential
hypothesis is the submersion of the joint elementary real input array. -/
theorem jointLargeAllComplexPlanes_projection_null
    (C : ℕ) (hn : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (htotal : (∑ j : Fin v, (star j).card) ≤ C*n*(Nat.sqrt n+1))
    (V : Set X) (hV : IsOpen V) (raw : (Fin p → ℝ) × X → Fin q → ℝ)
    (hs : ContDiffOn ℝ ∞ raw (univ ×ˢ V))
    (hsub : ∀ t x, x ∈ V → Function.Surjective (fderiv ℝ (fun u => raw (u,x)) t))
    (hX : Module.finrank ℝ X ≤ n+n/20+C*(Nat.sqrt n+1)) :
    let P := fun y => jointFullMaterial idx ord (realCoefficientSlice q (raw y))
    volume (Prod.fst '' {y ∈ univ ×ˢ V | ∃ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a ∧
      ∃ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm ∧ 10000 < D.rank ∧
        (∀ i j, j ∉ star i → D i j = 0) ∧ (H*P y)*D*(H*P y).transpose = 0}) = 0 := by
  have h₆ := (le_max_left _ _).trans hn
  have htail := (le_max_right _ _).trans hn
  have hℓ : 6 ≤ selectedRegisterWidth n := by dsimp [selectedRegisterWidth]; omega
  have hreserve := (inertiaSquareRootReserve C).choose_spec n ((le_max_left _ _).trans htail)
    (C*(Nat.sqrt n+1)) le_rfl
  have hfee : Module.finrank ℝ X < (n-(selectedRegisterWidth n-2))*2 := by
    dsimp [selectedRegisterWidth]
    omega
  have hbad := jointBasicRegisterFailure_projection_null idx o l s (by omega) V hV raw hs hsub hfee
  have hgood := jointLargeAllPlanes_regular_projection_null C ((le_max_right _ _).trans htail) hℓ ha han
    idx ord o l s star Δ hΔ hdegree htotal (univ ×ˢ V) (isOpen_univ.prod hV) raw hs
    (fun y hy => hsub y.1 y.2 hy.2) hX
  apply measure_mono_null _ (measure_union_null hbad hgood)
  rintro _ ⟨y,hy,rfl⟩
  by_cases hreg : regularBasicRegisters idx o l s (raw y)
  · exact Or.inr ⟨y,⟨hy.1,hreg,hy.2⟩,rfl⟩
  · exact Or.inl ⟨y.2,hy.1.2,hreg⟩

end BadRegisters

section AffineElection

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {O U A L B R J N : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype N] {n p q v a : ℕ}

abbrev JointNumericalCells (O U A L B R : Type*) := (O × L) ⊕ ((O × R) ⊕ RegisterCells O U A L B R)

def jointPhysicalOrder : FullJointCells O U A L B R J n ≃
    JointNumericalCells O U A L B R ⊕ (RegisteredInputs L R U J × Fin n) where
  toFun := fun
    | .inl (.inl t) => .inl (.inl t)
    | .inl (.inr (.inl t)) => .inl (.inr (.inl t))
    | .inl (.inr (.inr (.inl (u,b)))) => .inr (.inr (.inr (.inl u)),b)
    | .inl (.inr (.inr (.inr (.inl (l,b))))) => .inr (.inl l,b)
    | .inl (.inr (.inr (.inr (.inr (r,b))))) => .inr (.inr (.inl r),b)
    | .inr (.inl t) => .inl (.inr (.inr (.inl t)))
    | .inr (.inr (.inl t)) => .inl (.inr (.inr (.inr (.inl t))))
    | .inr (.inr (.inr (.inl t))) => .inl (.inr (.inr (.inr (.inr t))))
    | .inr (.inr (.inr (.inr (j,b)))) => .inr (.inr (.inr (.inr j)),b)
  invFun := fun
    | .inl (.inl t) => .inl (.inl t)
    | .inl (.inr (.inl t)) => .inl (.inr (.inl t))
    | .inl (.inr (.inr (.inl t))) => .inr (.inl t)
    | .inl (.inr (.inr (.inr (.inl t)))) => .inr (.inr (.inl t))
    | .inl (.inr (.inr (.inr (.inr t)))) => .inr (.inr (.inr (.inl t)))
    | .inr (.inl l,b) => .inl (.inr (.inr (.inr (.inl (l,b)))))
    | .inr (.inr (.inl r),b) => .inl (.inr (.inr (.inr (.inr (r,b)))))
    | .inr (.inr (.inr (.inl u)),b) => .inl (.inr (.inr (.inl (u,b))))
    | .inr (.inr (.inr (.inr j)),b) => .inr (.inr (.inr (.inr (j,b))))
  left_inv := by
    rintro (w | w)
    · rcases w with w | (w | (w | (w | w))) <;> rfl
    · rcases w with w | (w | (w | w)) <;> rfl
  right_inv := by
    rintro (w | ⟨j,b⟩)
    · rcases w with w | (w | (w | (w | w))) <;> rfl
    · rcases j with j | (j | (j | j)) <;> rfl

abbrev JointNumberSpace (O U A L B R : Type*) := JointNumericalCells O U A L B R → ℝ

def assemblePhysicalJet (idx : FullJointCells O U A L B R J n ≃ Fin q) :
    (JointNumberSpace O U A L B R × (RegisteredInputs L R U J → Fin n → ℝ)) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun t => match jointPhysicalOrder (idx.symm t) with
    | .inl i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    | .inr (i,j) => ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj i)).comp (ContinuousLinearMap.snd ℝ _ _)

theorem assemblePhysicalJet_onto (idx : FullJointCells O U A L B R J n ≃ Fin q) :
    Function.Surjective (assemblePhysicalJet idx) := by
  let e := jointPhysicalOrder (O := O) (U := U) (A := A) (L := L) (B := B) (R := R) (J := J) (n := n)
  intro y
  refine ⟨(fun i => y (idx (e.symm (.inl i))),fun i j => y (idx (e.symm (.inr (i,j))))),?_⟩
  funext t
  obtain ⟨w,rfl⟩ := idx.surjective t
  obtain ⟨u,rfl⟩ := e.symm.surjective w
  cases u with
  | inl i => simp [assemblePhysicalJet,← show e = jointPhysicalOrder from rfl]
  | inr v => rcases v with ⟨i,j⟩; simp [assemblePhysicalJet,← show e = jointPhysicalOrder from rfl]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

def affineJointRealJet (idx : FullJointCells O U A L B R J n ≃ Fin q) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] (JointNumberSpace O U A L B R × FiniteJetParameters atlas N))
    (f₀ : N → M → ℝ) (basis : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N)
    (c : M) (y : (Fin p → ℝ) × E) : Fin q → ℝ :=
  assemblePhysicalJet idx ((coords y.1).1,affineRestrictedElementaryReadings atlas f₀ basis names
    (Equiv.refl (Fin n)).toEmbedding c ((coords y.1).2,y.2))

/-- The numerical coordinates and the actual chart firsts of the
global scalar fields form a real submersion. This supplies the raw
hypothesis of the large rank projection theorem. -/
theorem affineJointRealJet_regular (idx : FullJointCells O U A L B R J n ≃ Fin q) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] (JointNumberSpace O U A L B R × FiniteJetParameters atlas N))
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (c : M) :
    let V := (extChartAt I c).target
    let raw := affineJointRealJet idx atlas coords f₀ b names c
    ContDiffOn ℝ ∞ raw (univ ×ˢ V) ∧ ∀ t x, x ∈ V → Function.Surjective (fderiv ℝ (fun u => raw (u,x)) t) := by
  let V := (extChartAt I c).target
  let plane := (Equiv.refl (Fin n)).toEmbedding
  let read := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let L₀ := assemblePhysicalJet idx
  let Num := JointNumberSpace O U A L B R
  let Par := FiniteJetParameters atlas N
  let π := fun z : (Fin p → ℝ) × E => ((coords z.1).2,z.2)
  have hV := isOpen_extChartAt_target (I := I) c
  have h := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hcoords : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × E => coords z.1) := coords.contDiff.comp contDiff_fst
  have hπ : ContDiff ℝ ∞ π := (contDiff_snd.comp hcoords).prodMk contDiff_snd
  constructor
  · exact L₀.contDiff.comp_contDiffOn ((contDiff_fst.comp hcoords).contDiffOn.prodMk
      (h.1.comp hπ.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩)))
  · intro t x hx
    let z := coords t
    have hd := (h.1.contDiffAt ((isOpen_univ.prod hV).mem_nhds
      (show (z.2,x) ∈ univ ×ˢ V from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
    have hfix : HasFDerivAt (fun v : Par => (v,x)) (ContinuousLinearMap.inl ℝ Par E) z.2 :=
      hasFDerivAt_prodMk_left z.2 x
    have hread : DifferentiableAt ℝ (read ∘ fun v : Par => (v,x)) z.2 := hd.comp z.2 hfix.differentiableAt
    let D := fderiv ℝ (read ∘ fun v : Par => (v,x)) z.2
    let J₀ := (ContinuousLinearMap.fst ℝ Num Par).prod (D.comp (ContinuousLinearMap.snd ℝ Num Par))
    have hJ : HasFDerivAt (fun v : Num × Par => (v.1,read (v.2,x))) J₀ z :=
      (ContinuousLinearMap.fst ℝ Num Par).hasFDerivAt.prodMk
        (hread.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ Num Par).hasFDerivAt)
    have hD : Function.Surjective J₀ := by
      rintro ⟨y,Y⟩
      obtain ⟨v,hv⟩ := h.2 z.2 x hx Y
      exact ⟨(y,v),Prod.ext rfl hv⟩
    have hchain : HasFDerivAt (fun u : Fin p → ℝ => L₀ ((coords u).1,read ((coords u).2,x)))
        ((L₀.comp J₀).comp coords.toContinuousLinearMap) t :=
      (L₀.hasFDerivAt.comp z hJ).comp t coords.toContinuousLinearMap.hasFDerivAt
    change Function.Surjective (fderiv ℝ (fun u : Fin p → ℝ => L₀ ((coords u).1,read ((coords u).2,x))) t)
    rw [hchain.fderiv]
    exact ((assemblePhysicalJet_onto idx).comp hD).comp coords.surjective

/-- One joint real numerical tuple and smooth affine material family
in any prescribed open window exclude all formal ranks above 10000
on all complex planes of the specified dimension in every atlas chart. -/
theorem electAffineJointLargeAllComplexPlanes
    (C : ℕ) (hn : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R) (star : Fin v → Finset (Fin v))
    (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1)) (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (htotal : (∑ j : Fin v, (star j).card) ≤ C*n*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] (JointNumberSpace O U A L B R × FiniteJetParameters atlas N))
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N)
    (W : Set (Fin p → ℝ)) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ t ∈ W, ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target,
      let raw := affineJointRealJet idx atlas coords f₀ b names (c : M) (t,x)
      let P := jointFullMaterial idx ord (realCoefficientSlice q raw)
      ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
      ∀ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
        (H₀*P)*D*(H₀*P).transpose = 0 → D.rank ≤ 10000 := by
  let P := fun (c : atlas.centers) (y : (Fin p → ℝ) × E) => jointFullMaterial idx ord (realCoefficientSlice q
    (affineJointRealJet idx atlas coords f₀ b names (c : M) y))
  let bad := fun c : atlas.centers => Prod.fst '' {y ∈ (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I (c : M)).target |
    ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm ∧
      10000 < D.rank ∧ (∀ i j, j ∉ star i → D i j = 0) ∧ (H₀*P c y)*D*(H₀*P c y).transpose = 0}
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hbad (c : atlas.centers) : volume (bad c) = 0 := by
    have hreg := affineJointRealJet_regular idx atlas coords f₀ hf b names (c : M)
    exact jointLargeAllComplexPlanes_projection_null C hn ha han idx ord o l s star Δ hΔ hdegree htotal
      (extChartAt I (c : M)).target (isOpen_extChartAt_target (I := I) (c : M))
      (affineJointRealJet idx atlas coords f₀ b names (c : M)) hreg.1 hreg.2 (by rw [hE]; omega)
  have hall := measure_iUnion_null hbad
  obtain ⟨t,ht,htgood⟩ := ((frequently_ae_mem_iff.mpr (hW.measure_pos volume hne).ne').and_eventually
    (measure_eq_zero_iff_ae_notMem.mp hall)).exists
  refine ⟨t,ht,?_⟩
  intro c x hx
  dsimp only
  intro H₀ hH D hD hstars hzero
  by_contra! hr
  exact htgood (mem_iUnion.mpr ⟨c,(t,x),⟨⟨mem_univ _,hx⟩,H₀,hH,D,hD,hr,hstars,hzero⟩,rfl⟩)

end AffineElection

end CriticalEmbedding.Coefficients
