import CriticalEmbedding.Coefficients.LargeSparseJointProjection
import CriticalEmbedding.Coefficients.Continuation.JointCoordinateElection

/-!
# Common real sparse election for all formal ranks above sixteen

The full-rank tests on the small numerical sublists form a genuine
open set. The large-rank joint null set has null sections at almost
every numerical point. At one such numerical point inside the small
open set, the same material parameters avoid both rank ranges. The
full material columns of the two arguments are identified entrywise.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Module MeasureTheory Continuation
open scoped Classical BigOperators Topology ContDiff

section OpenRows

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J]

theorem isOpen_fullRowRank {I V X : Type*} [Fintype I] [Fintype V] [TopologicalSpace X]
    (P : X → Matrix I V ℝ) (hP : Continuous P) :
    IsOpen {x | (P x).rank = Fintype.card I} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,j,hp⟩ := existsRectangularMinorOfLE (P x) (show Fintype.card I ≤ (P x).rank from hx.ge)
  have hm : Continuous (fun t => (P t).submatrix i j) := continuous_pi fun k =>
    continuous_pi fun l => (continuous_apply (j l)).comp ((continuous_apply (i k)).comp hP)
  have he : IsOpen {t | ((P t).submatrix i j).det ≠ 0} := isOpen_ne_fun hm.matrix_det continuous_const
  apply Filter.mem_of_superset (he.mem_nhds hp)
  intro t ht
  have h := Matrix.rank_of_det_ne_zero ht
  rw [Fintype.card_fin] at h
  exact le_antisymm (P t).rank_le_card_height (h.symm.le.trans ((P t).rank_submatrix_le i j))

def smallNumericalRegisters (K : ℕ) (w : JointNumberSpace O U A L B R) : Prop :=
  ∀ S : Finset (RegisteredNames O A B J), S.card ≤ K →
    (Matrix.of fun (i : {j : O // Sum.inl j ∈ S}) u => w (.inr (.inr (.inl (i.val,u))))).rank =
      Fintype.card {j : O // Sum.inl j ∈ S} ∧
    (Matrix.of fun (i : {j : A // Sum.inr (Sum.inl j) ∈ S}) u => w (.inr (.inr (.inr (.inl (i.val,u)))))).rank =
      Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S} ∧
    (Matrix.of fun (i : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) u => w (.inr (.inr (.inr (.inr (i.val,u)))))).rank =
      Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}

theorem smallNumericalRegisters_open (K : ℕ) :
    IsOpen {w : JointNumberSpace O U A L B R | smallNumericalRegisters (J := J) K w} := by
  let T := {S : Finset (RegisteredNames O A B J) // S.card ≤ K}
  let Z := JointNumberSpace O U A L B R
  let old (s : T) := fun w : Z => Matrix.of (fun (i : {j : O // Sum.inl j ∈ s.val}) u =>
    w (.inr (.inr (.inl (i.val,u)))))
  let left (s : T) := fun w : Z => Matrix.of (fun (i : {j : A // Sum.inr (Sum.inl j) ∈ s.val}) u =>
    w (.inr (.inr (.inr (.inl (i.val,u))))))
  let right (s : T) := fun w : Z => Matrix.of (fun (i : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ s.val}) u =>
    w (.inr (.inr (.inr (.inr (i.val,u))))))
  let V (s : T) := {w : Z | (old s w).rank = Fintype.card {j : O // Sum.inl j ∈ s.val} ∧
    (left s w).rank = Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ s.val} ∧
    (right s w).rank = Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ s.val}}
  have hV (s : T) : IsOpen (V s) :=
    (isOpen_fullRowRank (old s) (continuous_pi fun _ => continuous_pi fun _ => continuous_apply _)).inter
      ((isOpen_fullRowRank (left s) (continuous_pi fun _ => continuous_pi fun _ => continuous_apply _)).inter
        (isOpen_fullRowRank (right s) (continuous_pi fun _ => continuous_pi fun _ => continuous_apply _)))
  have he : {w : Z | smallNumericalRegisters (J := J) K w} = ⋂ s : T, V s := by
    ext w
    constructor
    · intro hw
      exact mem_iInter.mpr fun s => hw s.val s.property
    · intro hw S hS
      exact mem_iInter.mp hw ⟨S,hS⟩
  rw [he]
  exact isOpen_iInter_of_finite hV

/-- Holding the other two blocks of old coefficients fixed gives a
continuous section through any prescribed numerical point. The three
small-register minor elections therefore meet every full numerical
window. -/
theorem smallNumericalRegisters_in_open (K : ℕ) (h₀ : K ≤ Fintype.card U)
    (h₁ : K ≤ Fintype.card L) (h₂ : K ≤ Fintype.card R)
    (V : Set (JointNumberSpace O U A L B R)) (hV : IsOpen V) (hne : V.Nonempty) :
    (V ∩ {w | smallNumericalRegisters (J := J) K w}).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  let fix (w : RegisterCells O U A L B R → ℝ) : JointNumberSpace O U A L B R :=
    Sum.elim (fun t => x (.inl t)) (Sum.elim (fun t => x (.inr (.inl t))) w)
  have hfix : Continuous fix := by
    apply continuous_pi
    rintro (u | (u | u))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_apply u
  have hx' : fix (fun u => x (.inr (.inr u))) = x := by
    funext u
    rcases u with u | (u | u) <;> rfl
  have hnv : (fix ⁻¹' V).Nonempty := ⟨_,hx'.symm ▸ hx⟩
  obtain ⟨w,hw,hfull⟩ := electEverySmallRegisterSublist (J := J) K h₀ h₁ h₂ (fix ⁻¹' V)
    (hV.preimage hfix) hnv
  exact ⟨fix w,hw,hfull⟩

end OpenRows

/-- The continuous linear split of the real Euclidean coordinates is
the inverse of the same concatenation that preserves the two product
Lebesgue measures. -/
def sparseJointSplit (h p : ℕ) : (Fin (h+p) → ℝ) ≃L[ℝ] ((Fin h → ℝ) × (Fin p → ℝ)) :=
  ({ toFun := fun z => (fun i => z (finSumFinEquiv (.inl i)),fun j => z (finSumFinEquiv (.inr j)))
     invFun := fun z => jointParameterCoordinates h p z
     left_inv := by
       intro t
       funext b
       obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective b
       let left := fun i : Fin h => t (finSumFinEquiv (Sum.inl i))
       let right := fun j : Fin p => t (finSumFinEquiv (Sum.inr j))
       change jointParameterCoordinates h p (left,right) (finSumFinEquiv c)=t (finSumFinEquiv c)
       rw [jointParameterCoordinates_apply]
       cases c <;> rfl
     right_inv := by
       rintro ⟨x,y⟩
       apply Prod.ext
       · funext i
         exact jointParameterCoordinates_apply x y (.inl i)
       · funext j
         exact jointParameterCoordinates_apply x y (.inr j)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    (Fin (h+p) → ℝ) ≃ₗ[ℝ] ((Fin h → ℝ) × (Fin p → ℝ))).toContinuousLinearEquiv

theorem sparseJointSplit_pair {h p : ℕ} (x : Fin h → ℝ) (y : Fin p → ℝ) :
    sparseJointSplit h p (jointParameterCoordinates h p (x,y)) = (x,y) :=
  (sparseJointSplit h p).apply_symm_apply (x,y)

section SameColumns

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] {n q d v : ℕ}

def actualSparseColumns (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (α : RegisteredInputs L R U J → Fin n → ℝ) : Matrix (Fin n) (Fin v) ℂ :=
  let φ := algebraMap ℝ ℂ
  Matrix.of fun b j => registerSynthesis
    ((Matrix.of fun o l => w (.inl (o,l))).map φ)
    ((Matrix.of fun o r => w (.inr (.inl (o,r)))).map φ)
    ((Matrix.of fun o u => w (.inr (.inr (.inl (o,u))))).map φ)
    ((Matrix.of fun a l => w (.inr (.inr (.inr (.inl (a,l)))))).map φ)
    ((Matrix.of fun a r => w (.inr (.inr (.inr (.inr (a,r)))))).map φ)
    (fun i u => (α i u : ℂ)) (ord j) b

theorem fixedRegistered_eq_actualSparseColumns (ord : Fin v ≃ RegisteredNames O A B J)
    (idx : RegisteredInputs L R U J × Fin n ≃ Fin d) (w : JointNumberSpace O U A L B R)
    (α : RegisteredInputs L R U J → Fin n → ℝ) :
    complexRegisteredMaterialColumns idx ord (fun o l => w (.inl (o,l))) (fun o r => w (.inr (.inl (o,r))))
      (fun o u => w (.inr (.inr (.inl (o,u))))) (fun a l => w (.inr (.inr (.inr (.inl (a,l))))))
      (fun a r => w (.inr (.inr (.inr (.inr (a,r)))))) (flattenRealMaterialColumns idx α) =
      actualSparseColumns ord w α := by
  let φ := algebraMap ℝ ℂ
  let oldL := Matrix.of fun (o : O) (l : L) => w (.inl (o,l))
  let oldR := Matrix.of fun (o : O) (r : R) => w (.inr (.inl (o,r)))
  let oldU := Matrix.of fun (o : O) (u : U) => w (.inr (.inr (.inl (o,u))))
  let left := Matrix.of fun (a : A) (l : L) => w (.inr (.inr (.inr (.inl (a,l)))))
  let right := Matrix.of fun (b : B) (r : R) => w (.inr (.inr (.inr (.inr (b,r)))))
  let C := registerCoefficientMatrix (J := J) (oldL.map φ) (oldR.map φ) (oldU.map φ) (left.map φ) (right.map φ)
  have hread : (Matrix.of fun j b => realCoefficientSlice d (flattenRealMaterialColumns idx α) (idx (j,b))) =
      Matrix.of (fun j b => (α j b : ℂ)) := by
    ext j b
    change (α (idx.symm (idx (j,b))).1 (idx.symm (idx (j,b))).2 : ℂ) = _
    rw [idx.symm_apply_apply]
    rfl
  change (C * (Matrix.of fun j b => realCoefficientSlice d (flattenRealMaterialColumns idx α)
    (idx (j,b)))).transpose.submatrix id ord = _
  rw [hread]
  exact congrArg (fun X : Matrix (RegisteredNames O A B J) (Fin n) ℂ => X.transpose.submatrix id ord)
    (registerCoefficientMatrix_mul (oldL.map φ) (oldR.map φ) (oldU.map φ) (left.map φ) (right.map φ)
      (fun j b => (α j b : ℂ)))

private theorem registerSynthesis_entry (oL : Matrix O L ℂ) (oR : Matrix O R ℂ) (oU : Matrix O U ℂ)
    (left : Matrix A L ℂ) (right : Matrix B R ℂ) (α : RegisteredInputs L R U J → Fin n → ℂ)
    (i : RegisteredNames O A B J) (b : Fin n) :
    registerSynthesis oL oR oU left right α i b = Sum.elim
      (fun o => ((∑ l, oL o l * α (.inl l) b) + ∑ r, oR o r * α (.inr (.inl r)) b) +
        ∑ u, oU o u * α (.inr (.inr (.inl u))) b)
      (Sum.elim (fun a => ∑ l, left a l * α (.inl l) b)
        (Sum.elim (fun s => ∑ r, right s r * α (.inr (.inl r)) b)
          (fun j => α (.inr (.inr (.inr j))) b))) i := by
  rcases i with o | (a | (s | j)) <;> rfl

/-- Every coordinate of the rearranged joint reader is exactly its
original numerical entry or scalar first. -/
theorem assemblePhysicalJet_cell (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ)
    (j : FullJointCells O U A L B R J n) :
    assemblePhysicalJet idx (w,α) (idx j) =
      Sum.elim w (fun ij => α ij.1 ij.2) (jointPhysicalOrder j) := by
  simp only [assemblePhysicalJet,ContinuousLinearMap.pi_apply,idx.symm_apply_apply]
  rcases jointPhysicalOrder j with i | ⟨i,b⟩ <;> rfl

theorem jointFullMaterial_eq_actualSparseColumns (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (α : RegisteredInputs L R U J → Fin n → ℝ) :
    jointFullMaterial idx ord (realCoefficientSlice q (assemblePhysicalJet idx (w,α))) =
      actualSparseColumns ord w α := by
  ext b j
  obtain ⟨e,rfl⟩ := ord.symm.surjective j
  simp only [jointFullMaterial,Matrix.of_apply,actualSparseColumns,Equiv.apply_symm_apply]
  rcases e with o | (a | (s | j)) <;>
    simp only [projectedJointRegisterValues,projectedJointRegisterRead,Pi.add_apply,Sum.elim_inl,Sum.elim_inr,
      ContinuousLinearMap.pi_apply,gridRowRead_apply,Matrix.one_mul,Matrix.one_mulVec,Pi.zero_apply,zero_add,
      Matrix.mulVec,dotProduct,registerSynthesis_entry,Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply,
      frozenOldLeft,frozenOldRight,frozenOldBasic,frozenLeftBasic,frozenRightBasic,frozenPart,operativePart,
      realCoefficientSlice,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply,assemblePhysicalJet_cell,jointPhysicalOrder,Equiv.coe_fn_mk] <;>
    simp [mul_comm]

end SameColumns

section CommonAtlas

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {O U A L B R J N E H M : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n a v h d p q : ℕ}

/-- The bounded-rank null section at any numerical tuple satisfying
the small register rank conditions. The material fields are the
same fields as the large-rank joint election. -/
theorem fixedNumericalSmallSparse_section_null (C : ℕ) (hn : (nineGraph_realBudget C).choose ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1) (hw : smallNumericalRegisters (J := J) (10000*(Δ+1)) w)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (c : M) :
    let read := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding c
    let P := fun y : (Fin p → ℝ) × E => actualSparseColumns ord w (read (coords y.1,y.2))
    volume (Prod.fst '' {y ∈ univ ×ˢ (extChartAt I c).target |
      ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ,
        D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ star i → D i j = 0) ∧ 17 ≤ D.rank ∧ D.rank ≤ 10000 ∧
        (H₀*P y)*D*(H₀*P y).transpose = 0}) = 0 := by
  let plane := (Equiv.refl (Fin n)).toEmbedding
  let read := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let V := (extChartAt I c).target
  let W := (univ : Set (Fin p → ℝ)) ×ˢ V
  let π := fun y : (Fin p → ℝ) × E => (coords y.1,y.2)
  let L₀ := flattenRealMaterialColumns idx
  let raw := fun y : (Fin p → ℝ) × E => L₀ (read (π y))
  have hV := isOpen_extChartAt_target (I := I) c
  have hs := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hr : ContDiffOn ℝ ∞ raw W :=
    L₀.contDiff.comp_contDiffOn (hs.1.comp hπ.contDiffOn (fun _ hy => ⟨mem_univ _,hy.2⟩))
  have hsub (y : (Fin p → ℝ) × E) (hy : y ∈ W) :
      Function.Surjective (fderiv ℝ (fun t => raw (t,y.2)) y.1) := by
    have inside : (coords y.1,y.2)∈univ ×ˢ V := ⟨mem_univ _,hy.2⟩
    have hd : DifferentiableAt ℝ read (coords y.1,y.2) :=
      (hs.1.contDiffAt ((isOpen_univ.prod hV).mem_nhds inside)).differentiableAt (by simp)
    have hfix : HasFDerivAt (fun t : FiniteJetParameters atlas N => (t,y.2))
        (ContinuousLinearMap.inl ℝ (FiniteJetParameters atlas N) E) (coords y.1) :=
      hasFDerivAt_prodMk_left _ _
    have hread : DifferentiableAt ℝ (read ∘ fun t : FiniteJetParameters atlas N => (t,y.2)) (coords y.1) :=
      hd.comp (coords y.1) hfix.differentiableAt
    have hchain := ((L₀.hasFDerivAt.comp (coords y.1) hread.hasFDerivAt).comp y.1
      coords.toContinuousLinearMap.hasFDerivAt).fderiv
    change Function.Surjective (fderiv ℝ (((fun t => L₀ t) ∘ read ∘ fun t => (t,y.2)) ∘ fun t => coords t) y.1)
    rw [hchain]
    exact ((flattenRealMaterialColumns_surjective idx).comp (hs.2 (coords y.1) y.2 hy.2)).comp coords.surjective
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have h := allComplexPlanes_boundedSparse_projection_null C hn han ha Δ hΔ star hdegree idx ord
    (fun o l => w (.inl (o,l))) (fun o r => w (.inr (.inl (o,r))))
    (fun o u => w (.inr (.inr (.inl (o,u))))) (fun a l => w (.inr (.inr (.inr (.inl (a,l))))))
    (fun a r => w (.inr (.inr (.inr (.inr (a,r)))))) hw W (isOpen_univ.prod hV) raw hr hsub (by rw [hE]; omega)
  dsimp only at h ⊢
  simpa only [raw,L₀,π,fixedRegistered_eq_actualSparseColumns] using h

abbrev sparseCommonTail (C : ℕ) := max 600 (max (absoluteSmallPivotRegisterCapacity C).choose
  (max (nineGraph_realBudget C).choose (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose)))

/-- One numerical tuple from each prescribed open real window permits a
conull set of material parameters simultaneously excluding every formal
rank above sixteen, on every complex codimension-at-most-two plane of
the chosen dimension over all atlas charts. -/
theorem electCommonRealSparseSection (C : ℕ) (hn : sparseCommonTail C ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n)
    (joint : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1) (htotal : (∑ j : Fin v, (star j).card) ≤ C*n*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, smallNumericalRegisters (J := J) (10000*(Δ+1)) w ∧
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target,
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,x)
        let P := actualSparseColumns ord w α
        ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
        ∀ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
          (H₀*P)*D*(H₀*P).transpose = 0 → D.rank ≤ 16 := by
  let K := 10000*(Δ+1)
  let C₀ := (sparseJointSplit h p).trans (num.prodCongr coords)
  let read (c : atlas.centers) := affineRestrictedElementaryReadings atlas f₀ b names
    (Equiv.refl (Fin n)).toEmbedding (c : M)
  let P (c : atlas.centers) (u : Fin (h+p) → ℝ) (x : E) := jointFullMaterial joint ord
    (realCoefficientSlice q (affineJointRealJet joint atlas C₀ f₀ b names (c : M) (u,x)))
  let big (c : atlas.centers) := Prod.fst '' {y ∈ (univ : Set (Fin (h+p) → ℝ)) ×ˢ (extChartAt I (c : M)).target |
    ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm ∧ 10000 < D.rank ∧
      (∀ i j, j ∉ star i → D i j = 0) ∧ (H₀*P c y.1 y.2)*D*(H₀*P c y.1 y.2).transpose = 0}
  have hncap : (absoluteSmallPivotRegisterCapacity C).choose ≤ n := by dsimp [sparseCommonTail] at hn; omega
  have hnnine : (nineGraph_realBudget C).choose ≤ n := by dsimp [sparseCommonTail] at hn; omega
  have hnbig : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n := by
    dsimp [sparseCommonTail] at hn
    omega
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hbig (c : atlas.centers) : volume (big c) = 0 := by
    have hreg := affineJointRealJet_regular joint atlas C₀ f₀ hf b names (c : M)
    exact jointLargeAllComplexPlanes_projection_null C hnbig ha han joint ord o l s star Δ hΔ hdegree htotal
      (extChartAt I (c : M)).target (isOpen_extChartAt_target (I := I) (c : M))
      (affineJointRealJet joint atlas C₀ f₀ b names (c : M)) hreg.1 hreg.2 (by rw [hE]; omega)
  have hbigAE := (measurePreserving_jointParameterCoordinates h p).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbig))
  have hsections := Measure.ae_ae_of_ae_prod (p := fun z => jointParameterCoordinates h p z ∉ ⋃ c, big c) hbigAE
  have hcap := (absoluteSmallPivotRegisterCapacity C).choose_spec n hncap Δ hΔ
  have hK : K ≤ selectedRegisterWidth n := hcap.trans (min_le_left _ _)
  have ho : K ≤ Fintype.card U := hK.trans (by simpa using Fintype.card_le_of_injective o o.injective)
  have hl : K ≤ Fintype.card L := hK.trans (by simpa using Fintype.card_le_of_injective l l.injective)
  have hr : K ≤ Fintype.card R := hK.trans (by simpa using Fintype.card_le_of_injective s s.injective)
  let U₀ := V ∩ {w | smallNumericalRegisters (J := J) K w}
  have hU : IsOpen U₀ := hV.inter (smallNumericalRegisters_open K)
  have hUn : U₀.Nonempty := smallNumericalRegisters_in_open
    (O := O) (U := U) (A := A) (L := L) (B := B) (R := R) (J := J) K ho hl hr V hV hne
  have hnumOpen : IsOpen (num ⁻¹' U₀) := hU.preimage num.continuous
  obtain ⟨w₀,hw₀⟩ := hUn
  have hnumNon : (num ⁻¹' U₀).Nonempty := ⟨num.symm w₀,by simpa using hw₀⟩
  obtain ⟨w,hw,hwbig⟩ := ((frequently_ae_mem_iff.mpr (hnumOpen.measure_pos volume hnumNon).ne').and_eventually
    hsections).exists
  let small (c : atlas.centers) := Prod.fst '' {y ∈ (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I (c : M)).target |
    let B₀ := actualSparseColumns ord (num w) (read c (coords y.1,y.2))
    ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ,
      D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ star i → D i j = 0) ∧ 17 ≤ D.rank ∧ D.rank ≤ 10000 ∧
        (H₀*B₀)*D*(H₀*B₀).transpose = 0}
  have hsmall (c : atlas.centers) : volume (small c) = 0 :=
    fixedNumericalSmallSparse_section_null C hnnine ha han idx ord (num w) star Δ hΔ hdegree hw.2
      atlas coords f₀ hf b names (c : M)
  refine ⟨num w,hw.1,hw.2,?_⟩
  filter_upwards [hwbig,measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hsmall)] with t hb hs
  intro c x hx
  dsimp only
  intro H₀ hH D hD hstar hz
  let j := jointParameterCoordinates h p (w,t)
  have hj : C₀ j = (num w,coords t) := congrArg (num.prodCongr coords) (sparseJointSplit_pair w t)
  have he : P c j x = actualSparseColumns ord (num w) (read c (coords t,x)) := by
    change jointFullMaterial joint ord (realCoefficientSlice q (assemblePhysicalJet joint
      ((C₀ j).1,read c ((C₀ j).2,x)))) = _
    rw [hj]
    exact jointFullMaterial_eq_actualSparseColumns joint ord _ _
  have hbound : D.rank ≤ 10000 := by
    by_contra! hlarge
    apply hb (mem_iUnion.mpr ⟨c,(j,x),⟨⟨mem_univ _,hx⟩,H₀,hH,D,hD,hlarge,hstar,?_⟩,rfl⟩)
    rw [he]
    exact hz
  by_contra! h₁₇
  have hnz : D ≠ 0 := by intro hd; simp [hd] at h₁₇
  exact hs (mem_iUnion.mpr ⟨c,(t,x),⟨⟨mem_univ _,hx⟩,H₀,hH,D,hD,hnz,hstar,by omega,hbound,hz⟩,rfl⟩)

end CommonAtlas

section ActualRelations

variable {a v m : ℕ}

/-- Flatten the actual material Gram into rows indexed by an ordered
pair of material directions. The columns are the individual named
coefficient inputs, so their kernel is an actual relation space. -/
def materialCoefficientTable (P : Matrix (Fin a) (Fin v) ℂ)
    (F : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) : Matrix (Fin a × Fin a) (Fin m) ℂ :=
  fun ij k => (P*F (Pi.single k 1)*P.transpose) ij.1 ij.2

theorem materialCoefficientTable_apply (P : Matrix (Fin a) (Fin v) ℂ)
    (F : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) (u : Fin m → ℂ) (i j : Fin a) :
    (materialCoefficientTable P F).mulVec u (i,j) = (P*F u*P.transpose) i j := by
  have hu : (∑ k : Fin m, u k • Pi.single k (1 : ℂ)) = u := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  have hF : F u = ∑ k : Fin m, u k • F (Pi.single k 1) := by
    calc
      F u = F (∑ k : Fin m, u k • Pi.single k (1 : ℂ)) := congrArg F hu.symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  rw [hF,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  change ∑ k : Fin m, (P*F (Pi.single k 1)*P.transpose) i j * u k = _
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.mul_smul,Matrix.smul_mul,smul_eq_mul,mul_comm]

/-- A bound on the formal rank of every vanishing sparse Gram yields
a bound on the dimension of the kernel of the actual material table.
This fixed lower rank of the table is the quantity suitable for a
compact numerical window. -/
theorem actualSparseRelationDimension (P : Matrix (Fin a) (Fin v) ℂ)
    (F : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) (hF : Function.Injective F)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hdeg : ∀ j, (star j).card ≤ Δ+1)
    (hsym : ∀ u, (F u).IsSymm) (hsupp : ∀ u i j, j ∉ star i → F u i j = 0)
    (hraw : ∀ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
      P*D*P.transpose = 0 → D.rank ≤ 16) :
    Module.finrank ℂ (materialCoefficientTable P F).mulVecLin.ker ≤ 16*(Δ+1) ∧
      m-16*(Δ+1) ≤ (materialCoefficientTable P F).rank := by
  let K := (materialCoefficientTable P F).mulVecLin.ker
  let T := K.map F
  have hT : ∀ D ∈ T, D.IsSymm ∧ D.rank ≤ 16 ∧ ∀ i j, j ∉ star i → D i j = 0 := by
    rintro _ ⟨u,hu,rfl⟩
    have hz : P*F u*P.transpose = 0 := by
      ext i j
      exact (materialCoefficientTable_apply P F u i j).symm.trans (congrFun
        (show (materialCoefficientTable P F).mulVec u = 0 from hu) (i,j))
    exact ⟨hsym u,hraw _ (hsym u) (hsupp u) hz,hsupp u⟩
  let f := (F.comp K.subtype).codRestrict T (fun u => ⟨u.val,u.property,rfl⟩)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (hF (congrArg Subtype.val h))
  have hb := (LinearMap.finrank_le_finrank_of_injective hf).trans (Phase1Check.sparseFinrankBound star T hdeg hT)
  have he := (materialCoefficientTable P F).mulVecLin.finrank_range_add_finrank_ker
  change (materialCoefficientTable P F).rank + Module.finrank ℂ K = _ at he
  rw [Module.finrank_fin_fun] at he
  exact ⟨hb,by omega⟩

end ActualRelations

end CriticalEmbedding.Coefficients
