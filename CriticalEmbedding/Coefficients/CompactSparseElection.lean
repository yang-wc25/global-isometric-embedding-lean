import CriticalEmbedding.Coefficients.SparseJointElection
import CriticalEmbedding.Coefficients.Continuation.FiniteAvailability
import CriticalEmbedding.Incidence.Interfaces

/-!
# Compact complex-plane charts for the elected material relation rank

A largest coordinate minor of a full row matrix yields a material graph
whose entries all have modulus at most one. Thus finitely many compact
graphs cover every complex plane, including planes at coordinate-chart
boundaries. The fixed lower rank of the actual coefficient table has an
open numerical window on a compact family.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Metric Module MeasureTheory Continuation
open scoped Classical BigOperators ContDiff Topology

def materialGraphCube (a d : ℕ) : Set (Matrix (Fin a) (Fin d) ℂ) :=
  Set.pi univ (fun _ : Fin a => Set.pi univ (fun _ : Fin d => closedBall (0 : ℂ) 1))

theorem isCompact_materialGraphCube (a d : ℕ) : IsCompact (materialGraphCube a d) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem materialGraphCube_iff {a d : ℕ} (T : Matrix (Fin a) (Fin d) ℂ) :
    T ∈ materialGraphCube a d ↔ ∀ i j, ‖T i j‖ ≤ 1 := by
  constructor
  · intro h i j
    have atEntry : T i j ∈ closedBall (0 : ℂ) 1 := h i (mem_univ _) j (mem_univ _)
    simpa only [Metric.mem_closedBall,dist_zero_right] using atEntry
  · intro h i _ j _
    simpa only [Metric.mem_closedBall,dist_zero_right] using h i j

/-- Choose the largest coordinate determinant, allowing repeated column
indices when comparing possible single-column replacements. Cramer's
rule then puts the entire complementary matrix in the closed unit cube. -/
theorem boundedMaterialGraphCover {n a : ℕ} (H : Matrix (Fin a) (Fin n) ℂ) (hH : H.rank = a) :
    ∃ (j : Fin a ↪ Fin n) (T : Matrix (Fin a) (Fin (n-a)) ℂ), T ∈ materialGraphCube a (n-a) ∧
      (H.submatrix id j).det ≠ 0 ∧ H = H.submatrix id j * materialGraphPlane (completeFirstPivot j).choose T := by
  obtain ⟨j₀,_,hp₀,_⟩ := exists_materialGraphPlane H hH
  let f := fun u : Fin a → Fin n => ‖(H.submatrix id u).det‖
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ f ⟨(j₀ : Fin a → Fin n),Finset.mem_univ _⟩
  let B := H.submatrix id p
  have hB : B.det ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hp₀).trans_le (hp j₀ (Finset.mem_univ _)))
  have hj : Function.Injective p := by
    intro i j hij
    by_contra h
    apply hB
    exact Matrix.det_zero_of_column_eq h (fun k => congrArg (H k) hij)
  let j : Fin a ↪ Fin n := ⟨p,hj⟩
  let e := (completeFirstPivot j).choose
  let C := H.submatrix id (e ∘ Sum.inr)
  let T := B⁻¹ * C
  have hunit := isUnit_iff_ne_zero.mpr hB
  have hT (i : Fin a) (l : Fin (n-a)) : ‖T i l‖ ≤ 1 := by
    let c := e (.inr l)
    let v := H.col c
    have hcol : B.updateCol i v = H.submatrix id (Function.update p i c) := by
      ext k t
      by_cases h : t=i
      · subst t
        simp [Matrix.updateCol_self,v,c]
      · simp only [Matrix.updateCol_ne h,Matrix.submatrix_apply,Function.update_of_ne h,id_eq]
        rfl
    have hc := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer B v hunit) i
    simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply] at hc
    have he : B.det * T i l = (H.submatrix id (Function.update p i c)).det := by
      rw [← hcol]
      exact hc
    have hm := hp (Function.update p i c) (Finset.mem_univ _)
    change ‖(H.submatrix id (Function.update p i c)).det‖ ≤ ‖B.det‖ at hm
    rw [← he,norm_mul] at hm
    have hpos : 0 < ‖B.det‖ := norm_pos_iff.mpr hB
    by_contra! hgt
    nlinarith [mul_pos hpos (sub_pos.mpr hgt)]
  have hrec : B*Matrix.fromCols (1 : Matrix (Fin a) (Fin a) ℂ) T = H.submatrix id e := by
    rw [Matrix.mul_fromCols,Matrix.mul_one,show T = B⁻¹*C from rfl,Matrix.mul_nonsing_inv_cancel_left B C hunit]
    ext i l
    cases l with
    | inl l =>
      change H i (j l) = H i (e (.inl l))
      rw [(completeFirstPivot j).choose_spec]
    | inr l => rfl
  refine ⟨j,T,(materialGraphCube_iff T).mpr hT,hB,?_⟩
  calc
    H = (H.submatrix id e).submatrix id e.symm := by
      ext i l
      change H i l = H i (e (e.symm l))
      rw [e.apply_symm_apply]
    _ = (B*Matrix.fromCols 1 T).submatrix id e.symm := congrArg (fun A => A.submatrix id e.symm) hrec.symm
    _ = _ := (Matrix.submatrix_mul_equiv B (Matrix.fromCols 1 T) id (Equiv.refl _) e.symm).symm

theorem materialGraphPlane_fullRank {a d n : ℕ} (e : (Fin a ⊕ Fin d) ≃ Fin n)
    (T : Matrix (Fin a) (Fin d) ℂ) : (materialGraphPlane e T).rank = a := by
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse e T
  have h := Matrix.rank_mul_le_left (materialGraphPlane e T) R
  rw [hR, Matrix.rank_one, Fintype.card_fin] at h
  exact le_antisymm (by simpa using (materialGraphPlane e T).rank_le_card_height) h

theorem materialCoefficientTable_mem_kernel {a v m : ℕ} (P : Matrix (Fin a) (Fin v) ℂ)
    (F : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) (u : Fin m → ℂ) :
    u ∈ (materialCoefficientTable P F).mulVecLin.ker ↔ P*F u*P.transpose = 0 := by
  constructor
  · intro hu
    ext i j
    exact (materialCoefficientTable_apply P F u i j).symm.trans
      (congrFun (show (materialCoefficientTable P F).mulVec u = 0 from hu) (i,j))
  · intro h
    change (materialCoefficientTable P F).mulVec u = 0
    funext ij
    obtain ⟨i,j⟩ := ij
    exact (materialCoefficientTable_apply P F u i j).trans (congrFun (congrFun h i) j)

/-- An invertible change of basis on the material plane preserves the
named relations themselves. -/
theorem materialCoefficientTable_changeOfBasis {a v m n : ℕ} (B : Matrix (Fin a) (Fin a) ℂ)
    (hB : B.det ≠ 0) (H : Matrix (Fin a) (Fin n) ℂ) (P : Matrix (Fin n) (Fin v) ℂ)
    (F : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) :
    (materialCoefficientTable ((B*H)*P) F).mulVecLin.ker = (materialCoefficientTable (H*P) F).mulVecLin.ker := by
  ext u
  rw [materialCoefficientTable_mem_kernel,materialCoefficientTable_mem_kernel]
  exact replaceMaterialPlaneInGram B hB H P (F u)

theorem rectangularRankLowerOpen {X I J : Type*} [TopologicalSpace X] [Fintype I] [Fintype J]
    (A : X → Matrix I J ℂ) (hA : Continuous A) (k : ℕ) : IsOpen {x | k ≤ (A x).rank} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,j,hp⟩ := existsRectangularMinorOfLE (A x) hx
  have hopen : IsOpen {y | ((A y).submatrix i j).det ≠ 0} :=
    isOpen_ne_fun ((hA.matrix_submatrix i j).matrix_det) continuous_const
  apply Filter.mem_of_superset (hopen.mem_nhds hp)
  intro y hy
  have h := Matrix.rank_of_det_ne_zero hy
  rw [Fintype.card_fin] at h
  exact h.symm.le.trans ((A y).rank_submatrix_le i j)

section CompactWindow

variable {P X : Type*} [PseudoMetricSpace P] [TopologicalSpace X] {n v m a : ℕ}

/-- The table depends continuously on the true material columns and on
the finite named formal coefficient matrices. The witnesses and rows of
its kernel are taken after this actual specialization. -/
theorem continuous_materialCoefficientTable {W : Type*} [TopologicalSpace W]
    (A : W → Matrix (Fin a) (Fin v) ℂ) (hA : Continuous A)
    (F : W → (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ)
    (hF : ∀ j, Continuous (fun w => F w (Pi.single j 1))) :
    Continuous (fun w => materialCoefficientTable (A w) (F w)) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  apply continuous_pi
  intro k
  have h := (hA.matrix_mul (hF k)).matrix_mul hA.matrix_transpose
  exact (continuous_apply j).comp ((continuous_apply i).comp h)

/-- Compactness preserves a bound on the actual relation dimension. The
seed estimate may be proved using different sparse charts at each point. -/
theorem compactAllPlanes_relationDimensionWindow
    (K : Set X) (hK : IsCompact K) (w₀ : P)
    (A : P × X → Matrix (Fin n) (Fin v) ℂ) (hA : Continuous A)
    (F : P × X → (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ)
    (hF : ∀ j, Continuous (fun y => F y (Pi.single j 1)))
    (loss : ℕ)
    (hseed : ∀ x ∈ K, ∀ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a →
      Module.finrank ℂ (materialCoefficientTable (H*A (w₀,x)) (F (w₀,x))).mulVecLin.ker ≤ loss) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ closedBall w₀ δ, ∀ x ∈ K,
      ∀ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a →
        Module.finrank ℂ (materialCoefficientTable (H*A (w,x)) (F (w,x))).mulVecLin.ker ≤ loss := by
  let Z := X × Matrix (Fin a) (Fin (n-a)) ℂ
  let K' := K ×ˢ materialGraphCube a (n-a)
  let e := fun j : Fin a ↪ Fin n => (completeFirstPivot j).choose
  let base := fun z : P × Z => (z.1,z.2.1)
  let sample := fun (j : Fin a ↪ Fin n) (z : P × Z) => materialGraphPlane (e j) z.2.2 * A (base z)
  let table := fun (j : Fin a ↪ Fin n) (z : P × Z) => materialCoefficientTable (sample j z) (F (base z))
  let V := fun j : Fin a ↪ Fin n => {y : P × Z | m-loss ≤ (table j y).rank}
  have hbase : Continuous base := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hop (j : Fin a ↪ Fin n) : IsOpen (V j) := by
    have hg := (contDiff_complexGraph (e j)).continuous.comp (continuous_snd.comp (continuous_snd :
      Continuous (fun z : P × Z => z.2)))
    have hs : Continuous (sample j) := hg.matrix_mul (hA.comp hbase)
    exact rectangularRankLowerOpen _ (continuous_materialCoefficientTable _ hs _ (fun t => (hF t).comp hbase)) _
  have h₀ (j : Fin a ↪ Fin n) (z : Z) (hz : z ∈ K') : (w₀,z) ∈ V j := by
    let H := materialGraphPlane (e j) z.2
    have hh := hseed z.1 hz.1 H (materialGraphPlane_fullRank _ _)
    have hdim := (materialCoefficientTable (H*A (w₀,z.1)) (F (w₀,z.1))).mulVecLin.finrank_range_add_finrank_ker
    change (materialCoefficientTable (H*A (w₀,z.1)) (F (w₀,z.1))).rank + _ = _ at hdim
    rw [Module.finrank_fin_fun] at hdim
    change m-loss ≤ (materialCoefficientTable (H*A (w₀,z.1)) (F (w₀,z.1))).rank
    omega
  obtain ⟨δ,hδ,hball⟩ := compactChartParameterNeighborhood K' (hK.prod (isCompact_materialGraphCube _ _))
    V hop w₀ h₀
  refine ⟨δ,hδ,?_⟩
  intro w hw x hx H hH
  obtain ⟨j,T,hT,hB,hbasis⟩ := boundedMaterialGraphCover H hH
  let G := materialGraphPlane (e j) T
  let B := H.submatrix id j
  have hr := hball j (show (w,(x,T)) ∈ closedBall w₀ δ ×ˢ K' from ⟨hw,hx,hT⟩)
  change m-loss ≤ (materialCoefficientTable (G*A (w,x)) (F (w,x))).rank at hr
  have heq := materialCoefficientTable_changeOfBasis B hB G (A (w,x)) (F (w,x))
  have hn := (materialCoefficientTable (G*A (w,x)) (F (w,x))).mulVecLin.finrank_range_add_finrank_ker
  change (materialCoefficientTable (G*A (w,x)) (F (w,x))).rank + _ = _ at hn
  rw [Module.finrank_fin_fun] at hn
  rw [hbasis,heq]
  omega

/-- A single parameter ball works simultaneously on all complex material
planes and a compact spatial/auxiliary host. Baseline formal ranks give
the kernel dimension of the actual named table before the ball is taken. -/
theorem compactAllPlanes_sparseRelationWindow
    (K : Set X) (hK : IsCompact K) (w₀ : P)
    (A : P × X → Matrix (Fin n) (Fin v) ℂ) (hA : Continuous A)
    (F : P × X → (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ)
    (hF : ∀ j, Continuous (fun y => F y (Pi.single j 1)))
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hdeg : ∀ j, (star j).card ≤ Δ+1)
    (he : ∀ x ∈ K, Function.Injective (F (w₀,x))) (hsym : ∀ x ∈ K, ∀ u, (F (w₀,x) u).IsSymm)
    (hsupp : ∀ x ∈ K, ∀ u i j, j ∉ star i → F (w₀,x) u i j = 0)
    (hseed : ∀ x ∈ K, ∀ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a →
      ∀ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
      (H*A (w₀,x))*D*(H*A (w₀,x)).transpose = 0 → D.rank ≤ 16) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ closedBall w₀ δ, ∀ x ∈ K,
      ∀ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a →
        Module.finrank ℂ (materialCoefficientTable (H*A (w,x)) (F (w,x))).mulVecLin.ker ≤ 16*(Δ+1) := by
  apply compactAllPlanes_relationDimensionWindow K hK w₀ A hA F hF
  intro x hx H hH
  exact (actualSparseRelationDimension (H*A (w₀,x)) (F (w₀,x)) (he x hx)
    star Δ hdeg (hsym x hx) (hsupp x hx) (hseed x hx H hH)).1

end CompactWindow

section RealAndComplex

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {O U A L B R J N E H M : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n v h d p q : ℕ}

def realSparseMaterialColumns (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ) : Matrix (Fin n) (Fin v) ℝ :=
  Matrix.of (registeredMaterialOrder ord (registeredSampleMap n (fun o l => w (.inl (o,l)))
    (fun o r => w (.inr (.inl (o,r)))) (fun o u => w (.inr (.inr (.inl (o,u)))))
    (fun a l => w (.inr (.inr (.inr (.inl (a,l))))))
    (fun b r => w (.inr (.inr (.inr (.inr (b,r)))))) α))

private theorem complexify_register_entry (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (oU : Matrix O U ℝ) (left : Matrix A L ℝ) (right : Matrix B R ℝ)
    (α : RegisteredInputs L R U J → Fin n → ℝ) (j : RegisteredNames O A B J) (k : Fin n) :
    let φ := algebraMap ℝ ℂ
    φ (registerSynthesis oL oR oU left right α j k) =
      registerSynthesis (oL.map φ) (oR.map φ) (oU.map φ) (left.map φ) (right.map φ)
        (fun i b => φ (α i b)) j k := by
  let φ := algebraMap ℝ ℂ
  rcases j with o | (a | (b | j))
  · change φ (((∑ l, oL o l * α (.inl l) k) + ∑ r, oR o r * α (.inr (.inl r)) k) +
        ∑ u, oU o u * α (.inr (.inr (.inl u))) k) = _
    simp only [map_add,map_sum,map_mul] <;> rfl
  · change φ (∑ l, left a l * α (.inl l) k) = _
    simp only [map_sum,map_mul] <;> rfl
  · change φ (∑ r, right b r * α (.inr (.inl r)) k) = _
    simp only [map_sum,map_mul] <;> rfl
  · rfl

theorem realSparseMaterialColumns_map (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ) :
    (realSparseMaterialColumns ord w α).map (algebraMap ℝ ℂ) = actualSparseColumns ord w α := by
  ext i j
  let oL := Matrix.of fun (o : O) (l : L) => w (.inl (o,l))
  let oR := Matrix.of fun (o : O) (r : R) => w (.inr (.inl (o,r)))
  let oU := Matrix.of fun (o : O) (u : U) => w (.inr (.inr (.inl (o,u))))
  let left := Matrix.of fun (a : A) (l : L) => w (.inr (.inr (.inr (.inl (a,l)))))
  let right := Matrix.of fun (b : B) (r : R) => w (.inr (.inr (.inr (.inr (b,r)))))
  change algebraMap ℝ ℂ (registeredSampleMap n oL oR oU left right α (ord j) i) = _
  rw [registeredSampleMap_apply]
  exact complexify_register_entry oL oR oU left right α (ord j) i

/-- Every larger-dimensional plane contains an attained-rank subplane
of the elected dimension. A zero Gram restricts to those same rows. -/
theorem allLargerPlanes_sparseRank {a n v b : ℕ} (P : Matrix (Fin n) (Fin v) ℂ)
    (D : Matrix (Fin v) (Fin v) ℂ) (hb : a ≤ b)
    (hsmall : ∀ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a → (H*P)*D*(H*P).transpose = 0 → D.rank ≤ 16)
    (H : Matrix (Fin b) (Fin n) ℂ) (hH : H.rank = b) (hzero : (H*P)*D*(H*P).transpose = 0) :
    D.rank ≤ 16 := by
  obtain ⟨i,j,hp⟩ := existsRectangularMinorOfLE H (hb.trans hH.ge)
  let G := H.submatrix i id
  have hminor : (G.submatrix id j).det ≠ 0 := hp
  have hG := (fullSelectedRowRank G j hminor).trans (Fintype.card_fin _)
  have hrows : G*P = (H*P).submatrix i id := Matrix.submatrix_mul_equiv _ _ i (Equiv.refl _) id
  apply hsmall G hG
  calc
    _ = ((H*P)*D*(H*P).transpose).submatrix i i := by
      rw [hrows]
      calc
        _ = (((H*P)*D).submatrix i id) * ((H*P).submatrix i id).transpose := by
          rw [← Matrix.submatrix_mul_equiv (H*P) D i (Equiv.refl _) id]
          rfl
        _ = _ := Matrix.submatrix_mul_equiv ((H*P)*D) (H*P).transpose i (Equiv.refl _) i
    _ = 0 := by rw [hzero]; rfl

/-- The short real exclusion on the same three numerical arrays
as the complex election. This specializes the effective real Gram
calculation to the entire material space. -/
theorem fixedNumericalFullReal_section_null (C : ℕ) (hn : (absoluteBoundedSparseGramFee C).choose ≤ n)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1) (hw : smallNumericalRegisters (J := J) (10000*(Δ+1)) w)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (c : M) :
    let read := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding c
    let P := fun y : (Fin p → ℝ) × E => realSparseMaterialColumns ord w (read (coords y.1,y.2))
    volume (Prod.fst '' {y ∈ univ ×ˢ (extChartAt I c).target | ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ D ≠ 0 ∧
      (∀ i j, j ∉ star i → D i j = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧ P y*D*(P y).transpose = 0}) = 0 := by
  let plane := (Equiv.refl (Fin n)).toEmbedding
  let read := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let oldL := fun (o : O) (l : L) => w (.inl (o,l))
  let oldR := fun (o : O) (r : R) => w (.inr (.inl (o,r)))
  let oldU := fun (o : O) (u : U) => w (.inr (.inr (.inl (o,u))))
  let left := fun (a : A) (l : L) => w (.inr (.inr (.inr (.inl (a,l)))))
  let right := fun (b : B) (r : R) => w (.inr (.inr (.inr (.inr (b,r)))))
  let S := (registeredMaterialOrder (a := n) ord).comp (registeredSampleMap n oldL oldR oldU left right)
  let V := (extChartAt I c).target
  let W := (univ : Set (Fin p → ℝ)) ×ˢ V
  let π := fun y : (Fin p → ℝ) × E => (coords y.1,y.2)
  let P := fun y : (Fin p → ℝ) × E => S (read (π y))
  have hr := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hV := isOpen_extChartAt_target (I := I) c
  have hP : ContDiffOn ℝ ∞ P W := S.contDiff.comp_contDiffOn (hr.1.comp hπ.contDiffOn (fun _ hy => ⟨mem_univ _,hy.2⟩))
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  apply boundedRealSparseGram_projection_null C n hn (Nat.sub_le _ _) Δ hΔ
    (by rw [hE]; omega) star hdegree W (isOpen_univ.prod hV) P hP
  intro r h₃ h₁₀ i z u hp y hy
  let used := (Finset.univ.biUnion fun k => star (i k)).map ord.toEmbedding
  have hsize : used.card ≤ 10000*(Δ+1) := (sparseStarUnion_card star i ord Δ hdegree).trans
    (Nat.mul_le_mul_right (Δ+1) h₁₀)
  obtain ⟨ho,hl,hb⟩ := hw used hsize
  let G := effectiveSampleRead (a := n) (sparseWitnessRows star i z u)
  have honto := affineRegisteredSparseFrame_submersive atlas f₀ hf b names plane c y.2 hy.2
    (coords y.1) star i z u ord oldL oldR oldU left right hp ho hl hb
  have he : (fun t => G (S (read (t,y.2)))) =
      (fun t => G (fun k j => registerSynthesis oldL oldR oldU left right (read (t,y.2)) (ord j) k)) := by
    funext t
    apply congrArg G
    funext k j
    exact congrFun (congrFun (registeredSampleMap_apply oldL oldR oldU left right (read (t,y.2))) (ord j)) k
  change Function.Surjective (fderiv ℝ (fun t => G (fun k j =>
    registerSynthesis oldL oldR oldU left right (read (t,y.2)) (ord j) k)) (coords y.1)) at honto
  rw [← he] at honto
  have inside : (coords y.1,y.2) ∈ univ ×ˢ V := ⟨mem_univ _,hy.2⟩
  have hd : DifferentiableAt ℝ read (coords y.1,y.2) :=
    (hr.1.contDiffAt ((isOpen_univ.prod hV).mem_nhds inside)).differentiableAt (by simp)
  have hfix : HasFDerivAt (fun t : FiniteJetParameters atlas N => (t,y.2))
      (ContinuousLinearMap.inl ℝ (FiniteJetParameters atlas N) E) (coords y.1) := hasFDerivAt_prodMk_left _ _
  have hslice : DifferentiableAt ℝ (read ∘ fun t : FiniteJetParameters atlas N => (t,y.2)) (coords y.1) :=
    hd.comp (coords y.1) hfix.differentiableAt
  have hgs : DifferentiableAt ℝ ((fun t => (G.comp S) t) ∘ read ∘ fun t : FiniteJetParameters atlas N => (t,y.2))
      (coords y.1) := (G.comp S).differentiableAt.comp (coords y.1) hslice
  change Function.Surjective (fderiv ℝ (((fun t => (G.comp S) t) ∘ read ∘
    fun t : FiniteJetParameters atlas N => (t,y.2)) ∘ fun t => coords t) y.1)
  rw [(hgs.hasFDerivAt.comp y.1 coords.toContinuousLinearMap.hasFDerivAt).fderiv]
  exact honto.comp coords.surjective

/-- A single real numerical election supplies both required sparse
statements on the same conull set of the same material parameters.
Every full real sparse zero has rank at most two; every complex sparse
zero on any plane of codimension zero, one, or two has rank at most sixteen. -/
theorem electFullRealTwoAndAllComplexSixteen
    (C : ℕ) (hn : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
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
        let P := realSparseMaterialColumns ord w α
        (∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
          P*D*P.transpose = 0 → D.rank ≤ 2) ∧
        ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
          ∀ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
            (H₀*P.map (algebraMap ℝ ℂ))*D*(H₀*P.map (algebraMap ℝ ℂ)).transpose = 0 → D.rank ≤ 16 := by
  obtain ⟨w,hw,hwreg,hlarge⟩ := electCommonRealSparseSection C ((le_max_left _ _).trans hn) (a := n-2)
    le_rfl (Nat.sub_le _ _) joint idx ord o l s star Δ hΔ hdegree htotal atlas coords num f₀ hf b names V hV hne
  let read (c : atlas.centers) := affineRestrictedElementaryReadings atlas f₀ b names
    (Equiv.refl (Fin n)).toEmbedding (c : M)
  let P := fun (c : atlas.centers) (y : (Fin p → ℝ) × E) => realSparseMaterialColumns ord w (read c (coords y.1,y.2))
  let bad (c : atlas.centers) := Prod.fst '' {y ∈ (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I (c : M)).target |
    ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ star i → D i j = 0) ∧
      3 ≤ D.rank ∧ D.rank ≤ 10000 ∧ P c y*D*(P c y).transpose = 0}
  have hbad (c : atlas.centers) : volume (bad c) = 0 := fixedNumericalFullReal_section_null C
    ((le_max_right _ _).trans hn) ord w star Δ hΔ hdegree hwreg atlas coords f₀ hf b names (c : M)
  refine ⟨w,hw,hwreg,?_⟩
  filter_upwards [hlarge,measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbad)] with t ht havoid
  intro c x hx
  let P₀ := P c (t,x)
  let φ := algebraMap ℝ ℂ
  have he : P₀.map φ = actualSparseColumns ord w (read c (coords t,x)) := realSparseMaterialColumns_map _ _ _
  have hcplx (a : ℕ) (ha : n-2 ≤ a) (H₀ : Matrix (Fin a) (Fin n) ℂ) (hH : H₀.rank = a)
      (D : Matrix (Fin v) (Fin v) ℂ) (hD : D.IsSymm) (hstar : ∀ i j, j ∉ star i → D i j = 0)
      (hz : (H₀*P₀.map φ)*D*(H₀*P₀.map φ).transpose = 0) : D.rank ≤ 16 := by
    apply allLargerPlanes_sparseRank (P₀.map φ) D ha _ H₀ hH hz
    intro G hG hzero
    apply ht c x hx G hG D hD hstar
    rwa [← he]
  refine ⟨?_,hcplx⟩
  intro D hD hstar hz
  have hsym : (D.map φ).IsSymm := by ext i j; exact congrArg φ (hD.apply i j)
  have hsupp (i j : Fin v) (hh : j ∉ star i) : D.map φ i j = 0 := by simp [Matrix.map_apply,hstar i j hh]
  have hz' : P₀.map φ * D.map φ * (P₀.map φ).transpose = 0 := by
    change P₀ * D * P₀.transpose = 0 at hz
    rw [show (P₀.map φ).transpose = P₀.transpose.map φ from rfl, ← Matrix.map_mul,
      ← Matrix.map_mul,hz,Matrix.map_zero _ (map_zero _)]
  have hc := hcplx n (Nat.sub_le _ _) 1 (by simp) (D.map φ) hsym hsupp (by simpa using hz')
  have hbound := (realMatrixRank_le_complexRank D).trans hc
  by_contra! hr
  have hnz : D ≠ 0 := by intro heq; simp [heq] at hr
  exact havoid (mem_iUnion.mpr ⟨c,(t,x),⟨⟨mem_univ _,hx⟩,D,hD,hnz,hstar,by omega,by omega,hz⟩,rfl⟩)

end RealAndComplex

section NamedRows

open CriticalEmbedding.Incidence

/-- Use the original vertex naming in the actual Gram. This adapter
returns exactly the rank assertion used by the funded row test. Its
support hypothesis is checked on each named square, before taking
any linear combination or testing a kernel vector. -/
theorem actualRows_formalRank_two {n v q : ℕ} {V : Type*} [Fintype V] (e : Fin v ≃ V)
    (P : Matrix (Fin n) (Fin v) ℝ) (rows : Fin q → Matrix V V ℝ)
    (star : Fin v → Finset (Fin v)) (hrows : ∀ k, (rows k).IsSymm)
    (hsupp : ∀ k i j, j ∉ star i → rows k (e i) (e j) = 0)
    (hraw : ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
      P*D*P.transpose = 0 → D.rank ≤ 2) (u : Fin q → ℝ)
    (hzero : combination (actualRows (P.submatrix id e.symm) rows) u = 0) :
    (combination rows u).rank ≤ 2 := by
  let D := combination rows u
  let P₀ := P.submatrix id e.symm
  have hsym : D.IsSymm := by
    ext i j
    change (∑ k : Fin q, u k • rows k) j i = (∑ k : Fin q, u k • rows k) i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun z => u k*z) ((hrows k).apply i j)
  have hstar (i j : Fin v) (hh : j ∉ star i) : D.submatrix e e i j = 0 := by
    change (∑ k : Fin q, u k • rows k) (e i) (e j) = 0
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [hsupp k i j hh,mul_zero]
  have hP : P₀.submatrix id e = P := by
    ext i j
    change P i (e.symm (e j)) = P i j
    rw [e.symm_apply_apply]
  have hz : P₀*D*P₀.transpose = 0 := by
    simpa only [D,combination,actualRows,evaluate,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using hzero
  have hcong : P*(D.submatrix e e)*P.transpose = 0 := by
    calc
      _ = P₀.submatrix id e * D.submatrix e e * (P₀.submatrix id e).transpose := by rw [hP]
      _ = (P₀*D).submatrix id e * (P₀.submatrix id e).transpose := by rw [Matrix.submatrix_mul_equiv]
      _ = (P₀*D*P₀.transpose).submatrix id id := Matrix.submatrix_mul_equiv (P₀*D) P₀.transpose id e id
      _ = 0 := by rw [hz]; rfl
  have hr := hraw (D.submatrix e e) (hsym.submatrix e) hstar hcong
  rwa [D.rank_submatrix e e] at hr

end NamedRows

end CriticalEmbedding.Coefficients
