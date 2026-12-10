import CriticalEmbedding.SignedPencils.P03.MeasuredComplexStressRank
import CriticalEmbedding.Coefficients.FundedDirectionWindow

/-!
# Real one- and two-direction kernels of the measured table

Identify entries of each real form in its actual basis. Scalar inclusion
takes its real radical covectors into the true complex matrix kernel.
Real independent stresses stay complex independent in these entries,
so the two dimension bounds on the funded master matrix apply directly
to the real held space.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Incidence
open scoped BigOperators Matrix

section MatrixCoordinates

private def matrixEntryCoordinates (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K ≃ₗ[K] ((Fin n × Fin n) → K) where
  toFun A t := A t.1 t.2
  invFun f i j := f (i,j)
  left_inv _ := rfl
  right_inv f := funext fun ⟨_,_⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension of a real space of matrices is bounded by the dimension
of any complex matrix subspace containing all of its actual matrices. -/
theorem finrank_le_complex_matrix_space {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (D : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (hi : Function.Injective D)
    (P : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (hP : ∀ w, (D w).map Complex.ofReal∈P) :
    finrank ℝ V≤finrank ℂ P := by
  let b := finBasis ℝ V
  let read := (matrixEntryCoordinates ℝ n).toLinearMap.comp D
  have hread : Function.Injective read := (matrixEntryCoordinates ℝ n).injective.comp hi
  have hr := b.linearIndependent.map' read (LinearMap.ker_eq_bot.mpr hread)
  have hc := complexification_independent_real_columns (fun i => read (b i)) hr
  let e := (matrixEntryCoordinates ℂ n).symm
  have h : LinearIndependent ℂ (fun i => (D (b i)).map Complex.ofReal) :=
    hc.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  let U := span ℂ (range fun i => (D (b i)).map Complex.ofReal)
  have hdim : finrank ℂ U=finrank ℝ V := by simpa [U] using finrank_span_eq_card h
  rw [← hdim]
  exact finrank_mono (span_le.mpr (fun _ ⟨i,hi⟩ => hi ▸ hP (b i)))

end MatrixCoordinates

section Radicals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ}

private local instance mdkSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- A coordinate covector of the same real stress basis viewed over ℂ. -/
def measuredComplexDirection (b : Basis (Fin n) ℝ X) (u : X) : Fin n → ℂ :=
  realColumnComplexification _ (b.equivFun u)

theorem measuredComplexDirection_ne_zero (b : Basis (Fin n) ℝ X) {u : X} (hu : u≠0) :
    measuredComplexDirection b u≠0 := by
  intro hz
  apply hu
  apply b.equivFun.injective
  rw [map_zero]
  funext i
  exact congrArg Complex.re (congrFun hz i)

theorem measuredComplexDirection_independent (b : Basis (Fin n) ℝ X) {u : Fin 2 → X}
    (hu : LinearIndependent ℝ u) : LinearIndependent ℂ (fun i => measuredComplexDirection b (u i)) :=
  complexification_independent_real_columns (fun i => b.equivFun (u i))
    (hu.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective))

/-- Matrix multiplication on the actual covector equals the entire
bilinear reading on all basis elements. Symmetry changes its order. -/
theorem measuredComplexDirection_radical (b : Basis (Fin n) ℝ X)
    (q : PencilStressCoordinates n) (u : X)
    (hu : pencilStressReading b q u=0) :
    measuredComplexDirection b u∈(measuredComplexMatrix b q).mulVecLin.ker := by
  let Q := pencilStressReading b q
  let A := LinearMap.BilinForm.toMatrix b Q
  have h (i : Fin n) : (A *ᵥ b.equivFun u) i=0 := by
    have hs : Q (b i) u=Q u (b i) := materialStress_symm q _ _
    have hz : Q (b i) u=0 := hs.trans (LinearMap.congr_fun hu (b i))
    have hQ := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b Q (b i) u
    change Q (b i) u=dotProduct (fun j => b.repr (b i) j) (A *ᵥ b.equivFun u) at hQ
    simpa [dotProduct,Basis.repr_self,Finsupp.single_apply] using hQ.symm.trans hz
  change (measuredComplexMatrix b q) *ᵥ measuredComplexDirection b u=0
  funext i
  have hc := congrArg Complex.ofReal (h i)
  simpa only [measuredComplexMatrix,measuredComplexDirection,realColumnComplexification,A,Q,
    Matrix.mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero,
    Matrix.map_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] using hc

/-- For any real subspace of the original held table, supply its radical
directions on the original form. The only row formula is the equation of
the actual measured master in this coefficient basis. -/
theorem measured_direction_finrank_le_complex_held (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (A : Fin (verticalSlotCount n) → MaterialDirection.Ambient n)
    (hB : ∀ q j, MaterialDirection.pairing (A j) (measuredComplexMatrix b q)=(B q j : ℂ))
    (T : Submodule ℝ (measuredHeldForms b B)) (u : Set X)
    (hu : ∀ w : T, ∀ x∈u, ((w : measuredHeldForms b B) : LinearMap.BilinForm ℝ X) x=0) :
    finrank ℝ T≤finrank ℂ (MaterialDirection.held (span ℂ (measuredComplexDirection b '' u)) A) := by
  let W := measuredHeldForms b B
  let D := (LinearMap.BilinForm.toMatrix b).toLinearMap.comp (W.subtype.comp T.subtype)
  have hi : Function.Injective D :=
    (LinearMap.BilinForm.toMatrix b).injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  apply finrank_le_complex_matrix_space D hi
  intro w
  let E := measuredHeldEquiv b B
  let q := E.symm w.val
  have he : E q=w.val := E.apply_symm_apply w.val
  have hread : ((w.val : W) : LinearMap.BilinForm ℝ X)=pencilStressReading b q.val := by
    exact (congrArg Subtype.val he).symm
  have hmat : (D w).map Complex.ofReal=measuredComplexMatrix b q.val := by
    change (LinearMap.BilinForm.toMatrix b (w.val : LinearMap.BilinForm ℝ X)).map Complex.ofReal=_
    rw [hread] <;> rfl
  rw [hmat,MaterialDirection.held_iff]
  refine ⟨measuredComplexMatrix_symm b q.val,span_le.mpr ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply measuredComplexDirection_radical
    rw [← hread]
    exact hu w x hx
  · intro j
    rw [hB,show B q.val=0 from q.property] <;> rfl

/-- Each original real one- or two-direction exception is bounded by
its counterpart on the very same complexified master matrix. -/
theorem real_held_one_two_of_measured_complex
    (b : Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (A : Fin (verticalSlotCount n) → MaterialDirection.Ambient n)
    (hB : ∀ q j, MaterialDirection.pairing (A j) (measuredComplexMatrix b q)=(B q j : ℂ))
    (J : ℕ)
    (h₁ : ∀ u : Fin n → ℂ, u≠0 → finrank ℂ (MaterialDirection.held (span ℂ ({u} : Set (Fin n → ℂ))) A)≤n-1+J)
    (h₂ : ∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      finrank ℂ (MaterialDirection.held (span ℂ (range u)) A)≤J) :
    let W := measuredHeldForms b B
    (∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+J) ∧
      ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J := by
  intro W
  constructor
  · intro x hx
    have hsub := measured_direction_finrank_le_complex_held b B A hB (W.subtype.flip x).ker {x}
      (fun w u hu => by obtain rfl := Set.mem_singleton_iff.mp hu; exact w.property)
    rw [Set.image_singleton] at hsub
    exact hsub.trans (h₁ _ (measuredComplexDirection_ne_zero b hx))
  · intro x y hxy
    let v : Fin 2 → X := ![x,y]
    have hi : LinearIndependent ℂ (fun i => measuredComplexDirection b (v i)) :=
      measuredComplexDirection_independent b hxy
    have hsub := measured_direction_finrank_le_complex_held b B A hB (doubleStressKernel W x y) (range v) (by
      rintro w _ ⟨i,rfl⟩
      have hz : ((W.subtype.flip x).prod (W.subtype.flip y)) w.val=0 := w.property
      fin_cases i
      · exact congrArg Prod.fst hz
      · exact congrArg Prod.snd hz)
    rw [← Set.range_comp] at hsub
    exact hsub.trans (h₂ _ hi)

end Radicals

section RecordedRows

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ}

/-- Record a full list of real physical matrices on the ordered
coefficient tensor. Contraction sums both occurrences of an off-diagonal
entry. Each row may contain an arbitrary (non-square) installed tensor. -/
def recordedMaterialTable (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ) :
    PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ) :=
  LinearMap.pi fun k => ∑ i : Fin n, ∑ j : Fin n, A k i j •
    (LinearMap.proj (stressCoordinateIndex n (Sym2.mk i j)) : PencilStressCoordinates n →ₗ[ℝ] ℝ)

theorem recordedMaterialTable_apply (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ)
    (q : PencilStressCoordinates n) (k : Fin (verticalSlotCount n)) :
    recordedMaterialTable A q k=∑ i, ∑ j, A k i j * materialStressEntries n q i j := by
  simp only [recordedMaterialTable,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] <;> rfl

theorem measuredComplexMatrix_recorded_pairing (b : Basis (Fin n) ℝ X)
    (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ) (q : PencilStressCoordinates n) (k) :
    MaterialDirection.pairing ((A k).map Complex.ofReal) (measuredComplexMatrix b q)=
      (recordedMaterialTable A q k : ℂ) := by
  rw [measuredComplexMatrix,measured_bilinear_toMatrix,recordedMaterialTable_apply]
  change (∑ i, ∑ j, (A k i j : ℂ)*(materialStressEntries n q i j : ℂ))=_
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]

/-- Already recorded master rows satisfy the required complex row identities
by scalar inclusion, without a new pairing compatibility hypothesis. -/
theorem recorded_real_held_one_two (b : Basis (Fin n) ℝ X)
    (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ) (J : ℕ)
    (h₁ : ∀ u : Fin n → ℂ, u≠0 →
      finrank ℂ (MaterialDirection.held (span ℂ ({u} : Set (Fin n → ℂ))) (fun i => (A i).map Complex.ofReal))≤n-1+J)
    (h₂ : ∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      finrank ℂ (MaterialDirection.held (span ℂ (range u)) (fun i => (A i).map Complex.ofReal))≤J) :
    let W := measuredHeldForms b (recordedMaterialTable A)
    (∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+J) ∧
      ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J :=
  real_held_one_two_of_measured_complex b (recordedMaterialTable A) _
    (measuredComplexMatrix_recorded_pairing b A) J h₁ h₂

/-- A retained squared covector gives exactly the corresponding real
material square, with its actual row weight. -/
theorem recordedMaterialTable_square (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (verticalSlotCount n)) (c : ℝ) (v : Fin n → ℝ)
    (h : ∀ i j, A k i j=c*(v i*v j)) (q : PencilStressCoordinates n) :
    recordedMaterialTable A q k=c*dotProduct (materialSquareRow v) q := by
  rw [recordedMaterialTable_apply,materialSquareRow_apply]
  change (∑ i, ∑ j, A k i j * materialStressEntries n q i j)=
    c*(∑ i, ∑ j, materialStressEntries n q i j * (v i * v j))
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  ring

end RecordedRows

section Funded

open Manifold CriticalEmbedding.Coefficients.FundedDirection
open CriticalEmbedding.Coefficients.ComplexPrefix CriticalEmbedding.Coefficients.PhysicalPrefix
open CriticalEmbedding.Coefficients.FundedRestricted CriticalEmbedding.Coefficients.FundedPrefixInventory
open CriticalEmbedding.Coefficients.IntegerFundedPrefix CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.OldRows
open scoped Classical ContDiff AtlasParameterInstances

variable {X N E H M W L U : Type*} [Fintype W] [Fintype L] [Fintype U] [Fintype N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n q v p : ℕ}

local instance (m : ℕ) : Fintype (RetainedPlanePoint m) := Fintype.ofFinite _
local instance (m : ℕ) (hm : 0<m) : Fintype (RetainedFlag (RetainedPlanePoint m) (oldRetainedLines m hm)) :=
  Fintype.ofFinite _

/-- Feed the actual donated-row and prefix results to the same original
real table. Every candidate, chart first, erasure and nonzero surviving
row in the complex argument is retained in the real one/two-direction
conclusion. The infinite family of no-loss rank tests on W is an output. -/
theorem recorded_held_one_two_of_funded_pass
    (bX : Basis (Fin n) ℝ X) (hn : 9≤n) (hq : q=(n-1).choose 2) (pos : 0<n)
    (names : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (raw : PhysicalRegister.RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j,l i j ≠ 0) (hr : ∀ i j,r i j ≠ 0)
    (numbers : Num n U L L) (shift : PhysicalShift n pos) (hshift : ∀ j,shift j≠0)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (basis : Basis (Fin n) ℝ E) (t : Fin p → ℝ)
    (hpass : DenseFundedCharacters.Pass 35 pos names e raw reserve atlas coords f₀ basis t
      (fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)) shift numbers)
    (center : atlas.centers) (x : E) (hx : x∈(extChartAt I (center : M)).target)
    (erased : Finset (Fin q)) (hdrop : erased.card≤35*(Nat.sqrt n+1)) (enabled : Fin 2 → Bool)
    (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ)
    (place : Fin q → Fin (verticalSlotCount n)) (scale : Fin q → ℂ) (hscale : ∀ j∉erased,scale j≠0)
    (hwin : let P := actualSparseColumns (e.trans PhysicalRegister.channel) numbers
              (affineRestrictedElementaryReadings atlas f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x))
            ∀ g : SparseStarMenu n v (6000000000+2) (extendedDegree (oldDegree n)+1),
              ∀ a≥n-2, ∀ T : Matrix (Fin a) (Fin n) ℂ, T.rank=a →
              sampledGraphNullity g.val (T*P)≤16*((extendedDegree (oldDegree n)+1)+1))
    (hkept : let P := actualSparseColumns (e.trans PhysicalRegister.channel) numbers
               (affineRestrictedElementaryReadings atlas f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x))
             let layout := fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)
             ∀ j∉erased, (A (place j)).map Complex.ofReal=scale j •
               namedAmbient e P (fundedSquares layout (fun i => enabled i=true) shift names) j) :
    let H₀ := measuredHeldForms bX (recordedMaterialTable A)
    (∀ u : X, u≠0 → finrank ℝ (H₀.subtype.flip u).ker≤(n-1)+13603*(Nat.sqrt n+1)) ∧
      ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel H₀ u v)≤13603*(Nat.sqrt n+1) := by
  obtain ⟨h₁,h₂⟩ := FundedDirection.held_one_two_of_pass hn hq pos names e raw reserve
    l r hl hr numbers shift hshift atlas coords f₀ basis t hpass center x hx erased hdrop enabled
    (fun j => (A j).map Complex.ofReal) place scale hscale hwin hkept
  exact recorded_real_held_one_two bX A _ h₁ h₂

end Funded

section Combined

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {n : ℕ}

/-- The dimension fee in the actual funded theorem satisfies the
absolute square-root input of the signed group election. -/
theorem funded_direction_fee_bound {n : ℕ} (hn : 1≤n) :
    ((13603*(Nat.sqrt n+1) : ℕ) : ℝ) ≤ 27206*Real.sqrt (n : ℝ) := by
  have h₀ : (1 : ℝ)≤n := by exact_mod_cast hn
  have h₁ : (1 : ℝ)≤Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by simpa using h₀)
  have h₂ : ((Nat.sqrt n : ℕ) : ℝ)≤Real.sqrt (n : ℝ) := Real.nat_sqrt_le_real_sqrt
  push_cast
  linarith

/-- The two stress-dimension bounds and whole-rank lower bound on
one recorded list of master tensors. In each ordinary slot, the true
rank-one row formula supplies its square equation automatically. -/
theorem original_measured_stress_three_bounds
    (b : Basis (Fin n) ℝ X) (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ)
    (C : measuredHeldForms b (recordedMaterialTable A) →ₗ[ℝ] Y)
    (h₁ : ∀ u : Fin n → ℂ, u≠0 →
      finrank ℂ (MaterialDirection.held (span ℂ ({u} : Set (Fin n → ℂ))) (fun i => (A i).map Complex.ofReal))
        ≤n-1+13603*(Nat.sqrt n+1))
    (h₂ : ∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      finrank ℂ (MaterialDirection.held (span ℂ (range u)) (fun i => (A i).map Complex.ofReal))
        ≤13603*(Nat.sqrt n+1))
    (first : I → Fin n → ℝ) (slot : I → Fin (verticalSlotCount n)) (weight : I → ℝ)
    (hw : ∀ i,weight i≠0)
    (hrow : ∀ a i j, A (slot a) i j=weight a*(first a i*first a j))
    (hrank : ∀ M : Matrix (Fin n) (Fin n) ℂ, M≠0 → M.IsSymm → ∀ a : I → ℂ,
      (∀ i, a i≠0) → (∀ i, a i*complexCoordinateSquare M (first i)=0) → 97*n/100≤M.rank) :
    let W := measuredHeldForms b (recordedMaterialTable A)
    (∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+13603*(Nat.sqrt n+1)) ∧
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤13603*(Nat.sqrt n+1)) ∧
      ∀ v : C.ker, v≠0 → 97*n/100≤finrank ℝ (SignedPencilScratch.kernelForm W C v).range := by
  obtain ⟨hs,hd⟩ := recorded_real_held_one_two b A _ h₁ h₂
  exact ⟨hs,hd,measured_residual_rank_of_weighted_ordinary b (recordedMaterialTable A) C
    first slot weight hw (fun i => recordedMaterialTable_square A (slot i) (weight i) (first i) (hrow i)) _ hrank⟩

end Combined

end CriticalEmbedding.SignedPencils.P03
