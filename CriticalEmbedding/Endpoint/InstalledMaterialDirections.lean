import CriticalEmbedding.Endpoint.ComplexOrdinaryDimension
import CriticalEmbedding.Coefficients.NamedBasicRestriction
import CriticalEmbedding.Coefficients.FundedRestrictedRelations
import CriticalEmbedding.Coefficients.AffineFundedStallElection

/-!
# Named basic ranks and double annihilation in the installed pencil

The real double kernel embeds, with both real and imaginary coefficients,
in the complex directional kernel of the original measured rows.  The
complex rank-nullity estimate then applies without a real-dimension factor
of two.  The initial formal relation and the chronological stall exclusion
are tested on the same restricted table.  The four named basic images use
one elected scalar tuple and the physical finite-rank comparisons at the
end concern the same installed operator.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Matrix Module Manifold Coefficients Coefficients.Continuation Incidence
open Coefficients.MaterialDirection Coefficients.ComplexPrefix Coefficients.PhysicalPrefix
open Coefficients.ComplexStall Coefficients.AffineFundedStall Coefficients.FundedPrefixInventory
open Incidence.FundedGraph Incidence.FundedInventory Incidence.FundedBaseline
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology AtlasParameterInstances TensorProduct Matrix

/-- On the elected dimension tail the actual funded support graph has
enough slack to absorb the two square-root rounding conventions, including
all perfect squares. -/
theorem installedMaterial_closed_star {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    extendedDegree (oldDegree n)+1 ≤ 400*(Nat.sqrt n+1) := by
  have hl := absoluteEndpointThreshold_source hn
  have hs : 200 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
  have hp := order_le_sqrt (n := n) (by omega)
  rw [extendedDegree_formula]
  unfold oldDegree
  omega

theorem installedMaterial_rounded_fee {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    (35+16*400+32)*(Nat.sqrt n+1) ≤ 13603*ceilSqrt n := by
  have hl := absoluteEndpointThreshold_source hn
  have hs : 200 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
  have hc := natSqrt_le_ceilSqrt n
  omega

section Matrices

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem table_re_sum {K : Type*} [Fintype K] (f : K → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := map_sum Complex.reCLM f Finset.univ

private theorem table_im_sum {K : Type*} [Fintype K] (f : K → ℂ) :
    (∑ i, f i).im = ∑ i, (f i).im := map_sum Complex.imCLM f Finset.univ

/-- Entrywise contraction with the real form in its actual source basis. -/
def materialRowReading (b : Basis (Fin n) ℝ V) (A : Matrix (Fin n) (Fin n) ℝ)
    (f : LinearMap.BilinForm ℝ V) : ℝ :=
  ∑ i, ∑ j, A i j*f (b i) (b j)

theorem materialRow_pairing (b : Basis (Fin n) ℝ V) (A : Matrix (Fin n) (Fin n) ℝ)
    (f g : LinearMap.BilinForm ℝ V) :
    pairing (A.map (algebraMap ℝ ℂ)) (ordinaryComplexMatrix b f g) =
      (⟨materialRowReading b A f,materialRowReading b A g⟩ : ℂ) := by
  apply Complex.ext
  · change (∑ i, ∑ j, ((A i j : ℝ) : ℂ) * (⟨f (b i) (b j),g (b i) (b j)⟩ : ℂ)).re = _
    simp [table_re_sum,Complex.mul_re,materialRowReading]
  · change (∑ i, ∑ j, ((A i j : ℝ) : ℂ) * (⟨f (b i) (b j),g (b i) (b j)⟩ : ℂ)).im = _
    simp [table_im_sum,Complex.mul_im,materialRowReading]

/-- Both entries of a simple product may use different physical
covectors. For an ordinary retained square they coincide. -/
def materialProductRow (b : Basis (Fin n) ℝ V) (v w : V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => b.equivFun v i * b.equivFun w j

theorem materialProductRow_read (b : Basis (Fin n) ℝ V) (v w : V) (f : LinearMap.BilinForm ℝ V) :
    materialRowReading b (materialProductRow b v w) f = f v w := by
  conv_rhs => rw [← b.sum_repr v,← b.sum_repr w]
  simp only [materialRowReading,materialProductRow,Matrix.of_apply,Module.Basis.equivFun_apply,
    map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A named retained material matrix is actually evaluated, up to its
nonzero scale, by one of the original output coordinates of B. -/
def IsMeasuredMaterialRow (b : Basis (Fin n) ℝ V)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ i : Fin (verticalSlotCount n), ∃ c : ℝ, c ≠ 0 ∧ ∀ t,
    B t i = c*materialRowReading b A (pencilStressReading b t)

theorem IsMeasuredSquare.materialRow {b : Basis (Fin n) ℝ V}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)} {v : V}
    (h : IsMeasuredSquare b B v) : IsMeasuredMaterialRow b B (materialProductRow b v v) := by
  obtain ⟨i,c,hc,hread⟩ := h
  exact ⟨i,c,hc,fun t => by rw [materialProductRow_read]; exact hread t⟩

theorem IsMeasuredMaterialRow.pair_zero {b : Basis (Fin n) ℝ V}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMeasuredMaterialRow b B A) (q w : B.ker) :
    pairing (A.map (algebraMap ℝ ℂ))
      (ordinaryComplexMatrix b (pencilStressReading b q.val) (pencilStressReading b w.val)) = 0 := by
  obtain ⟨i,c,hc,hread⟩ := h
  have hz (t : B.ker) : materialRowReading b A (pencilStressReading b t.val) = 0 := by
    have hzero := congrFun (show B t.val = 0 from t.property) i
    rw [hread] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hc
  rw [materialRow_pairing,hz q,hz w] <;> rfl

private theorem real_stress_column (b : Basis (Fin n) ℝ V) (f : LinearMap.BilinForm ℝ V) (x : V) (i : Fin n) :
    (∑ j, f (b i) (b j)*b.equivFun x j) = f (b i) x := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [Module.Basis.equivFun_apply,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Multiplication by an actual covector reads the column of the same
bilinear form, for the real and imaginary coefficient vectors separately. -/
theorem material_mulVec_basis (b : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V) (x : V) (i : Fin n) :
    (ordinaryComplexMatrix b f g).mulVec (realCoefficientSlice n (b.equivFun x)) i =
      (⟨f (b i) x,g (b i) x⟩ : ℂ) := by
  change (∑ j, (⟨f (b i) (b j),g (b i) (b j)⟩ : ℂ)*((b.equivFun x j : ℝ) : ℂ)) = _
  apply Complex.ext
  · simpa [table_re_sum,Complex.mul_re] using real_stress_column b f x i
  · simpa [table_im_sum,Complex.mul_im] using real_stress_column b g x i

end Matrices

section DoubleKernel

variable {n h m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
local notation "Cov" => StrongDual ℝ X


/-- This is the complex span of the two original directions in the elected
cotangent basis. Its dimension is exactly two for real independent inputs. -/
def materialDirectionSpan (b : Basis (Fin n) ℝ (StrongDual ℝ X)) (u v : Cov) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (range (fun i : Fin 2 => realCoefficientSlice n (b.equivFun (![u,v] i))))

theorem materialDirectionSpan_finrank (b : Basis (Fin n) ℝ (StrongDual ℝ X)) (u v : Cov) (huv : LinearIndependent ℝ ![u,v]) :
    finrank ℂ (materialDirectionSpan b u v) = 2 := by
  let P : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i j => b.equivFun (![u,v] j) i
  have hcols : LinearIndependent ℝ P.col := huv.map' b.equivFun.toLinearMap
    (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
  have hr : P.rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa using finrank_span_eq_card hcols
  have hc : (P.map (algebraMap ℝ ℂ)).rank = 2 := (ordinaryComplexified_rank P).trans hr
  rw [Matrix.rank_eq_finrank_span_cols] at hc
  exact hc

private theorem double_row_vanishes (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) {u v : Cov} (q : coefficientDoubleKernel b B u v) (i : Fin 2) (w : Cov) :
    pencilStressReading b q.val.val w (![u,v] i) = 0 := by
  have hh := q.property
  change (pencilStressReading b q.val.val u,pencilStressReading b q.val.val v) = (0,0) at hh
  rw [pencilStressReading_apply,materialStress_symm]
  fin_cases i
  · exact congrArg (fun f : Module.Dual ℝ Cov => f w) (congrArg Prod.fst hh)
  · exact congrArg (fun f : Module.Dual ℝ Cov => f w) (congrArg Prod.snd hh)

/-- Send two real members into one complex ambient stress. Each restricted
kernel and each test matrix in the codomain uses the given held basis and
the given row coordinates. -/
def materialDoubleTable (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (u v : Cov) :
    (coefficientDoubleKernel b B u v × coefficientDoubleKernel b B u v) →ₗ[ℝ] Ambient n where
  toFun z := ordinaryComplexMatrix b (pencilStressReading b z.1.val.val) (pencilStressReading b z.2.val.val)
  map_add' z w := by
    funext i j
    apply Complex.ext <;> simp [ordinaryComplexMatrix]
  map_smul' c z := by
    funext i j
    apply Complex.ext <;> simp [ordinaryComplexMatrix,Complex.real_smul]

theorem materialDoubleTable_injective (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (u v : Cov) : Function.Injective (materialDoubleTable b B u v) := by
  intro z w eqn
  have forms {q r : B.ker} (he : ∀ i j, pencilStressReading b q.val (b i) (b j) =
      pencilStressReading b r.val (b i) (b j)) : q = r := by
    apply Subtype.ext
    apply pencilStressReading_injective b
    apply b.ext
    intro i
    exact b.ext (he i)
  apply Prod.ext
  · exact Subtype.ext (forms fun i j => congrArg Complex.re (congrFun (congrFun eqn i) j))
  · exact Subtype.ext (forms fun i j => congrArg Complex.im (congrFun (congrFun eqn i) j))

theorem materialDoubleTable_mem (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (u v : Cov) (rows : Fin h → Matrix (Fin n) (Fin n) ℝ)
    (ord : Fin m → Cov) (measured : ∀ i, IsMeasuredMaterialRow b B (rows i))
    (squares : ∀ i, IsMeasuredSquare b B (ord i))
    (z : coefficientDoubleKernel b B u v × coefficientDoubleKernel b B u v) :
    materialDoubleTable b B u v z ∈ directional (materialDirectionSpan b u v)
      (fun i => (rows i).map (algebraMap ℝ ℂ)) (fun i => realCoefficientSlice n (b.equivFun (ord i))) := by
  let f := pencilStressReading b z.1.val.val
  let g := pencilStressReading b z.2.val.val
  apply (directional_span_iff _ _ _ _).mpr
  refine ⟨ordinaryComplexMatrix_symm b f g (fun i j => materialStress_symm _ _ _)
    (fun i j => materialStress_symm _ _ _),?_,fun i => (measured i).pair_zero z.1.val z.2.val,?_⟩
  · intro j
    funext i
    change (ordinaryComplexMatrix b f g).mulVec (realCoefficientSlice n (b.equivFun (![u,v] j))) i = 0
    rw [material_mulVec_basis]
    apply Complex.ext
    · exact double_row_vanishes b B z.1 j (b i)
    · exact double_row_vanishes b B z.2 j (b i)
  · intro i
    let P : ComplexRectBlock n n := fun i j => ordinaryComplexMatrix b f g i j
    change value P (realCoefficientSlice n (b.equivFun (ord i))) = 0
    rw [value_real]
    exact (ordinaryComplexSquare_zero b f g (ord i)).mpr
      ⟨(squares i).vanishes z.1.val,(squares i).vanishes z.2.val⟩

/-- The dimension bound is undoubled. The two real copies in the
domain and the complex scalar extension on the right have the same
factor of two in their real dimensions. -/
theorem coefficientDoubleKernel_le_directional (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (u v : Cov)
    (rows : Fin h → Matrix (Fin n) (Fin n) ℝ) (ord : Fin m → Cov)
    (measured : ∀ i, IsMeasuredMaterialRow b B (rows i)) (squares : ∀ i, IsMeasuredSquare b B (ord i)) :
    finrank ℝ (coefficientDoubleKernel b B u v) ≤ finrank ℂ (directional (materialDirectionSpan b u v)
      (fun i => (rows i).map (algebraMap ℝ ℂ)) (fun i => realCoefficientSlice n (b.equivFun (ord i)))) := by
  let dir := directional (materialDirectionSpan b u v) (fun i => (rows i).map (algebraMap ℝ ℂ))
    (fun i => realCoefficientSlice n (b.equivFun (ord i)))
  let lift : (coefficientDoubleKernel b B u v × coefficientDoubleKernel b B u v) →ₗ[ℝ] dir :=
    (materialDoubleTable b B u v).codRestrict (dir.restrictScalars ℝ)
      (materialDoubleTable_mem b B u v rows ord measured squares)
  have inject : Function.Injective lift := fun z w h =>
    materialDoubleTable_injective b B u v (congrArg Subtype.val h)
  have bound := (LinearEquiv.ofInjective lift inject).finrank_eq.trans_le (Submodule.finrank_le _)
  change finrank ℝ (coefficientDoubleKernel b B u v × coefficientDoubleKernel b B u v) ≤ finrank ℝ dir at bound
  have dim : finrank ℝ dir = 2*finrank ℂ dir := by rw [finrank_real_of_complex] <;> ring
  letI : Module.Free ℝ ↥(coefficientDoubleKernel b B u v) :=
    Module.Free.of_divisionRing ℝ ↥(coefficientDoubleKernel b B u v)
  rw [Module.finrank_prod,dim] at bound
  change finrank ℝ (coefficientDoubleKernel b B u v) ≤ finrank ℂ dir
  omega

end DoubleKernel

section FormalRows

variable {n a h k : ℕ}

/-- The concrete endpoint representation agrees with the named Gram
rows: evaluate the original equality on one basis coefficient. -/
theorem installed_initial_eq_named {v : ℕ} (p : Matrix (Fin n) (Fin v) ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (C : Fin h → Ambient n)
    (actual : ∀ c, p*F c*p.transpose = ∑ i, c i • C i) :
    C = FundedRestricted.materialRows p F := by
  funext i
  change C i = FundedRestricted.push p (F (Pi.single i 1))
  rw [FundedRestricted.push_apply,actual]
  simp [Pi.single_apply,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']

/-- Transfer the actual transpose-kernel member into the coordinates
tested by the all-planes sparse election. -/
theorem restrictedRelation_gram {v : ℕ} (T : Matrix (Fin a) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin v) ℂ) (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (C : Fin h → Ambient n)
    (actual : ∀ c, P*F c*P.transpose = ∑ i, c i • C i)
    (sym : ∀ c, (F c).IsSymm) (c : Fin h → ℂ) (hc : c ∈ (Matrix.of (restrictedInitial T C)).transpose.mulVecLin.ker) :
    (T*P)*F c*(T*P).transpose = 0 := by
  rw [installed_initial_eq_named P F C actual] at hc
  exact (FundedRestricted.transpose_kernel_iff T P F sym c).mp hc

end FormalRows

section Funded

variable {n h m v : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
local notation "Cov" => StrongDual ℝ X


/-- A factual identification of the retained table. The row identities
specify the original held coordinate for each real matrix and each
ordinary square. The congruence uses the same formal coefficients in the
pre-elected real sample P. -/
structure InstalledDirectionRows (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (p : Matrix (Fin n) (Fin v) ℝ) (star : Fin v → Finset (Fin v))
    (h m : ℕ) where
  initial : Fin h → Matrix (Fin n) (Fin n) ℝ
  fresh : Fin m → Cov
  measured : ∀ i, IsMeasuredMaterialRow b B (initial i)
  squares : ∀ i, IsMeasuredSquare b B (fresh i)
  formal : (Fin h → ℂ) →ₗ[ℂ] Ambient v
  injective : Function.Injective formal
  symmetric : ∀ c, (formal c).IsSymm
  support : ∀ c i j, j ∉ star i → formal c i j = 0
  actual : ∀ c, (p.map (algebraMap ℝ ℂ))*formal c*(p.map (algebraMap ℝ ℂ)).transpose =
    ∑ i, c i • (initial i).map (algebraMap ℝ ℂ)

/-- This is exactly the chronological exceptional event left to exclude.
Every candidate graph uses the same ordered list of fresh ordinary rows
and the same projected special rows. -/
def InstalledDirectionRows.noMarkedStalls (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) {p : Matrix (Fin n) (Fin v) ℝ} {star : Fin v → Finset (Fin v)}
    (r : InstalledDirectionRows b B p star h m) : Prop :=
  ∀ (j : Fin (n-2) ↪ Fin n) (A : Matrix (Fin (n-2)) (Fin (n-(n-2))) ℂ),
    let T := materialGraphPlane (completeFirstPivot j).choose A
    let C := fun i => (r.initial i).map (algebraMap ℝ ℂ)
    let x := fun i => realCoefficientSlice n (b.equivFun (r.fresh i))
    ¬ ∃ marks : Fin (32*(Nat.sqrt n+1)) ↪o Fin m, ∀ i,
      actualStall ((Nat.sqrt n+1)/4) (restrictedInitial T C) T x (marks i)

/-- The installed double kernel is paid by 35 omissions, the genuine
funded closed star and the 32S prefix test. Formal rank 16 follows from
the elected support menu; no additional rank hypothesis on those
linear dependencies is needed. -/
theorem InstalledDirectionRows.double_bound (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (hn : absoluteEndpointThreshold ≤ n)
    {p : Matrix (Fin n) (Fin v) ℝ} {star : Fin v → Finset (Fin v)}
    (r : InstalledDirectionRows b B p star h m)
    (deg : ∀ i, (star i).card ≤ extendedDegree (oldDegree n)+1)
    (tested : realTwoComplexSixteen star p) (omitted : ℕ) (hdrop : omitted ≤ 35*(Nat.sqrt n+1))
    (inventory : (n-1).choose 2 ≤ h+m+omitted) (nostall : r.noMarkedStalls b B) :
    ∀ u w : Cov, LinearIndependent ℝ ![u,w] →
      finrank ℝ (coefficientDoubleKernel b B u w) ≤ 13603*ceilSqrt n := by
  intro u w hIndependent
  let C := fun i => (r.initial i).map (algebraMap ℝ ℂ)
  let x := fun i => realCoefficientSlice n (b.equivFun (r.fresh i))
  let S := Nat.sqrt n+1
  have large := absoluteEndpointThreshold_source hn
  have dimension : finrank ℂ (materialDirectionSpan b u w)+(n-2) = n := by
    rw [materialDirectionSpan_finrank b u w hIndependent]
    omega
  have slotsFit : slots (n-2) ≤ h+m+omitted+0 := by
    rw [(slots_one_two (n := n) (by omega)).2,Nat.add_zero]
    exact inventory
  have restricted := funded_direction_bound (extra := 0) (Cdegree := 400) (Comitted := 35)
    (S := S) (materialDirectionSpan b u w) dimension C x r.formal r.injective star deg slotsFit
    (installedMaterial_closed_star hn) hdrop (fun j A => by
      intro T c hc
      have gram := restrictedRelation_gram T (p.map (algebraMap ℝ ℂ)) r.formal C r.actual r.symmetric c hc
      exact ⟨r.symmetric c,(tested.2 (n-2) le_rfl T (materialGraphPlane_fullRank _ _) (r.formal c)
        (r.symmetric c) (r.support c) gram),r.support c⟩) nostall
  exact (coefficientDoubleKernel_le_directional b B u w r.initial r.fresh r.measured r.squares).trans
    ((by simpa only [Nat.zero_add] using restricted : finrank ℂ (directional (materialDirectionSpan b u w) C x)
       ≤ (35+16*400+32)*S).trans (installedMaterial_rounded_fee hn))

end Funded

section Named

variable {E H M N D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {p n : ℕ}

/-- Each named image is a sublist of the actual basic covectors. The
assertions on its rank stratum and all of its nonzero held complex forms
use the same original affine material tuple and the same deletion. -/
def MaterialNamedBasic (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (b : Basis (Fin n) ℝ E)
    (basic : Fin (n/20) ↪ N) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ) : Prop :=
  ∀ reg : RetainedBasicRegister,
    let sel := (retainedBasicPart n reg).trans basic
    (∀ (c : A.centers) (x : E), x ∈ (extChartAt I (c : M)).target →
      let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b sel (c : M) (t,x))
      P.rank = retainedBasicWidth n reg ∨ P.rank = retainedBasicWidth n reg-1) ∧
      ∀ (c : A.centers) d, t ∉ releasedBasicBad A coords f₀ b (live d) sel (c : M)

theorem ae_materialNamedBasic [Countable D] (hn : absoluteEndpointThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E) (basic : Fin (n/20) ↪ N)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N) (dis : ∀ d, Disjoint (range basic) (range (live d)))
    (inv : ∀ d, releasedOrdinaryInventory n (count d)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), MaterialNamedBasic A coords f₀ b basic count live t := by
  have dim : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  let sel := fun a => (retainedBasicPart n a).trans basic
  let P := fun (a : RetainedBasicRegister) (c : A.centers) => affineIndependentFirstMatrix A coords f₀ b (sel a) c.val
  let jet := fun (c : A.centers) d (z : (Fin p → ℝ) × E) i j => affineIndependentFirstMatrix A coords f₀ b (live d) c.val z j i
  let U := fun c : A.centers => (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c.val).target
  have large := absoluteEndpointThreshold_source hn
  have whole := ae_releasedComplexOrdinary (absoluteEndpointThreshold_released hn) A coords f₀ hf b count live inv
  have parts : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ a (c : A.centers), ∀ x ∈ (extChartAt I c.val).target,
      (Matrix.of (P a c (t,x))).rank = retainedBasicWidth n a ∨ (Matrix.of (P a c (t,x))).rank = retainedBasicWidth n a-1 :=
    ae_all_iff.mpr fun a => ae_affineSubregisterRanks A coords f₀ hf b dim (sel a)
      (by simpa using Fintype.card_le_of_injective (retainedBasicPart n a) (retainedBasicPart n a).injective)
  have restrictions : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ a c d x, (t,x) ∈ U c →
      let Q := Matrix.of (P a c (t,x))
      retainedBasicWidth n a-1 ≤ Q.rank → ∀ W : Ambient n, W ≠ 0 → W.IsSymm →
        (∀ i, complexCoordinateSquare W (jet c d (t,x) i) = 0) →
        9*Q.rank < 10*(basicStressRestriction (Q.map (algebraMap ℝ ℂ)) W).rank := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun c => ae_all_iff.mpr fun d => ?_
    have sub : range (sel a) ⊆ range basic := fun _ ⟨i,hi⟩ => ⟨retainedBasicPart n a i,hi⟩
    obtain ⟨smooth,ord,lifts⟩ := actualBasicOrdinaryJets_regular A coords f₀ hf b c.val (sel a) (live d)
      ((dis d).mono_left sub)
    apply ae_basicRestriction_of_fixed_lifts_ge (retainedBasicWidth n a-1) (P a c) (jet c d) (U c)
      (isOpen_univ.prod (isOpen_extChartAt_target (I := I) c.val)) smooth ord lifts
    · intro t ht low r hr
      have width := retainedBasicWidth_lower n a
      have fee := releasedOrdinary_codim (h := n) (absoluteEndpointThreshold_realSlice hn) (inv d) (by omega) t (by omega)
      have mono := symmetricRankCodimension_antitone (s := t) hr
      have split := basicRestrictionParameters_codimension ℝ (u := n-t) (show r ≤ t by omega)
      rw [Nat.add_sub_of_le ht] at split
      have cod : symmetricRankCodimension t r = (t-r+1).choose 2 := by
        simp only [symmetricRankCodimension,Nat.choose_two_right,Nat.add_sub_cancel]
        rw [Nat.mul_comm]
      rw [dim]
      omega
    · filter_upwards [whole] with t h
      intro x hx
      apply realRankReserve_of_complex
      intro Q nz sym vanish
      have hq := h c x hx.2 d Q nz sym vanish
      omega
  filter_upwards [parts,restrictions] with t hpart hrestrict
  intro a names
  refine ⟨fun c x hx => hpart a c x hx,?_⟩
  rintro c d ⟨x,hx,W,nz,sym,vanish,low⟩
  let Q := Matrix.of (P a c (t,x))
  have ht : retainedBasicWidth n a-1 ≤ Q.rank := by
    rcases hpart a c x hx with h|h <;> change _ ≤ (Matrix.of (P a c (t,x))).rank <;> omega
  have hi := hrestrict a c d x ⟨mem_univ _,hx⟩ ht W nz sym vanish
  change (basicStressRestriction (Q.map (algebraMap ℝ ℂ)) W).rank ≤ 9*Q.rank/10 at low
  change 9*Q.rank < 10*(basicStressRestriction (Q.map (algebraMap ℝ ℂ)) W).rank at hi
  omega

/-- The bilinear matrix on the named basic image is read directly at
the material point. The ordinary squares may be measured after the
cutoff inverse is applied, since every nominated surviving slot is
unassigned there. -/
theorem MaterialNamedBasic.measured_held {Site Color : Type*} [Fintype Site]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E) (basic : Fin (n/20) ↪ N)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : MaterialNamedBasic A coords f₀ b₀ basic count names t) (reg : RetainedBasicRegister) (x : M) (d : D)
    (L : MeasuringLayout Site Color N) (η : Site → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = fun i => affineGlobalField A f₀ (coords t) i y)
    (live : ∀ i, L.slot (names d i) = none) (b : Basis (Fin n) ℝ (StrongDual ℝ E))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (rows : ∀ i, IsMeasuredSquare b B (mvfderiv I (fun y => Φ y (names d i)) x))
    (q w : B.ker) (nz : q ≠ 0 ∨ w ≠ 0) :
    let u := fun i => mvfderiv I (affineGlobalField A f₀ (coords t) (basic (retainedBasicPart n reg i))) x
    let f := pencilStressReading b q.val
    let g := pencilStressReading b w.val
    let table := Matrix.of fun i j => (⟨f (u i) (u j),g (u i) (u j)⟩ : ℂ)
    9*finrank ℝ (Submodule.span ℝ (range u))/10 < table.rank := by
  obtain ⟨c,hc,_⟩ := A.covers x
  have nonzero (v : B.ker) (hv : v ≠ 0) : pencilStressReading b v.val ≠ 0 := by
    intro he
    exact hv (Subtype.ext ((pencilStressReading_injective b) (he.trans (map_zero _).symm)))
  apply releasedBasic_rank_at_source A coords f₀ hf b₀ (names d) ((retainedBasicPart n reg).trans basic)
    c x hc t ((good reg).2 c d) _ _ (fun _ _ => materialStress_symm _ _ _)
    (fun _ _ => materialStress_symm _ _ _) (nz.imp (nonzero q) (nonzero w))
  intro i
  have same : (fun y => Φ y (names d i)) = affineGlobalField A f₀ (coords t) (names d i) := by
    funext y
    exact L.solved_unassigned_row η _ (Φ y) ε y (solve y) (names d i) (live i)
  rw [← same]
  exact ⟨(rows i).vanishes q,(rows i).vanishes w⟩

end Named
section Prefix

variable {n a h r m p : ℕ} {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]

theorem material_prefix_fee {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    5*n+n/20+13603*(Nat.sqrt n+1) < (32*(Nat.sqrt n+1))*((Nat.sqrt n+1)/4) := by
  let S := Nat.sqrt n+1
  have hl := absoluteEndpointThreshold_source hn
  have hs : 30000 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
  have h₁ : 30000*S ≤ S*S := Nat.mul_le_mul_right S (by dsimp [S]; omega)
  have h₂ := Nat.mul_le_mul_left S (show S ≤ 4*(S/4)+3 by omega)
  have hsquare : n < S*S := by simpa only [S,pow_two] using Nat.lt_succ_sqrt' n
  change 5*n+n/20+13603*S < 32*S*(S/4)
  nlinarith only [h₁,h₂,hsquare,Nat.div_le_self n 20]

end Prefix

section RawPrefix

variable {E H M N Y W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Fintype W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {p n q : ℕ}

abbrev PhysicalDoubleMark (E Y : Type*) (n : ℕ) := GraphMark E Y (n-2) (n-(n-2))

/-- Only the scalar coefficients of the surviving special firsts are
provided. D's original slot decomposition generates all reserve and
ordinary inputs, and all graph pivots range over the quotient of the
actual source dimension. -/
structure PhysicalWeightRows (A : FiniteJetAtlas I M) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (slot : W ↪ Fin q) (label : W ↪ N) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W) where
  weights : (c : A.centers) → (d : Finset (Fin q)) → ((Fin (n-2) ⊕ Fin (n-(n-2))) ≃ Fin n) →
    PhysicalDoubleMark E Y n × Raw (Outside (freshLabels slot keep d label)) n →
      Fin (specials slot d).card → Outside (freshLabels slot keep d label) → ℝ
  smooth : ∀ c d e, ContDiff ℝ ∞ (weights c d e)

variable {A : FiniteJetAtlas I M} {slot : W ↪ Fin q} {label : W ↪ N} {keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W}
variable (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (b₀ : Basis (Fin n) ℝ E)
variable (w : PhysicalWeightRows A Y n slot label keep)

def PhysicalWeightRows.good (t : Fin p → ℝ) : Prop :=
  ∀ (c : A.centers) (d : Finset (Fin q)), d.card ≤ 35*(Nat.sqrt n+1) →
    ∀ (e : (Fin (n-2) ⊕ Fin (n-(n-2))) ≃ Fin n) (x : E) (y : Y) (G : ComplexRectBlock (n-2) (n-(n-2))),
    x ∈ (extChartAt I (c : M)).target →
    let base := ContinuousLinearMap.fst ℝ E (Y × ComplexRectBlock (n-2) (n-(n-2)))
    let graph := fun z : PhysicalDoubleMark E Y n => z.2.2
    let raw := affineMaterialReadings A coords f₀ b₀ c
    let names := splitNames (freshLabels slot keep d label)
    let u := markedInputs raw base names (t,(x,(y,G)))
    let bank := recipe e graph (w.weights c d e) (savedLabels slot keep d label) u
    stallCount (Nat.sqrt n+1) bank (ordinaryInputs raw base names (t,(x,(y,G)))) < 32*(Nat.sqrt n+1)

/-- The fixed endpoint threshold pays the joint high-rank projection on
the true graph marking. The original affine reader, polynomial recipe,
chronological excess implication and post-deletion reserve are all taken
from the funded sequence; the only new numerical step is the explicit
tail fee on this particular dimension. -/
theorem PhysicalWeightRows.ae_good (hn : absoluteEndpointThreshold ≤ n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (hY : finrank ℝ Y ≤ n/20+13603*(Nat.sqrt n+1)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), w.good coords f₀ b₀ t := by
  let S := Nat.sqrt n+1
  let base := ContinuousLinearMap.fst ℝ E (Y × ComplexRectBlock (n-2) (n-(n-2)))
  let graph := fun z : PhysicalDoubleMark E Y n => z.2.2
  have hg : ContDiff ℝ ∞ graph := contDiff_snd.comp contDiff_snd
  have large := absoluteEndpointThreshold_source hn
  have cost := graph_mark_bill (Y := Y) b₀ (a := n-2) (d := n-(n-2)) (by omega) (by omega) 13603 hY
  have reserveAE := ae_physical_reserve 35 slot keep label A coords f₀ hf b₀ (by omega)
  apply ae_all_iff.mpr
  intro c
  apply ae_all_iff.mpr
  intro d
  by_cases hd : d.card ≤ 35*S
  · have hall : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        ∀ e : (Fin (n-2) ⊕ Fin (n-(n-2))) ≃ Fin n, ∀ z : PhysicalDoubleMark E Y n,
          base z ∈ (extChartAt I (c : M)).target →
          let raw := affineMaterialReadings A coords f₀ b₀ c
          let names := splitNames (freshLabels slot keep d label)
          let u := markedInputs raw base names (t,z)
          stallCount S (recipe e graph (w.weights c d e) (savedLabels slot keep d label) u)
            (ordinaryInputs raw base names (t,z)) < 32*S := by
      apply ae_all_iff.mpr
      intro e
      let raw := affineMaterialReadings A coords f₀ b₀ c
      let names := splitNames (freshLabels slot keep d label)
      let saved := savedLabels slot keep d label
      let input := markedInputs raw base names
      let jet := ordinaryInputs raw base names
      let recp := recipe e graph (w.weights c d e) saved
      let U := (evaluate (p := p) base) ⁻¹' ((univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I (c : M)).target)
      obtain ⟨op,hj,hi,lift⟩ := affine_readers A coords f₀ hf b₀ (c : M) base names
      have smooth := contDiff_recipe e graph hg (w.weights c d e) (w.smooth c d e) saved
      have chain : ContDiffOn ℝ ∞ (recp ∘ input) U := smooth.comp_contDiffOn hi
      have frozen (z) (hz : z ∈ U) (v) : ∃ s : Fin p → ℝ,
          fderiv ℝ jet z (s,0) = v ∧ fderiv ℝ (recp ∘ input) z (s,0) = 0 := by
        obtain ⟨s,hit,zero⟩ := lift z hz v
        have di := (hi.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
        have dr := (smooth.differentiable (by simp) (input z)).hasFDerivAt
        refine ⟨s,hit,?_⟩
        rw [show fderiv ℝ (recp ∘ input) z = _ from (dr.comp z di.hasFDerivAt).fderiv]
        change fderiv ℝ recp (input z) (fderiv ℝ input z (s,0)) = 0
        rw [zero,map_zero]
      have clean := highRankPatterns_projection_null (@Prod.fst _ _) (@Prod.snd _ _)
        contDiff_fst contDiff_snd jet (recp ∘ input) U op hj chain frozen
        (quarterRoot_radical_budget S) (cost.trans_lt (material_prefix_fee hn))
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp clean,reserveAE] with t ht hr
      intro z hz
      have reserve : Reserve S (reserveFirst saved (input (t,z))) := hr c d hd (base z) hz
      by_contra excess
      exact ht ⟨(t,z),excess_is_pattern e graph (w.weights c d e) saved input jet U _ ⟨mem_univ _,hz⟩ reserve (le_of_not_gt excess),rfl⟩
    filter_upwards [hall] with t all
    exact fun _ e x y G hx => all e (x,(y,G)) hx
  · exact Filter.Eventually.of_forall fun _ hd' => (hd hd').elim

end RawPrefix

section Election

variable {O U A L B R J N E H M : Type*}
  [Fintype O] [Fintype U] [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {n v h d p q : ℕ}

/-- One joint numerical election and one scalar tuple for the four named
basic images, the old inertia batch, the released ordinary family, the
preselected reserve and every permitted sparse menu entry. -/
theorem elect_installedMaterialDirections {Deletion Sign Site : Type*} [Countable Deletion] [Countable Sign]
    (hn : absoluteEndpointThreshold ≤ n)
    (jointCells : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J) (o : Fin (selectedRegisterWidth n) ↪ U)
    (la : Fin (selectedRegisterWidth n) ↪ L) (ra : Fin (selectedRegisterWidth n) ↪ R)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (inputs : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R)) (hV : IsOpen V) (hne : V.Nonempty)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (sold : Sign → ℕ) (signNames : ∀ z, Fin (sold z) ↪ N) (active : Sign → Finset Site)
    (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n))
    (hc : ∀ z, Set.InjOn siteColor (↑(active z) : Set Site))
    (hi : ∀ z, verticalSlotCount n ≤ sold z + inertiaBatchSlots n + 13603*(n*ceilSqrt n))
    (hs : ∀ z a, a ∈ (active z).image name → a.card ≤ 2)
    {Ordinary : Type*} [Fintype Ordinary]
    (pos : Fin ((n-1).choose 2) ≃ FundedInventory.FullPositions n (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive Ordinary)
    (raw : Ordinary ↪ N) (hdis : Disjoint (range basic) (range raw))
    (erased : Deletion → Finset (Fin ((n-1).choose 2))) (he : ∀ z, (erased z).card ≤ 13603*n*(Nat.sqrt n+1))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hY : finrank ℝ Y ≤ n/20+13603*(Nat.sqrt n+1))
    (weights : JointNumberSpace O U A L B R → (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary) →
      PhysicalWeightRows atlas Y n (ordinarySlot pos) raw keep)
    (extra : JointNumberSpace O U A L B R → (Fin p → ℝ) → Prop)
    (hextra : ∀ w ∈ V, smallNumericalRegisters (J := J) (10000*(extendedDegree (oldDegree n)+1)) w →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), extra w t)
    (window : JointNumberSpace O U A L B R → Set (FiniteJetParameters atlas N))
    (opened : ∀ w ∈ V, IsOpen (window w)) (feasible : ∀ w ∈ V, (window w).Nonempty) :
    let atoms := fun z => releasedOrdinaryAtoms pos (erased z)
    let count := fun z => (atoms z).card
    let live := fun z => releasedAtomNames raw (atoms z)
    ∃ keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary, ∃ w ∈ V, smallNumericalRegisters (J := J) (10000*(extendedDegree (oldDegree n)+1)) w ∧
      ∃ t, coords t ∈ window w ∧ extra w t ∧ EndpointSparseMaterial atlas coords f₀ b inputs ord (extendedDegree (oldDegree n)) w t ∧
        EndpointIsolateReserve pos raw keep atlas coords f₀ b t ∧
        ReleasedBasicMaterial atlas coords f₀ b basic count live t ∧
        MaterialNamedBasic atlas coords f₀ b basic count live t ∧ (weights w keep).good coords f₀ b t ∧
        MaterialRankInertia I (affineGlobalField atlas f₀ (coords t)) joint basic color sold signNames active name := by
  intro atoms count live
  have degree : extendedDegree (oldDegree n) ≤ 846*(Nat.sqrt n+1) := by
    have hstar := installedMaterial_closed_star hn
    omega
  have named := ae_materialNamedBasic hn atlas coords f₀ hf b basic count live
    (fun z => disjoint_releasedAtomNames basic raw (atoms z) hdis)
    (releasedOrdinaryAtoms_inventory rfl pos erased he)
  obtain ⟨keep,w,hw,hreg,t,ht,⟨hex,hname,patterns⟩,sparse,reserve,whole,sign⟩ :=
    elect_absoluteEndpoint_material hn jointCells idx ord o la ra degree
      atlas coords num f₀ hf b inputs V hV hne joint basic color sold signNames active name siteColor hc hi hs
      pos raw hdis erased he (fun w t => extra w t ∧ MaterialNamedBasic atlas coords f₀ b basic count live t ∧
        ∀ k, (weights w k).good coords f₀ b t)
      (fun w hw hr => (hextra w hw hr).and (named.and (ae_all_iff.mpr fun k => (weights w k).ae_good coords f₀ b hn hf hY))) window opened feasible
  exact ⟨keep,w,hw,hreg,t,ht,hex,sparse,reserve,whole,hname,patterns keep,sign⟩

end Election

section Sample

variable {n v h : ℕ}

/-- Congruence by the elected material samples acts linearly on formal
combinations, so only the finitely many original row equalities must be
supplied when installing a concrete funded program. -/
abbrev sampledStress (p : Matrix (Fin n) (Fin v) ℂ) : Ambient v →ₗ[ℂ] Ambient n :=
  FundedRestricted.push p

theorem installedDirection_actual_of_rows (p : Matrix (Fin n) (Fin v) ℝ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Ambient v) (A : Fin h → Matrix (Fin n) (Fin n) ℝ)
    (same : ∀ i, sampledStress (p.map (algebraMap ℝ ℂ)) (F (Pi.single i 1)) = (A i).map (algebraMap ℝ ℂ)) :
    ∀ c, (p.map (algebraMap ℝ ℂ))*F c*(p.map (algebraMap ℝ ℂ)).transpose =
      ∑ i, c i • (A i).map (algebraMap ℝ ℂ) := by
  intro c
  let read := (sampledStress (p.map (algebraMap ℝ ℂ))).comp F
  have onBasis (i : Fin h) : read (Pi.single i 1) = (A i).map (algebraMap ℝ ℂ) := same i
  have expansion : (∑ i, c i • Pi.single i (1 : ℂ)) = c := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← FundedRestricted.push_apply]
  change read c = _
  calc
    _ = read (∑ i, c i • Pi.single i (1 : ℂ)) := by rw [expansion]
    _ = _ := by simp only [map_sum,map_smul,onBasis]

/-- Real formal faithfulness on the finite row family implies complex
faithfulness of that very combination, by reading both coefficient
parts entry by entry. -/
theorem complex_funded_faithful (A : Fin h → Matrix (Fin v) (Fin v) ℝ)
    (faith : Function.Injective (fundedFormalCombination A)) :
    Function.Injective (fundedFormalCombination (fun i => (A i).map (algebraMap ℝ ℂ))) := by
  have independent : LinearIndependent ℝ A := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro x y hxy
    apply faith
    change (∑ i, x i • A i) = ∑ i, y i • A i
    simpa only [Fintype.linearCombination_apply] using hxy
  have complex := FundedRestricted.complexify_independent A independent
  intro x y equal
  apply linearIndependent_iff_injective_fintypeLinearCombination.mp complex
  change (∑ i, x i • (A i).map (algebraMap ℝ ℂ)) = ∑ i, y i • (A i).map (algebraMap ℝ ℂ) at equal
  simpa only [Fintype.linearCombination_apply] using equal

/-- Build the actual material table from the original real formal rows
and their elected samples. Congruence, symmetry, support and injectivity
on arbitrary complex combinations all follow from the finite rows. -/
def InstalledDirectionRows.of_funded_formals {m : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (p : Matrix (Fin n) (Fin v) ℝ) (star : Fin v → Finset (Fin v))
    (formalRows : Fin h → Matrix (Fin v) (Fin v) ℝ) (fresh : Fin m → StrongDual ℝ X)
    (faith : Function.Injective (fundedFormalCombination formalRows)) (sym : ∀ i, (formalRows i).IsSymm)
    (hsupp : ∀ a i j, j ∉ star i → formalRows a i j = 0)
    (measure : ∀ i, IsMeasuredMaterialRow b B (p*formalRows i*p.transpose))
    (ordinary : ∀ i, IsMeasuredSquare b B (fresh i)) : InstalledDirectionRows b B p star h m where
  initial := fun i => p*formalRows i*p.transpose
  fresh := fresh
  measured := measure
  squares := ordinary
  formal := fundedFormalCombination (fun i => (formalRows i).map (algebraMap ℝ ℂ))
  injective := complex_funded_faithful formalRows faith
  symmetric := by
    intro c
    ext i j
    change (∑ a, c a • (formalRows a).map (algebraMap ℝ ℂ)) j i =
      (∑ a, c a • (formalRows a).map (algebraMap ℝ ℂ)) i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [(sym a).apply i j]
  support := by
    intro c i j hout
    change (∑ a, c a • (formalRows a).map (algebraMap ℝ ℂ)) i j = 0
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
    exact Finset.sum_eq_zero fun a _ => by rw [hsupp a i j hout,map_zero,mul_zero]
  actual := by
    apply installedDirection_actual_of_rows
    intro i
    have single : fundedFormalCombination (fun a => (formalRows a).map (algebraMap ℝ ℂ)) (Pi.single i 1) =
        (formalRows i).map (algebraMap ℝ ℂ) := by
      simp [fundedFormalCombination,Pi.single_apply,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
    rw [single,FundedRestricted.push_apply]
    simp only [Matrix.map_mul] <;> rfl

end Sample

section AtMark

variable {O U A₁ Lf B₁ Rt J N E H M : Type*}
  [Fintype O] [Fintype U] [Fintype A₁] [Fintype Lf] [Fintype B₁] [Fintype Rt] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n v h m p : ℕ}

/-- Install the measured table at the same manifold point where the
all-planes sparse election is read. Both the initial relation estimate
and the final held-kernel estimate use this one mark and chart. -/
theorem installedDirection_bound_at (hn : absoluteEndpointThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b₀ : Basis (Fin n) ℝ E) (inputs : RegisteredInputs Lf Rt U J ↪ N)
    (ord : Fin v ≃ RegisteredNames O A₁ B₁ J) (w : JointNumberSpace O U A₁ Lf B₁ Rt) (t : Fin p → ℝ)
    (sparse : EndpointSparseMaterial A coords f₀ b₀ inputs ord (extendedDegree (oldDegree n)) w t)
    (x : M) (c : A.centers) (hc : x ∈ (extChartAt I (c : M)).source)
    (graph : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)))
    (b : Basis (Fin n) ℝ (StrongDual ℝ E))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) :
    let y := extChartAt I (c : M) x
    let α := affineRestrictedElementaryReadings A f₀ b₀ inputs (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,y)
    let pmat := realSparseMaterialColumns ord w α
    ∀ r : InstalledDirectionRows (X := E) b B pmat graph.val h m, ∀ omitted : ℕ, omitted ≤ 35*(Nat.sqrt n+1) →
      (n-1).choose 2 ≤ h+m+omitted → r.noMarkedStalls b B →
      ∀ u z, LinearIndependent ℝ ![u,z] → finrank ℝ (coefficientDoubleKernel (X := E) b B u z) ≤ 13603*ceilSqrt n := by
  intro y α pmat r omitted drop inventory nostall
  have test := sparse c y ((extChartAt I (c : M)).map_source hc) graph
  exact r.double_bound b B hn graph.property.1 test omitted drop inventory nostall

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Fintype W]
  {A : FiniteJetAtlas I M} {slot : W ↪ Fin ((n-1).choose 2)} {label : W ↪ N}
  {keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W}
variable (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (b₀ : Basis (Fin n) ℝ E)
variable (w : PhysicalWeightRows A Y n slot label keep)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable (b : Basis (Fin n) ℝ (StrongDual ℝ X))
variable (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))

/-- The remaining installation identity compares ambient matrices and raw
ordinary covectors before any quotient is taken. All three slot lists are
the enumerations of actual original full-table positions. The reserve
entries in the initial block are fixed by the original names. -/
def PhysicalWeightRows.readsInstalled {pmat : Matrix (Fin n) (Fin v) ℝ} {star : Fin v → Finset (Fin v)}
    (d : Finset (Fin ((n-1).choose 2)))
    (r : InstalledDirectionRows b B pmat star ((specials slot d).card+(isolates slot keep d).card)
      (remaining slot keep d).card) (t : Fin p → ℝ) (c : A.centers) (x : E) : Prop :=
  ∀ (j : Fin (n-2) ↪ Fin n) (G : Matrix (Fin (n-2)) (Fin (n-(n-2))) ℂ), ∃ y : Y,
    let base := ContinuousLinearMap.fst ℝ E (Y × ComplexRectBlock (n-2) (n-(n-2)))
    let raw := affineMaterialReadings A coords f₀ b₀ c
    let names := splitNames (freshLabels slot keep d label)
    let z := (t,(x,(y,G)))
    let u := markedInputs raw base names z
    let e := (completeFirstPivot j).choose
    (fun i => (r.initial i).map (algebraMap ℝ ℂ)) =
      withReserve (fun i => ordinaryRow (realCoefficientSlice n (specialFirst (w.weights c d e) u i)))
        (reserveFirst (savedLabels slot keep d label) u) ∧
      (fun i => b.equivFun (r.fresh i)) = ordinaryInputs raw base names z

private theorem no_actual_of_count_lt {n a h m k count : ℕ}
    (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ) (v : Fin m → Fin n → ℂ)
    (small : largePrefixStalls k (Matrix.of B).mulVecLin.ker (List.ofFn fun i => reading T (v i)) < count) :
    ¬ ∃ u : Fin count ↪o Fin m, ∀ i, actualStall k B T v (u i) := by
  rintro ⟨u,hu⟩
  let marked := charged k (Matrix.of B).mulVecLin.ker (fun i => reading T (v i))
  let inject : Fin count ↪ ↥marked :=
    ⟨fun i => ⟨u i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(charged_iff_actual k B T v (u i)).mpr (hu i)⟩⟩,
      fun i j h => u.injective (congrArg Subtype.val h)⟩
  have bound := Fintype.card_le_of_injective inject inject.injective
  rw [count_charged] at small
  have lower : count ≤ marked.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using bound
  exact (Nat.not_le_of_gt small) lower

/-- The genuine recipe and the measured table agree entrywise on this
mark. Its counted chronological bound therefore precludes any growing
list of marked stalls of the forbidden length in the installed system. -/
theorem PhysicalWeightRows.installed_no_stalls {pmat : Matrix (Fin n) (Fin v) ℝ} {star : Fin v → Finset (Fin v)}
    (d : Finset (Fin ((n-1).choose 2))) (hd : d.card ≤ 35*(Nat.sqrt n+1))
    (r : InstalledDirectionRows b B pmat star ((specials slot d).card+(isolates slot keep d).card)
      (remaining slot keep d).card) (t : Fin p → ℝ) (c : A.centers) (x : E) (hx : x ∈ (extChartAt I (c : M)).target)
    (good : w.good coords f₀ b₀ t) (reads : w.readsInstalled coords f₀ b₀ b B d r t c x) :
    r.noMarkedStalls b B := by
  intro j G T C v
  let e := (completeFirstPivot j).choose
  let base := ContinuousLinearMap.fst ℝ E (Y × ComplexRectBlock (n-2) (n-(n-2)))
  let graph := fun z : PhysicalDoubleMark E Y n => z.2.2
  let names := splitNames (freshLabels slot keep d label)
  let raw := affineMaterialReadings A coords f₀ b₀ c
  obtain ⟨y,init,ord⟩ := reads j G
  let z := (t,(x,(y,G)))
  let u := markedInputs raw base names z
  let saved := savedLabels slot keep d label
  let bank := recipe e graph (w.weights c d e) saved u
  have table : bank.1 = restrictedInitial T C := by
    rw [show C = withReserve (fun i => ordinaryRow (realCoefficientSlice n (specialFirst (w.weights c d e) u i)))
      (reserveFirst saved u) from init]
    exact recipe_eq_restricted e graph (w.weights c d e) saved u
  apply no_actual_of_count_lt
  have small := good c d hd e x y G hx
  change largePrefixStalls _ (Matrix.of bank.1).mulVecLin.ker
    (List.ofFn fun i => reading T (realCoefficientSlice n (ordinaryInputs raw base names z i))) < _ at small
  rw [table,← ord] at small
  exact small

end AtMark
section Signed

variable {E H M N D S F Y : Type*} {p n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The elected scalar tuple yields both signed group families on the real
installed pencil together with the restriction on each of the four named
basic images. The chronological
exclusion comes from the elected chart parameter after identification of
the named rows with the same finite matrices that are physically measured. -/
theorem installedMaterial_signedGroups {Sign Site Meas Color G : Type*} [Countable Sign] [Fintype Meas] [Fintype G]
    (hn : absoluteEndpointThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (sold : Sign → ℕ) (signNames : ∀ z, Fin (sold z) ↪ N) (active : Sign → Finset Site)
    (siteNames : Site → Finset (Fin (2*(n/2))))
    (good : ReleasedBasicMaterial A coords f₀ b₀ basic count names t)
    (named : MaterialNamedBasic A coords f₀ b₀ basic count names t)
    (sign : MaterialRankInertia I (affineGlobalField A f₀ (coords t)) joint basic color sold signNames active siteNames)
    (x : M) (d : D) (z : Sign) (ref : M → EuclideanSpace ℝ (Fin (2*n-1)))
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref x))
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (C : S →L[ℝ] F)
    (b : Basis (Fin n) ℝ (StrongDual ℝ E))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] (normalSpace (I := I) ref x))
    (a : InstalledPencilRows (X := E) j C b B R) (hC : Function.Surjective C) (w : C.ker) (hw : w ≠ 0)
    (L : MeasuringLayout Meas Color N) (η : Meas → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = fun i => affineGlobalField A f₀ (coords t) i y)
    (live : ∀ i, L.slot (names d i) = none)
    (rows : ∀ i, IsMeasuredSquare b B (mvfderiv I (fun y => Φ y (names d i)) x))
    (signedRows : ∀ i, IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (signNames z i)) x))
    (single : ∀ i, ({i} : Finset _) ∉ (active z).image siteNames →
      IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (joint i)) x))
    (pair : ∀ i k, i ≠ k → color i = color k → ({i,k} : Finset _) ∉ (active z).image siteNames →
      IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (joint i)) x +
        mvfderiv I (affineGlobalField A f₀ (coords t) (joint k)) x))
    {O U A₁ Lf B₁ Rt J : Type*} [Fintype O] [Fintype U] [Fintype A₁] [Fintype Lf]
    [Fintype B₁] [Fintype Rt] [Fintype J] {v : ℕ}
    (inputs : RegisteredInputs Lf Rt U J ↪ N) (ord : Fin v ≃ RegisteredNames O A₁ B₁ J)
    (reg : JointNumberSpace O U A₁ Lf B₁ Rt)
    (sparse : EndpointSparseMaterial A coords f₀ b₀ inputs ord (extendedDegree (oldDegree n)) reg t)
    {Y₁ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [FiniteDimensional ℝ Y₁]
    {Ord : Type*} [Fintype Ord] {positive : 0 < n}
    (pos : Fin ((n-1).choose 2) ≃ FullPositions n positive Ord) (raw : Ord ↪ N)
    (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ord)
    (weights : PhysicalWeightRows A Y₁ n (ordinarySlot pos) raw keep)
    (outside : weights.good coords f₀ b₀ t)
    (omitted : Finset (Fin ((n-1).choose 2))) (drop : omitted.card ≤ 35*(Nat.sqrt n+1))
    (chart : A.centers) (atx : x ∈ (extChartAt I (chart : M)).source)
    (graph : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)))
    (entries : a.heldTensorEntries) (β : G → StrongDual ℝ E) (mask : G → ℝ) :
    let y := extChartAt I (chart : M) x
    let α := affineRestrictedElementaryReadings A f₀ b₀ inputs (Equiv.refl (Fin n)).toEmbedding (chart : M) (coords t,y)
    let slot := ordinarySlot pos
    ∀ r : InstalledDirectionRows b B (realSparseMaterialColumns ord reg α) graph.val
      ((specials slot omitted).card+(isolates slot keep omitted).card) (remaining slot keep omitted).card,
      weights.readsInstalled coords f₀ b₀ b B omitted r t chart y →
      (InstalledSignedGroupFamily a hC w 1 β mask ∧ InstalledSignedGroupFamily a hC w (-1) β mask) ∧
      ∀ (part : RetainedBasicRegister) (q v' : B.ker), q ≠ 0 ∨ v' ≠ 0 →
        let u := fun i => mvfderiv I (affineGlobalField A f₀ (coords t) (basic (retainedBasicPart n part i))) x
        let f := pencilStressReading b q.val
        let g := pencilStressReading b v'.val
        let table := Matrix.of fun i j => (⟨f (u i) (u j),g (u i) (u j)⟩ : ℂ)
        9*finrank ℝ (Submodule.span ℝ (range u))/10 < table.rank := by
  intro y α slot r readRows
  have nostall := weights.installed_no_stalls coords f₀ b₀ b B omitted drop r t chart y
    ((extChartAt I (chart : M)).map_source atx) outside readRows
  have inventory := (exact_inventory slot keep omitted).symm.le
  have two := installedDirection_bound_at hn A coords f₀ b₀ inputs ord reg t sparse x chart atx
    graph b B r omitted.card drop inventory nostall
  refine ⟨absoluteEndpoint_signedGroups hn A coords f₀ hf b₀ joint basic color
    count names t sold signNames active siteNames good sign x d z ref href j C b B R a hC w hw
    L η Φ ε solve live rows signedRows single pair two entries β mask,?_⟩
  exact fun part q v' nz => named.measured_held A coords f₀ hf b₀ basic count names t
    part x d L η Φ ε solve live b B rows q v' nz

end Signed

end CriticalEmbedding.Endpoint
