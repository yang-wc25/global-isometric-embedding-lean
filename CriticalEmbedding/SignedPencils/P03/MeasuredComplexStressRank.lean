import CriticalEmbedding.SignedPencils.P03.PhysicalMarkedStressCharts
import CriticalEmbedding.Coefficients.AbsoluteComplexRank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Whole-rank transfer on the actual measured stress

Cast the real matrix of a real bilinear form into the complex matrices
tested by the ordinary-row election. The full complex matrix rank is
the real rank of the original bilinear map. The nonzero witness and
all its square equations come from the measured held coefficient
vector at the same point of the same scalar family.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter MeasureTheory Manifold GlobalEmbedding.Paper
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Endpoint
open CriticalEmbedding.Incidence SignedPencilScratch
open scoped BigOperators ContDiff

section RealComplex

variable {ι κ : Type*}

/-- Coordinatewise scalar inclusion on column vectors, considered as a
real-linear map into the restricted complex space. -/
def realColumnComplexification (ι : Type*) : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) where
  toFun v i := (v i : ℂ)
  map_add' v w := funext fun i => Complex.ofReal_add (v i) (w i)
  map_smul' r v := by
    funext i
    change ((r*v i : ℝ) : ℂ) = r • (v i : ℂ)
    rw [Complex.ofReal_mul,Algebra.smul_def] <;> rfl

/-- The independence of real vectors survives complexification. A
complex relation splits into two relations among the original vectors. -/
theorem complexification_independent_real_columns [Fintype κ] (v : κ → ι → ℝ)
    (hv : LinearIndependent ℝ v) : LinearIndependent ℂ (fun k => realColumnComplexification ι (v k)) := by
  classical
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  intro a b hab
  let F := Fintype.linearCombination ℝ v
  have hi : Function.Injective F := hv.fintypeLinearCombination_injective
  have hre (c : κ → ℂ) (i : ι) :
      (Fintype.linearCombination ℂ (fun k => realColumnComplexification ι (v k)) c i).re =
        F (fun k => (c k).re) i := by
    simp [F,Fintype.linearCombination_apply,Finset.sum_apply,realColumnComplexification,Complex.mul_re,smul_eq_mul]
  have him (c : κ → ℂ) (i : ι) :
      (Fintype.linearCombination ℂ (fun k => realColumnComplexification ι (v k)) c i).im =
        F (fun k => (c k).im) i := by
    simp [F,Fintype.linearCombination_apply,Finset.sum_apply,realColumnComplexification,Complex.mul_im,smul_eq_mul]
  have hr : (fun k => (a k).re)=(fun k => (b k).re) := hi (funext fun i =>
    (hre a i).symm.trans ((congrArg Complex.re (congrFun hab i)).trans (hre b i)))
  have hh : (fun k => (a k).im)=(fun k => (b k).im) := hi (funext fun i =>
    (him a i).symm.trans ((congrArg Complex.im (congrFun hab i)).trans (him b i)))
  exact funext fun k => Complex.ext (congrFun hr k) (congrFun hh k)

/-- Cast a matrix entry by entry. Its whole column rank is unchanged
without any selection of complex rows. -/
theorem real_matrix_complexification_rank [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : (A.map Complex.ofReal).rank=A.rank := by
  classical
  let f := realColumnComplexification ι
  let v := A.col
  obtain ⟨g,hg,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range v)
  let U := span ℂ (range (fun j => f (g j)))
  let W := span ℂ (range (fun j => f (v j)))
  have hgW (i) : f (g i) ∈ W := by
    obtain ⟨j,hj⟩ := hg i
    exact subset_span ⟨j,congrArg f hj⟩
  have hU : U≤W := span_le.mpr (fun _ ⟨i,hi⟩ => hi ▸ hgW i)
  have hreal : span ℝ (range g) ≤ (U.restrictScalars ℝ).comap f := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨i,rfl⟩
  have hW : W≤U := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply hreal
    rw [hs]
    exact subset_span ⟨j,rfl⟩
  have hc : (A.map Complex.ofReal).col = fun j => f (v j) := rfl
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,hc]
  change finrank ℂ W=finrank ℝ (span ℝ (range v))
  rw [le_antisymm hW hU]
  change finrank ℂ (span ℂ (range fun j => realColumnComplexification ι (g j)))=_
  rw [finrank_span_eq_card (complexification_independent_real_columns g hi),Fintype.card_fin]

end RealComplex

section BilinearMatrix

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ}

/-- The transpose arises only from the order of basis versus dual-basis
coordinates. Its rank equals the dimension of the image of the original
curried bilinear map. -/
theorem real_bilinear_matrix_rank (b : Basis (Fin n) ℝ X) (Q : LinearMap.BilinForm ℝ X) :
    (LinearMap.BilinForm.toMatrix b Q).rank=finrank ℝ Q.range := by
  have hm : (LinearMap.BilinForm.toMatrix b Q).transpose=LinearMap.toMatrix b b.dualBasis Q := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr]
  rw [← Matrix.rank_transpose (LinearMap.BilinForm.toMatrix b Q),hm,
    Matrix.rank_eq_finrank_range_toLin _ b.dualBasis b,Matrix.toLin_toMatrix]

/-- The real matrix entries of a measured stress are the unordered-pair
coordinates, in precisely the basis in which the row table was recorded. -/
theorem measured_bilinear_toMatrix (b : Basis (Fin n) ℝ X) (q : PencilStressCoordinates n) :
    LinearMap.BilinForm.toMatrix b (pencilStressReading b q)=Matrix.of (materialStressEntries n q) := by
  classical
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,pencilStressReading_apply]
  change coordinateStress n (materialStressEntries n q) (b.equivFun (b i)) (b.equivFun (b j))=_
  have hcoord (k : Fin n) : b.equivFun (b k)=Pi.single k 1 := by
    funext a
    change b.repr (b k) a=_
    simp [Pi.single_apply,Finsupp.single_apply,eq_comm]
  rw [hcoord,hcoord]
  change (∑ a, ∑ c, materialStressEntries n q a c * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) a * Pi.single (M := fun _ => ℝ) j (1 : ℝ) c)) =
    materialStressEntries n q i j
  simp [Pi.single_apply]

def measuredComplexMatrix (b : Basis (Fin n) ℝ X) (q : PencilStressCoordinates n) :
    Matrix (Fin n) (Fin n) ℂ :=
  (LinearMap.BilinForm.toMatrix b (pencilStressReading b q)).map Complex.ofReal

theorem measuredComplexMatrix_rank (b : Basis (Fin n) ℝ X) (q : PencilStressCoordinates n) :
    (measuredComplexMatrix b q).rank=finrank ℝ (pencilStressReading b q).range :=
  (real_matrix_complexification_rank _).trans (real_bilinear_matrix_rank b _)

theorem measuredComplexMatrix_ne_zero (b : Basis (Fin n) ℝ X) {q : PencilStressCoordinates n}
    (hq : q ≠ 0) : measuredComplexMatrix b q ≠ 0 := by
  intro hz
  apply hq
  apply pencilStressReading_injective b
  apply (LinearMap.BilinForm.toMatrix b).injective
  rw [map_zero,map_zero]
  ext i j
  have hc := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => (A i j).re) hz
  exact hc

theorem measuredComplexMatrix_symm (b : Basis (Fin n) ℝ X) (q : PencilStressCoordinates n) :
    (measuredComplexMatrix b q).IsSymm := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply,measuredComplexMatrix,Matrix.map_apply,LinearMap.BilinForm.toMatrix_apply]
  exact congrArg Complex.ofReal (materialStress_symm q _ _)

/-- Test the exact C04 scalar square of this same complex matrix in a
real direction. Its vanishing is equivalent to the measured real square
vanishing, even when off-diagonal entries contribute. -/
theorem measuredComplexMatrix_square (b : Basis (Fin n) ℝ X) (q : PencilStressCoordinates n)
    (x : Fin n → ℝ) :
    complexCoordinateSquare (measuredComplexMatrix b q) x=
      (pencilStressReading b q (b.equivFun.symm x) (b.equivFun.symm x) : ℝ) := by
  rw [measuredComplexMatrix,measured_bilinear_toMatrix,pencilStressReading_apply,LinearEquiv.apply_symm_apply]
  change (∑ i, ∑ j, (materialStressEntries n q i j : ℂ) * (x i : ℂ) * (x j : ℂ)) =
    ((∑ i, ∑ j, materialStressEntries n q i j * (x i * x j) : ℝ) : ℂ)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc]

end BilinearMatrix

section HeldRank

variable {X Y J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {n : ℕ}

private local instance mcsrHeldSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Apply the ordinary complex-matrix test to each nonzero *real* held
stress. The actual measured square rows give every zero in that test. -/
theorem measured_held_rank_of_complex_ordinary
    (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (first : J → Fin n → ℝ)
    (hsquare : ∀ j, IsMeasuredSquare b B (b.equivFun.symm (first j)))
    (R : ℕ) (hcomplex : ∀ A : Matrix (Fin n) (Fin n) ℂ, A ≠ 0 → A.IsSymm →
      (∀ j, complexCoordinateSquare A (first j)=0) → R≤A.rank) :
    ∀ w : measuredHeldForms b B, w≠0 → R≤finrank ℝ (w : LinearMap.BilinForm ℝ X).range := by
  intro w hw
  obtain ⟨q,rfl⟩ := (measuredHeldEquiv b B).surjective w
  have hq : q.val ≠ 0 := by
    intro hz
    exact hw (by rw [show q=0 from Subtype.ext hz]; exact Subtype.ext (LinearMap.map_zero (pencilStressReading b)))
  have hr := hcomplex (measuredComplexMatrix b q.val) (measuredComplexMatrix_ne_zero b hq)
    (measuredComplexMatrix_symm b q.val) (fun j => by
      rw [measuredComplexMatrix_square]
      have hz : pencilStressReading b q.val (b.equivFun.symm (first j)) (b.equivFun.symm (first j))=0 :=
        (hsquare j).vanishes q
      rw [hz,Complex.ofReal_zero])
  rw [measuredComplexMatrix_rank] at hr
  exact hr

theorem measured_residual_rank_of_complex_ordinary
    (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : measuredHeldForms b B →ₗ[ℝ] Y) (first : J → Fin n → ℝ)
    (hsquare : ∀ j, IsMeasuredSquare b B (b.equivFun.symm (first j)))
    (R : ℕ) (hcomplex : ∀ A : Matrix (Fin n) (Fin n) ℂ, A ≠ 0 → A.IsSymm →
      (∀ j, complexCoordinateSquare A (first j)=0) → R≤A.rank) :
    ∀ w : C.ker, w≠0 → R≤finrank ℝ (kernelForm (measuredHeldForms b B) C w).range :=
  fun w hw => measured_held_rank_of_complex_ordinary b B first hsquare R hcomplex w.val
    (fun hz => hw (Subtype.ext hz))

/-- A slot of the installed table with its own nonzero weight supplies
its measured square, without an assumption on any other slot. -/
theorem measured_ordinary_square_of_slot
    (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (first : J → Fin n → ℝ) (slot : J → Fin (verticalSlotCount n)) (weight : J → ℝ)
    (hw : ∀ j, weight j≠0)
    (hb : ∀ j q, B q (slot j)=weight j*dotProduct (materialSquareRow (first j)) q) :
    ∀ j, IsMeasuredSquare b B (b.equivFun.symm (first j)) := by
  intro j
  apply isMeasuredSquare_of_materialRow b B _ (slot j) (weight j) (hw j)
  simpa only [LinearEquiv.apply_symm_apply] using hb j

/-- The public coupled rank theorem allows arbitrary nonzero complex
weights. The actual real residual only uses ordinary squares in the
specified retained slots, with their original nonzero real weights. -/
theorem measured_residual_rank_of_weighted_ordinary
    (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : measuredHeldForms b B →ₗ[ℝ] Y) (first : J → Fin n → ℝ)
    (slot : J → Fin (verticalSlotCount n)) (weight : J → ℝ) (hw : ∀ j, weight j≠0)
    (hb : ∀ j q, B q (slot j)=weight j*dotProduct (materialSquareRow (first j)) q)
    (R : ℕ) (hcomplex : ∀ A : Matrix (Fin n) (Fin n) ℂ, A ≠ 0 → A.IsSymm →
      ∀ a : J → ℂ, (∀ j, a j≠0) → (∀ j, a j*complexCoordinateSquare A (first j)=0) → R≤A.rank) :
    ∀ w : C.ker, w≠0 → R≤finrank ℝ (kernelForm (measuredHeldForms b B) C w).range := by
  refine measured_residual_rank_of_complex_ordinary b B C first
    (measured_ordinary_square_of_slot b B first slot weight hw hb) R ?_
  intro A hA hs hz
  exact hcomplex A hA hs (fun j => (weight j : ℂ)) (fun j => by exact_mod_cast hw j)
    (fun j => by rw [hz j,mul_zero])

end HeldRank

section AffineElection

open scoped AtlasParameterInstances

variable {n p c : ℕ} {N E H M X D Y : Type*}
    [Fintype N] [Countable D] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]

private local instance mcsrAffineSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Use the original conull source directly. A single scalar parameter
works in every chart, at every coordinate, for every deletion and on every
residual kernel of the actual held row table. -/
theorem ae_affine_measured_stress_rank
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Basis (Fin n) ℝ E) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdim : finrank ℝ E=n) (hn : absoluteComplexRankThreshold c≤n)
    (hinv : ∀ d, (n+1).choose 2≤count d+c*n*(Nat.sqrt n+1)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      ∀ (a : A.centers) (x : E), x∈(extChartAt I (a : M)).target → ∀ d,
      let first := fun j k => affineIndependentFirstMatrix A coords f₀ b (live d) a (t,x) k j
      ∀ (bX : Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
        (C : measuredHeldForms bX B →ₗ[ℝ] Y) (slot : Fin (count d) → Fin (verticalSlotCount n))
        (weight : Fin (count d) → ℝ), (∀ i, weight i≠0) →
      (∀ i q, B q (slot i)=weight i*dotProduct (materialSquareRow (first i)) q) →
      ∀ w : C.ker, w≠0 → 97*n/100≤finrank ℝ (kernelForm (measuredHeldForms bX B) C w).range := by
  have h := ae_affineOrdinaryComplexRank A coords f₀ hf b count live hdim hn hinv
  filter_upwards [h] with t ht
  intro a x hx d first bX B C slot weight hw heq
  apply measured_residual_rank_of_complex_ordinary bX B C first
    (measured_ordinary_square_of_slot bX B first slot weight hw heq)
  intro P hP hS htest
  have hr := ht a x hx d P hP hS htest
  omega

end AffineElection

section PositiveCoupling

variable {E H M Site Color Names X Y Chart D : Type*} [Fintype Names] [Fintype Site]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {n : ℕ}

private local instance mcsrPosSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The released ordinary names on the original solved scalar family
give this real rank estimate for all coupling values in the single
interval returned by the coefficient construction. -/
theorem coupled_measured_stress_rank_window
    (L : MeasuringLayout Site Color Names) (η : Site → M → ℝ) (g : M → Names → ℝ)
    (hη : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (η s)) (hg : ContMDiff I 𝓘(ℝ,Names → ℝ) ∞ g)
    (b : Basis (Fin n) ℝ E) (chart : Chart → E → M) (domain : Chart → Set E)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ Names) (hlive : ∀ d i,L.slot (live d i)=none)
    (hraw : ∀ a x, x∈domain a → ∀ d, ∀ P : Matrix (Fin n) (Fin n) ℂ, P≠0 → P.IsSymm →
      (∀ i, complexCoordinateSquare P (scalarChartFirst g b (chart a) x (live d i))=0) → 97*n/100≤P.rank) :
    ∃ δ : ℝ, 0<δ ∧ ∀ ε∈Set.Icc (-δ) δ,
      let Φ := fun y => couplingInverse (L.operator η) (ε,y) (g y)
      ContMDiff I 𝓘(ℝ,Names → ℝ) ∞ Φ ∧ (∀ y, couplingOperator (L.operator η) (ε,y) (Φ y)=g y) ∧
      ∀ a x, x∈domain a → ∀ d,
      let first := fun i => scalarChartFirst Φ b (chart a) x (live d i)
      ∀ (bX : Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
        (C : measuredHeldForms bX B →ₗ[ℝ] Y) (slot : Fin (count d) → Fin (verticalSlotCount n))
        (weight : Fin (count d) → ℝ), (∀ i, weight i≠0) →
      (∀ i q, B q (slot i)=weight i*dotProduct (materialSquareRow (first i)) q) →
      ∀ w : C.ker, w≠0 → 97*n/100≤finrank ℝ (kernelForm (measuredHeldForms bX B) C w).range := by
  obtain ⟨δ,hδ,hwindow⟩ := sameMeasuredComplexRankWindow L η g hη hg b chart domain count live hlive hraw
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨hs,hsolve,hr⟩ := hwindow ε hε
  refine ⟨hs,hsolve,?_⟩
  intro a x hx d first bX B C slot weight hw hb
  exact measured_residual_rank_of_weighted_ordinary bX B C first slot weight hw hb _ (hr a x hx d)

end PositiveCoupling

end CriticalEmbedding.SignedPencils.P03
