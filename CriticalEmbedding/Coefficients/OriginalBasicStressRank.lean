import CriticalEmbedding.Coefficients.NativeBasicStressRank
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.Coefficients.CommonMaterialProjection

/-! # Whole and restricted ranks of the original held pencil

A quotient stress is the sum of tangent products with coefficients given
by its associated form on the dual material basis. This computes the
full held reading on arbitrary stresses from its measured rows on
products. The four restricted spaces below are the spans of the genuine
differentials of the full, left, right and remaining slow registers. -/

noncomputable section

open Bundle Set Function Matrix Module Submodule Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.NativeStress

open FlagStarRows MaterialDirection RewrittenPrefix

section RealMatrices

variable {«ι» κ : Type*} [Fintype «ι»] [Fintype κ]

/-- A maximal nonsingular complex minor of a real matrix is already
nonsingular over the reals. Together with the named real pivot this
gives equality, including zero rank and rectangular matrices. -/
theorem real_matrix_complexification_rank (A : Matrix «ι» κ ℝ) :
    (A.map Complex.ofReal).rank = A.rank := by
  let φ := algebraMap ℝ ℂ
  change (A.map φ).rank = A.rank
  refine le_antisymm ?_ (realMatrixRank_le_complexRank A)
  obtain ⟨i,j,h⟩ := existsRectangularMinorOfLE (A.map φ) le_rfl
  have hd : ((A.map φ).submatrix i j).det = φ (A.submatrix i j).det := (φ.map_det (A.submatrix i j)).symm
  have hp : (A.submatrix i j).det ≠ 0 := by
    intro hz
    exact h (hd.trans (by rw [hz,map_zero]))
  have hr := Matrix.rank_of_det_ne_zero hp
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans (A.rank_submatrix_le i j)

/-- Column independence of a finite real table passes to the complex
table by the same maximal-minor identity. -/
theorem original_columns_complex_independent (f : κ → «ι» → ℝ) (hi : LinearIndependent ℝ f) :
    LinearIndependent ℂ (fun j i => (f j i : ℂ)) := by
  let A : Matrix «ι» κ ℝ := Matrix.of fun i j => f j i
  have ha : A.col = f := rfl
  have hc : (A.map Complex.ofReal).col = (fun j i => (f j i : ℂ)) := rfl
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [← hc]
  change Fintype.card κ = Module.finrank ℂ (span ℂ (range (A.map Complex.ofReal).col))
  rw [← Matrix.rank_eq_finrank_span_cols,real_matrix_complexification_rank,Matrix.rank_eq_finrank_span_cols,ha]
  exact linearIndependent_iff_card_eq_finrank_span.mp hi

private def matrixAsCoordinates (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] ((Fin n × Fin n) → 𝕜) where
  toFun A u := A u.1 u.2
  invFun f i j := f (i,j)
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_,_⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Any complex matrix space that contains the matrices of a basis of
an injectively represented real space has at least its real dimension. -/
theorem original_matrix_space_dimension {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} («D» : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (hi : Injective «D»)
    (U : Submodule ℂ (Ambient n)) (hU : ∀ v, («D» v).map Complex.ofReal ∈ U) :
    finrank ℝ V ≤ finrank ℂ U := by
  let b := finBasis ℝ V
  let F := (matrixAsCoordinates ℝ n).toLinearMap.comp «D»
  have hf : Injective F := (matrixAsCoordinates ℝ n).injective.comp hi
  have hreal := b.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hf)
  have hc := original_columns_complex_independent (fun i => F (b i)) hreal
  let e := (matrixAsCoordinates ℂ n).symm
  have hm : LinearIndependent ℂ (fun i => («D» (b i)).map Complex.ofReal) :=
    hc.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  let S := span ℂ (range fun i => («D» (b i)).map Complex.ofReal)
  have hd : finrank ℂ S = finrank ℝ V := by simpa only [S,Fintype.card_fin] using finrank_span_eq_card hm
  rw [← hd]
  exact Submodule.finrank_mono (span_le.mpr (fun _ ⟨i,h⟩ => h ▸ hU (b i)))

end RealMatrices

section Forms

variable {n p : ℕ} {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Expansion on an ordered list from the same cotangent basis used
to record the tensor rows. The order of the two slots is retained. -/
theorem coframe_bilinear_expansion (B : Basis (Fin n) 𝕜 X) (F : LinearMap.BilinForm 𝕜 X) (ξ η : X) :
    (∑ i, ∑ j, B.repr ξ i * F (B i) (B j) * B.repr η j) = F ξ η := by
  let A := LinearMap.BilinForm.toMatrix B F
  calc
    (∑ i, ∑ j, B.repr ξ i * F (B i) (B j) * B.repr η j) = Matrix.toBilin B A ξ η := by
      simp only [Matrix.toBilin_apply,A,LinearMap.BilinForm.toMatrix_apply]
    _ = _ := by rw [show A = LinearMap.BilinForm.toMatrix B F from rfl, Matrix.toBilin_toMatrix]

/-- Use the algebraic dual basis for the codomain, so the formula
also applies to cotangent spaces carrying a chart topology. -/
theorem coframe_bilinear_rank (B : Basis (Fin n) 𝕜 X) (F : LinearMap.BilinForm 𝕜 X) :
    (LinearMap.BilinForm.toMatrix B F).rank = finrank 𝕜 F.range := by
  have h : (LinearMap.BilinForm.toMatrix B F).transpose = LinearMap.toMatrix B B.dualBasis F := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr]
  rw [← Matrix.rank_transpose (LinearMap.BilinForm.toMatrix B F),h,
    Matrix.rank_eq_finrank_range_toLin _ B.dualBasis B,Matrix.toLin_toMatrix]

def basicCovectorMatrix (B : Basis (Fin n) 𝕜 X) (f : Fin p → X) : Matrix (Fin n) (Fin p) 𝕜 :=
  Matrix.of fun i j => B.repr (f j) i

theorem basicCovectorMatrix_rank (B : Basis (Fin n) 𝕜 X) (f : Fin p → X) :
    (basicCovectorMatrix B f).rank = finrank 𝕜 (span 𝕜 (range f)) := by
  have hc : (basicCovectorMatrix B f).col = B.equivFun.toLinearMap ∘ f := rfl
  rw [Matrix.rank_eq_finrank_span_cols,hc,Set.range_comp,← Submodule.map_span]
  exact B.equivFun.finrank_map_eq _

theorem basicCovectorMatrix_gram (B : Basis (Fin n) 𝕜 X) (f : Fin p → X) (F : LinearMap.BilinForm 𝕜 X) :
    basicStressRestriction (basicCovectorMatrix B f) (LinearMap.BilinForm.toMatrix B F) =
      Matrix.of (fun i j => F (f i) (f j)) := by
  ext i j
  calc
    _ = ∑ a, ∑ b, B.repr (f i) a * F (B a) (B b) * B.repr (f j) b := by
      simp only [basicStressRestriction,Matrix.mul_apply,Matrix.transpose_apply,
        basicCovectorMatrix,Matrix.of_apply,LinearMap.BilinForm.toMatrix_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := coframe_bilinear_expansion B F _ _

/-- The columns of the Gram matrix are restrictions to the generating
list of linear functionals on the actual image. This remains true
when the list loses a rank at the material point. -/
theorem basic_image_gram_rank_le (f : Fin p → X) (F : LinearMap.BilinForm 𝕜 X)
    (hs : ∀ ξ η, F ξ η = F η ξ) (B : Basis (Fin n) 𝕜 X) :
    (basicStressRestriction (basicCovectorMatrix B f) (LinearMap.BilinForm.toMatrix B F)).rank ≤
      finrank 𝕜 (F.restrict (span 𝕜 (range f))).range := by
  letI : FiniteDimensional 𝕜 X := FiniteDimensional.of_injective B.equivFun.toLinearMap B.equivFun.injective
  let U := span 𝕜 (range f)
  let fU (i : Fin p) : U := ⟨f i,subset_span ⟨i,rfl⟩⟩
  let R := F.restrict U
  let read : Module.Dual 𝕜 U →ₗ[𝕜] (Fin p → 𝕜) :=
    { toFun := fun g i => g (fU i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [basicCovectorMatrix_gram,Matrix.rank_eq_finrank_span_cols]
  have h : span 𝕜 (range (Matrix.of (fun i j => F (f i) (f j))).col) ≤ R.range.map read := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨R (fU i),⟨fU i,rfl⟩,?_⟩
    exact funext fun j => hs (f i) (f j)
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

theorem complex_basic_gram_rank (P : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (basicStressRestriction (P.map (algebraMap ℝ ℂ)) (A.map Complex.ofReal)).rank =
      (basicStressRestriction P A).rank := by
  have h : basicStressRestriction (P.map (algebraMap ℝ ℂ)) (A.map Complex.ofReal) =
      (basicStressRestriction P A).map Complex.ofReal := by
    ext i j
    simp only [basicStressRestriction,Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,
      Complex.ofReal_sum,Complex.ofReal_mul] <;> rfl
  rw [h,real_matrix_complexification_rank]

end Forms

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] {n q : ℕ}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Cot" x => (TangentSpace I x →L[ℝ] ℝ)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

/-- A cotangent chart basis dual to the actual material tangent basis.
Its coordinates evaluate a covector directly on the tangent basis. -/
def materialCoframe (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source) :
    Basis (Fin n) ℝ (Cot x) :=
  Basis.ofEquivFun (cotangentFrameCoordinates (chart_tangent_equiv hx).choose b)

theorem materialCoframe_repr (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (ξ : Cot x) (i : Fin n) : (materialCoframe b hx).repr ξ i = ξ (materialChartBasis b hx i) := by
  let C := cotangentFrameCoordinates (chart_tangent_equiv hx).choose b
  change (Basis.ofEquivFun C).equivFun ξ i = _
  rw [Basis.equivFun_ofEquivFun] <;> rfl

/-- Equality in the original quotient stress fiber, proved by testing
its injective quadratic reading on every covector. In particular,
a non-diagonal stress contributes both ordered matrix entries. -/
theorem stress_eq_sum_material_products (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (v : Old x) :
    let β := materialChartBasis b hx
    let B := materialCoframe b hx
    let σ := Stress.referenceNormalSprayStressQuadratic I M x
    let F := HeldPencil.bilinear σ v
    (∑ i, ∑ j, F (B i) (B j) • stressProductProbe x (β i) (β j)) = v := by
  intro β B σ F
  apply (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) x).1
  apply QuadraticMap.ext
  intro ξ
  change originalSquare (I := I) x ξ (∑ i, ∑ j, F (B i) (B j) • stressProductProbe x (β i) (β j)) = σ v ξ
  simp only [map_sum,map_smul,smul_eq_mul,originalSquare_product]
  calc
    _ = ∑ i, ∑ j, B.repr ξ i * F (B i) (B j) * B.repr ξ j := by
      simp only [B,materialCoframe_repr]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = F ξ ξ := coframe_bilinear_expansion B F ξ ξ
    _ = _ := HeldPencil.bilinear_diagonal σ v ξ

/-- On every original tensor the full complex pairing with a real
measured row is exactly the complexification of its original reading. -/
theorem original_held_pairing (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (Γ : Fin q → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v) (v : Old x) (j : Fin q) :
    let β := materialChartBasis b hx
    let B := materialCoframe b hx
    let F := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic I M x) v
    pairing (complexHeldCoordinates β Γ j) ((LinearMap.BilinForm.toMatrix B F).map Complex.ofReal) =
      (L v j : ℂ) := by
  intro β B F
  have hr := congrArg (fun z : Old x => L z j) (stress_eq_sum_material_products b hx v)
  change L (∑ i, ∑ l, F (B i) (B l) • stressProductProbe x (β i) (β l)) j = L v j at hr
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hprod] at hr
  change (∑ i, ∑ l, (complexHeldCoordinates β Γ j) i l *
    ((LinearMap.BilinForm.toMatrix B F).map Complex.ofReal) i l) = (L v j : ℂ)
  have hrow (i l : Fin n) : (complexHeldCoordinates β Γ j) i l = (Γ j (β i) (β l) : ℂ) := rfl
  simp only [hrow,Matrix.map_apply,LinearMap.BilinForm.toMatrix_apply]
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,mul_comm] using congrArg Complex.ofReal hr

theorem original_form_matrix_held (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (Γ : Fin q → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v) (w : originalHeldForms x L) :
    (LinearMap.BilinForm.toMatrix (materialCoframe b hx) w.val).map Complex.ofReal ∈
      held ⊥ (complexHeldCoordinates (materialChartBasis b hx) Γ) := by
  let v := (originalHeldFormsEquiv x L).symm w
  have hv : HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic I M x) v.val = w.val := by
    exact congrArg Subtype.val ((originalHeldFormsEquiv x L).apply_symm_apply w)
  apply (held_iff _ _ _).mpr
  refine ⟨?_,bot_le,?_⟩
  · ext i j
    exact congrArg Complex.ofReal (originalHeldForms_symm x L w _ _)
  · intro j
    rw [← hv,original_held_pairing b hx L Γ hprod v.val j,show L v.val=0 from v.property] <;> rfl

section Native

open Incidence Incidence.MasterGroup Incidence.FundedInventory Incidence.SharpBaseline
  Incidence.FundedGraph Incidence.OldRows Incidence.FundedBaseline Incidence.PhysicalRegister
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

variable {pos : 0<n} («D» : NativeInventory I M n pos)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def originalBasicCovectors (raw : «D».Inputs → M → ℝ) (x : M) (a : RetainedBasicRegister) :
    Fin (retainedBasicWidth n a) → Cot x :=
  fun j => mvfderiv I (fun y => masterSlowMap (fundedTorusAxis n) raw y (retainedBasicPart n a j)) x

theorem originalBasicCoordinates (raw : «D».Inputs → M → ℝ) (b : Basis (Fin n) ℝ E)
    {c x : M} (hx : x∈(extChartAt I c).source) (a : RetainedBasicRegister) :
    basicCovectorMatrix (materialCoframe b hx) (originalBasicCovectors «D» raw x a) =
      nativeBasicFirstMatrix «D» raw x (materialChartBasis b hx) a := by
  ext i j
  exact materialCoframe_repr b hx _ i

/-- The identity on tangent products uses the original positive-coupling
solution and public sine/cosine arguments of this integer candidate. -/
theorem native_original_products {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    {lo hi : ℝ} (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (ε : ℝ) (y : PaidMark n M lo hi) :
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε y
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε y
    ∀ u v j, L (stressProductProbe y.1 u v) j = Γ j u v := by
  letI : CompactSpace Real.Angle := by
    letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
    change CompactSpace (AddCircle (2*Real.pi))
    infer_instance
  intro L Γ u v j
  let axis := fundedTorusAxis n
  let foot : PaidMark n M lo hi → M := Prod.fst
  let A := CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base (x : M) (i : Fin («D».beforePulse+1)) := restoredScalarList pos axis z m «D».name ρ θ raw i x
  let ang (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let pub := publicScalar axis z raw
  let recv := fundedReceiver «D».name
  let det := restoredMasterCode z «D».name recv (rowCode code)
  have hs (a l i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a l i) := linearMaterialPotential_smooth _ _ (fun _ => hr _)
  exact originalHeld_product foot ang pub A ds d base recv (paidPulse (Fin.last «D».beforePulse)) δ C det
    (ε,y) (fun a l i => (hs a l i).mdifferentiableAt (by simp)) u v j

/-- All nonzero members of the original held pencil have the full
ambient lower bound and strict restricted lower bound on each actual
covector image, even at its codimension-one rank loss. -/
theorem original_basic_rank_of_rows (raw : «D».Inputs → M → ℝ) (b : Basis (Fin n) ℝ E)
    (x : M) (L : Old x →ₗ[ℝ] (Fin («D».beforePulse+1) → ℝ))
    (Γ : Fin («D».beforePulse+1) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v)
    (hr : NativeBasicRankAt «D» raw b x Γ) (a : RetainedBasicRegister) :
    let U := span ℝ (range (originalBasicCovectors «D» raw x a))
    (finrank ℝ U = retainedBasicWidth n a ∨ finrank ℝ U = retainedBasicWidth n a - 1) ∧
      ∀ w : originalHeldForms x L, w ≠ 0 →
        97*n/100 ≤ finrank ℝ w.val.range ∧ 9*finrank ℝ U < 10*finrank ℝ (w.val.restrict U).range := by
  intro U
  obtain ⟨c,hx,_⟩ := «D».atlas.covers x
  let B := materialCoframe b hx
  let f := originalBasicCovectors «D» raw x a
  let P := basicCovectorMatrix B f
  have hP := originalBasicCoordinates «D» raw b hx a
  have hdim : P.rank = finrank ℝ U := basicCovectorMatrix_rank B f
  have h := hr c hx a
  dsimp only at h
  rw [← hP] at h
  refine ⟨by simpa only [← hdim] using h.1,?_⟩
  intro w hw
  let Q := LinearMap.BilinForm.toMatrix B w.val
  have hn : Q.map Complex.ofReal ≠ 0 := by
    intro hz
    apply hw
    apply Subtype.ext
    apply (LinearMap.BilinForm.toMatrix B).injective
    change Q = (LinearMap.BilinForm.toMatrix B) (0 : LinearMap.BilinForm ℝ (Cot x))
    rw [map_zero]
    ext i j
    exact congrArg Complex.re (congrArg (fun A : Ambient n => A i j) hz)
  have hm := original_form_matrix_held b hx L Γ hprod w
  obtain ⟨whole,_,frac⟩ := h.2 (Q.map Complex.ofReal) hn hm
  have hq : (Q.map Complex.ofReal).rank = finrank ℝ w.val.range :=
    (real_matrix_complexification_rank Q).trans (coframe_bilinear_rank B w.val)
  rw [hq] at whole
  have hgram := basic_image_gram_rank_le f w.val (originalHeldForms_symm x L w) B
  change 9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) (Q.map Complex.ofReal)).rank at frac
  rw [complex_basic_gram_rank,hdim] at frac
  exact ⟨whole,frac.trans_le (Nat.mul_le_mul_left 10 hgram)⟩

/-- Complexification of the original real pencil in its dual material
basis. This subspace is generated by the matrices of its actual forms. -/
def originalComplexPencil (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (L : Old x →ₗ[ℝ] (Fin q → ℝ)) : Submodule ℂ (Ambient n) :=
  span ℂ (range fun w : originalHeldForms x L =>
    (LinearMap.BilinForm.toMatrix (materialCoframe b hx) w.val).map Complex.ofReal)

theorem originalComplexPencil_le_held (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (Γ : Fin q → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v) :
    originalComplexPencil b hx L ≤ held ⊥ (complexHeldCoordinates (materialChartBasis b hx) Γ) :=
  span_le.mpr (fun _ ⟨w,hw⟩ => hw ▸ original_form_matrix_held b hx L Γ hprod w)

/-- Complex members of the given pencil that vanish on the whole direction
space. Both the pencil and the radical are taken over the complex numbers. -/
def complexPencilRadical (W : Submodule ℂ (Ambient n)) (U : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Ambient n) where
  carrier := {Q | Q ∈ W ∧ U ≤ Q.mulVecLin.ker}
  zero_mem' := ⟨W.zero_mem, fun u _ => Matrix.zero_mulVec u⟩
  add_mem' := by
    rintro Q R ⟨hQ,hU⟩ ⟨hR,hV⟩
    refine ⟨W.add_mem hQ hR,?_⟩
    intro u hu
    change (Q+R).mulVec u = 0
    rw [Matrix.add_mulVec,show Q.mulVec u = 0 from hU hu,
      show R.mulVec u = 0 from hV hu,zero_add]
  smul_mem' := by
    rintro a Q ⟨hQ,hU⟩
    refine ⟨W.smul_mem a hQ,?_⟩
    intro u hu
    change (a • Q).mulVec u = 0
    rw [Matrix.smul_mulVec,show Q.mulVec u = 0 from hU hu,smul_zero]

theorem mem_complexPencilRadical_span (W : Submodule ℂ (Ambient n)) (s : Set (Fin n → ℂ))
    (Q : Ambient n) :
    Q ∈ complexPencilRadical W (span ℂ s) ↔ Q ∈ W ∧ ∀ u ∈ s, Q.mulVec u = 0 := by
  constructor
  · rintro ⟨hQ,hU⟩
    exact ⟨hQ,fun u hu => hU (subset_span hu)⟩
  · rintro ⟨hQ,hU⟩
    exact ⟨hQ,span_le.mpr (fun u hu => hU u hu)⟩

/-- A complex combination of original stresses still satisfies every
coupled row. Imposing a complex radical preserves these equations. -/
theorem originalComplexRadical_le_held (b : Basis (Fin n) ℝ E) {c x : M}
    (hx : x∈(extChartAt I c).source) (L : Old x →ₗ[ℝ] (Fin q → ℝ))
    (Γ : Fin q → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v)
    (U : Submodule ℂ (Fin n → ℂ)) :
    complexPencilRadical (originalComplexPencil b hx L) U ≤
      held U (complexHeldCoordinates (materialChartBasis b hx) Γ) := by
  rintro Q ⟨hQ,hU⟩
  have eqs := (held_iff _ _ _).mp (originalComplexPencil_le_held b hx L Γ hprod hQ)
  exact (held_iff _ _ _).mpr ⟨eqs.1,hU,eqs.2.2⟩

/-- The coordinates are those of the original cotangent coframe.
Each coordinate of each test vector can be any complex number. -/
def OriginalComplexDirections (b : Basis (Fin n) ℝ E) (x : M)
    (L : Old x →ₗ[ℝ] (Fin («D».beforePulse+1) → ℝ)) : Prop :=
  ∀ (c : «D».atlas.centers), «D».atlas.bump c x = 1 →
    ∀ hx : x ∈ (extChartAt I (c : M)).source,
      let W := originalComplexPencil b hx L
      (∀ u : Fin n → ℂ, u ≠ 0 →
        finrank ℂ (complexPencilRadical W (span ℂ ({u} : Set _))) ≤ n-1+13603*(Nat.sqrt n+1)) ∧
      ∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
        finrank ℂ (complexPencilRadical W (span ℂ (range u))) ≤ 13603*(Nat.sqrt n+1)

theorem original_complex_direction_bounds (b : Basis (Fin n) ℝ E) {x : M}
    (L : Old x →ₗ[ℝ] (Fin («D».beforePulse+1) → ℝ))
    (Γ : Fin («D».beforePulse+1) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v)
    (direction : PlateauDirections «D».atlas b x Γ) : OriginalComplexDirections «D» b x L := by
  intro c hp hx
  obtain ⟨one,two⟩ := direction c hp hx
  constructor
  · intro u hu
    exact (Submodule.finrank_mono (originalComplexRadical_le_held b hx L Γ hprod _)).trans (one u hu)
  · intro u hu
    exact (Submodule.finrank_mono (originalComplexRadical_le_held b hx L Γ hprod _)).trans (two u hu)

/-- Complex restrictions are on the span of the complexified genuine
covectors. A complex stress can have independent real and imaginary
parts, and its kernel and restricted rank are both computed over ℂ. -/
theorem original_complex_basic_rank (raw : «D».Inputs → M → ℝ) (b : Basis (Fin n) ℝ E) {x : M}
    (L : Old x →ₗ[ℝ] (Fin («D».beforePulse+1) → ℝ)) (Γ : Fin («D».beforePulse+1) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v) (hr : NativeBasicRankAt «D» raw b x Γ)
    (c : «D».atlas.centers) (hx : x∈(extChartAt I (c : M)).source) (a : RetainedBasicRegister) :
    let P := (nativeBasicFirstMatrix «D» raw x (materialChartBasis b hx) a).map (algebraMap ℝ ℂ)
    let U := span ℂ (range P.col)
    ∀ Q ∈ originalComplexPencil b hx L, Q ≠ 0 →
      97*n/100 ≤ Q.rank ∧ 9*finrank ℂ U < 10*finrank ℂ ((Matrix.toBilin (Pi.basisFun ℂ (Fin n)) Q).restrict U).range := by
  intro P U Q hQ hn
  let B := Pi.basisFun ℂ (Fin n)
  let F := Matrix.toBilin B Q
  let p₀ := nativeBasicFirstMatrix «D» raw x (materialChartBasis b hx) a
  have hh := originalComplexPencil_le_held b hx L Γ hprod hQ
  have rank := (hr c hx a).2 Q hn hh
  have hp : p₀.rank = finrank ℂ U :=
    (real_matrix_complexification_rank p₀).symm.trans P.rank_eq_finrank_span_cols
  have hmat : LinearMap.BilinForm.toMatrix B F = Q := by
    apply (Matrix.toBilin B).injective
    rw [Matrix.toBilin_toMatrix]
  have ht : basicCovectorMatrix B P.col = P := by
    ext i j
    change (Pi.basisFun ℂ (Fin n)).repr (P.col j) i = P i j
    simp [Matrix.col]
  have hsym : ∀ ξ η, F ξ η = F η ξ := by
    intro ξ η
    rw [← coframe_bilinear_expansion B F ξ η,← coframe_bilinear_expansion B F η ξ,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he : F (B j) (B i) = F (B i) (B j) := by
      have hentry : (LinearMap.BilinForm.toMatrix B F) j i = (LinearMap.BilinForm.toMatrix B F) i j := by
        rw [hmat]
        exact ((held_iff _ _ _).mp hh).1.apply i j
      simpa only [LinearMap.BilinForm.toMatrix_apply] using hentry
    rw [he]
    ring
  have hle := basic_image_gram_rank_le P.col F hsym B
  rw [ht,hmat] at hle
  have hfrac : 9*p₀.rank < 10*(basicStressRestriction P Q).rank := rank.2.2
  rw [hp] at hfrac
  exact ⟨rank.1,hfrac.trans_le (Nat.mul_le_mul_left 10 hle)⟩

private def originalComplexCovector {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : Basis (Fin n) ℝ X) (u : X) : Fin n → ℂ :=
  fun i => (B.equivFun u i : ℂ)

/-- Real radical directions of the original form give complex null
vectors of its full matrix. The proof uses all entries of the
cotangent coordinate vector, including off-diagonal products. -/
private theorem original_direction_radical {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : Basis (Fin n) ℝ X) (F : LinearMap.BilinForm ℝ X) (hs : ∀ ξ η, F ξ η = F η ξ) (u : X)
    (hu : ∀ η, F u η=0) :
    originalComplexCovector B u ∈ ((LinearMap.BilinForm.toMatrix B F).map Complex.ofReal).mulVecLin.ker := by
  let A := LinearMap.BilinForm.toMatrix B F
  have h (i : Fin n) : (A *ᵥ B.equivFun u) i = 0 := by
    have hQ := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec B F (B i) u
    change F (B i) u = dotProduct (fun j => B.repr (B i) j) (A *ᵥ B.equivFun u) at hQ
    simpa [dotProduct,Basis.repr_self,Finsupp.single_apply] using hQ.symm.trans ((hs (B i) u).trans (hu _))
  change A.map Complex.ofReal *ᵥ originalComplexCovector B u = 0
  funext i
  simpa only [originalComplexCovector,Matrix.mulVec,dotProduct,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_zero,Matrix.map_apply,Pi.zero_apply] using congrArg Complex.ofReal (h i)

/-- Compare the actual directional kernel to its complexification in
the very same frame. The domain includes the original real held rows
as well as every specified radical condition. -/
theorem original_direction_finrank_le (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (Γ : Fin q → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v) (U : Set (Cot x)) :
    let W := originalHeldForms x L
    let B := materialCoframe b hx
    finrank ℝ (HeldPencil.directions W U).ker ≤
      finrank ℂ (held (span ℂ (originalComplexCovector B '' U)) (complexHeldCoordinates (materialChartBasis b hx) Γ)) := by
  intro W B
  letI : FiniteDimensional ℝ (Cot x) := FiniteDimensional.of_injective B.equivFun.toLinearMap B.equivFun.injective
  let T := (HeldPencil.directions W U).ker
  let mat := (LinearMap.BilinForm.toMatrix B).toLinearMap.comp (W.subtype.comp T.subtype)
  have hi : Injective mat := (LinearMap.BilinForm.toMatrix B).injective.comp
    (Subtype.val_injective.comp Subtype.val_injective)
  letI : AddCommGroup ↥T := Module.addCommMonoidToAddCommGroup ℝ
  letI : FiniteDimensional ℝ ↥T := FiniteDimensional.of_injective mat hi
  refine original_matrix_space_dimension (V := ↥T) (n := n) mat hi
    (held (span ℂ (originalComplexCovector B '' U)) (complexHeldCoordinates (materialChartBasis b hx) Γ)) ?_
  intro w
  have hw := (held_iff _ _ _).mp (original_form_matrix_held b hx L Γ hprod w.val)
  apply (held_iff _ _ _).mpr
  refine ⟨hw.1,span_le.mpr ?_,hw.2.2⟩
  rintro _ ⟨u,hu,rfl⟩
  exact original_direction_radical B w.val.val (originalHeldForms_symm x L w.val) u
    ((HeldPencil.mem_directions_ker W U w.val).mp w.property u hu)

/-- One and two actual real cotangent directions at a mark consume
exactly the bounds proved on its plateau chart. -/
theorem original_direction_bounds (b : Basis (Fin n) ℝ E) {x : M}
    (L : Old x →ₗ[ℝ] (Fin («D».beforePulse+1) → ℝ)) (Γ : Fin («D».beforePulse+1) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hprod : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v) (direction : PlateauDirections «D».atlas b x Γ) :
    let W := originalHeldForms x L
    (∀ u : Cot x, u ≠ 0 → finrank ℝ (HeldPencil.directions W {u}).ker ≤ n-1+13603*(Nat.sqrt n+1)) ∧
      ∀ u : Fin 2 → Cot x, LinearIndependent ℝ u →
        finrank ℝ (HeldPencil.directions W (range u)).ker ≤ 13603*(Nat.sqrt n+1) := by
  intro W
  obtain ⟨c,hx,hp⟩ := «D».atlas.covers x
  let B := materialCoframe b hx
  let coord := originalComplexCovector B
  obtain ⟨h₁,h₂⟩ := direction c hp.eq_of_nhds hx
  constructor
  · intro u hu
    have hn : coord u ≠ 0 := by
      intro h
      apply hu
      apply B.equivFun.injective
      rw [map_zero]
      exact funext fun i => congrArg Complex.re (congrFun h i)
    have h := original_direction_finrank_le b hx L Γ hprod ({u} : Set _)
    change finrank ℝ (HeldPencil.directions W {u}).ker ≤
      finrank ℂ (held (span ℂ (coord '' {u})) (complexHeldCoordinates (materialChartBasis b hx) Γ)) at h
    rw [Set.image_singleton] at h
    exact h.trans (h₁ (coord u) hn)
  · intro u hu
    have hi : LinearIndependent ℂ (coord ∘ u) :=
      original_columns_complex_independent (fun i => B.equivFun (u i))
        (hu.map' B.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr B.equivFun.injective))
    have h := original_direction_finrank_le b hx L Γ hprod (range u)
    change finrank ℝ (HeldPencil.directions W (range u)).ker ≤
      finrank ℂ (held (span ℂ (coord '' range u)) (complexHeldCoordinates (materialChartBasis b hx) Γ)) at h
    rw [← Set.range_comp] at h
    exact h.trans (h₂ _ hi)

/-- Ranks and direction kernels on the original cotangent pencil.
The complex test is on the complex span of that same real pencil. -/
def OriginalPencilRanks (raw : «D».Inputs → M → ℝ) (b : Basis (Fin n) ℝ E) (x : M)
    (L : Old x →ₗ[ℝ] (Fin («D».beforePulse+1) → ℝ)) : Prop :=
  let W := originalHeldForms x L
  (∀ a : RetainedBasicRegister,
    let U := span ℝ (range (originalBasicCovectors «D» raw x a))
    (finrank ℝ U = retainedBasicWidth n a ∨ finrank ℝ U = retainedBasicWidth n a - 1) ∧
      ∀ w : W, w ≠ 0 → 97*n/100 ≤ finrank ℝ w.val.range ∧
        9*finrank ℝ U < 10*finrank ℝ (w.val.restrict U).range) ∧
  (∀ (c : «D».atlas.centers) (hx : x∈(extChartAt I (c : M)).source) (a : RetainedBasicRegister),
    let P := (nativeBasicFirstMatrix «D» raw x (materialChartBasis b hx) a).map (algebraMap ℝ ℂ)
    let U := span ℂ (range P.col)
    ∀ Q ∈ originalComplexPencil b hx L, Q ≠ 0 →
      97*n/100 ≤ Q.rank ∧ 9*finrank ℂ U < 10*finrank ℂ ((Matrix.toBilin (Pi.basisFun ℂ (Fin n)) Q).restrict U).range) ∧
  (∀ u : Cot x, u ≠ 0 → finrank ℝ (HeldPencil.directions W {u}).ker ≤ n-1+13603*(Nat.sqrt n+1)) ∧
    ∀ u : Fin 2 → Cot x, LinearIndependent ℝ u →
      finrank ℝ (HeldPencil.directions W (range u)).ker ≤ 13603*(Nat.sqrt n+1)

/-- Pointwise consumption of the uniform paid window on exactly its
original mark, public code, pulse, integer table and positive coupling. -/
theorem native_original_pencil_ranks {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (b : Basis (Fin n) ℝ E) {lo hi : ℝ} (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (ε : ℝ) (y : PaidMark n M lo hi)
    (ranks : NativeBasicRankAt «D» raw b y.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε y))
    (direction : PlateauDirections «D».atlas b y.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε y)) :
    OriginalPencilRanks «D» raw b y.1 (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε y) := by
  let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε y
  let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε y
  have prod := native_original_products «D» raw hr z m ρ θ d ds δ C code ε y
  exact ⟨original_basic_rank_of_rows «D» raw b y.1 L Γ prod ranks,
    original_complex_basic_rank «D» raw b L Γ prod ranks,original_direction_bounds «D» b L Γ prod direction⟩

end Native

#print axioms stress_eq_sum_material_products
#print axioms original_held_pairing
#print axioms original_complex_basic_rank
#print axioms original_direction_bounds
#print axioms native_original_pencil_ranks

end CriticalEmbedding.Coefficients.NativeStress

