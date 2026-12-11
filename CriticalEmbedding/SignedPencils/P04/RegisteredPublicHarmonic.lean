import CriticalEmbedding.SignedPencils.P04.RegisteredNamedMaterial
import CriticalEmbedding.Coefficients.NativeGammaKernel

/-! # The three native packet positions on the original public harmonic

The first two positions use the two original scalar fields. The third
is their sum, in both the angular character and its physical derivative.
All three square evaluations use the same tangent vectors.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Manifold Bundle Matrix Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalMetricBudget
open scoped BigOperators Classical ContDiff InnerProductSpace TensorProduct

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    IsClosed (symmetricSquareRelations X : Set (X ⊗[ℝ] X)) := Submodule.closed_of_finiteDimensional _
private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    NormedAddCommGroup (SymmetricSquare X) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations X)

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {E H M Mark : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace Mark] [CompactSpace Mark]
    {n : ℕ} {Reg Res : Type*} [Fintype Reg]

private local instance (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

/-- Specializing the slow coordinates at a material observation only
requires the two primary firsts and angles; the mixed third reading
follows from the integer addition law. -/
theorem registered_public_harmonic_product (foot : Mark → M)
    (angles : Fin 2 → Fin (count n) → Fin 2 → Mark → Real.Angle)
    (fields : Fin 2 → Fin (count n) → Fin 2 → M → ℝ) (z : ℝ × Mark)
    {W : Eu n → Type*} (T : TerminalFourierData Reg Res (Fin 2 × Fin (count n)) (Eu n) W)
    (a : Fin 2) (l : Fin (count n)) (x : Eu n) (scale : ℝ) (u v : Eu n)
    (U V : TangentSpace I (foot z.2)) :
    let φ := fun (h : Fin 3) => T.read (T.masterRow ((a,l),h))
    let first := fun (i : Fin 2) => mvfderiv I (fields a l i) (foot z.2)
    (∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (fields a l i) (foot z.2)) →
    DifferentiableAt ℝ (φ 0) x → DifferentiableAt ℝ (φ 1) x →
    (∀ i : Fin 2, ((φ i.castSucc x / scale : ℝ) : Real.Angle) = angles a l i z.2) →
    (∀ i : Fin 2, fderiv ℝ (φ i.castSucc) x u = first i U ∧ fderiv ℝ (φ i.castSucc) x v = first i V) →
    (∑ h : Fin 3, -Real.cos (φ h x/scale) * fderiv ℝ (φ h) x u * fderiv ℝ (φ h) x v) =
      originalPublicHarmonic (I:=I) foot angles fields z a l (stressProductProbe _ U V) := by
  intro φ first hF h0 h1 hang hit
  have sum : φ 2 = fun y => φ 0 y + φ 1 y := by
    funext y
    change T.read (T.primaryU (a,l)+T.primaryV (a,l)) y = _
    simp [φ,TerminalFourierData.read,TerminalFourierData.masterRow,dotProduct,add_mul,Finset.sum_add_distrib]
  have h0u : fderiv ℝ (φ 0) x u = first 0 U := (hit 0).1
  have h0v : fderiv ℝ (φ 0) x v = first 0 V := (hit 0).2
  have h1u : fderiv ℝ (φ 1) x u = first 1 U := (hit 1).1
  have h1v : fderiv ℝ (φ 1) x v = first 1 V := (hit 1).2
  have ha0 : ((φ 0 x / scale : ℝ) : Real.Angle) = angles a l 0 z.2 := hang 0
  have ha1 : ((φ 1 x / scale : ℝ) : Real.Angle) = angles a l 1 z.2 := hang 1
  have h2u : fderiv ℝ (φ 2) x u = first 0 U + first 1 U := by
    rw [sum,fderiv_fun_add h0 h1,_root_.add_apply,h0u,h1u]
  have h2v : fderiv ℝ (φ 2) x v = first 0 V + first 1 V := by
    rw [sum,fderiv_fun_add h0 h1,_root_.add_apply,h0v,h1v]
  have hsum : ((φ 2 x/scale : ℝ) : Real.Angle) = angles a l 0 z.2 + angles a l 1 z.2 := by
    rw [sum,add_div,Real.Angle.coe_add]
    exact congrArg₂ (·+·) ha0 ha1
  have angles0 : Real.cos (φ 0 x/scale) = (angles a l 0 z.2).cos := by simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos ha0
  have angles1 : Real.cos (φ 1 x/scale) = (angles a l 1 z.2).cos := by simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos ha1
  have angles2 : Real.cos (φ 2 x/scale) = (angles a l 0 z.2 + angles a l 1 z.2).cos := by simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos hsum
  rw [Fin.sum_univ_three]
  simp only [originalPublicHarmonic,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,originalSquare_product,mvfderiv_add (hF 0) (hF 1)]
  rw [angles0,angles1,angles2,h0u,h0v,h1u,h1v,h2u,h2v]
  dsimp only [first]
  ring

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_public_harmonic_product
