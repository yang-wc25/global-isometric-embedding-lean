import CriticalEmbedding.SignedPencils.P03.DefiniteTestPlanes
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Finite polynomial conditions in definite real Grassmann charts

A nonempty real coordinate ball contains a box with infinitely many
points on each side. After any injective embedding of the reals into a
domain, the multivariate polynomial identity theorem applies on this
same box. Consequently finitely many nonzero real or complex polynomial
conditions can be met simultaneously within the definite chart. For a
linear matrix pencil the entries and minors below are constructed from
the pencil itself.
-/

noncomputable section

open Set Metric Module

namespace CriticalEmbedding.SignedPencils.P03

section PolynomialIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {K : Type*} [CommRing K] [IsDomain K]

/-- A polynomial over a domain containing the reals cannot vanish on a
nonempty real open set unless it is the zero polynomial. -/
theorem exists_nonzero_polynomial_on_real_open (b : Basis ι ℝ E) (φ : ℝ →+* K)
    (hφ : Function.Injective φ) (U : Set E) (hU : IsOpen U) (hne : U.Nonempty)
    (p : MvPolynomial ι K) (hp : p ≠ 0) :
    ∃ x ∈ U, MvPolynomial.eval (fun i => φ (b.repr x i)) p ≠ 0 := by
  classical
  obtain ⟨x₀,hx₀⟩ := hne
  let e := b.equivFun.toContinuousLinearEquiv
  let O := e.symm ⁻¹' U
  have hO : IsOpen O := hU.preimage e.symm.continuous
  have h₀ : e x₀ ∈ O := by simpa [O] using hx₀
  obtain ⟨ε,hε,hball⟩ := (Metric.isOpen_iff.mp hO) (e x₀) h₀
  let S (i : ι) := ball (e x₀ i) ε
  have hS (i : ι) : (S i).Infinite := by
    change (ball (e x₀ i) ε).Infinite
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  have hbox : Set.pi univ S ⊆ O := by simpa only [ball_pi _ hε,S] using hball
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun i => φ '' S i) (fun i => (hS i).image hφ.injOn)
  intro z hz
  choose a ha hza using (fun i : ι => hz i (mem_univ i))
  have haO : a ∈ O := hbox (fun i _ => ha i)
  have hz' : (fun i => φ (a i)) = z := funext hza
  rw [← hz',map_zero]
  have he : (fun i => φ (b.repr (e.symm a) i)) = fun i => φ (a i) := by
    funext i
    exact congrArg (fun v : ι → ℝ => φ (v i)) (e.apply_symm_apply a)
  simpa only [he] using h (e.symm a) haO

/-- The product imposes all of the finitely many conditions at one real
point, including the case of an empty list of conditions. -/
theorem exists_simultaneous_nonzero_on_real_open {J : Type*} (F : Finset J)
    (b : Basis ι ℝ E) (φ : ℝ →+* K) (hφ : Function.Injective φ)
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty)
    (p : J → MvPolynomial ι K) (hp : ∀ j ∈ F, p j ≠ 0) :
    ∃ x ∈ U, ∀ j ∈ F, MvPolynomial.eval (fun i => φ (b.repr x i)) (p j) ≠ 0 := by
  obtain ⟨x,hx,he⟩ := exists_nonzero_polynomial_on_real_open b φ hφ U hU hne (∏ j ∈ F, p j)
    (Finset.prod_ne_zero_iff.mpr hp)
  rw [map_prod] at he
  exact ⟨x,hx,Finset.prod_ne_zero_iff.mp he⟩

theorem realPolynomial_nonzero_dense (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    Dense {x : ι → ℝ | MvPolynomial.eval x p ≠ 0} := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x,hx,hp'⟩ := exists_nonzero_polynomial_on_real_open (Pi.basisFun ℝ ι)
    (RingHom.id ℝ) Function.injective_id U hU hne p hp
  refine ⟨x,hx,?_⟩
  change MvPolynomial.eval x p ≠ 0
  simpa only [Pi.basisFun_repr,RingHom.id_apply] using hp'

end PolynomialIdentity

section Grassmann

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

abbrev GraphCoordinate (D W : Submodule ℝ A) := Fin (finrank ℝ (D →L[ℝ] W))

def graphCoordinateBasis (D W : Submodule ℝ A) : Basis (GraphCoordinate D W) ℝ (D →L[ℝ] W) :=
  Module.finBasis ℝ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Complex polynomial nonvanishing is achieved at real graph parameters
inside any given definite real chart. -/
theorem exists_complex_polynomial_election_on_definite_chart
    (Q : QuadraticForm ℝ A) (s : ℝ) (D W : Submodule ℝ A) (h : IsCompl D W)
    (hD : ∀ x ∈ D, x ≠ 0 → 0 < s*Q x) {J : Type*} (F : Finset J)
    (p : J → MvPolynomial (GraphCoordinate D W) ℂ) (hp : ∀ j ∈ F, p j ≠ 0) :
    ∃ L : D →L[ℝ] W, (∀ x ∈ testPlaneGraph D W L, x ≠ 0 → 0 < s*Q x) ∧
      ∀ j ∈ F, MvPolynomial.eval (fun i => ((graphCoordinateBasis D W).repr L i : ℂ)) (p j) ≠ 0 := by
  let U : Set (D →L[ℝ] W) := {L | ∀ x ∈ testPlaneGraph D W L, x ≠ 0 → 0 < s*Q x}
  have hU : U.Nonempty := by
    refine ⟨0,?_⟩
    change ∀ x ∈ testPlaneGraph D W 0, x ≠ 0 → 0 < s*Q x
    rw [testPlaneGraph_zero]
    exact hD
  have hO : IsOpen U := isOpen_definite_graphs Q s D W h
  obtain ⟨L,hL,hpL⟩ := exists_simultaneous_nonzero_on_real_open
    (E := D →L[ℝ] W) (ι := GraphCoordinate D W) (K := ℂ)
    F (graphCoordinateBasis D W) Complex.ofRealHom Complex.ofReal_injective U hO hU p hp
  exact ⟨L,hL,hpL⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem exists_real_polynomial_election_on_definite_chart
    (Q : QuadraticForm ℝ A) (s : ℝ) (D W : Submodule ℝ A) (h : IsCompl D W)
    (hD : ∀ x ∈ D, x ≠ 0 → 0 < s*Q x) {J : Type*} (F : Finset J)
    (p : J → MvPolynomial (GraphCoordinate D W) ℝ) (hp : ∀ j ∈ F, p j ≠ 0) :
    ∃ L : D →L[ℝ] W, (∀ x ∈ testPlaneGraph D W L, x ≠ 0 → 0 < s*Q x) ∧
      ∀ j ∈ F, MvPolynomial.eval ((graphCoordinateBasis D W).repr L) (p j) ≠ 0 := by
  let U : Set (D →L[ℝ] W) := {L | ∀ x ∈ testPlaneGraph D W L, x ≠ 0 → 0 < s*Q x}
  have hU : U.Nonempty := by
    refine ⟨0,?_⟩
    change ∀ x ∈ testPlaneGraph D W 0, x ≠ 0 → 0 < s*Q x
    rw [testPlaneGraph_zero]
    exact hD
  have hO : IsOpen U := isOpen_definite_graphs Q s D W h
  obtain ⟨L,hL,hpL⟩ := exists_simultaneous_nonzero_on_real_open
    (E := D →L[ℝ] W) (ι := GraphCoordinate D W) (K := ℝ)
    F (graphCoordinateBasis D W) (RingHom.id ℝ) Function.injective_id U hO hU p hp
  exact ⟨L,hL,hpL⟩

variable {I J : Type*} (D W : Submodule ℝ A) (B : A →ₗ[ℝ] Matrix I J ℝ) (u : D)

private def pencilEntryLinear (i : I) (j : J) : (D →L[ℝ] W) →ₗ[ℝ] ℝ where
  toFun L := B (L u : A) i j
  map_add' L M := congrArg (fun Z : Matrix I J ℝ => Z i j) (map_add B (L u : A) (M u : A))
  map_smul' t L := congrArg (fun Z : Matrix I J ℝ => Z i j) (map_smul B t (L u : A))

/-- Each entry is affine in the graph coordinates; the constant is the
pencil evaluated on the original plane and each coefficient is a pencil
evaluation on the complementary part of a real graph-basis vector. -/
def graphPencilEntry (i : I) (j : J) : MvPolynomial (GraphCoordinate D W) ℝ :=
  MvPolynomial.C (B u i j) + ∑ k, MvPolynomial.X k *
    MvPolynomial.C (pencilEntryLinear D W B u i j (graphCoordinateBasis D W k))

theorem graphPencilEntry_eval (L : D →L[ℝ] W) (i : I) (j : J) :
    MvPolynomial.eval ((graphCoordinateBasis D W).repr L) (graphPencilEntry D W B u i j) =
      B (testPlaneGraphLift D W L u) i j := by
  let b := graphCoordinateBasis D W
  let e := pencilEntryLinear D W B u i j
  change MvPolynomial.eval (b.repr L) (MvPolynomial.C (B u i j) + ∑ k,
    MvPolynomial.X k * MvPolynomial.C (e (b k))) = B ((u : A)+(L u : A)) i j
  rw [map_add]
  simp only [MvPolynomial.eval_C,map_sum,map_mul,MvPolynomial.eval_X]
  rw [map_add]
  change B u i j + (∑ k, b.repr L k * e (b k)) = B u i j + e L
  congr 1
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg e (b.sum_repr L)

def graphPencilMinor {r : ℕ} (row : Fin r → I) (col : Fin r → J) :
    MvPolynomial (GraphCoordinate D W) ℝ :=
  Matrix.det (Matrix.of fun i j : Fin r => graphPencilEntry D W B u (row i) (col j))

theorem graphPencilMinor_eval (L : D →L[ℝ] W) {r : ℕ} (row : Fin r → I) (col : Fin r → J) :
    MvPolynomial.eval ((graphCoordinateBasis D W).repr L) (graphPencilMinor D W B u row col) =
      ((B (testPlaneGraphLift D W L u)).submatrix row col).det := by
  unfold graphPencilMinor
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact graphPencilEntry_eval D W B u L (row i) (col j)

/-- The extension of the actual pencil on a graph vector to complex graph
coordinates, in the same finite real basis used for the minor polynomials. -/
def complexGraphPencilMatrix (z : GraphCoordinate D W → ℂ) : Matrix I J ℂ :=
  fun i j => (B u i j : ℂ) + ∑ k, z k * (B ((graphCoordinateBasis D W k u : W) : A) i j : ℂ)

theorem graphPencilEntry_eval_complex (z : GraphCoordinate D W → ℂ) (i : I) (j : J) :
    MvPolynomial.eval₂Hom Complex.ofRealHom z (graphPencilEntry D W B u i j) =
      complexGraphPencilMatrix D W B u z i j := by
  simp [graphPencilEntry,complexGraphPencilMatrix,pencilEntryLinear,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C] <;> rfl

theorem graphPencilMinor_eval_complex (z : GraphCoordinate D W → ℂ) {r : ℕ}
    (row : Fin r → I) (col : Fin r → J) :
    MvPolynomial.eval₂Hom Complex.ofRealHom z (graphPencilMinor D W B u row col) =
      ((complexGraphPencilMatrix D W B u z).submatrix row col).det := by
  unfold graphPencilMinor
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact graphPencilEntry_eval_complex D W B u z (row i) (col j)

theorem complexGraphPencilMatrix_real (L : D →L[ℝ] W) :
    complexGraphPencilMatrix D W B u (fun i => ((graphCoordinateBasis D W).repr L i : ℂ)) =
      (B (testPlaneGraphLift D W L u)).map Complex.ofReal := by
  ext i j
  rw [← graphPencilEntry_eval_complex]
  change MvPolynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom ∘ (graphCoordinateBasis D W).repr L)
    (graphPencilEntry D W B u i j) = Complex.ofRealHom (B (testPlaneGraphLift D W L u) i j)
  rw [← MvPolynomial.eval₂_comp,graphPencilEntry_eval]

/-- Each nominated minor may have its own rank, row set, column set and
test vector. Witnesses at different parameters suffice to choose one
parameter, in the definite chart, where every nominated minor survives. -/
theorem exists_definite_graph_with_pencil_minors (Q : QuadraticForm ℝ A) (s : ℝ)
    (h : IsCompl D W) (hD : ∀ x ∈ D, x ≠ 0 → 0 < s*Q x)
    {T : Type*} (F : Finset T) (u : T → D) (r : T → ℕ)
    (row : (t : T) → Fin (r t) → I) (col : (t : T) → Fin (r t) → J)
    (hwitness : ∀ t ∈ F, ∃ L : D →L[ℝ] W,
      ((B (testPlaneGraphLift D W L (u t))).submatrix (row t) (col t)).det ≠ 0) :
    ∃ L : D →L[ℝ] W, (∀ x ∈ testPlaneGraph D W L, x ≠ 0 → 0 < s*Q x) ∧
      ∀ t ∈ F, ((B (testPlaneGraphLift D W L (u t))).submatrix (row t) (col t)).det ≠ 0 := by
  let p (t : T) := graphPencilMinor D W B (u t) (row t) (col t)
  have hp (t : T) (ht : t ∈ F) : p t ≠ 0 := by
    obtain ⟨L,hL⟩ := hwitness t ht
    intro he
    apply hL
    rw [← graphPencilMinor_eval D W B (u t) L]
    change MvPolynomial.eval _ (p t) = 0
    rw [he,map_zero]
  obtain ⟨L,hL,he⟩ := exists_real_polynomial_election_on_definite_chart Q s D W h hD F p hp
  exact ⟨L,hL,fun t ht => by simpa only [p,graphPencilMinor_eval] using he t ht⟩

/-- Individual witnesses on the complexified chart suffice to obtain a
single real definite graph satisfying all actual rank-minor tests. -/
theorem exists_definite_graph_of_complex_minor_witnesses (Q : QuadraticForm ℝ A) (s : ℝ)
    (h : IsCompl D W) (hD : ∀ x ∈ D, x ≠ 0 → 0 < s*Q x)
    {T : Type*} (F : Finset T) (u : T → D) (r : T → ℕ)
    (row : (t : T) → Fin (r t) → I) (col : (t : T) → Fin (r t) → J)
    (hwitness : ∀ t ∈ F, ∃ z : GraphCoordinate D W → ℂ,
      ((complexGraphPencilMatrix D W B (u t) z).submatrix (row t) (col t)).det ≠ 0) :
    ∃ L : D →L[ℝ] W, (∀ x ∈ testPlaneGraph D W L, x ≠ 0 → 0 < s*Q x) ∧
      ∀ t ∈ F, ((B (testPlaneGraphLift D W L (u t))).submatrix (row t) (col t)).det ≠ 0 := by
  let p (t : T) := graphPencilMinor D W B (u t) (row t) (col t)
  have hp (t : T) (ht : t ∈ F) : p t ≠ 0 := by
    obtain ⟨z,hz⟩ := hwitness t ht
    intro he
    apply hz
    rw [← graphPencilMinor_eval_complex D W B (u t) z]
    change MvPolynomial.eval₂Hom Complex.ofRealHom z (p t) = 0
    rw [he,map_zero]
  obtain ⟨L,hL,he⟩ := exists_real_polynomial_election_on_definite_chart Q s D W h hD F p hp
  exact ⟨L,hL,fun t ht => by simpa only [p,graphPencilMinor_eval] using he t ht⟩

end Grassmann

end CriticalEmbedding.SignedPencils.P03
