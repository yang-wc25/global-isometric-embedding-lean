import CriticalEmbedding.SignedPencils.P03.DefinitePolynomialElection
import CriticalEmbedding.SignedPencils.P03.NormalizedCubicFrames
import CriticalEmbedding.SignedPencils.P03.WeakKernelStratum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Real right pairs for the masked cubic readings

At a real mark the dependence of a cubic entry on the chosen right vector
is linear. We extend this actual functional to the complexified right
space. A full minor there gives a real polynomial which is nonzero on a
dense set of pairs. Taking that set inside the open set of independent
quotient weak readings elects one pair with both properties.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch TensorProduct Metric
open scoped BigOperators TensorProduct InnerProductSpace

section CubicColumn

variable {X J κ : Type*} [AddCommGroup X] [Module ℝ X]

abbrev CubicRow (κ : Type*) := Fin 2 × κ × κ

/-- A row of the masked real column, as a functional on the right space. -/
def cubicRowLinear (R : Submodule ℝ X) (Q : κ → LinearMap.BilinForm ℝ X)
    (β : J → X) (mask : J → ℝ) (j : J) (i : CubicRow κ) : R →ₗ[ℝ] ℝ :=
  (mask j * Q i.2.2 (β j) (β j)) • ((Q i.2.1 (β j)).comp R.subtype)

theorem cubicRowLinear_apply (R : Submodule ℝ X) (Q : κ → LinearMap.BilinForm ℝ X)
    (β : J → X) (mask : J → ℝ) (j : J) (i : CubicRow κ) (b : Fin 2 → R) :
    cubicRowLinear R Q β mask j i (b i.1) =
      (mask j • markedCubicColumn Q (fun ν => (b ν : X)) (β j)) i.1 i.2.1 i.2.2 := by
  change (mask j * Q i.2.2 (β j) (β j)) * Q i.2.1 (β j) (b i.1) =
    mask j * (Q i.2.1 (β j) (b i.1) * Q i.2.2 (β j) (β j))
  ring

/-- Scalar extension followed by the canonical right unit of the tensor product. -/
def complexCubicFunctional {R : Type*} [AddCommGroup R] [Module ℝ R] (F : R →ₗ[ℝ] ℝ) :
    (ℂ ⊗[ℝ] R) →ₗ[ℂ] ℂ :=
  (AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap.comp (F.baseChange ℂ)

@[simp] theorem complexCubicFunctional_one_tmul {R : Type*} [AddCommGroup R] [Module ℝ R]
    (F : R →ₗ[ℝ] ℝ) (x : R) :
    complexCubicFunctional F (1 ⊗ₜ[ℝ] x) = (F x : ℂ) := by
  simp [complexCubicFunctional, AlgebraTensorModule.rid_tmul, Algebra.smul_def]

/-- The complex column uses the same real mask, position, stresses and label. -/
def complexMaskedCubicColumn (R : Submodule ℝ X) (Q : κ → LinearMap.BilinForm ℝ X)
    (β : J → X) (mask : J → ℝ) (z : Fin 2 → ℂ ⊗[ℝ] R) (j : J) : CubicRow κ → ℂ :=
  fun i => complexCubicFunctional (cubicRowLinear R Q β mask j i) (z i.1)

theorem complexMaskedCubicColumn_real (R : Submodule ℝ X) (Q : κ → LinearMap.BilinForm ℝ X)
    (β : J → X) (mask : J → ℝ) (b : Fin 2 → R) (j : J) (i : CubicRow κ) :
    complexMaskedCubicColumn R Q β mask (fun ν => 1 ⊗ₜ[ℝ] b ν) j i =
      ((mask j • markedCubicColumn Q (fun ν => (b ν : X)) (β j)) i.1 i.2.1 i.2.2 : ℂ) := by
  rw [complexMaskedCubicColumn, complexCubicFunctional_one_tmul, cubicRowLinear_apply]

end CubicColumn

section Coordinates

variable {R : Type*} [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]

abbrev RightPairCoordinate (R : Type*) [AddCommGroup R] [Module ℝ R] :=
  Fin 2 × Fin (finrank ℝ R)

def rightPairOfCoordinates (x : RightPairCoordinate R → ℝ) (ν : Fin 2) : R :=
  ∑ k, x (ν,k) • finBasis ℝ R k

def coordinatesOfRightPair (b : Fin 2 → R) : RightPairCoordinate R → ℝ :=
  fun i => (finBasis ℝ R).repr (b i.1) i.2

@[simp] theorem rightPairOfCoordinates_repr (b : Fin 2 → R) (ν : Fin 2) :
    rightPairOfCoordinates (coordinatesOfRightPair b) ν = b ν :=
  (finBasis ℝ R).sum_repr (b ν)

def complexRightPairCoordinates (z : Fin 2 → ℂ ⊗[ℝ] R) : RightPairCoordinate R → ℂ :=
  fun i => ((finBasis ℝ R).baseChange ℂ).repr (z i.1) i.2

def cubicEntryPolynomial (F : R →ₗ[ℝ] ℝ) (ν : Fin 2) :
    MvPolynomial (RightPairCoordinate R) ℝ :=
  ∑ k, MvPolynomial.X (ν,k) * MvPolynomial.C (F (finBasis ℝ R k))

theorem cubicEntryPolynomial_eval (F : R →ₗ[ℝ] ℝ) (ν : Fin 2)
    (x : RightPairCoordinate R → ℝ) :
    MvPolynomial.eval x (cubicEntryPolynomial F ν) = F (rightPairOfCoordinates x ν) := by
  simp [cubicEntryPolynomial,rightPairOfCoordinates,smul_eq_mul]

theorem cubicEntryPolynomial_eval_complex (F : R →ₗ[ℝ] ℝ) (ν : Fin 2)
    (z : Fin 2 → ℂ ⊗[ℝ] R) :
    MvPolynomial.eval₂Hom Complex.ofRealHom (complexRightPairCoordinates z)
      (cubicEntryPolynomial F ν) = complexCubicFunctional F (z ν) := by
  have h := congrArg (complexCubicFunctional F) (((finBasis ℝ R).baseChange ℂ).sum_repr (z ν))
  simpa [cubicEntryPolynomial,complexRightPairCoordinates,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,Basis.baseChange_apply,smul_eq_mul] using h

end Coordinates

section FullMinor

variable {X J κ : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [Fintype κ] [DecidableEq κ]
    (R : Submodule ℝ X) (Q : κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)

/-- The polynomial is the determinant of selected actual columns, with all
two-position matrix rows retained. -/
def maskedCubicMinor (σ : CubicRow κ → J) : MvPolynomial (RightPairCoordinate R) ℝ :=
  Matrix.det (Matrix.of (fun i k : CubicRow κ =>
    cubicEntryPolynomial (cubicRowLinear R Q β mask (σ k) i) i.1))

theorem maskedCubicMinor_eval_complex (σ : CubicRow κ → J) (z : Fin 2 → ℂ ⊗[ℝ] R) :
    MvPolynomial.eval₂Hom Complex.ofRealHom (complexRightPairCoordinates z)
      (maskedCubicMinor R Q β mask σ) =
        Matrix.det (Matrix.of (fun i k : CubicRow κ =>
          complexMaskedCubicColumn R Q β mask z (σ k) i)) := by
  unfold maskedCubicMinor
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i k
  exact cubicEntryPolynomial_eval_complex _ _ _

theorem maskedCubicMinor_eval_real (σ : CubicRow κ → J) (x : RightPairCoordinate R → ℝ) :
    MvPolynomial.eval x (maskedCubicMinor R Q β mask σ) =
      Matrix.det (Matrix.of (fun i k : CubicRow κ =>
        (mask (σ k) • markedCubicColumn Q (fun ν => (rightPairOfCoordinates (R := R) x ν : X))
          (β (σ k))) i.1 i.2.1 i.2.2)) := by
  unfold maskedCubicMinor
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i k
  exact (cubicEntryPolynomial_eval _ _ _).trans
    (cubicRowLinear_apply R Q β mask (σ k) i (rightPairOfCoordinates (R := R) x))

private theorem exists_column_minor {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (col : J → I → K) (hfull : span K (range col) = ⊤) :
    ∃ σ : I → J, (Matrix.det (Matrix.of (fun i k : I => col (σ k) i))) ≠ 0 := by
  classical
  obtain ⟨v,hv,_hspan,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range col)
  have hc : Fintype.card I = finrank K (span K (range col)) := by
    rw [hfull,finrank_top,Module.finrank_pi]
  let e : I ≃ Fin (finrank K (span K (range col))) := Fintype.equivFinOfCardEq hc
  choose label hlabel using hv
  let M : Matrix I I K := fun i k => col (label (e k)) i
  have hM : LinearIndependent K M.col := by
    change LinearIndependent K (fun k => col (label (e k)))
    simpa only [hlabel,Function.comp_def] using hi.comp e e.injective
  exact ⟨label ∘ e, isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_col_iff_isUnit.mp hM))⟩

theorem exists_nonzero_maskedCubicMinor (z : Fin 2 → ℂ ⊗[ℝ] R)
    (hz : span ℂ (range (complexMaskedCubicColumn R Q β mask z)) = ⊤) :
    ∃ σ : CubicRow κ → J, maskedCubicMinor R Q β mask σ ≠ 0 := by
  obtain ⟨σ,hσ⟩ := exists_column_minor (complexMaskedCubicColumn R Q β mask z) hz
  refine ⟨σ,fun h => hσ ?_⟩
  rw [← maskedCubicMinor_eval_complex R Q β mask, h, map_zero]

private theorem maskedCubicColumns_span_of_minor (σ : CubicRow κ → J)
    (x : RightPairCoordinate R → ℝ) (hx : MvPolynomial.eval x (maskedCubicMinor R Q β mask σ) ≠ 0) :
    span ℝ (range (fun j => mask j • markedCubicColumn Q
      (fun ν => (rightPairOfCoordinates (R := R) x ν : X)) (β j))) = ⊤ := by
  classical
  let col (j : J) := mask j • markedCubicColumn Q
    (fun ν => (rightPairOfCoordinates (R := R) x ν : X)) (β j)
  let M : Matrix (CubicRow κ) (CubicRow κ) ℝ := Matrix.of (fun i k => col (σ k) i.1 i.2.1 i.2.2)
  have hM : M.det ≠ 0 := by
    rw [maskedCubicMinor_eval_real] at hx
    exact hx
  have honto : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr
      (isUnit_iff_ne_zero.mpr hM))
  apply top_unique
  intro y _
  obtain ⟨v,hv⟩ := honto (fun i : CubicRow κ => y i.1 i.2.1 i.2.2)
  have he : ∑ k, v k • col (σ k) = y := by
    funext ν c a
    have h := congrFun hv (ν,c,a)
    simpa [M,Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.sum_apply,mul_comm] using h
  rw [← he]
  exact sum_mem fun k _ => smul_mem _ _ (subset_span ⟨σ k,rfl⟩)

/-- Full discrete span on the complexified right space gives full span on
a dense set in the original real pair space. -/
theorem dense_real_full_cubic_pairs (z : Fin 2 → ℂ ⊗[ℝ] R)
    (hz : span ℂ (range (complexMaskedCubicColumn R Q β mask z)) = ⊤) :
    Dense {x : RightPairCoordinate R → ℝ | span ℝ (range (fun j =>
      mask j • markedCubicColumn Q (fun ν => (rightPairOfCoordinates (R := R) x ν : X)) (β j))) = ⊤} := by
  classical
  obtain ⟨σ,hσ⟩ := exists_nonzero_maskedCubicMinor R Q β mask z hz
  exact (realPolynomial_nonzero_dense _ hσ).mono
    (fun x hx => maskedCubicColumns_span_of_minor R Q β mask σ x hx)

/-- The all-pairs bad condition in a fixed real frame can be tested by
polynomial identities. The converse takes the complexification of the
same real pair obtained from a nonzero polynomial. -/
theorem exists_complex_cubic_pair_iff_nonzero_minor :
    (∃ z : Fin 2 → ℂ ⊗[ℝ] R,
      span ℂ (range (complexMaskedCubicColumn R Q β mask z)) = ⊤) ↔
    ∃ σ : CubicRow κ → J, maskedCubicMinor R Q β mask σ ≠ 0 := by
  classical
  constructor
  · rintro ⟨z,hz⟩
    exact exists_nonzero_maskedCubicMinor R Q β mask z hz
  · rintro ⟨σ,hσ⟩
    let p := maskedCubicMinor R Q β mask σ
    obtain ⟨x,_hx,hn⟩ := dense_iff_inter_open.mp (realPolynomial_nonzero_dense p hσ)
      Set.univ isOpen_univ ⟨0,Set.mem_univ _⟩
    let b := rightPairOfCoordinates (R := R) x
    let z := fun ν => (1 : ℂ) ⊗ₜ[ℝ] b ν
    let col := complexMaskedCubicColumn R Q β mask z
    let A : Matrix (CubicRow κ) (CubicRow κ) ℝ := Matrix.of (fun i k =>
      (mask (σ k) • markedCubicColumn Q (fun ν => (b ν : X)) (β (σ k))) i.1 i.2.1 i.2.2)
    let M : Matrix (CubicRow κ) (CubicRow κ) ℂ := fun i k => col (σ k) i
    have hA : A.det ≠ 0 := by
      change MvPolynomial.eval x (maskedCubicMinor R Q β mask σ) ≠ 0 at hn
      rw [maskedCubicMinor_eval_real] at hn
      exact hn
    have he : M = Complex.ofRealHom.mapMatrix A := by
      ext i k
      exact complexMaskedCubicColumn_real R Q β mask b (σ k) i
    have hM : M.det ≠ 0 := by
      rw [he,← RingHom.map_det]
      intro hz
      apply hA
      exact Complex.ofReal_injective (hz.trans (map_zero Complex.ofRealHom).symm)
    have hi : LinearIndependent ℂ M.col := Matrix.linearIndependent_col_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
    have hm := hi.span_eq_top_of_card_eq_finrank' (by simp)
    refine ⟨z,top_unique ?_⟩
    rw [← hm]
    exact span_mono (fun _ ⟨k,hk⟩ => ⟨σ k,hk⟩)

end FullMinor

section WeakOpen

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {G : Type*} [Fintype G]
    {V : G → Type*} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    [∀ g, FiniteDimensional ℝ (V g)]

private theorem continuous_coordinates_read (L : (g : G) → V g →ₗ[ℝ] H) :
    Continuous (fun x : (g : G) → RightPairCoordinate (V g) → ℝ =>
      fun i : G × Fin 2 =>
        (finBasis ℝ H).equivFun (L i.1 (rightPairOfCoordinates (x i.1) i.2))) := by
  apply continuous_pi
  intro i
  have e : (fun x : (g : G) → RightPairCoordinate (V g) → ℝ =>
      (finBasis ℝ H).equivFun (L i.1 (rightPairOfCoordinates (x i.1) i.2))) =
      fun x => ∑ k, x i.1 (i.2,k) • (finBasis ℝ H).equivFun (L i.1 (finBasis ℝ (V i.1) k)) := by
    funext x
    simp [rightPairOfCoordinates]
  rw [e]
  fun_prop

private theorem isOpen_joint_weak_pairs (L : (g : G) → V g →ₗ[ℝ] H) :
    IsOpen {x : (g : G) → RightPairCoordinate (V g) → ℝ |
      LinearIndependent ℝ (fun i : G × Fin 2 => L i.1 (rightPairOfCoordinates (x i.1) i.2))} := by
  let e := (finBasis ℝ H).equivFun
  have eq : {x : (g : G) → RightPairCoordinate (V g) → ℝ |
      LinearIndependent ℝ (fun i : G × Fin 2 => L i.1 (rightPairOfCoordinates (x i.1) i.2))} =
      (fun x i => e (L i.1 (rightPairOfCoordinates (x i.1) i.2))) ⁻¹'
        {v : G × Fin 2 → Fin (finrank ℝ H) → ℝ | LinearIndependent ℝ v} := by
    ext x
    constructor
    · intro hx
      exact hx.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    · intro hx
      exact LinearIndependent.of_comp e.toLinearMap hx
  rw [eq]
  exact isOpen_setOfPred_linearIndependent.preimage (continuous_coordinates_read L)

private theorem isOpen_two_weak_readings {R : Type*}
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R] (L : R →ₗ[ℝ] H) :
    IsOpen {x : RightPairCoordinate R → ℝ |
      LinearIndependent ℝ (fun ν => L (rightPairOfCoordinates x ν))} := by
  let e := (finBasis ℝ H).equivFun
  let F := fun (x : RightPairCoordinate R → ℝ) (ν : Fin 2) => e (L (rightPairOfCoordinates x ν))
  have hF : Continuous F := by
    apply continuous_pi
    intro ν
    have eq : (fun x => F x ν) = fun x =>
        ∑ k, x (ν,k) • e (L (finBasis ℝ R k)) := by
      funext x
      simp [F,rightPairOfCoordinates]
    rw [eq]
    fun_prop
  have eq : {x : RightPairCoordinate R → ℝ |
      LinearIndependent ℝ (fun ν => L (rightPairOfCoordinates x ν))} =
      F ⁻¹' {v | LinearIndependent ℝ v} := by
    ext x
    constructor
    · intro hx
      exact hx.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    · intro hx
      exact LinearIndependent.of_comp e.toLinearMap hx
  rw [eq]
  exact isOpen_setOfPred_linearIndependent.preimage hF

end WeakOpen

section Election

variable {X E κ J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype κ]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)

/-- The two new real readings survive modulo the earlier span and the same
pair has a full masked cubic minor. -/
theorem exists_real_cubic_pair_with_independent_weak
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : X)
    (Q : κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hrank : 2 ≤ finrank ℝ (S.mkQ.comp (weakReading W C hC u)).range)
    (hcubic : ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C u,
      span ℂ (range (complexMaskedCubicColumn (rightAt W C u) Q β mask z)) = ⊤) :
    ∃ b : Fin 2 → rightAt W C u,
      LinearIndependent ℝ (fun ν => S.mkQ (weakReading W C hC u (b ν))) ∧
      span ℝ (range (fun j => mask j • markedCubicColumn Q (fun ν => (b ν : X)) (β j))) = ⊤ := by
  classical
  let R := rightAt W C u
  let L := S.mkQ.comp (weakReading W C hC u)
  have hdim := quotientWeakReading_finrank W C hC S u
  obtain ⟨b₀,h₀⟩ := exists_independent_weak_readings W C hC S u 2 (by omega)
  obtain ⟨z,hz⟩ := hcubic
  let U := {x : RightPairCoordinate R → ℝ | LinearIndependent ℝ
    (fun ν => L (rightPairOfCoordinates x ν))}
  have hU : IsOpen U := isOpen_two_weak_readings L
  have hne : U.Nonempty := ⟨coordinatesOfRightPair b₀, by
    simpa only [U,L,mem_setOf_eq,rightPairOfCoordinates_repr,LinearMap.comp_apply] using h₀⟩
  obtain ⟨x,hweak,hfull⟩ := dense_iff_inter_open.mp
    (dense_real_full_cubic_pairs R Q β mask z hz) U hU hne
  exact ⟨rightPairOfCoordinates x,hweak,hfull⟩

/-- Append one marked pair to all previously elected readings while keeping
the new group's masked columns spanning. -/
theorem exists_real_cubic_pair_extending_family {ι : Type*} [Fintype ι]
    (old : ι → Module.Dual ℝ E) (hold : LinearIndependent ℝ old) (u : X)
    (Q : κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hrank : 2 ≤ finrank ℝ (((span ℝ (range old)).mkQ.comp (weakReading W C hC u)).range))
    (hcubic : ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C u,
      span ℂ (range (complexMaskedCubicColumn (rightAt W C u) Q β mask z)) = ⊤) :
    ∃ b : Fin 2 → rightAt W C u,
      LinearIndependent ℝ (Sum.elim old (fun ν => weakReading W C hC u (b ν))) ∧
      span ℝ (range (fun j => mask j • markedCubicColumn Q (fun ν => (b ν : X)) (β j))) = ⊤ := by
  obtain ⟨b,hi,hfull⟩ := exists_real_cubic_pair_with_independent_weak W C hC
    (span ℝ (range old)) u Q β mask hrank hcubic
  exact ⟨b,weakReadingFamily_extend W C hC old hold u b hi,hfull⟩

variable {G : Type*} [Fintype G]

/-- A jointly independent weak-only family gives an open product
neighborhood. Each group's complex cubic witness can be realized in
its respective factor of that very neighborhood. -/
theorem exists_joint_real_cubic_pairs
    (u : G → X) (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : ∃ b : (g : G) → Fin 2 → rightAt W C (u g), LinearIndependent ℝ
      (fun i : G × Fin 2 => weakReading W C hC (u i.1) (b i.1 i.2)))
    (hcubic : ∀ g, ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C (u g),
      span ℂ (range (complexMaskedCubicColumn (rightAt W C (u g)) (Q g) β mask z)) = ⊤) :
    ∃ b : (g : G) → Fin 2 → rightAt W C (u g),
      LinearIndependent ℝ (fun i : G × Fin 2 => weakReading W C hC (u i.1) (b i.1 i.2)) ∧
      ∀ g, span ℝ (range (fun j => mask j • markedCubicColumn (Q g)
        (fun ν => (b g ν : X)) (β j))) = ⊤ := by
  classical
  obtain ⟨b₀,h₀⟩ := hweak
  let V (g : G) := rightAt W C (u g)
  let x₀ := fun g => coordinatesOfRightPair (b₀ g)
  let U := {x : (g : G) → RightPairCoordinate (V g) → ℝ | LinearIndependent ℝ (fun i : G × Fin 2 =>
    weakReading W C hC (u i.1) (rightPairOfCoordinates (x i.1) i.2))}
  have hU : IsOpen U := isOpen_joint_weak_pairs (fun g => weakReading W C hC (u g))
  have hx₀ : x₀ ∈ U := by
    change LinearIndependent ℝ (fun i : G × Fin 2 =>
      weakReading W C hC (u i.1)
        (rightPairOfCoordinates (R := V i.1) (coordinatesOfRightPair (b₀ i.1)) i.2))
    simpa only [rightPairOfCoordinates_repr] using h₀
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hchoose (g : G) : ∃ x ∈ ball (x₀ g) ε,
      span ℝ (range (fun j => mask j • markedCubicColumn (Q g)
        (fun ν => (rightPairOfCoordinates (R := V g) x ν : X)) (β j))) = ⊤ := by
    obtain ⟨z,hz⟩ := hcubic g
    exact dense_iff_inter_open.mp (dense_real_full_cubic_pairs (V g) (Q g) β mask z hz)
      _ isOpen_ball ⟨x₀ g,mem_ball_self hε⟩
  choose x hx hspan using hchoose
  have hxU : x ∈ U := hball (by
    rw [ball_pi x₀ hε]
    exact fun g _ => hx g)
  exact ⟨fun g => rightPairOfCoordinates (x g),hxU,hspan⟩

end Election

section PhysicalNormalization

variable {X E N G J κ : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Fintype G] [Fintype J] [Fintype κ]

/-- Normalize the actual elected real family with its full physical Gram.
Each mark, right kernel, stress, discrete direction and mask is retained
through the reframe. -/
theorem exists_normalized_real_cubic_frames
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (u : G → X) (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : ∃ b : (g : G) → Fin 2 → rightAt W C (u g), LinearIndependent ℝ
      (fun i : G × Fin 2 => weakReading W C hC (u i.1) (b i.1 i.2)))
    (hcubic : ∀ g, ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C (u g),
      span ℂ (range (complexMaskedCubicColumn (rightAt W C (u g)) (Q g) β mask z)) = ⊤)
    (B : W →ₗ[ℝ] N) (P : (g : G) → rightAt W C (u g) →ₗ[ℝ] N)
    (he : ∀ g (b : rightAt W C (u g)) q, ⟪P g b,B q⟫_ℝ =
      (q : LinearMap.BilinForm ℝ X) (u g) b) :
    ∃ v : (g : G) → Fin 2 → rightAt W C (u g),
      (∀ g, Orthonormal ℝ (P g ∘ v g)) ∧
      LinearIndependent ℝ (fun i : G × Fin 2 => weakReading W C hC (u i.1) (v i.1 i.2)) ∧
      ∀ g, span ℝ (range (fun j => mask j • markedCubicColumn (Q g)
        (fun ν => (v g ν : X)) (β j))) = ⊤ := by
  obtain ⟨b,hi,hspan⟩ := exists_joint_real_cubic_pairs W C hC u Q β mask hweak hcubic
  obtain ⟨A,hA,hw,hc⟩ := exists_normalized_cubic_frames W C hC u b Q β mask hi hspan B P
    (fun g ν => he g (b g ν))
  exact ⟨fun g => reframe (b g) (A g),hA,hw,hc⟩

end PhysicalNormalization

end CriticalEmbedding.SignedPencils.P03
