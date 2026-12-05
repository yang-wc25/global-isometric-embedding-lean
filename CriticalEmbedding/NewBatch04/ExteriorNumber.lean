module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! The exterior number operator in the polynomial Koszul complex of lines 1740–1759. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

abbrev ExteriorFiber (m : ℕ) := ExteriorAlgebra ℂ (Fin m → ℂ)

variable {m : ℕ}

/-- The actual coordinate vector of the finite complex vector space. -/
def exteriorCoord (j : Fin m) : Fin m → ℂ := Pi.single j 1

/-- Creation by left exterior multiplication by the specified coordinate vector. -/
def exteriorCreate (j : Fin m) : ExteriorFiber m →ₗ[ℂ] ExteriorFiber m :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (exteriorCoord j))

/-- Contraction by the coordinate dual, in the zero-form Clifford realization. -/
def exteriorContract (j : Fin m) : ExteriorFiber m →ₗ[ℂ] ExteriorFiber m :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j)

theorem exteriorContract_anticommute (i j : Fin m) (ω : ExteriorFiber m) :
    exteriorContract i (exteriorContract j ω) = -(exteriorContract j (exteriorContract i ω)) :=
  CliffordAlgebra.contractLeft_comm _ _ _

theorem exteriorContract_square (i : Fin m) (ω : ExteriorFiber m) :
    exteriorContract i (exteriorContract i ω) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

theorem exteriorContract_create (i j : Fin m) (ω : ExteriorFiber m) :
    exteriorContract i (exteriorCreate j ω) + exteriorCreate j (exteriorContract i ω) =
      if i = j then ω else 0 := by
  have hcar : exteriorContract i (exteriorCreate j ω) =
      exteriorCoord j i • ω - exteriorCreate j (exteriorContract i ω) :=
    CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ (Fin m → ℂ)))
      (LinearMap.proj i) (exteriorCoord j) ω
  rw [hcar, sub_add_cancel]
  by_cases h : i = j <;> simp [h, exteriorCoord]

def exteriorNumber (m : ℕ) : ExteriorFiber m →ₗ[ℂ] ExteriorFiber m :=
  ∑ j, (exteriorCreate j).comp (exteriorContract j)

theorem exteriorNumber_apply (ω : ExteriorFiber m) :
    exteriorNumber m ω = ∑ j, exteriorCreate j (exteriorContract j ω) := by
  simp [exteriorNumber]

theorem exteriorNumber_one (m : ℕ) : exteriorNumber m 1 = 0 := by
  rw [exteriorNumber_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hj : exteriorContract j (1 : ExteriorFiber m) = 0 :=
    CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (d := LinearMap.proj j)
  rw [hj, map_zero]

/-- Creation by any vector raises the number by one. No basis assumption is made on the vector. -/
theorem exteriorNumber_wedge (v : Fin m → ℂ) (ω : ExteriorFiber m) :
    exteriorNumber m (ExteriorAlgebra.ι ℂ v * ω) =
      ExteriorAlgebra.ι ℂ v * ω + ExteriorAlgebra.ι ℂ v * exteriorNumber m ω := by
  let G (j : Fin m) := ExteriorAlgebra.ι ℂ (exteriorCoord j)
  let V := ExteriorAlgebra.ι ℂ v
  have hstep (j : Fin m) : exteriorCreate j (exteriorContract j (V * ω)) =
      ((v j) • G j) * ω + V * exteriorCreate j (exteriorContract j ω) := by
    have hanti : G j * V = -(V * G j) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    change G j * CliffordAlgebra.contractLeft (LinearMap.proj j) (CliffordAlgebra.ι 0 v * ω) =
      ((v j) • G j) * ω + V * (G j * exteriorContract j ω)
    rw [CliffordAlgebra.contractLeft_ι_mul]
    change G j * ((v j) • ω - V * exteriorContract j ω) = _
    rw [mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hanti, neg_mul, sub_neg_eq_add,
      mul_assoc]
  have hcoord : ∑ j, v j • exteriorCoord j = v := by
    funext i
    simp [Finset.sum_apply, exteriorCoord, Pi.single_apply]
  have hgen : ∑ j, v j • G j = V := by
    change ∑ j, v j • ExteriorAlgebra.ι ℂ (exteriorCoord j) = ExteriorAlgebra.ι ℂ v
    simp_rw [← map_smul]
    rw [← map_sum, hcoord]
  change exteriorNumber m (V * ω) = V * ω + V * exteriorNumber m ω
  rw [exteriorNumber_apply, exteriorNumber_apply]
  simp_rw [hstep]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hgen, Finset.mul_sum]

/-- The number operator acts by `q` on every genuine exterior q-fold product. -/
theorem exteriorNumber_blade (q : ℕ) (v : Fin q → (Fin m → ℂ)) :
    exteriorNumber m (ExteriorAlgebra.ιMulti ℂ q v) = (q : ℂ) • ExteriorAlgebra.ιMulti ℂ q v := by
  induction q with
  | zero => simp [exteriorNumber_one]
  | succ q ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, exteriorNumber_wedge, ih]
    rw [mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]

/-- Since actual q-blades span the qth exterior power, the number identity holds on it. -/
theorem exteriorNumber_homogeneous (q : ℕ) (ω : ExteriorFiber m)
    (hω : ω ∈ ExteriorAlgebra.exteriorPower ℂ q (Fin m → ℂ)) : exteriorNumber m ω = (q : ℂ) • ω := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact exteriorNumber_blade q v
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

/-- An ordered coordinate blade, including empty and repeated-coordinate words. -/
def coordinateBlade (m : ℕ) : List (Fin m) → ExteriorFiber m
  | [] => 1
  | j :: l => exteriorCreate j (coordinateBlade m l)

theorem exteriorNumber_coordinateBlade (l : List (Fin m)) :
    exteriorNumber m (coordinateBlade m l) = (l.length : ℂ) • coordinateBlade m l := by
  induction l with
  | nil => simp [coordinateBlade, exteriorNumber_one]
  | cons j l ih =>
    change exteriorNumber m (ExteriorAlgebra.ι ℂ (exteriorCoord j) * coordinateBlade m l) =
      ((j :: l).length : ℂ) • (ExteriorAlgebra.ι ℂ (exteriorCoord j) * coordinateBlade m l)
    rw [exteriorNumber_wedge, ih, mul_smul_comm, List.length_cons, Nat.cast_succ, add_smul,
      one_smul, add_comm]

end CriticalEmbedding.NewBatch04
