module

public import CriticalEmbedding.CompactParametrix.ExteriorHilbert
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The matrix of coordinate contraction on the complex exterior algebra in the blade basis. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.CompactParametrix

variable {m : ℕ}

private abbrev creation (j : Fin m) : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ)))

private abbrev contraction (j : Fin m) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j)

private lemma contract_blade_of_zero_coordinates (j : Fin m) {q : ℕ}
    (v : Fin q → (Fin m → ℂ)) (hv : ∀ i, v i j = 0) :
    contraction j (ExteriorAlgebra.ιMulti ℂ q v) = 0 := by
  induction q with
  | zero => simp [contraction, CliffordAlgebra.contractLeft_one]
  | succ q ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) _
      (CliffordAlgebra.ι _ (v 0) * _) = 0
    rw [CliffordAlgebra.contractLeft_ι_mul]
    change v 0 j • _ - _ * contraction j (ExteriorAlgebra.ιMulti ℂ q (Matrix.vecTail v)) = 0
    rw [hv 0, ih (Matrix.vecTail v) (fun i => hv i.succ), zero_smul, mul_zero, sub_zero]

private lemma contract_blade_of_notMem (j : Fin m) (s : Finset (Fin m)) (hj : j ∉ s) :
    contraction j (exteriorBladeBasis m s) = 0 := by
  let a := Set.powersetCard.ofCard (s := s) rfl
  change contraction j ((Pi.basisFun ℂ (Fin m)).ExteriorAlgebra s) = 0
  rw [ExteriorAlgebra.basis_apply_ofCard _ (s := s) rfl]
  apply contract_blade_of_zero_coordinates
  intro i
  have h : (Set.powersetCard.ofFinEmbEquiv.symm a) i ≠ j := by
    intro h
    apply hj
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem a j).mp ⟨i, h⟩
  change (Pi.basisFun ℂ (Fin m) ((Set.powersetCard.ofFinEmbEquiv.symm a) i)) j = 0
  simp [Pi.basisFun_apply, Ne.symm h]

private lemma blade_singleton (j : Fin m) :
    exteriorBladeBasis m {j} = ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ)) := by
  let a := Set.powersetCard.ofCard (Finset.card_singleton j)
  have h : (Set.powersetCard.ofFinEmbEquiv.symm a) 0 = j := by
    have hmem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem a _).mp ⟨0, rfl⟩
    exact Finset.mem_singleton.mp hmem
  change (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra {j} = _
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton j)]
  change ExteriorAlgebra.ιMulti ℂ 1 ((Pi.basisFun ℂ (Fin m)) ∘
    (Set.powersetCard.ofFinEmbEquiv.symm a)) = _
  simp [ExteriorAlgebra.ιMulti_succ_apply, h]

/-- Multiplication by a coordinate vector kills every blade which already contains it. -/
theorem exteriorCreate_blade_of_mem (j : Fin m) (s : Finset (Fin m)) (hj : j ∈ s) :
    LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))) (exteriorBladeBasis m s) = 0 := by
  let a := Set.powersetCard.ofCard (Finset.card_singleton j)
  let b := Set.powersetCard.ofCard (s := s) rfl
  have h : ¬Disjoint a.val b.val := by simpa [a, b] using hj
  rw [LinearMap.mulLeft_apply, ← blade_singleton]
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin m)) a b h

private lemma create_contract_blade_pair (j : Fin m) (s : Finset (Fin m)) (hj : j ∉ s) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      creation j (exteriorBladeBasis m s) = ε • exteriorBladeBasis m (insert j s) ∧
      contraction j (exteriorBladeBasis m (insert j s)) = ε • exteriorBladeBasis m s := by
  let a := Set.powersetCard.ofCard (Finset.card_singleton j)
  let b := Set.powersetCard.ofCard (s := s) rfl
  have h : Disjoint a.val b.val := by simpa [a, b] using hj
  have hu : (Set.powersetCard.disjUnion h).val = insert j s := by
    simp [Finset.disjUnion_eq_union, a, b]
  have hW : creation j (exteriorBladeBasis m s) =
      (Set.powersetCard.permOfDisjoint h).sign • exteriorBladeBasis m (insert j s) := by
    rw [creation, LinearMap.mulLeft_apply, ← blade_singleton, ← hu]
    exact ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ (Fin m)) a b h
  have hC : contraction j (creation j (exteriorBladeBasis m s)) = exteriorBladeBasis m s := by
    rw [creation, LinearMap.mulLeft_apply]
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) _
      (CliffordAlgebra.ι _ (Pi.single j 1) * _) = _
    rw [CliffordAlgebra.contractLeft_ι_mul]
    change (Pi.single j (1 : ℂ) : Fin m → ℂ) j • _ - _ *
      contraction j (exteriorBladeBasis m s) = _
    simp [contract_blade_of_notMem j s hj]
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint h).sign with hε | hε
  · simp [hε] at hW
    exact ⟨1, Or.inl rfl, by simpa using hW, by simpa [hW] using hC⟩
  · simp only [hε, Units.neg_smul, one_smul] at hW
    refine ⟨-1, Or.inr rfl, by simpa using hW, ?_⟩
    rw [hW, map_neg, neg_eq_iff_eq_neg] at hC
    simpa using hC

/-- In the genuine complex blade basis, coordinate contraction is the conjugate transpose
of left exterior multiplication by the same coordinate vector. -/
theorem exteriorContract_toMatrix_eq_wedge_conjTranspose (j : Fin m) :
    LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j)) =
    (LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m)
      (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))))).conjTranspose := by
  ext s t : 1
  simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply]
  change (exteriorBladeBasis m).repr (contraction j (exteriorBladeBasis m t)) s =
    star ((exteriorBladeBasis m).repr (creation j (exteriorBladeBasis m s)) t)
  by_cases ht : j ∈ t
  · let u := t.erase j
    have hju : j ∉ u := Finset.notMem_erase _ _
    have hut : insert j u = t := Finset.insert_erase ht
    obtain ⟨c, hc, hW, hC⟩ := create_contract_blade_pair j u hju
    rw [hut] at hW hC
    by_cases hsu : s = u
    · subst s
      rcases hc with rfl | rfl <;> simp [hW, hC]
    · have hus := Ne.symm hsu
      by_cases hs : j ∈ s
      · rcases hc with rfl | rfl <;>
          simp [hC, exteriorCreate_blade_of_mem j s hs, hus]
      · have hst : insert j s ≠ t := by
          intro he
          apply hsu
          simpa [u, hs] using congrArg (fun v : Finset (Fin m) => v.erase j) he
        obtain ⟨d, hd, hWs, _⟩ := create_contract_blade_pair j s hs
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
          simp [hC, hWs, hus, hst]
  · rw [contract_blade_of_notMem j t ht]
    by_cases hs : j ∈ s
    · simp [exteriorCreate_blade_of_mem j s hs]
    · have hst : insert j s ≠ t := fun he => ht (he ▸ Finset.mem_insert_self j s)
      obtain ⟨d, hd, hW, _⟩ := create_contract_blade_pair j s hs
      rcases hd with rfl | rfl <;> simp [hW, hst]

end CriticalEmbedding.CompactParametrix
