import CriticalEmbedding.CompactParametrix.ExteriorGrades
import CriticalEmbedding.SignedPencils.P02.ExteriorParitySum

/-! Coordinates for the even and odd representations on the actual exterior powers. -/

noncomputable section

namespace CriticalEmbedding.CompactParametrix

open CriticalEmbedding.SignedPencils

/-- The degrees used by the finite parity representation on the coordinate space. -/
abbrev ExteriorParityDegrees (m : ℕ) (b : Bool) :=
  (Finset.range (Module.finrank ℂ (Fin m → ℂ) + 1)).filter
    (fun q ↦ decide (Even q) = b)

/-- Euclidean coordinates indexed by the blades of the specified parity. -/
abbrev ExteriorParityHilbert (m : ℕ) (b : Bool) :=
  EuclideanSpace ℂ {s : Finset (Fin m) // decide (Even s.card) = b}

/-- Restrict the cardinality-indexed family of all blades to the selected degrees. -/
def exteriorParityBladeIndexEquiv (m : ℕ) (b : Bool) :
    (Σ q : ExteriorParityDegrees m b, Set.powersetCard (Fin m) (q : ℕ)) ≃
      {s : Finset (Fin m) // decide (Even s.card) = b} := by
  let restricted :
      (Σ q : ExteriorParityDegrees m b, Set.powersetCard (Fin m) (q : ℕ)) ≃
        {z : (Σ q : ℕ, Set.powersetCard (Fin m) q) // z.1 ∈ ExteriorParityDegrees m b} :=
    { toFun := fun z ↦ ⟨⟨z.1.val, z.2⟩, z.1.property⟩
      invFun := fun z ↦ ⟨⟨z.val.1, z.property⟩, z.val.2⟩
      left_inv := by rintro ⟨⟨q, hq⟩, s⟩; rfl
      right_inv := by rintro ⟨⟨q, s⟩, hq⟩; rfl }
  refine restricted.trans ((Set.powersetCard.prodEquiv (α := Fin m)).subtypeEquiv ?_)
  rintro ⟨q, s⟩
  change q ∈ ExteriorParityDegrees m b ↔ decide (Even (s : Finset (Fin m)).card) = b
  rw [Set.powersetCard.card_eq]
  have hq : q < Module.finrank ℂ (Fin m → ℂ) + 1 := by
    rw [Module.finrank_fin_fun]
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (s : Finset (Fin m)))
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_range.mpr hq))

/-- Express each actual degree component in its own blade basis and retain its blade index. -/
def exteriorParityEquiv (m : ℕ) (b : Bool) :
    P02.parityExteriorSpace (Fin m → ℂ) b ≃ₗ[ℂ] ExteriorParityHilbert m b :=
  (LinearEquiv.piCongrRight fun q : ExteriorParityDegrees m b ↦
    (exteriorDegreeEquiv m (q : ℕ)).trans
      (WithLp.linearEquiv 2 ℂ (Set.powersetCard (Fin m) (q : ℕ) → ℂ))).trans
    ((LinearEquiv.piCurry ℂ (κ := fun q : ExteriorParityDegrees m b ↦
        Set.powersetCard (Fin m) (q : ℕ)) (fun _ _ ↦ ℂ)).symm.trans
      ((LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) (exteriorParityBladeIndexEquiv m b)).trans
        (WithLp.linearEquiv 2 ℂ _).symm))

/-- The coordinate of a blade equals the corresponding coordinate in its original degree. -/
theorem exteriorParityEquiv_apply (m : ℕ) (b : Bool)
    (x : P02.parityExteriorSpace (Fin m → ℂ) b)
    (q : ExteriorParityDegrees m b) (s : Set.powersetCard (Fin m) (q : ℕ)) :
    exteriorParityEquiv m b x (exteriorParityBladeIndexEquiv m b ⟨q, s⟩) =
      exteriorDegreeEquiv m (q : ℕ) (x q) s := by
  let value (z : Σ k : ExteriorParityDegrees m b, Set.powersetCard (Fin m) (k : ℕ)) :=
    exteriorDegreeEquiv m (z.1 : ℕ) (x z.1) z.2
  change value ((exteriorParityBladeIndexEquiv m b).symm
    (exteriorParityBladeIndexEquiv m b ⟨q, s⟩)) = value ⟨q, s⟩
  rw [Equiv.symm_apply_apply]

end CriticalEmbedding.CompactParametrix
