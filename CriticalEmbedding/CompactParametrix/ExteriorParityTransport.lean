import CriticalEmbedding.CompactParametrix.ExteriorParity

/-! The original even and odd exterior representations included in the full complex exterior Hilbert space. -/

noncomputable section

namespace CriticalEmbedding.CompactParametrix

open CriticalEmbedding.SignedPencils

private theorem extendByZero_at {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (x : EuclideanSpace ℂ I) (i : I) :
    LinearIsometry.piLpExtendByZero 2 ℂ ℂ e x (e i) = x i := by
  change Function.extend e (WithLp.ofLp x) 0 (e i) = x i
  exact e.injective.extend_apply _ _ _

private theorem homogeneous_coordinate {m q : ℕ} (x : ⋀[ℂ]^q (Fin m → ℂ))
    (s : Set.powersetCard (Fin m) q) :
    exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)) (s : Finset (Fin m)) =
      exteriorDegreeEquiv m q x s := by
  rw [← exteriorDegreeInclusion_apply_equiv]
  exact extendByZero_at (I := Set.powersetCard (Fin m) q)
    (Function.Embedding.subtype (Set.powersetCard (Fin m) q)) _ s

private theorem homogeneous_coordinate_zero {m q : ℕ} (x : ⋀[ℂ]^q (Fin m → ℂ))
    (s : Finset (Fin m)) (hs : s.card ≠ q) :
    exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)) s = 0 := by
  rw [← exteriorDegreeInclusion_apply_equiv]
  apply LinearIsometry.piLpExtendByZero_apply_eq_zero
  rintro ⟨t, ht⟩
  exact hs ((congrArg Finset.card ht).symm.trans t.property)

/-- Include the Euclidean parity sector by retaining those same blade coordinates in the full space. -/
def exteriorParityInclusion (m : ℕ) (b : Bool) :
    ExteriorParityHilbert m b →ₗᵢ[ℂ] ExteriorHilbert m :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ
    (Function.Embedding.subtype (fun s : Finset (Fin m) => decide (Even s.card) = b))

/-- In full blade coordinates the parity representation is the sum of the original homogeneous components. -/
theorem exteriorParityInclusion_apply_equiv (m : ℕ) (b : Bool)
    (x : P02.parityExteriorSpace (Fin m → ℂ) b) :
    exteriorParityInclusion m b (exteriorParityEquiv m b x) =
      ∑ q : ExteriorParityDegrees m b,
        exteriorHilbertEquiv m (x q : ExteriorAlgebra ℂ (Fin m → ℂ)) := by
  classical
  apply PiLp.ext
  intro s
  change _ = EuclideanSpace.projₗ (𝕜 := ℂ) s
    (∑ q : ExteriorParityDegrees m b, exteriorHilbertEquiv m (x q : ExteriorAlgebra ℂ (Fin m → ℂ)))
  rw [map_sum]
  change exteriorParityInclusion m b (exteriorParityEquiv m b x) s =
    ∑ q : ExteriorParityDegrees m b, exteriorHilbertEquiv m (x q : ExteriorAlgebra ℂ (Fin m → ℂ)) s
  by_cases hp : decide (Even s.card) = b
  · obtain ⟨⟨q, t⟩, he⟩ := (exteriorParityBladeIndexEquiv m b).surjective ⟨s, hp⟩
    have hts : (t : Finset (Fin m)) = s := congrArg Subtype.val he
    have hsq : s.card = (q : ℕ) := (congrArg Finset.card hts).symm.trans t.property
    have hin : exteriorParityInclusion m b (exteriorParityEquiv m b x) s =
        exteriorParityEquiv m b x ⟨s, hp⟩ :=
      extendByZero_at (I := {u : Finset (Fin m) // decide (Even u.card) = b})
        (Function.Embedding.subtype _) _ ⟨s, hp⟩
    rw [hin, ← he, exteriorParityEquiv_apply]
    symm
    calc
      _ = exteriorHilbertEquiv m (x q : ExteriorAlgebra ℂ (Fin m → ℂ)) s := by
        apply Finset.sum_eq_single q
        · intro k _ hne
          apply homogeneous_coordinate_zero
          intro hsk
          exact hne (Subtype.ext (hsk.symm.trans hsq))
        · simp
      _ = _ := by rw [← hts]; exact homogeneous_coordinate (x q) t
  · have hout : exteriorParityInclusion m b (exteriorParityEquiv m b x) s = 0 := by
      apply LinearIsometry.piLpExtendByZero_apply_eq_zero
      rintro ⟨t, ht⟩
      exact hp ((congrArg (fun u : Finset (Fin m) => decide (Even u.card)) ht).symm.trans t.property)
    rw [hout]
    symm
    apply Finset.sum_eq_zero
    intro q _
    apply homogeneous_coordinate_zero
    intro heq
    apply hp
    rw [heq]
    exact (Finset.mem_filter.mp q.property).2

/-- The original parity action is carried to the actual full exterior action of the negative identity. -/
theorem exteriorParityInclusion_action (m : ℕ) (b : Bool)
    (x : P02.parityExteriorSpace (Fin m → ℂ) b) :
    exteriorParityInclusion m b
        (exteriorParityEquiv m b (P02.parityExteriorAction (Fin m → ℂ) b x)) =
      exteriorHilbertOperator
        (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))).toLinearMap
        (exteriorParityInclusion m b (exteriorParityEquiv m b x)) := by
  rw [exteriorParityInclusion_apply_equiv, exteriorParityInclusion_apply_equiv, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [exteriorHilbertOperator_apply_equiv]
  exact congrArg (exteriorHilbertEquiv m)
    (exteriorPower.coe_map (n := (q : ℕ)) (-(LinearMap.id : Module.End ℂ (Fin m → ℂ))) (x q))

end CriticalEmbedding.CompactParametrix
