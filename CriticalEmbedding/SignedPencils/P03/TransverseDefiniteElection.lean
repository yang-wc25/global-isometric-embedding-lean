import CriticalEmbedding.SignedPencils.P03.DefiniteFrameNeighborhood
import CriticalEmbedding.SignedPencils.P03.LinearPlaneTransversality

/-! # One definite avoiding plane transverse to all regular conic charts

The Grassmann incidence election first supplies a plane avoiding the
specified projective exceptional set. Its compact unit sphere gives an
open family of frames retaining that sign and avoidance. The actual
linear-frame first-jet election is then made inside this open family.
Thus the high-corank theorem receives the same plane that satisfies the
geometric requirements; there are no independent choices of planes.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The derivative is restricted to the actual range of the elected
frame. Every conic chart is treated at all its nonzero points, including
the negative representatives of each real projective direction. -/
theorem exists_definite_plane_transverse_conic_charts
    {ι κ : Type*} [Countable ι] [Countable κ] {k : ℕ}
    (Q : QuadraticForm ℝ X) (s : ℝ) (hk : k ≤ signedInertiaIndex Q s)
    (A : Set X) (hA : IsClosed A)
    (hconeA : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ A, t • x ∈ A)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + k < finrank ℝ X)
    (hcover : ∀ u ∈ A, u ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z)
    (E : κ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (U : κ → Set X) (hU : ∀ i, IsOpen (U i)) (ρ : ∀ i, X → E i)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hsub : ∀ i x, x ∈ U i → Function.Surjective (fderiv ℝ (ρ i) x))
    (m : κ → ℕ)
    (hconeU : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(m i) • ρ i x) :
    ∃ D : Submodule ℝ X, finrank ℝ D = k ∧
      (∀ x ∈ D, x ≠ 0 → 0 < s * Q x) ∧
      (∀ x ∈ D, x ≠ 0 → x ∉ A) ∧
      ∀ i x, x ∈ D → x ≠ 0 → x ∈ U i → ρ i x = 0 →
        Function.Surjective ((fderiv ℝ (ρ i) x).comp D.subtypeL) := by
  obtain ⟨O,hO,hne,hgood⟩ := exists_open_definite_frames_avoiding_bad
    (Y := Fin k → ℝ) Q s (by simpa using hk) A hA hconeA a Z hZ γ hγ
    (fun i => by simpa using hdim i) hcover
  obtain ⟨T,hT,hreg⟩ := exists_linearFrame_transverse_conic_charts E U hU ρ hρ hsub
    m hconeU hscale O hO hne
  obtain ⟨hinj,hrank,hsign,havoid⟩ := hgood T hT
  refine ⟨T.range,by simpa using hrank,hsign,havoid,?_⟩
  intro i x hx hzero hUi hρx
  obtain ⟨w,rfl⟩ := hx
  have hw : w ≠ 0 := fun hz => hzero (hz ▸ T.map_zero)
  have hs := hreg i w hw hUi hρx
  intro z
  obtain ⟨v,hv⟩ := hs z
  exact ⟨⟨T v,⟨v,rfl⟩⟩,hv⟩

/-- The unconditional real-pencil obstruction is applied only after the
common plane has been elected. The sign, avoidance and transversality
all refer to that same plane and its same high-corank point. -/
theorem exists_signed_transverse_highCorank_outside_bad
    {ι κ : Type*} [Countable ι] [Countable κ] {n c : ℕ}
    (hc : 1 ≤ c) (hcn : c ≤ n) (B : X →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (Q : QuadraticForm ℝ X) (s : ℝ)
    (hk : SignedPencilScratch.pencilTestDim c n + 1 ≤ signedInertiaIndex Q s)
    (A : Set X) (hA : IsClosed A)
    (hconeA : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ A, t • x ∈ A)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + (SignedPencilScratch.pencilTestDim c n + 1) < finrank ℝ X)
    (hcover : ∀ u ∈ A, u ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z)
    (E : κ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (U : κ → Set X) (hU : ∀ i, IsOpen (U i)) (ρ : ∀ i, X → E i)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hsub : ∀ i x, x ∈ U i → Function.Surjective (fderiv ℝ (ρ i) x))
    (m : κ → ℕ)
    (hconeU : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(m i) • ρ i x) :
    ∃ D : Submodule ℝ X, finrank ℝ D = SignedPencilScratch.pencilTestDim c n + 1 ∧
      (∀ x ∈ D, x ≠ 0 → 0 < s * Q x) ∧ (∀ x ∈ D, x ≠ 0 → x ∉ A) ∧
      (∀ i x, x ∈ D → x ≠ 0 → x ∈ U i → ρ i x = 0 →
        Function.Surjective ((fderiv ℝ (ρ i) x).comp D.subtypeL)) ∧
      ∃ u : D, (u:X) ≠ 0 ∧ 0 < s * Q (u:X) ∧ (B (u:X)).rank + c ≤ n ∧ (u:X) ∉ A := by
  obtain ⟨D,hD,hsign,havoid,hreg⟩ := exists_definite_plane_transverse_conic_charts
    Q s hk A hA hconeA a Z hZ γ hγ hdim hcover E U hU ρ hρ hsub m hconeU hscale
  obtain ⟨u,hu,hcor⟩ := P02.exists_highCorank_on_testPlane hc hcn B D hD
  have hne : (u:X) ≠ 0 := fun hz => hu (Subtype.ext hz)
  exact ⟨D,hD,hsign,havoid,hreg,u,hne,hsign u u.property hne,hcor,havoid u u.property hne⟩

section PhysicalStress

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1

variable {S F : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The physical exit keeps an actual unit covector, both true kernel
dimensions, and the common transverse definite slice used to find it.
No extra direction is chosen after the pencil theorem. -/
theorem exists_unit_signed_transverse_mixedStress_highNode
    {ι κ : Type*} [Countable ι] [Countable κ]
    (j : S ≃ₗ[ℝ] GlobalEmbedding.Paper.SymmetricSquare X) (C : S →L[ℝ] F) (hC : Function.Surjective C)
    (hsquare : finrank ℝ S = finrank ℝ F + finrank ℝ X) (τ : C.ker) (s : ℝ)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ finrank ℝ X)
    (hk : SignedPencilScratch.pencilTestDim r (finrank ℝ X)+1 ≤
      signedInertiaIndex (physicalStressQuadratic j C τ) s)
    (A : Set (StrongDual ℝ X)) (hA : IsClosed A)
    (hconeA : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ A, t • x ∈ A)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → StrongDual ℝ X)
    (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + (SignedPencilScratch.pencilTestDim r (finrank ℝ X)+1) <
      finrank ℝ (StrongDual ℝ X))
    (hcover : ∀ u ∈ A, u ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z)
    (E : κ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (U : κ → Set (StrongDual ℝ X)) (hU : ∀ i, IsOpen (U i))
    (ρ : ∀ i, StrongDual ℝ X → E i) (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hsub : ∀ i x, x ∈ U i → Function.Surjective (fderiv ℝ (ρ i) x))
    (m : κ → ℕ)
    (hconeU : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(m i) • ρ i x) :
    ∃ D : Submodule ℝ (StrongDual ℝ X),
      finrank ℝ D = SignedPencilScratch.pencilTestDim r (finrank ℝ X)+1 ∧
      (∀ x ∈ D, x ≠ 0 → 0 < s * mixedStressPencil j C x x τ) ∧
      (∀ x ∈ D, x ≠ 0 → x ∉ A) ∧
      (∀ i x, x ∈ D → x ≠ 0 → x ∈ U i → ρ i x = 0 →
        Function.Surjective ((fderiv ℝ (ρ i) x).comp D.subtypeL)) ∧
      ∃ u : D, ‖u‖ = 1 ∧ 0 < s * mixedStressPencil j C u u τ ∧
        r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
        finrank ℝ (mixedStressPencil j C u).ker =
          finrank ℝ (mixedStressRieszPencil j C (u : StrongDual ℝ X)).rangeᗮ ∧
        (u : StrongDual ℝ X) ∉ A := by
  obtain ⟨D,hD,hsign,havoid,hreg⟩ := exists_definite_plane_transverse_conic_charts
    (physicalStressQuadratic j C τ) s hk A hA hconeA a Z hZ γ hγ hdim hcover
    E U hU ρ hρ hsub m hconeU hscale
  obtain ⟨u,hu,hcor⟩ := exists_unit_mixedStress_highNode j C hC hsquare hr hrn D (by rw [hD])
  have hne : (u : StrongDual ℝ X) ≠ 0 := by
    intro hz
    have hz' : u = 0 := Subtype.ext hz
    rw [hz',norm_zero] at hu
    exact zero_ne_one hu
  exact ⟨D,hD,hsign,havoid,hreg,u,hu,hsign u u.property hne,hcor,
    mixedStress_right_left_finrank j C hC hsquare u,havoid u u.property hne⟩

end PhysicalStress

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_definite_plane_transverse_conic_charts
#print axioms CriticalEmbedding.SignedPencils.P03.exists_signed_transverse_highCorank_outside_bad
#print axioms CriticalEmbedding.SignedPencils.P03.exists_unit_signed_transverse_mixedStress_highNode
