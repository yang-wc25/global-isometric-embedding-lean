import CriticalEmbedding.Foundations.Phase1.ProjectionInterfaces
import CriticalEmbedding.Stress.Phase1.FiberInterface

/-! Transport of the actual held kernel on a chart overlap (TeX 1433–1494,
1561). Each comparison uses the same marked point and named rows. -/

noncomputable section

namespace CriticalEmbedding.Stress

section HeldKernel

variable {S S' H H' : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup H'] [NormedSpace ℝ H']
  (e : S ≃ₗᵢ[ℝ] S') (c : H →ₗ[ℝ] H') (hc : Function.Injective c)
  (B : S →L[ℝ] H) (B' : S' →L[ℝ] H')
  (hB : ∀ v, B' (e v) = c (B v))

/-- Restrict the given stress-coordinate isometry to the two actual held
kernels. Injectivity of the row-value transport suffices. -/
def heldKernelIsometry : B.ker ≃ₗᵢ[ℝ] B'.ker :=
  (LinearIsometryEquiv.submoduleMap B.ker e).trans
    (LinearIsometryEquiv.ofEq _ _
      (CriticalEmbedding.Phase1.map_kernel_of_intertwining e c hc B B' hB))

@[simp] theorem coe_heldKernelIsometry (Q : B.ker) :
    (heldKernelIsometry e c hc B B' hB Q : S') = e (Q : S) := rfl

variable {ι : Type*} (s : Finset ι)
  (row : ι → S →ₗ[ℝ] ℝ) (row' : ι → S' →ₗ[ℝ] ℝ)
  (hrow : ∀ i ∈ s, ∀ Q : B.ker, row' i (e (Q : S)) = row i (Q : S))

include hrow in
/-- The squared readings of a named subset have exactly the same sum on the
transported stress. The rows may already include zero masks. -/
theorem scoreGram_transport (Q : B.ker) :
    (∑ i ∈ s, (row' i (heldKernelIsometry e c hc B B' hB Q : S')) ^ 2) =
      ∑ i ∈ s, (row i (Q : S)) ^ 2 := by
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [coe_heldKernelIsometry, hrow i hi Q]

include e c hc hB hrow in
/-- Transports a common estimate on every held stress, including at fixed
thresholds. For a Gram floor use `fun n g ↦ κ * n ≤ g`; for an upper bound
use `fun n g ↦ g ≤ K * n`. The first argument is the squared stress norm. -/
theorem scoreGram_estimate_iff (test : ℝ → ℝ → Prop) :
    (∀ Q : B.ker, test (‖Q‖ ^ 2) (∑ i ∈ s, (row i (Q : S)) ^ 2)) ↔
      (∀ Q' : B'.ker, test (‖Q'‖ ^ 2) (∑ i ∈ s, (row' i (Q' : S')) ^ 2)) := by
  let t := heldKernelIsometry e c hc B B' hB
  have hgram (Q : B.ker) :
      (∑ i ∈ s, (row' i (t Q : S')) ^ 2) = ∑ i ∈ s, (row i (Q : S)) ^ 2 :=
    scoreGram_transport e c hc B B' hB s row row' hrow Q
  constructor
  · intro h Q'
    obtain ⟨Q, rfl⟩ := t.surjective Q'
    simpa only [t.norm_map, hgram] using h Q
  · intro h Q
    simpa only [t.norm_map, hgram] using h (t Q)

end HeldKernel

section Compression

variable {Y Z ι : Type*} [Fintype ι] {q : ℕ}
  {V V' E E' : Y → Type*}
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)]
  [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
  [∀ y, NormedAddCommGroup (E' y)] [∀ y, NormedSpace ℝ (E' y)]
  (slow : Z → Y)
  (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin q → ℝ))
  (held' : (z : Z) → V' (slow z) →ₗ[ℝ] (Fin q → ℝ))
  (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)
  (row' : (z : Z) → ι → V' (slow z) →ₗ[ℝ] ℝ)
  (A : (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E y)
  (A' : (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E' y)
  (angle : Z → ι → Real.Angle) (r : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))

/-- At one complete mark, changing coordinates on the slow coefficient field
and the held kernel intertwines the existing compression. Consequently both
surjectivity and membership in its signed kernel agree. On an isometric
stress overlap, `k` can be the linear equivalence of `heldKernelIsometry`. -/
theorem compression_transport_at (z : Z)
    (k : (held z).ker ≃ₗ[ℝ] (held' z).ker) (a : E (slow z) ≃ₗ[ℝ] E' (slow z))
    (hrow : ∀ i (Q : (held z).ker),
      row' z i (k Q : V' (slow z)) = row z i (Q : V (slow z)))
    (hA : ∀ i d, a (A (slow z) i d) = A' (slow z) i d) :
    (∀ Q, a (Phase1.compression slow held row A angle r z Q) =
      Phase1.compression slow held' row' A' angle r z (k Q)) ∧
    (Function.Surjective (Phase1.compression slow held row A angle r z) ↔
      Function.Surjective (Phase1.compression slow held' row' A' angle r z)) ∧
    (∀ Q, Q ∈ Phase1.signedKernel slow held row A angle r z ↔
      k Q ∈ Phase1.signedKernel slow held' row' A' angle r z) := by
  let C := Phase1.compression slow held row A angle r z
  let C' := Phase1.compression slow held' row' A' angle r z
  have comm (Q : (held z).ker) : a (C Q) = C' (k Q) := by
    simp only [C, C', Phase1.compression_apply, map_sum, map_smul, hrow, hA]
  refine ⟨comm, ?_, ?_⟩
  · change Function.Surjective C ↔ Function.Surjective C'
    constructor
    · intro h y
      obtain ⟨Q, hQ⟩ := h (a.symm y)
      refine ⟨k Q, ?_⟩
      rw [← comm, hQ, a.apply_symm_apply]
    · intro h y
      obtain ⟨Q', hQ'⟩ := h (a y)
      obtain ⟨Q, rfl⟩ := k.surjective Q'
      exact ⟨Q, a.injective ((comm Q).trans hQ')⟩
  · intro Q
    change C Q = 0 ↔ C' (k Q) = 0
    constructor
    · intro h
      rw [← comm, h, map_zero]
    · intro h
      apply a.injective
      simpa only [map_zero] using (comm Q).trans h

#print axioms coe_heldKernelIsometry
#print axioms scoreGram_transport
#print axioms scoreGram_estimate_iff
#print axioms compression_transport_at

end Compression

section AdjointFloor

variable {W W' E E' : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- An isometric coordinate comparison retains the same numerical adjoint
lower bound. Apply this to the actual compressions on their held kernels,
using the commutation identity of `compression_transport_at`. -/
theorem adjoint_floor_iff_of_intertwining
    (k : W ≃ₗᵢ[ℝ] W') (a : E ≃ₗᵢ[ℝ] E')
    (C : W →ₗ[ℝ] E) (C' : W' →ₗ[ℝ] E')
    (comm : ∀ Q, a (C Q) = C' (k Q)) (κ : ℝ) :
    (∀ y : E, κ * ‖y‖ ≤ ‖C.adjoint y‖) ↔
      (∀ y' : E', κ * ‖y'‖ ≤ ‖C'.adjoint y'‖) := by
  have hadj (y : E) : C'.adjoint (a y) = k (C.adjoint y) := by
    apply ext_inner_right ℝ
    intro Q'
    obtain ⟨Q, rfl⟩ := k.surjective Q'
    rw [LinearMap.adjoint_inner_left, ← comm, a.inner_map_map, k.inner_map_map,
      LinearMap.adjoint_inner_left]
  constructor
  · intro h y'
    obtain ⟨y, rfl⟩ := a.surjective y'
    simpa only [a.norm_map, hadj, k.norm_map] using h y
  · intro h y
    simpa only [a.norm_map, hadj, k.norm_map] using h (a y)

#print axioms adjoint_floor_iff_of_intertwining

end AdjointFloor

end CriticalEmbedding.Stress
