import CriticalEmbedding.Coefficients.Continuation.StrongPhysicalDetection
import CriticalEmbedding.Coefficients.Continuation.AllMaskedListFloors

/-! The active lifted readings and masked stress scores at manuscript
lines 1395, 1436–1450 and 1458–1460. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set
open scoped Classical

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A positive quadratic score floor on a held kernel forces the restrictions
of the contributing masked functionals to span the entire kernel dual. -/
theorem maskedScoresSpanKernelDual {J : Type*} (B : V →L[ℝ] F) (row : J → V →L[ℝ] ℝ)
    (mask : J → ℝ) (active : Finset J) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ v : V, B v = 0 → κ * ‖v‖ ^ 2 ≤ ∑ i ∈ active, (mask i * row i v) ^ 2) :
    Submodule.span ℝ (Set.range fun i : active =>
      ((mask i.val • row i.val).toLinearMap.domRestrict B.toLinearMap.ker)) = ⊤ := by
  let W := B.toLinearMap.ker
  let f (i : active) : Module.Dual ℝ W := (mask i.val • row i.val).toLinearMap.domRestrict W
  let D := Submodule.span ℝ (Set.range f)
  have hzero : D.dualCoannihilator = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    change v = 0
    apply Subtype.ext
    change (v : V) = 0
    by_contra hne
    have hempty (i : J) (hi : i ∈ active) : mask i * row i v.val = 0 :=
      (Submodule.mem_dualCoannihilator v).mp hv (f ⟨i, hi⟩)
        (Submodule.subset_span (show f ⟨i, hi⟩ ∈ Set.range f from ⟨⟨i, hi⟩, rfl⟩))
    have hz : ∑ i ∈ active, (mask i * row i v.val) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hempty i hi]; norm_num
    have h := hfloor v.val v.property
    rw [hz] at h
    exact (not_le_of_gt (mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hne)))) h
  change D = ⊤
  calc
    D = D.dualCoannihilator.dualAnnihilator := Subspace.dualCoannihilator_dualAnnihilator_eq.symm
    _ = ⊤ := by rw [hzero, Submodule.dualAnnihilator_bot]

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace P]

/-- The activated labels are precisely the physical lifts whose differential
in this material direction is nonzero. -/
noncomputable def activeLiftedLabels {J : Type*} [Fintype J] {p : ℕ}
    (A : Matrix J (Fin p) ℤ) (Ψ : M → Fin p → ℝ) (s : ℝ) (x : M)
    (w : TangentSpace I x) : Finset J :=
  Finset.univ.filter fun i => mvfderiv I
    (fun y => dotProduct (fun j => (A i j : ℝ)) (Ψ y) / s) x w ≠ 0

/-- One positive floor works at every compact mark and positive scale, for
every material tangent with nonzero slow derivative, on the actual held
kernel. The geometric baseline exclusion and the bound on zero masks enter
explicitly. The physical active set is evaluated after choosing the floor. -/
theorem physicalActiveMaskedScoreFloor {n : ℕ}
    (A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ)
    (hA : ∀ e : Fin (n / 20) ↪ (Fin (2 * n) ⊕ Fin (2 * n)), (A.submatrix e id).det ≠ 0)
    (K : Set P) (hK : IsCompact K) (B : P → V →L[ℝ] F)
    (row : P → (Fin (2 * n) ⊕ Fin (2 * n)) → V →L[ℝ] ℝ)
    (mask : P → (Fin (2 * n) ⊕ Fin (2 * n)) → ℝ)
    (hB : ContinuousOn B K) (hrow : ∀ i, ContinuousOn (fun z => row z i) K)
    (hmask : ∀ i, ContinuousOn (fun z => mask z i) K)
    (d : ℕ) (hbudget : (123 * n + 39) / 40 + d ≤ (31 * n + 9) / 10)
    (hloss : ∀ z ∈ K, (Finset.univ.filter fun i => mask z i = 0).card ≤ d)
    (hdetect : ∀ z ∈ K, ∀ v : V, B z v = 0 → v ≠ 0 →
      ∀ t : Finset (Fin (2 * n) ⊕ Fin (2 * n)), t.card = (123 * n + 39) / 40 →
        ∃ i ∈ t, row z i v ≠ 0)
    (foot : P → M) (Ψ : M → Fin (n / 20) → ℝ)
    (hΨ : ∀ z ∈ K, MDifferentiableAt I 𝓘(ℝ, Fin (n / 20) → ℝ) Ψ (foot z)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ K, ∀ s : ℝ, 0 < s → ∀ w : TangentSpace I (foot z),
      mvfderiv I Ψ (foot z) w ≠ 0 →
      let active := activeLiftedLabels A Ψ s (foot z) w
      (∀ v : V, B z v = 0 → κ * ‖v‖ ^ 2 ≤ ∑ i ∈ active, (mask z i * row z i v) ^ 2) ∧
      Submodule.span ℝ (Set.range fun i : active =>
        ((mask z i.val • row z i.val).toLinearMap.domRestrict (B z).toLinearMap.ker)) = ⊤ := by
  obtain ⟨κ, hκ, hfixed⟩ := compactAllMaskedListFloors K hK B row mask hB hrow hmask
    _ d _ hbudget hloss hdetect
  refine ⟨κ, hκ, ?_⟩
  intro z hz s hs w hw
  let active := activeLiftedLabels A Ψ s (foot z) w
  obtain ⟨S, hS, hcard⟩ := (twoBatchPhysicalVaryingLabels A hA Ψ s hs (foot z) w (hΨ z hz) hw).2
  have hsize : (31 * n + 9) / 10 ≤ active.card := hcard.symm.le.trans (Finset.card_le_card hS)
  have hf (v : V) (hv : B z v = 0) : κ * ‖v‖ ^ 2 ≤ ∑ i ∈ active, (mask z i * row z i v) ^ 2 :=
    squareSumFloor_on_active active (fun i => mask z i * row z i v) _ hsize _
      (fun t ht => hfixed t ht z hz v hv)
  exact ⟨hf, maskedScoresSpanKernelDual (B z) (row z) (mask z) active κ hκ hf⟩

#print axioms maskedScoresSpanKernelDual
#print axioms physicalActiveMaskedScoreFloor

end CriticalEmbedding.Coefficients.Continuation
