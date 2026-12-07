import CriticalEmbedding.NewBatch01.ActualHosts.MixedStress

/-!
# Quadratic tests on signed ordinary patches of the physical pencil

The high node is the affine mark of the actual mixed stress pencil. Its
surjective Schur normal block supplies analytic continuation to the
high-rank cone and the ambient degree-two detection theorem. Shrinking by
the strict sign of the nominated stress keeps a signed neighborhood.
Separate applications of the test detect a nonzero biquadratic on any
two open ordinary patches of that same neighborhood.
-/

noncomputable section
open Module Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01

namespace CriticalEmbedding.SignedPencils.P03

variable {V S W P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Both angular tests come from the same physical Schur chart. They also
apply when the two angular labels are restricted to different open subsets.
The closure statement supplies ordinary nodes arbitrarily close to the high
node with the requested stress sign. -/
theorem exists_signed_ordinary_quadratic_host {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (τ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C (e (1,0)) (e (1,0)) τ)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    let ξ := fun p : P => e (1,p)
    let ordinary := {p : P | finrank ℝ (mixedStressPencil j C (ξ p)).ker = 2}
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧
      (∀ p ∈ U, 0 < s * mixedStressPencil j C (ξ p) (ξ p) τ) ∧
      (0 : P) ∈ closure (U ∩ ordinary) ∧
      (∀ O : Set P, IsOpen O → (O ∩ (U ∩ ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 →
          ∃ p ∈ O ∩ (U ∩ ordinary), Q (ξ p) ≠ 0) ∧
      ∀ O N : Set P, IsOpen O → IsOpen N →
        (O ∩ (U ∩ ordinary)).Nonempty → (N ∩ (U ∩ ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ (StrongDual ℝ V) (QuadraticForm ℝ (StrongDual ℝ V)), B ≠ 0 →
          ∃ p ∈ O ∩ (U ∩ ordinary), ∃ q ∈ N ∩ (U ∩ ordinary), B (ξ p) (ξ q) ≠ 0 := by
  let ξ (p : P) := e (1,p)
  let ordinary := {p : P | finrank ℝ (mixedStressPencil j C (ξ p)).ker = 2}
  let score (p : P) := s * mixedStressPencil j C (ξ p) (ξ p) τ
  have hξ : Continuous ξ := e.continuous.comp (continuous_const.prodMk continuous_id)
  have hscore : Continuous score := by
    have hlin : Continuous (fun p : P => mixedStressAngularPencil j C (ξ p)) :=
      (mixedStressAngularPencil j C).continuous.comp hξ
    have hpencil : Continuous (fun p : P => mixedStressAngularPencil j C (ξ p) (ξ p)) :=
      Continuous.clm_apply (𝕜 := ℝ) (E := StrongDual ℝ V) (F := StrongDual ℝ C.ker) hlin hξ
    exact continuous_const.mul
      (Continuous.clm_apply (𝕜 := ℝ) (E := C.ker) (F := ℝ) hpencil (continuous_const (y := τ)))
  obtain ⟨A, hA, hA₀, htest⟩ :=
    ordinary_test_of_physical_mixed_stress_pencil hr j C hC hdim e hrank hn
  obtain ⟨_, _, _, _, _, hacc, _⟩ :=
    exists_physical_mixed_stress_host_jet_floor hr j C hC hdim e hrank hn
  change (0 : P) ∈ closure ordinary at hacc
  let U := A ∩ score ⁻¹' Ioi 0
  have hU : IsOpen U := hA.inter (isOpen_Ioi.preimage hscore)
  have hU₀ : (0 : P) ∈ U := ⟨hA₀, hsign⟩
  have hclosure : (0 : P) ∈ closure (U ∩ ordinary) := by
    rw [mem_closure_iff] at hacc ⊢
    intro O hO hO₀
    obtain ⟨p, hp, ho⟩ := hacc (O ∩ U) (hO.inter hU) ⟨hO₀, hU₀⟩
    exact ⟨p, hp.1, hp.2, ho⟩
  have hquadratic (O : Set P) (hO : IsOpen O) (hm : (O ∩ (U ∩ ordinary)).Nonempty)
      (Q : QuadraticForm ℝ (StrongDual ℝ V)) (hQ : Q ≠ 0) :
      ∃ p ∈ O ∩ (U ∩ ordinary), Q (ξ p) ≠ 0 := by
    obtain ⟨x, hxO, hxU, hxo⟩ := hm
    obtain ⟨p, hp, hpo, hq⟩ := htest (O ∩ U) (hO.inter hU)
      ⟨x, ⟨⟨hxO, hxU⟩, hxU.1⟩, hxo⟩ Q hQ
    exact ⟨p, ⟨hp.1.1, hp.1.2, hpo⟩, hq⟩
  refine ⟨U, hU, hU₀, fun _ hp => hp.2, hclosure, hquadratic, ?_⟩
  intro O N hO hN ho hn' B hB
  obtain ⟨x, hx⟩ : ∃ x, B x ≠ 0 := by
    by_contra! h
    exact hB (DFunLike.ext _ _ h)
  obtain ⟨y, hy⟩ : ∃ y, B x y ≠ 0 := by
    by_contra! h
    exact hx (DFunLike.ext _ _ h)
  let ev : QuadraticForm ℝ (StrongDual ℝ V) →ₗ[ℝ] ℝ :=
    { toFun := fun Q => Q y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfirst : ev.compQuadraticMap B ≠ 0 := by
    intro hz
    exact hy (DFunLike.congr_fun hz x)
  obtain ⟨p, hp, hpv⟩ := hquadratic O hO ho _ hfirst
  have hsecond : B (ξ p) ≠ 0 := by
    intro hz
    exact hpv (DFunLike.congr_fun hz y)
  obtain ⟨q, hq, hqv⟩ := hquadratic N hN hn' (B (ξ p)) hsecond
  exact ⟨p, hp, q, hq, hqv⟩

/-- For every pair of prescribed neighborhoods of the high node, produce
ordinary marked labels with the same stress sign and a nonvanishing mixed
test. The caller supplies neither label. -/
theorem exists_signed_mixed_test_near_high_node {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (τ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C (e (1,0)) (e (1,0)) τ)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C)))
    (O N : Set P) (hO : IsOpen O) (hN : IsOpen N) (hO₀ : (0 : P) ∈ O) (hN₀ : (0 : P) ∈ N)
    (B : QuadraticMap ℝ (StrongDual ℝ V) (QuadraticForm ℝ (StrongDual ℝ V))) (hB : B ≠ 0) :
    ∃ p ∈ O, ∃ q ∈ N,
      finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2 ∧
      finrank ℝ (mixedStressPencil j C (e (1,q))).ker = 2 ∧
      0 < s * mixedStressPencil j C (e (1,p)) (e (1,p)) τ ∧
      0 < s * mixedStressPencil j C (e (1,q)) (e (1,q)) τ ∧ B (e (1,p)) (e (1,q)) ≠ 0 := by
  obtain ⟨U, _, _, hsignU, hclosure, _, hpair⟩ :=
    exists_signed_ordinary_quadratic_host hr j C hC hdim e τ s hsign hrank hn
  rw [mem_closure_iff] at hclosure
  obtain ⟨p, hp, q, hq, hmix⟩ :=
    hpair O N hO hN (hclosure O hO hO₀) (hclosure N hN hN₀) B hB
  exact ⟨p, hp.1, q, hq.1, hp.2.2, hq.2.2, hsignU p hp.2.1, hsignU q hq.2.1, hmix⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_signed_ordinary_quadratic_host
#print axioms CriticalEmbedding.SignedPencils.P03.exists_signed_mixed_test_near_high_node
