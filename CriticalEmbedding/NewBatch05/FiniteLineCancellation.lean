import CriticalEmbedding.NewBatch05.ElectedLineCancellation
import CriticalEmbedding.NewBatch05.PullbackStableEquivalence

/-!
# Finite cancellation along an actual split sequence

Each transition is a given pair of actual stable fiber equivalences with
continuous forward and inverse total-space actions. At each successor the
elected cancellation theorem constructs the unstabilized comparison. No
successor comparison, auxiliary direction or unit homotopy is an input.
-/

noncomputable section
open Bundle
open scoped ContDiff Manifold unitInterval

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

private abbrev sequencePulse {A : Type*} (E : A → Type*) :=
  (Prod.fst : A × I → A) *ᵖ E

variable {q : ℕ} {G A : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ, G) ∞ A]
  [T2Space A] [CompactSpace A]
  (S F : Fin (q + 1) → Type*)
  [∀ j, NormedAddCommGroup (S j)] [∀ j, NormedSpace ℝ (S j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)]
  (U : Fin (q + 1) → A × I → Type*) (E : Fin (q + 1) → A → Type*)
  [∀ j b, NormedAddCommGroup (U j b)] [∀ j b, NormedSpace ℝ (U j b)]
  [∀ j a, NormedAddCommGroup (E j a)] [∀ j a, InnerProductSpace ℝ (E j a)]
  [∀ j, TopologicalSpace (TotalSpace (S j) (U j))]
  [∀ j, FiberBundle (S j) (U j)] [∀ j, VectorBundle ℝ (S j) (U j)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (E j))]
  [∀ j, FiberBundle (F j) (E j)] [∀ j, VectorBundle ℝ (F j) (E j)]
  [∀ j, ContMDiffVectorBundle ∞ (F j) (E j) 𝓘(ℝ, G)]
  [∀ j, IsContMDiffRiemannianBundle 𝓘(ℝ, G) ∞ (F j) (E j)]

private local instance sequencePullbackNormed (j : Fin (q + 1)) (b : A × I) :
    NormedAddCommGroup (sequencePulse (E j) b) :=
  inferInstanceAs (NormedAddCommGroup (E j b.1))

private local instance sequencePullbackInner (j : Fin (q + 1)) (b : A × I) :
    InnerProductSpace ℝ (sequencePulse (E j) b) :=
  inferInstanceAs (InnerProductSpace ℝ (E j b.1))

private local instance sequencePullbackFiber (j : Fin (q + 1)) :
    FiberBundle (F j) (sequencePulse (E j)) :=
  FiberBundle.pullback (B' := A × I) (F := F j) (E := E j)
    (⟨Prod.fst, continuous_fst⟩ : C(A × I, A))

private local instance sequencePullbackVector (j : Fin (q + 1)) :
    VectorBundle ℝ (F j) (sequencePulse (E j)) :=
  VectorBundle.pullback (B' := A × I) (𝕜 := ℝ) (F := F j) (E := E j)
    (⟨Prod.fst, continuous_fst⟩ : C(A × I, A))

set_option backward.isDefEq.respectTransparency false in
/-- Cancel every named scalar summand in a finite actual split sequence.
At each step the target is the same pulled-back reference bundle, and the
two output total-space actions are induced by one final fiber equivalence.
For a sequence with no transitions the proof uses the initial comparison. -/
theorem exists_finite_line_cancellation
    (J : (j : Fin q) → (b : A × I) →
      (U j.succ b × ℝ) ≃L[ℝ] U j.castSucc b)
    (K : (j : Fin q) → (a : A) →
      (E j.succ a × ℝ) ≃L[ℝ] E j.castSucc a)
    (hJ : ∀ j, Continuous (fun z :
      TotalSpace (S j.succ × ℝ) (U j.succ ×ᵇ Bundle.Trivial (A × I) ℝ) =>
        TotalSpace.mk' (S j.castSucc) z.proj (J j z.proj z.snd)))
    (hJi : ∀ j, Continuous (fun z : TotalSpace (S j.castSucc) (U j.castSucc) =>
      TotalSpace.mk' (S j.succ × ℝ)
        (E := U j.succ ×ᵇ Bundle.Trivial (A × I) ℝ) z.proj ((J j z.proj).symm z.snd)))
    (hK : ∀ j, Continuous (fun z :
      TotalSpace (F j.succ × ℝ) (E j.succ ×ᵇ Bundle.Trivial A ℝ) =>
        TotalSpace.mk' (F j.castSucc) z.proj (K j z.proj z.snd)))
    (hKi : ∀ j, Continuous (fun z : TotalSpace (F j.castSucc) (E j.castSucc) =>
      TotalSpace.mk' (F j.succ × ℝ)
        (E := E j.succ ×ᵇ Bundle.Trivial A ℝ) z.proj ((K j z.proj).symm z.snd)))
    (hdim : ∀ j : Fin q, Module.finrank ℝ G + 1 < Module.finrank ℝ (F j.castSucc))
    (D₀ : (b : A × I) → U 0 b ≃L[ℝ] E 0 b.1)
    (hD₀ : Continuous (fun z : TotalSpace (S 0) (U 0) =>
      TotalSpace.mk' (F 0) (E := sequencePulse (E 0)) z.proj (D₀ z.proj z.snd)))
    (hD₀i : Continuous (fun z : TotalSpace (F 0) (sequencePulse (E 0)) =>
      TotalSpace.mk' (S 0) z.proj ((D₀ z.proj).symm z.snd))) :
    ∃ D : (b : A × I) → U (Fin.last q) b ≃L[ℝ] E (Fin.last q) b.1,
      Continuous (fun z : TotalSpace (S (Fin.last q)) (U (Fin.last q)) =>
        TotalSpace.mk' (F (Fin.last q)) (E := sequencePulse (E (Fin.last q)))
          z.proj (D z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace (F (Fin.last q)) (sequencePulse (E (Fin.last q))) =>
        TotalSpace.mk' (S (Fin.last q)) z.proj ((D z.proj).symm z.snd)) ∧
      ∃ Ψ : TotalSpace (S (Fin.last q)) (U (Fin.last q)) ≃ₜ
        TotalSpace (F (Fin.last q)) (sequencePulse (E (Fin.last q))),
        (∀ z, Ψ z = TotalSpace.mk' (F (Fin.last q)) z.proj (D z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' (S (Fin.last q)) z.proj ((D z.proj).symm z.snd) := by
  have induction_step : ∀ j : Fin (q + 1),
      ∃ D : (b : A × I) → U j b ≃L[ℝ] E j b.1,
        Continuous (fun z : TotalSpace (S j) (U j) =>
          TotalSpace.mk' (F j) (E := sequencePulse (E j)) z.proj (D z.proj z.snd)) ∧
        Continuous (fun z : TotalSpace (F j) (sequencePulse (E j)) =>
          TotalSpace.mk' (S j) z.proj ((D z.proj).symm z.snd)) := by
    apply Fin.induction
    · exact ⟨D₀, hD₀, hD₀i⟩
    · intro j ih
      obtain ⟨D, hD, hDi⟩ := ih
      let J' (b : A × I) := (J j b).trans (D b)
      have hJ' : Continuous (fun z :
          TotalSpace (S j.succ × ℝ) (U j.succ ×ᵇ Bundle.Trivial (A × I) ℝ) =>
          TotalSpace.mk' (F j.castSucc) (E := sequencePulse (E j.castSucc))
            z.proj (J' z.proj z.snd)) := hD.comp (hJ j)
      have hJ'i : Continuous (fun z :
          TotalSpace (F j.castSucc) (sequencePulse (E j.castSucc)) =>
          TotalSpace.mk' (S j.succ × ℝ)
            (E := U j.succ ×ᵇ Bundle.Trivial (A × I) ℝ)
            z.proj ((J' z.proj).symm z.snd)) := (hJi j).comp hDi
      obtain ⟨hK', hK'i⟩ := continuous_pullback_stable_equivalence
        (S := F j.succ) (F := F j.castSucc) (U := E j.succ) (E := E j.castSucc)
        (Prod.fst : A × I → A) continuous_fst (K j) (hK j) (hKi j)
      obtain ⟨D', hD', hD'i, _⟩ := exists_elected_line_cancellation
        (G := G) (F := F j.castSucc) (S := S j.succ) (T := F j.succ)
        (E := E j.castSucc) (U := U j.succ) (W := sequencePulse (E j.succ))
        J' (fun b => K j b.1) hJ' hJ'i hK' hK'i (hdim j)
      exact ⟨D', hD', hD'i⟩
  obtain ⟨D, hD, hDi⟩ := induction_step (Fin.last q)
  let Ψ : TotalSpace (S (Fin.last q)) (U (Fin.last q)) ≃ₜ
      TotalSpace (F (Fin.last q)) (sequencePulse (E (Fin.last q))) := {
    toFun := fun z => ⟨z.proj, D z.proj z.snd⟩
    invFun := fun z => ⟨z.proj, (D z.proj).symm z.snd⟩
    left_inv := fun z => congrArg (TotalSpace.mk' (S (Fin.last q)) z.proj)
      ((D z.proj).symm_apply_apply z.snd)
    right_inv := fun z => congrArg (TotalSpace.mk' (F (Fin.last q)) z.proj)
      ((D z.proj).apply_symm_apply z.snd)
    continuous_toFun := hD
    continuous_invFun := hDi }
  exact ⟨D, hD, hDi, Ψ, fun _ => rfl, fun _ => rfl⟩

#print axioms exists_finite_line_cancellation

end CriticalEmbedding.NewBatch05
