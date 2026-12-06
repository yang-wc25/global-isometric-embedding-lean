module

import CriticalEmbedding.NewBatch10.FirstJetProducts

open scoped BigOperators

set_option pp.deepTerms true

example {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [Fintype κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    ∀ (v : F) (D : X →L[ℝ] F), ∃ c : ι × κ → ℝ,
      let u : X → F := fun y ↦ ∑ p : ι × κ, c p • (s p.1 y • t p.2 y)
      u x = v ∧ fderiv ℝ u x = D := by
  classical
  intro v D
  let g : ι × κ → X → F := fun p y ↦ s p.1 y • t p.2 y
  let j : ι × κ → F × (X →L[ℝ] F) := fun p ↦ (g p x, fderiv ℝ (g p) x)
  have hspan : Submodule.span ℝ (Set.range j) = ⊤ :=
    CriticalEmbedding.NewBatch10.span_firstJets_of_smul s t x hs ht hscalar hvector
  obtain ⟨c, hc⟩ :=
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ j).mp hspan) (v, D)
  rw [Fintype.linearCombination_apply] at hc
  have hp :
      (∑ p : ι × κ, c p • g p x, ∑ p : ι × κ, c p • fderiv ℝ (g p) x) = (v, D) := by
    calc
      _ = ∑ p : ι × κ, (c p • g p x, c p • fderiv ℝ (g p) x) :=
        prod_mk_sum Finset.univ (fun p ↦ c p • g p x) (fun p ↦ c p • fderiv ℝ (g p) x)
      _ = (v, D) := hc
  have hg (p : ι × κ) : DifferentiableAt ℝ (g p) x :=
    (hs p.1).smul (ht p.2)
  refine ⟨c, congrArg Prod.fst hp, ?_⟩
  change fderiv ℝ (fun y ↦ ∑ p : ι × κ, c p • g p y) x = D
  calc
    _ = ∑ p : ι × κ, fderiv ℝ (fun y ↦ c p • g p y) x :=
      fderiv_fun_sum (u := Finset.univ) (A := fun (p : ι × κ) y ↦ c p • g p y)
        (fun p _ ↦ (hg p).const_smul (c p))
    _ = ∑ p : ι × κ, c p • fderiv ℝ (g p) x :=
      Finset.sum_congr rfl fun p _ ↦ fderiv_fun_const_smul (hg p) (c p)
    _ = D := congrArg Prod.snd hp

#check @CriticalEmbedding.NewBatch10.span_firstJets_of_smul
#print axioms CriticalEmbedding.NewBatch10.span_firstJets_of_smul
