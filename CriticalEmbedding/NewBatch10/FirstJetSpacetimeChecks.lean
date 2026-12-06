module

import CriticalEmbedding.NewBatch10.FirstJetProducts
import CriticalEmbedding.NewBatch10.FirstJetParameter

open scoped BigOperators

set_option pp.deepTerms true

example {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
    (s : ι → X → ℝ) (t : κ → X → F) (x : X) (τ : ℝ)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x)
    (ht : ∀ k, DifferentiableAt ℝ (t k) x)
    (hscalar : Submodule.span ℝ
      (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun k ↦ t k x) = ⊤)
    (u₀ : X × ℝ → F) (hu₀ : DifferentiableAt ℝ u₀ (x, τ))
    (c₀ : Option ι × κ → ℝ) :
    let r : Option ι → X × ℝ → ℝ := fun j z ↦
      match j with
      | none => z.2
      | some i => s i z.1
    let g : Option ι × κ → X × ℝ → F := fun p z ↦ r p.1 z • t p.2 z.1
    Function.Surjective
      (fderiv ℝ (fun c : Option ι × κ → ℝ ↦
        let u : X × ℝ → F := fun z ↦ u₀ z + ∑ p, c p • g p z
        (u (x, τ), fderiv ℝ u (x, τ))) c₀) := by
  classical
  intro r g
  let z₀ : X × ℝ := (x, τ)
  let fstL := ContinuousLinearMap.fst ℝ X ℝ
  let sndL := ContinuousLinearMap.snd ℝ X ℝ
  have hfst : HasFDerivAt (Prod.fst : X × ℝ → X) fstL z₀ := hasFDerivAt_fst
  have hsome (i : ι) :
      HasFDerivAt (r (some i)) ((fderiv ℝ (s i) x).comp fstL) z₀ :=
    (hs i).hasFDerivAt.comp (f := (Prod.fst : X × ℝ → X)) z₀ hfst
  have hnone : HasFDerivAt (r none) sndL z₀ := hasFDerivAt_snd
  have hr (j : Option ι) : DifferentiableAt ℝ (r j) z₀ := by
    cases j with
    | none => exact hnone.differentiableAt
    | some i => exact (hsome i).differentiableAt

  let U : Submodule ℝ (ℝ × ((X × ℝ) →L[ℝ] ℝ)) :=
    Submodule.span ℝ (Set.range fun j ↦ (r j z₀, fderiv ℝ (r j) z₀))
  have hgen (j : Option ι) : (r j z₀, fderiv ℝ (r j) z₀) ∈ U :=
    Submodule.subset_span ⟨j, rfl⟩
  let pull : (X →L[ℝ] ℝ) →L[ℝ] ((X × ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ fstL
  let B := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap pull.toLinearMap
  have hmap : Submodule.map B
      (Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x))) ≤ U := by
    apply (Submodule.map_span_le B _ U).mpr
    rintro _ ⟨i, rfl⟩
    change (s i x, (fderiv ℝ (s i) x).comp fstL) ∈ U
    rw [← (hsome i).fderiv]
    exact hgen (some i)
  rw [hscalar] at hmap
  have hspace (v : ℝ) (l : X →L[ℝ] ℝ) : B (v, l) ∈ U :=
    hmap ⟨(v, l), trivial, rfl⟩
  have htime : (τ, sndL) ∈ U := by
    rw [← hnone.fderiv]
    exact hgen none
  have hrspan : U = ⊤ := by
    apply top_unique
    rintro ⟨v, L⟩ _
    let b : ℝ := L (0, 1)
    let l := L.comp (ContinuousLinearMap.inl ℝ X ℝ)
    have heq : B (v - b * τ, l) + b • (τ, sndL) = (v, L) := by
      apply Prod.ext
      · change v - b * τ + b * τ = v
        exact sub_add_cancel v (b * τ)
      · apply ContinuousLinearMap.ext
        intro z
        change L (z.1, 0) + b * z.2 = L z
        have haxis : L (0, z.2) = z.2 * b := by
          calc
            L (0, z.2) = L (z.2 • ((0 : X), (1 : ℝ))) := by
              apply congrArg L
              exact Prod.ext (smul_zero z.2).symm (mul_one z.2).symm
            _ = z.2 * b := map_smul L z.2 ((0 : X), (1 : ℝ))
        calc
          L (z.1, 0) + b * z.2 = L (z.1, 0) + L (0, z.2) :=
            congrArg (fun a : ℝ ↦ L (z.1, 0) + a) ((mul_comm b z.2).trans haxis.symm)
          _ = L z := ContinuousLinearMap.comp_inl_add_comp_inr L z
    exact heq ▸ U.add_mem (hspace (v - b * τ) l) (U.smul_mem b htime)

  have ht' (k : κ) : DifferentiableAt ℝ (fun z : X × ℝ ↦ t k z.1) z₀ :=
    ((ht k).hasFDerivAt.comp (f := (Prod.fst : X × ℝ → X)) z₀ hfst).differentiableAt
  have hg (p : Option ι × κ) : DifferentiableAt ℝ (g p) z₀ :=
    (hr p.1).smul (ht' p.2)
  have hspan : Submodule.span ℝ
      (Set.range fun p ↦ (g p z₀, fderiv ℝ (g p) z₀)) = ⊤ :=
    CriticalEmbedding.NewBatch10.span_firstJets_of_smul r
      (fun (k : κ) (z : X × ℝ) ↦ t k z.1) z₀ hr ht' hrspan hvector

  let w (c : Option ι × κ → ℝ) (z : X × ℝ) : F := ∑ p, c p • g p z
  let J (c : Option ι × κ → ℝ) : F × ((X × ℝ) →L[ℝ] F) :=
    (w c z₀, fderiv ℝ (w c) z₀)
  have hdiff (c : Option ι × κ → ℝ) : DifferentiableAt ℝ (w c) z₀ :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun p z ↦ c p • g p z)
      (A' := fun p ↦ c p • fderiv ℝ (g p) z₀)
      (fun p _ ↦ (hg p).hasFDerivAt.const_smul (c p))).differentiableAt
  have hsplit :
      (fun c : Option ι × κ → ℝ ↦
        (u₀ z₀ + w c z₀, fderiv ℝ (fun z ↦ u₀ z + w c z) z₀)) =
      (fun c ↦ (u₀ z₀, fderiv ℝ u₀ z₀) + J c) := by
    funext c
    exact congrArg (fun d : (X × ℝ) →L[ℝ] F ↦ (u₀ z₀ + w c z₀, d))
      (fderiv_fun_add hu₀ (hdiff c))
  have hJ : HasFDerivAt J
      (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ
        (fun p ↦ (g p z₀, fderiv ℝ (g p) z₀)))) c₀ :=
    CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul g z₀ hg c₀
  change Function.Surjective (fderiv ℝ (fun c : Option ι × κ → ℝ ↦
    (u₀ z₀ + w c z₀, fderiv ℝ (fun z ↦ u₀ z + w c z) z₀)) c₀)
  rw [hsplit, fderiv_const_add, hJ.fderiv]
  exact (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ
    (fun p ↦ (g p z₀, fderiv ℝ (g p) z₀))).mp hspan

#check @CriticalEmbedding.NewBatch10.span_firstJets_of_smul
#check @CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul
#print axioms CriticalEmbedding.NewBatch10.span_firstJets_of_smul
#print axioms CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul
