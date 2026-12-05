import CriticalEmbedding.Foundations.Phase1.BundleHomOperations

/-! # Recognizing smooth sections of the actual Hom bundle by evaluation

A family of continuous linear maps on a bundle with finite-dimensional source
model is a smooth Hom section exactly when its action on the source total space
is smooth. The frames used to recover the operator are local at the test point.
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05

variable {X H B F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace H]
  {I : ModelWithCorners ℝ X H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U V : B → Type*}
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul ℝ (U x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [TopologicalSpace (TotalSpace G V)] [FiberBundle G V] [VectorBundle ℝ G V]
  {k : ℕ∞ω}

/-- The actual Hom section and the total-space action of the same linear
family have the same regularity for a finite-dimensional source model. -/
theorem contMDiff_bundleHom_iff_totalSpace [FiniteDimensional ℝ F]
    (A : (x : B) → U x →L[ℝ] V x) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) k
      (fun x => TotalSpace.mk' (F →L[ℝ] G) (E := fun b => U b →L[ℝ] V b) x (A x)) ↔
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) k
      (fun z : TotalSpace F U => TotalSpace.mk' G (E := V) z.proj (A z.proj z.snd)) := by
  constructor
  · intro hA
    exact ContMDiff.clm_bundle_apply
      (F₁ := F) (E₁ := U) (F₂ := G) (E₂ := V) (IB := I) (IM := I.prod 𝓘(ℝ, F))
      (b := fun z : TotalSpace F U => z.proj) (ϕ := fun z => A z.proj)
      (v := fun z => z.snd) (hA.comp (Bundle.contMDiff_proj U)) contMDiff_id
  · intro hA i
    apply Phase1.contMDiffAt_bundleHom_of_frame_evaluations (S := F) (T := G) (F := U) (D := V)
    intro v
    let t := trivializationAt F U i
    have hv : ContMDiffAt I (I.prod 𝓘(ℝ, F)) k
        (fun y => TotalSpace.mk' F y (t.symmL ℝ y v)) i := by
      apply (Bundle.contMDiffAt_section i).mpr
      apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
      filter_upwards [t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F U i)] with y hy
      change (t ⟨y, t.symmL ℝ y v⟩).2 = v
      rw [t.symmL_apply hy, t.apply_mk_symm hy]
    exact (hA _).comp i hv

/-- Read off the forward and inverse Hom sections of the given fiberwise
equivalence from the two literal actions of its total-space diffeomorphism. -/
theorem contMDiff_bundleEquiv_of_totalSpace_diffeomorph [FiniteDimensional ℝ F]
    (S : (x : B) → U x ≃L[ℝ] V x)
    (Φ : Diffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G))
      (TotalSpace F U) (TotalSpace G V) k)
    (hf : ∀ z, Φ z = TotalSpace.mk' G (E := V) z.proj (S z.proj z.snd))
    (hi : ∀ z, Φ.symm z = TotalSpace.mk' F (E := U) z.proj ((S z.proj).symm z.snd)) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) k
      (fun x => TotalSpace.mk' (F →L[ℝ] G) (E := fun b => U b →L[ℝ] V b)
        x (S x).toContinuousLinearMap) ∧
    ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) k
      (fun x => TotalSpace.mk' (G →L[ℝ] F) (E := fun b => V b →L[ℝ] U b)
        x (S x).symm.toContinuousLinearMap) := by
  constructor
  · apply (contMDiff_bundleHom_iff_totalSpace (I := I) (F := F) (G := G)
      (fun x => (S x).toContinuousLinearMap)).mpr
    exact Φ.contMDiff.congr (fun z => (hf z).symm)
  · intro x
    let e : F ≃L[ℝ] G := (VectorBundle.continuousLinearEquivAt ℝ F U x).symm.trans
      ((S x).trans (VectorBundle.continuousLinearEquivAt ℝ G V x))
    let : FiniteDimensional ℝ G := e.toLinearEquiv.finiteDimensional
    exact ((contMDiff_bundleHom_iff_totalSpace (I := I) (F := G) (G := F)
      (fun y => (S y).symm.toContinuousLinearMap)).mpr
        (Φ.symm.contMDiff.congr (fun z => (hi z).symm))) x

#print axioms contMDiff_bundleHom_iff_totalSpace
#print axioms contMDiff_bundleEquiv_of_totalSpace_diffeomorph

end CriticalEmbedding.NewBatch05
