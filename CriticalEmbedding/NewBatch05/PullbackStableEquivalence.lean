import Mathlib.Topology.VectorBundle.Constructions

/-! # Pulling back a stabilized fiber equivalence

The stabilized source over the new base is the fiberwise product of the
actual pulled-back bundle and its trivial line. The stable fiber map and
its inverse retain their exact values at the image of the base point.
-/

noncomputable section
open Bundle

namespace CriticalEmbedding.NewBatch05

variable {A B S F : Type*} [TopologicalSpace A] [TopologicalSpace B]
  {U E : A → Type*}
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace S U)] [TopologicalSpace (TotalSpace F E)]

/-- Pull back both continuous actions of the same stable equivalence.
The target bundle and the source's first summand have their actual
pullback topologies. The second summand is the trivial line over the new base. -/
theorem continuous_pullback_stable_equivalence
    (f : B → A) (hf : Continuous f) (J : (a : A) → (U a × ℝ) ≃L[ℝ] E a)
    (hJ : Continuous (fun z : TotalSpace (S × ℝ) (U ×ᵇ Bundle.Trivial A ℝ) =>
      TotalSpace.mk' F z.proj (J z.proj z.snd)))
    (hJi : Continuous (fun z : TotalSpace F E => TotalSpace.mk' (S × ℝ)
      (E := U ×ᵇ Bundle.Trivial A ℝ) z.proj ((J z.proj).symm z.snd))) :
    Continuous (fun z : TotalSpace (S × ℝ) ((f *ᵖ U) ×ᵇ Bundle.Trivial B ℝ) =>
      TotalSpace.mk' F (E := f *ᵖ E) z.proj (J (f z.proj) z.snd)) ∧
    Continuous (fun z : TotalSpace F (f *ᵖ E) =>
      TotalSpace.mk' (S × ℝ) (E := (f *ᵖ U) ×ᵇ Bundle.Trivial B ℝ) z.proj
        ((J (f z.proj)).symm z.snd)) := by
  let St := TotalSpace (S × ℝ) ((f *ᵖ U) ×ᵇ Bundle.Trivial B ℝ)
  let V := TotalSpace F (f *ᵖ E)
  have dA := FiberBundle.Prod.isInducing_diag S U ℝ (Bundle.Trivial A ℝ)
  have dB := FiberBundle.Prod.isInducing_diag S (f *ᵖ U) ℝ (Bundle.Trivial B ℝ)
  have hleft : Continuous (fun z : St => TotalSpace.mk' S (E := f *ᵖ U) z.proj z.snd.1) :=
    continuous_fst.comp dB.continuous
  have hbase : Continuous (fun z : St => z.proj) :=
    (Pullback.continuous_proj S U f).comp hleft
  have hscalar : Continuous (fun z : St => z.snd.2) :=
    continuous_snd.comp ((Bundle.Trivial.homeomorphProd B ℝ).continuous.comp
      (continuous_snd.comp dB.continuous))
  have hup : Continuous (fun z : St =>
      TotalSpace.mk' (S × ℝ) (E := U ×ᵇ Bundle.Trivial A ℝ) (f z.proj) z.snd) :=
    dA.continuous_iff.mpr (((Pullback.continuous_lift S U f).comp hleft).prodMk
      ((Bundle.Trivial.homeomorphProd A ℝ).symm.continuous.comp
        ((hf.comp hbase).prodMk hscalar)))
  refine ⟨(inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.mpr
    (hbase.prodMk (hJ.comp hup)), ?_⟩
  have hinv := dA.continuous.comp (hJi.comp (Pullback.continuous_lift F E f))
  have hπ : Continuous (fun z : V => z.proj) := Pullback.continuous_proj F E f
  have hfirst : Continuous (fun z : V => TotalSpace.mk' S (E := f *ᵖ U)
      z.proj (((J (f z.proj)).symm z.snd).1)) :=
    (inducing_pullbackTotalSpaceEmbedding S U f).continuous_iff.mpr
      (hπ.prodMk (continuous_fst.comp hinv))
  have hsecond : Continuous (fun z : V => ((J (f z.proj)).symm z.snd).2) :=
    continuous_snd.comp ((Bundle.Trivial.homeomorphProd A ℝ).continuous.comp
      (continuous_snd.comp hinv))
  exact dB.continuous_iff.mpr (hfirst.prodMk
    ((Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp (hπ.prodMk hsecond)))

#print axioms continuous_pullback_stable_equivalence

end CriticalEmbedding.NewBatch05
