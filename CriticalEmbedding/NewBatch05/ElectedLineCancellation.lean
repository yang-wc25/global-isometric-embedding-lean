import CriticalEmbedding.NewBatch05.DimensionPulseTransport
import CriticalEmbedding.NewBatch05.NamedLineCancellation

/-! # Cancellation of a trivial line over a pulse cylinder

Let two stabilized bundles over the cylinder be continuously isomorphic to
the same pullback of a smooth Riemannian bundle on its compact zero slice.
When the target rank exceeds the zero-slice dimension by more than one,
their unstabilized summands are continuously isomorphic. The construction
normalizes the two actual stable axes, elects their ambient transport, and
identifies both summands with the perpendicular of the second axis.
-/

noncomputable section
open Bundle Manifold Set ContinuousLinearMap
open scoped ContDiff Manifold Topology unitInterval

namespace CriticalEmbedding.NewBatch05

section Chart

variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {D : B → Type*} [∀ b, NormedAddCommGroup (D b)] [∀ b, NormedSpace ℝ (D b)]
  [TopologicalSpace (TotalSpace F D)] [FiberBundle F D] [VectorBundle ℝ F D]

private theorem continuous_bilinear_from_chart
    (g : (b : B) → D b →L[ℝ] D b →L[ℝ] ℝ)
    (h : ∀ b (v w : F), ContinuousAt (fun z =>
      g z ((trivializationAt F D b).symm z v) ((trivializationAt F D b).symm z w)) b) :
    Continuous (fun z => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) z (g z)) := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  apply continuousAt_clm_apply.mpr
  intro v
  apply continuousAt_clm_apply.mpr
  intro w
  apply (h b v w).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F D b).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F D b)] with z hz
  have he := inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : B => ℝ)
    (ϕ := g z) (v := v) (w := w) hz hz (mem_univ z)
  simpa using he

end Chart

section PullbackMetric

variable {A B F : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

private local instance electedNormed (f : B → A) (b : B) :
    NormedAddCommGroup ((f *ᵖ E) b) := inferInstanceAs (NormedAddCommGroup (E (f b)))

private local instance electedInner (f : B → A) (b : B) :
    InnerProductSpace ℝ ((f *ᵖ E) b) := inferInstanceAs (InnerProductSpace ℝ (E (f b)))

private local instance electedFiber (f : C(B, A)) : FiberBundle F ((f : B → A) *ᵖ E) :=
  FiberBundle.pullback (B' := B) (F := F) (E := E) f

private local instance electedVector (f : C(B, A)) : VectorBundle ℝ F ((f : B → A) *ᵖ E) :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := F) (E := E) f

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the inherited metric on an actual pullback is detected by
evaluating the bilinear form on two fixed vectors in each local bundle chart. -/
private theorem continuous_pullback_metric [IsContinuousRiemannianBundle F E] (f : C(B, A)) :
    IsContinuousRiemannianBundle F ((f : B → A) *ᵖ E) := by
  let V := (f : B → A) *ᵖ E
  obtain ⟨g, _, hg⟩ := (inferInstance : IsContinuousRiemannianBundle F E).exists_continuous
  refine ⟨fun x => g (f x), ?_, fun x v w => hg (f x) v w⟩
  apply continuous_bilinear_from_chart (F := F) (D := V)
  intro b v w
  let e := trivializationAt F V b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  have hframe (v : F) : ContinuousAt (fun z : B => TotalSpace.mk' F (f z) (e.symm z v)) b := by
    have hl : ContinuousAt (fun z : B => TotalSpace.mk' F z (e.symm z v)) b :=
      (e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds
        (show (b, v) ∈ e.baseSet ×ˢ (univ : Set F) from ⟨hb, mem_univ _⟩))).comp
        (f := fun z : B => (z, v))
        (continuousAt_id.prodMk continuousAt_const)
    exact (Pullback.continuous_lift F E f).continuousAt.comp hl
  apply ((hframe v).inner_bundle (hframe w)).congr_of_eventuallyEq
  filter_upwards with z
  exact (hg (f z) (e.symm z v) (e.symm z w)).symm

end PullbackMetric

section Axis

variable {B S F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U V : B → Type*} [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace S U)] [FiberBundle S U] [VectorBundle ℝ S U]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]

private theorem normalized_stable_axis
    (J : (x : B) → (U x × ℝ) ≃L[ℝ] V x)
    (hJ : Continuous (fun z : TotalSpace (S × ℝ) (U ×ᵇ Bundle.Trivial B ℝ) =>
      TotalSpace.mk' F z.proj (J z.proj z.snd))) :
    Continuous (fun x => TotalSpace.mk' F x (‖J x (0, 1)‖⁻¹ • J x (0, 1))) ∧
      ∀ x, ‖‖J x (0, 1)‖⁻¹ • J x (0, 1)‖ = 1 := by
  let e (x : B) : V x := J x (0, 1)
  have he (x : B) : e x ≠ 0 := by
    intro hz
    exact one_ne_zero (congrArg Prod.snd ((J x).injective (hz.trans (map_zero (J x)).symm)))
  have ha : Continuous (fun x : B =>
      TotalSpace.mk' (S × ℝ) (E := U ×ᵇ Bundle.Trivial B ℝ) x (0, 1)) :=
    (FiberBundle.Prod.isInducing_diag S U ℝ (Bundle.Trivial B ℝ)).continuous_iff.mpr
      ((Bundle.Trivialization.continuous_zeroSection (F := S) (E := U) ℝ).prodMk
        ((Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))))
  have hE : Continuous (fun x => TotalSpace.mk' F x (e x)) := hJ.comp ha
  have hn : Continuous (fun x => ‖e x‖) := by
    simp only [norm_eq_sqrt_real_inner]
    exact (hE.inner_bundle hE).sqrt
  exact ⟨continuous_bundle_smul (hn.inv₀ (fun x => norm_ne_zero_iff.mpr (he x))) hE,
    fun x => norm_smul_inv_norm (𝕜 := ℝ) (he x)⟩

end Axis

variable {G A F S T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] [T2Space A] [CompactSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ,G)] [IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ F E]
  {U W : A × I → Type*}
  [∀ b, NormedAddCommGroup (U b)] [∀ b, NormedSpace ℝ (U b)]
  [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)]
  [TopologicalSpace (TotalSpace S U)] [FiberBundle S U] [VectorBundle ℝ S U]
  [TopologicalSpace (TotalSpace T W)] [FiberBundle T W] [VectorBundle ℝ T W]

attribute [local instance] electedNormed electedInner

local notation "PulseFiber" => (Prod.fst : A × I → A) *ᵖ E
local notation "SU" => U ×ᵇ Bundle.Trivial (A × I) ℝ
local notation "SW" => W ×ᵇ Bundle.Trivial (A × I) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- A common smooth pullback target for two actual continuous stabilizations
gives an unstabilized isomorphism. Both total-space actions are induced by
the same family of continuous linear equivalences. -/
theorem exists_elected_line_cancellation
    (J : (b : A × I) → (U b × ℝ) ≃L[ℝ] E b.1)
    (K : (b : A × I) → (W b × ℝ) ≃L[ℝ] E b.1)
    (hJ : Continuous (fun z : TotalSpace (S × ℝ) SU =>
      TotalSpace.mk' F (E := PulseFiber) z.proj (J z.proj z.snd)))
    (hJi : Continuous (fun z : TotalSpace F PulseFiber =>
      TotalSpace.mk' (S × ℝ) (E := SU) z.proj ((J z.proj).symm z.snd)))
    (hK : Continuous (fun z : TotalSpace (T × ℝ) SW =>
      TotalSpace.mk' F (E := PulseFiber) z.proj (K z.proj z.snd)))
    (hKi : Continuous (fun z : TotalSpace F PulseFiber =>
      TotalSpace.mk' (T × ℝ) (E := SW) z.proj ((K z.proj).symm z.snd)))
    (hdim : Module.finrank ℝ G + 1 < Module.finrank ℝ F) :
    ∃ D : (b : A × I) → U b ≃L[ℝ] W b,
      Continuous (fun z : TotalSpace S U => TotalSpace.mk' T z.proj (D z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace T W => TotalSpace.mk' S z.proj ((D z.proj).symm z.snd)) ∧
      ∃ Ψ : TotalSpace S U ≃ₜ TotalSpace T W,
        (∀ z, Ψ z = TotalSpace.mk' T z.proj (D z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' S z.proj ((D z.proj).symm z.snd) := by
  let f : C(A × I, A) := ⟨Prod.fst, continuous_fst⟩
  let : FiberBundle F PulseFiber := FiberBundle.pullback (B' := A × I) (F := F) (E := E) f
  let : VectorBundle ℝ F PulseFiber := VectorBundle.pullback (𝕜 := ℝ) (F := F) (E := E) f
  let : IsContinuousRiemannianBundle F E := by
    obtain ⟨g, hg, heq⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ F E).exists_contMDiff
    exact ⟨g, hg.continuous, heq⟩
  let : IsContinuousRiemannianBundle F PulseFiber := continuous_pullback_metric (F := F) (E := E) f
  let p (b : A × I) := ‖J b (0, 1)‖⁻¹ • J b (0, 1)
  let k (b : A × I) := ‖K b (0, 1)‖⁻¹ • K b (0, 1)
  obtain ⟨hp, hpu⟩ := normalized_stable_axis (S := S) (F := F) (U := U) (V := PulseFiber) J hJ
  obtain ⟨hk, hku⟩ := normalized_stable_axis (S := T) (F := F) (U := W) (V := PulseFiber) K hK
  obtain ⟨_, Q, _, _, hs, hf, hi, _⟩ := exists_dimension_pulse_complement_transport
    p k hp hk hpu hku hdim
  obtain ⟨Cu, α, _, _, hα, _⟩ := exists_named_line_cancellation
    (S := S) (F := F) (U := U) (V := PulseFiber) J hJ hJi k Q hf hi hs
  obtain ⟨Cw, β, _, _, hβ, _⟩ := exists_named_line_cancellation
    (S := T) (F := F) (U := W) (V := PulseFiber) K hK hKi k
    (fun b => LinearIsometryEquiv.refl ℝ (E b.1)) continuous_id continuous_id (fun _ => rfl)
  let D (b : A × I) := (Cu b).trans (Cw b).symm
  let Ψ := α.trans β.symm
  have hfor (z : TotalSpace S U) : Ψ z = TotalSpace.mk' T z.proj (D z.proj z.snd) := by
    apply β.injective
    change β (β.symm (α z)) = β _
    rw [β.apply_symm_apply]
    apply Subtype.ext
    rw [hα, hβ]
    simp [D]
  have hrev (z : TotalSpace T W) : Ψ.symm z = TotalSpace.mk' S z.proj ((D z.proj).symm z.snd) := by
    apply α.injective
    change α (α.symm (β z)) = α _
    rw [α.apply_symm_apply]
    apply Subtype.ext
    rw [hβ, hα]
    simp [D]
  exact ⟨D, Ψ.continuous.congr hfor, Ψ.symm.continuous.congr hrev, Ψ, hfor, hrev⟩

#print axioms exists_elected_line_cancellation

end CriticalEmbedding.NewBatch05
