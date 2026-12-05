import CriticalEmbedding.NewBatch05.PullbackTransport

/-! # Extending a prescribed zero-slice isometry

Transport each unit section to its zero slice, use the given isometry
there, and transport back along the second section. This agrees with the
prescribed operator on every vector of every zero-slice fiber.
-/

noncomputable section
open Bundle Set
open scoped unitInterval Topology

namespace CriticalEmbedding.NewBatch05

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- Move the unit section to its value at pulse zero, fixing the entire
fiber at pulse zero pointwise. -/
private theorem retract_unit_section_transport
    (u : (b : A × I) → E b.1)
    (hu : Continuous (fun b : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) b (u b)))
    (hn : ∀ b, ‖u b‖ = 1) :
    let f : A × I → A := Prod.fst
    ∃ U : (b : A × I) → E b.1 ≃ₗᵢ[ℝ] E b.1,
      (∀ b, U b (u b) = u (b.1, 0)) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj (U z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj ((U z.proj).symm z.snd)) ∧
      ∀ a : A, U (a, 0) = LinearIsometryEquiv.refl ℝ (E a) := by
  intro f
  let H (t : I) (b : A × I) : E b.1 := u (b.1, min (σ t) b.2)
  have hu' : Continuous (fun b : A × I => TotalSpace.mk' F b.1 (u b)) :=
    (Pullback.continuous_lift F E f).comp hu
  have hH' : Continuous (fun y : I × (A × I) => TotalSpace.mk' F y.2.1 (H y.1 y.2)) :=
    hu'.comp ((continuous_fst.comp continuous_snd).prodMk
      ((unitInterval.continuous_symm.comp continuous_fst).min (continuous_snd.comp continuous_snd)))
  have hH : Continuous (fun y : I × (A × I) =>
      TotalSpace.mk' F (E := f *ᵖ E) y.2 (H y.1 y.2)) :=
    (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.mpr (continuous_snd.prodMk hH')
  obtain ⟨U,hU,hfwd,hrev,hrel⟩ := exists_pullback_unit_homotopy_transport
    (E := E) f H hH (fun _ _ => hn _)
  refine ⟨U, ?_, hfwd, hrev, ?_⟩
  · intro b
    have h0 : H 0 b = u b := congrArg (β := E b.1) (fun d : I => u (b.1, d))
      (show min (σ 0) b.2 = b.2 by rw [unitInterval.symm_zero, min_eq_right unitInterval.le_one'])
    have h1 : H 1 b = u (b.1, 0) := congrArg (β := E b.1) (fun d : I => u (b.1, d))
      (show min (σ 1) b.2 = 0 by rw [unitInterval.symm_one, min_eq_left unitInterval.nonneg'])
    exact (congrArg (U b) h0.symm).trans ((hU b).trans h1)
  · intro a
    have h (t : I) : H t (a, 0) = u (a, 0) :=
      congrArg (β := E a) (fun d : I => u (a, d))
        (show min (σ t) 0 = 0 from min_eq_right unitInterval.nonneg')
    exact hrel (a, 0) (fun t => (h t).trans (h 0).symm)

/-- Extend the actual zero-slice isometry to the pulse cylinder, sending
the specified unit sections to one another. Restriction at pulse zero
recovers the prescribed linear isometry, including all perpendicular directions. -/
theorem exists_interval_transport_extending_slice
    (u v : (b : A × I) → E b.1)
    (hu : Continuous (fun b : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) b (u b)))
    (hv : Continuous (fun b : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) b (v b)))
    (hnu : ∀ b, ‖u b‖ = 1) (hnv : ∀ b, ‖v b‖ = 1)
    (Q₀ : (a : A) → E a ≃ₗᵢ[ℝ] E a)
    (hs : ∀ a, Q₀ a (u (a, 0)) = v (a, 0))
    (hQ₀ : Continuous (fun z : TotalSpace F E => TotalSpace.mk' F z.proj (Q₀ z.proj z.snd)))
    (hQ₀i : Continuous (fun z : TotalSpace F E =>
      TotalSpace.mk' F z.proj ((Q₀ z.proj).symm z.snd))) :
    let f : A × I → A := Prod.fst
    ∃ Q : (b : A × I) → E b.1 ≃ₗᵢ[ℝ] E b.1,
      (∀ b, Q b (u b) = v b) ∧ (∀ a, Q (a, 0) = Q₀ a) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj (Q z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj ((Q z.proj).symm z.snd)) := by
  intro f
  obtain ⟨U,hU,hUf,hUi,hU₀⟩ := retract_unit_section_transport u hu hnu
  obtain ⟨V,hV,hVf,hVi,hV₀⟩ := retract_unit_section_transport v hv hnv
  let Q (b : A × I) := (U b).trans ((Q₀ b.1).trans (V b).symm)
  let T := TotalSpace F (f *ᵖ E)
  have liftAction (L : (a : A) → E a ≃ₗᵢ[ℝ] E a)
      (hL : Continuous (fun z : TotalSpace F E => TotalSpace.mk' F z.proj (L z.proj z.snd))) :
      Continuous (fun z : T => TotalSpace.mk' F (E := f *ᵖ E) z.proj (L z.proj.1 z.snd)) :=
    (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.mpr
      ((Pullback.continuous_proj F E f).prodMk (hL.comp (Pullback.continuous_lift F E f)))
  refine ⟨Q, ?_, ?_, hVi.comp ((liftAction Q₀ hQ₀).comp hUf),
    hUi.comp ((liftAction (fun a => (Q₀ a).symm) hQ₀i).comp hVf)⟩
  · intro b
    change (V b).symm (Q₀ b.1 (U b (u b))) = v b
    exact (V b).symm_apply_eq.mpr ((congrArg (Q₀ b.1) (hU b)).trans ((hs b.1).trans (hV b).symm))
  · intro a
    ext x
    change (V (a, 0)).symm (Q₀ a (U (a, 0) x)) = Q₀ a x
    rw [hU₀, hV₀]
    rfl

end CriticalEmbedding.NewBatch05
