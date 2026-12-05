import CriticalEmbedding.NewBatch05.BundleTransport
import CriticalEmbedding.NewBatch05.PullbackInterval

/-! # Transport of the actual perpendicular spaces on an interval pullback

The pulse changes the two unit sections, while the vectors at a given base
point always belong to the same original metric fiber. We use that metric
for the inner products and finite rotations, and the induced pullback
topology for the forward and inverse bundle maps.
-/

noncomputable section
open Bundle Set
open scoped unitInterval Topology

namespace CriticalEmbedding.NewBatch05

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- A homotopy over a compact pullback base gives one isometry in each
original fiber, with continuous forward and inverse maps in the pullback
total space. On fibers where the homotopy is constant this is the identity. -/
theorem exists_pullback_unit_homotopy_transport [CompactSpace B] (f : B → A)
    (H : I → (b : B) → E (f b))
    (hH : Continuous (fun y : I × B =>
      TotalSpace.mk' F (E := f *ᵖ E) y.2 (H y.1 y.2)))
    (hunit : ∀ t b, ‖H t b‖ = 1) :
    ∃ Q : (b : B) → E (f b) ≃ₗᵢ[ℝ] E (f b),
      (∀ b, Q b (H 0 b) = H 1 b) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj (Q z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj ((Q z.proj).symm z.snd)) ∧
      ∀ b, (∀ t, H t b = H 0 b) → Q b = LinearIsometryEquiv.refl ℝ (E (f b)) := by
  have hH' : Continuous (fun y : I × B =>
      TotalSpace.mk' F (f y.2) (H y.1 y.2)) :=
    (Pullback.continuous_lift F E f).comp hH
  let G : Set ((I × I) × B) := {y | 0 < inner ℝ (H y.1.1 y.2) (H y.1.2 y.2)}
  have hG : IsOpen G := by
    have hleft : Continuous (fun y : (I × I) × B =>
        TotalSpace.mk' F (f y.2) (H y.1.1 y.2)) :=
      hH'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hright : Continuous (fun y : (I × I) × B =>
        TotalSpace.mk' F (f y.2) (H y.1.2 y.2)) :=
      hH'.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact isOpen_lt continuous_const (hleft.inner_bundle hright)
  have hdiag (t : I) (b : B) : ((t,t),b) ∈ G := by
    change 0 < inner ℝ (H t b) (H t b)
    rw [inner_self_eq_one_of_norm_eq_one (hunit t b)]
    exact zero_lt_one
  obtain ⟨m,t,ht0,htm,hmono,hmesh⟩ := exists_uniform_relation_subdivision G hG hdiag
  let u (j : ℕ) (b : B) := H (t j) b
  have hden (j : ℕ) (b : B) : 1 + inner ℝ (u j b) (u (j + 1) b) ≠ 0 := by
    have hle := hmono (Nat.le_succ j)
    have hp : 0 < inner ℝ (u j b) (u (j + 1) b) :=
      hmesh j _ ⟨le_rfl, hle⟩ _ ⟨hle, le_rfl⟩ b
    exact (add_pos zero_lt_one hp).ne'
  let T := TotalSpace F (f *ᵖ E)
  let Q (b : B) := finiteTransport (fun j => u j b) m
  have hproj : Continuous (fun z : T => z.proj) := Pullback.continuous_proj F E f
  have hvec : Continuous (fun z : T => TotalSpace.mk' F (f z.proj) z.snd) :=
    Pullback.continuous_lift F E f
  have hslices (j : ℕ) : Continuous (fun z : T =>
      TotalSpace.mk' F (f z.proj) (u j z.proj)) :=
    hH'.comp (continuous_const.prodMk hproj)
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro b
    have hs := finiteTransport_sends (fun j => u j b) m
      (fun j _ => hunit (t j) b) (fun j _ => hden j b)
    simpa only [Q, u, ht0, htm] using hs
  · have hfwd := continuous_finiteTransport_apply (b := fun z : T => f z.proj)
      (fun j z => u j z.proj) m hslices (fun j z => hunit (t j) z.proj)
      (fun j _ z => hden j z.proj) hvec
    exact (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.mpr (hproj.prodMk hfwd)
  · have hrev := continuous_finiteTransport_symm_apply (b := fun z : T => f z.proj)
      (fun j z => u j z.proj) m hslices (fun j z => hunit (t j) z.proj)
      (fun j _ z => hden j z.proj) hvec
    exact (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.mpr (hproj.prodMk hrev)
  · intro b hb
    exact finiteTransport_eq_refl_of_constant _ _ (fun j _ => (hb (t j)).trans (hb (t 0)).symm)

private local instance pullbackTransportNormed (f : B → A) (b : B) :
    NormedAddCommGroup ((f *ᵖ E) b) := inferInstanceAs (NormedAddCommGroup (E (f b)))

private local instance pullbackTransportInner (f : B → A) (b : B) :
    InnerProductSpace ℝ ((f *ᵖ E) b) := inferInstanceAs (InnerProductSpace ℝ (E (f b)))

/-- A homotopy on the zero slice yields a homeomorphism of the actual
endpoint perpendicular total spaces over the entire pulse interval.
Both restrictions are taken from the same ambient fiber isometries. -/
theorem exists_interval_slice_complement_transport [CompactSpace A]
    (u v : (z : A × I) → E z.1)
    (hu : Continuous (fun z : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) z (u z)))
    (hv : Continuous (fun z : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) z (v z)))
    (hunitU : ∀ z, ‖u z‖ = 1) (hunitV : ∀ z, ‖v z‖ = 1)
    (H₀ : I → (a : A) → E a)
    (hH₀ : Continuous (fun y : I × A => TotalSpace.mk' F y.2 (H₀ y.1 y.2)))
    (hunit₀ : ∀ t a, ‖H₀ t a‖ = 1)
    (hstart : ∀ a, H₀ 0 a = u (a, 0)) (hend : ∀ a, H₀ 1 a = v (a, 0)) :
    let f : A × I → A := Prod.fst
    ∃ Q : (b : A × I) → E b.1 ≃ₗᵢ[ℝ] E b.1,
      (∀ b, Q b (u b) = v b) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj (Q z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj ((Q z.proj).symm z.snd)) ∧
      ∃ Ψ : OrthogonalTotalSpace (F := F) (E := f *ᵖ E) u ≃ₜ
          OrthogonalTotalSpace (F := F) (E := f *ᵖ E) v,
        (∀ z, (Ψ z).val = TotalSpace.mk' F (E := f *ᵖ E) z.val.proj
          (Q z.val.proj z.val.snd)) ∧
        ∀ z, (Ψ.symm z).val = TotalSpace.mk' F (E := f *ᵖ E) z.val.proj
          ((Q z.val.proj).symm z.val.snd) := by
  intro f
  obtain ⟨H,hH,hn,h0,h1⟩ :=
    exists_pullback_interval_unit_homotopy u v hu hv hunitU hunitV H₀ hH₀ hunit₀ hstart hend
  obtain ⟨Q,hQ,hfwd,hrev,_⟩ := exists_pullback_unit_homotopy_transport (E := E) f H hH hn
  have h : ∀ b, Q b (u b) = v b := fun b => by rw [← h0, ← h1, hQ]
  exact ⟨Q, h, hfwd, hrev, perpendicularBundleHomeomorph (F := F) (E := f *ᵖ E)
    u v Q h hfwd hrev, fun _ => rfl, fun _ => rfl⟩

end CriticalEmbedding.NewBatch05
