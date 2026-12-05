import CriticalEmbedding.NewBatch05.UnitSubdivision
import CriticalEmbedding.NewBatch05.FiniteTransport
import Mathlib.Topology.VectorBundle.Riemannian

/-! # Intrinsic continuous transport along a unit-section homotopy

All rotations act in the same actual fiber. The continuity proof uses
the continuous bundle metric and linear operations in arbitrary vector
bundle charts, without choosing a global frame or an orthonormal atlas.
-/

set_option autoImplicit false
noncomputable section

open Bundle Filter
open scoped Topology unitInterval

namespace CriticalEmbedding.NewBatch05
open Installation.PulseRotation

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {X : Type*} [TopologicalSpace X] {b : X → B}

omit [IsContinuousRiemannianBundle F E] in
/-- Addition of two continuous maps into the same actual fibers. -/
theorem continuous_bundle_add {v w : (x : X) → E (b x)}
    (hv : Continuous (fun x => TotalSpace.mk' F (b x) (v x)))
    (hw : Continuous (fun x => TotalSpace.mk' F (b x) (w x))) :
    Continuous (fun x => TotalSpace.mk' F (b x) (v x + w x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hvx := (FiberBundle.continuousAt_totalSpace F _ (x₀ := x)).mp hv.continuousAt
  have hwx := (FiberBundle.continuousAt_totalSpace F _ (x₀ := x)).mp hw.continuousAt
  apply (FiberBundle.continuousAt_totalSpace F _).mpr
  refine ⟨hvx.1, ?_⟩
  apply (hvx.2.add hwx.2).congr_of_eventuallyEq
  let e := trivializationAt F E (b x)
  have he : ∀ᶠ y in 𝓝 x, b y ∈ e.baseSet :=
    hvx.1.eventually (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E (b x)))
  filter_upwards [he] with y hy
  exact (e.linear ℝ hy).map_add (v y) (w y)

omit [IsContinuousRiemannianBundle F E] in
/-- Scalar multiplication of a continuous map into varying fibers. -/
theorem continuous_bundle_smul {v : (x : X) → E (b x)} {c : X → ℝ}
    (hc : Continuous c)
    (hv : Continuous (fun x => TotalSpace.mk' F (b x) (v x))) :
    Continuous (fun x => TotalSpace.mk' F (b x) (c x • v x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hvx := (FiberBundle.continuousAt_totalSpace F _ (x₀ := x)).mp hv.continuousAt
  apply (FiberBundle.continuousAt_totalSpace F _).mpr
  refine ⟨hvx.1, ?_⟩
  apply (hc.continuousAt.smul hvx.2).congr_of_eventuallyEq
  let e := trivializationAt F E (b x)
  have he : ∀ᶠ y in 𝓝 x, b y ∈ e.baseSet :=
    hvx.1.eventually (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E (b x)))
  filter_upwards [he] with y hy
  exact (e.linear ℝ hy).map_smul (c y) (v y)

omit [IsContinuousRiemannianBundle F E] in
/-- Subtraction in the same varying fibers. -/
theorem continuous_bundle_sub {v w : (x : X) → E (b x)}
    (hv : Continuous (fun x => TotalSpace.mk' F (b x) (v x)))
    (hw : Continuous (fun x => TotalSpace.mk' F (b x) (w x))) :
    Continuous (fun x => TotalSpace.mk' F (b x) (v x - w x)) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    continuous_bundle_add hv (continuous_bundle_smul (c := fun _ => (-1 : ℝ))
      continuous_const hw)

/-- The existing Rodrigues formula is continuous on the total space of
a continuous Riemannian bundle wherever its denominator is nonzero. -/
theorem continuous_bundle_rotation
    {p k v : (x : X) → E (b x)}
    (hp : Continuous (fun x => TotalSpace.mk' F (b x) (p x)))
    (hk : Continuous (fun x => TotalSpace.mk' F (b x) (k x)))
    (hv : Continuous (fun x => TotalSpace.mk' F (b x) (v x)))
    (hden : ∀ x, 1 + inner ℝ (p x) (k x) ≠ 0) :
    Continuous (fun x => TotalSpace.mk' F (b x) (rotation (p x) (k x) (v x))) := by
  have hskew {w : (x : X) → E (b x)}
      (hw : Continuous (fun x => TotalSpace.mk' F (b x) (w x))) :
      Continuous (fun x => TotalSpace.mk' F (b x) (skew (p x) (k x) (w x))) := by
    simpa only [skew, sub_apply, InnerProductSpace.rankOne_apply] using
      continuous_bundle_sub (continuous_bundle_smul (hp.inner_bundle hw) hk)
        (continuous_bundle_smul (hk.inner_bundle hw) hp)
  have hd := hskew hv
  have hdd := hskew hd
  have hq : Continuous (fun x => (1 + inner ℝ (p x) (k x))⁻¹) :=
    (continuous_const.add (hp.inner_bundle hk)).inv₀ hden
  simpa only [rotation, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.comp_apply] using
    continuous_bundle_add (continuous_bundle_add hv hd) (continuous_bundle_smul hq hdd)


/-- A finite chain of continuous unit sections transports any continuous
map into the same fibers continuously. -/
theorem continuous_finiteTransport_apply
    (u : ℕ → (x : X) → E (b x)) (m : ℕ)
    (hu : ∀ j, Continuous (fun x => TotalSpace.mk' F (b x) (u j x)))
    (hunit : ∀ j x, ‖u j x‖ = 1)
    (hden : ∀ j < m, ∀ x, 1 + inner ℝ (u j x) (u (j + 1) x) ≠ 0)
    {v : (x : X) → E (b x)}
    (hv : Continuous (fun x => TotalSpace.mk' F (b x) (v x))) :
    Continuous (fun x => TotalSpace.mk' F (b x)
      (finiteTransport (fun j => u j x) m (v x))) := by
  induction m with
  | zero => simpa only [finiteTransport_zero_apply] using hv
  | succ m ih =>
    have hold := ih (fun j hj x => hden j (Nat.lt_succ_of_lt hj) x)
    have hnext := continuous_bundle_rotation (hu m) (hu (m + 1)) hold
      (hden m (Nat.lt_succ_self m))
    apply hnext.congr
    intro x
    congr 1
    exact (lineRotation_apply_eq_rotation _ _ (hunit m x) (hunit (m + 1) x)
      (hden m (Nat.lt_succ_self m) x) _).symm

/-- The actual inverse finite chain is continuous as well. The order of
the inverse steps is reversed. -/
theorem continuous_finiteTransport_symm_apply
    (u : ℕ → (x : X) → E (b x)) (m : ℕ)
    (hu : ∀ j, Continuous (fun x => TotalSpace.mk' F (b x) (u j x)))
    (hunit : ∀ j x, ‖u j x‖ = 1)
    (hden : ∀ j < m, ∀ x, 1 + inner ℝ (u j x) (u (j + 1) x) ≠ 0)
    {v : (x : X) → E (b x)}
    (hv : Continuous (fun x => TotalSpace.mk' F (b x) (v x))) :
    Continuous (fun x => TotalSpace.mk' F (b x)
      ((finiteTransport (fun j => u j x) m).symm (v x))) := by
  induction m generalizing v with
  | zero => exact hv
  | succ m ih =>
    have hrev : ∀ x, 1 + inner ℝ (u (m + 1) x) (u m x) ≠ 0 := by
      intro x
      simpa only [real_inner_comm (u (m + 1) x) (u m x)] using
        hden m (Nat.lt_succ_self m) x
    have hnext := continuous_bundle_rotation (hu (m + 1)) (hu m) hv hrev
    have hinv : Continuous (fun x => TotalSpace.mk' F (b x)
        ((lineRotation (u m x) (u (m + 1) x)).symm (v x))) := by
      apply hnext.congr
      intro x
      congr 1
      exact (lineRotation_symm_apply_eq_reverse_rotation _ _ (hunit m x)
        (hunit (m + 1) x) (hden m (Nat.lt_succ_self m) x) _).symm
    simpa only [finiteTransport_succ_symm_apply] using
      ih (fun j hj x => hden j (Nat.lt_succ_of_lt hj) x) hinv

/-- A finite chain gives an actual homeomorphism of the entire bundle
total space. Its fiber map is the constructed linear isometry. -/
def finiteBundleTransport
    (u : ℕ → (x : B) → E x) (m : ℕ)
    (hu : ∀ j, Continuous (fun x => TotalSpace.mk' F x (u j x)))
    (hunit : ∀ j x, ‖u j x‖ = 1)
    (hden : ∀ j < m, ∀ x, 1 + inner ℝ (u j x) (u (j + 1) x) ≠ 0) :
    TotalSpace F E ≃ₜ TotalSpace F E where
  toFun z := TotalSpace.mk' F z.proj (finiteTransport (fun j => u j z.proj) m z.snd)
  invFun z := TotalSpace.mk' F z.proj ((finiteTransport (fun j => u j z.proj) m).symm z.snd)
  left_inv z := by
    cases z
    simp
  right_inv z := by
    cases z
    simp
  continuous_toFun := continuous_finiteTransport_apply
    (fun j z => u j z.proj) m
    (fun j => (hu j).comp (FiberBundle.continuous_proj F E))
    (fun j z => hunit j z.proj) (fun j hj z => hden j hj z.proj)
    continuous_id
  continuous_invFun := continuous_finiteTransport_symm_apply
    (fun j z => u j z.proj) m
    (fun j => (hu j).comp (FiberBundle.continuous_proj F E))
    (fun j z => hunit j z.proj) (fun j hj z => hden j hj z.proj)
    continuous_id

/-- The transport has no effect on the base point. -/
@[simp] theorem finiteBundleTransport_proj
    (u : ℕ → (x : B) → E x) (m : ℕ)
    (hu : ∀ j, Continuous (fun x => TotalSpace.mk' F x (u j x)))
    (hunit : ∀ j x, ‖u j x‖ = 1)
    (hden : ∀ j < m, ∀ x, 1 + inner ℝ (u j x) (u (j + 1) x) ≠ 0)
    (z : TotalSpace F E) :
    (finiteBundleTransport u m hu hunit hden z).proj = z.proj := rfl

/-- A genuine continuous unit-section homotopy yields a single continuous
fiberwise isometry between its endpoint lines and their complements.
The same operator and inverse act on the actual bundle total space. -/
theorem exists_unit_homotopy_transport [CompactSpace B]
    (H : I → (x : B) → E x)
    (hH : Continuous (fun p : I × B => TotalSpace.mk' F p.2 (H p.1 p.2)))
    (hunit : ∀ t x, ‖H t x‖ = 1) :
    ∃ Q : (x : B) → E x ≃ₗᵢ[ℝ] E x,
      (∀ x, Q x (H 0 x) = H 1 x) ∧
      Continuous (fun z : TotalSpace F E => TotalSpace.mk' F z.proj (Q z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F E =>
        TotalSpace.mk' F z.proj ((Q z.proj).symm z.snd)) ∧
      (∀ x, (∀ t, H t x = H 0 x) → Q x = LinearIsometryEquiv.refl ℝ (E x)) := by
  obtain ⟨m, t, ht0, htm, _, hpos⟩ := exists_unit_rotation_subdivision H hH hunit
  let u (j : ℕ) (x : B) : E x := H (t j) x
  have hu (j : ℕ) : Continuous (fun x => TotalSpace.mk' F x (u j x)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  have hun (j : ℕ) (x : B) : ‖u j x‖ = 1 := hunit (t j) x
  have hden (j : ℕ) (hj : j < m) (x : B) :
      1 + inner ℝ (u j x) (u (j + 1) x) ≠ 0 := (hpos j hj x).ne'
  let Q (x : B) : E x ≃ₗᵢ[ℝ] E x := finiteTransport (fun j => u j x) m
  refine ⟨Q, ?_, (finiteBundleTransport u m hu hun hden).continuous_toFun,
    (finiteBundleTransport u m hu hun hden).continuous_invFun, ?_⟩
  · intro x
    have hs := finiteTransport_sends (fun j => u j x) m
      (fun j _ => hun j x) (fun j hj => hden j hj x)
    simpa only [u, ht0, htm] using hs
  · intro x hx
    apply finiteTransport_eq_refl_of_constant
    intro j _
    exact (hx (t j)).trans (hx (t 0)).symm



/-- The actual perpendicular bundle, represented as a subspace of the
ambient total space with its induced topology. -/
abbrev OrthogonalTotalSpace (p : (x : B) → E x) :=
  {z : TotalSpace F E // inner ℝ (p z.proj) z.snd = 0}

/-- Restrict one continuous fiberwise isometry and its continuous inverse
to the two perpendicular total spaces. -/
def perpendicularBundleHomeomorph (p k : (x : B) → E x)
    (Q : (x : B) → E x ≃ₗᵢ[ℝ] E x)
    (hsend : ∀ x, Q x (p x) = k x)
    (hQ : Continuous (fun z : TotalSpace F E =>
      TotalSpace.mk' F z.proj (Q z.proj z.snd)))
    (hQi : Continuous (fun z : TotalSpace F E =>
      TotalSpace.mk' F z.proj ((Q z.proj).symm z.snd))) :
    OrthogonalTotalSpace (F := F) p ≃ₜ OrthogonalTotalSpace (F := F) k := by
  let e : TotalSpace F E ≃ₜ TotalSpace F E := {
    toFun := fun z => TotalSpace.mk' F z.proj (Q z.proj z.snd)
    invFun := fun z => TotalSpace.mk' F z.proj ((Q z.proj).symm z.snd)
    left_inv := by
      rintro ⟨x, v⟩
      change TotalSpace.mk' F x ((Q x).symm (Q x v)) = TotalSpace.mk' F x v
      rw [LinearIsometryEquiv.symm_apply_apply]
    right_inv := by
      rintro ⟨x, v⟩
      change TotalSpace.mk' F x (Q x ((Q x).symm v)) = TotalSpace.mk' F x v
      rw [LinearIsometryEquiv.apply_symm_apply]
    continuous_toFun := hQ
    continuous_invFun := hQi }
  apply e.subtype
  intro z
  change inner ℝ (p z.proj) z.snd = 0 ↔ inner ℝ (k z.proj) (Q z.proj z.snd) = 0
  rw [← hsend z.proj, (Q z.proj).inner_map_map]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
@[simp] theorem perpendicularBundleHomeomorph_proj
    (p k : (x : B) → E x) (Q : (x : B) → E x ≃ₗᵢ[ℝ] E x)
    (hsend : ∀ x, Q x (p x) = k x)
    (hQ : Continuous (fun z : TotalSpace F E =>
      TotalSpace.mk' F z.proj (Q z.proj z.snd)))
    (hQi : Continuous (fun z : TotalSpace F E =>
      TotalSpace.mk' F z.proj ((Q z.proj).symm z.snd)))
    (z : OrthogonalTotalSpace (F := F) p) :
    (perpendicularBundleHomeomorph p k Q hsend hQ hQi z).val.proj = z.val.proj := rfl

/-- The complement transport exists on the induced total-space topologies
and preserves the base. Its fiber maps are restrictions of the same
constructed isometries, not independently selected equivalences. -/
theorem exists_unit_homotopy_complement_homeomorph [CompactSpace B]
    (H : I → (x : B) → E x)
    (hH : Continuous (fun p : I × B => TotalSpace.mk' F p.2 (H p.1 p.2)))
    (hunit : ∀ t x, ‖H t x‖ = 1) :
    ∃ Q : (x : B) → E x ≃ₗᵢ[ℝ] E x,
      ∃ hsend : ∀ x, Q x (H 0 x) = H 1 x,
      ∃ Ψ : OrthogonalTotalSpace (F := F) (H 0) ≃ₜ
          OrthogonalTotalSpace (F := F) (H 1),
        (∀ z, (Ψ z).val = TotalSpace.mk' F z.val.proj (Q z.val.proj z.val.snd)) ∧
        (∀ z, (Ψ z).val.proj = z.val.proj) ∧
        (∀ x (v : (ℝ ∙ H 0 x)ᗮ),
          (perpendicularEquiv (Q x) (hsend x) v : E x) = Q x v) := by
  obtain ⟨Q, hsend, hQ, hQi, _⟩ := exists_unit_homotopy_transport H hH hunit
  exact ⟨Q, hsend, perpendicularBundleHomeomorph (H 0) (H 1) Q hsend hQ hQi,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩


end CriticalEmbedding.NewBatch05

