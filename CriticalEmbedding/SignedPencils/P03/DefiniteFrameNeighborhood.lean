import CriticalEmbedding.SignedPencils.P03.DefinitePlaneAvoidance

/-! # An open family of definite frames after avoiding a projective bad set

The bad set here is the closed real cone of the original projective
exceptional locus. Once an actual definite plane avoids its nonzero
directions, compactness of the unit sphere gives a nonempty open family
of frames with both properties. A later almost-everywhere transversality
election can therefore keep the already elected sign and avoidance.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Metric Filter Topology
open scoped ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def SignedFrameAvoids (Q : QuadraticForm ℝ X) (s : ℝ) (A : Set X) (T : Y →L[ℝ] X) : Prop :=
  ∀ y : Y, y ≠ 0 → 0 < s * Q (T y) ∧ T y ∉ A

private theorem signedFrameAvoids_iff_unit (Q : QuadraticForm ℝ X) (s : ℝ) (A : Set X)
    (hcone : ∀ a : ℝ, a ≠ 0 → ∀ x ∈ A, a • x ∈ A) (T : Y →L[ℝ] X) :
    SignedFrameAvoids Q s A T ↔
      ∀ y ∈ sphere (0:Y) 1, 0 < s * Q (T y) ∧ T y ∉ A := by
  constructor
  · intro h y hy
    apply h y
    intro hz
    simp [hz] at hy
  · intro h y hy
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let a := ‖y‖⁻¹
    have ha : 0 < a := inv_pos.mpr hn
    have hu : a • y ∈ sphere (0:Y) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hy
    obtain ⟨hpos,havoid⟩ := h (a • y) hu
    have hs : 0 < (a*a) * (s * Q (T y)) := by
      have he : s * Q (T (a • y)) = (a*a) * (s * Q (T y)) := by
        rw [map_smul,Q.map_smul]
        simp only [smul_eq_mul]
        ring
      rwa [he] at hpos
    refine ⟨(mul_pos_iff_of_pos_left (mul_pos ha ha)).mp hs,?_⟩
    intro hmem
    apply havoid
    rw [map_smul]
    exact hcone a ha.ne' (T y) hmem

/-- Positive definiteness of the pullback supplies injectivity of the
actual frame; it is not a separate assumption on a candidate parameter. -/
theorem SignedFrameAvoids.injective {Q : QuadraticForm ℝ X} {s : ℝ} {A : Set X}
    {T : Y →L[ℝ] X} (h : SignedFrameAvoids Q s A T) : Function.Injective T := by
  intro v w hvw
  have hz : T (v-w) = 0 := by rw [map_sub,hvw,sub_self]
  by_contra hne
  have hp := (h (v-w) (sub_ne_zero.mpr hne)).1
  exact (lt_irrefl (0 : ℝ)) (by simpa only [hz,map_zero,mul_zero] using hp)

/-- Compactness is used on the original unit sphere, with the actual
linear evaluation map. Thus the whole family retains both the strict
quadratic sign and avoidance of the same closed cone. -/
theorem isOpen_signed_frames_avoiding_closed_cone (Q : QuadraticForm ℝ X) (s : ℝ) (A : Set X)
    (hA : IsClosed A) (hcone : ∀ a : ℝ, a ≠ 0 → ∀ x ∈ A, a • x ∈ A) :
    IsOpen {T : Y →L[ℝ] X | SignedFrameAvoids Q s A T} := by
  let eval : (Y →L[ℝ] X) × Y → X := fun p => p.1 p.2
  have he : Continuous eval := continuous_fst.clm_apply continuous_snd
  let U : Set ((Y →L[ℝ] X) × Y) := {p | 0 < s * Q (eval p) ∧ eval p ∉ A}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_const.mul ((continuous_real_quadratic Q).comp he))).inter
      (hA.isOpen_compl.preimage he)
  apply isOpen_iff_mem_nhds.mpr
  intro T hT
  have hprod : ({T} : Set (Y →L[ℝ] X)) ×ˢ sphere (0:Y) 1 ⊆ U := by
    rintro ⟨L,y⟩ ⟨hL,hy⟩
    have hLT : L = T := mem_singleton_iff.mp hL
    subst L
    exact (signedFrameAvoids_iff_unit Q s A hcone T).mp hT y hy
  obtain ⟨V,O,hV,_,hTV,hSO,hgood⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:Y) 1) hU hprod
  apply Filter.mem_of_superset (hV.mem_nhds (hTV (mem_singleton T)))
  intro L hL
  apply (signedFrameAvoids_iff_unit Q s A hcone L).mpr
  intro y hy
  exact hgood (show (L,y) ∈ V ×ˢ O from ⟨hL,hSO hy⟩)

/-- A concrete avoiding definite plane gives an open family on any
source of the same finite dimension. All members remain injective and
their actual ranges have the prescribed sign and avoidance. -/
theorem exists_open_frames_from_definite_plane (Q : QuadraticForm ℝ X) (s : ℝ) (A : Set X)
    (hA : IsClosed A) (hcone : ∀ a : ℝ, a ≠ 0 → ∀ x ∈ A, a • x ∈ A)
    (D : Submodule ℝ X) (hD : finrank ℝ D = finrank ℝ Y)
    (hs : ∀ x ∈ D, x ≠ 0 → 0 < s * Q x)
    (havoid : ∀ x ∈ D, x ≠ 0 → x ∉ A) :
    ∃ O : Set (Y →L[ℝ] X), IsOpen O ∧ O.Nonempty ∧
      ∀ T ∈ O, Function.Injective T ∧ finrank ℝ T.range = finrank ℝ Y ∧
        (∀ x ∈ T.range, x ≠ 0 → 0 < s * Q x) ∧
        ∀ x ∈ T.range, x ≠ 0 → x ∉ A := by
  let e : Y ≃ₗ[ℝ] D := LinearEquiv.ofFinrankEq Y D hD.symm
  let T : Y →L[ℝ] X := D.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hinj : Function.Injective T := Subtype.val_injective.comp e.injective
  have hT : SignedFrameAvoids Q s A T := by
    intro y hy
    have hne : T y ≠ 0 := fun h => hy (hinj (h.trans T.map_zero.symm))
    exact ⟨hs (T y) (e y).property hne,havoid (T y) (e y).property hne⟩
  refine ⟨{T | SignedFrameAvoids Q s A T},isOpen_signed_frames_avoiding_closed_cone Q s A hA hcone,
    ⟨T,hT⟩,?_⟩
  intro L hL
  have hi : Function.Injective L := hL.injective
  refine ⟨hi,(LinearEquiv.ofInjective L.toLinearMap hi).symm.finrank_eq,?_,?_⟩
  · rintro _ ⟨y,rfl⟩ hy
    exact (hL y (fun hz => hy (hz ▸ L.map_zero))).1
  · rintro _ ⟨y,rfl⟩ hy
    exact (hL y (fun hz => hy (hz ▸ L.map_zero))).2

/-- The direction charts are used only to elect the first plane. Closed
homogeneous bad data then turn its avoidance into an actual open set of
full frames, ready for a simultaneous transversality election. -/
theorem exists_open_definite_frames_avoiding_bad {ι : Type*} [Countable ι]
    (Q : QuadraticForm ℝ X) (s : ℝ) (hk : finrank ℝ Y ≤ signedInertiaIndex Q s)
    (A : Set X) (hA : IsClosed A) (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ A, t • x ∈ A)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + finrank ℝ Y < finrank ℝ X)
    (hcover : ∀ u ∈ A, u ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z) :
    ∃ O : Set (Y →L[ℝ] X), IsOpen O ∧ O.Nonempty ∧
      ∀ T ∈ O, Function.Injective T ∧ finrank ℝ T.range = finrank ℝ Y ∧
        (∀ x ∈ T.range, x ≠ 0 → 0 < s * Q x) ∧
        ∀ x ∈ T.range, x ≠ 0 → x ∉ A := by
  obtain ⟨D,hD,hpos,havoid⟩ := exists_definite_plane_avoiding_images Q s hk a Z hZ γ hγ hdim
  apply exists_open_frames_from_definite_plane Q s A hA hcone D hD hpos
  intro u hu hne hbad
  obtain ⟨i,z,hz,t,ht,he⟩ := hcover u hbad hne
  exact havoid i z hz (he ▸ smul_ne_zero ht hne) (he ▸ D.smul_mem t hu)

end CriticalEmbedding.SignedPencils.P03

