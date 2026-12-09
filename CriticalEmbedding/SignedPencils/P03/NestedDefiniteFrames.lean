import CriticalEmbedding.SignedPencils.P03.DefiniteFrameNeighborhood
import CriticalEmbedding.SignedPencils.P03.SchurPlaneTransversality
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Nested definite planes with a common generic frame

The small test plane must avoid the first exceptional cone. The larger
definite plane only has to carry that test plane and be transverse to
the other ambient strata. The two frame parameters are related by
restriction throughout.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology MeasureTheory
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A surjective linear map in Lebesgue coordinates pulls every almost
everywhere condition back to an almost everywhere condition. Split its
kernel off and use the product projection. -/
theorem euclidean_surjection_quasiMeasurePreserving {p q : ℕ}
    (R : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)) (hR : Function.Surjective R) :
    QuasiMeasurePreserving R volume volume := by
  let P := Fin p → ℝ
  let Q := Fin q → ℝ
  let K := R.ker
  obtain ⟨s,hs⟩ := R.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hR)
  have hright (y : Q) : R (s y) = y := DFunLike.congr_fun hs y
  let diff : P →ₗ[ℝ] P := LinearMap.id - s.comp R.toLinearMap
  let kj := diff.codRestrict K (by
    intro x
    change R (x - s (R x)) = 0
    rw [map_sub,hright,sub_self])
  let f := R.toLinearMap.prod kj
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      have h₁ : R x = R y := congrArg Prod.fst h
      have h₂ : x - s (R x) = y - s (R y) := congrArg Subtype.val (congrArg Prod.snd h)
      rw [h₁] at h₂
      simpa only [sub_add_cancel] using congrArg (fun v : P => v + s (R y)) h₂
    · rintro ⟨y,z⟩
      have hz : R (z : P) = 0 := z.property
      have hh : R (s y + (z:P)) = y := by rw [map_add,hright,hz,add_zero]
      refine ⟨s y+(z:P),Prod.ext hh (Subtype.ext ?_)⟩
      change s y + (z:P) - s (R (s y + (z:P))) = (z:P)
      rw [hh]
      abel
  let d := (LinearEquiv.ofBijective f hbij).toContinuousLinearEquiv
  let σ := (finBasis ℝ K).equivFun.toContinuousLinearEquiv
  let e := d.trans ((ContinuousLinearEquiv.refl ℝ Q).prodCongr σ)
  let M := Fin (finrank ℝ K) → ℝ
  let μ : Measure (Q × M) := (volume : Measure Q).prod volume
  have he : QuasiMeasurePreserving e volume μ :=
    ⟨e.continuous.measurable,absolutelyContinuous_of_isAddLeftInvariant (Measure.map e volume) μ
      (NeZero.ne μ)⟩
  have hp : QuasiMeasurePreserving (Prod.fst : Q × M → Q) μ volume :=
    Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Q)) (ν := (volume : Measure M))
  exact hp.comp he

/-- Restricting a full frame to an embedded source is a surjective
linear map on frame parameters. Thus full-measure elections for the
smaller frame may be imposed on the same larger frame. -/
theorem ae_nested_frame_restriction {t k : ℕ}
    (inc : (Fin t → ℝ) →L[ℝ] (Fin k → ℝ)) (hi : Function.Injective inc)
    (P : ((Fin t → ℝ) →L[ℝ] X) → Prop)
    (hp : ∀ᵐ y ∂volume, P (linearFrameCoordinates (Fin t → ℝ) X y)) :
    ∀ᵐ y ∂volume, P ((linearFrameCoordinates (Fin k → ℝ) X y).comp inc) := by
  let α := linearFrameCoordinates (Fin k → ℝ) X
  let β := linearFrameCoordinates (Fin t → ℝ) X
  let restrict : ((Fin k → ℝ) →L[ℝ] X) →L[ℝ] ((Fin t → ℝ) →L[ℝ] X) :=
    ContinuousLinearMap.precomp X inc
  let R := β.symm.toContinuousLinearMap.comp (restrict.comp α.toContinuousLinearMap)
  obtain ⟨retract,hr⟩ := inc.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hR : Function.Surjective R := by
    intro y
    let L := (β y).comp retract.toContinuousLinearMap
    have he : restrict L = β y := by
      ext z
      change β y (retract (inc z)) = β y z
      rw [show retract (inc z) = z from DFunLike.congr_fun hr z]
    refine ⟨α.symm L,?_⟩
    change β.symm (restrict (α (α.symm L))) = y
    rw [α.apply_symm_apply,he,β.symm_apply_apply]
  filter_upwards [(euclidean_surjection_quasiMeasurePreserving R hR).ae hp] with y hy
  change P (β (β.symm (restrict (α y)))) at hy
  rw [β.apply_symm_apply] at hy
  have hmap : restrict (α y) = (linearFrameCoordinates (Fin k → ℝ) X y).comp inc := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  exact hmap ▸ hy

/-- A nonempty open family of full signed frames whose fixed smaller
restriction avoids the exceptional cone. Only the test dimension t is
charged against the dimensions of the bad charts. -/
theorem exists_open_nested_definite_frames {ι : Type*} [Countable ι] {t k : ℕ}
    (inc : (Fin t → ℝ) →L[ℝ] (Fin k → ℝ)) (hinc : Function.Injective inc)
    (Q : QuadraticForm ℝ X) (s : ℝ) (hk : k ≤ signedInertiaIndex Q s)
    (A : Set X) (hA : IsClosed A) (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ A, t • x ∈ A)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + t < finrank ℝ X)
    (hcover : ∀ u ∈ A, u ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ c : ℝ, c ≠ 0 ∧ c • u = γ i z) :
    ∃ O : Set ((Fin k → ℝ) →L[ℝ] X), IsOpen O ∧ O.Nonempty ∧
      ∀ T ∈ O, SignedFrameAvoids Q s ∅ T ∧ SignedFrameAvoids Q s A (T.comp inc) := by
  classical
  obtain ⟨D,hD,hsg⟩ := exists_definite_testPlane_of_index Q s hk
  let V := Fin k → ℝ
  let e : V ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [V, Module.finrank_pi, Fintype.card_fin] using hD.symm)
  let T₀ := D.subtypeL.comp e.toContinuousLinearMap
  let T₁ := T₀.comp inc
  have hT₀ : SignedFrameAvoids Q s ∅ T₀ := by
    intro y hy
    refine ⟨hsg (T₀ y) (e y).property ?_,notMem_empty _⟩
    intro hzero
    apply hy
    exact e.injective ((Subtype.ext hzero).trans e.map_zero.symm)
  have hT₁ : Function.Injective T₁ := hT₀.injective.comp hinc
  let E := T₁.range
  have hE : finrank ℝ E = t := by simpa [E] using (LinearEquiv.ofInjective T₁.toLinearMap hT₁).symm.finrank_eq
  obtain ⟨W,hEW⟩ := E.exists_isCompl
  let π := (E.projectionOnto W hEW).toContinuousLinearMap
  let F := fun L : E →L[ℝ] W => T₀ + W.subtypeL.comp (L.comp (π.comp T₀))
  have hcont : Continuous F := by dsimp [F]; fun_prop
  let positive := {T : V →L[ℝ] X | SignedFrameAvoids Q s ∅ T}
  have hop : IsOpen positive := isOpen_signed_frames_avoiding_closed_cone Q s ∅ isClosed_empty
    (fun _ _ _ h => h.elim)
  have hz : F 0 = T₀ := by ext y; simp [F]
  obtain ⟨L,hL,havoid⟩ := exists_graph_plane_avoiding_images E W hEW (F ⁻¹' positive)
    (hop.preimage hcont) ⟨0,by
      change SignedFrameAvoids Q s ∅ (F 0)
      simpa only [hz] using hT₀⟩ a Z hZ γ hγ
    (fun i => by simpa only [hE] using hdim i)
  have hsgL : SignedFrameAvoids Q s ∅ (F L) := hL
  have hr : SignedFrameAvoids Q s A ((F L).comp inc) := by
    intro z hz
    obtain ⟨hs,_⟩ := hsgL (inc z) (fun hi => hz (hinc (hi.trans inc.map_zero.symm)))
    have hmem : (F L) (inc z) ∈ testPlaneGraph E W L := by
      let d : E := ⟨T₁ z,⟨z,rfl⟩⟩
      have hp : π (T₁ z) = d := E.projectionOnto_apply_left hEW d
      refine ⟨d,?_⟩
      change (T₁ z : X)+(L d : X) = T₁ z+(L (π (T₁ z)) : X)
      rw [hp]
    refine ⟨hs,?_⟩
    intro hbad
    have hne : (F L) (inc z) ≠ 0 := by intro he; simpa [he] using hs
    obtain ⟨i,y,hy,c,hc,he⟩ := hcover _ hbad hne
    exact havoid i y hy (he ▸ smul_ne_zero hc hne) (he ▸ (testPlaneGraph E W L).smul_mem c hmem)
  let O := positive ∩ {T : V →L[ℝ] X | SignedFrameAvoids Q s A (T.comp inc)}
  have hc : Continuous (fun T : V →L[ℝ] X => T.comp inc) := by fun_prop
  refine ⟨O,hop.inter ((isOpen_signed_frames_avoiding_closed_cone Q s A hA hcone).preimage hc),
    ⟨F L,hsgL,hr⟩,fun _ h => h⟩


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Regular ambient pencil points retain their true kernel-to-cokernel
surjectivity on the displayed frame. -/
def FramePencilTransverse {k : ℕ} (A : X →L[ℝ] (V →L[ℝ] W)) (T : (Fin k → ℝ) →L[ℝ] X) : Prop :=
  ∀ w, w ≠ 0 → Function.Surjective ((rankQNormalBlock (A (T w))).comp A) →
    Function.Surjective ((rankQNormalBlock (A (T w))).comp (A.comp T))

/-- Elect the two nested frames simultaneously. The small restriction
avoids the closed cone; the large frame is transverse to the ambient
regular conic systems. The actual Schur normal is transverse on both
frames at every regular ambient pencil point. -/
theorem exists_nested_definite_transverse_frames {ι κ : Type*} [Countable ι] [Countable κ]
    {t k : ℕ} (htk : t ≤ k) (A : X →L[ℝ] (V →L[ℝ] W))
    (Q : QuadraticForm ℝ X) (s : ℝ) (hk : k ≤ signedInertiaIndex Q s)
    (bad : Set X) (hbad : IsClosed bad) (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ bad, t • x ∈ bad)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + t < finrank ℝ X)
    (hcover : ∀ u ∈ bad, u ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ c : ℝ, c ≠ 0 ∧ c • u = γ i z)
    (E : κ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (U : κ → Set X) (hU : ∀ i, IsOpen (U i))
    (ρ : ∀ i, X → E i) (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i)) (p : κ → ℕ)
    (hconeU : ∀ i (c : ℝ), c ≠ 0 → ∀ x, c • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (c : ℝ), c ≠ 0 → ∀ x ∈ U i, ρ i (c • x) = c^(p i) • ρ i x) :
    ∃ (T : (Fin k → ℝ) →L[ℝ] X) (inc : (Fin t → ℝ) →L[ℝ] (Fin k → ℝ)),
      Function.Injective inc ∧ SignedFrameAvoids Q s ∅ T ∧ SignedFrameAvoids Q s bad (T.comp inc) ∧
      FramePencilTransverse A T ∧ FramePencilTransverse A (T.comp inc) ∧
      ∀ i w, w ≠ 0 → T w ∈ U i → ρ i (T w) = 0 → Function.Surjective (fderiv ℝ (ρ i) (T w)) →
        Function.Surjective ((fderiv ℝ (ρ i) (T w)).comp T) := by
  classical
  have hdimtk : finrank ℝ (Fin t → ℝ) ≤ finrank ℝ (Fin k → ℝ) := by simpa using htk
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hdimtk
  let inc := f.toContinuousLinearMap
  obtain ⟨O,hO,hne,hopen⟩ := exists_open_nested_definite_frames inc hf Q s hk bad hbad hcone
    a Z hZ γ hγ hdim hcover
  let e := linearFrameCoordinates (Fin k → ℝ) X
  have hsmall : ∀ᵐ θ ∂volume, FramePencilTransverse A ((e θ).comp inc) :=
    ae_nested_frame_restriction inc hf (FramePencilTransverse A) (ae_linearFrame_transverse_actual_pencil A)
  have hbig : ∀ᵐ θ ∂volume, FramePencilTransverse A (e θ) := ae_linearFrame_transverse_actual_pencil A
  let U' := fun i => regularConicDomain (U i) (ρ i)
  have hB := ae_linearFrame_transverse_conic_charts (k := k) E U'
    (fun i => isOpen_regularConicDomain (U i) (hU i) (ρ i) (hρ i)) ρ
    (fun i => (hρ i).mono (fun _ hx => hx.1)) (fun _ _ hx => hx.2) p
    (fun i => regularConicDomain_smul_iff (U i) (hU i) (ρ i) (hρ i) (p i) (hconeU i) (hscale i))
    (fun i c hc x hx => hscale i c hc x hx.1)
  have hpos := (hO.preimage e.continuous).measure_pos volume (hne.preimage e.surjective)
  obtain ⟨θ,hθ,hs,hb,hb'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae (hsmall.and (hbig.and hB)))
  exact ⟨e θ,inc,hf,(hopen _ hθ).1,(hopen _ hθ).2,hb,hs,
    fun i w hw hi hz hr => hb' i w hw ⟨hi,hr⟩ hz⟩

end CriticalEmbedding.SignedPencils.P03
