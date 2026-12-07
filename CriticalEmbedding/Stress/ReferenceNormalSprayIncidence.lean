import CriticalEmbedding.Stress.ReferenceNormalSprayLocalKernelChart
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull

open Manifold GlobalEmbedding.Paper MeasureTheory Set
open scoped ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

/-- In a joint chart the second reading may enter the bad-fiber parametrization.
A parameter direction realizing `(v,0)` varies only the first reading. -/
private theorem graph_incidence_projection_null {P V J L : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : P ≃L[ℝ] (Fin (Module.finrank ℝ P) → ℝ)) (Ψ : P × V → J × L)
    (D : Set (P × V)) (hD : IsOpen D) (hs : ContDiffOn ℝ ∞ Ψ D)
    (hv : ∀ w ∈ D, Function.Surjective (fderiv ℝ (fun b ↦ Ψ (b, w.2)) w.1))
    (O : Set (L × V)) (hO : IsOpen O) (γ : L × V → J) (hγ : ContDiffOn ℝ ∞ γ O)
    (hdim : Module.finrank ℝ V < Module.finrank ℝ J) :
    volume ((fun w : P × V ↦ e w.1) ''
      {w | w ∈ D ∧ ((Ψ w).2, w.2) ∈ O ∧ (Ψ w).1 = γ ((Ψ w).2, w.2)}) = 0 := by
  let arg := fun w : P × V ↦ ((Ψ w).2, w.2)
  let U := D ∩ arg ⁻¹' O
  let err := fun w : P × V ↦ (Ψ w).1 - γ (arg w)
  have harg : ContDiffOn ℝ ∞ arg D := hs.snd.prodMk contDiff_snd.contDiffOn
  have hU : IsOpen U := harg.continuousOn.isOpen_inter_preimage hD hO
  have herr : ContDiffOn ℝ ∞ err U :=
    (hs.fst.mono inter_subset_left).sub
      (hγ.comp (harg.mono inter_subset_left) (fun _ hw ↦ hw.2))
  apply avoidance_image_null_of_locally_null volume _ (fun w : P × V ↦ e w.1)
  intro w hw
  have hwU : w ∈ U := ⟨hw.1, hw.2.1⟩
  have hu := (herr.contDiffAt (hU.mem_nhds hwU)).differentiableAt (by simp)
  have hsur : Function.Surjective (fderiv ℝ err w) := by
    let M := fderiv ℝ (fun b ↦ Ψ (b, w.2)) w.1
    let G := fderiv ℝ γ (arg w)
    have hfix := hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2
    have hψ : DifferentiableAt ℝ Ψ w := (hs.contDiffAt (hD.mem_nhds hw.1)).differentiableAt (by simp)
    have hM : HasFDerivAt (fun b ↦ Ψ (b, w.2)) M w.1 :=
      (hψ.comp w.1 hfix.differentiableAt).hasFDerivAt
    have hG : HasFDerivAt γ G (arg w) :=
      ((hγ.contDiffAt (hO.mem_nhds hw.2.1)).differentiableAt (by simp)).hasFDerivAt
    have harg' := hM.snd.prodMk (hasFDerivAt_const (𝕜 := ℝ) (c := w.2) w.1)
    have hslice := hM.fst.sub (hG.comp w.1 harg')
    have hjoint := hu.hasFDerivAt.comp w.1 hfix
    have heq := hjoint.unique hslice
    intro v
    obtain ⟨a, ha⟩ := hv w hw.1 (v, 0)
    refine ⟨(a, 0), ?_⟩
    have h := DFunLike.congr_fun heq a
    change fderiv ℝ err w (a, 0) = (M a).1 - G ((M a).2, 0) at h
    change M a = (v, 0) at ha
    rw [ha] at h
    have hg0 : G (0, 0) = 0 := G.map_zero
    simpa only [hg0, sub_zero] using h
  have hfull : Module.finrank ℝ (P × V) < Module.finrank ℝ P +
      Module.finrank ℝ (fderiv ℝ err w).toLinearMap.range := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_prod]
    exact Nat.add_lt_add_left hdim _
  obtain ⟨O', hO', hwO', _, hnull⟩ := avoidance_euclidean_local_projection_null
    hU herr (e.contDiff.comp contDiff_fst).contDiffOn hwU (sub_eq_zero.mpr hw.2.2) hfull
  refine ⟨O', hO', hwO', measure_mono_null ?_ hnull⟩
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨b, ⟨hb', sub_eq_zero.mpr hb.2.2⟩, rfl⟩

variable {E H M Y Z ι X T W F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype ι] {N : ℕ}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "Raw" => (ι → D₄ →L[ℝ] Amb)

/-- A single smooth bad-fiber parametrization for the fixed signed-kernel chart
has null parameter projection. The fiber parametrization may use the second
readings of the very same spray as well as mark and witness coordinates. -/
theorem referenceNormalSprayGlobalFamily_kernelGraph_incidence_projection_null
    (f : M → Amb) (π : Y → M) (R χ : ι → Y → ℝ) (A : ι → Y → D₄ →L[ℝ] Amb)
    (slow : Z → Y) (mark : X → Z) (angle : Z → ι → Real.Angle)
    (r₀ r₁ : ι → Real.Angle → D₄) (τ : X → ι → W →L[ℝ] ℝ)
    (ν : X → Amb →L[ℝ] F) (p₀ : Raw × X) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let C := fun p : Raw × X ↦ ∑ i : ι, (τ p.2 i).smulRight
      (ν p.2 (Ω p.1 (slow (mark p.2)) i (r₀ i (angle (mark p.2) i))))
    let B := C p₀
    ∀ hB : Function.Surjective B,
      let J := B.ker →L[ℝ] B.kerᗮ
      let Ψ : Raw × X → J × (ι → F) := fun p ↦
        (supportedRankKernelGraph B hB (C p),
         fun i ↦ ν p.2 (Ω p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i))))
      let e : Raw ≃L[ℝ] (Fin (Module.finrank ℝ Raw) → ℝ) :=
        (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv
      ∀ D : Set (Raw × X), IsOpen D → ContDiffOn ℝ ∞ Ψ D →
        (∀ p ∈ D, Function.Surjective (fderiv ℝ (fun b ↦ Ψ (b, p.2)) p.1)) →
        ∀ Oγ : Set ((ι → F) × (X × T)), IsOpen Oγ → ∀ γ : (ι → F) × (X × T) → J,
          ContDiffOn ℝ ∞ γ Oγ → Module.finrank ℝ X + Module.finrank ℝ T < Module.finrank ℝ J →
          volume ((fun w : Raw × (X × T) ↦ e w.1) '' {w |
            (w.1, w.2.1) ∈ D ∧ ((Ψ (w.1, w.2.1)).2, w.2) ∈ Oγ ∧
            (Ψ (w.1, w.2.1)).1 = γ ((Ψ (w.1, w.2.1)).2, w.2)}) = 0 := by
  intro Ω C B hB J Ψ e D hD hs hv Oγ hOγ γ hγ hdim
  let drop := fun w : Raw × (X × T) ↦ (w.1, w.2.1)
  have hd : ContDiff ℝ ∞ drop := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  apply graph_incidence_projection_null e (Ψ ∘ drop) (drop ⁻¹' D) (hD.preimage hd.continuous)
    (hs.comp hd.contDiffOn (fun _ h ↦ h)) (fun w hw ↦ hv (drop w) hw) Oγ hOγ γ hγ
  simpa only [Module.finrank_prod] using hdim

/-- Express a smooth family of spanning maps in the coordinates of the chosen
kernel chart. The same witness parameter is retained on an open set. If a span
is the graph of the actual compression, its left block is already invertible. -/
theorem referenceNormalSpray_kernelGraph_frame_sheet {Param : Type*}
    [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    (B : W →L[ℝ] F) (hB : Function.Surjective B)
    (O : Set Param) (hO : IsOpen O) (H : Param → B.ker →L[ℝ] W)
    (hH : ContDiffOn ℝ ∞ H O) :
    let coords := supportedRankKernelCoordinates B
    let blocks := fun t ↦ coords.symm.toContinuousLinearMap.comp (H t)
    let left := fun t ↦ (ContinuousLinearMap.fst ℝ B.ker B.kerᗮ).comp (blocks t)
    let right := fun t ↦ (ContinuousLinearMap.snd ℝ B.ker B.kerᗮ).comp (blocks t)
    let U := O ∩ {t | (left t).IsInvertible}
    let γ := fun t ↦ (right t).comp (left t).inverse
    IsOpen U ∧ ContDiffOn ℝ ∞ γ U ∧ ∀ t ∈ O, ∀ C : W →L[ℝ] F,
      (H t).range = (supportedKernelParametrization B hB C).range ↔
        t ∈ U ∧ γ t = supportedRankKernelGraph B hB C := by
  intro coords blocks left right U γ
  have hb : ContDiffOn ℝ ∞ blocks O := contDiffOn_const.clm_comp hH
  have hl : ContDiffOn ℝ ∞ left O := contDiffOn_const.clm_comp hb
  have hr : ContDiffOn ℝ ∞ right O := contDiffOn_const.clm_comp hb
  have hU : IsOpen U := hl.continuousOn.isOpen_inter_preimage hO
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have inv_laws (t : Param) (hi : (left t).IsInvertible) :
      (∀ k, left t ((left t).inverse k) = k) ∧
        (∀ k, (left t).inverse (left t k) = k) := by
    obtain ⟨e, he⟩ := hi
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact ⟨e.apply_symm_apply, e.symm_apply_apply⟩
  refine ⟨hU, ?_, ?_⟩
  · intro t ht
    have hi : (left t).IsInvertible := ht.2
    have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (left t) := hi.contDiffAt_map_inverse
    exact ((hr.contDiffAt (hO.mem_nhds ht.1)).clm_comp
      (hinv.comp t (hl.contDiffAt (hO.mem_nhds ht.1)))).contDiffWithinAt
  · intro t ht C
    let graph := supportedRankKernelGraph B hB C
    let frame := supportedKernelParametrization B hB C
    have hcoords (k : B.ker) : coords.symm (frame k) = (k, graph k) :=
      coords.symm_apply_apply (k, graph k)
    have hpair (a k : B.ker) :
        H t a = frame k ↔ left t a = k ∧ right t a = graph k := by
      constructor
      · intro heq
        have h := (congrArg (fun w ↦ coords.symm w) heq).trans (hcoords k)
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h₁, h₂⟩
        apply coords.symm.injective
        rw [hcoords]
        exact Prod.ext h₁ h₂
    constructor
    · intro hspan
      change (H t).range = frame.range at hspan
      have hleft : Function.Surjective (left t) := by
        intro k
        have hk : frame k ∈ (H t).range := by
          rw [hspan]
          exact ⟨k, rfl⟩
        obtain ⟨a, ha⟩ := hk
        exact ⟨a, ((hpair a k).mp ha).1⟩
      have hinj := (LinearMap.injective_iff_surjective (f := (left t).toLinearMap)).mpr hleft
      let e := (LinearEquiv.ofBijective (left t).toLinearMap ⟨hinj, hleft⟩).toContinuousLinearEquiv
      have hi : (left t).IsInvertible := ⟨e, rfl⟩
      have hread (a : B.ker) : right t a = graph (left t a) := by
        have ha : H t a ∈ frame.range := by
          rw [← hspan]
          exact ⟨a, rfl⟩
        obtain ⟨k, hk⟩ := ha
        obtain ⟨h₁, h₂⟩ := (hpair a k).mp hk.symm
        exact h₂.trans (congrArg graph h₁.symm)
      refine ⟨⟨ht, hi⟩, ?_⟩
      apply ContinuousLinearMap.ext
      intro k
      exact (hread ((left t).inverse k)).trans (congrArg graph ((inv_laws t hi).1 k))
    · rintro ⟨htU, hγ⟩
      have hi : (left t).IsInvertible := htU.2
      obtain ⟨h₁, h₂⟩ := inv_laws t hi
      have hread (k : B.ker) : right t ((left t).inverse k) = graph k :=
        DFunLike.congr_fun hγ k
      apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        exact ⟨left t a, ((hpair a (left t a)).mpr
          ⟨rfl, (congrArg (right t) (h₂ a).symm).trans (hread (left t a))⟩).symm⟩
      · rintro _ ⟨k, rfl⟩
        exact ⟨(left t).inverse k, (hpair _ _).mpr ⟨h₁ k, hread k⟩⟩

end CriticalEmbedding.Stress
