import CriticalEmbedding.SignedPencils.P04.SmoothImplicitPatch
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A smooth material family extending the prescribed analytic reference chart. -/

noncomputable section

open Set Filter Topology Module
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E F Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Complete the varying ordinary equation by its original reference readout.
The resulting smooth family retains the prescribed analytic reference chart
and gives every solution with this readout in a common ambient neighborhood. -/
theorem exists_reference_preserving_submersion_family
    (R : D × E → F) (σ₀ : Z → E) (Ψ : E → Z) (p₀ : D) (z₀ : Z)
    {O : Set (D × E)} (hO : IsOpen O) (hbase : (p₀,σ₀ z₀) ∈ O)
    (hR : ContDiffOn ℝ ∞ R O) (hσ : AnalyticAt ℝ σ₀ z₀) (hΨ : AnalyticAt ℝ Ψ (σ₀ z₀))
    (hroot : (fun z => R (p₀,σ₀ z)) =ᶠ[𝓝 z₀] 0)
    (hleft : Ψ ∘ σ₀ =ᶠ[𝓝 z₀] id)
    (honto : Function.Surjective (fderiv ℝ (fun x => R (p₀,x)) (σ₀ z₀)))
    (hdim : finrank ℝ E = finrank ℝ F + finrank ℝ Z) :
    ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ z₀ ∈ W ∧ IsOpen X ∧ σ₀ z₀ ∈ X ∧ U ×ˢ X ⊆ O ∧
      ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
      (∀ p ∈ U, ∀ z ∈ W, ψ (p,z) ∈ X ∧ R (p,ψ (p,z)) = 0 ∧ Ψ (ψ (p,z)) = z ∧
        ∀ x ∈ X, (R (p,x) = 0 ∧ Ψ x = z) ↔ ψ (p,z) = x) ∧
      (∀ z ∈ W, ψ (p₀,z) = σ₀ z) ∧ AnalyticOnNhd ℝ (fun z => ψ (p₀,z)) W := by
  let x₀ := σ₀ z₀
  let T := fderiv ℝ (fun x => R (p₀,x)) x₀
  let P := fderiv ℝ Ψ x₀
  let A := fderiv ℝ σ₀ z₀
  have hR₀ : ContDiffAt ℝ ∞ (fun x => R (p₀,x)) x₀ :=
    (hR.contDiffAt (hO.mem_nhds hbase)).comp x₀ (contDiffAt_const.prodMk contDiffAt_id)
  have hT : HasFDerivAt (fun x => R (p₀,x)) T x₀ := (hR₀.differentiableAt (by simp)).hasFDerivAt
  have hP : HasFDerivAt Ψ P x₀ := hΨ.differentiableAt.hasFDerivAt
  have hA : HasFDerivAt σ₀ A z₀ := hσ.differentiableAt.hasFDerivAt
  have hTA : T.comp A = 0 := ((hT.comp z₀ hA).fderiv).symm.trans
    ((hroot.fderiv_eq (𝕜 := ℝ)).trans (by simp))
  have hPA : P.comp A = ContinuousLinearMap.id ℝ Z :=
    ((hP.comp z₀ hA).fderiv).symm.trans ((hleft.fderiv_eq (𝕜 := ℝ)).trans fderiv_id)
  have hTA' (v : Z) : T (A v) = 0 := congrArg (fun B : Z →L[ℝ] F => B v) hTA
  have hPA' (v : Z) : P (A v) = v := congrArg (fun B : Z →L[ℝ] Z => B v) hPA
  have hsur : Function.Surjective (T.prod P) := by
    rintro ⟨f,z⟩
    obtain ⟨u,hu⟩ := honto f
    change T u = f at hu
    refine ⟨u + A (z - P u), Prod.ext ?_ ?_⟩
    · change T (u + A (z - P u)) = f
      rw [map_add, hTA', add_zero, hu]
    · change P (u + A (z - P u)) = z
      rw [map_add, hPA']
      abel
  have heqdim : finrank ℝ E = finrank ℝ (F × Z) := by
    rw [finrank_prod]
    exact hdim
  have hinj : Function.Injective (T.prod P) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (T.prod P).toLinearMap) heqdim).mpr hsur
  let L := (LinearEquiv.ofBijective (T.prod P).toLinearMap ⟨hinj, hsur⟩).toContinuousLinearEquiv
  let a := (p₀,z₀)
  let u : (D × Z) × E := (a,x₀)
  let Φ (w : (D × Z) × E) := (R (w.1.1,w.2), Ψ w.2 - w.1.2)
  have hΦ₀ : Φ u = 0 := Prod.ext hroot.self_of_nhds (sub_eq_zero.mpr hleft.self_of_nhds)
  have hRO : ∀ᶠ w : (D × Z) × E in 𝓝 u, (w.1.1,w.2) ∈ O := by
    exact (show ContinuousAt (fun w : (D × Z) × E => (w.1.1,w.2)) u by
      fun_prop).tendsto.eventually (hO.mem_nhds hbase)
  have hΨO : ∀ᶠ w : (D × Z) × E in 𝓝 u, AnalyticAt ℝ Ψ w.2 :=
    continuous_snd.continuousAt.tendsto.eventually hΨ.eventually_analyticAt
  have hΦnear : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ Φ w := by
    filter_upwards [hRO,hΨO] with w hw hwΨ
    have h₁ : ContDiffAt ℝ ∞ (fun v : (D × Z) × E => R (v.1.1,v.2)) w :=
      (hR.contDiffAt (hO.mem_nhds hw)).comp w (by fun_prop)
    have h₂ : ContDiffAt ℝ ∞ (fun v : (D × Z) × E => Ψ v.2) w :=
      hwΨ.contDiffAt.comp w contDiffAt_snd
    exact h₁.prodMk (h₂.sub (by fun_prop))
  have hΦ := hΦnear.self_of_nhds
  have hver : (fderiv ℝ Φ u).comp (ContinuousLinearMap.inr ℝ (D × Z) E) = T.prod P := by
    have h₁ := (hΦ.differentiableAt (by simp)).hasFDerivAt.comp x₀
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a x₀)
    have h₂ := hT.prodMk (hP.sub_const z₀)
    exact h₁.unique h₂
  have hInv : ((fderiv ℝ Φ u).comp (ContinuousLinearMap.inr ℝ (D × Z) E)).IsInvertible := by
    rw [hver]
    exact ⟨L, rfl⟩
  let ψ := hΦ.implicitFunction (by simp) hInv
  have hψ₀ : ψ a = x₀ := hΦ.implicitFunction_apply_self (by simp) hInv
  have hψ : ContDiffAt ℝ ∞ ψ a := hΦ.contDiffAt_implicitFunction (by simp) hInv
  have hψroot : ∀ᶠ q in 𝓝 a, Φ (q,ψ q) = 0 :=
    (hΦ.eventually_apply_implicitFunction (by simp) hInv).mono fun _ h => h.trans hΦ₀
  have hnear : ∀ᶠ q in 𝓝 a, ContDiffAt ℝ ∞ ψ q :=
    CriticalEmbedding.SignedPencils.P04.smoothNear_implicit_branch Φ ψ a
      (by rw [hψ₀]; exact hΦnear) hψ (by rw [hψ₀]; exact hInv) hψroot
  have huniq : ∀ᶠ w : (D × Z) × E in 𝓝 u,
      (R (w.1.1,w.2) = 0 ∧ Ψ w.2 = w.1.2) ↔ ψ w.1 = w.2 := by
    filter_upwards [hΦ.eventually_apply_eq_iff_implicitFunction (by simp) hInv] with w hw
    rw [hΦ₀] at hw
    constructor
    · rintro ⟨hr,hp⟩
      exact hw.mp (Prod.ext hr (sub_eq_zero.mpr hp))
    · intro he
      exact ⟨congrArg Prod.fst (hw.mpr he), sub_eq_zero.mp (congrArg Prod.snd (hw.mpr he))⟩
  obtain ⟨U₀,X₀,hU₀,hp₀,hX₀,hx₀,hOX⟩ := mem_nhds_prod_iff'.mp (hO.mem_nhds hbase)
  obtain ⟨B,X₁,hB,haB,hX₁,hx₁,hBX⟩ := mem_nhds_prod_iff'.mp huniq
  let X := X₀ ∩ X₁
  have hX : IsOpen X := hX₀.inter hX₁
  have hxX : x₀ ∈ X := ⟨hx₀,hx₁⟩
  have hψX : ∀ᶠ q in 𝓝 a, ψ q ∈ X :=
    hψ.continuousAt.tendsto.eventually (hX.mem_nhds (hψ₀.symm ▸ hxX))
  have hgood : ∀ᶠ q in 𝓝 a, q ∈ B ∧ ψ q ∈ X ∧ ContDiffAt ℝ ∞ ψ q ∧ Φ (q,ψ q) = 0 := by
    filter_upwards [hB.mem_nhds haB,hψX,hnear,hψroot] with q hb hx hs hr
    exact ⟨hb,hx,hs,hr⟩
  obtain ⟨U₁,W₁,hU₁,hp₁,hW₁,hz₁,hUW⟩ := mem_nhds_prod_iff'.mp hgood
  have hσpair : ContinuousAt (fun z : Z => ((p₀,z),σ₀ z)) z₀ :=
    (continuousAt_const.prodMk continuousAt_id).prodMk hσ.continuousAt
  have href : ∀ᶠ z in 𝓝 z₀, ψ (p₀,z) = σ₀ z := by
    filter_upwards [hσpair.tendsto.eventually huniq, hroot, hleft] with z hz h₁ h₂
    exact hz.mp ⟨h₁,h₂⟩
  obtain ⟨B₀,hB₀,hB₀open,hzB₀⟩ := mem_nhds_iff.mp (href.and hσ.eventually_analyticAt)
  let U := U₀ ∩ U₁
  let W := W₁ ∩ B₀
  have hW : IsOpen W := hW₁.inter hB₀open
  refine ⟨U,W,X,ψ,hU₀.inter hU₁,⟨hp₀,hp₁⟩,hW,⟨hz₁,hzB₀⟩,hX,hxX,
    fun _ h => hOX ⟨h.1.1,h.2.1⟩,?_,?_,fun _ hz => (hB₀ hz.2).1,?_⟩
  · exact fun w hw => (hUW ⟨hw.1.2,hw.2.1⟩).2.2.1.contDiffWithinAt
  · intro p hp z hz
    obtain ⟨hb,hx,_,he⟩ := hUW (show (p,z) ∈ U₁ ×ˢ W₁ from ⟨hp.2,hz.1⟩)
    exact ⟨hx,congrArg Prod.fst he,sub_eq_zero.mp (congrArg Prod.snd he),
      fun x hx' => hBX (show ((p,z),x) ∈ B ×ˢ X₁ from ⟨hb,hx'.2⟩)⟩
  · intro z hz
    apply (hB₀ hz.2).2.congr
    filter_upwards [hW.mem_nhds hz] with y hy
    exact (hB₀ hy.2).1.symm

end CriticalEmbedding.NewBatch01
