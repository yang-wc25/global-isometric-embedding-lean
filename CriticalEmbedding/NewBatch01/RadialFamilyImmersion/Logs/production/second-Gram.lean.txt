import CriticalEmbedding.NewBatch01.GramFamily.Smooth
import CriticalEmbedding.NewBatch01.RadialImmersion.Gram

/-! The material Gram family has a joint positive-radius chart and ambient readout. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open Set Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D Z V S Y E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the open positive-radius source the joint Gram readout recovers radius and angle,
and both actual maps are jointly smooth at the matching points. -/
theorem mixedStress_gram_family_radial_immersion_at
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (G : D → QuadraticForm ℝ (StrongDual ℝ V)) (σ : D × Z → E) (Ψ : E → Z)
    {O : Set (D × Z)} (hO : IsOpen O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (hcoeff : ContDiffOn ℝ ∞ (fun q : D × Z =>
      quadraticCoefficientFunctional ((G q.1).comp
        (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) O)
    (hG : ∀ q ∈ O, (G q.1).PosDef)
    {X : Set E} (hX : IsOpen X) (himage : MapsTo σ O X)
    (hΨ : ContDiffOn ℝ ∞ Ψ X) (hleft : ∀ q ∈ O, Ψ (σ q) = q.2) :
    let ξ := fun q : D × Z => e (1, σ q)
    let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
    let χ := fun q : D × (ℝ × Z) => q.2.1 • ν (q.1, q.2.2)
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun q : D × StrongDual ℝ V => (Real.sqrt (G q.1 q.2), Ψ (π q.2))
    ∀ (p : D) (w : ℝ × Z), 0 < w.1 → (p, w.2) ∈ O →
      ContDiffAt ℝ ∞ χ (p, w) ∧
      ContDiffAt ℝ ∞ Λ (p, χ (p, w)) ∧
      ((fun q : D × (ℝ × Z) => Λ (q.1, χ q)) =ᶠ[𝓝 (p, w)] Prod.snd) ∧
      Λ (p, χ (p, w)) = w := by
  intro ξ ν χ π Λ
  obtain ⟨hν, _⟩ := mixedStress_gram_family_contDiffOn j C e G σ hσ hcoeff hG
  have hslice (p : D) (r : ℝ) (z : Z) (hr : 0 < r) (hpz : (p, z) ∈ O) :
      Λ (p, χ (p, (r, z))) = (r, z) ∧ G p (χ (p, (r, z))) = r ^ 2 ∧
      ContDiffAt ℝ ∞ (fun ζ : StrongDual ℝ V => Ψ (π ζ)) (χ (p, (r, z))) := by
    have hs : ContDiffAt ℝ ∞ (fun y => σ (p, y)) z :=
      (hσ.contDiffAt (hO.mem_nhds hpz)).comp z (contDiffAt_const.prodMk contDiffAt_id)
    have hΨ' := hΨ.contDiffAt (hX.mem_nhds (himage hpz))
    have hnear : ∀ᶠ y in 𝓝 z, (p, y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually (hO.mem_nhds hpz)
    have hleft' : Ψ ∘ (fun y => σ (p, y)) =ᶠ[𝓝 z] id := by
      filter_upwards [hnear] with y hy using hleft (p, y) hy
    obtain ⟨hread, _, hΛ, _, _, _, hval, _, _⟩ :=
      mixedStress_gram_radial_immersion_at j C e (G p) (hG (p, z) hpz) (fun y => σ (p, y))
        Ψ z r hr hs hΨ' hleft'
    refine ⟨?_, hval, hΛ.snd⟩
    exact (hread r hr z).trans (congrArg (fun y : Z => (r, y)) (hleft (p, z) hpz))
  let L := e.symm.trans (homogeneousCoordinateEquiv E)
  let b := fun q : D => quadraticCoefficientFunctional ((G q).comp L.symm.toLinearMap)
  let feat := fun (ζ : StrongDual ℝ V) (ij : Fin (Module.finrank ℝ (ℝ × E)) ×
      Fin (Module.finrank ℝ (ℝ × E))) => L ζ ij.1 * L ζ ij.2
  have hfeat : ContDiff ℝ ∞ feat := by
    apply contDiff_pi.mpr
    intro ij
    exact ((ContinuousLinearMap.proj (R := ℝ) ij.1).contDiff.comp L.contDiff).mul
      ((ContinuousLinearMap.proj (R := ℝ) ij.2).contDiff.comp L.contDiff)
  have hreading (q : D × StrongDual ℝ V) : b q.1 (feat q.2) = G q.1 q.2 := by
    change quadraticCoefficientFunctional ((G q.1).comp L.symm.toLinearMap)
      (fun ij => L q.2 ij.1 * L q.2 ij.2) = _
    rw [quadraticCoefficientFunctional_apply_outer]
    exact congrArg (G q.1) (L.symm_apply_apply q.2)
  have hrOpen : IsOpen {q : D × (ℝ × Z) | 0 < q.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hdom : IsOpen {q : D × (ℝ × Z) | 0 < q.2.1 ∧ (q.1, q.2.2) ∈ O} :=
    hrOpen.inter (hO.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  intro p w hr hpz
  have hν' : ContDiffAt ℝ ∞ ν (p, w.2) := hν.contDiffAt (hO.mem_nhds hpz)
  have hangle : ContDiffAt ℝ ∞ (fun q : D × (ℝ × Z) => (q.1, q.2.2)) (p, w) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd)
  have hχ : ContDiffAt ℝ ∞ χ (p, w) :=
    (contDiffAt_fst.comp (p, w) contDiffAt_snd).smul
      (hν'.comp (f := fun q : D × (ℝ × Z) => (q.1, q.2.2)) (p, w) hangle)
  have hb : ContDiffAt ℝ ∞ b p :=
    (hcoeff.contDiffAt (hO.mem_nhds hpz)).comp (f := fun q : D => (q, w.2)) p
      (contDiffAt_id.prodMk contDiffAt_const)
  have hb' : ContDiffAt ℝ ∞ (fun q : D × StrongDual ℝ V => b q.1) (p, χ (p, w)) :=
    hb.comp (g := b) (f := Prod.fst) (p, χ (p, w)) contDiffAt_fst
  have hfeat' : ContDiffAt ℝ ∞ (fun q : D × StrongDual ℝ V => feat q.2) (p, χ (p, w)) :=
    hfeat.contDiffAt.comp (g := feat) (f := Prod.snd) (p, χ (p, w)) contDiffAt_snd
  have heval := hb'.clm_apply hfeat'
  have hg : ContDiffAt ℝ ∞ (fun q : D × StrongDual ℝ V => G q.1 q.2) (p, χ (p, w)) := by
    simpa only [hreading] using heval
  obtain ⟨hreturn, hval, hangular⟩ := hslice p w.1 w.2 hr hpz
  have hne : G p (χ (p, w)) ≠ 0 := by
    rw [hval]
    exact pow_ne_zero 2 hr.ne'
  have hangular' : ContDiffAt ℝ ∞ (fun q : D × StrongDual ℝ V => Ψ (π q.2))
      (p, χ (p, w)) :=
    hangular.comp (g := fun ζ => Ψ (π ζ)) (f := Prod.snd) (p, χ (p, w)) contDiffAt_snd
  have hΛ : ContDiffAt ℝ ∞ Λ (p, χ (p, w)) := (hg.sqrt hne).prodMk hangular'
  refine ⟨hχ, hΛ, ?_, hreturn⟩
  have hsrc : (p,w) ∈ {q : D × (ℝ × Z) | 0 < q.2.1 ∧ (q.1, q.2.2) ∈ O} := ⟨hr, hpz⟩
  filter_upwards [hdom.mem_nhds hsrc] with q hq
  exact (hslice q.1 q.2.1 q.2.2 hq.1 hq.2).1

end CriticalEmbedding.NewBatch01
