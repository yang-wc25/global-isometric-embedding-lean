import CriticalEmbedding.Coefficients.Continuation.ManifoldSmallCoupling

/-! Actual named scalar readings in the measuring system of manuscript
lines 783–798. A site reads its receiver and contributes via its color's
fixed vector of interpolation coefficients to the measured names. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold
open scoped ContDiff

variable {Site Name Color : Type*} [Fintype Site] [Fintype Name]

/-- The linear map sends site selector values to the actual array acting on
the vector of named measurements. A receiver may itself be a donor. -/
noncomputable def selectorCouplingMap (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) :
    (Site → ℝ) →L[ℝ] ((Name → ℝ) →L[ℝ] (Name → ℝ)) :=
  ∑ s, (ContinuousLinearMap.proj s : (Site → ℝ) →L[ℝ] ℝ).smulRight
    ((ContinuousLinearMap.proj (receiver s) : (Name → ℝ) →L[ℝ] ℝ).smulRight (profile (color s)))

/-- Every site reads the same measurement vector in this coordinate formula. -/
theorem selectorCouplingMap_apply (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) (w : Site → ℝ) (v : Name → ℝ) (i : Name) :
    selectorCouplingMap color receiver profile w v i =
      ∑ s, w s * (v (receiver s) * profile (color s) i) := by
  simp [selectorCouplingMap, ContinuousLinearMap.sum_apply, Finset.sum_apply]

variable {X H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth material selectors give a smooth field of fixed-size coefficient
arrays on the manifold. -/
theorem contMDiffOn_selectorCoupling {r : ℕ∞ω} (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) (w : Site → M → ℝ) (U : Set M)
    (hw : ∀ s, ContMDiffOn I 𝓘(ℝ, ℝ) r (w s) U) :
    ContMDiffOn I 𝓘(ℝ, (Name → ℝ) →L[ℝ] (Name → ℝ)) r
      (fun x => selectorCouplingMap color receiver profile (fun s => w s x)) U :=
  (selectorCouplingMap color receiver profile).contMDiff.comp_contMDiffOn
    (contMDiffOn_pi_module_iff.mpr hw)

/-- The exact solution of the joint selector system uses a single vector of
named measurements on the whole compact material buffer, including cycles
among receiving names. -/
theorem selectorMeasuringSystemOn {r : ℕ∞ω} (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) (w : Site → M → ℝ) (b : M → Name → ℝ)
    (U K : Set M) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hw : ∀ s, ContMDiffOn I 𝓘(ℝ, ℝ) r (w s) U)
    (hb : ContMDiffOn I 𝓘(ℝ, Name → ℝ) r b U) :
    let L (x : M) := selectorCouplingMap color receiver profile (fun s => w s x)
    let Φ (z : ℝ × M) := couplingInverse L z (b z.2)
    ∃ δ : ℝ, 0 < δ ∧ ∃ Ω : Set (ℝ × M), IsOpen Ω ∧ Icc (-δ) δ ×ˢ K ⊆ Ω ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, Name → ℝ) r Φ Ω ∧
      ∀ z ∈ Ω, ∀ i, Φ z i - z.1 * ∑ s, w s z.2 * (Φ z (receiver s) * profile (color s) i) =
        b z.2 i := by
  let L (x : M) := selectorCouplingMap color receiver profile (fun s => w s x)
  let Φ (z : ℝ × M) := couplingInverse L z (b z.2)
  obtain ⟨δ, hδ, Ω, hΩ, hslice, _, _, hΦ, hsolve⟩ :=
    manifoldSmallCouplingOn L b U K hU hK hKU
      (contMDiffOn_selectorCoupling color receiver profile w U hw) hb
  refine ⟨δ, hδ, Ω, hΩ, hslice, hΦ, ?_⟩
  intro z hz i
  have h := congrFun (hsolve z hz).2.2.2 i
  change Φ z i - z.1 * (L z.2 (Φ z) i) = b z.2 i at h
  simpa only [L, selectorCouplingMap_apply] using h

#print axioms selectorCouplingMap_apply
#print axioms contMDiffOn_selectorCoupling
#print axioms selectorMeasuringSystemOn

end CriticalEmbedding.Coefficients.Continuation
