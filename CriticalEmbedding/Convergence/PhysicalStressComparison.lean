import CriticalEmbedding.Convergence.PhysicalImmersionGuard
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonShapeFloor
import CriticalEmbedding.ThirdBatch09.FullNormalStressKernel

/-!
# Physical stress testing on the smoothed comparison

Use the actual C³ norm and the actual cutoffs of the finite material atlas
as inputs to the transported-row floor. The comparison is the single pair
at physical width `s*b`. Its installed placement determines the second form,
and its tensor component determines the forcing being tested. The last test
is a criterion for the physical stress obstruction on this same map.
-/

noncomputable section
open Function Set Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1 Smoothing NewBatch09

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) stressFormNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n q : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- The transported frame constructed from the unaltered reference and the
actual installed comparison in a physical chart. -/
def comparisonNormalColumns (d : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r})
    (μ : ℝ) (F Fbar : M → Y) (ν : Fin q → X → Y) : Fin q → X → Y :=
  let f := nativePosition (F ∘ (d.symm : X → M)) c s
  let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
  let u := μ⁻¹ • (fbar-f)
  fun i => ShapeResponse.transportedColumn f u μ (ν i)

private theorem comparisonNormalColumns_mem (d : OpenPartialHomeomorph M X) (c : X)
    (s : {r : ℝ // 0 < r}) {μ : ℝ} (hμ : μ ≠ 0) (F Fbar : M → Y) (ν : Fin q → X → Y)
    (i : Fin q) (y : X) : comparisonNormalColumns d c s μ F Fbar ν i y ∈
      firstJetNormal (fderiv ℝ (nativePosition (Fbar ∘ (d.symm : X → M)) c s) y) := by
  let f := nativePosition (F ∘ (d.symm : X → M)) c s
  let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
  let u := μ⁻¹ • (fbar-f)
  have hupdate : f + μ • u = fbar := by
    funext z
    change f z + μ • (μ⁻¹ • (fbar z - f z)) = fbar z
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
    abel
  change actualPolarOperator (firstJetNormal (fderiv ℝ (f + μ • u) y)).starProjection
    (firstJetNormal (fderiv ℝ f y)).starProjection (ν i y) ∈ firstJetNormal (fderiv ℝ fbar y)
  rw [hupdate, actualPolarOperator_eq_compression_formula]
  exact SetLike.coe_mem _

/-- On the actual physical comparison, the inherited positive row floor
implies injectivity of the finite ordered-slot array used by the stress test. -/
private theorem injective_entryMap_of_floor (μ : ℝ) (f : X → Y) (N : Fin q → X → Y) (y : X)
    {a : ℝ} (ha : 0 < a) (hfloor : ∀ v : E q, a*‖v‖ ≤ ‖normalRowSynthesis μ f N y v‖) :
    Function.Injective (normalRowEntryMap μ f N y) := by
  change Function.Injective (fun v : E q => bilinearEntries n (normalRowSynthesis μ f N y v))
  apply (bilinearEntries_injective n).comp
  intro p t heq
  have hz := hfloor (p-t)
  have hzero : normalRowSynthesis μ f N y (p-t) = 0 := by
    rw [map_sub, heq]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change normalRowSynthesis μ f N y t u v - normalRowSynthesis μ f N y t u v = 0
    exact sub_self _
  rw [hzero,norm_zero] at hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra hne
  exact (not_lt_of_ge hz) (mul_pos ha (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))

/-- All first-array, atlas, and low derivative prices for the transported-row
consumer come from the prescribed metric and the genuine finite atlas.
The remaining reference hypotheses are its absolute two higher jets and
its given normal-frame and unperturbed synthesis prices on the chart window. -/
theorem exists_physical_comparison_row_floor (A : BufferedScalarAtlas ι n M) (g : Reference.Draft.Metric n M)
    (q : ℕ) (R α : ℝ) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) → ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius → ∀ D : SymmetricTensorSection (I := IM) (M := M),
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      (∀ x : M, Function.Injective (mfderiv IM IY Fbar x)) ∧
      ∀ (i : ι) (O : Set X), IsOpen O → O ⊆ A.observationSet c s i →
      let d := A.chart i
      let f := nativePosition (F ∘ (d.symm : X → M)) (c i) s
      (∀ y ∈ O, ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      ∀ ν : Fin q → X → Y,
        (∀ j, ∀ y ∈ O, DifferentiableAt ℝ (ν j) y ∧ ν j y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν j y‖ ≤ R ∧ ‖fderiv ℝ (ν j) y‖ ≤ R) →
        (∀ y ∈ O, ∀ v : E q, α*‖v‖ ≤ ‖normalRowSynthesis μ f ν y v‖) →
        let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) (c i) s
        let N := comparisonNormalColumns d (c i) s μ F Fbar ν
        ∀ y ∈ O, (∀ v : E q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ fbar N y v‖) ∧
          Function.Injective (normalRowEntryMap μ fbar N y) := by
  classical
  obtain ⟨B,hB,a,ha,firsts⟩ := NativeEllipticity.exists_finite_native_firstJetClass g A.chart A.smoothChart
    (fun i => tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  obtain ⟨P,T,hP,hT,prices⟩ := A.exists_native_observation_prices 3
  obtain ⟨ρS,hρS,hρS1,shape⟩ := ThirdBatch09.exists_uniform_smoothed_comparison_shape_floor (n := n) (M := M)
    q (Fintype.card ι) P T B a R α hP (zero_le_one.trans hT) ha hα
  obtain ⟨B',a',ρI,_,_,hρI,_,immersion⟩ := exists_uniformPhysicalImmersionGuard g A
  let ρ := min ρS ρI
  refine ⟨ρ,lt_min hρS hρI,(min_le_left _ _).trans hρS1,?_⟩
  intro c s hs μ hμ hμ1 F W hF hW herr hlow m b hb hbτ D pair Fbar
  have hI := immersion F hF herr c s hs μ hμ hμ1 W hW (hlow.trans (min_le_right ..)) m b hb hbτ D
  refine ⟨hI.2.2,?_⟩
  intro i O hO hsub d f hrawF ν hν hfloor fbar N y hy
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  have hrawW (l : ι) (k : ℕ) (hk : k ≤ 3) (z : X) (hz : z ∈ atlasTaylorWindow G.part G.chart l G.radius) :
      ‖iteratedFDeriv ℝ k (W ∘ (G.chart l).symm) z‖ ≤ ρS :=
    ((A.lowPosition_norm_le_iff c s W hW hρS.le).mp (hlow.trans (min_le_left ..))) l k hk z
      (A.native_window_subset_cutoff c s hs l (subset_closure hz))
  have prof (z : X) (hz : z ∈ O) := prices c s hs i z (hsub hz)
  have htarget : O ⊆ (G.chart i).target := hsub.trans (G.regular i).2.2
  have hfirst (z : X) (hz : z ∈ O) : fderiv ℝ f z ∈ firstJets B a := by
    have hcut := hsub hz
    have hphys : c i + (s : ℝ) • z ∈ tsupport (A.cutoff i) := by
      change z ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hcut
      rwa [nativeOuterCutoff_tsupport] at hcut
    exact firsts F hF herr i (c i) s z hphys
  have native := shape m s μ hμ hμ1 b A.radius hb A.radius_pos hbτ ι G.part G.chart G.maximal
    G.subordinate G.cutoff (fun l => (G.regular l).1) (fun l => (G.regular l).2.1) (fun l => (G.regular l).2.2)
    G.plateau F W hF hW hrawW D d (A.smoothChart i) (c i) O hO htarget (fun z _ => Finset.card_le_univ _)
    (fun z hz l hl => (prof z hz l hl).1) (fun z hz l hl => (prof z hz l hl).2)
    (fun z hz => ⟨hfirst z hz,hrawF z hz⟩) ν hν hfloor
  let Q := smoothedCorrectionPair m b G.part G.chart G.cutoff W D
  have hQ : Q = pair := smoothedCorrectionPair_eq_physical A c s m hb W D
  have H (v : E q) : (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ fbar N y v‖ := by
    have Hn := native y hy v
    change (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ
      (nativePosition (installedPosition F Q.1 ((s : ℝ)*μ) ∘ (d.symm : X → M)) (c i) s)
      (comparisonNormalColumns d (c i) s μ F (installedPosition F Q.1 ((s : ℝ)*μ)) ν) y v‖ at Hn
    rwa [hQ] at Hn
  exact ⟨H,injective_entryMap_of_floor μ fbar N y (half_pos hα) H⟩

/-- The native demand presented to the normal correction comes from the
smoothed tensor in the *same* coupled pair, with its amplitude attached. -/
def chartComparisonDemand (h : ℝ) (ob : OpenPartialHomeomorph M X)
    (D : SymmetricTensorSection (I := IM) (M := M)) (y : X) : ChartForm X := h • chartTensorField ob D.val y

theorem chartComparisonDemand_isSymm (h : ℝ) (ob : OpenPartialHomeomorph M X)
    (D : SymmetricTensorSection (I := IM) (M := M)) (y : X) :
    (chartComparisonDemand h ob D y).toLinearMap₁₂.IsSymm :=
  ⟨fun v w => congrArg (fun t : ℝ => h*t)
    ((D.property (ob.symm y)).eq (inverseChartTangent ob y v) (inverseChartTangent ob y w))⟩

theorem physicalComparison_contMDiff (A : BufferedScalarAtlas ι n M) (s : {r : ℝ // 0 < r})
    (μ : ℝ) (m : ℕ) (b : ℝ) (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W)
    (D : SymmetricTensorSection (I := IM) (M := M)) :
    let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
    ContMDiff IM IY ∞ (installedPosition F pair.1 ((s : ℝ)*μ)) := by
  intro pair
  have hfirst : ContMDiff IM IY ∞ pair.1 := chartSmoothing_contMDiff MeasureTheory.volume
    ((GlobalEmbedding.Offline.scaledMomentKernel_contDiff (smoothingKernel_spec n m).1 ((s : ℝ)*b)).continuous.locallyIntegrable)
    A.part A.smoothChart A.subordinate A.smoothCutoff A.compactCutoff A.supportCutoff hW
  exact hF.add ((show ContDiff ℝ ∞ (fun v : Y => ((s : ℝ)*μ) • v) from contDiff_id.const_smul _).contMDiff.comp hfirst)

variable [BoundarylessManifold 𝓘(ℝ,E n) M]

/-- Given the real row injectivity and immersion, the full normal columns
test the kernel of the actual second form. There is no chosen complement
to the stress kernel in this equivalence. -/
private theorem physicalComparison_stress_iff (d : OpenPartialHomeomorph M X) (hd : d ∈ maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {μ : ℝ} (hμ : μ ≠ 0) (F Fbar : M → Y) (hbar : ContMDiff IM IY ∞ Fbar)
    (ν : Fin q → X → Y) (hcount : q = criticalDim n-n) (y : X) (hy : c + (s : ℝ) • y ∈ d.target)
    (T : ChartForm X) (hT : T.toLinearMap₁₂.IsSymm) :
    let x := d.symm (c + (s : ℝ) • y)
    let N := comparisonNormalColumns d c s μ F Fbar ν
    let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
    let L := mvfderiv IM (fun z : M => (s : ℝ)⁻¹ • (d z-c)) x
    Function.Injective (mfderiv IM IY Fbar x) → Function.Injective (normalRowEntryMap μ fbar N y) →
    (bilinearEntries n T ∈ (normalRowEntryMap μ fbar N y).range ↔
      ∀ Q ∈ (trueSecondForm Fbar hbar x).ker,
        symmetricBilinearDescend T.toLinearMap₁₂ hT.eq (symmetricSquareLinearMap L.toLinearMap Q) = 0) := by
  intro x N fbar L himm hentry
  have hx : x ∈ d.source := d.map_target hy
  have hxy : c + (s : ℝ) • y = d x := (d.right_inv hy).symm
  have hn (j : Fin q) : N j y ∈ normalSpace (I := IM) Fbar x := by
    rw [← native_firstJetNormal_eq Fbar d hd c s y hy ((hbar x).mdifferentiableAt (by simp))]
    exact comparisonNormalColumns_mem d c s hμ F Fbar ν j y
  have hy' : (s : ℝ)⁻¹ • ((c + (s : ℝ) • y)-c) = y := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ s.property.ne', one_smul]
  have ker := ThirdBatch09.full_normal_row_readings_zero_iff_true_second_form_zero Fbar hbar d hd c s
    ⟨c + (s : ℝ) • y,hy⟩ μ N hcount
  dsimp only at ker
  rw [hy'] at ker
  have test := ThirdBatch09.native_row_image_iff_physical_stress_annihilation Fbar hbar d hd x hx c s y hxy μ hμ N T hT
  constructor
  · intro H Q hQ
    exact (test.mp H) Q ((ker himm hn hentry Q).mpr hQ)
  · intro H
    exact test.mpr fun Q hQ => H Q ((ker himm hn hentry Q).mp hQ)

/-- One radius makes the row-image/true-stress criterion available throughout
all receiving windows. The forcing here is `h` times the *actual* smoothed
prescribed-metric demand, measured in the native observing coordinates. -/
theorem exists_physicalComparison_stress_test (A : BufferedScalarAtlas ι n M) (g : Reference.Draft.Metric n M)
    (q : ℕ) (hcount : q = criticalDim n-n) (R α : ℝ) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) → ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ (m : ℕ) (b h : ℝ), 0 < b → 2*b ≤ A.radius →
      let D := originalTransferDemand g (installedPosition F W ((s : ℝ)*μ)) μ h
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let hbar := physicalComparison_contMDiff A s μ m b F W hF hW D
      ∀ (i : ι) (O : Set X), IsOpen O → O ⊆ A.observationSet c s i →
      let d := A.chart i
      let f := nativePosition (F ∘ (d.symm : X → M)) (c i) s
      (∀ y ∈ O, ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      ∀ ν : Fin q → X → Y,
        (∀ j, ∀ y ∈ O, DifferentiableAt ℝ (ν j) y ∧ ν j y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν j y‖ ≤ R ∧ ‖fderiv ℝ (ν j) y‖ ≤ R) →
        (∀ y ∈ O, ∀ v : E q, α*‖v‖ ≤ ‖normalRowSynthesis μ f ν y v‖) →
        let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) (c i) s
        let N := comparisonNormalColumns d (c i) s μ F Fbar ν
        ∀ y ∈ O,
          let T := chartComparisonDemand h (A.nativeCharts c s i) pair.2 y
          let hT := chartComparisonDemand_isSymm h (A.nativeCharts c s i) pair.2 y
          let x := d.symm (c i + (s : ℝ) • y)
          let L := mvfderiv IM (fun z : M => (s : ℝ)⁻¹ • (d z-c i)) x
          (∀ v : E q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ fbar N y v‖) ∧
          (bilinearEntries n T ∈ (normalRowEntryMap μ fbar N y).range ↔
            ∀ Q ∈ (trueSecondForm Fbar hbar x).ker,
              symmetricBilinearDescend T.toLinearMap₁₂ hT.eq (symmetricSquareLinearMap L.toLinearMap Q) = 0) := by
  obtain ⟨ρ,hρ,hρ1,produce⟩ := exists_physical_comparison_row_floor A g q R α hα
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro c s hs μ hμ hμ1 F W hF hW herr hlow m b h hb hbτ D pair Fbar hbar i O hO hsub d f hrawF ν hν hfloor fbar N y hy T hT x L
  obtain ⟨himm,hrows⟩ := produce c s hs μ hμ hμ1 F W hF hW herr hlow m b hb hbτ D
  obtain ⟨floor,entry⟩ := hrows i O hO hsub hrawF ν hν hfloor y hy
  have htarget : c i + (s : ℝ) • y ∈ d.target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (hsub hy)
  exact ⟨floor,physicalComparison_stress_iff d (A.smoothChart i) (c i) s hμ.ne' F Fbar hbar ν hcount
    y htarget T hT (himm x) entry⟩


/-- The actual native normal-correction demand uses the same physical
multiplier `σ = s*μ` in both the installed map and its divided original
residual. Its covariant chart slots cancel the two spatial factors. This
version supplies the native forcing directly to the same full-normal-row
criterion; no inverse spatial factor is introduced into its numerical price. -/
theorem exists_physicalComparison_native_stress_test (A : BufferedScalarAtlas ι n M) (g : Reference.Draft.Metric n M)
    (q : ℕ) (hcount : q = criticalDim n-n) (R α : ℝ) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) → ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ (m : ℕ) (b h : ℝ), 0 < b → 2*b ≤ A.radius →
      let D := originalTransferDemand g (installedPosition F W ((s : ℝ)*μ)) ((s : ℝ)*μ) h
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let hbar := physicalComparison_contMDiff A s μ m b F W hF hW D
      ∀ (i : ι) (O : Set X), IsOpen O → O ⊆ A.observationSet c s i →
      let d := A.chart i
      let f := nativePosition (F ∘ (d.symm : X → M)) (c i) s
      (∀ y ∈ O, ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      ∀ ν : Fin q → X → Y,
        (∀ j, ∀ y ∈ O, DifferentiableAt ℝ (ν j) y ∧ ν j y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν j y‖ ≤ R ∧ ‖fderiv ℝ (ν j) y‖ ≤ R) →
        (∀ y ∈ O, ∀ v : E q, α*‖v‖ ≤ ‖normalRowSynthesis μ f ν y v‖) →
        let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) (c i) s
        let N := comparisonNormalColumns d (c i) s μ F Fbar ν
        ∀ y ∈ O,
          let T := chartComparisonDemand h (A.nativeCharts c s i) pair.2 y
          let hT := chartComparisonDemand_isSymm h (A.nativeCharts c s i) pair.2 y
          let x := d.symm (c i + (s : ℝ) • y)
          let L := mvfderiv IM (fun z : M => (s : ℝ)⁻¹ • (d z-c i)) x
          (∀ v : E q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ fbar N y v‖) ∧
          (bilinearEntries n T ∈ (normalRowEntryMap μ fbar N y).range ↔
            ∀ Q ∈ (trueSecondForm Fbar hbar x).ker,
              symmetricBilinearDescend T.toLinearMap₁₂ hT.eq (symmetricSquareLinearMap L.toLinearMap Q) = 0) := by
  obtain ⟨ρ,hρ,hρ1,produce⟩ := exists_physical_comparison_row_floor A g q R α hα
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro c s hs μ hμ hμ1 F W hF hW herr hlow m b h hb hbτ D pair Fbar hbar i O hO hsub d f hrawF ν hν hfloor fbar N y hy T hT x L
  obtain ⟨himm,hrows⟩ := produce c s hs μ hμ hμ1 F W hF hW herr hlow m b hb hbτ D
  obtain ⟨floor,entry⟩ := hrows i O hO hsub hrawF ν hν hfloor y hy
  have htarget : c i + (s : ℝ) • y ∈ d.target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (hsub hy)
  exact ⟨floor,physicalComparison_stress_iff d (A.smoothChart i) (c i) s hμ.ne' F Fbar hbar ν hcount
    y htarget T hT (himm x) entry⟩

end CriticalEmbedding.Convergence
end
