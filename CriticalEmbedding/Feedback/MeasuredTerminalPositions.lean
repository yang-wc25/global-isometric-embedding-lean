import CriticalEmbedding.Feedback.MeasuredTerminalRows
import CriticalEmbedding.Installation.TerminalPhysicalSampling

/-!
# Physical geometry of the measured trace

Buy the guard before every correction order. At a reached state the
actual smoothed displacement and the installed reference supply both
Hessian tables. Centering, the change to native target coordinates and
the identification with the physical mixed site preserve the old and
transported columns and their original determinant samples.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.PolarGap Correction.Phase1 Correction.IntegerCarriers NewBatch09
open CriticalEmbedding.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n q : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
local notation "Form" => Model →L[ℝ] Model →L[ℝ] ℝ
set_option backward.isDefEq.respectTransparency false
private abbrev terminalMeasuredMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev terminalMeasuredMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev terminalMeasuredMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev terminalMeasuredMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] terminalMeasuredMapNorm terminalMeasuredMapSeminorm terminalMeasuredMapSpace terminalMeasuredMapOpNorm
@[reducible] private local instance terminalMeasuredDualNorm : NormedAddCommGroup (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance terminalMeasuredDualSpace : NormedSpace ℝ (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance terminalMeasuredFormNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance terminalMeasuredFormSpace : NormedSpace ℝ Form := inferInstance
@[reducible] private local instance terminalMeasuredSynthNorm : NormedAddCommGroup (Q →L[ℝ] Form) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance terminalMeasuredSynthSpace : NormedSpace ℝ (Q →L[ℝ] Form) := inferInstance

open Installation.FirstJetClass Installation.NativeAccelerationJets

open Installation.TerminalSampledShape
variable {idx M : Type*} [Fintype idx] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {t : ℝ // 0 < t}

private theorem measured_centered_smooth (A : BufferedScalarAtlas idx n M)
    (c : idx → Model) (s : Pos) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (i : idx) (O : Set Model) (inside : O ⊆ (A.nativeCharts c s i).target) :
    ContDiffOn ℝ ∞ (nativePosition (F ∘ ((A.chart i).symm : Model → M)) (c i) s) O := by
  rw [native_centered_position_eq A c s F i]
  exact (native_reference_smooth_on_chart A c s F smooth i O inside).sub contDiffOn_const

private theorem measured_synthesis_eq (A : BufferedScalarAtlas idx n M)
    (c : idx → Model) (s : Pos) (F Fbar : M → Y) (i : idx) (μ : ℝ)
    (frame : Model → Q →L[ℝ] Y) (strength : Model → Q →L[ℝ] Q) :
    let f := nativePosition (F ∘ ((A.chart i).symm : Model → M)) (c i) s
    let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : Model → M)) (c i) s
    let moved := carrierTransportedFrame f fbar frame
    let G := nativeReferenceMap A c s Fbar i
    let actual := carrierTransportedFrame (nativeReferenceMap A c s F i) G frame
    ∀ x v, normalRowSynthesis μ fbar (physicalShapeColumns moved strength) x v =
      normalRowSynthesis μ G (physicalShapeColumns actual strength) x v := by
  intro f fbar moved G actual x v
  have rows := carrier_native_rows_eq_global A c s F Fbar i μ frame strength
  simp only [normalRowSynthesis_apply]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (fun H : Form ↦ v l • H) (congrFun (rows.2 l) x)

/-- The correction source, the entered width and the paid frame are
read without selecting the failed state in advance. The tolerance for
the position is common to all kernel moments and all finite orders. -/
theorem exists_measured_terminal_geometry (A : BufferedScalarAtlas idx n M)
    (L a R α : ℝ) (ha : 0 < a) (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
    ∀ (m N : ℕ) (F₀ E₀ V Rold : ℝ), 0 ≤ F₀ → 0 ≤ E₀ →
    ∃ R₀ Fnew : ℝ, 0 ≤ R₀ ∧ 0 ≤ Fnew ∧
    ∀ (c : idx → Model) (s : Pos) (hs : (s:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (r : ℕ), (blocks r).grade = m →
    ∀ (g : Reference.Draft.Metric n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
      (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1), NativeReferenceSecondThird A c s (1/2) F →
    ∀ (guard : ℝ) (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalCorrectionOrderAt A c s blocks g F μ L a guard r N p → ‖p.low A c s‖ ≤ radius →
    let b := p.width*p.amplitude^(blocks r).ε
    2*b ≤ A.radius →
    ∀ (i : idx) (O Z : Set Model), IsOpen O → Z ⊆ O → O ⊆ (A.nativeCharts c s i).target →
    Z ⊆ A.observationSet c s i →
    let f := nativePosition (F ∘ ((A.chart i).symm : Model → M)) (c i) s
    (∀ k ≤ N, ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) x‖ ≤ 1) →
    ∀ (frame : Model → Q →L[ℝ] Y) (strength : Model → Q →L[ℝ] Q),
    MeasuredFrameSamples μ f frame strength O Z R α →
    MeasuredFrameJets b μ f frame strength Z N F₀ E₀ V Rold →
    ∀ (ell : Pos) (Δ : ℝ), (ell:ℝ) ≤ b → (ell:ℝ) ≤ Δ →
    ∀ {κ : Type*} [DecidableEq κ] (windows : MixedPriceGeometry A) (fine : ℝ)
      (nonneg : 0 ≤ fine) (small : 2*fine ≤ blockExponent r/4096)
      (phase : idx → κ → Model → ℝ) (wave : idx → κ → ℝ),
    let site := physicalMixedSite A windows c s hs (blocks r) g F smooth μ hμ hμ₁
      r fine nonneg small p phase wave
    let G := site.G ∘ ((site.chart i).symm : Model → M)
    let moved := carrierTransportedFrame (nativeReferenceMap A c s F i) G frame
    (∀ x ∈ Z, ∀ v : Q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ G
      (physicalShapeColumns moved strength) x v‖) ∧
    ∀ (K : Set Model), IsCompact K → K ⊆ Z →
    ∀ det : Model → ℝ, ContinuousOn det O → (∀ y ∈ Z, Δ ≤ det y) →
    ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      (j : S ≃ₗ[ℝ] SymmetricSquare Model),
    ∃ (Ω : Set Model) (δ : ℝ), IsOpen Ω ∧ Z ⊆ Ω ∧ Ω ⊆ O ∧ 0 < δ ∧ thickening δ K ⊆ Ω ∧
      (∀ x ∈ Ω, Δ/2 ≤ det x) ∧ PhysicalSourceRowGeometry j μ G moved strength
        Ω Z ell (Δ/2) N (a^2) (max L 1) (2*R₀) (physicalShapeRieszPrice j/(α/2)) Fnew (E₀+1) := by
  obtain ⟨low,hLow,purchase⟩ := exists_measured_terminal_transport (n:=n) (q:=q) L a R α ha hα
  obtain ⟨radius,positive,unit,displacement⟩ := sampled_displacement_all_orders A low hLow
  refine ⟨radius,positive,unit,?_⟩
  intro m N F₀ E₀ V Rold hF hE
  obtain ⟨Hu,_,motion⟩ := displacement m N
  obtain ⟨R₀,Fnew,hR₀,hnew,read⟩ := purchase N Hu F₀ E₀ V Rold hF hE
  refine ⟨R₀,Fnew,hR₀,hnew,?_⟩
  intro c s hs blocks r hm g F smooth μ hμ hμ₁ second guard p source close b buffer
    i O Z opened sample inside seen f hess frame strength base jets ell Δ eb ed
    κ _ windows fine nonneg small phase wave site G moved
  let Fbar := physicalSourceComparison A s (blocks r) g F μ p
  let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : Model → M)) (c i) s
  let native := nativeReferenceMap A c s Fbar i
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have pos : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hb : b ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
      (Real.rpow_le_one p.positive.le p.small.le (blocks r).ε_pos.le)
  have actual := motion c s hs μ b hμ pos hb buffer F p.position p.smooth close demand i
  rw [← hm] at actual
  have reg := measured_centered_smooth A c s F smooth i O inside
  have now := measured_centered_smooth A c s Fbar source.1.2.1.comparisonSmooth i O inside
  have first (x : Model) (hx : x ∈ Z) : fderiv ℝ f x ∈ firstJets L a ∧
      ‖ShapeResponse.rawHessian f x‖ ≤ R ∧ ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R := by
    have lowRows := second i x (seen hx)
    have enough : (1:ℝ)/2 ≤ R := (by norm_num : (1:ℝ)/2 ≤ 1).trans hR
    have price := ShapeResponse.raw_jet_norms f x
    exact ⟨source.1.2.1.referenceFirst i x (seen hx),price.1.le.trans (lowRows.1.trans enough),
      price.2.le.trans (lowRows.2.trans enough)⟩
  have transported := read b μ Δ ell eb hb ed hμ hμ₁ O Z opened sample f fbar reg now first
    (fun x hx ↦ (actual x (seen hx)).1)
    (fun k hk x hx ↦ ⟨hess k hk x hx,(actual x (seen hx)).2 k hk⟩)
    frame strength base jets
  have pair := smoothedCorrectionPair_eq_physical A c s (blocks r).grade pos p.position demand
  have sameReference : site.reference = Fbar :=
    congrArg (fun W : M → Y ↦ installedPosition F W σ) (congrArg Prod.fst pair)
  have same : G = native :=
    congrArg (fun H : M → Y ↦ nativeReferenceMap A c s H i) sameReference
  have centered : fbar = fun y ↦ native y-(s:ℝ)⁻¹ • Fbar ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s Fbar i
  have columns : carrierTransportedFrame f fbar frame =
      carrierTransportedFrame (nativeReferenceMap A c s F i) native frame :=
    (carrier_native_rows_eq_global A c s F Fbar i μ frame strength).1
  dsimp only [moved]
  rw [same]
  refine ⟨?_,?_⟩
  · intro x hx v
    rw [← measured_synthesis_eq A c s F Fbar i μ frame strength x v]
    exact transported.1 x hx v
  intro K compact body det dc minor S _ _ _ j
  have mapPrice := source.sampled_centered_map hs ha i Z seen (ell:=ell) ell.property.le eb
  obtain ⟨Ω,δ,op,stay,sub,hd,pad,margin,geom⟩ :=
    transported.2 (a^2) (max L 1) (by positivity) mapPrice.1 mapPrice.2 K compact body det dc minor j
  refine ⟨Ω,δ,op,stay,sub,hd,pad,margin,?_⟩
  rw [← columns]
  exact PhysicalSourceRowGeometry.of_centered j _ centered op stay geom

#print axioms exists_measured_terminal_geometry
end CriticalEmbedding.Convergence
end
