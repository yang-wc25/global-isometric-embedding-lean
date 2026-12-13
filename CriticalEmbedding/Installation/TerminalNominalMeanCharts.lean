import CriticalEmbedding.Installation.TerminalNominalTensorFloor
import CriticalEmbedding.Installation.TerminalAppliedMeanChart

/-! Produce the normal mean charts from the selected nominal cores. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

section AppliedMeanChart

private local instance meanFirstNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance meanFirstSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance meanHessNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance meanHessSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

variable {«ι» : Type*} [Fintype «ι»] {J steps : ℕ}
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem native_performed_reference_mean_chart_at_regular_fields
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (c : «ι» → Eu n) (s : {r : ℝ // 0 < r}) (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (frameSmooth : ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain)
    (strengthSmooth : ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain)
    {κ shapeTol gainPrice gainTol : ℝ} (positive : 0 < κ)
    (read : TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol)
    (half : shapeTol ≤ κ/2)
    (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ (F (steps+1)))
    (O Z K : Set (Eu n)) (openO : IsOpen O) (sample : Z ⊆ O)
    (target : O ⊆ (A.nativeCharts c s i).target) (compact : IsCompact K) (body : K ⊆ Z)
    (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S)
    (metricReg : ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O)
    (metricPos : ∀ y ∈ O, ∀ u : S, u ≠ 0 → 0 < metric y u u)
    (forceReg : ContDiffOn ℝ ∞ forcing O) (off : ∀ y ∈ O, y ∉ K → forcing y = 0) :
    let shift := fun y => lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (steps+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    (∀ y ∈ app.window.observations, ∀ v : Eu q,
      κ * ‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
    ∃ (chart : NormalMeanChart S q (F (steps+1)) (A.nativeCharts c s i) ((s:ℝ)*app.window.μ))
      (ρ : ℝ), 0 < ρ ∧ thickening ρ K ⊆ chart.domain ∧ Z ⊆ chart.domain ∧ chart.domain ⊆ O ∧
      chart.support = K ∧ chart.stress = j ∧ chart.metric = metric ∧ chart.forcing = forcing ∧
      chart.frame = (fun y => (frame y).comp (strength y)) ∧
      chart.row = physicalMaterialShapeRow j app.window.μ f frame strength := by
  classical
  intro shift f frame strength dom seen model
  let μ := app.window.μ
  let Fstar := F (steps+1)
  let fc := nativePosition (Fstar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered := native_centered_position_eq A c s Fstar i
  have df : fderiv ℝ fc = fderiv ℝ f := by
    unfold fc
    rw [centered]
    change fderiv ℝ (fun y => f y - (s:ℝ)⁻¹ • Fstar ((A.chart i).symm (c i))) = fderiv ℝ f
    funext y
    rw [fderiv_sub_const]
  have ddf := congrArg (fderiv ℝ) df
  have rf := native_reference_smooth_on_chart A c s Fstar hF i O target
  have shiftReg : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have rf₀ : ContDiffOn ℝ ∞ frame O := frameSmooth.comp shiftReg.contDiffOn dom
  have re : ContDiffOn ℝ ∞ strength O := strengthSmooth.comp shiftReg.contDiffOn dom
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  have normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ firstJetNormal (fderiv ℝ f y) := by
    intro y hy v
    rw [← df, (arrays y (dom hy)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift y))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have cols := terminalSource_components openO μ f frame strength rf rf₀ re normal
  let syn := normalRowSynthesis μ f (physicalShapeColumns frame strength)
  have floor (y) (hy : y∈Z) (v : Eu q) : (κ/2)*‖v‖ ≤ ‖syn y v‖ := by
    have paid := lastWave_reference_floor app read half model y (seen hy) v
    change (κ/2)*‖v‖ ≤ ‖normalRowSynthesis μ fc (physicalShapeColumns frame strength) y v‖ at paid
    simpa only [syn, normalRowSynthesis_apply, normalizedNormalShapeRow, nativeSecondFormArray,
      df, ddf] using paid
  have synReg : ContDiffOn ℝ ∞ syn O := by
    apply ContDiffOn.sum
    intro h _
    let coord : Eu q →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj h).comp (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap
    exact (ContinuousLinearMap.smulRightL ℝ (Eu q) (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) coord).contDiff.comp_contDiffOn (cols h)
  obtain ⟨Ω,ρ,op,keep,sub,hρ,pad,pay⟩ := exists_terminal_operator_buffer
    (X := Eu n) (U := Eu q) (U' := Eu q)
    (V := Eu n →L[ℝ] Eu n →L[ℝ] ℝ) (V' := Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
    openO sample compact body
    syn syn (fun _ => (1:ℝ)) synReg.continuousOn synReg.continuousOn continuousOn_const
    (half_pos positive) (half_pos positive) zero_lt_one floor floor (fun _ _ => le_rfl)
  have src : PhysicalShapeRowSource μ ((κ/2)/2) f frame strength Ω :=
    ⟨half_pos (half_pos positive), fun y hy => rf.contDiffAt (openO.mem_nhds (sub hy)),
      fun y hy => (pay y hy).1⟩
  let rawChart : NormalMeanChart S q ((s:ℝ)⁻¹ • Fstar) (A.nativeCharts c s i) μ := {
    domain := Ω
    openDomain := op
    inside := sub.trans target
    support := K
    compact := compact
    buffered := body.trans keep
    stress := j
    metric := metric
    row := physicalMaterialShapeRow j μ f frame strength
    frame := fun y => (frame y).comp (strength y)
    forcing := forcing
    metricSmooth := metricReg.mono sub
    rowSmooth := (physicalMaterialShapeRow_smooth j μ f frame strength cols).mono sub
    frameSmooth := (rf₀.mono sub).clm_comp (re.mono sub)
    forcingSmooth := forceReg.mono sub
    positive := fun y hy => metricPos y (sub hy)
    onto := src.material_onto j
    vanishes := fun y hy => off y (sub hy)
    normal := fun y hy => normal y (sub hy)
    shape := fun y hy => physicalMaterialShapeRow_read j μ f frame strength (src.regular y hy) }
  let chart : NormalMeanChart S q Fstar (A.nativeCharts c s i) ((s:ℝ)*μ) :=
    native_rescaled_mean_chart rawChart (s:ℝ) s.property.ne'
      (by rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]) rfl
  exact ⟨chart,ρ,hρ,pad,keep,sub,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms native_performed_reference_mean_chart_at_regular_fields

/-- Build the original mean chart from the same performed last waveform.
The metric and forcing are the supplied physical fields, and the support is
their original compact body. The model floor supplies the actual row rank. -/
theorem exists_performed_reference_normal_mean_chart
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (c : «ι» → Eu n) (s : {r : ℝ // 0 < r}) (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    {F₀ E₀ Vr : ℝ} (ops : TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr)
    {κ shapeTol gainPrice gainTol : ℝ} (positive : 0 < κ)
    (read : TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol)
    (half : shapeTol ≤ κ/2)
    (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ (F (steps+1)))
    (O Z K : Set (Eu n)) (openO : IsOpen O) (sample : Z ⊆ O)
    (target : O ⊆ (A.nativeCharts c s i).target) (compact : IsCompact K) (body : K ⊆ Z)
    (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S)
    (metricReg : ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O)
    (metricPos : ∀ y ∈ O, ∀ u : S, u ≠ 0 → 0 < metric y u u)
    (forceReg : ContDiffOn ℝ ∞ forcing O) (off : ∀ y ∈ O, y ∉ K → forcing y = 0) :
    let shift := fun y => lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (steps+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    (∀ y ∈ app.window.observations, ∀ v : Eu q,
      κ * ‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
    ∃ (chart : NormalMeanChart S q (F (steps+1)) (A.nativeCharts c s i) ((s:ℝ)*app.window.μ))
      (ρ : ℝ), 0 < ρ ∧ thickening ρ K ⊆ chart.domain ∧ Z ⊆ chart.domain ∧ chart.domain ⊆ O ∧
      chart.support = K ∧ chart.stress = j ∧ chart.metric = metric ∧ chart.forcing = forcing ∧
      chart.frame = (fun y => (frame y).comp (strength y)) ∧
      chart.row = physicalMaterialShapeRow j app.window.μ f frame strength := by
  exact native_performed_reference_mean_chart_at_regular_fields A j c s F i app
    ops.frameReg ops.strengthReg positive read half hF O Z K openO sample target compact body
    metric forcing metricReg metricPos forceReg off

/-- The rank of the originally selected blocks buys a common model floor
before the low-class book or any subsequent performed history. Actual models
are compared to the same compact family at every observation. -/
theorem exists_performed_comparison_normal_mean_chart_of_nominal_cores
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (pivot : Piece → S →L[ℝ] Eu q) (pivotOnto : ∀ l, Surjective (pivot l))
    (selected : ∀ l x, x∈core l → (GlobalEmbedding.Upgrade.rankQBlockA (pivot l) (nominal l x)).IsInvertible) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧
    ∀ (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
      (L a rBase R η : ℝ), 0<a → 0<rBase → rBase≤1 →
      UniformPhysicalComparisonLowJets g A (1/2) L a rBase → 1≤R → 0<η →
    ∃ r : ℝ, 0<r ∧ r≤rBase ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    ∀ (F₀ E₀ Vr : ℝ), TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr → 1≤J → Vr≤R →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∃ l x, x∈core l ∧ ‖terminalModelShape j app.window app.frame y - nominal l x‖≤α) →
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let f := nativeReferenceMap A c s Fstar i
    let fbar := nativeReferenceMap A c s Fbar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let moved := carrierTransportedFrame f fbar frame
    ∀ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (Z : Set (Eu n)),
    old.stress=j → EqOn old.frame (fun y ↦ (frame y).comp (strength y)) old.domain →
    old.support⊆Z → Z⊆old.domain → Z⊆A.observationSet c s i → MapsTo shift old.domain app.window.domain → MapsTo shift Z app.window.observations →
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  classical
  obtain ⟨α,hα,κ,hκ,cert⟩ := selected_nominal_tensor_floor j core compact nominal regular pivot pivotOnto selected
  refine ⟨α,hα,κ,hκ,?_⟩
  intro g A L a rBase R η ha hr hr1 book oneR hη
  obtain ⟨r,hradius,within,buy⟩ := exists_performed_comparison_normal_mean_chart
    (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) (q:=q) g A j L a rBase R κ η ha hr hr1 book oneR hκ hη
  refine ⟨r,hradius,within,?_⟩
  intro m N
  obtain ⟨Hu,hHu,window⟩ := buy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e F₀ E₀ Vr
    ops one bound hF relative source tol gain gainTol read tolSmall fit
  exact window c s hs F i z debit sl T data mat hist sh C amp fee err prev app
    F₀ E₀ Vr ops one bound hF relative source tol gain gainTol read tolSmall (fun y hy => by
      obtain ⟨l,x,hx,close⟩ := fit y hy
      exact cert l x hx (terminalShapeModel app.window app.frame y) close)

theorem native_performed_normal_mean_charts_of_full_nominal
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (onto : ∀ l x, x∈core l → Function.Surjective (nominal l x)) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧
    ∀ (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
      (L a rBase R η : ℝ), 0<a → 0<rBase → rBase≤1 →
      UniformPhysicalComparisonLowJets g A (1/2) L a rBase → 1≤R → 0<η →
    ∃ r : ℝ, 0<r ∧ (r≤rBase ∧ nativeComparisonFirstAtRadius g A L a r) ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ {J steps : ℕ} {Ord Res Ax Mode Site Reg Donor Copy : Type*}
      [Fintype Reg] [Fintype Donor] [Fintype Copy]
      {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)]
      [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)],
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain →
    ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain →
    (∀ k : Fin q, ∀ y∈app.window.observations,
      ‖terminalCarrierColumn app.window app.frame k y‖≤R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖≤R) →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∃ (l : Piece) (x : Mark l) (U : Eu q ≃ₗᵢ[ℝ] Eu q),
      x∈core l ∧ ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp (terminalModelShape j app.window app.frame y) - nominal l x‖≤α) →
    let f := nativeReferenceMap A c s Fstar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    ∀ (O Z K : Set (Eu n)), IsOpen O → Z⊆O → O⊆e.target → IsCompact K → K⊆Z → Z⊆A.observationSet c s i →
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    ∀ (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S),
    ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O →
    (∀ y ∈ O, ∀ v : S, v ≠ 0 → 0 < metric y v v) →
    ContDiffOn ℝ ∞ forcing O → (∀ y ∈ O, y ∉ K → forcing y = 0) →
    ∃ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (pad : ℝ), 0<pad ∧ thickening pad K ⊆ old.domain ∧
      Z⊆old.domain ∧ old.domain⊆O ∧ old.support=K ∧ old.stress=j ∧ old.metric=metric ∧ old.forcing=forcing ∧
      old.frame=(fun y ↦ (frame y).comp (strength y)) ∧ old.row=physicalMaterialShapeRow j μ f frame strength ∧
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let fbar := nativeReferenceMap A c s Fbar i
    let moved := carrierTransportedFrame f fbar frame
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  classical
  obtain ⟨α,hα,κ,hκ,cert⟩ := surjective_nominal_tensor_floor_in_output_coordinates
    j core compact nominal regular onto
  refine ⟨α,hα,κ,hκ,?_⟩
  intro g A L a rBase R η ha hr hr1 book oneR hη
  obtain ⟨r,hradius,within,buy⟩ := native_performed_comparison_mean_chart_at_column_bounds
    (q:=q) g A j L a rBase R κ η ha hr hr1 book oneR hκ hη
  refine ⟨r,hradius,within,?_⟩
  intro m N
  obtain ⟨Hu,hHu,window⟩ := buy m N
  refine ⟨Hu,hHu,?_⟩
  intro J steps Ord Res Ax Mode Site Reg Donor Copy instReg instDonor instCopy W instNorm instInner instComplete
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e frameSmooth strengthSmooth
    points hF relative source tol gain gainTol read tolSmall fit
  have model (y) (hy : y∈app.window.observations) :
      ∀ v : Eu q, κ*‖v‖≤‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖ := by
    obtain ⟨l,x,U,hx,close⟩ := fit y hy
    change ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (terminalTensorStressRead j (terminalShapeModel app.window app.frame y)) - nominal l x‖ ≤ α at close
    exact cert l x hx (terminalShapeModel app.window app.frame y) U close
  intro f shift frame strength O Z K openO sample target compactK body observed dom seen
    metric forcing metricReg metricPos forceReg off
  obtain ⟨old,pad,hpad,padded,keep,inside,supp,hj,hm,hf,frameEq,rowEq⟩ :=
    native_performed_reference_mean_chart_at_regular_fields A j c s F i app frameSmooth strengthSmooth
      hκ read tolSmall hF O Z K
      openO sample target compactK body metric forcing metricReg metricPos forceReg off dom seen model
  refine ⟨old,pad,hpad,padded,keep,inside,supp,hj,hm,hf,frameEq,rowEq,?_⟩
  intro p hp b hb hb1 buffer «D» pair Fbar fbar moved
  exact window (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) c s hs F i z debit sl T data mat hist sh C amp fee err prev app
    points frameSmooth strengthSmooth hF relative source tol gain gainTol read tolSmall model
    p hp b hb hb1 buffer «D» old Z hj (fun y _ => congrFun frameEq y)
    (by simpa only [supp] using body) keep observed (fun y hy => dom (inside hy)) seen

/-- Construct both physical mean charts using one selected nominal family,
one model floor and one low-class radius. The reference chart is built from
the actual waveform and the given forcing, then used for every permitted
smoothed comparison with its entire compact support retained. -/
theorem exists_performed_normal_mean_charts_of_nominal_cores
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (pivot : Piece → S →L[ℝ] Eu q) (pivotOnto : ∀ l, Surjective (pivot l))
    (selected : ∀ l x, x∈core l → (GlobalEmbedding.Upgrade.rankQBlockA (pivot l) (nominal l x)).IsInvertible) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧
    ∀ (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
      (L a rBase R η : ℝ), 0<a → 0<rBase → rBase≤1 →
      UniformPhysicalComparisonLowJets g A (1/2) L a rBase → 1≤R → 0<η →
    ∃ r : ℝ, 0<r ∧ r≤rBase ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
    ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ (F : ℕ → M → Eu (criticalDim n)) (i : «ι») (z : Eu n)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
      (T : TerminalFourierData Reg Res Mode (Eu n) W)
      (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
      (mat : FourPartEntryMaterial T data) (hist : HistoryPrices) (sh : ShapePrices) (C amp fee err prev : ℝ)
      (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps C amp fee err prev F debit sl (A.chart i) (c i) z s),
    let μ := app.window.μ
    let Fstar := F (steps+1)
    let e := A.nativeCharts c s i
    ∀ (F₀ E₀ Vr : ℝ), TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr → 1≤J → Vr≤R →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∃ l x, x∈core l ∧ ‖terminalModelShape j app.window app.frame y - nominal l x‖≤α) →
    let f := nativeReferenceMap A c s Fstar i
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s+y
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    ∀ (O Z K : Set (Eu n)), IsOpen O → Z⊆O → O⊆e.target → IsCompact K → K⊆Z → Z⊆A.observationSet c s i →
    MapsTo shift O app.window.domain → MapsTo shift Z app.window.observations →
    ∀ (metric : Eu n → S ≃L[ℝ] StrongDual ℝ S) (forcing : Eu n → StrongDual ℝ S),
    ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) O →
    (∀ y ∈ O, ∀ v : S, v ≠ 0 → 0 < metric y v v) →
    ContDiffOn ℝ ∞ forcing O → (∀ y ∈ O, y ∉ K → forcing y = 0) →
    ∃ (old : NormalMeanChart S q Fstar e ((s:ℝ)*μ)) (pad : ℝ), 0<pad ∧ thickening pad K ⊆ old.domain ∧
      Z⊆old.domain ∧ old.domain⊆O ∧ old.support=K ∧ old.stress=j ∧ old.metric=metric ∧ old.forcing=forcing ∧
      old.frame=(fun y ↦ (frame y).comp (strength y)) ∧ old.row=physicalMaterialShapeRow j μ f frame strength ∧
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r → ∀ (b : ℝ), 0<b → b≤1 → 2*b≤A.radius →
    ∀ «D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    let fbar := nativeReferenceMap A c s Fbar i
    let moved := carrierTransportedFrame f fbar frame
    ∃ updated : NormalMeanChart S q Fbar e ((s:ℝ)*μ),
      Z⊆updated.domain ∧ updated.domain⊆old.domain ∧ updated.support=old.support ∧
      updated.stress=old.stress ∧ updated.metric=old.metric ∧ updated.forcing=old.forcing ∧
      updated.frame=(fun y ↦ (moved y).comp (strength y)) ∧
      updated.row=physicalMaterialShapeRow j μ fbar moved strength ∧
      ∀ x∈Z, (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧
        ∀ d≤N, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) x‖≤Hu := by
  classical
  have onto (l : Piece) (x : Mark l) (hx : x∈core l) : Surjective (nominal l x) := by
    have top : (pivot l).range=⊤ := LinearMap.range_eq_top.mpr (pivotOnto l)
    have rank := GlobalEmbedding.Upgrade.rankQSchur_finrank_range (pivot l) (nominal l x) (selected l x hx)
    have full : Module.finrank ℝ (pivot l).range=Module.finrank ℝ (Eu q) := by rw [top]; simp
    rw [full] at rank
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact (Submodule.finrank_le _).antisymm (by omega)
  obtain ⟨α,hα,κ,hκ,all⟩ := native_performed_normal_mean_charts_of_full_nominal
    (M:=M) («ι»:=«ι») (q:=q) j core compact nominal regular onto
  refine ⟨α,hα,κ,hκ,?_⟩
  intro g A L a rBase R η ha hr hr1 book oneR hη
  obtain ⟨r,hradius,within,buy⟩ := all g A L a rBase R η ha hr hr1 book oneR hη
  refine ⟨r,hradius,within.1,?_⟩
  intro m N
  obtain ⟨Hu,hHu,window⟩ := buy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e F₀ E₀ Vr
    ops one bound hF relative source tol gain gainTol read tolSmall fit
  have col := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
    app.shape.valid.openDomain app.shape.valid.observed ops.reader
  have points (k : Fin q) (y : Eu n) (hy : y∈app.window.observations) :
      ‖terminalCarrierColumn app.window app.frame k y‖≤R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖≤R := by
    constructor
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_zero]
        using (col k).2.2 0 (Nat.zero_le _) y hy
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one]
        using (col k).2.2 1 one y hy
  refine window (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) c s hs F i z debit sl T data mat hist sh C amp fee err prev app
    ops.frameReg ops.strengthReg points hF relative source tol gain gainTol read tolSmall ?_
  intro y hy
  obtain ⟨l,x,hx,close⟩ := fit y hy
  let U := LinearIsometryEquiv.refl ℝ (Eu q)
  refine ⟨l,x,U,hx,?_⟩
  have idComp (row : S →L[ℝ] Eu q) :
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp row = row := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [idComp]
  exact close

end AppliedMeanChart

end CriticalEmbedding.Installation.TerminalSampledShape
end
