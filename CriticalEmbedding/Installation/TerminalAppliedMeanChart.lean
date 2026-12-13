import CriticalEmbedding.Installation.TerminalPhysicalSampling

/-! Transfer the normal mean chart, using the performed frame and the sampled comparison. -/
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

def native_rescaled_mean_chart
    {F G : M → Eu (criticalDim n)} {e : OpenPartialHomeomorph M (Eu n)} {σ τ : ℝ}
    («D» : NormalMeanChart S q F e σ) (a : ℝ) (ha : a≠0) (globalMap : G=a • F)
    (scale : τ=a*σ) : NormalMeanChart S q G e τ := by
  let f := F ∘ (e.symm : Eu n → M)
  have scaled : G ∘ (e.symm : Eu n → M)=a • f := by rw [globalMap] <;> rfl
  have range (L : Eu n →L[ℝ] Eu (criticalDim n)) :
      LinearMap.range (a • L).toLinearMap=LinearMap.range L.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨a • v,L.map_smul a v⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨a⁻¹ • v,?_⟩
      change a • L (a⁻¹ • v)=L v
      rw [map_smul,smul_smul,mul_inv_cancel₀ ha,one_smul]
  have sameNormal (x : Eu n) : firstJetNormal (fderiv ℝ (a • f) x)=firstJetNormal (fderiv ℝ f x) := by
    rw [fderiv_const_smul_field a]
    change (LinearMap.range (a • (fderiv ℝ f x)).toLinearMap)ᗮ=_
    exact congrArg (fun V : Submodule ℝ (Eu (criticalDim n)) ↦ Vᗮ) (range (fderiv ℝ f x))
  have second (x v w : Eu n) : nativeSecondFormArray (a • f) x v w=a • nativeSecondFormArray f x v w := by
    change (firstJetNormal (fderiv ℝ (a • f) x)).starProjection (fderiv ℝ (fderiv ℝ (a • f)) x v w)=_
    have proj := congrArg (fun V : Submodule ℝ (Eu (criticalDim n)) => V.starProjection) (sameNormal x)
    have ddf : fderiv ℝ (a • fderiv ℝ f) = a • fderiv ℝ (fderiv ℝ f) :=
      fderiv_const_smul_field a
    rw [proj,fderiv_const_smul_field a,ddf]
    exact map_smul _ a (fderiv ℝ (fderiv ℝ f) x v w)
  refine {
    domain := «D».domain, openDomain := «D».openDomain, inside := «D».inside
    support := «D».support, compact := «D».compact, buffered := «D».buffered
    stress := «D».stress, metric := «D».metric, frame := «D».frame, row := «D».row, forcing := «D».forcing
    metricSmooth := «D».metricSmooth, rowSmooth := «D».rowSmooth, frameSmooth := «D».frameSmooth
    forcingSmooth := «D».forcingSmooth, positive := «D».positive, onto := «D».onto, vanishes := «D».vanishes
    normal := ?_, shape := ?_ }
  · intro x hx v
    change «D».frame x v ∈ firstJetNormal (fderiv ℝ (G ∘ (e.symm : Eu n → M)) x)
    rw [scaled,sameNormal]
    exact «D».normal x hx v
  · intro x hx v w
    change «D».row x («D».stress.symm (symmetricSquareProduct (Eu n) v w)) =
      τ⁻¹ • («D».frame x).adjoint (nativeSecondFormArray (G ∘ (e.symm : Eu n → M)) x v w)
    have factor : (a*σ)⁻¹*a=σ⁻¹ := by simp [mul_inv_rev,mul_assoc,ha]
    rw [scaled,second,map_smul,smul_smul,scale,factor]
    exact «D».shape x hx v w

private theorem native_transported_mean_domain
    {F₀ F₁ : M → Eu (criticalDim n)} {e : OpenPartialHomeomorph M (Eu n)} {μ : ℝ}
    (old : NormalMeanChart S q F₀ e μ) (Z : Set (Eu n))
    (sample : Z ⊆ old.domain) (body : old.support ⊆ Z)
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q)
    (a β : ℝ) (ha : 0 < a) (hβ : 0 < β)
    (rf : ContDiffOn ℝ ∞ (F₀ ∘ (e.symm : Eu n → M)) old.domain)
    (rb : ContDiffOn ℝ ∞ (F₁ ∘ (e.symm : Eu n → M)) old.domain)
    (rframe : ContDiffOn ℝ ∞ frame old.domain) (re : ContDiffOn ℝ ∞ strength old.domain) :
    let f := F₀ ∘ (e.symm : Eu n → M)
    let fbar := F₁ ∘ (e.symm : Eu n → M)
    let updated := carrierTransportedFrame f fbar frame
    let newRow := physicalMaterialShapeRow old.stress μ fbar updated strength
    (∀ x ∈ Z, ∀ v, a*‖v‖ ≤ ‖fderiv ℝ f x v‖) →
    (∀ x ∈ Z, ‖fderiv ℝ fbar x-fderiv ℝ f x‖ ≤ a/48) →
    (∀ x ∈ Z, ∀ v : Eu q, β*‖v‖ ≤ ‖normalRowSynthesis μ fbar (physicalShapeColumns updated strength) x v‖) →
    ∃ newChart : NormalMeanChart S q F₁ e μ,
      Z ⊆ newChart.domain ∧ newChart.domain ⊆ old.domain ∧ newChart.support=old.support ∧ newChart.stress=old.stress ∧
      newChart.metric=old.metric ∧ newChart.forcing=old.forcing ∧ newChart.row=newRow ∧
      newChart.frame=fun y ↦ (updated y).comp (strength y) := by
  classical
  intro f fbar updated newRow floor gap synthesis
  let g := fderiv ℝ f
  let d := fun x ↦ fderiv ℝ fbar x-g x
  have rg : ContDiffOn ℝ ∞ g old.domain := rf.fderiv_of_isOpen old.openDomain (m:=∞) (by simp)
  have rd : ContDiffOn ℝ ∞ d old.domain := (rb.fderiv_of_isOpen old.openDomain (m:=∞) (by simp)).sub rg
  have hmargin : ContinuousOn (fun x ↦ a/12-‖d x‖) old.domain := continuousOn_const.sub rd.continuousOn.norm
  obtain ⟨U,_,openU,keepU,inOld,_,_,guard⟩ :=
    exists_terminal_operator_buffer old.openDomain sample old.compact body g g
      (fun x ↦ a/12-‖d x‖) rg.continuousOn rg.continuousOn hmargin ha ha
      (show 0<a/24 by positivity) floor floor (fun x hx ↦ by
        have h : ‖d x‖ ≤ a/48 := gap x hx
        linarith)
  have proj : ContDiffOn ℝ ∞ (fun x ↦ (firstJetNormal (g x)).starProjection) U := by
    intro x hx
    exact (UniformPolar.contDiffAt_normalProjection (g x) (a/2) (half_pos ha)
      (guard x hx).1).comp_contDiffWithinAt x ((rg.mono inOld) x hx)
  let pair := fun x ↦ (g x,d x)
  have fields : ContDiffOn ℝ ∞ pair U := (rg.mono inOld).prodMk (rd.mono inOld)
  have rem : ContDiffOn ℝ ∞ (UniformPolar.transportRemainder ∘ pair) U := by
    intro x hx
    have det := (guard x hx).2.2
    have tiny : ‖d x‖ ≤ (a/2)/6 := by
      change (a/24)/2 ≤ a/12-‖d x‖ at det
      linarith
    exact (UniformPolar.contDiffAt_transportRemainder (g x) (d x) (a/2) (half_pos ha)
      (guard x hx).1 tiny).comp_contDiffWithinAt x (fields x hx)
  have rawPolar : (fun x ↦ actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection (firstJetNormal (g x)).starProjection) =
      (fun x ↦ UniformPolar.transportRemainder (pair x)+(firstJetNormal (g x)).starProjection) := by
    funext x
    have sum : g x+d x=fderiv ℝ fbar x := by dsimp only [d]; abel
    simp only [UniformPolar.transportRemainder,pair,sum,sub_add_cancel]
  have movedReg : ContDiffOn ℝ ∞ updated U := by
    change ContDiffOn ℝ ∞ (fun x ↦ (actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection
      (firstJetNormal (g x)).starProjection).comp (frame x)) U
    have reg : ContDiffOn ℝ ∞ (fun x ↦ actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection
        (firstJetNormal (g x)).starProjection) U := by
      rw [rawPolar]
      exact rem.add proj
    exact reg.clm_comp (rframe.mono inOld)
  have movedNormal : ∀ x ∈ U, ∀ v, updated x (strength x v) ∈ firstJetNormal (fderiv ℝ fbar x) := by
    intro x _ v
    change actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have cols := terminalSource_components openU μ fbar updated strength (rb.mono inOld)
    movedReg (re.mono inOld) movedNormal
  have rowReg := physicalMaterialShapeRow_smooth old.stress μ fbar updated strength cols
  have synReg : ContDiffOn ℝ ∞ (normalRowSynthesis μ fbar (physicalShapeColumns updated strength)) U := by
    apply ContDiffOn.sum
    intro i _
    let coord : Eu q →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap
    exact (ContinuousLinearMap.smulRightL ℝ (Eu q) (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) coord).contDiff.comp_contDiffOn (cols i)
  let syn := normalRowSynthesis μ fbar (physicalShapeColumns updated strength)
  obtain ⟨Ω,_,op,keep,sub,_,_,openFloor⟩ := exists_terminal_operator_buffer
    (X := Eu n) (U := Eu q) (U' := Eu q)
    (V := Eu n →L[ℝ] Eu n →L[ℝ] ℝ) (V' := Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
    openU keepU old.compact
    body syn syn (fun _ ↦ (1:ℝ)) synReg.continuousOn synReg.continuousOn continuousOn_const
    hβ hβ zero_lt_one synthesis synthesis (fun _ _ ↦ le_rfl)
  have inside := sub.trans inOld
  have source : PhysicalShapeRowSource μ (β/2) fbar updated strength Ω :=
    ⟨half_pos hβ,fun x hx ↦ rb.contDiffAt (old.openDomain.mem_nhds (inside hx)),fun x hx ↦ (openFloor x hx).1⟩
  let newChart : NormalMeanChart S q F₁ e μ := {
    domain := Ω
    openDomain := op
    inside := inside.trans old.inside
    support := old.support
    compact := old.compact
    buffered := body.trans keep
    stress := old.stress
    metric := old.metric
    row := newRow
    frame := fun y ↦ (updated y).comp (strength y)
    forcing := old.forcing
    metricSmooth := old.metricSmooth.mono inside
    rowSmooth := rowReg.mono sub
    frameSmooth := (movedReg.mono sub).clm_comp (re.mono inside)
    forcingSmooth := old.forcingSmooth.mono inside
    positive := fun y hy ↦ old.positive y (inside hy)
    onto := source.material_onto old.stress
    vanishes := fun y hy ↦ old.vanishes y (inside hy)
    normal := fun x hx ↦ movedNormal x (sub hx)
    shape := fun x hx ↦ physicalMaterialShapeRow_read old.stress μ fbar updated strength (source.regular x hx) }
  exact ⟨newChart,keep,inside,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {«ι» : Type*} [Fintype «ι»] {J steps : ℕ}
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

abbrev nativeComparisonFirstAtRadius
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (L a r : ℝ) : Prop :=
  ∀ (m : ℕ) (c : «ι» → Eu n) (s : {t : ℝ // 0<t}), (s:ℝ)≤1 →
  ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
  ∀ (F : M → Eu (criticalDim n)), ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
  (∀ x v, |originalResidual g F x v v| ≤ (1/2:ℝ)*g.inner x v v) →
  NativeReferenceSecondThird A c s (1/2) F →
  ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤r →
  ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)) (i : «ι»),
  let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
  let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
  let f := nativeReferenceMap A c s F i
  let fbar := nativeReferenceMap A c s Fbar i
  ∀ x∈A.observationSet c s i,
    fderiv ℝ f x∈firstJets L a ∧ ‖fderiv ℝ (μ⁻¹ • (fbar-f)) x‖≤a/48

#print axioms nativeComparisonFirstAtRadius

theorem native_performed_comparison_mean_chart_at_column_bounds
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (L a rBase R κ η : ℝ)
    (ha : 0<a) (hr : 0<rBase) (hr1 : rBase≤1) (book : UniformPhysicalComparisonLowJets g A (1/2) L a rBase)
    (oneR : 1≤R) (hk : 0<κ) (hη : 0<η) :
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
    (∀ k : Fin q, ∀ y ∈ app.window.observations,
      ‖terminalCarrierColumn app.window app.frame k y‖ ≤ R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖ ≤ R) →
    ContDiffOn ℝ ∞ (terminalCarrierFrame app.window app.frame) app.window.domain →
    ContDiffOn ℝ ∞ (terminalHeldStrength app.frame app.window.C) app.window.domain →
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fstar →
    (∀ x v, |originalResidual g Fstar x v v|≤(1/2:ℝ)*g.inner x v v) → NativeReferenceSecondThird A c s (1/2) Fstar →
    ∀ (shapeTol gainPrice gainTol : ℝ), TerminalShapeReadingAt app.frame app.shape C shapeTol gainPrice gainTol →
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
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
  obtain ⟨δ,hδ,hδa,payFloor⟩ := exists_terminal_sampled_comparison_floor (n:=n) (q:=q) L a R (κ/2) ha (half_pos hk)
  obtain ⟨rMotion,hMotion,_,buyMotion⟩ := sampled_displacement_all_orders A δ hδ
  obtain ⟨rRow,hRow,inBase,_,buyRows⟩ := exists_same_low_class_shape_sampling (q:=q) g A j L a rBase R η ha hr hr1 book oneR hη
  have firstAt : nativeComparisonFirstAtRadius g A L a (min rRow rMotion) := by
    intro m c s hs μ b hm hm1 hb hb1 buffer F hF relative source p hp «D» i pair Fbar f fbar x hx
    have low : ‖p.low A c s‖≤rBase := hp.trans ((min_le_left rRow rMotion).trans inBase)
    have physical := book F hF relative c s hs source μ hm hm1 p.position p.smooth low m b hb buffer «D»
    let fc := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
    let bc := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
    have fcEq := native_centered_position_eq A c s F i
    have bcEq := native_centered_position_eq A c s Fbar i
    have df : fderiv ℝ fc=fderiv ℝ f := by
      unfold fc
      rw [fcEq]
      change fderiv ℝ (fun y => f y - (s:ℝ)⁻¹ • F ((A.chart i).symm (c i))) = fderiv ℝ f
      funext y
      rw [fderiv_sub_const]
    have cd : fderiv ℝ (μ⁻¹ • (bc-fc))=fderiv ℝ (μ⁻¹ • (fbar-f)) := by
      unfold bc fc; rw [bcEq,fcEq]
      exact native_divided_displacement_first_eq f fbar _ _ μ
    obtain ⟨_,_,motion⟩ := buyMotion m 0
    have measured := (motion c s hs μ b hm hb hb1 buffer F p.position p.smooth
      (hp.trans (min_le_right rRow rMotion)) «D» i x hx).1
    have hsmall : ‖fderiv ℝ (μ⁻¹ • (bc-fc)) x‖≤δ := measured.1
    constructor
    · rw [←df]
      exact physical.referenceFirst i x hx
    · rw [←cd]
      exact hsmall.trans hδa
  refine ⟨min rRow rMotion,lt_min hRow hMotion,⟨(min_le_left ..).trans inBase,firstAt⟩,?_⟩
  intro m N
  obtain ⟨Hu,hHu,rows⟩ := buyRows m N
  obtain ⟨_,_,motion⟩ := buyMotion m 0
  refine ⟨Hu,hHu,?_⟩
  intro J steps Ord Res Ax Mode Site Reg Donor Copy instReg instDonor instCopy W instNorm instInner instComplete
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e points frameSmooth strengthSmooth hF relative source tol gain gainTol read tolSmall model p hp
    b hb hb1 buffer «D» pair Fbar f fbar shift frame strength moved oldPhysical Z hj frameRead body sample observed dom seen
  let old : NormalMeanChart S q ((s:ℝ)⁻¹ • Fstar) e μ :=
    native_rescaled_mean_chart oldPhysical (s:ℝ)⁻¹ (inv_ne_zero s.property.ne') rfl
      (by rw [←mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul])
  have stressEq : old.stress=j := hj
  have frames : EqOn old.frame (fun y ↦ (frame y).comp (strength y)) old.domain := frameRead
  have hm : 0<μ := app.shape.valid.μ_pos
  have hm1 : μ≤1 := app.shape.valid.μ_le
  obtain ⟨physical,rowAt⟩ := rows c s hs μ b hm hm1 hb hb1 buffer Fstar hF relative source p (hp.trans (min_le_left ..)) «D»
  have fReg := native_reference_smooth_on_chart A c s Fstar hF i old.domain old.inside
  have fbReg := native_reference_smooth_on_chart A c s Fbar physical.comparisonSmooth i old.domain old.inside
  let u := μ⁻¹ • (fbar-f)
  have uReg : ContDiffOn ℝ ∞ u old.domain := (fbReg.sub fReg).const_smul μ⁻¹
  let fc := nativePosition (Fstar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let bc := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have fcEq := native_centered_position_eq A c s Fstar i
  have bcEq := native_centered_position_eq A c s Fbar i
  have df : fderiv ℝ fc=fderiv ℝ f := by
    unfold fc
    rw [fcEq]
    change fderiv ℝ (fun y => f y - (s:ℝ)⁻¹ • Fstar ((A.chart i).symm (c i))) = fderiv ℝ f
    funext y
    rw [fderiv_sub_const]
  have df₂ : fderiv ℝ (fderiv ℝ fc)=fderiv ℝ (fderiv ℝ f) := congrArg (fderiv ℝ) df
  have shReg : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have rf₀ : ContDiffOn ℝ ∞ frame old.domain := frameSmooth.comp shReg.contDiffOn dom
  have re₀ : ContDiffOn ℝ ∞ strength old.domain := strengthSmooth.comp shReg.contDiffOn dom
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  have colsReg (k : Fin q) : ContDiffOn ℝ ∞ (physicalShapeColumns frame strength k) old.domain :=
    rf₀.clm_apply (re₀.clm_apply contDiffOn_const)
  have colsNormal (k : Fin q) (x) (hx : x∈old.domain) :
      physicalShapeColumns frame strength k x ∈ firstJetNormal (fderiv ℝ f x) := by
    rw [←df,(arrays x (dom hx)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift x))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have hess (x) (hx : x∈Z) : ‖ShapeResponse.rawHessian f x‖≤R ∧
      ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R := by
    have hff : ShapeResponse.rawHessian fc=ShapeResponse.rawHessian f := df₂
    have low := source i x (observed hx)
    have eqs := ShapeResponse.raw_jet_norms fc x
    have hR : (1/2:ℝ)≤R := (by norm_num : (1/2:ℝ)≤1).trans oneR
    simpa only [hff] using And.intro (eqs.1.le.trans (low.1.trans hR)) (eqs.2.le.trans (low.2.trans hR))
  have colBound (k : Fin q) (x) (hx : x∈Z) : ‖physicalShapeColumns frame strength k x‖≤R ∧
      ‖fderiv ℝ (physicalShapeColumns frame strength k) x‖≤R := by
    let v := terminalCarrierColumn app.window app.frame k
    change ‖v (shift x)‖≤R ∧ ‖fderiv ℝ (fun y ↦ v (lastWaveOffset app.window.center (c i) s+y)) x‖≤R
    rw [fderiv_comp_add_left]
    exact points k (shift x) (seen hx)
  have first (x) (hx : x∈Z) : fderiv ℝ f x∈firstJets L a := by
    rw [←df]
    exact physical.referenceFirst i x (observed hx)
  have oldFloor (x) (hx : x∈Z) (v : Eu q) : (κ/2)*‖v‖ ≤ ‖normalRowSynthesis μ f (physicalShapeColumns frame strength) x v‖ := by
    have paid := lastWave_reference_floor app read tolSmall model x (seen hx) v
    change (κ/2)*‖v‖ ≤ ‖normalRowSynthesis μ fc (physicalShapeColumns frame strength) x v‖ at paid
    simpa only [normalRowSynthesis_apply,normalizedNormalShapeRow,nativeSecondFormArray,df,df₂] using paid
  have cd : fderiv ℝ (μ⁻¹ • (bc-fc))=fderiv ℝ u := by
    unfold bc fc; rw [bcEq,fcEq]
    exact native_divided_displacement_first_eq f fbar _ _ μ
  have cd₂ : ShapeResponse.rawHessian (μ⁻¹ • (bc-fc))=ShapeResponse.rawHessian u := congrArg (fderiv ℝ) cd
  have small (x) (hx : x∈Z) : ‖fderiv ℝ u x‖≤δ ∧ ‖ShapeResponse.rawHessian u x‖≤δ ∧ ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖≤δ := by
    have bill := (motion c s hs μ b hm hb hb1 buffer Fstar p.position p.smooth (hp.trans (min_le_right ..)) «D» i x (observed hx)).1
    change ‖fderiv ℝ (μ⁻¹ • (bc-fc)) x‖≤δ ∧ ‖ShapeResponse.rawHessian (μ⁻¹ • (bc-fc)) x‖≤δ ∧ ‖fderiv ℝ (ShapeResponse.rawHessian (μ⁻¹ • (bc-fc))) x‖≤δ at bill
    simpa only [cd,cd₂] using bill
  have newFloor := payFloor f fbar μ hm hm1 old.domain Z old.openDomain sample fReg uReg
    (fun x hx ↦ ⟨first x hx,hess x hx⟩) small frame strength colsReg colsNormal colBound oldFloor
  have gap (x) (hx : x∈Z) : ‖fderiv ℝ fbar x-fderiv ℝ f x‖≤a/48 := by
    have nb := old.openDomain.mem_nhds (sample hx)
    have d₁ := (fbReg.contDiffAt nb).differentiableAt (by simp)
    have d₀ := (fReg.contDiffAt nb).differentiableAt (by simp)
    have eq : μ • fderiv ℝ u x=fderiv ℝ fbar x-fderiv ℝ f x := by
      change μ • fderiv ℝ (μ⁻¹ • (fbar-f)) x=_
      rw [fderiv_const_smul (d₁.sub d₀) μ⁻¹,fderiv_sub d₁ d₀,smul_smul,mul_inv_cancel₀ hm.ne',one_smul]
    rw [←eq,norm_smul,Real.norm_eq_abs,abs_of_pos hm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm1).trans ((small x hx).1.trans hδa)
  obtain ⟨updated,inD,subD,sameSupport,sameStress,sameMetric,sameForcing,sameRow,sameFrame⟩ :=
    native_transported_mean_domain (F₁:=(s:ℝ)⁻¹ • Fbar) old Z sample body frame strength a ((κ/2)/2) ha (half_pos (half_pos hk)) fReg fbReg
      rf₀ re₀ (fun x hx ↦ (first x hx).2) gap newFloor
  rw [stressEq] at sameRow
  have oldEq : EqOn old.row (physicalMaterialShapeRow j μ f frame strength) old.domain := by
    intro x hx
    have actual : PhysicalRowReading old.stress μ f frame strength old.row x := by
      intro v w
      have actualRow := old.shape x hx v w
      rw [frames hx] at actualRow
      exact actualRow
    rw [←stressEq]
    exact actual.eq_material (fReg.contDiffAt (old.openDomain.mem_nhds hx))
  let physicalChart : NormalMeanChart S q Fbar e ((s:ℝ)*μ) :=
    native_rescaled_mean_chart updated (s:ℝ) s.property.ne'
      (by rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]) rfl
  refine ⟨physicalChart,inD,subD,sameSupport,sameStress,sameMetric,sameForcing,sameFrame,sameRow,?_⟩
  intro x hx
  change (‖updated.row x-old.row x‖<η ∧ ‖fderiv ℝ updated.row x-fderiv ℝ old.row x‖<η) ∧ _
  have «near» := oldEq.eventuallyEq_of_mem (old.openDomain.mem_nhds (sample hx))
  have reg := ((old.rowSmooth.contDiffAt (old.openDomain.mem_nhds (sample hx))).differentiableAt (by simp)).congr_of_eventuallyEq «near».symm
  have paid := rowAt i old.domain old.openDomain old.inside frame strength (fun t ↦ (colsReg t).of_le (by simp)) colsNormal x (observed hx) (sample hx) (fun t ↦ colBound t x hx) reg
  rw [sameRow,«near».eq_of_nhds,«near».fderiv_eq]
  exact paid


/-- The applied terminal waveform and the original low-class book select
one radius before all smoothing orders. The resulting mean chart belongs
to the actual comparison map at physical amplitude s*μ. Its metric,
forcing and compact support are retained from the original chart. -/
theorem exists_performed_comparison_normal_mean_chart
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (L a rBase R κ η : ℝ)
    (ha : 0<a) (hr : 0<rBase) (hr1 : rBase≤1) (book : UniformPhysicalComparisonLowJets g A (1/2) L a rBase)
    (oneR : 1≤R) (hk : 0<κ) (hη : 0<η) :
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
    shapeTol≤κ/2 → (∀ y∈app.window.observations, ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel app.window app.frame y)‖) →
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
  obtain ⟨r,hr',rle,atOrder⟩ := native_performed_comparison_mean_chart_at_column_bounds
    (q:=q) g A j L a rBase R κ η ha hr hr1 book oneR hk hη
  refine ⟨r,hr',rle.1,?_⟩
  intro m N
  obtain ⟨Hu,hHu,applyAt⟩ := atOrder m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs F i z debit sl T data mat hist sh C amp fee err prev app μ Fstar e F₀ E₀ Vr ops one bound
  have points (k : Fin q) (y) (hy : y ∈ app.window.observations) :
      ‖terminalCarrierColumn app.window app.frame k y‖≤R ∧
      ‖fderiv ℝ (terminalCarrierColumn app.window app.frame k) y‖≤R := by
    have jb := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
      app.shape.valid.openDomain app.shape.valid.observed ops.reader k
    constructor
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_zero] using jb.2.2 0 (Nat.zero_le _) y hy
    · apply le_trans _ bound
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one] using jb.2.2 1 one y hy
  exact applyAt (J:=J) (steps:=steps) (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (W:=W) c s hs F i z debit sl T data mat hist sh C amp fee err prev app points
    ops.frameReg ops.strengthReg


end AppliedMeanChart

#print axioms native_rescaled_mean_chart
#print axioms native_transported_mean_domain
#print axioms native_performed_comparison_mean_chart_at_column_bounds
#print axioms exists_performed_comparison_normal_mean_chart

end CriticalEmbedding.Installation.TerminalSampledShape
