import CriticalEmbedding.Feedback.FreshSurdRoom

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing Endpoint.PrimaryGaussianTransport CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise
open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

section Anchor
variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))


local notation "JPair" => ((Fibre →L[ℝ] JOut) × StrongDual ℝ Model)
local notation "Back" => (JOut →L[ℝ] Fibre)

/-- Frequency at the very same native angular address. -/
def freshCellFrequency (w : JRaw) (u : NativeMarkSource r cell.d) : StrongDual ℝ Model :=
  src.chart (1,cell.angle (w,cell.sectionPoint w + u))


private theorem fresh_anchor_buffer {U : Type*} [MetricSpace U] [ProperSpace U]
    {B V : Set U} (cb : IsCompact B) (inside : V ⊆ B) {cap : ℝ} (cp : 0 < cap) :
    ∃ W : Set U, IsCompact W ∧ (∀ w ∈ W, ∃ v ∈ V, dist w v ≤ cap) ∧
      (∀ v ∈ V, ∀ w, dist w v ≤ cap/2 → w ∈ W) := by
  refine ⟨cthickening (cap/2) V,
    isCompact_of_isClosed_isBounded isClosed_cthickening (cb.isBounded.subset inside).cthickening,?_,?_⟩
  · intro w hw
    have hl : w ∈ thickening cap V :=
      cthickening_subset_thickening' cp (half_lt_self cp) V hw
    obtain ⟨v,hv,h⟩ := mem_thickening_iff.mp hl
    exact ⟨v,hv,h.le⟩
  · intro v hv w hw
    exact mem_cthickening_of_dist_le w v (cap/2) V hv hw

private theorem fresh_anchor_close {U T : Type*} [MetricSpace U] [MetricSpace T]
    {Y : Type*} [NormedAddCommGroup Y] {cap : ℝ} (cp : 0 < cap)
    {W : Set U} {L : Set T} (cw : IsCompact W) (cl : IsCompact L)
    (f : U × (ℝ × T) → Y) (cf : ContinuousOn f (W ×ˢ (Icc (0:ℝ) cap ×ˢ L)))
    {ε : ℝ} (hp : 0 < ε) :
    ∃ r₁ > (0:ℝ), r₁ ≤ cap/2 ∧ ∀ v, ∀ a ∈ W, ∀ b ∈ W,
      dist a v ≤ r₁ → dist b v ≤ r₁ → ∀ u ∈ Icc (0:ℝ) r₁,∀ θ ∈ L,
        ‖f (b,u,θ)-f (a,0,θ)‖ < ε := by
  let tube := W ×ˢ (Icc (0:ℝ) cap ×ˢ L)
  have ct : IsCompact tube := cw.prod (isCompact_Icc.prod cl)
  obtain ⟨δ,dp,close⟩ := Metric.uniformContinuousOn_iff.mp (ct.uniformContinuousOn_of_continuous cf) ε hp
  let r₁ := min (cap/2) (δ/3)
  have rp : 0 < r₁ := lt_min (half_pos cp) (by linarith)
  have small : r₁ ≤ cap/2 := min_le_left _ _
  have few : r₁ ≤ δ/3 := min_le_right _ _
  refine ⟨r₁,rp,small,?_⟩
  intro v a in₁ b in₂ h₁ h₂ u hu θ hθ
  have inc : (b,u,θ) ∈ tube :=
    ⟨in₂,⟨hu.1,hu.2.trans (small.trans (half_le_self cp.le))⟩, hθ⟩
  have ref : (a,0,θ) ∈ tube := ⟨in₁,⟨le_rfl,cp.le⟩,hθ⟩
  have closeEnough : dist (b,u,θ) (a,0,θ) < δ := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hu.1]
    refine max_lt ((dist_triangle_right b a v).trans_lt ?_) (max_lt ?_ dp)
    · linarith only [h₁,h₂,few,dp]
    · linarith only [hu.2,few,dp]
  simpa only [dist_eq_norm] using close _ inc _ ref closeEnough

private theorem fresh_anchor_rank (dim : finrank ℝ Fibre = h + n)
    (C : Fibre →L[ℝ] JOut) (R : Back)
    (eq : C.comp R = ContinuousLinearMap.id ℝ JOut) : finrank ℝ C.ker = n := by
  have onto : Function.Surjective C.toLinearMap := fun z =>
    ⟨R z,congrArg (fun f : JOut →L[ℝ] JOut => f z) eq⟩
  have rank := C.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_euclideanSpace_fin,dim] at rank
  exact Nat.add_left_cancel rank

/-- Compactness is not inferred from a rank equation.  The closed
condition is a bounded right inverse, paid at the physical source;
pencil corank two is then read from the original chart at each point. -/
theorem fresh_surd_anchor
    (L₀ : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (B V : Set JRaw) (cb : IsCompact B)
    (inside : V ⊆ B) {cap : ℝ} (cp : 0 < cap) (scale : cap ≤ cell.scale)
    (cl : IsCompact L₀) (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (paid : ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap →
      cell.works tensor metric basis src μ L₀ w)
    (dim : finrank ℝ Fibre = h + n) (M : ℝ) :
    let ξ := freshCellFrequency tensor metric basis src cell
    ∃ I : Set JPair, IsCompact I ∧
      (∀ p ∈ I, finrank ℝ p.1.ker=n ∧ finrank ℝ (mixedStressPencil tensor p.1 p.2).ker=2) ∧
      ∀ ε > (0:ℝ), ∃ r₁ > (0:ℝ), r₁ ≤ cap/2 ∧
      ∀ v ∈ V, ∀ w₁ w₂ : JRaw, dist w₁ v ≤ r₁ → dist w₂ v ≤ r₁ →
      ∀ R : Back, ‖R‖ ≤ M → w₁.2.1.comp R = ContinuousLinearMap.id ℝ JOut →
        (w₁.2.1, ξ w₁ 0) ∈ I ∧
        ∀ u ∈ Icc (0:ℝ) r₁, ∀ θ ∈ L₀, ‖ξ w₂ (u • θ) - ξ w₁ 0‖ < ε := by
  intro ξ
  letI : ProperSpace JRaw := FiniteDimensional.proper ℝ JRaw
  letI : ProperSpace Back := FiniteDimensional.proper ℝ Back
  obtain ⟨W,cw,witness,core⟩ := fresh_anchor_buffer cb inside cp
  have good : ∀ w ∈ W, cell.works tensor metric basis src μ L₀ w := by
    intro w hw
    obtain ⟨v,hv,h⟩ := witness w hw
    exact paid v hv w h
  let eval₀ : JRaw × Back → (JOut →L[ℝ] JOut) := fun p => p.1.2.1.comp p.2
  have ce : Continuous eval₀ :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).clm_comp continuous_snd
  let S₁ := (W ×ˢ closedBall (0:Back) M) ∩
    {p | eval₀ p=ContinuousLinearMap.id ℝ JOut}
  have cs : IsCompact S₁ :=
    (cw.prod (isCompact_closedBall _ _)).inter_right (isClosed_eq ce continuous_const)
  let pair := fun q : JRaw × Back => (q.1.2.1,ξ q.1 0)
  have atPoint (w : JRaw) (hw : w ∈ W) : ContinuousAt (fun v => ξ v 0) w := by
    have gr := good w hw
    let point₀ := fun q:JRaw => (q,cell.sectionPoint q + 0)
    have point : ContinuousAt point₀ w :=
      continuousAt_id.prodMk (gr.2.1.continuousAt.add continuousAt_const)
    have hit : point₀ w ∈ cell.guard := by simpa only [point₀,add_zero] using gr.1
    have angle := (rg.2.2.2.continuousOn.continuousAt (og.mem_nhds hit)).comp point
    exact src.chart.continuous.continuousAt.comp (continuousAt_const.prodMk angle)
  have cpairs : ContinuousOn pair S₁ := by
    intro p hp
    exact ((continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt.prodMk
      ((atPoint p.1 hp.1.1).comp continuousAt_fst)).continuousWithinAt
  refine ⟨pair '' S₁,cs.image_of_continuousOn cpairs,?_,?_⟩
  · rintro _ ⟨⟨w,R⟩,hpair,rfl⟩
    have rank := (good w hpair.1.1).2.2.2.1
    refine ⟨fresh_anchor_rank dim w.2.1 R hpair.2,?_⟩
    change finrank ℝ (mixedStressPencil tensor w.2.1 (ξ w 0)).ker=2
    have zero : ξ w 0 = src.chart (1,cell.angle (w,cell.sectionPoint w)) := by
      change src.chart (1,cell.angle (w,cell.sectionPoint w + 0)) = _
      rw [add_zero]
    rw [zero]
    exact rank

  let tube := W ×ˢ (Icc (0:ℝ) cap ×ˢ L₀)
  let f : JRaw × (ℝ × NativeMarkSource r cell.d) → StrongDual ℝ Model :=
    fun p => ξ p.1 (p.2.1 • p.2.2)
  have cf : ContinuousOn f tube := by
    intro p hp
    have hw : p.1 ∈ W := hp.1
    have hu : p.2.1 ∈ Icc (0:ℝ) cap := hp.2.1
    have hθ : p.2.2 ∈ L₀ := hp.2.2
    have gr := good p.1 hw
    let addr := fun q : JRaw × (ℝ × NativeMarkSource r cell.d) =>
      (q.1,cell.sectionPoint q.1 + q.2.1 • q.2.2)
    have point : ContinuousAt addr p :=
      continuousAt_fst.prodMk ((gr.2.1.continuousAt.comp continuousAt_fst).add
        ((continuousAt_fst.comp continuousAt_snd).smul (continuousAt_snd.comp continuousAt_snd)))
    have hit : addr p ∈ cell.guard := by
      by_cases hz : p.2.1 = 0
      · simpa only [addr,hz,zero_smul,add_zero] using gr.1
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := gr
      exact (fiber p.2.1 (lt_of_le_of_ne hu.1 (Ne.symm hz)) (hu.2.trans scale)).1 hθ
    have angle := (rg.2.2.2.continuousOn.continuousAt (og.mem_nhds hit)).comp point
    exact (src.chart.continuous.continuousAt.comp (continuousAt_const.prodMk angle)).continuousWithinAt
  intro ε hp
  obtain ⟨r₁,rp,small,close⟩ := fresh_anchor_close cp cw cl f cf hp
  refine ⟨r₁,rp,small,?_⟩
  intro v hv w₁ w₂ h₁ h₂ R rn eq
  have in₁ := core v hv w₁ (h₁.trans small)
  have in₂ := core v hv w₂ (h₂.trans small)
  have out : (w₁,R) ∈ S₁ := by
    refine ⟨⟨in₁,?_⟩,eq⟩
    simpa only [mem_closedBall,dist_zero_right] using rn
  refine ⟨⟨(w₁,R),out,rfl⟩,?_⟩
  intro u hu θ hθ
  simpa only [f,zero_smul] using close v w₁ in₁ w₂ in₂ h₁ h₂ u hu θ hθ

#print axioms fresh_surd_anchor
end Anchor

section RoomAnchor
open CriticalEmbedding.Phase1 Endpoint GlobalEmbedding.Upgrade SignedPencils.P04 NativeStress Stress Continuation
open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch01
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] {Fibre : Type}
  [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
open Module GlobalEmbedding.Upgrade SignedPencils.P04
open scoped Matrix.Norms.Elementwise
local notation "Model" => CriticalEmbedding.E n
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open MeasureTheory Metric SignedPencils.P04
variable {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  {ambient paid : ℕ} {embed : M→CriticalEmbedding.E ambient}
  {B₁ : Set A₁} {material : A₁→M}
  {names₁ : Fin h ≃ Fin paid ⊕ (Unit ⊕ Fin (ambient-n))}
  {room : ReferenceOutputRoom embed B₁ material names₁}
local notation "Out₁" => CriticalEmbedding.E h
local notation "Full₁" => (CriticalEmbedding.E (paid+1) × CriticalEmbedding.E ambient)
local notation "Stem₁" => (A₁ × (Out₁ →L[ℝ] Out₁))
local notation "Raw₁" => (Stem₁ × ((Fibre →L[ℝ] Out₁) × (Model →L[ℝ] Fibre →L[ℝ] Out₁)))


private theorem fresh_anchor_norm_sub {A : Type*} [NormedAddCommGroup A] (x y : A) (r : ℝ)
    (h : dist x y ≤ r) : ‖x-y‖ ≤ r := by rwa [dist_eq_norm] at h


local notation "Pair₁" => ((Fibre →L[ℝ] Out₁) × StrongDual ℝ Model)
local notation "Back₁" => (Out₁ →L[ℝ] Fibre)

/-- One compact set of anchor pencils is fixed before the pivot margin.
Only then is the raw tube reduced. Both raw arguments refer to the same
matched observer and to the unchanged cell chart. -/
theorem ReferenceOutputRoom.SamplingTemplate.fresh_surd_anchor
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) (dim : finrank ℝ Fibre = h + n) (M₀ : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z:Stem₁=>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let ξ := fun k:T.centers =>
      freshCellFrequency tensor metric basis (T.source k.val) (T.cell k)
    ∃ I : Set Pair₁, IsCompact I ∧
      (∀ p ∈ I, finrank ℝ p.1.ker=n ∧ finrank ℝ (mixedStressPencil tensor p.1 p.2).ker=2) ∧
      ∀ ε > (0:ℝ), ∃ r₁ > (0:ℝ), r₁ ≤ r₀/2 ∧
      ∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w₁ w₂ : Raw₁, dist w₁ (nominal z.val) ≤ r₁ → dist w₂ (nominal z.val) ≤ r₁ →
      ∀ R : Back₁, ‖R‖ ≤ M₀ → w₁.2.1.comp R = ContinuousLinearMap.id ℝ Out₁ →
        (w₁.2.1, ξ k w₁ 0) ∈ I ∧
        ∀ u ∈ Icc (0:ℝ) r₁,
        ∀ θ ∈ body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          ‖ξ k w₂ (u • θ) - ξ k w₁ 0‖ < ε := by
  classical
  intro anchors nominal ξ
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u:Stem₁) (hu:u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  let family (k:T.centers) := (fun z:anchors=>nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ I : Set Pair₁, IsCompact I ∧
      (∀ p ∈ I, finrank ℝ p.1.ker=n ∧ finrank ℝ (mixedStressPencil tensor p.1 p.2).ker=2) ∧
      ∀ ε > (0:ℝ), ∃ r₁ > (0:ℝ), r₁ ≤ r₀/2 ∧
      ∀ v ∈ family k, ∀ w₁ w₂ : Raw₁, dist w₁ v ≤ r₁ → dist w₂ v ≤ r₁ →
      ∀ R : Back₁, ‖R‖ ≤ M₀ → w₁.2.1.comp R = ContinuousLinearMap.id ℝ Out₁ →
        (w₁.2.1, ξ k w₁ 0) ∈ I ∧
        ∀ u ∈ Icc (0:ℝ) r₁,
        ∀ θ ∈ body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          ‖ξ k w₂ (u • θ) - ξ k w₁ 0‖ < ε := by
    let x:B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      have ds : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
      have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
            (le_max_left _ _).trans ((le_max_right _ _).trans hw))
      have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
        have hit : dist w.2.2 (outputOrbitJet (room.jet angular) z.val) ≤ r₀ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans hw)
        exact fresh_anchor_norm_sub w.2.2 (outputOrbitJet (room.jet angular) z.val) r₀ hit
      exact (test z hz w.1 ds w.2.1 dc w.2.2 dj
        (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) z : Fibre)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    exact CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.fresh_surd_anchor
      tensor metric basis (T.source k.val) (T.cell k)
      (body x _) (law x _) (nominal '' anchors) (family k) kb incl T.positive scale
      (compact x _) og rg wf dim M₀
  choose I compactI rankI shrink using each
  refine ⟨⋃ k,I k,isCompact_iUnion compactI,?_,?_⟩
  · intro p hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    exact rankI k p hk
  intro ε ep
  choose r rp rb paid₀ using (fun k => shrink k ε ep)
  obtain ⟨q,qp,small⟩ := positive_floor_on_finset r rp Finset.univ
  refine ⟨min q (r₀/2),lt_min qp (half_pos T.positive),min_le_right _ _,?_⟩
  intro k z hz w₁ w₂ hw₁ hw₂ R hr eq
  have sq : min q (r₀/2) ≤ r k := (min_le_left _ _).trans (small k (Finset.mem_univ k))
  obtain ⟨hit,bound⟩ := paid₀ k _ ⟨z,hz,rfl⟩ w₁ w₂ (hw₁.trans sq) (hw₂.trans sq) R hr eq
  exact ⟨mem_iUnion.mpr ⟨k,hit⟩,fun u hu => bound u ⟨hu.1,hu.2.trans sq⟩⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.fresh_surd_anchor
end RoomAnchor
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
