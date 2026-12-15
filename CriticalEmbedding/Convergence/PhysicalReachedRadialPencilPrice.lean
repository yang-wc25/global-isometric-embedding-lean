import CriticalEmbedding.Convergence.PhysicalReachedGramPrice
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! The actual addressed, translated and radially rescaled pencil has one
common section price on a whole preselected material tube. Its cost
precedes every reached chart, knot of the grid, and ordinary solve. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Module Topology MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped Classical ContDiff InnerProductSpace Matrix.Norms.Elementwise
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
variable {h : ℕ} {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
variable {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [CompleteSpace A₁] [FiniteDimensional ℝ A₁]
  {ambient paid : ℕ} {embed : M→CriticalEmbedding.E ambient}
  {B₁ : Set A₁} {material : A₁→M}
  {names₁ : Fin h ≃ Fin paid ⊕ (Unit ⊕ Fin (ambient-n))}
  {room : ReferenceOutputRoom embed B₁ material names₁}
local notation "Out₁" => CriticalEmbedding.E h
local notation "Full₁" => (CriticalEmbedding.E (paid+1) × CriticalEmbedding.E ambient)
local notation "Stem₁" => (A₁ × (Out₁ →L[ℝ] Out₁))
local notation "Raw₁" => (Stem₁ × ((Fibre →L[ℝ] Out₁) × (Model →L[ℝ] Fibre →L[ℝ] Out₁)))

open CriticalEmbedding.Convergence.ReachedNormal
open scoped ComplexOrder

private theorem complex_columns_continuous_at {Y : Type*} [TopologicalSpace Y]
    (f : Y → Fin 2 → Matrix (Fin n) (Fin 2) ℝ) (p:Y)
    (h : ∀ i, ContinuousAt (fun z ↦ f z i) p) :
    ContinuousAt (fun z ↦ openedRightTable (f z)) p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro l
  have entry (t:Fin 2) : ContinuousAt (fun z ↦ (f z t i l:ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_pi.mp (continuousAt_pi.mp (h t) i) l)
  have same : (fun z ↦ openedRightTable (f z) i l) =
      fun z ↦ (f z 0 i l:ℂ) + (f z 1 i l:ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;>
      simp [openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,
        columnsOfRealImag]
  rw [same]
  exact (entry 0).add ((entry 1).mul continuousAt_const)

private theorem radial_shape_gram
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (basis : Basis (Fin n) ℝ Model)
    (C:Fibre→L[ℝ]Out₁) (dC:Model→L[ℝ]Fibre→L[ℝ]Out₁)
    (ξ:StrongDual ℝ Model) (β:Fin 2→StrongDual ℝ Model) (Q:Fin 2→Fibre)
    (H:Matrix (Fin n) (Fin n) ℂ) (good:NativePhysicalSampleAt tensor metric basis C dC ξ β Q H)
    (a c:ℝ) (ha:0<a) (hc:c≠0) :
    let T:=nativePhysicalPair tensor metric basis C dC ξ β Q
    let T':=nativePhysicalPair tensor metric basis C dC (a • ξ) (fun i ↦ c • β i) (fun i ↦ c⁻¹ • Q i)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight (a • H)) T'.1
    twoColumnGram U = a • phaseRowGram T.1 T.2 := by
  intro T T' U
  have eq : T'=(T.1,a • T.2) :=
    native_pair_radial tensor metric basis C dC ξ β Q a c hc
  have live := (native_sample_radial tensor metric basis C dC ξ β Q H good a c ha hc).1
  have gram : twoColumnGram U = phaseRowGram T'.1 T'.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram _ _ _ live.2.2.1 live.2.2.2.1
      live.2.2.2.2.1.posSemidef
  have sym : (a • H).transpose = a • H := live.2.2.1
  have pair : (a • H)*T.1 = a • T.2 := by
    rw [Matrix.smul_mul,show H*T.1=T.2 from good.2.2.2.1]
  have wt : phaseImaginaryWeight (a • H) = a • phaseImaginaryWeight H := by
    ext i k
    apply Complex.ext <;> simp [phaseImaginaryWeight,Complex.smul_re,Complex.smul_im]
  rw [gram,eq]
  change phaseRowGram T.1 (a • T.2) = _
  rw [phaseRowGram_eq_weighted _ _ _ sym pair,
    phaseRowGram_eq_weighted _ _ _ good.2.2.1 (show H*T.1=T.2 from good.2.2.2.1),wt,
    Matrix.mul_smul,Matrix.smul_mul]

/-- Data seen by the full-kernel row, not merely by the two measured
columns. All norms are taken in fixed ambient spaces. -/
def frozenRawCost (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (C:Fibre→L[ℝ]Out₁) (dC:Model→L[ℝ]Fibre→L[ℝ]Out₁)
    (ξ:StrongDual ℝ Model) (β:Fin 2→StrongDual ℝ Model) (Q:Fin 2→Fibre) : ℝ :=
  ‖ξ‖ + ‖β‖ + ‖Q‖ + ‖metricRowRightInverse metric C‖ + ‖dC‖

private theorem uniform_loss_on_cell
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ v : Fibre, v ≠ 0 → 0<metric v v)
    (k:T.centers) (H:Set Raw₁) (hH:IsCompact H)
    (onto:∀ w∈H,Surjective w.2.1) :
    let c:=T.cell k
    let src:=T.source k.val
    let x : B₁:=⟨k.val.val.1,room.subset k.val.property.1⟩
    let L:=body x c.d
    IsCompact L →
    (∀ w∈H,c.works tensor metric basis src (law x c.d) L w) →
    ∃ C:ℝ,0≤C ∧ ∀ w∈H, ∀ a∈Icc (0:ℝ) r₀, ∀ t∈L, ∀ α∈Icc (1:ℝ) (1+r₀), ∀ b:ℝ,b≠0 →
      let y:=(w,c.sectionPoint w+a • t)
      let u:=src.chart (1,c.angle y)
      let pair:=nativePhysicalPair tensor metric basis w.2.1 w.2.2 (α • u)
        (fun i ↦ b • c.right y i) (fun i ↦ b⁻¹ • c.left y i)
      let U:=sqrtWeightedColumns (phaseImaginaryWeight (α • c.hessian y)) pair.1
      frozenRawCost metric w.2.1 w.2.2 u (c.right y) (c.left y) ≤ C ∧
        ∀ ε>0, ordinaryDoubleLoss U ε ≤ C*(1+ε⁻¹) := by
  intro c src x L hL works
  obtain ⟨_,_,scale,_,og,rg,_⟩ := T.paid k
  let pool := H ×ˢ (Icc (0 : ℝ) r₀ ×ˢ L)
  let tube (p : Raw₁ × (ℝ × NativeMarkSource 96 c.d)) :=
    (p.1, c.sectionPoint p.1 + p.2.1 • p.2.2)
  have compact : IsCompact pool := hH.prod (isCompact_Icc.prod hL)
  have center : ContinuousOn c.sectionPoint H :=
    fun v hv => (works v hv).2.1.continuousAt.continuousWithinAt
  have center' : ContinuousOn (fun p : Raw₁ × (ℝ × NativeMarkSource 96 c.d) =>
      c.sectionPoint p.1) pool :=
    center.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have cont : ContinuousOn tube pool := continuous_fst.continuousOn.prodMk
    (center'.add (((continuous_fst.comp continuous_snd).smul
      (continuous_snd.comp continuous_snd)).continuousOn))
  have guard : MapsTo tube pool c.guard := by
    rintro ⟨v,a,t⟩ ⟨hv,ha,ht⟩
    change (v,c.sectionPoint v + a • t) ∈ c.guard
    change a ∈ Icc (0 : ℝ) r₀ at ha
    rcases eq_or_lt_of_le ha.1 with hzero | hpos
    · subst a
      simpa only [zero_smul, add_zero] using (works v hv).1
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := works v hv
      exact (fiber a hpos (ha.2.trans scale)).1 ht
  have inside : tube '' pool ⊆ c.guard := by
    rintro _ ⟨p,hp,rfl⟩
    exact guard hp
  have row : ∀ p ∈ tube '' pool, Function.Surjective p.1.2.1 := by
    rintro _ ⟨p,hp,rfl⟩
    exact onto p.1 hp.1
  let Y := Raw₁ × NativeMarkSource 96 c.d
  let ξ := fun y:Y ↦ src.chart (1,c.angle y)
  let pair := fun y:Y ↦ nativePhysicalPair tensor metric basis y.1.2.1 y.1.2.2 (ξ y)
    (c.right y) (c.left y)
  let gram := fun y:Y ↦ phaseRowGram (pair y).1 (pair y).2
  have original (y:Y) (hy:y∈tube '' pool) :
      NativePhysicalSampleAt tensor metric basis y.1.2.1 y.1.2.2 (ξ y) (c.right y) (c.left y)
        (c.hessian y) := by
    obtain ⟨p,hp,rfl⟩ := hy
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all,_⟩ := works p.1 hp.1
    exact (all _ (guard hp)).1
  have continGram : ContinuousOn gram (tube '' pool) := by
    intro y hy
    have live:=og.mem_nhds (inside hy)
    have freq : ContDiffAt ℝ ∞ ξ y :=
      src.chart.contDiff.contDiffAt.comp y
        (contDiffAt_const.prodMk (rg.2.2.2.contDiffAt live))
    let tab := fun (p:Y) i ↦ fullShapeJetTable tensor metric basis (p.1.2.1,p.1.2.2)
      (ξ p) (c.right p i) (c.left p)
    have columns (i:Fin 2) : ContDiffAt ℝ ∞ (fun p ↦ (tab p i).1) y ∧
        ContDiffAt ℝ ∞ (fun p ↦ (tab p i).2) y :=
      fullShapeJetTable_smooth tensor metric positive basis (fun p:Y ↦ p.1.2.1)
        (fun p:Y ↦ p.1.2.2) ξ (fun p:Y ↦ c.right p i) c.left y (row y hy)
        ((contDiff_fst.comp contDiff_snd).comp contDiff_fst).contDiffAt
        ((contDiff_snd.comp contDiff_snd).comp contDiff_fst).contDiffAt freq
        ((rg.1 i).contDiffAt live) (fun j ↦ (rg.2.1 j).contDiffAt live)
    have p₁ : ContinuousAt (fun p ↦ (pair p).1) y :=
      complex_columns_continuous_at (fun p i ↦ (tab p i).1) y (fun i ↦ (columns i).1.continuousAt)
    have p₂ : ContinuousAt (fun p ↦ (pair p).2) y :=
      complex_columns_continuous_at (fun p i ↦ (tab p i).2) y (fun i ↦ (columns i).2.continuousAt)
    have contGram : Continuous (fun z:Matrix (Fin n) (Fin 2) ℂ × Matrix (Fin n) (Fin 2) ℂ ↦
        phaseRowGram z.1 z.2) := continuous_const.smul
      ((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).sub
        (continuous_snd.matrix_conjTranspose.matrix_mul continuous_fst))
    exact (contGram.continuousAt.comp (p₁.prodMk p₂)).continuousWithinAt
  let scaled := fun z:ℝ × Y ↦ z.1 • gram z.2
  let all := Icc (1:ℝ) (1+r₀) ×ˢ (tube '' pool)
  have kc : IsCompact (scaled '' all) :=
    (isCompact_Icc.prod (compact.image_of_continuousOn cont)).image_of_continuousOn
      (continuous_fst.continuousOn.smul (continGram.comp continuous_snd.continuousOn fun _ h ↦ h.2))
  have pos : ∀ G∈scaled '' all,G.PosDef := by
    rintro _ ⟨⟨α,y⟩,⟨ha,hy⟩,rfl⟩
    exact (original y hy).2.2.2.2.2.2.1.smul (zero_lt_one.trans_le ha.1)
  obtain ⟨C,hC,paid⟩:=exists_ordinary_gram_price n kc pos
  let cost := fun y:Y ↦ frozenRawCost metric y.1.2.1 y.1.2.2 (ξ y) (c.right y) (c.left y)
  have continuousCost : ContinuousOn cost (tube '' pool) := by
    intro y hy
    have live := og.mem_nhds (inside hy)
    have freq : ContDiffAt ℝ ∞ ξ y :=
      src.chart.contDiff.contDiffAt.comp y
        (contDiffAt_const.prodMk (rg.2.2.2.contDiffAt live))
    have right : ContinuousAt c.right y :=
      continuousAt_pi.mpr (fun i ↦ ((rg.1 i).contDiffAt live).continuousAt)
    have left : ContinuousAt c.left y :=
      continuousAt_pi.mpr (fun i ↦ ((rg.2.1 i).contDiffAt live).continuousAt)
    have rr : ContDiff ℝ ∞ (fun p:Y ↦ p.1.2.1) :=
      (contDiff_fst.comp contDiff_snd).comp contDiff_fst
    have inv := (metricRowRightInverse_smooth metric positive y.1.2.1
      (row y hy)).comp y rr.contDiffAt
    have dr : Continuous (fun p:Y ↦ p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_fst
    exact ((((freq.continuousAt.norm.add right.norm).add left.norm).add inv.continuousAt.norm).add
      dr.continuousAt.norm).continuousWithinAt
  obtain ⟨B,hB⟩ := (compact.image_of_continuousOn cont).exists_bound_of_continuousOn continuousCost
  refine ⟨max B C,hC.trans (le_max_right _ _),?_⟩
  intro w hw a ha t ht α hα b hb y u actual U
  have hy:y∈tube '' pool := ⟨(w,a,t),⟨hw,ha,ht⟩,rfl⟩
  refine ⟨(le_abs_self (cost y)).trans ((hB y hy).trans (le_max_left _ _)),?_⟩
  intro ε hε
  refine (paid U ?_ ε hε).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact ⟨(α,y),⟨hα,hy⟩,(radial_shape_gram tensor metric basis w.2.1 w.2.2 u
    (c.right y) (c.left y) (c.hessian y) (original _ hy) α b (zero_lt_one.trans_le hα.1) hb).symm⟩

/-- Simultaneous section for the whole radial family, at the actual row.
The closure of a window need not lie in the window; take a closed
thickening of its image *inside the union* of the paid raw balls. -/
theorem ReferenceOutputRoom.SamplingTemplate.uniform_radial_pencil_section
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ v : Fibre, v ≠ 0 → 0<metric v v)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) :
    ∃ δ>0, δ≤r₀ ∧ ∃ C:ℝ, 0≤C ∧ ∀ τ, 0<τ → τ≤δ → ∀ k:T.centers,
      ∀ w∈nativeRawCoverBody (outputOrbitShape (room.shape packet)) (outputOrbitJet (room.jet angular))
        (T.window k) τ, ∀ a∈Icc (0:ℝ) r₀,∀ t∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
      ∀ α:ℝ,1≤α →
        let cell:=T.cell k
        let u:=(T.source k.val).chart (1,cell.angle (w,cell.sectionPoint w+a • t))
        ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ Model)
          (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection tensor w.2.1 (α • u)) ≤ α⁻¹ * C ∧
        ∀ _ : α≤1+r₀, ∀ b:ℝ, b≠0 →
          let y := (w,cell.sectionPoint w+a • t)
          let pair := nativePhysicalPair tensor metric basis w.2.1 w.2.2 (α • u)
            (fun i ↦ b • cell.right y i) (fun i ↦ b⁻¹ • cell.left y i)
          let U := sqrtWeightedColumns (phaseImaginaryWeight (α • cell.hessian y)) pair.1
          frozenRawCost metric w.2.1 w.2.2 u (cell.right y) (cell.left y) ≤ C ∧
            ∀ ε>0, ordinaryDoubleLoss U ε ≤ C*(1+ε⁻¹) := by
  classical
  let anchors := room.core ×ˢ orthogonalOutputActions Out₁
  let nominal := fun z : Stem₁ =>
    (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
  have ck : ContinuousOn (room.shape packet) room.core := room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u : Stem₁) (hu : u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k : T.centers) := (fun z:anchors => nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ δ>0, ∃ C:ℝ, 0≤C ∧ ∀ v ∈ family k, ∀ w:Raw₁,dist w v≤δ →
      ∀ a∈Icc (0:ℝ) r₀, ∀ t∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
      ∀ α:ℝ, 1≤α →
        let cell:=T.cell k
        let u:=(T.source k.val).chart (1,cell.angle (w,cell.sectionPoint w+a • t))
        ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ Model)
          (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection tensor w.2.1 (α • u)) ≤ α⁻¹ * C ∧
        ∀ _ : α≤1+r₀, ∀ b:ℝ, b≠0 →
          let y := (w,cell.sectionPoint w+a • t)
          let pair := nativePhysicalPair tensor metric basis w.2.1 w.2.2 (α • u)
            (fun i ↦ b • cell.right y i) (fun i ↦ b⁻¹ • cell.left y i)
          let U := sqrtWeightedColumns (phaseImaginaryWeight (α • cell.hessian y)) pair.1
          frozenRawCost metric w.2.1 w.2.2 u (cell.right y) (cell.left y) ≤ C ∧
            ∀ ε>0, ordinaryDoubleLoss U ε ≤ C*(1+ε⁻¹) := by
    let cell := T.cell k
    let src := T.source k.val
    let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    let L := body x cell.d
    let μ := law x cell.d
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    let O := { w:Raw₁ | Surjective w.2.1 } ∩ ⋃ v:family k, Metric.ball (v:Raw₁) r₀
    have opened : IsOpen O :=
      (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage
        (continuous_fst.comp continuous_snd)).inter (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
    have shell : closure (family k) ⊆ nominal '' anchors := closure_minimal incl kb.isClosed
    have kc : IsCompact (closure (family k)) := kb.of_isClosed_subset isClosed_closure shell
    have covered : closure (family k) ⊆ O := by
      intro v hv
      obtain ⟨q,hq,small⟩ := Metric.mem_closure_iff.mp hv r₀ T.positive
      exact ⟨onto _ (shell hv),mem_iUnion.mpr ⟨⟨q,hq⟩,Metric.mem_ball.mpr small⟩⟩
    obtain ⟨δ,hδ,extend⟩ := kc.exists_cthickening_subset_open opened covered
    let H := Metric.cthickening δ (closure (family k))
    have paid (w:Raw₁) (hw:w∈H) : cell.works tensor metric basis src μ L w := by
      obtain ⟨v,nearW⟩ := mem_iUnion.mp (extend hw).2
      obtain ⟨z,hz,eq⟩ := v.property
      have hw : dist w (nominal z.val)≤r₀ := by rw [eq]; exact (Metric.mem_ball.mp nearW).le
      have dp : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
      have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
            (le_max_left _ _).trans ((le_max_right _ _).trans hw))
      have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.2 (outputOrbitJet (room.jet angular) z.val)≤r₀ from
            (le_max_right _ _).trans ((le_max_right _ _).trans hw))
      exact (test z hz w.1 dp w.2.1 dc w.2.2 dj
        (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) z : Fibre)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    obtain ⟨C,hC,price⟩ := cell.exists_uniform_radial_mixedStressRangeSection_bound_on_tube
      tensor metric basis src (H:=H) kc.cthickening (compact x cell.d) paid rg
        (fun _ hw ↦ (extend hw).1) (ρ:=r₀) ⟨T.positive.le,scale⟩
    obtain ⟨Y,hY,loss⟩ := uniform_loss_on_cell T positive k H kc.cthickening
      (fun _ hw ↦ (extend hw).1) (compact x cell.d) paid
    refine ⟨δ,hδ,max C Y,hC.le.trans (le_max_left _ _),?_⟩
    intro v hv w hw a ha t ht α hα
    have inH : w∈H := Metric.mem_cthickening_of_dist_le _ _ _ _ (subset_closure hv) hw
    refine ⟨(price w inH a ha t ht α hα).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (inv_nonneg.mpr (zero_le_one.trans hα))),?_⟩
    intro small b hb y pair U
    have actual := loss w inH a ha t ht α ⟨hα,small⟩ b hb
    exact ⟨actual.1.trans (le_max_right _ _),fun ε hε ↦ (actual.2 ε hε).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  choose d hd C hC localPrice using each
  obtain ⟨δ,hδ,small⟩ := positive_floor_on_finset d hd Finset.univ
  refine ⟨min r₀ δ,lt_min T.positive hδ,min_le_left _ _,∑ k,C k,
    Finset.sum_nonneg (fun k _ ↦ hC k),?_⟩
  rintro τ _ fit k w ⟨z,hz,ds,dc,dj⟩ a ha t ht α hα
  have hw : dist w (nominal z.val)≤τ := by
    change max (dist w.1 z.val) (max
      (dist w.2.1 (outputOrbitShape (room.shape packet) z.val))
      (dist w.2.2 (outputOrbitJet (room.jet angular) z.val))) ≤ τ
    exact max_le ds (max_le (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
  have price := localPrice k (nominal z.val) ⟨z,hz,rfl⟩ w
    (hw.trans (fit.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k))))) a
    ha t ht α hα
  have pk := Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ k)
  refine ⟨price.1.trans (mul_le_mul_of_nonneg_left pk (inv_nonneg.mpr (zero_le_one.trans hα))),?_⟩
  intro upper b hb y pair U
  have actual := price.2 upper b hb
  exact ⟨actual.1.trans pk, fun ε hε ↦ (actual.2 ε hε).trans
    (mul_le_mul_of_nonneg_right pk (by positivity))⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_radial_pencil_section
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
