import CriticalEmbedding.Convergence.NativeHarmonicOwnerRows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# Transfer the actual sampled strain to the registered entry

Keep all three charts distinct. The real and imaginary rows computed
at the packet owner agree with the rows read from the lattice chart.
The derivative of the transition through the owner is the derivative
of the direct transition on the overlap. Off the actual supports both
the metric variation and the entry vanish on one open neighborhood.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ L M Cut S : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite κ L n M
local notation "Weight" => MixedPhysicalWeight κ n M

private theorem sampled_transition_chain (grid e ob : OpenPartialHomeomorph M X)
    (hg : grid ∈ maximalAtlas IM ∞ M) (he : e ∈ maximalAtlas IM ∞ M)
    (hb : ob ∈ maximalAtlas IM ∞ M) (z : X) (target : z ∈ ob.target)
    (middle : ob.symm z ∈ e.source) (last : ob.symm z ∈ grid.source) :
    let R := (e : M → X) ∘ (ob.symm : X → M)
    let P := (grid : M → X) ∘ (e.symm : X → M)
    let Q := (grid : M → X) ∘ (ob.symm : X → M)
    ∀ u : X, fderiv ℝ P (R z) (fderiv ℝ R z u) = fderiv ℝ Q z u := by
  intro R P Q
  let U := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  let V := e.target ∩ (e.symm : X → M) ⁻¹' grid.source
  have op : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
  have vp : IsOpen V := e.isOpen_inter_preimage_symm grid.open_source
  have here : z ∈ U := ⟨target,middle⟩
  have there : R z ∈ V := ⟨e.map_source middle,by
    change e.symm (e (ob.symm z)) ∈ grid.source
    rwa [e.left_inv middle]⟩
  have dr : DifferentiableAt ℝ R z :=
    ((maximalTransition_contDiffOn he hb).contDiffAt (op.mem_nhds here)).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ P (R z) :=
    ((maximalTransition_contDiffOn hg he).contDiffAt (vp.mem_nhds there)).differentiableAt (by simp)
  have same : P ∘ R =ᶠ[𝓝 z] Q := by
    filter_upwards [op.mem_nhds here] with y hy
    change grid (e.symm (e (ob.symm y))) = grid (ob.symm y)
    rw [e.left_inv hy.2]
  intro u
  rw [← same.fderiv_eq,fderiv_comp z dp dr] <;> rfl

private theorem sampled_entry_chain {site : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum site U V Z i Cut) (a : Fin G.count)
    (owner b : L) (z : X) (hz : z ∈ (site.chart b).target)
    (hit : (site.chart b).symm z ∈ (site.chart owner).source) (u v : X) :
    let e := site.chart owner
    let obs := site.chart b
    let R := (e : M → X) ∘ (obs.symm : X → M)
    G.entry a b z u v = G.entry a owner (R z) (fderiv ℝ R z u) (fderiv ℝ R z v) := by
  intro e obs R
  let cell := mixedGridCell G.labels a
  let origin := G.origin cell
  let grid := site.chart origin
  let x := obs.symm z
  have back : (site.chart owner).symm (R z) = x := e.left_inv hit
  by_cases zero : G.partition cell x = 0
  · have originZero : G.partition (mixedGridCell G.labels a) ((site.chart b).symm z) = 0 := zero
    have ownerZero : G.partition (mixedGridCell G.labels a) ((site.chart owner).symm (R z)) = 0 := by
      rw [back]
      exact zero
    simp only [RegisteredGridSpectrum.entry,originZero,ownerZero,zero_mul]
  have chart (s : L) : site.chart s ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart s) (site.center s) site.scale
  have last : x ∈ grid.source := (G.carries cell x zero).1
  have chain := sampled_transition_chain grid e obs (chart origin) (chart owner) (chart b)
    z hz hit last
  let P := (grid : M → X) ∘ (e.symm : X → M)
  let Q := (grid : M → X) ∘ (obs.symm : X → M)
  have tangent (w : X) : fderiv ℝ P (R z) (fderiv ℝ R z w) = fderiv ℝ Q z w := chain w
  let label := mixedGridLabel G.labels a
  let value (y : M) (s t : X) := G.partition cell y *
    (materialIntegerPhase label (site.phase origin) (site.wavelength origin) (grid y) *
      foldedIntegerSource (site.forcing U V Z i origin s t (grid y)) label).re
  change value x (fderiv ℝ Q z u) (fderiv ℝ Q z v) =
    value ((site.chart owner).symm (R z))
      (fderiv ℝ P (R z) (fderiv ℝ R z u)) (fderiv ℝ P (R z) (fderiv ℝ R z v))
  rw [back,tangent u,tangent v]

private theorem real_symmetric_entry (p f g : ℂ) (r : ℝ) :
    (p*((r:ℂ)*(f+g)/2)).re = (r*(p*f).re+r*(p*g).re)/2 := by
  have split : p*((r:ℂ)*(f+g)/2) = ((r/2:ℝ):ℂ)*(p*f+p*g) := by push_cast; ring
  rw [split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
  ring

variable [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]

/-- Read the two ordered entries at the packet owner. The original
lattice index, source mask and clock stay attached to this same label. -/
theorem native_sampled_owner_entry
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (W : Weight) (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (a : Fin G.count) (owner : L) (origins : L → X) (mesh : Pos) (index : Fin n → ℤ) :
    let live := site.withMaterialPhases phase wave
    let cell := mixedGridCell G.labels a
    let label := mixedGridLabel G.labels a
    let mask := physicalGridMask site.atlas site.center site.scale origins mesh (G.origin cell) index
    let e := site.chart owner
    let k := W.carriers (live.phase owner) (live.wavelength owner)
    let rows := quarticFoldedSourceRows j k k k e e label 0 (nativeHarmonicOwnerMask site owner mask)
    let carrier := materialIntegerPhase label (live.phase owner) (live.wavelength owner)
    (G.partition cell : M → ℝ) = mask → tsupport mask ⊆ site.window owner →
    ∀ z ∈ e.target, ∀ u v : X,
      (carrier z * integerReturnPrincipal j rows u v z).re =
        (G.entry a owner z u v + G.entry a owner z v u)/2 := by
  intro live cell label mask e k rows carrier same paid z hz u v
  let base := G.origin cell
  let grid := site.chart base
  let x := e.symm z
  let source := nativeHarmonicOwnerMask site owner mask
  let kb := W.carriers (live.phase base) (live.wavelength base)
  let J := fderiv ℝ ((grid : M → X) ∘ (e.symm : X → M)) z
  let p := materialIntegerPhase label (live.phase base) (live.wavelength base) (grid x)
  let f := fun s t => foldedIntegerSource (live.forcing W W W 0 base (J s) (J t) (grid x)) label
  have equal : quarticFoldedSourceRows j kb kb kb e grid label 0 source = rows :=
    native_harmonic_owner_rows j site phase wave W W W 0 base owner origins mesh index paid label
  have principal : integerReturnPrincipal j rows u v z =
      (mask x : ℂ) * (f u v + f v u)/2 := by
    rw [← equal]
    have shape : source z = mask x := Set.indicator_of_mem hz _
    have h : integerReturnPrincipal j (quarticFoldedSourceRows j kb kb kb e grid label 0 source)
        u v z = (source z : ℂ) * (f u v + f v u)/2 :=
      quarticFoldedSourceRows_principal j kb kb kb e grid label 0 source z u v
    rw [shape] at h
    exact h
  have entry (s t : X) : G.entry a owner z s t = mask x*(p*f s t).re := by
    change G.partition cell x*(p*f s t).re = _
    rw [congrFun same x]
  rw [entry,entry,principal]
  by_cases zero : mask x = 0
  · simp only [zero,Complex.ofReal_zero,zero_mul,zero_div,mul_zero,Complex.zero_re,add_zero]
  have active : G.partition cell x ≠ 0 := by rwa [congrFun same x]
  have last : x ∈ grid.source := (G.carries cell x active).1
  have clock : carrier z = p := by
    change (∏ l ∈ label.support, Complex.exp (Complex.I*((phase l x/wave l : ℝ):ℂ))^(label l)) =
      ∏ l ∈ label.support, Complex.exp (Complex.I*((phase l (grid.symm (grid x))/wave l : ℝ):ℂ))^(label l)
    rw [grid.left_inv last]
  rw [clock]
  exact real_symmetric_entry p (f u v) (f v u) (mask x)

#print axioms native_sampled_owner_entry

private theorem measured_at_owner
    {site : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum site U V Z i Cut) (a : Fin G.count)
    (owner b : L) (f : M → Y) (regular : ContMDiff IM IY ∞ f)
    (z : X) (hz : z ∈ (site.chart b).target)
    (hit : (site.chart b).symm z ∈ (site.chart owner).source) (u v : X) :
    let e := site.chart owner
    let ob := site.chart b
    let R := (e : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ R z
    deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) z) 0 / site.σ -
      (G.entry a b z u v + G.entry a b z v u)/2 =
      quarticPacketComponent e (J u) (J v) (linearStrain (I:=IM) site.σ site.reference f) (R z) -
      (G.entry a owner (R z) (J u) (J v) + G.entry a owner (R z) (J v) (J u))/2 := by
  intro e ob R J
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  have hb := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have path : deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) z) 0 / site.σ =
      quarticPacketComponent ob u v (linearStrain (I:=IM) site.σ site.reference f) z := by
    change _ = site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference f (ob.symm z)
      (inverseChartTangent ob z u) (inverseChartTangent ob z v)
    rw [← deriv_actual_metric_path site.reference f site.smooth regular,div_eq_mul_inv,mul_comm]
    <;> rfl
  rw [path,quarticPacketComponent_chart_transition e ob he hb _ z u v hz hit,
    sampled_entry_chain G a owner b z hz hit u v,sampled_entry_chain G a owner b z hz hit v u]

private theorem measured_off_cell
    {site : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum site U V Z i Cut) (a : Fin G.count)
    (b : L) (z : X) (hz : z ∈ (site.chart b).target) (f : M → Y)
    (off : (site.chart b).symm z ∉ tsupport f ∪ tsupport (G.partition (mixedGridCell G.labels a)))
    (k : ℕ) (u v : X) (price : ℝ) (nn : 0 ≤ price) :
    Nonempty (QuarticComponentJet (fun y => deriv (fun t : ℝ =>
      quarticPacketComponent (site.chart b) u v
        (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) y) 0 / site.σ -
        (G.entry a b y u v + G.entry a b y v u)/2) z k site.δ price) := by
  let ob := site.chart b
  let sampledSupportUnion := tsupport f ∪ tsupport (G.partition (mixedGridCell G.labels a))
  let O := ob.target ∩ (ob.symm : X → M) ⁻¹' sampledSupportUnionᶜ
  have closed : IsClosed sampledSupportUnion := (isClosed_tsupport _).union (isClosed_tsupport _)
  have op : IsOpen O := ob.isOpen_inter_preimage_symm closed.isOpen_compl
  have mem : z ∈ O := ⟨hz,off⟩
  have same : EqOn (fun y => deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) y) 0 / site.σ -
      (G.entry a b y u v + G.entry a b y v u)/2) 0 O := by
    intro y hy
    have zero : deriv (fun t : ℝ => quarticPacketComponent ob u v
        (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) y) 0 = 0 :=
      quarticMetricPath_off_support site.reference f (ob.symm y) (fun h => hy.2 (Or.inl h))
        (inverseChartTangent ob y u) (inverseChartTangent ob y v)
    have absent : G.partition (mixedGridCell G.labels a) ((site.chart b).symm y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy.2 (Or.inr h))
    simp only [zero,zero_div,RegisteredGridSpectrum.entry,absent,zero_mul,add_zero,sub_zero,
      Pi.zero_apply]
  have reg : ContDiffWithinAt ℝ k (0 : X → ℝ) O z := contDiffWithinAt_const
  refine ⟨⟨O,op,mem,reg.congr_of_mem (fun _ h => same h) mem,?_⟩⟩
  rw [same.iteratedFDerivWithin (𝕜:=ℝ) k mem,iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact nn

private theorem measured_on_cell
    {site : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum site U V Z i Cut) (a : Fin G.count)
    (owner b : L) (f : M → Y) (reg : ContMDiff IM IY ∞ f)
    {O : Set X} (op : IsOpen O) (z : X) (hz : z ∈ (site.chart b).target)
    (hit : (site.chart b).symm z ∈ (site.chart owner).source)
    (sample : site.chart owner ((site.chart b).symm z) ∈ O)
    (err : X → ChartForm X) (smooth : ContDiffOn ℝ ∞ err O)
    (measured : ∀ y ∈ O, ∀ s t : X, quarticPacketComponent (site.chart owner) s t
      (linearStrain (I:=IM) site.σ site.reference f) y -
      (G.entry a owner y s t + G.entry a owner y t s)/2 = err y s t)
    (k : ℕ) (T charge : ℝ) (ht : 0 ≤ T) (nc : 0 ≤ charge)
    (tr : ∀ p, 1 ≤ p → p ≤ k+1 →
      ‖iteratedFDeriv ℝ p (((site.chart owner) : M → X) ∘ (site.chart b).symm) z‖ ≤ T^p)
    {d : Pos} (width : (d:ℝ) = site.δ)
    (jets : ∀ q ≤ k, ∀ s t : X, ForcingJet q d O O
      (fun y => err y s t) (charge*‖s‖*‖t‖))
    (u v : X) (price : ℝ) (budget : packetTransportPrice T k*charge ≤ price) :
    Nonempty (QuarticComponentJet (fun y => deriv (fun t : ℝ =>
      quarticPacketComponent (site.chart b) u v
        (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) y) 0 / site.σ -
        (G.entry a b y u v + G.entry a b y v u)/2) z k site.δ (price*(‖u‖*‖v‖))) := by
  let e := site.chart owner
  let ob := site.chart b
  let R := (e : M → X) ∘ (ob.symm : X → M)
  let overlap := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  let localSet := overlap ∩ R ⁻¹' O
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  have hb := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have opened : IsOpen overlap := ob.isOpen_inter_preimage_symm e.open_source
  have chart : ContDiffOn ℝ ∞ R overlap := maximalTransition_contDiffOn he hb
  have openLocal : IsOpen localSet := chart.continuousOn.isOpen_inter_preimage opened op
  have here : z ∈ localSet := ⟨⟨hz,hit⟩,sample⟩
  have sub : localSet ⊆ overlap := inter_subset_left
  have maps : MapsTo R localSet O := fun _ hy => hy.2
  let pull := fun y => (err (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y)
  have hpull := chartForm_pullback_contDiffOn (smooth.comp (chart.mono sub) maps)
    (((contDiffOn_infty_iff_fderiv_of_isOpen opened).mp chart).2.mono sub)
  have eq : EqOn (fun y => deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) y) 0 / site.σ -
      (G.entry a b y u v + G.entry a b y v u)/2) (fun y => pull y u v) localSet := by
    intro y hy
    exact (measured_at_owner G a owner b f reg y hy.1.1 hy.1.2 u v).trans
      (measured _ (maps hy) _ _)
  refine ⟨⟨localSet,openLocal,here,?_,?_⟩⟩
  · exact ((((hpull.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr eq).of_le
      (by simp)) z here
  rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k here,iteratedFDerivWithin_of_isOpen k openLocal here]
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have ds : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have source (q : ℕ) (hq : q ≤ k) (s t : X) :
      site.δ^q * ‖iteratedFDeriv ℝ q (fun y => err y s t) (R z)‖ ≤ charge*‖s‖*‖t‖ := by
    rw [← width]
    exact (jets q hq s t).budget.2.2 q le_rfl (R z) sample
  exact (packetTransport_chart_jet op openLocal R (chart.mono sub) maps err smooth z here
    k site.δ T charge dp ds ht nc tr source u v).trans
      (mul_le_mul_of_nonneg_right budget (mul_nonneg (norm_nonneg u) (norm_nonneg v)))

/-- The price of the two changing tangent vectors is set before the
amplitude and the cell. Use the mask of the original lattice, even
when the selected physical fields are represented in a different chart.
At grade m the transition needs order m+1, while the solved residual
is available to order m+3. -/
theorem native_sampled_strain
    (atlas : BufferedScalarAtlas L n M)
    (window : L → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (atlas.chart i).source) (m : ℕ) :
    ∃ rate : ℝ≥0, ∀ (site : Site), site.atlas = atlas → site.window = window →
    ∀ {Cells : Type*} [Fintype Cells] (j : S ≃ₗ[ℝ] SymmetricSquare X)
      (phase : κ → M → ℝ) (wave : κ → ℝ) (W : Weight)
      (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cells)
      (a : Fin G.count) (owner : L) (origins : L → X) (mesh : Pos) (index : Fin n → ℤ),
    let live := site.withMaterialPhases phase wave
    let cell := mixedGridCell G.labels a
    let label := mixedGridLabel G.labels a
    let base := G.origin cell
    let mask := physicalGridMask site.atlas site.center site.scale origins mesh base index
    let region := (site.chart base).symm ''
      ball (nativeGridCenter (origins base) mesh index) (materialGridRadius n mesh)
    let e := site.chart owner
    let k := W.carriers (live.phase owner) (live.wavelength owner)
    let rows := quarticFoldedSourceRows j k k k e e label 0 (nativeHarmonicOwnerMask site owner mask)
    let carrier := materialIntegerPhase label (live.phase owner) (live.wavelength owner)
    (G.partition cell : M → ℝ) = mask → region ⊆ e.source →
    ∀ (O : Set X), IsOpen O → O ⊆ e.target → e '' region ⊆ O → e.symm '' O ⊆ site.window owner →
    ∀ (f : M → Y), ContMDiff IM IY ∞ f → tsupport f ⊆ e.symm '' O →
    ∀ (d : Pos), (d:ℝ) = site.δ →
    ∀ (charge : ℝ) (err : X → ChartForm X), 0 ≤ charge → ContDiffOn ℝ ∞ err O →
    (∀ z ∈ O, ∀ u v : X, quarticPacketComponent e u v
      (linearStrain (I:=IM) site.σ site.reference f) z -
      (carrier z*integerReturnPrincipal j rows u v z).re = err z u v) →
    (∀ k ≤ m+3, ∀ u v : X, ForcingJet k d O O (fun z => err z u v) (charge*‖u‖*‖v‖)) →
    ∀ (b : L) (z : X), z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y => deriv (fun t : ℝ =>
        quarticPacketComponent (site.chart b) u v
          (inducedMetric (I:=IM) (fun x => site.reference x + t • f x)) y) 0 / site.σ -
          (G.entry a b y u v + G.entry a b y v u)/2)
        z k site.δ (((rate:ℝ)*charge)*(‖u‖*‖v‖))) := by
  obtain ⟨T,hT,tr⟩ := atlas.exists_packet_transition_price window closed inside m
  let rate := ∑ k ∈ Finset.range (m+1), (packetTransportPrice T k).toNNReal
  refine ⟨rate,?_⟩
  intro site same win Cells finite j phase wave W G a owner origins mesh index live cell label base mask region
    e tab rows carrier partition valid O op domain inO buffer f regular carried d width
    charge err nn smooth actual jets b z hz k hk u v
  rw [← win,← same] at tr
  have grid : tsupport mask ⊆ region := by
    rw [← physicalGridSourceBody_inverse_image site origins mesh base index]
    exact image_mono (physicalGridSourceBody_ball site origins mesh base index)
  have contained : tsupport mask ⊆ e.symm '' O := by
    intro x hx
    exact ⟨e x,inO (mem_image_of_mem e (grid hx)),e.left_inv (valid (grid hx))⟩
  have lifted : tsupport (G.partition cell) ⊆ e.symm '' O := by
    rw [partition]
    exact contained
  have target : z ∈ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  by_cases active : (site.chart b).symm z ∈ tsupport f ∪ tsupport (G.partition cell)
  · have placed := (Set.union_subset carried lifted) active
    have member := buffer placed
    have source : (site.chart b).symm z ∈ e.source := site.inside owner member
    have sample : e ((site.chart b).symm z) ∈ O := by
      obtain ⟨w,hw,eq⟩ := placed
      rw [← eq,e.right_inv (domain hw)]
      exact hw
    have physical := native_sampled_owner_entry j site phase wave W G a owner origins mesh index
      partition (contained.trans buffer)
    have measured (y : X) (hy : y ∈ O) (s t : X) :
        quarticPacketComponent e s t (linearStrain (I:=IM) site.σ site.reference f) y -
          (G.entry a owner y s t + G.entry a owner y t s)/2 = err y s t := by
      rw [← physical y (domain hy) s t]
      exact actual y hy s t
    have step : packetTransportPrice T k ≤ (rate:ℝ) := by
      apply (Real.le_coe_toNNReal _).trans
      exact NNReal.coe_le_coe.mpr (Finset.single_le_sum
        (f:=fun i => (packetTransportPrice T i).toNNReal) (fun _ _ => bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    exact measured_on_cell G a owner b f regular op z target source sample err smooth measured
      k T charge (zero_le_one.trans hT) nn
      (fun p hp limit => tr site.center site.scale site.smallScale owner b z hz member p hp
        (limit.trans (Nat.succ_le_succ hk))) width
      (fun q hq => jets q ((hq.trans hk).trans (Nat.le_add_right _ _))) u v _
      (mul_le_mul_of_nonneg_right step nn)
  · exact measured_off_cell G a b z target f active k u v _
      (mul_nonneg (mul_nonneg rate.property nn) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))

#print axioms native_sampled_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
