import CriticalEmbedding.Feedback.FourthGlobalHalo
import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain

/-! Whole measured correction, with distinct observer scale and room radius.
The chart transition price is chosen from the original windows, before
the grid and the angular function. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open Installation Installation.NativeAccelerationJets Continuation Endpoint Correction.Phase1 CriticalEmbedding.Phase1
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance signedHaloDualXNorm {n : ℕ} : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance signedHaloDualXSpace {n : ℕ} : NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ) := inferInstance
private local instance signedHaloChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance signedHaloChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) := inferInstance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {v : ℝ // 0 < v}
local notation "IM" => 𝓘(ℝ,X)
local notation "Answer" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "B₀" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private def stamp (a l : Fin n) : ℝ →L[ℝ] ChartForm X :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (((B₀).coord a).toContinuousLinearMap.smulRight ((B₀).coord l).toContinuousLinearMap)

def haloSlotCost (n : ℕ) : ℝ := ∑ a : Fin n, ∑ l : Fin n, ‖stamp a l‖

private theorem haloSlotCost_nonneg : 0 ≤ haloSlotCost n :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun l _ ↦ (stamp (n:=n) a l).opNorm_nonneg

/-- Recover the entire derivative tensor from actual diagonal and off-diagonal
entries, paying for the dimension only once, including a zero-dimensional space. -/
theorem halo_slots_to_tensor {J : ℕ} {w : Pos} {U Z : Set X} (openU : IsOpen U)
    (inc : Z ⊆ U) (F : X → ChartForm X) (fee : ℝ)
    (slots : ∀ a l, ForcingJet J w U Z (fun y ↦ F y (B₀ a) (B₀ l)) fee) :
    ForcingJet J w U Z F (haloSlotCost n * fee) := by
  let slot (a l : Fin n) := fun y ↦ F y (B₀ a) (B₀ l)
  have col (a l : Fin n) := ForcingJet.linear openU inc (stamp a l) (slots a l)
  have agg : ForcingJet J w U Z
      (fun y ↦ ∑ a, ∑ l, stamp a l (slot a l y))
      (∑ a, ∑ l, ‖stamp a l‖ * fee) :=
    ForcingJet.sum openU inc Finset.univ
      (fun a y ↦ ∑ l, stamp a l (slot a l y)) (fun a ↦ ∑ l, ‖stamp a l‖ * fee)
      (fun a _ ↦ ForcingJet.sum openU inc Finset.univ
        (fun l y ↦ stamp a l (slot a l y)) (fun l ↦ ‖stamp a l‖ * fee)
        (fun l _ ↦ col a l))
  simp only [← Finset.sum_mul] at agg
  apply agg.congr openU inc
  intro y _
  symm
  change haloForm (fun a l ↦ slot a l y) = F y
  let A := haloForm (fun a l ↦ slot a l y)
  have basis (a l : Fin n) : A (B₀ a) (B₀ l) = F y (B₀ a) (B₀ l) :=
    haloForm_slot (fun a l ↦ slot a l y) a l
  change A = F y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have row (a : Fin n) : A (B₀ a) = F y (B₀ a) := by
    apply ContinuousLinearMap.ext
    intro t
    rw [← (B₀).sum_repr t]
    simp only [map_sum,map_smul,basis]
  rw [← (B₀).sum_repr u]
  simp only [map_sum,map_smul,row]

variable {κ L : Type*} [Fintype L] [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ L n M

/-- The uniform constant contains no late choice of partition, amplitude
or center. It is deliberately independent of the number of rooms. -/
def haloTransportCost (A : BufferedScalarAtlas L n M)
    (body : L → Set M) (closed : ∀ i, IsClosed (body i))
    (inside : ∀ i, body i ⊆ (A.chart i).source) (J : ℕ) : ℝ :=
  forcingTransitionPrice (A.integerPacketTransitionCost body closed inside J) J * haloSlotCost n

theorem haloTransportCost_nonneg (A : BufferedScalarAtlas L n M)
    (body : L → Set M) (closed : ∀ i, IsClosed (body i))
    (inside : ∀ i, body i ⊆ (A.chart i).source) (J : ℕ) :
    0 ≤ haloTransportCost A body closed inside J := by
  have pos : 0 ≤ A.integerPacketTransitionCost body closed inside J :=
    zero_le_one.trans (A.integerPacketTransitionCost_spec body closed inside J).1
  apply mul_nonneg _ haloSlotCost_nonneg
  apply Finset.sum_nonneg
  intro p _
  unfold packetTransportPrice
  positivity

/-- A genuine observer jet of the measured difference. The same physical
point is used on both charts, with the owner's actual support certificate. -/
theorem halo_borrow_observer (site : Site) (J : ℕ) (w : Pos) (small : (w:ℝ) ≤ 1)
    (H : Answer) (i o : L) (x : X) (hx : x ∈ site.obs o)
    (inc : (site.chart o).symm x ∈ site.window i)
    (fee : ℝ)
    (price : ∀ a l, ForcingJet J w (site.chart i).target
      {(site.chart i) ((site.chart o).symm x)}
      (fun z ↦ chartTensorField (site.chart i) H.val z (B₀ a) (B₀ l)) fee) :
    WeightedJetBound J w {x} (chartTensorField (site.chart o) H.val)
      (haloTransportCost site.atlas site.window site.closed site.inside J * fee) := by
  let e := site.chart i
  let d := site.chart o
  let R := (e : M → X) ∘ (d.symm : X → M)
  let O := d.target ∩ d.symm ⁻¹' e.source
  have live : x ∈ d.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o)
    (site.center o) site.scale hx
  have here : x ∈ O := ⟨live,site.inside i inc⟩
  have opened : IsOpen O := d.isOpen_inter_preimage_symm e.open_source
  have incl : ({x} : Set X) ⊆ O := singleton_subset_iff.mpr here
  have maps : MapsTo R O e.target := fun _ hy ↦ e.map_source hy.2
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _
  have hd : d ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _
  have sm : ContDiffOn ℝ ∞ R O := maximalTransition_contDiffOn he hd
  have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
  have bp (z : X) (hz : z ∈ ({x}:Set X)) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ J+1) :
      ‖iteratedFDeriv ℝ k R z‖ ≤ (site.transition J)^k := by
    rw [mem_singleton_iff.mp hz]
    exact tr.2 site.center site.scale site.smallScale i o x hx inc k lo (by omega)
  have owner : ForcingJet J w e.target (R '' {x}) (chartTensorField e H.val)
      (haloSlotCost n * fee) := by
    rw [image_singleton]
    exact halo_slots_to_tensor e.open_target (singleton_subset_iff.mpr (maps here)) _ fee price
  have cost := ForcingJet.pullback e.open_target opened incl R sm maps small
    (site.transition J) (zero_le_one.trans tr.1) bp owner
  have align :
      (fun y ↦ (chartTensorField e H.val (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y))
        =ᶠ[𝓝 x] chartTensorField d H.val := by
    filter_upwards [opened.mem_nhds here] with y hy
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro t
    exact (quarticPacketComponent_chart_transition e d he hd H.val y u t hy.1 hy.2).symm
  change WeightedJetBound J w {x} (chartTensorField d H.val)
    (forcingTransitionPrice (site.transition J) J * haloSlotCost n * fee)
  rw [mul_assoc]
  refine ⟨cost.budget.2.1,?_⟩
  intro p hp y hy
  rw [mem_singleton_iff.mp hy,← (align.iteratedFDeriv ℝ p).eq_of_nhds]
  exact cost.budget.2.2 p hp x (mem_singleton _)

/-- The enlarged masks pay the overlap, not the full cardinality and not
just the intersecting emitting masks. The observation scale w and the
room width b need not agree. -/
theorem halo_joint_price (site : Site) {I : Type*} [Fintype I]
    (owner : I → L) (center : I → X) (b : Pos) (cap : ℕ)
    (outer : ∀ i, Metric.closedBall (center i) (16*(b:ℝ)) ⊆ (site.chart (owner i)).target)
    (paid : ∀ x : M, (Finset.univ.filter (fun i : I =>
      x ∈ tsupport (materialPhysicalBump (site.chart (owner i)) (center i) b))).card ≤ cap)
    (J : ℕ) (w : Pos) (small : (w:ℝ) ≤ 1)
    (H : I → Answer) (fee : ℝ) (nn : 0 ≤ fee) :
    let cut := fun i => materialPhysicalBump (site.chart (owner i)) (center i) (freshObserverWidth b)
    (∀ i, tsupport (cut i) ⊆ site.window (owner i)) →
    (∀ i p, p ∉ tsupport (cut i) → (H i).val p = 0) →
    (∀ i o, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) (H i).val) (site.chart o).target) →
    (∀ i p, p ∈ tsupport (cut i) → ∀ a l,
      ForcingJet J w (site.chart (owner i)).target {(site.chart (owner i)) p}
        (fun z ↦ chartTensorField (site.chart (owner i)) (H i).val z (B₀ a) (B₀ l)) fee) →
    ∀ o, WeightedJetBound J w (site.obs o)
      (fun y ↦ ∑ i, chartTensorField (site.chart o) (H i).val y)
      (((Fintype.card L * freshObserverCount n * cap : ℕ) : ℝ) *
        (haloTransportCost site.atlas site.window site.closed site.inside J * fee)) := by
  intro cut live gone smooth price o
  let ob := site.chart o
  let field := fun i ↦ chartTensorField ob (H i).val
  have onTarget : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have dead (i : I) (x : X) (hx : x ∈ site.obs o) (off : ob.symm x ∉ tsupport (cut i)) :
      field i =ᶠ[𝓝 x] 0 := by
    have outside : ∀ᶠ y in 𝓝 x, ob.symm y ∉ tsupport (cut i) :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds (onTarget hx))).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    filter_upwards [outside] with y hy
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change (H i).val (ob.symm y) (inverseChartTangent ob y u) (inverseChartTangent ob y v) = 0
    rw [gone i _ hy] <;> rfl
  have pos := mul_nonneg (haloTransportCost_nonneg site.atlas site.window site.closed site.inside J) nn
  have each (i : I) : WeightedJetBound J w (site.obs o) (field i)
      (haloTransportCost site.atlas site.window site.closed site.inside J * fee) := by
    refine ⟨pos,?_⟩
    intro p hp x hx
    by_cases hit : ob.symm x ∈ tsupport (cut i)
    · exact (halo_borrow_observer site J w small (H i) (owner i) o x hx
        (live i hit) fee (price i _ hit)).2 p hp x (mem_singleton _)
    · have zero : iteratedFDeriv ℝ p (field i) x = 0 := by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
          ((dead i x hx hit).iteratedFDeriv ℝ p).eq_of_nhds
      rw [zero,norm_zero,mul_zero]
      exact pos
  apply weighted_jet_sum_overlap field ob.open_target (fun i ↦ smooth i o) onTarget w J
    (Fintype.card L * freshObserverCount n * cap) each pos
  intro x hx
  refine (Finset.card_le_card ?_).trans (fresh_observer_overlap site.chart owner center b cap outer paid (ob.symm x))
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  by_contra off
  exact (notMem_tsupport_iff_eventuallyEq.mpr (dead i x hx off)) (Finset.mem_filter.mp hi).2

/-- The mask is charged even in the annulus beyond the core. The scalar
analytic input is needed on the open chart ball only; the zero extension
beyond that ball is justified by the actual support separation. -/
theorem halo_local_signed_price (J : ℕ) :
    ∃ K > (0:ℝ), ∀ (e : OpenPartialHomeomorph M X) (c : X) (b w : Pos),
      Metric.closedBall c (16*(b:ℝ)) ⊆ e.target →
      (w:ℝ) ≤ 24*(b:ℝ) →
      ∀ (O : Set X), IsOpen O → O ⊆ e.target → Metric.closedBall c (12*(b:ℝ)) ⊆ O →
      ∀ (slot F : X → ℝ) (fee : ℝ),
      (∀ y ∈ e.target, F y =
        materialChartPart e (materialPhysicalBump e c (freshObserverWidth b)) y * slot y) →
      ForcingJet J w O O slot fee →
      ForcingJet J w e.target e.target F (K * fee) := by
  obtain ⟨B,bp,unit⟩ := halo_observer_price (n:=n) (M:=M) J
  refine ⟨2^J*(24^J * B),by positivity,?_⟩
  intro e c b w outer ratio O opened inside room slot F fee eq priced
  let χ := materialChartPart e (materialPhysicalBump e c (freshObserverWidth b))
  have small : Metric.closedBall c (4*(freshObserverWidth b:ℝ)) ⊆ O := by
    refine (Metric.closedBall_subset_closedBall ?_).trans room
    change 4*(3*(b:ℝ)) ≤ 12*(b:ℝ)
    linarith only [b.property]
  have smooth : ContDiff ℝ ∞ χ := by
    unfold χ
    rw [materialPhysicalBump_chart _ _ _ (small.trans inside)]
    exact materialScaledBump_contDiff _ _
  have inner : ForcingJet J w O O χ (24^J * B) := by
    refine ⟨smooth.contDiffOn, smooth.contDiffOn.of_le (by simp),by positivity,?_⟩
    intro k hk y _
    exact (unit e c b w outer ratio).2 k hk y (mem_univ _)
  have joint := ForcingJet.product opened Subset.rfl inner priced
  have refit : ForcingJet J w O O F (2^J*(24^J*B)*fee) := by
    apply joint.congr opened Subset.rfl
    intro y hy
    exact eq y (inside hy)
  have dead (x : X) (hx : x ∈ e.target) (off : x ∉ O) : F =ᶠ[𝓝 x] 0 := by
    have notin : e.symm x ∉ tsupport (materialPhysicalBump e c (freshObserverWidth b)) := by
      intro hit
      have nearC := (materialPhysicalBump_support_read e c _ (small.trans inside) hit).2
      rw [e.right_inv hx] at nearC
      exact off (small (Metric.mem_closedBall.mpr nearC))
    have outside : ∀ᶠ y in 𝓝 x,
        e.symm y ∉ tsupport (materialPhysicalBump e c (freshObserverWidth b)) :=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hx)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds notin)
    filter_upwards [outside,e.open_target.mem_nhds hx] with y hy insideY
    rw [eq y insideY,materialChartPart_on_target e _ insideY,Function.comp_apply,image_eq_zero_of_notMem_tsupport hy,zero_mul] <;> rfl
  have everywhere : ContDiffOn ℝ ∞ F e.target := by
    intro y hy
    by_cases hit : y ∈ O
    · exact (refit.smooth.contDiffAt (opened.mem_nhds hit)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (show F =ᶠ[𝓝 y] fun _ ↦ (0:ℝ) from dead y hy hit)).contDiffWithinAt
  refine ⟨everywhere,everywhere.of_le (by simp),refit.budget.2.1,?_⟩
  intro k hk x hx
  by_cases hit : x ∈ O
  · exact refit.budget.2.2 k hk x hit
  · have zero : iteratedFDeriv ℝ k F x = 0 := by
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
        ((dead x hx hit).iteratedFDeriv ℝ k).eq_of_nhds
    rw [zero,norm_zero,mul_zero]
    exact refit.budget.2.1

/-- The actual paid source ball purchases each enlarged-window visit,
not just the bare center. In particular, a paid observation alone would
not suffice without the physical-window inclusion. -/
theorem halo_purchased_support (site : Site) (i : L) (c : X) (b : Pos)
    (source : Metric.closedBall c (64*(b:ℝ)) ⊆
      interior ((site.chart i).target ∩ ((site.chart i).symm ⁻¹' site.window i))) :
    Metric.closedBall c (16*(b:ℝ)) ⊆ (site.chart i).target ∧
    tsupport (materialPhysicalBump (site.chart i) c (freshObserverWidth b)) ⊆
        site.window i := by
  let e := site.chart i
  have ready := source.trans interior_subset
  have inner : Metric.closedBall c (4*(freshObserverWidth b:ℝ)) ⊆
      e.target ∩ (e.symm ⁻¹' site.window i) := by
    refine (Metric.closedBall_subset_closedBall ?_).trans ready
    change 4*(3*(b:ℝ)) ≤ 64*(b:ℝ)
    linarith only [b.property]
  constructor
  · exact (Metric.closedBall_subset_closedBall (by linarith only [b.property] :
      16*(b:ℝ) ≤ 64*(b:ℝ))).trans (ready.trans inter_subset_left)
  intro p hp
  have z := materialPhysicalBump_support_read e c (freshObserverWidth b)
    (inner.trans inter_subset_left) hp
  have phys : e.symm (e p) ∈ site.window i := (inner (Metric.mem_closedBall.mpr z.2)).2
  rwa [e.left_inv z.1] at phys

/-- One fixed quote for every rung of the finite Volterra tower. Only
the original atlas and its fixed compact windows enter the quote. -/
theorem halo_every_grade (κ : Type*) [DecidableEq κ] (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ l, IsClosed (body l)) (inside : ∀ l, body l ⊆ (A.chart l).source)
    (cap J : ℕ) :
    ∃ K > (0:ℝ), ∀ k ≤ J, ∀ (site : MixedPhysicalSite κ L n M), site.atlas = A → site.window = body →
      ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X) (b : Pos),
      (∀ i, Metric.closedBall (center i) (16*(b:ℝ)) ⊆ (site.chart (owner i)).target) →
      (∀ x : M, (Finset.univ.filter (fun i : I =>
        x ∈ tsupport (materialPhysicalBump (site.chart (owner i)) (center i) b))).card ≤ cap) →
      ∀ (w : Pos), (w:ℝ) ≤ 1 → (w:ℝ) ≤ 24*(b:ℝ) →
      ∀ (H : I → Answer) (fee : ℝ), 0 ≤ fee →
      let cut := fun i => materialPhysicalBump (site.chart (owner i)) (center i) (freshObserverWidth b)
      (∀ i, tsupport (cut i) ⊆ site.window (owner i)) →
      (∀ i p, p ∉ tsupport (cut i) → (H i).val p = 0) →
      (∀ i o, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) (H i).val) (site.chart o).target) →
      (∀ i, ∃ O : Set X, IsOpen O ∧ O ⊆ (site.chart (owner i)).target ∧
        Metric.closedBall (center i) (12*(b:ℝ)) ⊆ O ∧
        ∀ a l, ∃ F : X → ℝ,
          (∀ y ∈ (site.chart (owner i)).target,
            chartTensorField (site.chart (owner i)) (H i).val y (B₀ a) (B₀ l) =
              materialChartPart (site.chart (owner i)) (cut i) y * F y) ∧
          ForcingJet k w O O F fee) →
      ∀ o, WeightedJetBound k w (site.obs o)
        (fun y ↦ ∑ i, chartTensorField (site.chart o) (H i).val y) (K * fee) := by
  choose mask pos pay using fun k ↦ halo_local_signed_price (n:=n) (M:=M) k
  let count := ((Fintype.card L * freshObserverCount n * cap : ℕ) : ℝ)
  let price := fun k ↦ count * (haloTransportCost A body closed inside k * mask k)
  have non (k) : 0 ≤ price k := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (haloTransportCost_nonneg A body closed inside k) (pos k).le)
  let D₀ := ∑ k ∈ Finset.range (J+1), price k
  have dn : 0 ≤ D₀ := Finset.sum_nonneg fun k _ ↦ non k
  refine ⟨D₀+1, by positivity, ?_⟩
  intro k hk site same raw I instI owner center b outer overlap w small ratio H fee good cut live gone smooth slots o
  have each := halo_joint_price site owner center b cap outer overlap k w small H (mask k * fee)
    (mul_nonneg (pos k).le good) live gone smooth (by
      intro i p hit a l
      obtain ⟨O,op,sub,room,h⟩ := slots i
      obtain ⟨F,eq,u⟩ := h a l
      have cert := pay k (site.chart (owner i)) (center i) b w (outer i) ratio O op sub room F _ fee eq u
      have src := site.inside (owner i) (live i hit)
      refine ⟨cert.smooth, cert.smooth.of_le (by simp),cert.budget.2.1,?_⟩
      intro r hr x hx
      rw [mem_singleton_iff.mp hx]
      exact cert.budget.2.2 r hr _ ((site.chart (owner i)).map_source src)) o
  have single : price k ≤ D₀ := Finset.single_le_sum (f:=price)
    (fun r _ ↦ non r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have co : haloTransportCost site.atlas site.window site.closed site.inside k =
      haloTransportCost A body closed inside k := by subst A; subst body; rfl
  rw [co] at each
  refine ⟨mul_nonneg (by positivity) good,?_⟩
  intro r hr x hx
  refine (each.2 r hr x hx).trans ?_
  simp only [← mul_assoc]
  unfold price at single
  rw [← mul_assoc] at single
  exact mul_le_mul_of_nonneg_right (single.trans (le_add_of_nonneg_right zero_le_one)) good

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
