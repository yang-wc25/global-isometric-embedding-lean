import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! Price one selected index on the intersection of its actual partition
support and the closure of its own folded source. Both the principal
and the physical return vanish off this smaller closed window. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)

namespace RegisteredGridSpectrum

def sourceWindow (a : Fin G.count) : Set M :=
  tsupport (G.partition (mixedGridCell G.labels a)) ∩ closure (localSourceSet site phase wave G a)

theorem entry_off_source (a : Fin G.count) (b : idx) (z u v : CriticalEmbedding.E n)
    (off : (site.chart b).symm z ∉ sourceWindow site phase wave G a) : G.entry a b z u v = 0 := by
  let L := site.withMaterialPhases phase wave
  let c := mixedGridCell G.labels a
  let x := (site.chart b).symm z
  let e := L.chart (G.origin c)
  let transition := fderiv ℝ ((e : M → CriticalEmbedding.E n) ∘ ((L.chart b).symm : CriticalEmbedding.E n → M)) z
  change G.partition c x * (materialIntegerPhase (mixedGridLabel G.labels a)
    (L.phase (G.origin c)) (L.wavelength (G.origin c)) (e x) *
    foldedIntegerSource (L.forcing U V Z i (G.origin c) (transition u) (transition v) (e x))
      (mixedGridLabel G.labels a)).re = 0
  by_cases zero : G.partition c x = 0
  · rw [zero,zero_mul]
  have outside : x ∉ closure (localSourceSet site phase wave G a) :=
    fun h ↦ off ⟨subset_tsupport (G.partition c : M → ℝ) zero,h⟩
  have absent (s t : CriticalEmbedding.E n) :
      foldedIntegerSource (L.forcing U V Z i (G.origin c) s t (L.chart (G.origin c) x))
        (mixedGridLabel G.labels a) = 0 := by
    by_contra hit
    exact outside (subset_closure ⟨(G.carries c x zero).1,s,t,hit⟩)
  rw [absent]
  simp

def sourcePrices (data : QuarticComponentData n idx G.count) : QuarticComponentData n idx G.count :=
  {data with
    packetValue := fun b z a ↦
      if (site.chart b).symm z ∈ sourceWindow site phase wave G a then data.packetValue b z a else 0
    packetError := fun b z k a ↦
      if (site.chart b).symm z ∈ sourceWindow site phase wave G a then data.packetError b z k a else 0}

private theorem zero_source_jet {f : CriticalEmbedding.E n → ℝ} {z : CriticalEmbedding.E n}
    {k : ℕ} {δ : ℝ} (O : Set (CriticalEmbedding.E n)) (op : IsOpen O) (here : z ∈ O)
    (eq : EqOn f 0 O) : Nonempty (QuarticComponentJet f z k δ 0) := by
  have regular : ContDiffWithinAt ℝ k (0 : CriticalEmbedding.E n → ℝ) O z := contDiffWithinAt_const
  refine ⟨⟨O,op,here,regular.congr_of_mem (fun _ h ↦ eq h) here,?_⟩⟩
  rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k here,iteratedFDerivWithin_zero]
  simp

/-- The originally selected real field and all its derivatives are
unchanged. A point outside the closed window has a common open
neighborhood where both real readings vanish. -/
theorem modeReady_source (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (P : QuarticModeField n M) (m : ℕ)
    (placed : tsupport P.realField ⊆ sourceWindow site phase wave G a)
    (hw : data.wavelength a ≠ 0)
    (carrier : ∀ b y, y ∈ (site.chart b).target → data.carrier b a y ≠ 0)
    (read : G.reads data a)
    (active : ∀ b z, z ∈ site.obs b → (site.chart b).symm z ∈ sourceWindow site phase wave G a →
      NativePacketBound (site.chart b) z (m+2) site.δ P.realField (data.packetValue b z a) ∧
      ∀ k ≤ m, ∀ u v, Nonempty (QuarticModeGerm P site.reference (site.chart b) u v z k site.σ site.δ
        (data.wavelength a) (data.packetError b z k a * (‖u‖*‖v‖))
        (data.carrier b a) (data.principal b a u v))) :
    (sourcePrices site phase wave G data).ModeReady site.chart site.obs site.reference site.σ site.δ m a P := by
  intro b z hz
  by_cases h : (site.chart b).symm z ∈ sourceWindow site phase wave G a
  · simpa only [sourcePrices,if_pos h] using active b z hz h
  simp only [sourcePrices,if_neg h,zero_mul]
  let e := site.chart b
  have target : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  refine ⟨nativePacketBound_off_support P.realField e z target (fun hx ↦ h (placed hx)) _ _,?_⟩
  intro k hk u v
  have slope : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  refine QuarticModeGerm.of_registered_real_error P site.reference e u v z k site.σ site.δ
    (data.wavelength a) 0 (data.carrier b a) (data.principal b a u v)
    slope hw target (carrier b) ?_
  have closed : IsClosed (sourceWindow site phase wave G a) := (isClosed_tsupport _).inter isClosed_closure
  let O := e.target ∩ (e.symm : CriticalEmbedding.E n → M) ⁻¹' (sourceWindow site phase wave G a)ᶜ
  refine zero_source_jet O (e.isOpen_inter_preimage_symm closed.isOpen_compl) ⟨target,h⟩ ?_
  intro y hy
  have outside : e.symm y ∉ tsupport P.realField := fun hx ↦ hy.2 (placed hx)
  have vanish : deriv (fun t : ℝ ↦ quarticPacketComponent e u v
      (inducedMetric (I:=𝓘(ℝ,CriticalEmbedding.E n)) (fun x ↦ site.reference x + t • P.realField x)) y) 0 = 0 :=
    quarticMetricPath_off_support site.reference P.realField (e.symm y) outside
      (inverseChartTangent e y u) (inverseChartTangent e y v)
  change deriv (fun t : ℝ ↦ quarticPacketComponent e u v
    (inducedMetric (I:=𝓘(ℝ,CriticalEmbedding.E n)) (fun x ↦ site.reference x + t • P.realField x)) y) 0 /
      site.σ - (data.carrier b a y * data.principal b a u v y).re = 0
  rw [vanish,read b y hy.1 u v,entry_off_source site phase wave G a b y u v hy.2,
    entry_off_source site phase wave G a b y v u hy.2]
  simp

#print axioms entry_off_source
#print axioms modeReady_source

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
