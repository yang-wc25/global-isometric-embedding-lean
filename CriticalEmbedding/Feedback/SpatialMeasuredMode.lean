import CriticalEmbedding.Feedback.SpatialMeasuredGerm

/-! A single physical mode with two measured position jets and the
actual real strain defect. The estimates use one owner chart and
one observation clock throughout. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {M idx : Type*} {n : ℕ} [Fintype idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Pos" => {v : ℝ // 0 < v}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

/-- All observer entries in this table are taken from one pair of
fields. Only its designated slot is inserted into the final table. -/
def measuredOwnerData (site : Site) (N m : ℕ) (o : idx) (body : Set M)
    (w : Pos) (speed total : ℝ) (carrier : CriticalEmbedding.E n → ℂ)
    (principal : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n → ℂ) :
    QuarticComponentData n idx N := by
  classical
  let e := site.chart o
  exact {
    wavelength := fun _ ↦ (w:ℝ)
    carrier := fun b _ ↦ observedIntegerCarrier e (site.chart b) e.target carrier
    principal := fun b _ ↦ observedIntegerPrincipal e (site.chart b) e.target principal
    meanValue := fun _ _ ↦ 0
    packetValue := fun b z _ ↦ if (site.chart b).symm z ∈ body then
      packetTransitionPrice (site.transition m) (m+2) *
        ((max 1 (site.δ/(w:ℝ)))^(m+2)*(speed/(w:ℝ))) else 0
    meanError := fun _ _ _ ↦ 0
    packetError := fun b z k _ ↦ if (site.chart b).symm z ∈ body then
      packetTransportPrice (site.transition m) k * (max 1 ((site.δ/(w:ℝ))^k)*total) else 0 }

/-- The position charge contains the velocity division exactly once.
No additional factor is imposed on the measured strain defect. -/
theorem measured_owner_mode (site : Site) {N : ℕ} (a : Fin N) (m : ℕ) (o : idx) (body : Set M)
    (w : Pos) (small : (w:ℝ) ≤ 1) {speed total : ℝ} (nn : 0 ≤ total)
    (carrier : CriticalEmbedding.E n → ℂ)
    (principal : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n → ℂ)
    (nz : ∀ y, carrier y ≠ 0)
    (V : QuarticModeField n M) (imag : ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField)
    (closed : IsClosed body) (placed : tsupport V.realField ∪ tsupport V.imagField ⊆ body)
    (window : body ⊆ site.window o)
    (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    {O : Set (CriticalEmbedding.E n)} (opened : IsOpen O)
    (regular : ContDiffOn ℝ ∞ err O) :
    let e := site.chart o
    let data := measuredOwnerData site N m o body w speed total carrier principal
    (∀ x ∈ body, e x ∈ O) →
    (∀ y ∈ e.target, e.symm y ∉ body → ∀ u v, principal u v y = 0) →
    ForcingJet (m+3) w O O (V.realField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
    ForcingJet (m+3) w O O (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
    (∀ y ∈ O, ∀ u v, quarticPacketComponent e u v
      (linearStrain (I:=IM) site.σ site.reference V.realField) y -
        (carrier y * principal u v y).re = err y u v) →
    (∀ k ≤ m, ∀ u v, ForcingJet k w O O (fun y ↦ err y u v) (total*‖u‖*‖v‖)) →
    data.ModeReady site.chart site.obs site.reference site.σ site.δ m a V ∧
      ∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
        V.imagField (data.packetValue b z a) := by
  classical
  intro e data sample off realJet imagJet defect source
  have obs (b : idx) : site.obs b ⊆ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _
  have atlas (b : idx) : site.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have slope : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have tiny : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m
  have ht : 0 ≤ site.transition m := zero_le_one.trans tr.1
  have transfer (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b)
      (hit : (site.chart b).symm z ∈ body) :=
    tr.2 site.center site.scale site.smallScale o b z hz (window hit)
  have native (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b)
      (hit : (site.chart b).symm z ∈ body)
      (f : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ f)
      (jet : ForcingJet (m+3) w O O (f ∘ (e.symm : CriticalEmbedding.E n → M)) speed) :
      NativePacketBound (site.chart b) z (m+2) site.δ f (data.packetValue b z a) := by
    have src : (site.chart b).symm z ∈ e.source := site.inside o (window hit)
    have raw := ForcingJet.harmonic_native_bound (g:=m+2) (e:=e) (U:=f) jet
      (sample _ hit) (e.map_source src) small pos.le
    simpa only [data,measuredOwnerData,if_pos hit] using
      nativePacketBound_chart_transition e (site.chart b) (atlas o) (atlas b) f smooth z
        (obs b hz) src (m+2) site.δ pos.le tiny (site.transition m) _ tr.1 (transfer b z hz hit) raw
  constructor
  · apply data.modeReady_of_closed_body site.chart site.obs obs site.reference site.σ site.δ m a V
      body closed (fun _ h ↦ placed (.inl h)) (fun _ h ↦ placed (.inr h))
    · intro b y _ gone
      have exterior (x : CriticalEmbedding.E n) (hx : x ∈ e.target) (out : x ∉ e '' body) :=
        off x hx (fun h ↦ out ⟨e.symm x,h,e.right_inv hx⟩)
      apply observedIntegerSymbols_off_body e (site.chart b) carrier principal
        (fun x _ ↦ nz x) exterior y
      rintro ⟨_,⟨x,hx,rfl⟩,eq⟩
      have src : x ∈ e.source := site.inside o (window hx)
      rw [e.left_inv src] at eq
      exact gone (eq ▸ hx)
    · intro b z _
      by_cases hit : (site.chart b).symm z ∈ body
      · simp only [data,measuredOwnerData,if_pos hit]
        have mv := realJet.budget.2.1
        have wp := w.property
        constructor
        · unfold packetTransitionPrice
          positivity
        · intro k _
          unfold packetTransportPrice
          positivity
      · simp only [data,measuredOwnerData,if_neg hit,le_refl,implies_true,true_and]
    · intro b z hz hit
      refine ⟨native b z hz hit _ V.realSmooth realJet,?_⟩
      intro k hk u v
      have paid := QuarticModeGerm.measured_owner V site.reference site.smooth e (site.chart b)
        (atlas o) (atlas b) w slope pos tiny ht nn carrier principal nz err opened regular
        defect k (source k hk) z (obs b hz) (site.inside o (window hit)) (sample _ hit)
        (fun l hl hlk ↦ transfer b z hz hit l hl (by omega)) u v
      simpa only [data,measuredOwnerData,if_pos hit] using paid
  · intro b z hz
    by_cases hit : (site.chart b).symm z ∈ body
    · exact native b z hz hit _ imag imagJet
    simpa only [data,measuredOwnerData,if_neg hit] using
      nativePacketBound_off_support V.imagField (site.chart b) z (obs b hz)
        (fun h ↦ hit (placed (.inr h))) (m+2) site.δ

#print axioms measured_owner_mode
end CriticalEmbedding.Convergence
end
