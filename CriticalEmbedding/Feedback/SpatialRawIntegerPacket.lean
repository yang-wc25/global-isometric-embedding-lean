import CriticalEmbedding.Feedback.SpatialFoldedSupport

/-! Read an actual single packet in the same charts and at the same
clock as its placement. The split between a value and an unweighted
velocity comes before transport. Neither the number of primary modes
nor a mixed inverse on the ordinary ray enters this calculation. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ idx M Cut S F : Type*} {n q : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- The packet table implements the raw two-fee formula exactly.
Off its own closed body the same test turns off every charge. -/
theorem raw_packet_invoice {N : ℕ}
    (chart : idx → OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (source : Fin N → idx) (Ω K : Fin N → Set (CriticalEmbedding.E n))
    (d₀ : Fin N → ℝ) (grade : Fin N → ℕ) (carrier : Fin N → CriticalEmbedding.E n → ℂ)
    (principal : Fin N → CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n → ℂ)
    (speed total : Fin N → ℝ) (T δ : ℝ) (m : ℕ) (a : Fin N)
    (pos : 0 < δ) (wide : δ ≤ d₀ a) (small : d₀ a ≤ 1) (mv : 0 ≤ speed a) :
    let data := integerPacketComponentData chart source Ω K d₀ grade carrier principal
      speed (fun t ↦ speed t / d₀ t) total T δ m (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
    ∀ b z, (data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∨
      (data.packetValue b z a = packetTransitionPrice T (m+2)*
        ((max 1 (δ/d₀ a))^(m+2)*((max 1 (d₀ a/d₀ a))^(m+3)*speed a/d₀ a)) ∧
       ∀ k ≤ m, data.packetError b z k a =
         packetTransportPrice T k*(max 1 ((δ/d₀ a)^k)*total a)) := by
  classical
  intro data b z
  have hp := pos.trans_le wide
  have ratio := (div_le_one hp).mpr wide
  have width := integerModeWidthCost_of_le hp wide (grade a)
  have value : speed a ≤ speed a / d₀ a :=
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right mv small)
  by_cases hit : (chart b).symm z ∈ (chart (source a)).symm '' K a
  · right
    constructor
    · simp only [data,integerPacketComponentData,if_pos hit,integerModeNativePrice,width,
        one_mul,max_eq_right value,max_eq_left ratio,div_self hp.ne',max_self,one_pow]
    · intro k _
      have pow : (δ/d₀ a)^k ≤ 1 := pow_le_one₀ (div_nonneg pos.le hp.le) ratio
      simp only [data,integerPacketComponentData,if_pos hit,width,max_eq_left pow]
  · exact Or.inl ⟨if_neg hit,fun _ _ ↦ if_neg hit⟩

#print axioms raw_packet_invoice

namespace RegisteredGridSpectrum

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (shape : Cut → (κ →₀ ℤ) → MixedIntegerWord κ idx S F n q)
  (m : ℕ) (d₀ speed total : Fin G.count → ℝ)

/-- Choose the observed row using the original signed forcing and
the physical chart of its grid cell. -/
def placedPacketData : QuarticComponentData n idx G.count :=
  let W := localReturnWord j site phase wave G shape
  integerPacketComponentData site.chart (fun t ↦ (W t).source) (fun t ↦ (W t).domain)
    (fun t ↦ (W t).body) d₀ (fun _ ↦ m+2) (fun t ↦ (W t).carrier)
    (fun t ↦ integerReturnPrincipal j (W t).forcing)
    speed (fun t ↦ speed t / d₀ t) total (site.transition m) site.δ m
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)

/-- Both quadratures, every tested derivative, and the raw clock are
read from the supplied placement. The placement must be on the actual
folded body. Support in a larger auxiliary ball alone does not suffice. -/
theorem placed_quadratic_mode (a : Fin G.count) (unitCost : ℝ≥0)
    (CR CI : CriticalEmbedding.E n → CriticalEmbedding.E n)
    (UR UI : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (wide : site.δ ≤ d₀ a) (small : d₀ a ≤ 1) (mv : 0 ≤ speed a) (err : 0 ≤ total a)
    (motion : speed a ≤ (unitCost:ℝ)*site.amplitude^(-(1/64:ℝ)))
    (residual : total a ≤ (unitCost:ℝ)*site.amplitude^(73/64:ℝ)) :
    let W := localReturnWord j site phase wave G shape
    let word := W a
    let e := site.chart word.source
    let data := placedPacketData j site phase wave G shape m d₀ speed total
    let window := tsupport (G.partition (mixedGridCell G.labels a)) ∩
      closure (localSourceSet site phase wave G a)
    G.body (mixedGridCell G.labels a) ⊆ word.domain →
    IsOpen word.domain → IsCompact word.body → word.body ⊆ word.samples →
    word.samples ⊆ word.domain → word.domain ⊆ e.target →
    e.symm '' word.body ⊆ site.window word.source →
    PlacedIntegerMode site.G e word.domain word.samples word.body site.slope (d₀ a) (m+2)
      (speed a) (speed a / d₀ a) (total a) word.carrier (integerReturnPrincipal j word.forcing)
      (integerPacketLC site.G e CR CI) UR UI →
    G.reads data a ∧ data.wavelength a ≠ 0 ∧
    (∀ b y, y ∈ (site.chart b).target → data.carrier b a y ≠ 0) ∧
    (∃ w value fee : ℝ, data.wavelength a = w ∧ site.δ ≤ w ∧ 0 ≤ value ∧ 0 ≤ fee ∧
      value ≤ (unitCost:ℝ)*site.amplitude^(-(1/64:ℝ)) ∧ fee ≤ (unitCost:ℝ)*site.amplitude^(73/64:ℝ) ∧
      ∀ b z, z ∈ site.obs b → (site.chart b).symm z ∈ window →
        (data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∨
        (data.packetValue b z a = packetTransitionPrice (site.transition m) (m+2)*
          ((max 1 (site.δ/w))^(m+2)*((max 1 (w/w))^(m+3)*value/w)) ∧
         ∀ k ≤ m, data.packetError b z k a =
           packetTransportPrice (site.transition m) k*(max 1 ((site.δ/w)^k)*fee))) ∧
    ∃ field : QuarticModeField n M,
      tsupport field.realField ∪ tsupport field.imagField ⊆ window ∧
      ∀ b z, z ∈ site.obs b → (site.chart b).symm z ∈ window →
        NativePacketBound (site.chart b) z (m+2) site.δ field.realField (data.packetValue b z a) ∧
        ∀ k ≤ m, ∀ u v, Nonempty (QuarticModeGerm field site.reference (site.chart b) u v z k
          site.σ site.δ (data.wavelength a) (data.packetError b z k a * (‖u‖*‖v‖))
          (data.carrier b a) (data.principal b a u v)) := by
  classical
  intro W word e data window inside op compact ks sample target inWindow packet
  let L := site.withMaterialPhases phase wave
  let t := mixedGridCell G.labels a
  let raw := mixedGridWord L G.labels G.origin shape a
  let mask := fun y ↦ G.partition t ((L.chart raw.source).symm y)
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨?_,(pos.trans_le wide).ne',?_,⟨d₀ a,speed a,total a,rfl,wide,mv,err,motion,residual,?_⟩,
    packet.mode,?_,?_⟩
  · intro b z hz u v
    refine mixedGrid_observed_principal L j U V Z i G.partition G.labels G.origin shape a
      ?_ b z u v hz
    intro x hx
    obtain ⟨inChart,inBody⟩ := G.carries t x hx
    exact ⟨inChart,inside inBody⟩
  · intro b y _
    change observedIntegerCarrier e (site.chart b) word.domain word.carrier y ≠ 0
    by_cases hit : y ∈ integerModeSolveOverlap e (site.chart b) word.domain
    · rw [observedIntegerCarrier,if_pos hit]
      exact (packet.metric _ hit.2 0 0).1
    · rw [observedIntegerCarrier,if_neg hit]
      exact one_ne_zero
  · intro b z _ _
    exact raw_packet_invoice site.chart (fun t ↦ (W t).source) (fun t ↦ (W t).domain)
      (fun t ↦ (W t).body) d₀ (fun _ ↦ m+2) (fun t ↦ (W t).carrier)
      (fun t ↦ integerReturnPrincipal j (W t).forcing)
      speed total (site.transition m) site.δ m a pos wide small mv b z
  · have chartBody := ks.trans (sample.trans target)
    have read := raw.withFoldedSource_reads j site phase wave U V Z i mask target raw.source
    refine (union_subset packet.realSupport packet.imagSupport).trans (subset_inter ?_ ?_)
    · exact mixedFoldedBody_subset_partition raw j L U V Z i G.partition t mask (fun _ _ h ↦ h) chartBody
    · exact MixedIntegerWord.body_subset_folded_source word j (L.chart raw.source) mask
        (L.forcing U V Z i raw.source) read target chartBody
  · have exterior (y : CriticalEmbedding.E n) (hy : y ∈ word.domain) (off : y ∉ word.body)
        (u v : CriticalEmbedding.E n) : integerReturnPrincipal j word.forcing u v y = 0 := by
      obtain ⟨first,second⟩ := mixedWordBody_exterior word.forcing hy off
      simp [integerReturnPrincipal,first,second]
    have ready := physicalIntegerMode_ready site.atlas site.window site.closed site.inside site.center
      site.scale site.smallScale site.reference site.smooth site.slope site.δ pos
      (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg) m
      (fun t ↦ (W t).source) (fun t ↦ (W t).domain) (fun t ↦ (W t).body) d₀ (fun _ ↦ m+2)
      (fun t ↦ (W t).carrier) (fun t ↦ integerReturnPrincipal j (W t).forcing)
      speed (fun t ↦ speed t / d₀ t) total (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
      a word.samples CR CI UR UI op compact ks sample target inWindow le_rfl mv err exterior packet
    exact fun b z hz _ ↦ ready.1 b z hz

#print axioms placed_quadratic_mode
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
