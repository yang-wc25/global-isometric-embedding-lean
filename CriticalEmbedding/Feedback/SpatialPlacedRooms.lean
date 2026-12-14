import CriticalEmbedding.Feedback.SpatialRawIntegerPacket
import CriticalEmbedding.Feedback.SpatialRoomFee

/-! Read an ordinary return placed on a compact receiver, which may
extend past the driving partition. The packet uses the actual clock,
and its two support tests use that same compact set. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {idx M Cut S F : Type*} {n q : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

namespace RegisteredGridSpectrum

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
  (shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter idx S F n q)
  (m : ℕ) (d₀ speed total : Fin G.count → ℝ)
  (body : Fin G.count → Set (CriticalEmbedding.E n))

/-- Retain the folded carrier and principal, but take the physical
support and both price columns from the actual placement. -/
def roomPacketData : QuarticComponentData n idx G.count :=
  let W := localReturnWord j site phase wave G shape
  integerPacketComponentData site.chart (fun t ↦ (W t).source) (fun t ↦ (W t).domain)
    body d₀ (fun _ ↦ m+2) (fun t ↦ (W t).carrier)
    (fun t ↦ integerReturnPrincipal j (W t).forcing)
    speed (fun t ↦ speed t / d₀ t) total (site.transition m) site.δ m
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)

/-- No mixed inverse or determinant estimate on the ordinary ray.
The source may vanish on a larger set than the solution. -/
theorem placed_room_mode
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (a : Fin G.count) (unitCost : ℝ≥0)
    (sample : Set (CriticalEmbedding.E n))
    (CR CI : CriticalEmbedding.E n → CriticalEmbedding.E n)
    (UR UI : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (wide : site.δ ≤ d₀ a) (small : d₀ a ≤ 1) (mv : 0 ≤ speed a) (err : 0 ≤ total a)
    (motion : speed a ≤ (unitCost:ℝ)*site.amplitude^(-(1/64:ℝ)))
    (residual : total a ≤ (unitCost:ℝ)*site.amplitude^(73/64:ℝ)) :
    let W := localReturnWord j site phase wave G shape
    let word := W a
    let e := site.chart word.source
    let t := mixedGridCell G.labels a
    let data := roomPacketData j site phase wave G shape m d₀ speed total body
    let ball := closedBall (nativeGridCenter (o (G.origin t)) mesh (index t)) (materialGridRadius n mesh)
    e.symm '' G.body t ⊆ tsupport (G.partition t) →
    G.body t ⊆ word.domain → IsOpen word.domain →
    word.body ⊆ body a → IsCompact (body a) → body a ⊆ sample →
    sample ⊆ word.domain → word.domain ⊆ e.target →
    e.symm '' body a ⊆ site.window word.source →
    body a ⊆ ball →
    ∀ packet : PlacedIntegerMode site.G e word.domain sample (body a) site.slope (d₀ a) (m+2)
      (speed a) (speed a / d₀ a) (total a) word.carrier (integerReturnPrincipal j word.forcing)
      (integerPacketLC site.G e CR CI) UR UI,
    (G.reads data a ∧
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a packet.mode ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
        packet.mode.imagField (data.packetValue b z a)) ∧
      tsupport packet.mode.realField ∪ tsupport packet.mode.imagField ⊆ e.symm '' ball) ∧
    G.expandedPacketPrice o mesh index m unitCost data a := by
  classical
  intro W word e t data ball back inside op enlarged compact ks domain target inWindow span packet
  let L := site.withMaterialPhases phase wave
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have exterior (y : CriticalEmbedding.E n) (hy : y ∈ word.domain) (off : y ∉ body a)
      (u v : CriticalEmbedding.E n) : integerReturnPrincipal j word.forcing u v y = 0 := by
    have absent : y ∉ word.body := fun hit ↦ off (enlarged hit)
    obtain ⟨first,second⟩ := mixedWordBody_exterior word.forcing hy absent
    simp [integerReturnPrincipal,first,second]
  have ready := physicalIntegerMode_ready site.atlas site.window site.closed site.inside site.center
    site.scale site.smallScale site.reference site.smooth site.slope site.δ pos
    (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg) m
    (fun t ↦ (W t).source) (fun t ↦ (W t).domain) body d₀ (fun _ ↦ m+2)
    (fun t ↦ (W t).carrier) (fun t ↦ integerReturnPrincipal j (W t).forcing)
    speed (fun t ↦ speed t / d₀ t) total (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
    a sample CR CI UR UI op compact ks domain target inWindow le_rfl mv err exterior packet
  refine ⟨⟨?_,ready.1,ready.2,(union_subset packet.realSupport packet.imagSupport).trans
    (Set.image_mono span)⟩,d₀ a,speed a,total a,rfl,wide,mv,err,motion,residual,?_⟩
  · intro b z hz u v
    refine mixedGrid_observed_principal L j U U U 0 G.partition G.labels G.origin shape a
      ?_ b z u v hz
    intro x hx
    obtain ⟨inChart,inBody⟩ := G.carries t x hx
    exact ⟨inChart,inside inBody⟩
  intro b z _
  by_cases hit : (site.chart b).symm z ∈ e.symm '' body a
  · have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette t) 2
        (G.body t) (L.forcing U U U 0 (G.origin t)) := (mixedGridIndex G.labels a).2.property
    obtain ⟨_,_,_,w,hw,_⟩ := selectedReturnWordSet_spec selected
    obtain ⟨y,hy,eq⟩ := hit
    have location : e ((site.chart b).symm z) ∈ ball := by
      rw [← eq,e.right_inv (target (domain (ks hy)))]
      exact span hy
    rcases raw_packet_invoice site.chart (fun t ↦ (W t).source) (fun t ↦ (W t).domain)
      body d₀ (fun _ ↦ m+2) (fun t ↦ (W t).carrier) (fun t ↦ integerReturnPrincipal j (W t).forcing)
      speed total (site.transition m) site.δ m a pos wide small mv b z with off | paid
    · exact Or.inl off
    exact Or.inr ⟨⟨e.symm w,back ⟨w,hw,rfl⟩⟩,location,paid⟩
  · exact Or.inl ⟨if_neg hit,fun _ _ ↦ if_neg hit⟩

#print axioms placed_room_mode
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
