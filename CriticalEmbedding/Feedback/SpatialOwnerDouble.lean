import CriticalEmbedding.Feedback.SpatialRawIntegerPacket
import CriticalEmbedding.Feedback.SpatialRoomFee

/-! A double harmonic can be placed in its own primary chart while
the paying receiver is selected in a different grid chart. Keep both
indices separate through the observer calculation. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {idx M Cut S : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

namespace RegisteredGridSpectrum

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
  (slot : Fin G.count → Fin U.weight.count)
  (m : ℕ) (d₀ speed total : Fin G.count → ℝ)
  (Ω body : Fin G.count → Set (CriticalEmbedding.E n))
  (source : Fin G.count → CriticalEmbedding.E n → ℝ)

/-- Use a positive owner double, even when the registered label has
the opposite sign. The same clock is used for all observations. -/
def ownerDoubleData : QuarticComponentData n idx G.count :=
  let L := site.withMaterialPhases phase wave
  let owner := fun a ↦ cover.source (slot a)
  let row := fun a ↦ Finsupp.single (Sum.inl (slot a).val : Letter) (2:ℤ)
  let k := fun a ↦ U.carriers (L.phase (owner a)) (L.wavelength (owner a))
  let e := fun a ↦ L.chart (owner a)
  let carrier := fun a ↦ materialIntegerPhase (row a) (L.phase (owner a)) (L.wavelength (owner a))
  let rows := fun a ↦ quarticFoldedSourceRows j (k a) (k a) (k a) (e a) (e a) (row a) 0 (source a)
  integerPacketComponentData site.chart owner Ω body d₀ (fun _ ↦ m+2) carrier
    (fun a ↦ integerReturnPrincipal j (rows a))
    speed (fun t ↦ speed t / d₀ t) total (site.transition m) site.δ m
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)

/-- The producer gives its real placement and the two numerical
charges. Recover the observer fields, the signed principal and the
invoice on the actual closed receiver, without identifying the two
source charts or requiring any inverse on the ordinary direction. -/
theorem placed_owner_double
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (a : Fin G.count) (unitCost : ℝ≥0)
    (sample : Set (CriticalEmbedding.E n))
    (CR CI : CriticalEmbedding.E n → CriticalEmbedding.E n)
    (UR UI : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (named : ∀ s, U.label s = Finsupp.single (Sum.inl s.val) 1)
    (wide : site.δ ≤ d₀ a) (small : d₀ a ≤ 1) (mv : 0 ≤ speed a) (err : 0 ≤ total a)
    (motion : speed a ≤ (unitCost:ℝ)*site.amplitude^(-(1/64:ℝ)))
    (residual : total a ≤ (unitCost:ℝ)*site.amplitude^(73/64:ℝ)) :
    let L := site.withMaterialPhases phase wave
    let owner := fun a ↦ cover.source (slot a)
    let row := fun a ↦ Finsupp.single (Sum.inl (slot a).val : Letter) (2:ℤ)
    let k := fun a ↦ U.carriers (L.phase (owner a)) (L.wavelength (owner a))
    let e := fun a ↦ L.chart (owner a)
    let carrier := fun a ↦ materialIntegerPhase (row a) (L.phase (owner a)) (L.wavelength (owner a))
    let rows := fun a ↦ quarticFoldedSourceRows j (k a) (k a) (k a) (e a) (e a) (row a) 0 (source a)
    let t := mixedGridCell G.labels a
    let observer := site.chart (G.origin t)
    let data := ownerDoubleData j site phase wave G cover slot m d₀ speed total Ω body source
    let ball := closedBall (nativeGridCenter (o (G.origin t)) mesh (index t)) (materialGridRadius n mesh)
    (mixedGridLabel G.labels a = row a ∨ mixedGridLabel G.labels a = -row a) →
    cover.body (slot a) ⊆ (e a).target ∩ Ω a →
    (∀ y ∈ cover.body (slot a), source a y = G.partition t ((e a).symm y)) →
    observer.symm '' G.body t ⊆ tsupport (G.partition t) → ball ⊆ observer.target →
    IsOpen (Ω a) → IsCompact (body a) → body a ⊆ sample → sample ⊆ Ω a →
    Ω a ⊆ (e a).target → (e a).symm '' body a ⊆ site.window (owner a) →
    (e a).symm '' body a ⊆ observer.symm '' ball →
    (∀ y ∈ Ω a, y ∉ body a → source a y = 0) →
    ∀ packet : PlacedIntegerMode site.G (e a) (Ω a) sample (body a) site.slope (d₀ a) (m+2)
      (speed a) (speed a / d₀ a) (total a) (carrier a) (integerReturnPrincipal j (rows a))
      (integerPacketLC site.G (e a) CR CI) UR UI,
    (G.reads data a ∧
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a packet.mode ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
        packet.mode.imagField (data.packetValue b z a)) ∧
      tsupport packet.mode.realField ∪ tsupport packet.mode.imagField ⊆ observer.symm '' ball) ∧
    G.expandedPacketPrice o mesh index m unitCost data a := by
  classical
  intro L owner row k e carrier rows t observer data ball orient inside mask back inChart
    op compact ks domain target inWindow span zero packet
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have exterior (y : CriticalEmbedding.E n) (hy : y ∈ Ω a) (off : y ∉ body a)
      (u v : CriticalEmbedding.E n) : integerReturnPrincipal j (rows a) u v y = 0 := by
    have killed := zero y hy off
    have vanished : (rows a).1 y = 0 ∧ (rows a).2 y = 0 := by
      simp [rows,quarticFoldedSourceRows,killed]
    simp [integerReturnPrincipal,vanished.1,vanished.2]
  have ready := physicalIntegerMode_ready site.atlas site.window site.closed site.inside site.center
    site.scale site.smallScale site.reference site.smooth site.slope site.δ pos
    (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg) m
    owner Ω body d₀ (fun _ ↦ m+2) carrier (fun b ↦ integerReturnPrincipal j (rows b))
    speed (fun t ↦ speed t / d₀ t) total (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
    a sample CR CI UR UI op compact ks domain target inWindow le_rfl mv err exterior packet
  have same : G.reads data a := quadratic_double_principal site phase wave G
    cover named a (slot a) j (Ω a) (source a) orient inside mask
  refine ⟨⟨same,ready.1,ready.2,(union_subset packet.realSupport packet.imagSupport).trans span⟩,
    d₀ a,speed a,total a,rfl,wide,mv,err,motion,residual,?_⟩
  intro b z _
  by_cases hit : (site.chart b).symm z ∈ (e a).symm '' body a
  · have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette t) 2
        (G.body t) (L.forcing U U U 0 (G.origin t)) := (mixedGridIndex G.labels a).2.property
    obtain ⟨_,_,_,w,hw,_⟩ := selectedReturnWordSet_spec selected
    obtain ⟨y,hy,eq⟩ := span hit
    have location : observer ((site.chart b).symm z) ∈ ball := by
      rw [← eq,observer.right_inv (inChart hy)]
      exact hy
    rcases raw_packet_invoice site.chart owner Ω body d₀ (fun _ ↦ m+2)
      carrier (fun b ↦ integerReturnPrincipal j (rows b))
      speed total (site.transition m) site.δ m a pos wide small mv b z with off | paid
    · exact Or.inl off
    exact Or.inr ⟨⟨observer.symm w,back ⟨w,hw,rfl⟩⟩,location,paid⟩
  · exact Or.inl ⟨if_neg hit,fun _ _ ↦ if_neg hit⟩

#print axioms placed_owner_double
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
