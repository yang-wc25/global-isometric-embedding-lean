import CriticalEmbedding.Feedback.SpatialSelectedModes
import CriticalEmbedding.Feedback.SpatialReturnPalette

/-! Form the next physical return on the same radial stencil.
Earlier fields are allowed to occupy full closed balls. Their two-step
overlap pays both the registered room and the actual mixed invoice. -/

noncomputable section
open Set Function Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test M idx S F J : Type*} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

theorem ModeEntry.higher_room_modes
    (site : MixedPhysicalSite Key idx n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} (i : Fin 3)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (o : idx → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ))
    (stencil : ∀ c z, z ∈ tsupport (site.atlas.part c) →
      gridCardinalStencil (nativeChart (site.chart c) (o c) (site.nativeRadialMesh r) z) ⊆ box)
    (tags : ℕ)
    (funded : (Fintype.card idx*2^n)*((1+receiverNeighbors site.atlas)^2*tags) ≤
      (price r).multiplicity) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := samplingAt (q:=q) j dual basis site.atlas geometry plan r
    let count := (plan.seed r).primaryCount
    let L := site.withMaterialPhases phase wave
    let b := site.nativeRadialMesh r
    let cuts := (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))
    let part := physicalGridPartition site.atlas site.center site.scale o b box stencil
    let room := fun c : cuts ↦ tsupport (part c)
    let outer := fun c : cuts ↦ (site.chart c.val.1).symm ''
      closedBall (nativeGridCenter (o c.val.1) b c.val.2) (materialGridRadius n b)
    ModeEntry (q:=q) j dual basis site.atlas geometry rim orders loss price minimum rawFee metric r plan →
    site.amplitude ≤ fundedCap (q:=q) j dual basis site.atlas geometry rim plan r →
    2*materialGridRadius n b ≤ site.atlas.radius → site.amplitude ≤ (receiverCap site.atlas r:ℝ) →
    cover.countRate = count.coefficient → (cover.loss:ℝ) = (count.loss:ℝ)*(P.β+P.η) →
    (∀ c, (room c).Nonempty →
      ((U.occupiedModes (room c)).card:ℝ) ≤
        ((tags*(price r).nodes:ℕ):ℝ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    (1 ≤ i.val → V.carriedByRooms outer (fun c ↦ U.occupiedLetters (room c))) →
    (2 ≤ i.val → Z.carriedByRooms outer (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
    ∃ G : RegisteredGridSpectrum L U V Z i cuts,
      G.partition = part ∧ G.origin = (fun c ↦ c.val.1) ∧
      (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) ∧
      (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2) ∧
      (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n) ∧
      RegisteredGridSpectrum.roomPaletteBound site phase wave G cover ∧
      ∀ (shape : ↥cuts → (Key →₀ ℤ) → MixedIntegerWord Key idx S F n q)
        (keep : Fin G.count → Prop) [DecidablePred keep],
    let depth := nativeGridFeedbackDepth n r
    let g := quarticFeedbackBase (samplingGrade r) depth i
    let R := (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let c := modeRates (q:=q) j dual basis site.atlas geometry plan r i
    let raw := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y =>
      G.partition (mixedGridCell G.labels a) ((L.chart (raw a).source).symm y)
    let data := RegisteredGridSpectrum.localReturnData j dual basis site phase wave G shape R g depth
    (∀ a, keep a → R.words j dual basis (raw a).blank (L.chart (raw a).source)
      L.G L.slope L.amplitude (g+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) L U V Z i (g+3+depth) (mask a)) →
    (∀ a, keep a → G.body (mixedGridCell G.labels a) ⊆ (raw a).domain) →
    (∀ a, keep a → (L.chart (raw a).source).symm '' (raw a).outerBody ⊆ L.window (raw a).source) →
    (∀ a, keep a → blockExponent r ≤ (raw a).exponent ∧ (raw a).exponent ≤ L.exponent) →
    (∀ a, keep a → L.amplitude ^ (physicalFeedbackMargin r / 4) ≤
      (c.determinant : ℝ) * (raw a).determinant) →
    (∀ a, keep a → (raw a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) *
      L.δ ^ (-3 * (i.val : ℝ) / 2)) →
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ g a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (g+2) site.δ P.imagField
        (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) ∧
    quarticModeBill L i.succ g data keep := by
  classical
  intro geometry P count L b cuts part room outer entry tiny fit small many size slots second third
  have partition := physicalGridPartition_spec site.atlas site.center site.scale o b box stencil
  have inside (c : cuts) : room c ⊆ (L.chart c.val.1).source :=
    (partition.2.2.2 c).trans (site.atlas.subordinate _)
  let owner := fun c : cuts ↦ c.val.1
  let index := fun c : cuts ↦ c.val.2
  have unique : Injective (fun c ↦ (owner c,index c)) := by
    intro c d eq
    exact Subtype.ext (show c.val = d.val from eq)
  let G := RegisteredGridSpectrum.on_rooms L U V Z i cover.hasLetterOrder two three owner part inside
  have spec := RegisteredGridSpectrum.on_rooms_spec L U V Z i cover.hasLetterOrder two three owner part inside
  have palette (c : cuts) : G.palette c = occupiedFeedbackPalette U V Z i (room c) := (spec.2.2 c).2
  have transfer := SamplingEntry.propagated_room_bound (q:=q)
    j dual basis site rim phase wave G cover owner index unique o tags partition.2.2.1 funded
    entry.1 fit small many size slots second third (fun c ↦ by
      rw [palette c]
      exact fun _ hz ↦ hz)
  have available := transfer.2 (fun c ↦ Set.Subset.rfl)
  refine ⟨G,rfl,rfl,palette,fun _ ↦ rfl,partition.2.2.1,transfer.1,?_⟩
  intro shape keep decision
  exact ModeEntry.selected_modes (q:=q) j dual basis site.atlas geometry rim site phase wave entry
    rfl rfl tiny G partition.2.2.1 shape keep cover.hasLetterOrder two three
    (fun c z _ ↦ available ((site.chart c).symm z))

#print axioms ModeEntry.higher_room_modes

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
