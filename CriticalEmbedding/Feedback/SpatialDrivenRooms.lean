import CriticalEmbedding.Feedback.SpatialHermiteOrders
import CriticalEmbedding.Feedback.SpatialDrivenRates
import CriticalEmbedding.Feedback.SpatialTerminalRooms

/-! The finite labels name families of tests fixed before installation.
Their summed numerical charge can be used in every later physical
receiver without counting that receiver or its packet a second time. -/

noncomputable section
open Set Function Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped NNReal BigOperators ContDiff Topology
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

/-- Only the numerical drive, solution, position and tail data enter
this bound. The spectral degrees and all the objects in the receiver
can be read after fixing this price. -/
def drivenMenuPrice {length : ℕ} (cost feed solution : Test → Fin (length+1) → ℝ)
    (position reader tail : Test → ℝ) : ℝ≥0 :=
  ∑ t, drivenRoomPrice (cost t) (feed t) (solution t) (position t) (reader t) (tail t)

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  {L : MixedPhysicalSite Key idx n M} {U : MixedPhysicalWeight Key n M}
  (rim : MaterialPhaseCollar L.atlas L.window)
  (G : RegisteredGridSpectrum L U U U 0 Cut)

/-- The actual Hermite requests, the terminal recurrence and both
numerical columns of the native mode all belong to this one spectrum.
The return may use the whole closed receiver ball. -/
theorem SamplingEntry.driven_terminal_room
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (t : Test)
    (cost feed solution : Test → Fin (2*nativeGridFeedbackDepth n r+1+1) → ℝ)
    (position reader tail : Test → ℝ)
    (nc : ∀ i, 0 ≤ cost t i) (nf : ∀ i, 0 ≤ feed t i) (ns : ∀ i, 0 ≤ solution t i)
    (np : 0 ≤ position t) (nr : 0 ≤ reader t) (nt : 0 ≤ tail t)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos)
    (index : Cut → Fin n → ℤ) (fit : 2*materialGridRadius n mesh ≤ L.atlas.radius)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (field : QuarticModeField n M) (y e : ℝ)
    (fine : y ≤ L.exponent) (clock : data.wavelength a = (Real.sqrt (L.amplitude^y))^2)
    (low : 1 ≤ e) (high : e ≤ 2) :
    let geometry : MixedPriceGeometry L.atlas := ⟨L.window,L.closed,L.inside⟩
    let P := samplingAt (q:=q) j dual basis L.atlas geometry plan r
    let visits := 2*nativeGridFeedbackDepth n r+1
    let m := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0
    let K := max 1 (drivenMenuPrice cost feed solution position reader tail)
    let h := L.amplitude^e
    let unit := registeredTerminalDrive (cost t) (feed t)
    let gain := 7*(blockExponent r/5120)
    let rate := registeredTerminalDriveExponent P
    let γ := registeredTerminalLateExponent P visits
    SamplingEntry (q:=q) j dual basis L.atlas geometry rim orders
      (fun l ↦ (loss l).forHermite ids n l) price minimum rawFee metric r plan →
    ∀ (values : Fin (visits+1+1) → ℝ) (injected : Fin (visits+1) → ℝ),
    values 0 = 0 →
    (∀ i : Fin (visits+1), 0 ≤ values i.castSucc+injected i) →
    (∀ i, injected i ≤ feed t i*h^(rate i.val)) →
    (∀ i : Fin (visits+1), values i.succ ≤ cost t i*h^(-P.η)*h^gain*(values i.castSucc+injected i)) →
    let speed := position t * ∑ i, solution t i * (h^(-P.η)*(values i.castSucc+injected i))
    let total := reader t*(2*unit (visits+1)*h^γ + tail t*h^γ)
    G.reads data a →
    data.ModeReady L.chart L.obs L.reference L.σ L.δ m a field →
    (∀ b z, z ∈ L.obs b → NativePacketBound (L.chart b) z (m+2) L.δ
      field.imagField (data.packetValue b z a)) →
    let c := mixedGridCell G.labels a
    let W := fun d ↦ (L.chart (G.origin d)).symm '' closedBall
      (nativeGridCenter (o (G.origin d)) mesh (index d)) (materialGridRadius n mesh)
    let d₀ := (Real.sqrt (L.amplitude^y))^2
    let paid := G.windowPrices data W
    G.body c = physicalGridSourceBody L.atlas L.center L.scale o mesh (G.origin c) (index c) →
    (G.partition c : M → ℝ) = physicalGridMask L.atlas L.center L.scale o mesh (G.origin c) (index c) →
    tsupport field.realField ∪ tsupport field.imagField ⊆ W c →
    (∀ b z, z ∈ L.obs b → (L.chart b).symm z ∈ W c →
      (data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∨
      (data.packetValue b z a = packetTransitionPrice (L.transition m) (m+2)*
        ((max 1 (L.δ/d₀))^(m+2)*((max 1 (d₀/d₀))^(m+3)*speed/d₀)) ∧
       ∀ k ≤ m, data.packetError b z k a =
         packetTransportPrice (L.transition m) k*(max 1 ((L.δ/d₀)^k)*total))) →
    (G.reads paid a ∧ paid.ModeReady L.chart L.obs L.reference L.σ L.δ m a field ∧
      (∀ b z, z ∈ L.obs b → NativePacketBound (L.chart b) z (m+2) L.δ
        field.imagField (paid.packetValue b z a)) ∧
      tsupport field.realField ∪ tsupport field.imagField ⊆ W c) ∧
    G.expandedPacketPrice o mesh index m K paid a := by
  intro geometry P visits m K h unit gain rate γ entry values injected start nonneg source step
    speed total read ready imag c W d₀ paid same actual placed invoice
  have purchase := (SamplingEntry.renewed_hermite (q:=q) j dual basis L.atlas geometry rim
    (loss:=loss) ids t entry).1
  have fees := purchase.driven_room_rates rfl (cost t) (feed t) (solution t) (position t)
    (reader t) (tail t) nc nf ns np nr nt L.amplitude e L.positive L.small low high
    values injected start source step
  let term := fun z ↦ drivenRoomPrice (cost z) (feed z) (solution z) (position z) (reader z) (tail z)
  have funds : (term t:ℝ) ≤ (K:ℝ) := by
    apply NNReal.coe_le_coe.mpr
    have one : term t ≤ ∑ z, term z :=
      Finset.single_le_sum (f:=term) (fun _ _ ↦ bot_le) (Finset.mem_univ t)
    exact one.trans (le_max_right _ _)
  have positive : 0 ≤ speed := by
    have hp : 0 < h := Real.rpow_pos_of_pos L.positive _
    exact mul_nonneg np (Finset.sum_nonneg (fun i _ ↦ mul_nonneg (ns i)
      (mul_nonneg (Real.rpow_nonneg hp.le _) (nonneg i))))
  have motion : speed ≤ (K:ℝ)*L.amplitude^(-(1/64:ℝ)) :=
    fees.1.trans (mul_le_mul_of_nonneg_right funds (Real.rpow_nonneg L.positive.le _))
  have residual : total ≤ (K:ℝ)*L.amplitude^(73/64:ℝ) :=
    fees.2.2.2.trans (mul_le_mul_of_nonneg_right funds (Real.rpow_nonneg L.positive.le _))
  exact G.terminal_room_price o mesh index fit m K data a field y speed total fine clock
    positive fees.2.2.1 motion residual read ready imag same actual placed invoice

#print axioms SamplingEntry.driven_terminal_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
