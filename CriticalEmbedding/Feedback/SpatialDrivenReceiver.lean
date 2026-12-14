import CriticalEmbedding.Feedback.SpatialCollaredPackets
import CriticalEmbedding.Feedback.SpatialDrivenRooms
import CriticalEmbedding.Feedback.SpatialPhysicalCover

/-! For the same terminal recurrence, the original physical positions
and the real strain defect provide the two exceptional columns. The
menu is fixed before the overlap and the chosen drive is read after it.
The motion and error use the same visit balances. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open Coefficients.FlagStarRows.SmallPaths Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

variable {idx M Cut : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]


namespace RegisteredGridSpectrum

variable {q : ℕ} {Test F J : Type*} [Fintype Test]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

variable [Fintype Cut] [DecidableEq Cut]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)

theorem driven_packet_receiver
    (rim : MaterialPhaseCollar site.atlas site.window)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (cost feed solution : Test → Fin (2*nativeGridFeedbackDepth n r+1+1) → ℝ)
    (position reader tail : Test → ℝ)
    (P : PhysicalFeedbackParameters n r)
    (actual : P = samplingAt (q:=q) j dual basis site.atlas ⟨site.window,site.closed,site.inside⟩ plan r)
    (entry : SamplingEntry (q:=q) j dual basis site.atlas ⟨site.window,site.closed,site.inside⟩ rim
      orders (fun l ↦ (loss l).forHermite ids n l) price minimum rawFee metric r plan)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (radial : (mesh:ℝ) = Real.sqrt (site.amplitude^blockExponent r))
    (visible : ∀ b, site.atlas.observationBody b ⊆ site.window b)
    (enter : site.amplitude ≤ (ownerGridEntry site.atlas ⟨site.window,site.closed,site.inside⟩ rim r:ℝ))
    (exponent : site.exponent = blockExponent r+2*P.β)
    (a : Fin G.count) (s : Fin U.weight.count)
    (row : Letter →₀ ℤ)
    (member : (Sum.inl s.val : Letter) ∈ (mixedGridLabel G.labels a).support)
    (primary : ∀ t, cover.primary t = Sum.inl t.val)
    (x : ℝ) (band : x = blockExponent r ∨ x = blockExponent r+2*P.β)
    (d : Pos) (width : (d:ℝ) = Real.sqrt (site.amplitude^x))
    (center : CriticalEmbedding.E n)
    (held : ∀ i, (site.chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (charged : ∀ x ∈ (site.chart (cover.source s)).symm '' cover.body s,
      ‖site.chart (cover.source s) x-center‖ ≤ (d:ℝ)*(2/site.amplitude^P.β)) :
    let m := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0
    let visits := 2*nativeGridFeedbackDepth n r+1
    let K := drivenMenuPrice cost feed solution position reader tail
    let L := site.withMaterialPhases phase wave
    let c := mixedGridCell G.labels a
    let grid := G.origin c
    let observer := site.chart grid
    let origin := nativeGridCenter (o grid) mesh (index c)
    let W := closedBall origin (materialGridRadius n mesh)
    let owner := cover.source s
    let e := site.chart owner
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let A₀ := cmp.choose_spec.2.choose
    let R := 2*(A₀*((2*((n:ℝ)+1))*(mesh:ℝ)))
    let w : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let carrier := materialIntegerPhase row (L.phase owner) (L.wavelength owner)
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let source := fun y ↦ G.partition c (e.symm y)
    let rows := quarticFoldedSourceRows j k k k e e row 0 source
    let principal := integerReturnPrincipal j rows
    let body := observer.symm '' W
    let C := MaterialPhaseCollar.observerFactor (ag:=site.atlas)
      ⟨site.window,site.closed,site.inside⟩ rim m
    G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh grid (index c) →
    (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh grid (index c) →
    (mixedGridLabel G.labels a = row ∨ mixedGridLabel G.labels a = -row) →
    ∃ p ∈ tsupport (G.partition c), p ∈ site.window owner ∧ p ∈ e.symm '' cover.body s ∧
      (∀ A : ℝ, 1 ≤ A → ∀ b : Pos,
        (b:ℝ) = 4*((n:ℝ)+1)*(1+A*(A*2+2))*(mesh:ℝ) →
        RegisteredActualSlotMomentBound site P A x center (e p)) ∧
      (W ⊆ site.obs grid) ∧ (body ⊆ rim.body owner) ∧
      (∀ y ∈ body, e y ∈ ball (e p) R) ∧
      let O := ball (e p) R
      ∀ (t : Test),
      (∀ i, 0 ≤ cost t i) → (∀ i, 0 ≤ feed t i) → (∀ i, 0 ≤ solution t i) →
      0 ≤ position t → 0 ≤ reader t → 0 ≤ tail t →
      ∀ scale : ℝ, 1 ≤ scale → scale ≤ 2 →
      let h := site.amplitude^scale
      let gain := 7*(blockExponent r/5120)
      let rate := registeredTerminalDriveExponent P
      let γ := registeredTerminalLateExponent P visits
      ∀ (values : Fin (visits+1+1) → ℝ) (injected : Fin (visits+1) → ℝ),
      values 0 = 0 →
      (∀ i, injected i ≤ feed t i*h^(rate i.val)) →
      (∀ i : Fin (visits+1), values i.succ ≤ cost t i*h^(-P.η)*h^gain*(values i.castSucc+injected i)) →
      ∀ (field : QuarticModeField n M)
        (_ : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
          𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ field.imagField)
        (speed total : ℝ) (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)),
      0 ≤ total →
      speed ≤ position t * (∑ i, solution t i * (h^(-P.η)*(values i.castSucc+injected i))) →
      total ≤ reader t*(2*values (Fin.last (visits+1))+tail t*h^γ) →
      tsupport field.realField ∪ tsupport field.imagField ⊆ body →
      ForcingJet (m+3) w O O (field.realField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
      ForcingJet (m+3) w O O (field.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
      ContDiffOn ℝ ∞ err O →
      (∀ y ∈ O, ∀ u v, quarticPacketComponent e u v
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference field.realField) y -
          (carrier y * principal u v y).re = err y u v) →
      (∀ ℓ ≤ m, ∀ u v, ForcingJet ℓ w O O (fun y ↦ err y u v) (total*‖u‖*‖v‖)) →
      ∃ data,
      (G.reads data a ∧ data.ModeReady site.chart site.obs site.reference site.σ site.δ m a field ∧
        (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
          field.imagField (data.packetValue b z a)) ∧
        tsupport field.realField ∪ tsupport field.imagField ⊆ observer.symm '' W) ∧
      G.expandedPacketPrice o mesh index m (max 1 (C*K)) data a := by
  intro m visits K L c grid observer origin W owner e cmp A₀ R w carrier k source rows principal body C
    same mask orient
  let Q := cover.inCharts held
  obtain ⟨_,_,_,_,_,_,chart⟩ := cover.inCharts_spec held
  obtain ⟨sameBody,target,enclose⟩ := chart s
  have both : e.symm '' Q.body s = e.symm '' cover.body s := sameBody
  have carried : e.symm '' Q.body s ⊆ site.window owner := by
    rw [both]
    exact held s
  have paidBody := enclose center d _ (Real.rpow_pos_of_pos site.positive P.β) charged
  obtain ⟨p,hp,win,here,moment,observed,sheltered,sample,measure⟩ :=
    collared_packet_receiver j site phase wave G Q rim P o mesh index radial visible enter m K
      exponent a s row member primary x band d width (primaryBallEnvelope n) center
      (primaryBallEnvelope_radius n) paidBody same mask orient target carried
  have live : p ∈ e.symm '' cover.body s := by
    rw [← both]
    exact ⟨e p,here,e.left_inv (site.inside owner win)⟩
  refine ⟨p,hp,win,live,moment,observed,sheltered,sample,?_⟩
  intro O t nc nf ns np nr nt scale low high h gain rate γ values injected start injectBound step
    field imag speed total err nn motion error span realJet imagJet reg defect jets
  have purchase := (SamplingEntry.renewed_hermite (q:=q) j dual basis site.atlas
    ⟨site.window,site.closed,site.inside⟩ rim (loss:=loss) ids t entry).1
  have active : RegisteredHermiteBudget ids 7 (m+3) visits P ((loss r).dimension t)
      ((loss r).exponent t) (orders r).angle (orders r).space (orders r).angle := by
    rw [actual]
    exact purchase
  have fees := active.driven_room_rates rfl (cost t) (feed t) (solution t) (position t)
    (reader t) (tail t) nc nf ns np nr nt site.amplitude scale site.positive site.small
    low high values injected start injectBound step
  let term := fun z ↦ drivenRoomPrice (cost z) (feed z) (solution z) (position z) (reader z) (tail z)
  have funds : (term t:ℝ) ≤ (K:ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.single_le_sum (f:=term) (fun _ _ ↦ bot_le) (Finset.mem_univ t))
  have move : speed ≤ (K:ℝ)*site.amplitude^(-(1/64:ℝ)) :=
    (motion.trans fees.1).trans
      (mul_le_mul_of_nonneg_right funds (Real.rpow_nonneg site.positive.le _))
  have paid : total ≤ (K:ℝ)*site.amplitude^(73/64:ℝ) :=
    ((error.trans fees.2.1).trans fees.2.2.2).trans
      (mul_le_mul_of_nonneg_right funds (Real.rpow_nonneg site.positive.le _))
  exact ⟨measuredOwnerData site G.count m owner body w ((C:ℝ)*speed) ((C:ℝ)*total) carrier principal,
    measure field imag speed total err nn move paid span realJet imagJet reg defect jets⟩

#print axioms driven_packet_receiver
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
