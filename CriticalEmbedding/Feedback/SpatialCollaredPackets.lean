import CriticalEmbedding.Feedback.SpatialOwnerSample
import CriticalEmbedding.Feedback.SpatialRoomPrincipal
import CriticalEmbedding.Feedback.SpatialCollaredMode
import CriticalEmbedding.Feedback.SpatialQuadraticFamilies

/-! The whole receiver is paid on the primary collar. The original
window contains a contact point and need not contain the receiver.
The same physical fields and price columns return to the original site. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

variable {idx M Cut : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

namespace RegisteredGridSpectrum

def ownerGridEntry (ag : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry ag)
    (rim : MaterialPhaseCollar ag win.window) (r : ℕ) : Pos :=
  let diameterFee := 2*(Real.sqrt (n:ℝ)+1)
  let eps := min ag.radius (rim.radius:ℝ)
  let tiny := ownerSampleEntry ag win r
  ⟨min (tiny:ℝ) (fixedSourceThreshold diameterFee (blockExponent r*(1/2)) eps),
    lt_min tiny.2 (fixedSourceThreshold_spec (show 0 ≤ diameterFee by unfold diameterFee; positivity)
      (mul_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1/2))
      (lt_min ag.radius_pos rim.radius.2)).1⟩

/-- One atlas threshold pays the chart motion to the sample and the
two diameters, before the owner or the grid center is known. -/
theorem ownerGridEntry_spec (ag : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry ag)
    (rim : MaterialPhaseCollar ag win.window) (r : ℕ) {h : ℝ} (hp : 0 < h)
    (mesh : Pos) (radial : (mesh:ℝ) = Real.sqrt (h^blockExponent r))
    (tiny : h ≤ (ownerGridEntry ag win rim r:ℝ)) :
    h ≤ (ownerSampleEntry ag win r:ℝ) ∧
      2*materialGridRadius n mesh ≤ ag.radius ∧ 2*materialGridRadius n mesh ≤ rim.radius := by
  let factor := 2*(Real.sqrt (n:ℝ)+1)
  have fee : 0 ≤ factor := by unfold factor; positivity
  have safety := fixedSourceThreshold_spec fee
    (mul_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1/2))
    (lt_min ag.radius_pos rim.radius.2)
  have paid := safety.2.2 h 1 hp (tiny.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl factor fee le_rfl
  rw [one_mul,pow_one,Real.rpow_mul hp.le,← Real.sqrt_eq_rpow,mul_comm] at paid
  refine ⟨tiny.trans (min_le_left _ _),?_⟩
  rw [materialGridRadius,← mul_assoc,radial]
  exact le_min_iff.mp paid

#print axioms ownerGridEntry_spec

variable [Fintype Cut] [DecidableEq Cut]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)

/-- Select the same contact used by the measured strain producer.
With that contact, the two actual fields and their measured defect
work in either exceptional branch of the quadratic solve. -/
theorem collared_packet_receiver
    (rim : MaterialPhaseCollar site.atlas site.window)
    {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (radial : (mesh:ℝ) = Real.sqrt (site.amplitude^blockExponent r))
    (visible : ∀ b, site.atlas.observationBody b ⊆ site.window b)
    (enter : site.amplitude ≤ (ownerGridEntry site.atlas ⟨site.window,site.closed,site.inside⟩ rim r:ℝ))
    (m : ℕ) (K : ℝ≥0) (exponent : site.exponent = blockExponent r+2*P.β)
    (a : Fin G.count) (s : Fin U.weight.count)
    (row : Letter →₀ ℤ)
    (member : (Sum.inl s.val : Letter) ∈ (mixedGridLabel G.labels a).support)
    (primary : ∀ t, cover.primary t = Sum.inl t.val)
    (x : ℝ) (band : x = blockExponent r ∨ x = blockExponent r+2*P.β)
    (d : Pos) (width : (d:ℝ) = Real.sqrt (site.amplitude^x))
    (χ : CriticalEmbedding.E n → ℝ) (center : CriticalEmbedding.E n)
    (support : ∀ y ∈ tsupport χ, ∀ j, |y j| ≤ 2)
    (placed : cover.body s ⊆ primaryCutoffBody (fun y ↦ χ (site.amplitude^P.β • y)) center d) :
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
    cover.body s ⊆ e.target → e.symm '' cover.body s ⊆ site.window owner →
    ∃ p ∈ tsupport (G.partition c), p ∈ site.window owner ∧ e p ∈ cover.body s ∧
      (∀ A : ℝ, 1 ≤ A → ∀ b : Pos,
        (b:ℝ) = 4*((n:ℝ)+1)*(1+A*(A*2+2))*(mesh:ℝ) →
        RegisteredActualSlotMomentBound site P A x center (e p)) ∧
      (W ⊆ site.obs grid) ∧ (body ⊆ rim.body owner) ∧
      (∀ y ∈ body, e y ∈ ball (e p) R) ∧
      let O := ball (e p) R
      ∀ (field : QuarticModeField n M)
        (_ : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
          𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ field.imagField)
        (speed total : ℝ) (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)),
      let data := measuredOwnerData site G.count m owner body w ((C:ℝ)*speed) ((C:ℝ)*total) carrier principal
      0 ≤ total → speed ≤ (K:ℝ)*site.amplitude^(-(1/64:ℝ)) →
      total ≤ (K:ℝ)*site.amplitude^(73/64:ℝ) →
      tsupport field.realField ∪ tsupport field.imagField ⊆ body →
      ForcingJet (m+3) w O O (field.realField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
      ForcingJet (m+3) w O O (field.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
      ContDiffOn ℝ ∞ err O →
      (∀ y ∈ O, ∀ u v, quarticPacketComponent e u v
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference field.realField) y -
          (carrier y * principal u v y).re = err y u v) →
      (∀ ℓ ≤ m, ∀ u v, ForcingJet ℓ w O O (fun y ↦ err y u v) (total*‖u‖*‖v‖)) →
      (G.reads data a ∧ data.ModeReady site.chart site.obs site.reference site.σ site.δ m a field ∧
        (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
          field.imagField (data.packetValue b z a)) ∧
        tsupport field.realField ∪ tsupport field.imagField ⊆ observer.symm '' W) ∧
      G.expandedPacketPrice o mesh index m (max 1 (C*K)) data a := by
  intro L c grid observer origin W owner e cmp A₀ R w carrier k source rows principal body C
    same mask orient target carried
  obtain ⟨tiny,fit,reach⟩ := ownerGridEntry_spec site.atlas
    ⟨site.window,site.closed,site.inside⟩ rim r site.positive mesh radial enter
  obtain ⟨p,hp,win,here,sample,moment⟩ :=
    charged_owner_sample site phase wave G cover P o mesh index radial fit visible tiny a s
      primary x band d width χ center support placed same mask member target carried
  obtain ⟨present,inChart,closed,caught⟩ := G.selected_receiver o mesh index fit a same mask
  have active : (physicalGridSourceBody site.atlas site.center site.scale o mesh grid (index c)).Nonempty := by
    have pMask := hp
    rw [mask] at pMask
    exact ⟨observer p,p,pMask,rfl⟩
  have observed := physicalGrid_closedBall_observed site o mesh grid (index c) active fit
  have sheltered : body ⊆ rim.body owner := by
    have live : p ∈ observer.symm '' W := caught hp
    obtain ⟨v,hv,back⟩ := live
    have contact : observer.symm v ∈ site.window owner := by rw [back]; exact win
    rintro _ ⟨y,hy,rfl⟩
    have dist0 : dist origin v ≤ materialGridRadius n mesh := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hv
    have step := (dist_triangle y origin v).trans
      (add_le_add (Metric.mem_closedBall.mp hy) dist0)
    rw [← two_mul] at step
    exact interior_subset (rim.reach site.center site.scale site.smallScale owner grid v (observed hv)
      contact y (step.trans reach)).2
  refine ⟨p,hp,win,here,moment,observed,sheltered,fun y hy ↦ (sample y hy).2,?_⟩
  intro O field imag speed total err data nn motion residual span realJet imagJet reg defect jets
  have clock : (w:ℝ) = site.amplitude^x := by
    change (d:ℝ)^2 = _
    rw [width,Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
  have bounds : 0 ≤ x ∧ x ≤ site.exponent := by
    rw [exponent]
    rcases band with first | last
    · rw [first]
      exact ⟨(blockExponent_pos r).le,le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)⟩
    · rw [last]
      exact ⟨add_nonneg (blockExponent_pos r).le (mul_nonneg (by norm_num) P.beta_pos.le),le_rfl⟩
  have wide : site.δ ≤ (w:ℝ) := by
    rw [clock]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small bounds.2
  have small : (w:ℝ) ≤ 1 := by
    rw [clock]
    exact Real.rpow_le_one site.positive.le site.small bounds.1

  have unit (z) : carrier z ≠ 0 :=
    norm_ne_zero_iff.mp ((materialIntegerPhase_unit row (L.phase owner)
      (L.wavelength owner) z).trans_ne one_ne_zero)
  have inside : body ⊆ e.source := fun _ hy ↦ rim.inChart owner (sheltered hy)
  obtain ⟨exterior,interpret⟩ :=
    signed_receiver_principal j site phase wave G a owner row orient body caught inside
  have reads : G.reads data a := interpret
  obtain ⟨ready,second⟩ := measured_collared_mode site rim a m owner body w small nn
    carrier principal unit field imag closed span sheltered err isOpen_ball reg
    (fun y hy ↦ (sample y hy).2) exterior realJet imagJet defect jets
  have raw (A y : ℝ) (bound : A ≤ (K:ℝ)*site.amplitude^y) :
      (C:ℝ)*A ≤ ((max 1 (C*K) : ℝ≥0):ℝ)*site.amplitude^y := by
    have enlarged : (C:ℝ)*(K:ℝ) ≤ ((max 1 (C*K) : ℝ≥0):ℝ) :=
      NNReal.coe_le_coe.mpr (le_max_right (1:ℝ≥0) (C*K))
    refine (mul_le_mul_of_nonneg_left bound C.2).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right enlarged (Real.rpow_nonneg site.positive.le _)
  refine ⟨⟨reads,ready,second,span⟩,(w:ℝ),(C:ℝ)*speed,(C:ℝ)*total,rfl,wide,
    mul_nonneg C.2 realJet.budget.2.1,mul_nonneg C.2 nn,raw _ _ motion,raw _ _ residual,?_⟩
  intro b z _
  by_cases hit : (site.chart b).symm z ∈ body
  · have location : observer ((site.chart b).symm z) ∈ W := by
      obtain ⟨u,hu,back⟩ := hit
      rw [← back,observer.right_inv (inChart hu)]
      exact hu
    right
    refine ⟨present,location,?_,fun _ _ ↦ if_pos hit⟩
    rw [div_self w.property.ne',max_self,one_pow,one_mul]
    exact if_pos hit
  · exact Or.inl ⟨if_neg hit,fun _ _ ↦ if_neg hit⟩

#print axioms collared_packet_receiver
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
