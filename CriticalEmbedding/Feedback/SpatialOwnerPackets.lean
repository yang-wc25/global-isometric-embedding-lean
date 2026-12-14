import CriticalEmbedding.Feedback.SpatialOwnerSample
import CriticalEmbedding.Feedback.SpatialChargedOwner
import CriticalEmbedding.Feedback.SpatialQuadraticFamilies

/-! One sampled primary, the original folded source and the measured
quadratures of its double. Both orientations use the same positive
representative. The clock is the original squared width. -/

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

variable [Fintype Cut] [DecidableEq Cut]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)

/-- Select the same contact used by the measured strain producer.
After the contact, its actual fields and real defect give every
hypothesis of the ordinary branch of the quadratic solve. -/
theorem charged_double_receiver
    {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (radial : (mesh:ℝ) = Real.sqrt (site.amplitude^blockExponent r))
    (fit : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (visible : ∀ b, site.atlas.observationBody b ⊆ site.window b)
    (tiny : site.amplitude ≤ (ownerSampleEntry site.atlas ⟨site.window,site.closed,site.inside⟩ r:ℝ))
    (named : U.label = sampledPrimaryLabel)
    (m : ℕ) (K : ℝ≥0) (exponent : site.exponent = blockExponent r+2*P.β)
    (a : Fin G.count) (s : Fin U.weight.count)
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
    let row := sampledDoubleRow s
    let carrier := materialIntegerPhase row (L.phase owner) (L.wavelength owner)
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let source := fun y ↦ G.partition c (e.symm y)
    let rows := quarticFoldedSourceRows j k k k e e row 0 source
    let principal := integerReturnPrincipal j rows
    let body := site.window owner ∩ observer.symm '' W
    G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh grid (index c) →
    (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh grid (index c) →
    (mixedGridLabel G.labels a = row ∨ mixedGridLabel G.labels a = -row) →
    cover.body s ⊆ e.target → e.symm '' cover.body s ⊆ site.window owner →
    ∃ p ∈ tsupport (G.partition c), p ∈ site.window owner ∧ e p ∈ cover.body s ∧
      (∀ A : ℝ, 1 ≤ A → ∀ b : Pos,
        (b:ℝ) = 4*((n:ℝ)+1)*(1+A*(A*2+2))*(mesh:ℝ) →
        RegisteredActualSlotMomentBound site P A x center (e p)) ∧
      let O := ball (e p) R
      ∀ (field : QuarticModeField n M)
        (_ : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
          𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ field.imagField)
        (speed total : ℝ) (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)),
      let data := measuredOwnerData site G.count m owner body w speed total carrier principal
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
      G.expandedPacketPrice o mesh index m K data a := by
  intro L c grid observer origin W owner e cmp A₀ R w row carrier k source rows principal body
    same mask orient target carried
  have member : (Sum.inl s.val : Letter) ∈ (mixedGridLabel G.labels a).support := by
    apply Finsupp.mem_support_iff.mpr
    rcases orient with plus | minus
    · rw [plus]
      simp [row,sampledDoubleRow]
    · rw [minus]
      simp [row,sampledDoubleRow]
  obtain ⟨p,hp,win,here,sample,moment⟩ :=
    charged_owner_sample site phase wave G cover P o mesh index radial fit visible tiny a s
      primary x band d width χ center support placed same mask member target carried
  refine ⟨p,hp,win,here,moment,?_⟩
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
  have name (i) : U.label i = Finsupp.single (Sum.inl i.val) 1 := congrFun named i
  exact charged_owner_mode j site phase wave G cover a s o mesh index fit name primary
    field imag m K w speed total wide small nn motion residual err isOpen_ball reg
    same mask orient target carried span (fun y hy ↦ (sample y hy.2).2)
    realJet imagJet defect jets

#print axioms charged_double_receiver
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
