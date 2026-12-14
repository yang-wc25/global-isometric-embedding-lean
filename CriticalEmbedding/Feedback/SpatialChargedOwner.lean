import CriticalEmbedding.Feedback.SpatialOwnerRoom
import CriticalEmbedding.Feedback.SpatialMeasuredMode
import CriticalEmbedding.Feedback.SpatialTerminalRooms

/-! Consume both measured fields of the actual ordinary double. Its
owner and the registered grid observer can be different charts. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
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

/-- Use the measured real strain and both jets at width w, where the
terminal construction takes w to be the square of its Gaussian width.
Keep the original carrier and its grid partition in the owner chart. -/
theorem charged_owner_mode (a : Fin G.count) (s : Fin U.weight.count)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (fit : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (named : ∀ t, U.label t = Finsupp.single (Sum.inl t.val) 1)
    (primary : ∀ t, cover.primary t = Sum.inl t.val)
    (field : QuarticModeField n M)
    (imag : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
      𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ field.imagField)
    (m : ℕ) (unitCost : ℝ≥0) (w : Pos) (speed total : ℝ)
    (wide : site.δ ≤ (w:ℝ)) (small : (w:ℝ) ≤ 1) (nn : 0 ≤ total)
    (motion : speed ≤ (unitCost:ℝ)*site.amplitude^(-(1/64:ℝ)))
    (residual : total ≤ (unitCost:ℝ)*site.amplitude^(73/64:ℝ))
    (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    {O : Set (CriticalEmbedding.E n)} (opened : IsOpen O)
    (regular : ContDiffOn ℝ ∞ err O) :
    let L := site.withMaterialPhases phase wave
    let c := mixedGridCell G.labels a
    let observer := site.chart (G.origin c)
    let ball := closedBall (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh)
    let owner := cover.source s
    let e := site.chart owner
    let body := site.window owner ∩ observer.symm '' ball
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let row := Finsupp.single (Sum.inl s.val : Letter) (2:ℤ)
    let carrier := materialIntegerPhase row (L.phase owner) (L.wavelength owner)
    let source := fun y ↦ G.partition c (e.symm y)
    let rows := quarticFoldedSourceRows j k k k e e row 0 source
    let principal := integerReturnPrincipal j rows
    let data := measuredOwnerData site G.count m owner body w speed total carrier principal
    G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c) →
    (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c) →
    (mixedGridLabel G.labels a = row ∨ mixedGridLabel G.labels a = -row) →
    cover.body s ⊆ e.target → e.symm '' cover.body s ⊆ site.window owner →
    tsupport field.realField ∪ tsupport field.imagField ⊆ body →
    (∀ x ∈ body, e x ∈ O) →
    ForcingJet (m+3) w O O (field.realField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
    ForcingJet (m+3) w O O (field.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
    (∀ y ∈ O, ∀ u v, quarticPacketComponent e u v
      (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference field.realField) y -
        (carrier y * principal u v y).re = err y u v) →
    (∀ ℓ ≤ m, ∀ u v, ForcingJet ℓ w O O (fun y ↦ err y u v) (total*‖u‖*‖v‖)) →
    (G.reads data a ∧
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a field ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
        field.imagField (data.packetValue b z a)) ∧
      tsupport field.realField ∪ tsupport field.imagField ⊆ observer.symm '' ball) ∧
    G.expandedPacketPrice o mesh index m unitCost data a := by
  classical
  intro L c observer ball owner e body k row carrier source rows principal data
    same mask orient target carried placed sample realJet imagJet defect jets
  obtain ⟨present,inChart,closed,caught⟩ := G.selected_receiver o mesh index fit a same mask
  have unit (z) : carrier z ≠ 0 :=
    norm_ne_zero_iff.mp ((materialIntegerPhase_unit row (L.phase owner)
      (L.wavelength owner) z).trans_ne one_ne_zero)
  have support := owner_double_exterior j site phase wave G cover s c ball primary carried caught
  have exterior (y) (hy : y ∈ e.target) (out : e.symm y ∉ body) : ∀ u v, principal u v y = 0 := by
    apply support y hy
    rintro ⟨x,hx,rfl⟩
    have dom : x ∈ e.source := site.inside owner hx.1
    exact out (by rw [e.left_inv dom]; exact hx)
  have reads : G.reads data a := quadratic_double_principal site phase wave G cover named
    a s j e.target source orient (subset_inter target target) (fun _ _ ↦ rfl)
  obtain ⟨ready,second⟩ := measured_owner_mode site a m owner body w small nn carrier principal
    unit field imag ((site.closed owner).inter closed) placed inter_subset_left err opened regular
    sample exterior realJet imagJet defect jets
  refine ⟨⟨reads,ready,second,placed.trans inter_subset_right⟩,
    (w:ℝ),speed,total,rfl,wide,realJet.budget.2.1,nn,motion,residual,?_⟩
  intro b z _
  by_cases hit : (site.chart b).symm z ∈ body
  · have location : observer ((site.chart b).symm z) ∈ ball := by
      obtain ⟨y,hy,eq⟩ := hit.2
      rw [← eq,observer.right_inv (inChart hy)]
      exact hy
    right
    refine ⟨present,location,?_,fun _ _ ↦ if_pos hit⟩
    rw [div_self w.property.ne',max_self,one_pow,one_mul]
    exact if_pos hit
  · exact Or.inl ⟨if_neg hit,fun _ _ ↦ if_neg hit⟩

#print axioms charged_owner_mode
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
