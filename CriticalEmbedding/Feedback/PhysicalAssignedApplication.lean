import CriticalEmbedding.Feedback.PhysicalHaarApplication
import CriticalEmbedding.Feedback.PhysicalMaterialRoom
import CriticalEmbedding.Feedback.PhysicalMaterialGate

/-! Read the registered window at its original radius and price.
The constants for the assigned family use only the material orders, cut
and numerical bounds. The supplied simultaneous angles are retained
when the signed cover and normal chart are installed. -/

noncomputable section
open Set Filter Function Metric MeasureTheory Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open Endpoint.PhysicalAngles Endpoint.SpatialGaussianFamily Endpoint.GaussianPrimary SignedPencils.P04
open scoped NativeRadialOperators
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
private theorem assignedApplicationBorel (k : ℕ) :
    BorelSpace (NativeMarkSource 96 k) := by infer_instance

attribute [local instance 2100] assignedApplicationBorel
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance readingChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance readingChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))


private abbrev sampledShapeAdd (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    AddCommMonoid (StrongDual ℝ V × ChartForm V × ChartForm V × W × W) := by
  letI : AddCommMonoid (StrongDual ℝ V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] ℝ))
  letI : AddCommMonoid (ChartForm V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] StrongDual ℝ V))
  infer_instance

attribute [local instance 2500] sampledShapeAdd

universe uHost uIdx
variable {n k stage depth N : ℕ} {idx : Type uIdx} {M : Type*} {S : Type} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {i : idx}
  {Host : Type uHost}
  {N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ}
  {center : CriticalEmbedding.E n}
local notation "laws" => (nativeRadialLaws (H:=Host) (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
local notation "bodies" => (nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k))
local notation "laws₀" => (fun k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k)))
local notation "bodies₀" => (fun k => nativeRadialBody (nativeSamplingUnitBall k))
attribute [local instance] layoutRadialHaar registered_sheet_haar
variable (P : MaterialHaarRoom
  (nativeRadialLaws (H:=Host) (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
  (nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k)) N₁ center)
local notation "Θ" => (∀ j : Fin P.count, NativeMarkSource 96 (P.arity j))
local notation "Kθ" => (Set.univ.pi (fun j : Fin P.count => bodies (P.sheet j) (P.arity j)))
local notation "sheetLaw₀" => (fun j : Fin P.count => laws (P.sheet j) (P.arity j))
local notation "μ₀" => (Measure.pi sheetLaw₀)
local notation "density₀" => (fun j : Fin P.count => ((∏ b ∈ Finset.univ.erase j,
  laws (P.sheet b) (P.arity b) (bodies (P.sheet b) (P.arity b)))⁻¹).toNNReal)
namespace MaterialHaarRoom

theorem registered_sheet_compact (old : Fin P.count → ℕ)
    (layout : P.arity = fun j => old j+1) :
    ∀ j, IsCompact (bodies (P.sheet j) (P.arity j)) := by
  intro j
  rw [layout]
  exact nativeRadialBody_compact (nativeSamplingUnitBall_compact (old j))

#print axioms registered_sheet_compact

theorem realize_material_room (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    (count q material : ℕ) (grades degrees : Fin depth → ℕ)
    (rank : historyMaterialDepth n q N grades degrees ≤ material)
    (bound δ highSlow : ℝ) (hd : 0 < δ)
    (l : Fin depth) (grade cap L : ℕ)
    (sufficient : max (grades l+q+n+1) (N+3)+degrees l ≤ grade)
    (long : q ≤ degrees l+1) (slots : L ≤ cap)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : N₁.stress = tensor)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : N₁.metric = fun _ => metric)
    (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (c spatial mass initial : ℝ) (hc : 0 < c) (ft : targetFee ≤ initial)
    (angular Rad cost total atom : ℝ) (arityCap : ℕ)
    (old : Fin P.count → ℕ) (bounded : ∀ j, old j ≤ arityCap)
    (layout : P.arity = fun j => old j+1)
    (radius value right : ℝ) (capRadius : P.samplingRadius ≤ radius)
    (gaussian : P.PolynomialGaussianBounds radius c value) (beta : P.registeredRight right)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (rangeCut : ∀ x, cut x ∈ Icc (0:ℝ) 1) :
    let buy := physical_material_room.{uHost,uIdx} (M:=M) (Vg:=S) («ι»:=idx) (qFrame:=k)
      par positive count q N material grades degrees rank bound δ highSlow hd
    let R₀ := buy.choose l
    let floor := Real.exp (-((bound*bound)*((count:ℝ)/δ)))
    let J := grades l
    let degree := degrees l
    let h := site.amplitude
    let t := 33*h^(blockExponent stage/2-blockExponent stage/640)
    h ≤ (material_radius_entry stage).choose.val → h ≤ buy.choose_spec.2.choose.val →
    PreparedLayout.{uIdx,0} (M:=M) (Y:=fun k => NativeMarkSource 96 (k+1))
      laws₀ bodies₀ par depth count arityCap q mass c hc J N degree tensor
      initial floor R₀ angular spatial Rad cost total atom →
    ∀ (u : Pos), (u:ℝ) = t/128 →
    ∀ ρ : ℝ, ρ = t/4 →
    P.window = ball center t →
    closedBall center (2*ρ) ⊆ CenteredGaussianMenu.sourceInterior site i →
    ball center ρ ⊆ site.obs i →
    (∀ j ≤ material, PurchasedNormalRowBounds N₁ metric j P.window
      (min t (1/2)) rowFee inverseFee) →
    ∀ (a : ℕ), a ≤ count → ∀ labels : Fin a ≃ Fin P.count,
    let raw := P.originalTemplate labels
    (∀ z ∈ ball center ρ, ‖raw z‖ ≤ bound) →
    (∀ z ∈ ball center ρ, ∀ b : Fin a, ∀ x : X, ‖x‖ = 1 →
      let p := raw z b
      ∃ j, δ ≤ inner ℝ (p.2.1 (p.1 j)) x) →
    WeightedJetBound material u (ball center ρ) raw highSlow →
    ∀ angularDegree : ℕ, (∀ j ≤ material, P.FrozenAngularJets (angularDegree+1+j) angular) →
    (∀ Z ⊆ P.window, P.JointCoefficientPrice material u Z spatial) →
    tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' closedBall center (4*(u:ℝ)) →
    WeightedJetBound (N+3) u univ cut cutFee →
    WeightedJetBound (J+1) u univ cut cost →
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h l.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h l.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let r : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (J+q+n+1) (N+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let ratio := historyPurchaseRatio tensor degree m count c spatial R₀ mass initial floor hc
    let error := bandContinuumFee tensor c spatial R₀ mass C hc fee degree J q count cost +
      (count:ℝ) * (mass * total)
    let bill := jointNormalCost tensor atlas win k N J q degree count c spatial R₀ mass initial floor hc
      rowFee inverseFee cutFee
    (d:ℝ)/(w:ℝ) ≤ ratio →
    P.samplingRadius ≤ Rad*h^par.β →
    let sites := physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) r
    ∀ node : Fin P.count → ↥sites → Fin L → Kθ,
    (∀ (j : Fin P.count) (a : ↥sites) (b : Fin L), SpectralSeparated
      ((P.original j).ratioAtShift (physicalLatticeSite (r:ℝ) a.val)
        (P.samplingRadius • (node j a b).val j)) (h^par.η)) →
    ∃ window : P.window = ball center (128*(u:ℝ)),
    let R := N₁.assignedNormalChart center u (assigned_material_inside P u window)
    let sub := subset_closure.trans (P.assigned_buffer R u rfl window)
    let compact := P.registered_sheet_compact old layout
    ∃ sign : ∀ z ∈ R.domain, ∀ x : X, x ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) x,
    let A := P.assignedCover R rfl rfl rfl rfl sub compact sign
    ∃ G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count),
    ∃ pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a),
    ∃ single : ∀ j, (G.menu j).size = 1,
      G.labels = P.assignedLabels R rfl rfl rfl rfl sub compact sign ∧
      G.law₀ = compactMaterialHaar Kθ μ₀ ∧ G.order = m+degree ∧
      (∀ j, G.jacobian j = (fun _ => 1) ∧ G.weights j = (fun _ _ => density₀ j)) ∧
      (d:ℝ)*(2/h^par.β) ≤ u ∧
      (∀ j, (d:ℝ) ≤ (G.plan j).cap) ∧
      (∀ j, tsupport (flightWindow center u) ⊆ (G.plan j).tube.centerWindow) ∧
      (∀ j, (G.menu j).grade = fun _ => 0) ∧
      (∀ j, (G.menu j).multi = fun _ _ => 0) ∧
      (∀ j, (G.menu j).cutoff = physicalGroundCutoff n) ∧
      (∀ j, G.radius j d = h^par.β) ∧
      ∀ T : Tensor, Priced site T grade w targetFee →
      P.SampledHaarRoom R A G pol par atlas win T N J q degree count cap L u v d r
        C bill error value angular right c atom mask cut single node := by
  intro buy R₀ floor J degree h t gate low budget u width ρ radial window collar seen rows
    a size labels raw boundedRaw visible jets angularDegree frozen joint support cutN cutJ
    v w d r m C fee ratio error bill narrow scale sites node separated
  have hp : 0 < h := site.positive
  obtain ⟨small,tiny,_⟩ := (material_radius_entry stage).choose_spec h hp gate
  obtain ⟨registered,active,buffer,observed,paid⟩ :=
    registered_material_rows N₁ metric material center t ρ rowFee inverseFee P.window
      (ball center ρ) (CenteredGaussianMenu.sourceInterior site i) (site.obs i)
      u width tiny window radial rfl collar seen rows
  rw [active] at boundedRaw visible jets
  refine ⟨registered,?_⟩
  intro R sub compact
  obtain ⟨sign,G,pol,geo,_,high,card,dw,wv,one,vu,flight,stressR,metricR,_,source,
    outer,innerBand,invoice,compactDomain,inside,names,law,order,live,plateau,guard,weight,
    coefficient,localJets,angularJets,data⟩ :=
    buy.choose_spec.2.choose_spec site i small low u width l w d rfl rfl
      N₁ Host laws bodies center P compact registered buffer metric fixed rowFee inverseFee paid
      a size labels boundedRaw visible jets angularDegree angular spatial frozen joint
  refine ⟨sign,?_⟩
  intro A
  have single : ∀ j, (G.menu j).size = 1 := fun j => (data j).2.2.2.2.2.2.2.1
  refine ⟨G,pol,single,names,law,order,?_,flight,(fun j => (data j).2.1.symm.le),?_,
    (fun j => (data j).2.2.2.2.2.2.2.2.1), (fun j => (data j).2.2.2.2.2.2.2.2.2.1),
    (fun j => (data j).2.2.2.2.2.2.2.2.2.2.1), (fun j => (data j).2.2.1),?_⟩
  · intro j
    obtain ⟨_,_,_,_,_,jac,weights,_⟩ := data j
    exact ⟨jac,weights⟩
  · intro j
    rw [flight_window_support]
    exact innerBand.trans (data j).1
  have jac : ∀ j, ∀ x ∈ R.domain, G.jacobian j x = 1 := by
    intro j x _
    rw [(data j).2.2.2.2.2.1]
  have weights : ∀ j, ∀ x ∈ R.domain, ∀ θ : Kθ, G.weights j x θ = density₀ j := by
    intro j x _ θ
    rw [(data j).2.2.2.2.2.2.1]
  intro T priced
  exact P.realize_haar_room R A G pol par enough positive small l tensor (stressR.trans stress)
    atlas win sameAtlas sameWindow T J q degree grade (m+degree) count cap L u sufficient long high
    card slots observed source metric (fun z _ => congrFun metricR z) rowFee inverseFee cutFee
    targetFee ni c spatial R₀ mass initial floor hc ft invoice mask reg support outer innerBand
    cut agree smooth cutN law angular Rad cost total atom arityCap old bounded layout budget width
    compactDomain inside guard (assignedGate center u) live plateau (fun j => (data j).2.2.2.1)
    jac weights (fun j θ z _ b => (data j).2.2.2.2.2.2.2.2.2.2.2.2 θ z b)
    single (fun j => (data j).2.2.2.2.2.2.2.2.2.2.1)
    (fun j => (data j).2.2.2.2.2.2.2.2.1) (fun j => (data j).2.2.2.2.2.2.2.2.2.1)
    (fun j => (data j).2.2.2.2.1) geo radius value right capRadius gaussian beta weight cutJ
    rangeCut dw wv one vu flight narrow priced (fun j => (data j).2.1.symm.le) scale
    (fun j => (data j).2.2.2.2.2.2.2.2.2.2.2.1) (fun j => (data j).2.2.1)
    (fun j => (coefficient j).1) (fun j => (coefficient j).2)
    localJets angularJets node separated

#print axioms realize_material_room

end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
