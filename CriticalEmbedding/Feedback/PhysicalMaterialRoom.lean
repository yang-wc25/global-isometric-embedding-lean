import CriticalEmbedding.Feedback.PhysicalAllocatedChart
import CriticalEmbedding.Feedback.PhysicalAssignedFamily
import CriticalEmbedding.Feedback.PhysicalAssignedPurchase
import CriticalEmbedding.Feedback.PhysicalMaterialProjection

/-! Realize the common chart, signed family and all labelled readers
from the one registered material purchase. The fixed depth, fees and
entry are chosen before the state or the owner's material host. All
offsets, projections and jet estimates below use those same data. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

noncomputable section

open Set Metric Filter Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Installation Convergence
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open _root_.CriticalEmbedding.Endpoint.PhysicalAngles

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]

local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
universe uHost uIdx
variable {«ι» : Type uIdx} [Fintype «ι»]

open _root_.CriticalEmbedding.Feedback
namespace MaterialHaarRoom


theorem assigned_material_inside {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)} {y : Model}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ}
    (P : MaterialHaarRoom μ body N y) (u : Pos)
    (window : P.window = ball y (128*(u:ℝ))) :
    ball y (32*(u:ℝ)) ⊆ N.domain := by
  refine Subset.trans ?_ P.inDomain
  rw [window]
  exact ball_subset_ball (by linarith only [u.property])

#print axioms assigned_material_inside

theorem physical_material_room {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (count q N₀ material : ℕ) (grade degree : Fin levels → ℕ)
    (rank : historyMaterialDepth n q N₀ grade degree ≤ material)
    (cap δ highSlow : ℝ) (hd : 0 < δ) :
    ∃ fee : Fin levels → ℝ, (∀ t, 0 ≤ fee t) ∧
    ∃ limit : Pos, ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»),
      let h := site.amplitude
      let e := blockExponent stage
      h ≤ 1 → h ≤ (limit:ℝ) →
      ∀ (u : Pos), (u:ℝ) = 33*h^(e/2-e/640)/128 →
      ∀ (t : Fin levels) (v d : Pos), (v:ℝ) = bandWidth par levels h t.val →
      (d:ℝ) = bandWidth par levels h (t.val+1) →
      ∀ (N : NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ)
        (H : Type uHost) (μ : H → ∀ k, Measure (NativeMarkSource 96 k))
        (body : H → ∀ k, Set (NativeMarkSource 96 k))
        (y : Model) (P : MaterialHaarRoom μ body N y)
        [haar : ∀ j, (μ (P.sheet j) (P.arity j)).IsAddHaarMeasure]
        (compact : ∀ j, IsCompact (body (P.sheet j) (P.arity j)))
        (window : P.window = ball y (128*(u:ℝ)))
        (collar : closedBall y (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
        (metric : Vg ≃L[ℝ] StrongDual ℝ Vg) (fixed : N.metric = fun _ => metric)
        (rowFee inverseFee : ℝ),
      (∀ j ≤ material, PurchasedNormalRowBounds N metric j P.window
        (128*(u:ℝ)) rowFee inverseFee) →
      let active := ball y (32*(u:ℝ))
      ∀ (m : ℕ) (_ : m ≤ count) (slots : Fin m ≃ Fin P.count),
      let raw := P.originalTemplate slots
      (∀ z ∈ active, ‖raw z‖ ≤ cap) →
      (∀ z ∈ active, ∀ a : Fin m, ∀ x : Model, ‖x‖ = 1 →
        let p := raw z a
        ∃ j, δ ≤ inner ℝ (p.2.1 (p.1 j)) x) →
      WeightedJetBound material u active raw highSlow →
      ∀ (degrees : ℕ) (angular spatial : ℝ),
      (∀ l ≤ material, P.FrozenAngularJets (degrees+1+l) angular) →
      (∀ Z ⊆ P.window, P.JointCoefficientPrice material u Z spatial) →
      let D₀ := N.assignedNormalChart y u (assigned_material_inside P u window)
      let sampling := grade t+q+n+1
      let order := max sampling (N₀+3) + degree t
      let laws := fun j : Fin P.count => μ (P.sheet j) (P.arity j)
      let bodies := fun j : Fin P.count => body (P.sheet j) (P.arity j)
      let K := Set.univ.pi bodies
      let mass := fun j => ((∏ b ∈ Finset.univ.erase j, laws b (bodies b))⁻¹).toNNReal
      let gate := assignedGate y u
      let sub := subset_closure.trans (P.assigned_buffer D₀ u rfl window)
      ∃ sign : ∀ z ∈ active, ∀ x : Model, x ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) x,
      let A := P.assignedCover D₀ rfl rfl rfl rfl sub compact sign
      ∃ G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count),
      ∃ pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a),
      ∃ geo : ∀ j, G.SelectedLabelGeometry j,
        order ≤ material ∧ N₀+3 ≤ order ∧ P.count ≤ count ∧
        (d:ℝ) ≤ v ∧ (v:ℝ) ≤ Real.sqrt (h^e) ∧ Real.sqrt (h^e) ≤ 1 ∧
        Real.sqrt (h^e) ≤ (u:ℝ) ∧ (d:ℝ)*(2/h^par.β) ≤ u ∧
        D₀.stress = N.stress ∧ D₀.metric = (fun _ => metric) ∧
        D₀.domain = active ∧ D₀.domain ⊆ CenteredGaussianMenu.sourceInterior site i ∧
        D₀.support = closedBall y (8*(u:ℝ)) ∧ closedBall y (16*(u:ℝ)) ⊆ D₀.domain ∧
        PurchasedNormalRowBounds D₀ metric order D₀.domain (128*(u:ℝ)) rowFee inverseFee ∧
        IsCompact (closure D₀.domain) ∧ closure D₀.domain ⊆ (site.chart i).target ∧
        G.labels = P.assignedLabels D₀ rfl rfl rfl rfl sub compact sign ∧
        G.law₀ = compactMaterialHaar K (Measure.pi laws) ∧ G.order = order ∧
        tsupport gate ⊆ P.window ∧
        (∀ x ∈ closure D₀.domain, gate =ᶠ[𝓝 x] fun _ => 1) ∧
        (∀ (z : D₀.domain) b, (A z).guard b = 1) ∧
        (∀ (z : D₀.domain) b l, ((A z).menu b).positiveWeight l ∈
          Icc (Real.exp (-((cap*cap)*((count:ℝ)/δ)))) (count:ℝ)) ∧
        (∀ j, ForcingJet order v D₀.domain D₀.domain (geo j).offset (fee t) ∧
          ForcingJet order v D₀.domain D₀.domain (geo j).response (fee t)) ∧
        P.JointCoefficientPrice order v D₀.domain spatial ∧
        P.FrozenAngularJets sampling angular ∧
        ∀ j, D₀.domain ⊆ (G.plan j).tube.centerWindow ∧ (G.plan j).cap = (d:ℝ) ∧
          G.radius j d = h^par.β ∧ G.centers j = closure D₀.domain ∧
          G.transport j = ContinuousLinearEquiv.refl ℝ _ ∧
          G.jacobian j = (fun _ => 1) ∧ G.weights j = (fun _ _ => mass j) ∧
          (G.menu j).size = 1 ∧ (G.menu j).grade = (fun _ => 0) ∧
          (G.menu j).multi = (fun _ _ => 0) ∧ (G.menu j).cutoff = physicalGroundCutoff n ∧
          (G.menu j).coordinate = (fun b => (ContinuousLinearMap.proj b).comp
            (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) ∧
          ∀ θ : K, ∀ z : Model, ∀ r : ℝ,
            (G.menu j).mark θ (r,z) = repeatGroundCoefficient (G.menu j).size
              (P.sheetPolynomial j (gate z) (z,(P.original j).offset z + P.samplingRadius • θ.val j) r) := by
  obtain ⟨fee,nn,readLimit,read⟩ :=
    assigned_band_prices.{uHost,uIdx} (M:=M) (Vg:=Vg) («ι»:=«ι») (qFrame:=qFrame)
      par pos count q N₀ material grade degree rank cap δ highSlow hd
  obtain ⟨scaleLimit,scale⟩ := history_material_purchase par
  obtain ⟨roomLimit,room⟩ := PhysicalBand.history_normal_entry par 2
  let limit : Pos := ⟨min (readLimit:ℝ) (min (scaleLimit:ℝ) (roomLimit:ℝ)),
    lt_min readLimit.property (lt_min scaleLimit.property roomLimit.property)⟩
  refine ⟨fee,nn,limit,?_⟩
  intro site i h e small low u width t v d prior next N H μ body y P haar compact window collar metric
    fixed rowFee inverseFee rows active m size slots raw bounded visible paid degrees angular spatial
    frozen joint D₀ sampling order laws bodies K mass gate sub
  have hp : 0 < h := site.positive
  have entry : h ≤ min (readLimit:ℝ) (min (scaleLimit:ℝ) (roomLimit:ℝ)) := low
  obtain ⟨toRead,left⟩ := le_min_iff.mp entry
  obtain ⟨toScale,toRoom⟩ := le_min_iff.mp left
  obtain ⟨hr,dv,vu,_,flight,short,rankHere,_,_⟩ :=
    scale h hp small toScale u width levels pos q N₀ material grade degree rank t v d prior next
  have before : (v:ℝ) ≤ Real.sqrt (h^e) :=
    prior.trans_le (band_range par pos hp small t.val t.isLt.le).2.2.1
  have unit : Real.sqrt (h^e) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.rpow_le_one hp.le small (blockExponent_pos stage).le)
  have top : Real.sqrt (h^e) ≤ (u:ℝ) := (room h hp toRoom).1.trans_eq width.symm
  have coordinate := P.original_slot_gap slots active δ visible
  have sign := P.original_signed_of_gap active δ hd coordinate
  obtain ⟨G,energy,names,law,level,closed,buffer,valid,live,one,mask,data⟩ :=
    P.physical_assigned_family (site:=site) (i:=i) D₀ u rfl window compact rfl rfl rfl rfl
      sign collar d (h^par.β) hr short order
  obtain ⟨geo,coefficient,weight⟩ :=
    read h hp small toRead u width t v d prior next site i site.reference site.reference site.σ site.σ
      N D₀ H μ body y P rfl rfl rfl rfl buffer compact m size slots bounded visible paid G names
  have card : P.count ≤ count := by
    have eq := Fintype.card_congr slots
    simp only [Fintype.card_fin] at eq
    exact eq.symm.trans_le size
  have large : N₀+3 ≤ order := (le_max_right sampling _).trans (Nat.le_add_right _ _)
  have source : D₀.domain ⊆ CenteredGaussianMenu.sourceInterior site i :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith only [u.property] : 32*(u:ℝ) ≤ 64*(u:ℝ)))).trans collar
  have core := N.assigned_core y u (assigned_material_inside P u window)
  have invoice : PurchasedNormalRowBounds D₀ metric order D₀.domain (128*(u:ℝ)) rowFee inverseFee := by
    apply N.assigned_normal_rows y u (assigned_material_inside P u window) metric material order rankHere rowFee inverseFee
    rw [←window]
    exact rows
  obtain ⟨angle,space⟩ := P.physical_material_depth q N₀ material degrees grade degree rank u
    angular spatial frozen joint t v vu D₀.domain sub
  refine ⟨sign,G,energy,geo,rankHere,large,card,dv,before,unit,top,flight,rfl,fixed,rfl,source,
    core.2.1,core.2.2.1,invoice,closed,valid,names,law,level,live,one,fun z b => (mask z b).2,
    weight,coefficient,space,angle,?_⟩
  intro j
  obtain ⟨centered,allow,_,radius,centers,_,transport,jac,weights,single,zero,multi,cut,coord,mark⟩ := data j
  exact ⟨centered,allow,radius,centers,transport,jac,weights,single,zero,multi,cut,coord,mark⟩

#print axioms physical_material_room

end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
