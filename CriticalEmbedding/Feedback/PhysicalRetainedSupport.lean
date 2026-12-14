import CriticalEmbedding.Feedback.HistoryLayerNeighbors
import CriticalEmbedding.Feedback.PhysicalBandRoomSum

/-! Embed every paid pair in the full unpruned draw. The lookup uses
the actual enumeration of the sheets, which need not be the identity.
The two square roots of the mass leave the supporting body unchanged. -/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology Classical
namespace CriticalEmbedding.Endpoint.PhysicalSampleRoom
open CriticalEmbedding.Phase1 Convergence Installation Correction.Phase1
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n stage : ℕ} {M idx Room : Type*} [Fintype idx] [DecidableEq idx] [Fintype Room]
  [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Address" => ℕ × ℕ × (Fin n → ℤ)

def drawAddress (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ) (step : Pos)
    (y : HistoryLayerLabels K compact sheets slots step) : Room × Address :=
  (y.1,(Fintype.equivFin (Fin (sheets y.1)) y.2.1).val,y.2.2.2.val,y.2.2.1.val)

theorem measured_support
    (par : PhysicalFeedbackParameters n stage) (site : MixedPhysicalSite (ℕ⊕ℕ) idx n M)
    (owner : Room → idx) (center : Room → X) (u d step : Pos)
    (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ)
    (layer : PhysicalBand n M) (count cap : ℕ) (atom : ℝ)
    (trace : HistoryLayerLabels K compact sheets slots step → ℝ → (M → Y) → (M → Y) → Prop)
    (address : Fin layer.count → Room × Address) (unique : Injective address) :
    let h := site.amplitude
    let name := drawAddress K compact sheets slots step
    (∀ p, let a := address p
      layer.wavelength p = (d:ℝ)^2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
      ∃ (m : ℝ) (body : Set M) (f g : M → Y),
        m ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom) ∧
        layer.primary.realPosition p = Real.sqrt m • f ∧
        layer.primary.imagPosition p = Real.sqrt m • g ∧
        IsClosed body ∧ body ⊆ site.window (owner a.1) ∧ tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
        (∀ x ∈ body, ‖site.chart (owner a.1) x - physicalLatticeSite (step:ℝ) a.2.2.2‖ ≤
          (d:ℝ)*(2/h^par.β)) ∧
        physicalLatticeSite (step:ℝ) a.2.2.2 ∈ closedBall (center a.1) (4*(u:ℝ)) ∧
        ∃ y : HistoryLayerLabels K compact sheets slots step, name y = a ∧ trace y m f g) →
    ∃ (locate : Fin layer.count ↪ HistoryLayerLabels K compact sheets slots step)
      (body : Fin layer.count → Set M), ∀ p,
      let y := locate p
      let z := physicalLatticeSite (step:ℝ) y.2.2.1.val
      (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
        tsupport (layer.primary.realPosition p) ⊆ body p ∧
        tsupport (layer.primary.imagPosition p) ⊆ body p ∧
        z ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
        ∀ x ∈ body p, ‖site.chart (owner y.1) x-z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      name y = address p ∧ layer.wavelength p = (d:ℝ)^2 ∧
      ∃ (m : ℝ) (f g : M → Y),
        m ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom) ∧
        layer.primary.realPosition p = Real.sqrt m • f ∧
        layer.primary.imagPosition p = Real.sqrt m • g ∧
        tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧ trace y m f g := by
  intro h name raw
  have witness (p : Fin layer.count) :
      ∃ (m : ℝ) (body : Set M) (f g : M → Y)
        (y : HistoryLayerLabels K compact sheets slots step),
        name y = address p ∧ layer.wavelength p = (d:ℝ)^2 ∧
        m ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom) ∧
        layer.primary.realPosition p = Real.sqrt m • f ∧
        layer.primary.imagPosition p = Real.sqrt m • g ∧
        IsClosed body ∧ body ⊆ site.window (owner y.1) ∧ tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
        (∀ x ∈ body, ‖site.chart (owner y.1) x - physicalLatticeSite (step:ℝ) y.2.2.1.val‖ ≤
          (d:ℝ)*(2/h^par.β)) ∧
        physicalLatticeSite (step:ℝ) y.2.2.1.val ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
        trace y m f g := by
    obtain ⟨wave,_,_,m,body,f,g,mass,re,im,closed,inside,tf,tg,close,hit,y,eq,kept⟩ := raw p
    rw [← eq] at inside close hit
    exact ⟨m,body,f,g,y,eq,wave,mass,re,im,closed,inside,tf,tg,close,hit,kept⟩
  choose m body f g y facts using witness
  have inj : Injective y := fun {p q} eq =>
    unique ((facts p).1.symm.trans ((congrArg name eq).trans (facts q).1))
  refine ⟨⟨y,inj⟩,body,?_⟩
  intro p
  obtain ⟨same,wave,mass,re,im,closed,inside,tf,tg,close,hit,kept⟩ := facts p
  refine ⟨⟨closed,inside,?_,?_,hit,close⟩,same,wave,m p,f p,g p,mass,re,im,tf,tg,kept⟩
  · rw [re]
    exact (tsupport_smul_subset_right (fun _ : M => Real.sqrt (m p)) (f p)).trans tf
  · rw [im]
    exact (tsupport_smul_subset_right (fun _ : M => Real.sqrt (m p)) (g p)).trans tg

#print axioms drawAddress
#print axioms measured_support
end CriticalEmbedding.Endpoint.PhysicalSampleRoom
