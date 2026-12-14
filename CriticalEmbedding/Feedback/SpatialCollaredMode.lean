import CriticalEmbedding.Feedback.SpatialMeasuredMode
import CriticalEmbedding.Feedback.SpatialObserverCharge

/-! Transfer the two observed bounds from the prepaid collar to the
actual fields in the original book. The demodulated identity, germ,
jet window and physical principal are retained without restriction. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {M idx : Type*} {n : ℕ} [Fintype idx]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Pos" => {v : ℝ // 0 < v}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

theorem measured_collared_mode (site : Site)
    (rim : MaterialPhaseCollar site.atlas site.window) {N : ℕ} (a : Fin N) (m : ℕ) (o : idx) (body : Set M)
    (w : Pos) (small : (w:ℝ) ≤ 1) {speed total : ℝ} (nn : 0 ≤ total)
    (carrier : CriticalEmbedding.E n → ℂ)
    (principal : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n → ℂ)
    (nz : ∀ y, carrier y ≠ 0)
    (V : QuarticModeField n M) (imag : ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField)
    (closed : IsClosed body) (placed : tsupport V.realField ∪ tsupport V.imagField ⊆ body)
    (window : body ⊆ rim.body o)
    (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    {O : Set (CriticalEmbedding.E n)} (opened : IsOpen O)
    (regular : ContDiffOn ℝ ∞ err O) :
    let e := site.chart o
    let C := MaterialPhaseCollar.observerFactor (ag:=site.atlas)
      ⟨site.window,site.closed,site.inside⟩ rim m
    let data := measuredOwnerData site N m o body w ((C:ℝ)*speed) ((C:ℝ)*total) carrier principal
    (∀ x ∈ body, e x ∈ O) →
    (∀ y ∈ e.target, e.symm y ∉ body → ∀ u v, principal u v y = 0) →
    ForcingJet (m+3) w O O (V.realField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
    ForcingJet (m+3) w O O (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) speed →
    (∀ y ∈ O, ∀ u v, quarticPacketComponent e u v
      (linearStrain (I:=IM) site.σ site.reference V.realField) y -
        (carrier y * principal u v y).re = err y u v) →
    (∀ k ≤ m, ∀ u v, ForcingJet k w O O (fun y ↦ err y u v) (total*‖u‖*‖v‖)) →
    data.ModeReady site.chart site.obs site.reference site.σ site.δ m a V ∧
      ∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
        V.imagField (data.packetValue b z a) := by
  classical
  intro e C data sample off realJet imagJet defect source
  let padded := site.onObserverWindow rim
  let prior := measuredOwnerData padded N m o body w speed total carrier principal
  obtain ⟨ready,second⟩ := measured_owner_mode padded a m o body w small nn carrier principal
    nz V imag closed placed window err opened regular sample off realJet imagJet defect source
  have paid := site.observer_factor_covers rim m w realJet.budget.2.1 nn
  have movement (b z) : prior.packetValue b z a ≤ data.packetValue b z a := by
    by_cases hit : (site.chart b).symm z ∈ body
    · have localHit : (padded.chart b).symm z ∈ body := hit
      simp only [data,prior,measuredOwnerData,ite_eq_left localHit,ite_eq_left hit]
      exact paid.2.1
    · have localMiss : (padded.chart b).symm z ∉ body := hit
      simp only [data,prior,measuredOwnerData,ite_eq_right localMiss,ite_eq_right hit,le_refl]
  have residual (b z k) (hk : k ≤ m) : prior.packetError b z k a ≤ data.packetError b z k a := by
    by_cases hit : (site.chart b).symm z ∈ body
    · have localHit : (padded.chart b).symm z ∈ body := hit
      simp only [data,prior,measuredOwnerData,ite_eq_left localHit,ite_eq_left hit]
      exact paid.2.2 k hk
    · have localMiss : (padded.chart b).symm z ∉ body := hit
      simp only [data,prior,measuredOwnerData,ite_eq_right localMiss,ite_eq_right hit,le_refl]
  have same (b z) (V₀ : M → Y)
      (bound : NativePacketBound (site.chart b) z (m+2) site.δ V₀ (prior.packetValue b z a)) :
      NativePacketBound (site.chart b) z (m+2) site.δ V₀ (data.packetValue b z a) :=
    ⟨bound.1.trans (movement b z),fun k hk ↦ (bound.2 k hk).trans (movement b z)⟩
  refine ⟨?_,fun b z hz ↦ same b z V.imagField (second b z hz)⟩
  intro b z hz
  obtain ⟨first,terms⟩ := ready b z hz
  refine ⟨same b z V.realField first,?_⟩
  intro k hk u v
  obtain ⟨term⟩ := terms k hk u v
  exact ⟨⟨term.transport,
    ⟨term.jet.window,term.jet.isOpen,term.jet.mem,term.jet.reg,
      term.jet.bound.trans (mul_le_mul_of_nonneg_right (residual b z k hk)
        (mul_nonneg (norm_nonneg u) (norm_nonneg v)))⟩,
    term.nonzero,term.demodulated⟩⟩

#print axioms measured_collared_mode

end CriticalEmbedding.Convergence
end
