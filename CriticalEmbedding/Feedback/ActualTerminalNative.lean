import CriticalEmbedding.Feedback.ActualTerminalTransfer

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M

private theorem terminal_owner_native (e : OpenPartialHomeomorph M X) (U : M → Y)
    {m : ℕ} {O : Set X} {w : Pos} {speed δ : ℝ} (small : (w:ℝ) ≤ 1) (pos : 0 ≤ δ)
    (fit : δ ≤ w) (jet : ForcingJet (m+3) w O O (U ∘ (e.symm : X → M)) ((w:ℝ)*speed))
    {x : X} (hx : x ∈ O) (target : x ∈ e.target) :
    NativePacketBound e x (m+2) δ U speed := by
  have nn : 0 ≤ speed := by
    apply le_of_mul_le_mul_left _ w.property
    rw [mul_zero]
    exact jet.budget.2.1
  constructor
  · have value := jet.budget.2.2 0 (Nat.zero_le _) x hx
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at value
    exact value.trans (mul_le_of_le_one_left nn small)
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target target]
  apply le_of_mul_le_mul_left _ w.property
  rw [← mul_assoc]
  have coeff : (w:ℝ)*δ^i ≤ (w:ℝ)^(i+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos fit i) w.property.le
  exact (mul_le_mul_of_nonneg_right coeff (norm_nonneg _)).trans
    (jet.budget.2.2 (i+1) (Nat.succ_le_succ hi) x hx)

/-- The solving jet is only required on the owner's open window.
Inactive observations have zero position and derivatives, even when
the corresponding grid point lies outside the owner chart. -/
theorem registered_terminal_grid_native (site : Site) (o b : L) (U : M → Y)
    (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) {O Z : Set X} (samples : Z ⊆ site.obs b)
    (window : tsupport U ⊆ site.window o) (where₀ : site.chart o '' tsupport U ⊆ O)
    (d : Pos) (small : (d:ℝ) ≤ 1) (fit : site.δ ≤ (d:ℝ)^2) {m : ℕ} {speed : ℝ} :
    let w : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let e := site.chart o
    let ob := site.chart b
    let T := site.transition m
    ForcingJet (m+3) w O O (U ∘ (e.symm : X → M)) ((d:ℝ)^2*speed) →
    ∀ z ∈ Z, NativePacketBound ob z (m+2) site.δ U (packetTransitionPrice T (m+2)*speed) := by
  intro w e ob T jet z hz
  have obs : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ (samples hz)
  have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m
  by_cases active : ob.symm z ∈ tsupport U
  · have owner := window active
    have home := site.inside o owner
    have here : e (ob.symm z) ∈ O := where₀ ⟨_,active,rfl⟩
    have pos : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
    have one : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have atlas (i : L) : site.chart i ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
    exact nativePacketBound_chart_transition e ob (atlas o) (atlas b) U su z obs home
      (m+2) site.δ pos one T speed tr.1
      (tr.2 site.center site.scale site.smallScale o b z (samples hz) owner)
      (terminal_owner_native (w:=w) e U (pow_le_one₀ d.property.le small) pos fit jet
        here (e.map_source home))
  have tn : 0 ≤ T := zero_le_one.trans tr.1
  have sn : 0 ≤ speed := by
    apply le_of_mul_le_mul_left _ w.property
    rw [mul_zero]
    exact jet.budget.2.1
  have nn : 0 ≤ packetTransitionPrice T (m+2)*speed := by unfold packetTransitionPrice; positivity
  have vanishes := nativePacketBound_off_support U ob z obs active (m+2) site.δ
  exact ⟨vanishes.1.trans nn,fun k hk => (vanishes.2 k hk).trans nn⟩

#print axioms registered_terminal_grid_native

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
