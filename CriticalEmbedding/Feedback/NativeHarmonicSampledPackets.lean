import CriticalEmbedding.Feedback.SlowPair
import CriticalEmbedding.Convergence.PhysicalPacketTransitions

/-!
# Packet bounds for the two sampled fields

Use the slow positions at order J+1, before differentiation. Their
factor d² pays exactly for the first unscaled derivative at width
δ = d². The frequency ticket is for the original double carrier at
that width. Chart transfer is priced before the packet is selected.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open scoped ContDiff Topology BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Pos" => {t : ℝ // 0 < t}

private def positionFee (J : ℕ) (clock : ℝ) : ℝ :=
  (2:ℝ)^(J+1)*(‖Complex.reCLM‖*clock) + (2:ℝ)^(J+1)*(‖Complex.imCLM‖*clock)

private theorem edge_positions {O : Set X} (op : IsOpen O) {J : ℕ}
    {d : Pos} (small : (d:ℝ) ≤ 1) {c : X} {ξ : StrongDual ℝ X}
    {F H : X → Y} {K clock : ℝ} (slow : SlowPair J d c ξ O F H K)
    (phase : ForcingJet (J+1) ⟨(d:ℝ)^2,pow_pos d.property 2⟩ O O
      (doubleVisitPhase d c ξ) clock) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    ForcingJet (J+1) δ O O F ((δ:ℝ)*(positionFee J clock*K)) ∧
    ForcingJet (J+1) δ O O H ((δ:ℝ)*(positionFee J clock*K)) := by
  intro δ
  obtain ⟨A,B,ra,ib,fields⟩ := slow
  have narrow : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ (d:ℝ)
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have shrink {f : X → Y} (jet : ForcingJet (J+1) d O O f ((d:ℝ)^2*K)) :
      ForcingJet (J+1) δ O O f ((δ:ℝ)*K) := by
    have h := jet.change_width (v:=δ) (le_refl (J+1)) Subset.rfl Subset.rfl
    rw [max_eq_left ((div_le_one d.property).2 narrow),one_pow,one_mul] at h
    exact h
  have re := ForcingJet.linear op Subset.rfl Complex.reCLM phase
  have im := ForcingJet.linear op Subset.rfl Complex.imCLM phase
  have realJet := ForcingJet.add op Subset.rfl
    (ForcingJet.product op Subset.rfl re (shrink ra))
    (ForcingJet.product op Subset.rfl (ForcingJet.neg op Subset.rfl im) (shrink ib))
  have imagJet := ForcingJet.add op Subset.rfl
    (ForcingJet.product op Subset.rfl im (shrink ra))
    (ForcingJet.product op Subset.rfl re (shrink ib))
  have fold (r s : ℝ) : r*((δ:ℝ)*K) + s*((δ:ℝ)*K) = (δ:ℝ)*((r+s)*K) := by ring
  rw [fold] at realJet
  rw [fold,add_comm ((2:ℝ)^(J+1)*(‖Complex.imCLM‖*clock))] at imagJet
  exact ⟨ForcingJet.congr op Subset.rfl realJet (fun x hx => (fields x hx).1),
    ForcingJet.congr op Subset.rfl imagJet (fun x hx => (fields x hx).2)⟩

variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

private theorem unscale_first {J : ℕ} {δ : Pos} (tiny : (δ:ℝ) ≤ 1)
    (e : OpenPartialHomeomorph M X) {O : Set X} (target : O ⊆ e.target)
    {U : M → Y} {price : ℝ}
    (jet : ForcingJet (J+1) δ O O (U ∘ (e.symm : X → M)) ((δ:ℝ)*price))
    (z : X) (hz : z ∈ O) : NativePacketBound e z J δ U price := by
  have nn : 0 ≤ price := by
    apply le_of_mul_le_mul_left _ δ.property
    rw [mul_zero]
    exact jet.budget.2.1
  constructor
  · apply le_trans _ (mul_le_of_le_one_left nn tiny)
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,comp_apply] using
      jet.budget.2.2 0 (Nat.zero_le _) z hz
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen (j+1) e.open_target (target hz)]
    apply le_of_mul_le_mul_left _ δ.property
    rw [← mul_assoc,← pow_succ']
    exact jet.budget.2.2 (j+1) (Nat.succ_le_succ hj) z hz

private theorem sum_positions {Edges : Type*} [Fintype Edges] {J : ℕ} {δ : Pos}
    (e : OpenPartialHomeomorph M X) {O : Set X} (op : IsOpen O)
    {U : Edges → M → Y} {unit : ℝ} {speed : Edges → ℝ}
    (jet : ∀ i, ForcingJet (J+1) δ O O (U i ∘ (e.symm : X → M))
      ((δ:ℝ)*(unit*speed i))) :
    ForcingJet (J+1) δ O O ((∑ i, U i) ∘ (e.symm : X → M))
      ((δ:ℝ)*(unit*∑ i, speed i)) := by
  have h := ForcingJet.sum op Subset.rfl Finset.univ (fun i => U i ∘ (e.symm : X → M))
    (fun i => (δ:ℝ)*(unit*speed i)) (fun i _ => jet i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  apply ForcingJet.congr op Subset.rfl h
  intro z _
  simp only [comp_apply,Finset.sum_apply]

private theorem raise_packet {e : OpenPartialHomeomorph M X} {z : X} {J : ℕ}
    {U : M → Y} {δ p q : ℝ} (h : NativePacketBound e z J δ U p) (growth : p ≤ q) :
    NativePacketBound e z J δ U q :=
  ⟨h.1.trans growth,fun j hj => (h.2 j hj).trans growth⟩

/-- One price for both fields in all observer charts. It is fixed
before the centers, scale, carrier and positions. The input speed
is charged exactly as in the full velocity table. -/
theorem native_sampled_packets [Fintype L] (atlas : BufferedScalarAtlas L n M)
    (window : L → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (atlas.chart i).source) (J : ℕ) (clock : ℝ) :
    ∃ rate : ℝ, 1 ≤ rate ∧ ∀ (center : L → X) (scale : Pos), (scale:ℝ) ≤ 1 →
      ∀ (o : L) (O : Set X), IsOpen O →
      let e := atlas.nativeCharts center scale o
      O ⊆ e.target →
      ∀ (d : Pos) (c : X) (ξ : StrongDual ℝ X) (freq : ℝ),
      (d:ℝ) ≤ 1 → 0 ≤ freq →
      ForcingJet (J+1) ⟨(d:ℝ)^2,pow_pos d.property 2⟩ O O (doubleVisitPhase d c ξ) clock →
      ∀ {Edges : Type} [Fintype Edges] (U V : Edges → M → Y) (speed : Edges → ℝ) (due : ℝ),
      (∀ i, SlowPair J d c ξ O (U i ∘ (e.symm : X → M))
        (V i ∘ (e.symm : X → M)) (speed i)) →
      (1+(2:ℝ)^J*(2*freq))*(∑ i, speed i) ≤ due →
      ContMDiff IM IY ∞ (∑ i, U i) → ContMDiff IM IY ∞ (∑ i, V i) →
      tsupport (∑ i, U i) ∪ tsupport (∑ i, V i) ⊆ window o →
      tsupport (∑ i, U i) ∪ tsupport (∑ i, V i) ⊆ e.symm '' O →
      ∀ (b : L) (z : X), z ∈ atlas.observationSet center scale b →
      NativePacketBound (atlas.nativeCharts center scale b) z J ((d:ℝ)^2) (∑ i, U i) (rate*due) ∧
      NativePacketBound (atlas.nativeCharts center scale b) z J ((d:ℝ)^2) (∑ i, V i) (rate*due) := by
  obtain ⟨T,hT,transition⟩ := atlas.exists_packet_transition_price window closed inside J
  let unit := positionFee J clock
  let rate := max 1 (packetTransitionPrice T J * unit)
  refine ⟨rate,le_max_left _ _,?_⟩
  intro center scale smallScale o O op e target d c ξ freq tiny high phase Edges inst U V speed
    due slow bound su sv occupied localised b z hz
  let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
  have small : (δ:ℝ) ≤ 1 := pow_le_one₀ d.property.le tiny
  have total : 0 ≤ ∑ i, speed i := by
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨_,_,a,_⟩ := slow i
    apply le_of_mul_le_mul_left _ (pow_pos d.property 2)
    rw [mul_zero]
    exact a.budget.2.1
  have afford : ∑ i, speed i ≤ due := by
    apply le_trans _ bound
    exact le_mul_of_one_le_left total (le_add_of_nonneg_right (by positivity))
  have addCost : packetTransitionPrice T J * (unit * ∑ i, speed i) ≤ rate*due := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) total).trans
      (mul_le_mul_of_nonneg_left afford (zero_le_one.trans (le_max_left _ _)))
  let obs := atlas.nativeCharts center scale b
  have obsTarget : z ∈ obs.target :=
    nativeOuterCutoff_support_in_chart (atlas.supportCutoff b) (center b) scale hz
  by_cases active : obs.symm z ∈ tsupport (∑ i, U i) ∪ tsupport (∑ i, V i)
  · have win := occupied active
    have src : obs.symm z ∈ e.source := inside o win
    have here : e (obs.symm z) ∈ O := by
      obtain ⟨w,hw,eq⟩ := localised active
      rw [← eq,e.right_inv (target hw)]
      exact hw
    have he := nativeChart_mem_maximalAtlas (atlas.smoothChart o) (center o) scale
    have ho := nativeChart_mem_maximalAtlas (atlas.smoothChart b) (center b) scale
    have tr := transition center scale smallScale o b z hz win
    have carry {f : Edges → M → Y} (smooth : ContMDiff IM IY ∞ (∑ i, f i))
        (jet : ∀ i, ForcingJet (J+1) δ O O (f i ∘ (e.symm : X → M))
          ((δ:ℝ)*(unit*speed i))) :
        NativePacketBound obs z J ((d:ℝ)^2) (∑ i, f i) (rate*due) := by
      have owner := unscale_first (U:=∑ i, f i) small e target
        (sum_positions (U:=f) (unit:=unit) (speed:=speed) e op jet) _ here
      exact raise_packet (nativePacketBound_chart_transition e obs he ho (∑ i, f i) smooth
        z obsTarget src J δ δ.property.le small T _ hT tr owner) addCost
    have both (i : Edges) := edge_positions op tiny (slow i) phase
    exact ⟨carry (f:=U) su (fun i => (both i).1),carry (f:=V) sv (fun i => (both i).2)⟩
  · have free : 0 ≤ rate*due :=
      mul_nonneg (zero_le_one.trans (le_max_left _ _)) (total.trans afford)
    exact ⟨raise_packet (nativePacketBound_off_support _ obs z obsTarget
        (fun h => active (Or.inl h)) J ((d:ℝ)^2)) free,
      raise_packet (nativePacketBound_off_support _ obs z obsTarget
        (fun h => active (Or.inr h)) J ((d:ℝ)^2)) free⟩

#print axioms native_sampled_packets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
