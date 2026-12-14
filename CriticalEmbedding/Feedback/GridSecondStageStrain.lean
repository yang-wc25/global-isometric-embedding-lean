import CriticalEmbedding.Feedback.GridSecondEntryThreshold

/-!
# Real strain or transport on a selected second-order slot

Use the mode and the split price of the actual registered stage.
The occupied entry at the owner is the real part of its principal.
Demodulation recovers the physical strain and the very same transport
whose zeroth jet was paid on the observation window.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Reg" => (ℕ ⊕ ℕ)

private theorem second_transport_at_zero {f : X → ℝ} {y : X} {δ fee : ℝ}
    (p : QuarticComponentJet f y 0 δ fee) : |f y| ≤ fee := by
  have bound := p.bound
  rw [iteratedFDerivWithin_of_isOpen 0 p.isOpen p.mem,pow_zero,one_mul,
    norm_iteratedFDeriv_zero,Real.norm_eq_abs] at bound
  exact bound

private theorem principal_half {principal strain error limit : ℝ}
    (same : strain = principal + error) (loud : limit < |principal|) :
    limit/2 < |strain| ∨ limit/2 < |error| := by
  have bound := abs_add_le strain (-error)
  rw [← sub_eq_add_neg,abs_neg,show strain - error = principal by rw [same,add_sub_cancel_right]] at bound
  by_cases large : limit/2 < |strain|
  · exact Or.inl large
  exact Or.inr (by linarith only [le_of_not_gt large,loud,bound])

private theorem second_slot_charge {N : ℕ} (f : Fin N → ℝ)
    (keep : Fin N → Prop) [DecidablePred keep] (a : Fin N) (used : keep a)
    {h q : ℝ} (hp : 0 < h) (qn : 0 ≤ q) (nn : ∀ i, 0 ≤ f i*q)
    (paid : (Real.sqrt h)^2*(∑ i with keep i, f i) ≤ h^(2+1/8:ℝ)) :
    f a*q ≤ h^(9/8:ℝ)*q := by
  have total : ∑ i with keep i, f i ≤ h^(9/8:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    rw [Real.sq_sqrt hp.le] at paid
    refine paid.trans_eq ?_
    rw [show (2+1/8:ℝ) = 1 + 9/8 by norm_num,Real.rpow_add hp,Real.rpow_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right total qn)
  rw [Finset.sum_mul]
  exact Finset.single_le_sum (fun i _ ↦ nn i) (Finset.mem_filter.mpr ⟨Finset.mem_univ a,used⟩)

section Mode

variable {N : ℕ} (site : MixedPhysicalSite Reg L n M) (data : QuarticComponentData n L N)
  (modes : Fin N → QuarticModeField n M)

/-- Retain the actual germ and its absolute error allowance. The
single or mixed price pays for the transport at this same point. -/
def GridSecondModeAt (a : Fin N) (j : L) (y v : X) (limit : ℝ) : Prop :=
  let e := site.chart j
  let carrier := data.carrier j a
  let symbol := data.principal j a v v
  let wave := data.wavelength a
  let fee := data.packetError j y 0 a * (‖v‖*‖v‖)
  let strain := quarticPacketComponent e v v
    (linearStrain (I:=IM) site.σ site.reference (modes a).realField) y
  let principal := (carrier y * symbol y).re
  ∃ germ : QuarticModeGerm (modes a) site.reference e v v y 0 site.σ site.δ
      wave fee carrier symbol,
    let error := wave * (carrier y * germ.transport y).re
    limit < |principal| ∧ strain = principal + error ∧
      |error| ≤ fee ∧ fee ≤ site.amplitude^(9/8:ℝ)*‖v‖^2 ∧
      ((limit/2 < |strain| ∧ e.symm y ∈ tsupport (modes a).realField) ∨
        (limit/2 < |error| ∧ wave ≠ 0 ∧ germ.transport y ≠ 0))

/-- A single bill is enough even when the mode is mixed. Charge every
term after multiplication by the square of the supplied vector's norm. -/
theorem grid_second_mode_of_real_read (m : ℕ)
    (ready : ∀ i, data.ModeReady site.chart site.obs site.reference site.σ site.δ m i (modes i))
    (keep : Fin N → Prop) [DecidablePred keep]
    (bill : quarticModeBill site 1 m data keep)
    (a : Fin N) (used : keep a) (j : L) (y v : X) (obs : y ∈ site.obs j)
    {limit : ℝ} (nn : 0 ≤ limit)
    (loud : limit < |(data.carrier j a y * data.principal j a v v y).re|) :
    GridSecondModeAt site data modes a j y v limit := by
  unfold GridSecondModeAt
  intro e carrier symbol wave fee strain principal
  have each (i : Fin N) : 0 ≤ data.packetError j y 0 i * (‖v‖*‖v‖) := by
    obtain ⟨g⟩ := (ready i j y obs).2 0 (Nat.zero_le m) v v
    exact (abs_nonneg _).trans (second_transport_at_zero g.jet)
  have charge : fee ≤ site.amplitude^(9/8:ℝ)*‖v‖^2 := by
    rw [sq]
    exact second_slot_charge (data.packetError j y 0) keep a used site.positive
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) each ((bill j y obs).2 0 (Nat.zero_le m))
  obtain ⟨germ⟩ := (ready a j y obs).2 0 (Nat.zero_le m) v v
  refine ⟨germ,?_⟩
  intro error
  let x := e.symm y
  let u := inverseChartTangent e y v
  have same : strain = principal + error :=
    real_packet_strain_of_demodulation site.reference (modes a).realField (modes a).imagField
      site.smooth (modes a).realSmooth x u u (μ:=site.σ) (mul_ne_zero site.scale.property.ne' site.slope_ne)
      wave (germ.nonzero y germ.jet.mem) (symbol y) (germ.transport y)
      (germ.demodulated y germ.jet.mem)
  refine ⟨loud,same,second_transport_at_zero germ.jet,charge,?_⟩
  rcases principal_half same loud with large | large
  · refine Or.inl ⟨large,?_⟩
    by_contra absent
    have gone := quarticMetricPath_off_support site.reference (modes a).realField x absent u u
    rw [deriv_actual_metric_path site.reference (modes a).realField
      site.smooth (modes a).realSmooth] at gone
    have zero : strain = 0 := by
      change site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference (modes a).realField x u u = 0
      rw [gone,mul_zero]
    rw [zero,abs_zero] at large
    exact (not_lt_of_ge (half_nonneg nn)) large
  have active : error ≠ 0 := abs_pos.mp ((half_nonneg nn).trans_lt large)
  refine Or.inr ⟨large,?_,?_⟩
  · intro zero
    exact active (by simp only [error,zero,zero_mul])
  intro zero
  exact active (by simp only [error,zero,mul_zero,Complex.zero_re])

end Mode

section Stage

variable {J S F Cut : Type*} {q r m : ℕ} [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [T2Space M] [CompactSpace M] [Fintype Cut]
  {stress : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))}
  {basis : Module.Basis J ℝ F}
  {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {phase : (ℕ ⊕ ℕ) → M → ℝ}
  {wave : (ℕ ⊕ ℕ) → ℝ} {rates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
  {U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
  (A : RegisteredSplitStage (q:=q) stress dual basis base phase wave r m rates cost U U U 0 Cut)

/-- Consume the universal read with the supplied stage's data and
modes. Its two disjoint bills are used only on their own index sets. -/
theorem RegisteredSplitStage.second_mode_at
    (a : Fin A.spectrum.count) (j : L) (y v : X) (obs : y ∈ base.obs j)
    {limit : ℝ} (nn : 0 ≤ limit)
    (loud : ∀ data : QuarticComponentData n L A.spectrum.count, A.spectrum.reads data a →
      limit < |(data.carrier j a y * data.principal j a v v y).re|) :
    GridSecondModeAt (base.withMaterialPhases phase wave) A.data A.modes a j y v limit := by
  let site := base.withMaterialPhases phase wave
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  have ready (i : Fin A.spectrum.count) :
      A.data.ModeReady site.chart site.obs site.reference site.σ site.δ grade i (A.modes i) := by
    by_cases small : (mixedGridLabel A.spectrum.labels i).support.card ≤ 1
    · exact A.singleMode i small
    exact A.mixedMode i (Nat.lt_of_not_ge small)
  have read := loud A.data (A.read a)
  by_cases small : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
  · exact grid_second_mode_of_real_read site A.data A.modes grade ready
      (fun i ↦ (mixedGridLabel A.spectrum.labels i).support.card ≤ 1)
      A.singlePrice a small j y v obs nn read
  exact grid_second_mode_of_real_read site A.data A.modes grade ready
    (fun i ↦ 2 ≤ (mixedGridLabel A.spectrum.labels i).support.card)
    A.mixedPrice a (Nat.lt_of_not_ge small) j y v obs nn read

/-- Use the exact spectrum equality returned by the split construction.
The lower forcing and the constant alternative stay available. In the
oscillatory branch keep the original live label and the heavy real slot,
with its true mode and transport on the same diagonal. -/
theorem RegisteredSplitStage.second_grid_strain
    (cover : MixedPrimaryCover (base.withMaterialPhases phase wave) U)
    (G : RegisteredGridSpectrum (base.withMaterialPhases phase wave) U U U 0 Cut)
    (same : A.spectrum = G) (c : Cut) (y v : X) (obs : y ∈ base.obs (G.origin c))
    (B limit : ℝ) (nn : 0 ≤ limit)
    (source : let j := G.origin c
      let e := base.chart j
      let w := G.partition c (e.symm y)
      B/2 < |w * quarticPacketComponent e v v (quarticSecondForcing base.demand U.weight) y| ∨
        GridSecondEntryAt G cover c y v B limit) :
    let site := base.withMaterialPhases phase wave
    let j := A.spectrum.origin c
    let e := site.chart j
    let x := e.symm y
    let w := A.spectrum.partition c x
    let row := site.forcing U U U 0 j v v y
    let term := fun l ↦
      (materialIntegerPhase l (site.phase j) (site.wavelength j) y * foldedIntegerSource row l).re
    let bodies := fun l : Reg →₀ ℤ ↦
      (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 2 ∧
        ∀ k ∈ l.support, ∃ i, cover.primary i = k ∧
          x ∈ (site.chart (cover.source i)).symm '' cover.body i
    B/2 < |w * quarticPacketComponent e v v (quarticSecondForcing site.demand U.weight) y| ∨
      B/4 < |w * row.1 0| ∨
      (B/4 < |w * ∑ l ∈ A.spectrum.labels c, term l| ∧
        (∃ old ∈ A.spectrum.labels c, old ≠ 0 ∧ foldedIntegerSource row old ≠ 0 ∧ bodies old ∧
          ∃ a : Fin A.spectrum.count, mixedGridCell A.spectrum.labels a = c ∧
            mixedGridLabel A.spectrum.labels a = old ∧
            A.spectrum.entry a j y v v = w * term old ∧ A.spectrum.entry a j y v v ≠ 0) ∧
        ∃ l ∈ A.spectrum.labels c, l ≠ 0 ∧ foldedIntegerSource row l ≠ 0 ∧ bodies l ∧
          limit < ‖foldedIntegerSource row l‖ ∧
          ∃ a : Fin A.spectrum.count, mixedGridCell A.spectrum.labels a = c ∧
            mixedGridLabel A.spectrum.labels a = l ∧
            A.spectrum.entry a j y v v = w * term l ∧ limit < |A.spectrum.entry a j y v v| ∧
            GridSecondModeAt site A.data A.modes a j y v limit) := by
  subst G
  intro site j e x w row term bodies
  rcases source with rest | result
  · exact Or.inl rest
  apply Or.inr
  rcases result with mean | ⟨sum,old,l,member,nz,seen,here,big,a,cell,label,read,loud,actual⟩
  · exact Or.inl mean
  exact Or.inr ⟨sum,old,l,member,nz,seen,here,big,a,cell,label,read,loud,
    A.second_mode_at a j y v obs nn actual⟩

end Stage

#print axioms GridSecondModeAt
#print axioms grid_second_mode_of_real_read
#print axioms RegisteredSplitStage.second_mode_at
#print axioms RegisteredSplitStage.second_grid_strain

end CriticalEmbedding.Convergence
end
