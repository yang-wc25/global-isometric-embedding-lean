import CriticalEmbedding.Feedback.GridSecondMixedCharge

/-!
# Real strain at a large mixed entry of the second row

Retain the two fields supplied by the mixed purchase. Their exact error
table gives a stronger estimate than the total split bill. For the early
coefficient choice two, a real entry above threshold therefore forces
a large strain of the actual returned real field on the same diagonal.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L Cut : Type*} [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Reg" => (ℕ ⊕ ℕ)

private theorem charged_strain_lower {h β q strain entry error : ℝ}
    (r : ℕ) (hp : 0 < h) (unit : h ≤ 1) (bn : 0 ≤ β) (qn : 0 ≤ q)
    (same : strain = entry + error) (charge : |error| ≤ h^(119/40:ℝ)*q)
    (large : 2*q*h^(9/8-β+blockExponent r/640) < |entry|) :
    q*h^(9/8-β+blockExponent r/640) < |strain| := by
  have power : h^(119/40:ℝ) ≤ h^(9/8-β+blockExponent r/640) :=
    Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [bn,blockExponent_le r])
  have triangle := abs_add_le strain (-error)
  rw [← sub_eq_add_neg,abs_neg,show strain - error = entry by rw [same,add_sub_cancel_right]] at triangle
  linarith only [triangle,large,charge.trans (mul_le_mul_of_nonneg_right power qn)]

/-- Use the actual component germ in the chart in which the entry was
read. Its real transport is measured without dropping either phase slot. -/
theorem RegisteredGridSpectrum.second_charged_strain
    {site : MixedPhysicalSite Reg L n M} {U : MixedPhysicalWeight Reg n M}
    (G : RegisteredGridSpectrum site U U U 0 Cut) (data : QuarticComponentData n L G.count)
    (m : ℕ) (a : Fin G.count) (P : QuarticModeField n M) (read : G.reads data a)
    (ready : data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P)
    (r : ℕ) (β : ℝ) (bn : 0 ≤ β) (b : L) (z v : X) (obs : z ∈ site.obs b)
    (charge : data.packetError b z 0 a ≤ site.amplitude^(119/40:ℝ))
    (large : 2*‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640) < |G.entry a b z v v|) :
    let e := site.chart b
    let strain := quarticPacketComponent e v v
      (linearStrain (I:=IM) site.σ site.reference P.realField) z
    let fee := data.packetError b z 0 a * (‖v‖*‖v‖)
    ∃ g : QuarticModeGerm P site.reference e v v z 0 site.σ site.δ
        (data.wavelength a) fee (data.carrier b a) (data.principal b a v v),
      let residual := data.wavelength a * (data.carrier b a z * g.transport z).re
      strain = G.entry a b z v v + residual ∧ |residual| ≤ fee ∧
      fee ≤ site.amplitude^(119/40:ℝ)*‖v‖^2 ∧
      ‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640) < |strain| ∧
      e.symm z ∈ tsupport P.realField := by
  intro e strain fee
  let x := e.symm z
  let u := inverseChartTangent e z v
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale obs
  have principal : (data.carrier b a z * data.principal b a v v z).re = G.entry a b z v v := by
    rw [read b z target v v]
    ring
  obtain ⟨g⟩ := (ready b z obs).2 0 (Nat.zero_le m) v v
  refine ⟨g,?_⟩
  intro residual
  have same : strain = G.entry a b z v v + residual := by
    rw [← principal]
    exact real_packet_strain_of_demodulation site.reference P.realField P.imagField
      site.smooth P.realSmooth x u u (μ:=site.σ) (mul_ne_zero site.scale.property.ne' site.slope_ne)
      (data.wavelength a) (g.nonzero z g.jet.mem) (data.principal b a v v z)
      (g.transport z) (g.demodulated z g.jet.mem)
  have measured : |residual| ≤ fee := by
    have bound := g.jet.bound
    rw [iteratedFDerivWithin_of_isOpen 0 g.jet.isOpen g.jet.mem,pow_zero,one_mul,
      norm_iteratedFDeriv_zero,Real.norm_eq_abs] at bound
    exact bound
  have small : fee ≤ site.amplitude^(119/40:ℝ)*‖v‖^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right charge (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have big := charged_strain_lower r site.positive site.small bn (sq_nonneg ‖v‖)
    same (measured.trans small) large
  refine ⟨same,measured,small,big,?_⟩
  by_contra absent
  have gone := quarticMetricPath_off_support site.reference P.realField x absent u u
  rw [deriv_actual_metric_path site.reference P.realField site.smooth P.realSmooth] at gone
  have zero : strain = 0 := by
    change site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference P.realField x u u = 0
    rw [gone,mul_zero]
  rw [zero,abs_zero] at big
  exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg site.positive.le _))) big

variable {J S F : Type*} {q : ℕ} [DecidableEq Cut] [Fintype L] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]

/-- Same hypotheses and fields as the mixed purchase in row zero. The
two earlier-order implications there are vacuous. The stronger transport
and strain estimates are retained before passing the data to the split
stage. The mode precedes every choice of observation and run exponent. -/
theorem RegisteredGridSpectrum.purchase_second_mixed_strain
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    {U : MixedPhysicalWeight Reg n M} (base : MixedPhysicalSite Reg L n M)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (G : RegisteredGridSpectrum (base.withMaterialPhases phase wave) U U U 0 Cut)
    (geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg L S F n q)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (cover : MixedPrimaryCover (base.withMaterialPhases phase wave) U)
    (value : L → X → ℝ) (error : L → X → ℕ → ℝ)
    (price : mixedReturnFitsFour (q:=q) j dual basis (base.withMaterialPhases phase wave)
      R c m depth 0 cover.countRate cover.loss)
    (depthGain : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (smallGain : (mixedUnitFees (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth).1*
      ((c.determinant:ℝ)*base.amplitude^c.gap) ≤ 1)
    (cuts : ∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*base.amplitude^(-c.cutLoss)) :
    let site := base.withMaterialPhases phase wave
    let cell := mixedGridCell G.labels
    let raw := mixedGridWord site G.labels G.origin geometry
    let mask := fun (a : Fin G.count) (y : X) ↦ G.partition (cell a)
      ((site.chart (G.origin (cell a))).symm y)
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j dual basis (raw a).blank (site.chart (raw a).source)
      site.G site.slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (raw a) site U U U 0 (m+3+depth) (mask a)) →
    (∀ a, keep a → G.body (cell a) ⊆ (raw a).domain) →
    (∀ a, keep a → (site.chart (raw a).source).symm '' (raw a).outerBody ⊆
      site.window (raw a).source) →
    (∀ a, keep a → let w := site.amplitude^(raw a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (raw a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(raw a).determinant ∧
      w/(Real.sqrt w*(raw a).determinant) ≤ c.determinant*site.amplitude^c.gap) →
    (∀ a, keep a → (raw a).seed ≤ (c.seed:ℝ)*site.amplitude^(-c.seedLoss)) →
    let W := fun a ↦ (raw a).withFoldedSource j site U U U 0 (mask a)
    let fees := mixedUnitFees (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude fees.1 fees.2
      (site.transition m) site.δ value error
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
        P.imagField (data.packetValue b z a)) ∧
      tsupport P.realField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.imagField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        closure (RegisteredGridSpectrum.localSourceSet base phase wave G a) ∧
      (∀ b z k, k ≤ m → data.packetError b z k a ≤ site.amplitude^(119/40:ℝ)) ∧
      ∀ (r : ℕ) (β : ℝ), 0 ≤ β → ∀ (b : L) (z v : X), z ∈ site.obs b →
        2*‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640) < |G.entry a b z v v| →
        let e := site.chart b
        let strain := quarticPacketComponent e v v
          (linearStrain (I:=IM) site.σ site.reference P.realField) z
        ‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640) < |strain| ∧
          e.symm z ∈ tsupport P.realField ∧
          |strain - G.entry a b z v v| ≤ site.amplitude^(119/40:ℝ)*‖v‖^2) ∧
    quarticModeBill site 1 m data keep := by
  intro site cell raw mask keep shape slow inside inWindow band seed W fees data
  have seeds (a) (ha : keep a) :
      (raw a).seed ≤ (c.seed:ℝ)*base.amplitude^(-c.seedLoss)*
        base.δ^(-3*((0 : Fin 3).val:ℝ)/2) := by
    rw [show (-3*((0 : Fin 3).val:ℝ)/2) = 0 by norm_num,Real.rpow_zero,mul_one]
    exact seed a ha
  obtain ⟨entries,bill⟩ :=
    RegisteredGridSpectrum.purchase_mixed_entries (q:=q) j dual basis base phase wave G geometry
      R c m depth cover (by simp) (by simp) value error price depthGain smallGain cuts
      shape slow inside inWindow band seeds
  refine ⟨?_,bill⟩
  intro a ha
  obtain ⟨read,P,ready,imag,re,im,support⟩ := entries a ha
  have charge (b : L) (z : X) (k : ℕ) (hk : k ≤ m) :
      data.packetError b z k a ≤ site.amplitude^(119/40:ℝ) :=
    G.second_mixed_packet_charge j dual basis R c m depth cover
      (mixedReturnFitsFour.modes j dual basis price) depthGain smallGain
      cuts W a (shape a ha).seed_pos.le (band a ha) (seed a ha) value error b z k hk
  refine ⟨read,P,ready,imag,re,im,support,charge,?_⟩
  intro r β bn b z v obs large e strain
  obtain ⟨g,same,measured,small,heavy,hit⟩ := G.second_charged_strain data m a P read ready
    r β bn b z v obs (charge b z 0 (Nat.zero_le m)) large
  refine ⟨heavy,hit,?_⟩
  have eq : strain = G.entry a b z v v +
      data.wavelength a * (data.carrier b a z * g.transport z).re := same
  rw [eq,add_sub_cancel_left]
  exact measured.trans small

#print axioms RegisteredGridSpectrum.second_charged_strain
#print axioms RegisteredGridSpectrum.purchase_second_mixed_strain

end CriticalEmbedding.Convergence
end
