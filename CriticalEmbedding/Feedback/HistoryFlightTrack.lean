import CriticalEmbedding.Feedback.PhysicalHistorySupport
import CriticalEmbedding.Endpoint.MaterialTargetJets

/-! Actual centre paths on the physical band. On the closed support of
the scaled angular cutoff the entire segment stays inside the purchased
collar. Outside that support the physical amplitude vanishes as a germ,
including when the shifted centre is outside the coefficient buffer. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- All intermediate centres of the Taylor formula fit in the same
chart as the endpoint. The larger closed observation support is allowed. -/
theorem flight_segment (w d : Pos) {ρ : ℝ} (pos : 0 < ρ)
    (flight : (d:ℝ)*(2/ρ) ≤ (w:ℝ)) {z c y : X} (hz : z ∈ closedBall c (8*(w:ℝ)))
    (lit : ρ • y ∈ closedBall (0:X) 2) :
    ∀ s ∈ Icc (0:ℝ) (d:ℝ), z-s • y ∈ closedBall c (16*(w:ℝ)) := by
  have reach : ‖y‖ ≤ 2/ρ := by
    apply (le_div_iff₀' pos).mpr
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos pos] using lit
  intro s hs
  have close : dist (z-s • y) z ≤ (w:ℝ) := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 reach (norm_nonneg y) d.property.le).trans flight
  exact Metric.mem_closedBall.mpr ((dist_triangle _ z c).trans
    ((add_le_add close (Metric.mem_closedBall.mp hz)).trans (by linarith only [w.property])))

#print axioms flight_segment

private theorem flight_dead_slot {J : Type*} [Fintype J] (m : PolynomialMark J n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (ρ : ℝ) (y u v : X) (off : ρ • y ∉ tsupport χ) :
    m.cutSlot χ coord grade multi ρ y u v = 0 := by
  let amp := m.chartAmplitude χ coord grade multi true
  have scaleCont : Continuous (fun w : X => ρ • w) := continuous_const_smul ρ
  have outside : ∀ᶠ w in 𝓝 y, ρ • w ∉ tsupport χ :=
    (scaleCont.continuousAt (x := y)).preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds off)
  have vanish (im : Bool) : amp im ρ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [outside] with w hw
    simp [amp,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hw]
  change m.weight * kernel m.frequency (amp false ρ) (amp true ρ) m.width y u v = 0
  simp [kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜 := ℝ),
    (vanish true).fderiv_eq (𝕜 := ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}

namespace Coefficients

theorem flight_amplitude_off (E₀ : G.Coefficients a t)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (d : Pos) (cap : (d:ℝ) ≤ (G.plan a).cap) (y : X)
    (off : G.radius a d • y ∉ tsupport (G.menu a).cutoff) :
    EqOn (fun z => ((G.mother pol a).atNativeCenter z).physicalAmplitude t y d)
      (fun _ => (0 : StrongDual ℝ S)) (site.chart i).target := by
  intro z hz
  let L := G.mother pol a
  let b := nativeSlotBasis n
  change (L.atNativeCenter z).physicalAmplitude t y d = (0 : StrongDual ℝ S)
  apply L.transport.injective
  rw [map_zero]
  apply «D».nativeSlotMap_injective
  funext j
  change L.transport ((L.atNativeCenter z).physicalAmplitude t y d)
    («D».stress.symm (symmetricSquareProduct X (b j.1) (b j.2))) = 0
  have read := E₀.physicalAmplitude_cutSlot pol ⟨d.property,cap⟩ z y (b j.1) (b j.2) hz
    (fun hit => (off hit).elim)
  exact read.trans (integral_eq_zero_of_ae (ae_of_all _ fun θ => flight_dead_slot _ _ _ _ _ _ _ _ _ off))

/-- The price estimates need primitive jets only in the first case.
In the other case the actual term is absent and the polynomial pays
an arbitrary extra power of the cutoff radius by Gaussian absorption. -/
theorem flight_amplitude_track (E₀ : G.Coefficients a t)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (w d : Pos) (cap : (d:ℝ) ≤ (G.plan a).cap)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (pos : 0 < G.radius a d) (flight : (d:ℝ)*(2/G.radius a d) ≤ (w:ℝ))
    (tube : E₀.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (c : X) (inner : «D».support ⊆ closedBall c (8*(w:ℝ)))
    (outer : closedBall c (16*(w:ℝ)) ⊆ «D».domain)
    (z : X) (hz : z ∈ «D».support) (y : X) :
    let physical := fun x => ((G.mother pol a).atNativeCenter x).physicalAmplitude t y d
    ((∀ s ∈ Icc (0:ℝ) (d:ℝ), z-s • y ∈ «D».domain) ∧
      (physical =ᶠ[𝓝 z] fun x => E₀.cutAngularMean (G.radius a d) (((d:ℝ),x-(d:ℝ) • y),y))) ∨
      (1 ≤ G.radius a d * ‖y‖ ∧ (physical =ᶠ[𝓝 z] fun _ => 0)) := by
  intro physical
  have target := (site.chart i).open_target.mem_nhds («D».inside («D».buffered hz))
  have support : tsupport (G.menu a).cutoff = closedBall (0:X) 2 := by
    rw [cut]
    let χ : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    exact χ.tsupport_eq
  by_cases lit : G.radius a d • y ∈ tsupport (G.menu a).cutoff
  · have path (s : ℝ) (hs : s ∈ Icc 0 (d:ℝ)) : z-s • y ∈ «D».domain :=
      outer (flight_segment w d pos flight (inner hz) (support ▸ lit) s hs)
    refine Or.inl ⟨path,?_⟩
    have shift : Continuous (fun x : X => x-(d:ℝ) • y) := continuous_id.sub continuous_const
    have moved := (shift.continuousAt (x:=z)).preimage_mem_nhds
      («D».openDomain.mem_nhds (path d ⟨d.property.le,le_rfl⟩))
    filter_upwards [target,moved] with x hx active
    apply E₀.physicalAmplitude_eq_cut_slots (pol:=pol) ⟨d.property,cap⟩ x y hx
    rw [tube]
    exact active
  · refine Or.inr ⟨?_,(E₀.flight_amplitude_off pol d cap y lit).eventuallyEq_of_mem target⟩
    rw [support,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at lit
    exact (by norm_num : (1:ℝ) ≤ 2).trans (lt_of_not_ge lit).le

#print axioms flight_amplitude_off
#print axioms flight_amplitude_track

end Coefficients
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
