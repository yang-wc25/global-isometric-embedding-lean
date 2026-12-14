import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial
import CriticalEmbedding.Feedback.HistoryNativeReading

/-! Identify the two Taylor polynomials in the continuous physical mean.
The width derivative is taken through the original angular measure.
The centre derivative uses the signed physical displacement, with the
offset frozen. Neither step changes the angular family or its density. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary

namespace SpatialGaussianFamily
variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "X" => CriticalEmbedding.E n
local notation "Wide" => ((P × (ℝ × X)) × X)

section Angular
variable {Θ V : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The scalar derivative is evaluated only after the full derivative
has passed through the integral. This justifies the factorial and the
actual signed direction at every order, including zero. -/
theorem angular_width_jet (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → P) (ck : Continuous key)
    (f : Wide → V) (sf : ContDiff ℝ ∞ f) (x y : X) (j : ℕ) :
    angularIntegral μ key (materialWidthCoefficient j f) (x,y) =
      ((j.factorial:ℝ)⁻¹) • iteratedDeriv j (fun d : ℝ => angularIntegral μ key f ((d,x),y)) 0 := by
  let h := fun p : P × ℝ => f ((p.1,(p.2,x)),y)
  have sh : ContDiff ℝ ∞ h := sf.comp
    ((contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk contDiff_const)
  let obs := compactParameterObservation univ isOpen_univ univ isOpen_univ h sh.contDiffOn
    key ck (fun _ _ _ => mem_univ _) j
  let ev : (ℝ [×j]→L[ℝ] V) →L[ℝ] V :=
    ((j.factorial:ℝ)⁻¹) • ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ) V (fun _ => 1)
  have hz : (0:ℝ) ∈ obs.domain := mem_univ _
  change (∫ θ, materialWidthCoefficient j f ((key θ,x),y) ∂μ) =
    ((j.factorial:ℝ)⁻¹) • iteratedDeriv j (obs.mean μ) 0
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change _ = ev (iteratedFDeriv ℝ j (obs.mean μ) 0)
  rw [obs.mean_jet μ j (by omega) hz,← ev.integral_comp_comm (obs.jet_integrable μ j (by omega) hz)]
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  change materialWidthCoefficient j f ((key θ,x),y) = ev (obs.jet j 0 θ)
  rw [materialWidthCoefficient_apply j f sf,iteratedDeriv_eq_iteratedFDeriv] <;> rfl

#print axioms angular_width_jet

/-- No regularity of a representative away from the physical room is
needed to extract the original centre coefficients. -/
theorem flight_ray_series {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Z → V) (x u : Z) (d : ℝ) (q : ℕ) :
    frechetTaylor f q x (d • u) =
      ∑ j ∈ Finset.range (q+1), d^j • (((j.factorial:ℝ)⁻¹) •
        iteratedFDeriv ℝ j f x (fun _ => u)) := by
  apply Finset.sum_congr rfl
  intro j _
  have scale := (iteratedFDeriv ℝ j f x).toMultilinearMap.map_smul_univ
    (fun _ : Fin j => d) (fun _ => u)
  change iteratedFDeriv ℝ j f x (fun _ => d • u) = _ at scale
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at scale
  rw [scale,smul_comm]
  rfl

#print axioms flight_ray_series
end Angular

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {k : ℕ} {«ι» M I : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}

theorem Coefficients.uncut_angular_smooth (E₀ : G.Coefficients a t) :
    ContDiff ℝ ∞ (E₀.cutAngularMean 0) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have sf : ContDiff ℝ ∞ E₀.historyTensor := by
    unfold Coefficients.historyTensor
    exact gaussianTensorRead_smooth _ _
  exact angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val E₀.historyTensor sf

theorem Coefficients.uncut_width_coefficient (E₀ : G.Coefficients a t)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (j : ℕ) (x : X) (hx : x ∈ «D».domain) (y : X) :
    (G.mother pol a).toTaylor.centerAmplitude t j y x =
      ((j.factorial:ℝ)⁻¹) • iteratedDeriv j (fun d : ℝ => E₀.cutAngularMean 0 ((d,x),y)) 0 := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have sf : ContDiff ℝ ∞ E₀.historyTensor := by
    unfold Coefficients.historyTensor
    exact gaussianTensorRead_smooth _ _
  refine Eq.trans ?_ (angular_width_jet G.law₀ ((↑) : Kθ → P) continuous_subtype_val
    E₀.historyTensor sf x y j)
  exact GaussianSourcePlan.material_centerAmplitude_eq E₀.smooth E₀.smoothDensity
    (Kθ ×ˢ ({(0:ℝ)} ×ˢ E₀.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod E₀.compact))
    E₀.floor.choose E₀.floor.choose_spec.1 E₀.floor.choose_spec.2 E₀.openBuffer
    (E₀.realization (pol:=pol)) j x y (E₀.centers x hx) (Or.inl MeasurableEmbedding.id)

#print axioms Coefficients.uncut_angular_smooth
#print axioms Coefficients.uncut_width_coefficient

/-- The width polynomial is evaluated at the shifted centre. -/
theorem Coefficients.uncut_width_series (E₀ : G.Coefficients a t)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (x : X) (hx : x ∈ «D».domain) (y : X) (d : ℝ) (q : ℕ) :
    frechetTaylor (fun p : ℝ × X => E₀.cutAngularMean 0 (p,y)) q (0,x) (d,0) =
      ∑ j ∈ Finset.range (q+1), d^j • (G.mother pol a).toTaylor.centerAmplitude t j y x := by
  let f := fun p : ℝ × X => E₀.cutAngularMean 0 (p,y)
  have sf : ContDiff ℝ ∞ f := E₀.uncut_angular_smooth.comp (contDiff_id.prodMk contDiff_const)
  let u : ℝ × X := (1,0)
  let L := ContinuousLinearMap.inl ℝ ℝ X
  have point (s : ℝ) : ((0,x):ℝ × X) + L s = (s,x) := by simp [L]
  change frechetTaylor f q (0,x) (d,0) = _
  rw [show ((d,0):ℝ × X) = d • u by simp [u],flight_ray_series]
  apply Finset.sum_congr rfl
  intro j _
  have jets := material_affine_slice_jet f sf (0,x) L 0 j
  simp only [point] at jets
  rw [E₀.uncut_width_coefficient pol j x hx y,iteratedDeriv_eq_iteratedFDeriv]
  change _ = d^j • (((j.factorial:ℝ)⁻¹) •
    iteratedFDeriv ℝ j (fun s : ℝ => f (s,x)) 0 (fun _ => 1))
  rw [jets] <;> rfl

/-- Expand the same centre coefficient in the direction -y. The power
of d is outside the readout and the factorial stays in nativeReading. -/
theorem native_center_series (G : SpatialGaussianFamily A I)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (a : I) (t : MeanIntensityField A) (j : ℕ) (z y : X) (d : ℝ) (q : ℕ) :
    G.transport a (frechetTaylor ((G.mother pol a).toTaylor.centerAmplitude t j y) q z (d • (-y))) =
      ∑ r ∈ Finset.range (q+1), d^r • G.nativeReading pol a t j r y z := by
  rw [flight_ray_series,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul] <;> rfl

#print axioms Coefficients.uncut_width_series
#print axioms native_center_series

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
