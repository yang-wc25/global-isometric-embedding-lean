import CriticalEmbedding.Feedback.FinitePhysicalGrid

/-! Keep the spatial index and the physical fields when inactive samples are removed.
The angular law is restored before charging a centre. The Jacobian and mark scalar
are those of the actual source, even for weights that vanish. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

theorem PositiveMomentRule.original_moments {Θ V : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : Measure Θ} [IsFiniteMeasure μ] {φ : Θ → V} {N : ℕ}
    (R : PositiveMomentRule (samplingProbability μ) φ N) :
    (∑ j, μ.real univ * R.weight j) = μ.real univ ∧
    (∑ j, (μ.real univ * R.weight j) • φ (R.node j)) = ∫ θ, φ θ ∂μ := by
  constructor
  · rw [← Finset.mul_sum,R.total,mul_one]
  · simp only [mul_smul,← Finset.smul_sum,R.moment,samplingProbability_integral]

#print axioms PositiveMomentRule.original_moments

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)

theorem history_multipliers (a : I) (d : Pos) (x : X) (hx : x ∈ «D».domain)
    (active : x ∈ (G.plan a).tube.centerWindow) (θ : Kθ) :
    let z : «D».domain := ⟨x,hx⟩
    let slot := G.labels z a
    G.historyWeight pol T C degree a d x θ =
      G.historyIntensity pol T C degree d z slot.1 slot.2 *
        (G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight) := by
  intro z slot
  let t := G.historyIntensity pol T C degree d
  change ((G.mother pol a).siteIntensity t x * G.jacobian a x) *
    (if x ∈ (G.plan a).tube.centerWindow then ((G.menu a).mark θ ((d:ℝ),x)).weight else 0) = _
  rw [ite_eq_left active,mul_assoc]
  exact congrArg (fun u : ℝ => u * (G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight))
    (G.mother_intensity pol a z t)

#print axioms history_multipliers

variable (r d : {s:ℝ//0<s}) (W : CriticalEmbedding.E n → ℝ)
    (family : I → PhysicalStencil (samplingProbability G.law₀) n r)
local notation "Ix" => PhysicalStencil.Labels family
local notation "mass" => G.stencilMass pol T C degree r d W family

/-- A common atom bound uses the original law, the angular density, and
the signed history multiplied by the actual change of variables. -/
theorem stencil_masses {volumeCap densityCap historyCap gainCap : ℝ}
    (volumeBound : G.law₀.real univ ≤ volumeCap)
    (cover : ∀ a, tsupport (family a).cut ⊆ «D».domain)
    (active : ∀ a, «D».domain ⊆ (G.plan a).tube.centerWindow)
    (outer : ∀ x ∈ «D».domain, W x ∈ Icc (0:ℝ) 1)
    (inner : ∀ a x, (family a).cut x ∈ Icc (0:ℝ) 1)
    (density : ∀ a x, x ∈ «D».domain → ∀ θ, (G.weights a x θ:ℝ) ≤ densityCap)
    (intensity : ∀ (z : «D».domain) b l,
      G.historyIntensity pol T C degree d z b l ∈ Icc (0:ℝ) historyCap)
    (gain : ∀ a x, x ∈ «D».domain → ∀ θ,
      G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight ∈ Icc (0:ℝ) gainCap) :
    ∀ p : Ix, mass p ∈ Icc (0:ℝ)
      (((r:ℝ)/d)^n * (volumeCap * densityCap * (historyCap * gainCap))) := by
  intro p
  apply G.stencil_mass_bound pol T C degree r d W family p
  let a := p.1
  let x := (family a).centre p.2
  let θ := (family a).angle p.2
  have hx := cover a ((family a).centre_mem p.2)
  let z : «D».domain := ⟨x,hx⟩
  have act := active a hx
  have hd := density a x hx θ
  have hi := intensity z (G.labels z a).1 (G.labels z a).2
  have hg := gain a x hx θ
  have hW := outer x hx
  have hχ := inner a x
  have cut₀ := mul_nonneg hW.1 hχ.1
  have cut₁ := (mul_le_of_le_one_right hW.1 hχ.2).trans hW.2
  have core₀ := mul_nonneg hi.1 hg.1
  have core₁ := mul_le_mul hi.2 hg.2 hg.1 (hi.1.trans hi.2)
  have positive : (0:ℝ) ≤ G.law₀.real univ := measureReal_nonneg
  have hv := (mul_le_of_le_one_right positive cut₁).trans volumeBound
  have hn := mul_nonneg (mul_nonneg positive cut₀) (NNReal.coe_nonneg (G.weights a x θ))
  have hu := mul_le_mul hv hd (NNReal.coe_nonneg _) (positive.trans volumeBound)
  change G.law₀.real univ * (W x * (family a).cut x) * (G.weights a x θ:ℝ) *
    G.historyWeight pol T C degree a d x θ ∈ _
  rw [G.history_multipliers pol T C degree a d x hx act θ]
  exact ⟨mul_nonneg hn core₀,mul_le_mul hu core₁ core₀ (hn.trans hu)⟩

#print axioms stencil_masses

/-- Retain the original indices. No change of the quadrature rule is made. -/
def paidPoints : Finset Ix := Finset.univ.filter (fun p => mass p ≠ 0)

local notation "kept" => G.paidPoints pol T C degree r d W family

theorem paid_point_active (p : ↥kept) :
    W ((family p.val.1).centre p.val.2) ≠ 0 ∧
    (family p.val.1).cut ((family p.val.1).centre p.val.2) ≠ 0 := by
  have lit : mass p.val ≠ 0 := (Finset.mem_filter.mp p.property).2
  constructor <;> intro h <;> apply lit <;>
    simp only [stencilMass,siteMass,siteFactor,h,zero_mul,mul_zero]

theorem paid_point_sum {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : Ix → V) :
    (∑ p : ↥kept, mass p.val • f p.val) = ∑ p : Ix, mass p • f p := by
  have same : (∑ p ∈ kept, mass p • f p) = ∑ p : Ix, mass p • f p := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p hp off
    have zero : mass p = 0 := by
      by_contra h
      exact off (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [zero,zero_smul]
  rw [← Finset.sum_attach kept (fun p => mass p • f p)] at same
  exact same

#print axioms paid_point_active
#print axioms paid_point_sum

def stencilBody (p : Ix) : Set M :=
  (site.chart i).symm '' primaryCutoffBody
    (fun y => (G.menu p.1).cutoff (G.radius p.1 d • y)) ((family p.1).centre p.2) d

private theorem cutoff_image_displacement (e : OpenPartialHomeomorph M X)
    (χ : X → ℝ) (ρ : ℝ) (c : X) (w : Pos)
    (target : primaryCutoffBody (fun y => χ (ρ • y)) c w ⊆ e.target) :
    ∀ y ∈ e.symm '' primaryCutoffBody (fun t => χ (ρ • t)) c w,
      ∃ v : X, ρ • v ∈ tsupport χ ∧ e y - c = (w:ℝ) • v := by
  rintro _ ⟨z,hz,rfl⟩
  rw [e.right_inv (target hz)]
  obtain ⟨v,hv,rfl⟩ := hz
  have dilation : Continuous (fun t : X => ρ • t) := continuous_const_smul ρ
  have live : ρ • v ∈ tsupport χ := tsupport_comp_subset_preimage χ dilation hv
  exact ⟨v,live,add_sub_cancel_left c ((w:ℝ) • v)⟩

/-- Both components occupy the very same closed body in the source chart. -/
theorem stencil_body_spec
    (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (cover : ∀ a, tsupport (family a).cut ⊆ «D».domain)
    (active : ∀ a, «D».domain ⊆ (G.plan a).tube.centerWindow)
    (p : Ix) :
    let body := G.stencilBody r d family p
    let U := G.stencilPrimary r d family
    IsClosed body ∧ body ⊆ site.window i ∧
      tsupport (U.realPosition p) ⊆ body ∧ tsupport (U.imagPosition p) ⊆ body ∧
      ∀ y ∈ body, ∃ v : X, G.radius p.1 d • v ∈ tsupport (G.menu p.1).cutoff ∧
        site.chart i y - (family p.1).centre p.2 = (d:ℝ) • v := by
  intro body U
  let a := p.1
  let x := (family a).centre p.2
  let θ := (family a).angle p.2
  have hx := active a (cover a ((family a).centre_mem p.2))
  have hd : (d:ℝ) ∈ Ioc (0:ℝ) (G.plan a).cap := ⟨d.property,cap a⟩
  let B := (G.plan a).selected d hd x hx θ
  have positions := (G.plan a).family_at d hd x hx
  refine ⟨B.closedBody,B.window,?_,?_,?_⟩
  · change tsupport (((G.plan a).family d x).realPosition θ) ⊆ body
    rw [positions]
    exact B.real_spec.2.1
  · change tsupport (((G.plan a).family d x).imagPosition θ) ⊆ body
    rw [positions]
    exact B.imag_spec.2.1
  · exact cutoff_image_displacement (site.chart i) (G.menu a).cutoff (G.radius a d) x d B.target

#print axioms stencil_body_spec

theorem stencil_body_distance {scale R : ℝ} (hs : 0 < scale)
    (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (cover : ∀ a, tsupport (family a).cut ⊆ «D».domain)
    (active : ∀ a, «D».domain ⊆ (G.plan a).tube.centerWindow)
    (radius : ∀ a, scale ≤ |G.radius a d|)
    (window : ∀ a, ∀ v ∈ tsupport (G.menu a).cutoff, ‖v‖ ≤ R)
    (p : Ix) (y : M) (hy : y ∈ G.stencilBody r d family p) :
    let x := physicalLatticeSite (r:ℝ) p.2.1.val
    ‖site.chart i y - x‖ ≤ (d:ℝ)*(R/scale) ∧
    ∀ j : Fin n, |(site.chart i y - x) j| ≤ (d:ℝ)*(R/scale) := by
  intro x
  obtain ⟨v,hv,eq⟩ := (G.stencil_body_spec r d family cap cover active p).2.2.2.2 y hy
  have h := window p.1 _ hv
  rw [norm_smul,Real.norm_eq_abs] at h
  have dist : ‖site.chart i y - x‖ ≤ (d:ℝ)*(R/scale) := by
    change ‖site.chart i y - (family p.1).centre p.2‖ ≤ _
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
    apply mul_le_mul_of_nonneg_left _ d.property.le
    exact (le_div_iff₀ hs).mpr ((mul_comm ..).trans_le
      ((mul_le_mul_of_nonneg_right (radius p.1) (norm_nonneg v)).trans h))
  refine ⟨dist,fun j => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ j).trans dist

#print axioms stencil_body_distance
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
