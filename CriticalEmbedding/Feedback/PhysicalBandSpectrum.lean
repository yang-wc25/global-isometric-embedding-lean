import CriticalEmbedding.Feedback.PhysicalBandRoomSum
import CriticalEmbedding.Feedback.HistoryGaussianColumn
import CriticalEmbedding.Endpoint.FixedMomentSampling

/-! Charge the simultaneous spectral failures on each original angular
law, then read the qualifying draw from the same occupied Gaussian
position used in the finite Gram sum. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


theorem occupied_test_budget {Θ Ω : Type*} [MeasurableSpace Θ] {T : Ω → Type*}
    [∀ z, Fintype (T z)] (base : Measure Θ)
    (test : ∀ z, T z → Θ → ℝ) (fee : ∀ z, T z → ℝ)
    (nn : ∀ z t, 0 ≤ fee z t) {gap budget : ℝ} (ng : 0 ≤ gap)
    (small : ∀ z, (∑ t, fee z t) * gap ≤ budget)
    (bill : ∀ z t, base (spectralFailure (test z t) gap) ≤ ENNReal.ofReal (fee z t*gap)) :
    ∀ z, base (⋃ t, spectralFailure (test z t) gap) ≤ ENNReal.ofReal budget :=
  fun z => (finite_spectral_failure_bound base (test z) (fee z) (nn z) ng (bill z)).trans
    (ENNReal.ofReal_le_ofReal (small z))

#print axioms occupied_test_budget

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

namespace SpatialGaussianFamily
variable {k : ℕ} {«ι» I P : Type*} {S : Type} [Fintype «ι»] [Fintype I] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
  (r d : {s:ℝ//0<s}) (W : CriticalEmbedding.E n → ℝ)
  (family : I → PhysicalStencil (samplingProbability G.law₀) n r)
local notation "kept" => G.paidPoints pol T C degree r d W family

local notation "room₀" => G.activeRoom pol T C degree r d W family

/-- Keep the actual sheet, integer centre and moment number of the
sampled point. This obtains ordinary separation and every other test
placed at the same centre from one simultaneous avoidance statement. -/
theorem active_room_spectrum
    (bad : ∀ a, (family a).Sites → Set Kθ)
    (miss : ∀ a j t, ((family a).rule j).node t ∉ bad a j)
    (s : (room₀).Point) :
    ∃ a : I, ∃ j : (family a).Sites, ∃ t : Fin (family a).count,
      let z := physicalLatticeSite (r:ℝ) j.val
      let θ := ((family a).rule j).node t
      let field := (G.plan a).family d z
      (room₀).code s = ((Fintype.equivFin I a).val,t.val,j.val) ∧
      z ∈ tsupport (family a).cut ∧ W z ≠ 0 ∧ (family a).cut z ≠ 0 ∧
      (room₀).positions.realPosition s = field.realPosition θ ∧
      (room₀).positions.imagPosition s = field.imagPosition θ ∧
      (room₀).mass s = G.siteMass pol T C degree a r d (fun x => W x * (family a).cut x)
        z θ (((family a).rule j).weight t) ∧
      θ ∉ bad a j ∧
      ∀ (Φ : Kθ → ℝ) (ε : ℝ), spectralFailure Φ ε ⊆ bad a j → SpectralSeparated (Φ θ) ε := by
  let p : ↥kept := s
  let a := p.val.1
  let j := p.val.2.1
  let t := p.val.2.2
  have live := G.paid_point_active pol T C degree r d W family p
  refine ⟨a,j,t,?_⟩
  intro z θ field
  exact ⟨rfl,(family a).centre_mem p.val.2,live.1,live.2,rfl,rfl,rfl,miss a j t,
    fun Φ ε sub => spectralSeparated_of_not_failure (fun failure => miss a j t (sub failure))⟩

#print axioms active_room_spectrum

/-- Reading the exact tuple on a retained point also gives both chart
fields and their common support. The solved moment weights have no
effect on the argument of the spectral test or the unweighted mark. -/
theorem joint_room_positions {τ : Type*} [Fintype τ] (q L : ℕ) (coords : Kθ → τ → ℝ)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    (R : I → ↥(physicalLatticeSites (tsupport χ) compact r) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L)
    (node : I → ↥(physicalLatticeSites (tsupport χ) compact r) → Fin L → Kθ)
    (same : ∀ a j, (R a j).node = node a j)
    (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (active : ∀ a, tsupport χ ⊆ (G.plan a).tube.centerWindow)
    (single : ∀ a, (G.menu a).size = 1)
    (low : ∀ a, (G.menu a).grade = fun _ => 0)
    (constant : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (chop : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    {ρ : ℝ} (radius : ∀ a, G.radius a d = ρ) :
    let stencil := fun a => PhysicalStencil.fromPolynomialRule q coords r χ compact (R a)
    let room := G.activeRoom pol T C degree r d W stencil
    ∀ s : room.Point, ∃ a : I, ∃ j : ↥(physicalLatticeSites (tsupport χ) compact r), ∃ t : Fin L,
      let z := physicalLatticeSite (r:ℝ) j.val
      let θ := node a j t
      let ob := site.chart i
      let m := singleHistoryMark ((G.menu a).mark θ ((d:ℝ),z)) (single a)
      let shape := fun y : X => physicalGroundCutoff n (ρ • y)
      let amp := fun side => shape • m.chartAmplitude shape (G.menu a).coordinate
        (fun _ => 0) (fun _ _ => 0) false side 0
      room.code s = ((Fintype.equivFin I a).val,t.val,j.val) ∧
      z ∈ tsupport χ ∧ W z ≠ 0 ∧ χ z ≠ 0 ∧ (R a j).node t = θ ∧
      room.mass s = G.siteMass pol T C degree a r d (fun x => W x * χ x) z θ ((R a j).weight t) ∧
      room.body s = ob.symm '' primaryCutoffBody shape z d ∧
      EqOn (room.positions.realPosition s ∘ (ob.symm : X → M))
        (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d) ob.target ∧
      EqOn (room.positions.imagPosition s ∘ (ob.symm : X → M))
        (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z d) ob.target := by
  intro stencil room s
  let p : ↥(G.paidPoints pol T C degree r d W stencil) := s
  let a := p.val.1
  let j := p.val.2.1
  let t := p.val.2.2
  have seen := (stencil a).centre_mem p.val.2
  have live := G.paid_point_active pol T C degree r d W stencil p
  have fields := G.history_stencil_positions r d stencil p.val (cap a) (active a seen)
    (single a) (low a) (constant a) (chop a) (radius a)
  have body : room.body s = (site.chart i).symm '' primaryCutoffBody
      (fun y : X => physicalGroundCutoff n (ρ • y)) (physicalLatticeSite (r:ℝ) j.val) d := by
    change (site.chart i).symm '' primaryCutoffBody
      (fun y => (G.menu a).cutoff (G.radius a d • y)) (physicalLatticeSite (r:ℝ) j.val) d = _
    rw [chop a,radius a]
  refine ⟨a,j,t,?_⟩
  rw [← congrFun (same a j) t]
  exact ⟨rfl,seen,live.1,live.2,rfl,rfl,body,fields⟩

#print axioms joint_room_positions
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
