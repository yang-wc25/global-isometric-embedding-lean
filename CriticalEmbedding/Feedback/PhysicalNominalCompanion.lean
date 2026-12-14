import CriticalEmbedding.Feedback.PhysicalBandSpectrum
import CriticalEmbedding.Feedback.PhysicalBroadMark

/-! Both positions at the same labelled site. The full angular tuple
fixes the nominal pair, while the return profiles give a second pair
on that very cutoff body. No replacement of a sheet or slot occurs. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

namespace SpatialGaussianFamily
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- A comparison on a single common body, before multiplying both
pairs by the same square root of the mass. -/
def NominalCompanion (ob : OpenPartialHomeomorph M X) (window : Set M)
    (z : X) (d : Pos) (ρ c value : ℝ)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (coord : Fin n → StrongDual ℝ X)
    (f₀ g₀ u v : M → Y) : Prop :=
  let shape := fun y : X => physicalGroundCutoff n (ρ • y)
  let amp := fun side => shape • m.chartAmplitude shape coord
    (fun _ => 0) (fun _ _ => 0) false side 0
  let body := ob.symm '' primaryCutoffBody shape z d
  ‖broadEntries 0 m‖ ≤ value ∧ (∀ x, c*‖x‖^2 ≤ m.damping x x) ∧
  IsClosed body ∧ body ⊆ window ∧
  tsupport f₀ ⊆ body ∧ tsupport g₀ ⊆ body ∧ tsupport u ⊆ body ∧ tsupport v ⊆ body ∧
  EqOn (f₀ ∘ (ob.symm : X → M))
    (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d) ob.target ∧
  EqOn (g₀ ∘ (ob.symm : X → M))
    (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z d) ob.target

#print axioms NominalCompanion

variable {k : ℕ} {«ι» I P : Type*} {S : Type} [Fintype «ι»] [Fintype I] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
  (r d : {s:ℝ//0<s}) (W : CriticalEmbedding.E n → ℝ)

theorem joint_nominal_companion {τ : Type*} [Fintype τ] (q L : ℕ) (coords : Kθ → τ → ℝ)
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
    ∀ (s : room.Point) (a : I) (j : ↥(physicalLatticeSites (tsupport χ) compact r)) (t : Fin L),
    room.code s = ((Fintype.equivFin I a).val,t.val,j.val) →
    let z := physicalLatticeSite (r:ℝ) j.val
    let θ := node a j t
    let m := singleHistoryMark ((G.menu a).mark θ ((d:ℝ),z)) (single a)
    let field := (G.plan a).family d z
    ∀ (u v : M → Y) (c value : ℝ),
    ‖broadEntries 0 m‖ ≤ value → (∀ x, c*‖x‖^2 ≤ m.damping x x) →
    IsClosed (room.body s) → room.body s ⊆ site.window i →
    tsupport (room.positions.realPosition s) ⊆ room.body s →
    tsupport (room.positions.imagPosition s) ⊆ room.body s →
    tsupport u ⊆ room.body s → tsupport v ⊆ room.body s →
    NominalCompanion (site.chart i) (site.window i) z d ρ c value m (G.menu a).coordinate
      (field.realPosition θ) (field.imagPosition θ) u v := by
  intro stencil room s a j t code
  let p : ↥(G.paidPoints pol T C degree r d W stencil) := s
  let a₀ := p.val.1
  let j₀ : ↥(physicalLatticeSites (tsupport χ) compact r) := p.val.2.1
  let t₀ : Fin L := p.val.2.2
  change ((Fintype.equivFin I a₀).val,t₀.val,j₀.val) =
    ((Fintype.equivFin I a).val,t.val,j.val) at code
  have ea : a₀ = a := (Fintype.equivFin I).injective (Fin.ext (congrArg Prod.fst code))
  have ej : j₀ = j := Subtype.ext (congrArg (fun x : ℕ × ℕ × (Fin n → ℤ) => x.2.2) code)
  have et : t₀ = t := Fin.ext (congrArg (fun x : ℕ × ℕ × (Fin n → ℤ) => x.2.1) code)
  subst a
  subst j
  subst t
  rw [← congrFun (same a₀ j₀) t₀]
  intro z θ m field u v c value bound floor closed inside tf tg tu tv
  have seen := (stencil a₀).centre_mem p.val.2
  have fields := G.history_stencil_positions r d stencil p.val (cap a₀) (active a₀ seen)
    (single a₀) (low a₀) (constant a₀) (chop a₀) (radius a₀)
  have body : room.body s = (site.chart i).symm '' primaryCutoffBody
      (fun y : X => physicalGroundCutoff n (ρ • y)) z d := by
    change (site.chart i).symm '' primaryCutoffBody
      (fun y => (G.menu a₀).cutoff (G.radius a₀ d • y)) z d = _
    rw [chop a₀,radius a₀]
  rw [body] at closed inside tf tg tu tv
  exact ⟨bound,floor,closed,inside,tf,tg,tu,tv,fields⟩

#print axioms joint_nominal_companion
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
