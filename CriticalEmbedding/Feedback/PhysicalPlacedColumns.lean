import CriticalEmbedding.Feedback.PhysicalSameColumns

/-! Retain the actual submitted data alongside a solved column. -/

noncomputable section
open Set Function IsManifold Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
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
variable [DecidableEq «ι»] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
universe uVisit

/-- The indicated amplitude pair is tied to the same label, lattice point,
raw angular weight and submitted mark as the positive point. The indexed
relation can record the full trajectory of each Hermite return. -/
theorem joint_room_placements {τ : Type*} [Fintype τ] (q L : ℕ) (coords : Kθ → τ → ℝ)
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
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J order : ℕ)
    (maxRadius maxC width α K : ℝ) (wide : 2 ≤ maxRadius)
    (radius : ∀ a, G.radius a d = site.amplitude^par.β)
    (keep : I → ↥(physicalLatticeSites (tsupport χ) compact r) → Fin L → (M → Y) → (M → Y) → Prop)
    (solve : ∀ a : I, ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r), ∀ t : Fin L,
      let z := physicalLatticeSite (r:ℝ) j.val
      let θ := node a j t
      let ob := site.chart i
      let m := singleHistoryMark ((G.menu a).mark θ ((d:ℝ),z)) (single a)
      let shape := fun y : X => physicalGroundCutoff n (site.amplitude^par.β • y)
      let amp := fun side => shape • m.chartAmplitude shape (G.menu a).coordinate
        (fun _ => 0) (fun _ _ => 0) false side 0
      let body := ob.symm '' primaryCutoffBody shape z d
      z ∈ tsupport χ → W z ≠ 0 → χ z ≠ 0 →
      ∃ c ≤ maxC, ∃ price ≤ K, ∃ u v : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v ∧
      tsupport u ⊆ body ∧ tsupport v ⊆ body ∧ keep a j t u v ∧
      ∀ (U V : QuarticWeight n M) (k : Fin U.count) (l : Fin V.count),
      EqOn (U.realField k ∘ (ob.symm : X → M))
        (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d) ob.target →
      EqOn (U.imagField k ∘ (ob.symm : X → M))
        (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z d) ob.target →
      V.realField l = u → V.imagField l = v →
      SolvedColumn.{_,_,_,uVisit} (W:=U) (T:=V) S par J order 2 c width α price site d i k l body) :
    let stencil := fun a => PhysicalStencil.fromPolynomialRule q coords r χ compact (R a)
    let room := G.activeRoom pol T C degree r d W stencil
    ∀ p : room.Point, ∃ u v : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v ∧
      tsupport u ⊆ room.body p ∧ tsupport v ⊆ room.body p ∧
      (∃ (a : I) (j : ↥(physicalLatticeSites (tsupport χ) compact r)) (t : Fin L),
        let z := physicalLatticeSite (r:ℝ) j.val
        room.code p = ((Fintype.equivFin I a).val,t.val,j.val) ∧
        (R a j).node t = node a j t ∧
        room.mass p = G.siteMass pol T C degree a r d (fun x => W x * χ x) z (node a j t) ((R a j).weight t) ∧
        keep a j t u v) ∧
      ∀ (U V : QuarticWeight n M) (k : Fin U.count) (l : Fin V.count),
        U.realField k = room.positions.realPosition p →
        U.imagField k = room.positions.imagPosition p →
        V.realField l = u → V.imagField l = v →
        SolvedColumn.{_,_,_,uVisit} (W:=U) (T:=V) S par J order maxRadius maxC width α K
          site d i k l (room.body p) := by
  intro stencil room p
  obtain ⟨a,j,t,code,mem,paid,live,sampled,charge,body,realPos,imagPos⟩ :=
    G.joint_room_positions pol T C degree r d W q L coords χ compact R node same cap active
      single low constant chop radius p
  obtain ⟨c,hc,price,hp,u,v,su,sv,tu,tv,retained,pair⟩ := solve a j t mem paid live
  have support : room.body p = _ := body
  rw [support]
  refine ⟨u,v,su,sv,tu,tv,⟨a,j,t,code,sampled,charge,retained⟩,?_⟩
  intro U V k l realEq imagEq left right
  exact (pair U V k l (by rw [realEq]; exact realPos) (by rw [imagEq]; exact imagPos) left right).mono wide hc hp

#print axioms joint_room_placements
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
