import CriticalEmbedding.Feedback.PhysicalBandRoomSum

/-! Recover the complete table from the occupied columns. A slot with
zero charge has no contribution. A positive slot retains exactly its
original label, pair of positions, and weight. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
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

variable {Axis : Type*} [Fintype Axis]
  (q L : ℕ) (coords : Kθ → Axis → ℝ) (χ : X → ℝ) (compact : HasCompactSupport χ)
local notation "Sites" => ↥(physicalLatticeSites (tsupport χ) compact r)
variable (R : I → Sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axis) q) coords) L)
    (node : I → Sites → Fin L → Kθ)
    (same : ∀ j a, (R j a).node = node j a)
local notation "stencils" => (fun j => PhysicalStencil.fromPolynomialRule q coords r χ compact (R j))

include same in
theorem unpruned_site_masses (atom : ℝ) (nn : 0 ≤ atom) :
    let family := stencils
    let room := G.activeRoom pol T C degree r d W family
    (∀ p : room.Point, room.mass p ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * atom)) →
    ∀ (j : I) (a : Sites) (b : Fin L),
      let z := physicalLatticeSite (r:ℝ) a.val
      let θ := node j a b
      let charge := G.siteMass pol T C degree j r d (fun x => W x * χ x) z θ ((R j a).weight b)
      let field := (G.plan j).family d z
      charge ∈ Icc (0:ℝ) (((r:ℝ)/d)^n * atom) ∧
      (0 < charge ↔ ∃! p : room.Point,
        room.code p = ((Fintype.equivFin I j).val,b.val,a.val) ∧
        room.mass p = charge ∧
        room.positions.realPosition p = field.realPosition θ ∧
        room.positions.imagPosition p = field.imagPosition θ) := by
  intro family room paid j a b z θ charge field
  let p : PhysicalStencil.Labels family := ⟨j,a,b⟩
  have angle : (family j).angle (a,b) = θ := congrFun (same j a) b
  have eq : G.stencilMass pol T C degree r d W family p = charge := by
    dsimp only [charge,θ]
    exact congrArg (fun t => G.siteMass pol T C degree j r d (fun x => W x * χ x) z t ((R j a).weight b)) (congrFun (same j a) b)
  have point (live : charge ≠ 0) :
      p ∈ G.paidPoints pol T C degree r d W family :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p,fun h => live (eq.symm.trans h)⟩
  constructor
  · by_cases zero : charge = 0
    · rw [zero]
      exact ⟨le_rfl,mul_nonneg (pow_nonneg (div_nonneg r.property.le d.property.le) _) nn⟩
    have bounds := paid ⟨p,point zero⟩
    rw [← eq]
    exact ⟨bounds.1.le,bounds.2⟩
  constructor
  · intro pos
    let p₀ : room.Point := ⟨p,point pos.ne'⟩
    refine ⟨p₀,⟨rfl,eq,congrArg field.realPosition angle,congrArg field.imagPosition angle⟩,?_⟩
    intro p₁ hp
    exact (G.active_room_indices pol T C degree r d W family (L:=L) (fun _ => rfl)).1 hp.1
  · rintro ⟨p₀,⟨_,amount,_⟩,_⟩
    exact (paid p₀).1.trans_eq amount

#print axioms unpruned_site_masses
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
