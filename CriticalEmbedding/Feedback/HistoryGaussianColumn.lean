import CriticalEmbedding.Feedback.StencilPrimary
import CriticalEmbedding.Feedback.GroundParameterMenu

/-! # Reading an actual nominal column

The sampling rule has already paid the centre partition, angular mass
and density. The field of a single column therefore has unit weight.
Its chart amplitude retains the original mark, cutoff and centre. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable {n k : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

/-- A change of index along the known cardinality of the polynomial
menu. Even the width and weight of the submitted mark are preserved. -/
def singleHistoryMark {s : ℕ} (m : PolynomialMark (Fin s) n (criticalDim n))
    (hs : s = 1) : PolynomialMark (Fin 1) n (criticalDim n) := by
  subst s
  exact m

theorem single_history_mark {s : ℕ} (m : PolynomialMark (Fin s) n (criticalDim n))
    (hs : s = 1) (coord : Fin n → StrongDual ℝ X) (ρ : ℝ) :
    let a := singleHistoryMark m hs
    let shape := fun y : X => physicalGroundCutoff n (ρ • y)
    a.frequency = m.frequency ∧
      ∀ side, m.chartAmplitude (physicalGroundCutoff n) coord
        (fun _ => 0) (fun _ _ => 0) true side ρ =
        shape • a.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false side 0 := by
  subst s
  intro a shape
  refine ⟨rfl,?_⟩
  intro side
  funext y
  let f := relativeFactor (fun t => m.damping t t) y
  exact smul_comm f (shape y) (m.chirped coord (fun _ => 0) (fun _ _ => 0) side y)

#print axioms singleHistoryMark
#print axioms single_history_mark

private theorem history_dilated_support {ρ : ℝ} (pos : 0 < ρ) :
    tsupport (fun y : X => physicalGroundCutoff n (ρ • y)) ⊆ closedBall (0:X) (2/ρ) := by
  let bump : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
  let f : X → X := fun y => ρ • y
  have cont : Continuous f := continuous_id.const_smul ρ
  intro y hy
  have mem : f y ∈ tsupport (bump : X → ℝ) :=
    tsupport_comp_subset_preimage (bump : X → ℝ) cont hy
  rw [bump.tsupport_eq,mem_closedBall,dist_zero_right] at mem
  change ‖ρ • y‖ ≤ 2 at mem
  rw [norm_smul,Real.norm_of_nonneg pos.le] at mem
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ pos,mul_comm]
  exact mem

/-- The compact support body remains at the exact stencil centre.
The radius 2 is fixed before choosing the physical width. -/
theorem history_column_body (z : X) (w : Pos) {ρ : ℝ} (pos : 0 < ρ) :
    let shape := fun y : X => physicalGroundCutoff n (ρ • y)
    let K := primaryCutoffBody shape z w
    IsCompact K ∧ ∀ x ∈ K, ‖x-z‖ ≤ (w:ℝ)*(2/ρ) := by
  intro shape K
  have sub : tsupport shape ⊆ closedBall (0:X) (2/ρ) := history_dilated_support pos
  have compact : HasCompactSupport shape :=
    (isCompact_closedBall (0:X) (2/ρ)).of_isClosed_subset (isClosed_tsupport shape) sub
  refine ⟨primaryCutoffBody_compact shape compact z w,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have bound : ‖y‖ ≤ 2/ρ := by simpa only [mem_closedBall,dist_zero_right] using sub hy
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg w.property.le]
  exact mul_le_mul_of_nonneg_left bound w.property.le

#print axioms history_column_body

variable {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] [BorelSpace P] in
/-- Read the real and imaginary fields on the whole chart, including
the portion outside the cutoff. In particular the chart may be
restricted to any of the material windows of the same owner. -/
theorem history_stencil_positions (G : SpatialGaussianFamily A I) (r w : Pos)
    (family : I → PhysicalStencil (samplingProbability G.law₀) n r)
    (p : PhysicalStencil.Labels family)
    (cap : (w:ℝ) ≤ (G.plan p.1).cap)
    (active : (family p.1).centre p.2 ∈ (G.plan p.1).tube.centerWindow)
    (single : (G.menu p.1).size = 1)
    (low : (G.menu p.1).grade = fun _ => 0)
    (constant : (G.menu p.1).multi = fun _ _ => 0)
    (chop : (G.menu p.1).cutoff = physicalGroundCutoff n)
    {ρ : ℝ} (radius : G.radius p.1 w = ρ) :
    let U := G.stencilPrimary r w family
    let z := (family p.1).centre p.2
    let θ := (family p.1).angle p.2
    let ob := site.chart i
    let m := singleHistoryMark ((G.menu p.1).mark θ ((w:ℝ),z)) single
    let shape := fun y : X => physicalGroundCutoff n (ρ • y)
    let amp := fun side => shape • m.chartAmplitude shape (G.menu p.1).coordinate
      (fun _ => 0) (fun _ _ => 0) false side 0
    EqOn (U.realPosition p ∘ (ob.symm : X → M))
      (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w) ob.target ∧
    EqOn (U.imagPosition p ∘ (ob.symm : X → M))
      (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w) ob.target := by
  intro U z θ ob m shape amp
  let a := (G.menu p.1).mark θ ((w:ℝ),z)
  have fields := single_history_mark a single (G.menu p.1).coordinate ρ
  have same (side : Bool) :
      a.chartAmplitude (G.menu p.1).cutoff (G.menu p.1).coordinate (G.menu p.1).grade
        (G.menu p.1).multi true side (G.radius p.1 w) = amp side := by
    rw [chop,low,constant,radius]
    exact fields.2 side
  have hd : (w:ℝ) ∈ Ioc (0:ℝ) (G.plan p.1).cap := ⟨w.property,cap⟩
  let c := a.chartAmplitude (G.menu p.1).cutoff (G.menu p.1).coordinate (G.menu p.1).grade
    (G.menu p.1).multi true
  have real (x : X) (hx : x ∈ ob.target) :
      (U.realPosition p ∘ (ob.symm : X → M)) x =
        GaussianPrimary.realPosition a.frequency (c false (G.radius p.1 w))
          (c true (G.radius p.1 w)) z w x :=
    ((G.plan p.1).family_chart_germs hd active θ hx).1.eq_of_nhds
  have imag (x : X) (hx : x ∈ ob.target) :
      (U.imagPosition p ∘ (ob.symm : X → M)) x =
        GaussianPrimary.imagPosition a.frequency (c false (G.radius p.1 w))
          (c true (G.radius p.1 w)) z w x :=
    ((G.plan p.1).family_chart_germs hd active θ hx).2.eq_of_nhds
  have fr : m.frequency = a.frequency := fields.1
  have er : c false (G.radius p.1 w) = amp false := same false
  have ei : c true (G.radius p.1 w) = amp true := same true
  constructor
  · intro x hx
    rw [real x hx,er,ei,fr]
  · intro x hx
    rw [imag x hx,er,ei,fr]

#print axioms history_stencil_positions

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
