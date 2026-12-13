import CriticalEmbedding.Coefficients.NativeCriticalGraphGeometry
import CriticalEmbedding.Coefficients.NativeFourDirectionFiber

/-! The reference graph and the rotating coefficient fields on its
actual horizontal coordinate. The vertical height is constructed from
the compact manifold and debited on every tangent pair before the
horizontal coordinate is scaled. -/

noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Bundle Manifold Topology Matrix MeasureTheory GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Reference Stress Continuation Incidence Incidence.OldRows Incidence.MasterGroup
  Incidence.FundedBaseline Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister
  DenseFundedCharacters DenseRewrittenFunding FundedInertia
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff MeasureTheory BigOperators Classical AtlasParameterInstances

-- The two half-reserves give the graph a quarter of the original metric.
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Final" => CriticalEmbedding.E (criticalDim n)
local notation "Vert" => CriticalEmbedding.E Q

-- Read the intrinsic distance with the same fiber norm as the height margins.
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- The horizontal start is exactly the reference chapter's R02 input.
It is shared by the differential of the short graph and every
coefficient elected for further correction of that graph. -/
theorem original_four_directions_on_critical_graph (hn : originalFourThreshold≤n)
    (g : Draft.Metric n M) (horizontal : Draft.horizontalStart n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) (ord : lo≤hi) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (u : M → Amb) (b₀ : M → CriticalEmbedding.E (2*n+1))
      (t δ cb db : ℝ) (reserve : Draft.Metric n M),0<t ∧ 0<δ ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let f := t • u
      let b := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      let F := criticalGraphCoordinates n h₇ ∘ referenceGraph f b δ
      let d := fun x y : M => (riemannianEDist IM x y).toReal
      ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧ ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
        (∀ x,criticalHorizontalRead h₇ (F x)=f x) ∧
        (∀ x,criticalHeightReadout n h₇ (F x)=δ • b x) ∧
        (∀ x v w,reserve.inner x v w=g.inner x v w-δ^2*inducedMetric (I := IM) b x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤reserve.inner x v v) ∧
        ContMDiff IM 𝓘(ℝ,Final) ∞ F ∧ IsClosedEmbedding F ∧
        (∀ x,Injective (mfderiv IM 𝓘(ℝ,Final) F x)) ∧
        (∀ x v,(1/4:ℝ)*g.inner x v v≤g.inner x v v-inducedMetric (I := IM) F x v v) ∧
        Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) d cb db ∧ Draft.heightMargins F d cb db ∧
        FourDirectionData f inj g U Nmin lo hi ord := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,h₀,embed,hf,inj,hor,vert,exactReserve,half,
    smooth,closed,injF,quarter,heightF,fullHeight⟩ := criticalGraphWithReserve h₇ g horizontal
  exact ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,h₀,embed,hf,inj,hor,vert,exactReserve,half,
    smooth,closed,injF,quarter,heightF,fullHeight,
    exists_native_four_directions hn (t • u) hf inj g U hU Nmin lo hi hl ord⟩

#print axioms original_four_directions_on_critical_graph
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
