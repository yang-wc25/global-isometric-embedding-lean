import CriticalEmbedding.Feedback.SpatialRawIntegerPacket
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-! On the physical radial stencil a nonempty selected word has a
genuine closed observation ball. The entire closure of the driving
source stays in its cell, even for a return supported outside the cell. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {idx M Cut S F : Type*} {n q : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

namespace RegisteredGridSpectrum

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U V Z : MixedPhysicalWeight Letter n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter idx S F n q)

/-- The carrier body is closed by definition. Use the actual source
mask rather than assuming that the eventual fields vanish on its zero
set. This argument works in any of the three orders. -/
theorem room_source_body (a : Fin G.count) :
    let c := mixedGridCell G.labels a
    let w := localReturnWord j site phase wave G shape a
    IsClosed (G.body c) → w.domain ⊆ (site.chart w.source).target → w.body ⊆ G.body c := by
  intro c w closed target
  let L := site.withMaterialPhases phase wave
  let raw := mixedGridWord L G.labels G.origin shape a
  let e := L.chart raw.source
  let mask := fun y ↦ G.partition c (e.symm y)
  apply mixedWordBody_subset (Ω:=w.domain) w.forcing closed
  intro y hy outside
  have flat : mask y = 0 := by
    by_contra ne
    have inCell : e (e.symm y) ∈ G.body c := (G.carries c (e.symm y) ne).2
    rw [e.right_inv (target hy)] at inCell
    exact outside inCell
  change (raw.withFoldedSource j L U V Z i mask).forcing.1 y = 0 ∧
    (raw.withFoldedSource j L U V Z i mask).forcing.2 y = 0
  simp [MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,flat]

#print axioms room_source_body

/-- The ball is paid from the original atlas observation body.
Its radius and chart are the ones on the physical mask of this letter.
No assumptions on the support of the eventual response occur here. -/
theorem room_receiver_body (a : Fin G.count)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (fit : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (visible : ∀ l, site.atlas.observationBody l ⊆ site.window l) :
    let c := mixedGridCell G.labels a
    let w := localReturnWord j site phase wave G shape a
    let e := site.chart (G.origin c)
    let ball := closedBall (nativeGridCenter (o (G.origin c)) mesh (index c))
        (materialGridRadius n mesh)
    G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c) →
    (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c) →
    w.domain ⊆ e.target →
    e.symm '' G.body c = tsupport (G.partition c) ∧
    w.body ⊆ G.body c ∧ G.body c ⊆ ball ∧ IsCompact ball ∧
    ball ⊆ site.obs (G.origin c) ∧ e.symm '' ball ⊆ site.window (G.origin c) := by
  intro c w e ball actual cut target
  let L := site.withMaterialPhases phase wave
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c) (i.val+2)
      (G.body c) (L.forcing U V Z i (G.origin c)) := (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
  have active : (physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c)).Nonempty :=
    ⟨z,actual ▸ hz⟩
  have compact : IsCompact (G.body c) := by
    rw [actual]
    exact (physicalGridSourceBody_spec site.atlas site.center site.scale o mesh
      (G.origin c) (index c) site.smallScale).1
  have inside : G.body c ⊆ ball := by
    rw [actual]
    exact (physicalGridSourceBody_ball site o mesh (G.origin c) (index c)).trans ball_subset_closedBall
  have observe := physicalGrid_closedBall_observed site o mesh (G.origin c) (index c) active fit
  refine ⟨?_,room_source_body j site phase wave G shape a compact.isClosed target,inside,
    isCompact_closedBall _ _,observe,?_⟩
  · rw [actual,cut]
    exact physicalGridSourceBody_inverse_image site o mesh (G.origin c) (index c)
  · rintro _ ⟨y,hy,rfl⟩
    apply visible (G.origin c)
    have member := observe hy
    change y ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff (G.origin c))
      (site.center (G.origin c)) site.scale) at member
    rw [nativeOuterCutoff_tsupport] at member
    exact ⟨site.center (G.origin c)+(site.scale:ℝ) • y,member,rfl⟩

#print axioms room_receiver_body
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
