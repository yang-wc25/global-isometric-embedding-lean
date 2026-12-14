import CriticalEmbedding.Convergence.PhysicalSpatialLocalModes

/-! A selected mode is supported on the closure of its own physical
folded source. This is stronger than confinement to the grid partition,
and allows subsequent orders to use the actual returned field. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ idx M Cut S F J : Type*} {n q : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The active rows need not be nonzero at the point in question.
Continuity of the actual inverse chart suffices to pass to the closure. -/
theorem MixedIntegerWord.body_subset_folded_source
    (word : MixedIntegerWord κ idx S F n q)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (mask : CriticalEmbedding.E n → ℝ)
    (source : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n →
      ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ))
    (seen : word.reads j e e mask source)
    (domain : word.domain ⊆ e.target) (inside : word.body ⊆ e.target) :
    e.symm '' word.body ⊆ closure {x | x ∈ e.source ∧
      ∃ u v, foldedIntegerSource (source u v (e x)) word.label ≠ 0} := by
  rintro _ ⟨y,hy,rfl⟩
  let active := {x | x ∈ e.source ∧ ∃ u v, foldedIntegerSource (source u v (e x)) word.label ≠ 0}
  by_contra outside
  have nearbySource : ∀ᶠ z in 𝓝 y, e.symm z ∉ closure active :=
    (e.continuousAt_symm (inside hy)) ((show IsClosed (closure active) from isClosed_closure).isOpen_compl.mem_nhds outside)
  have dense : ∃ᶠ z in 𝓝 y, z ∈ word.domain ∧ (word.forcing.1 z ≠ 0 ∨ word.forcing.2 z ≠ 0) :=
    mem_closure_iff_frequently.mp hy
  obtain ⟨z,⟨hz,nz⟩,missing⟩ := (dense.and_eventually nearbySource).exists
  have hit := e.map_target (domain hz)
  have zero (u v : CriticalEmbedding.E n) :
      foldedIntegerSource (source u v (e (e.symm z))) word.label = 0 := by
    by_contra nonzero
    exact missing (subset_closure ⟨hit,u,v,nonzero⟩)
  have flat := integerReturnPrincipal_zero_at j word.forcing z (fun u v ↦ by
    rw [seen z hz hit u v]
    simp only [Function.comp_apply,zero,add_zero,mul_zero,zero_div])
  exact nz.elim (fun bad ↦ bad flat.1) (fun bad ↦ bad flat.2)

#print axioms MixedIntegerWord.body_subset_folded_source

namespace RegisteredGridSpectrum
variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [Fintype Cut] [DecidableEq Cut] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ idx n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (shape : Cut → (κ →₀ ℤ) → MixedIntegerWord κ idx S F n q)

/-- The same real and imaginary fields meet both support requirements,
including cutoff boundaries and zeros of the local gradient. -/
theorem local_return_on_source (R : MixedInverseRates) (m depth : ℕ) (a : Fin G.count) :
    let W := localReturnWord j site phase wave G shape
    let data := localReturnData j dual basis site phase wave G shape R m depth
    R.words j dual basis (W a) (site.chart (W a).source)
      site.G site.slope site.amplitude (m+3+depth) →
    G.body (mixedGridCell G.labels a) ⊆ (W a).domain →
    (site.chart (W a).source).symm '' (W a).outerBody ⊆ site.window (W a).source →
    0 < (W a).determinant → site.amplitude ^ (W a).exponent ≤ 1 →
    G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ P.imagField
        (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ closure (localSourceSet site phase wave G a) := by
  intro W data geom inside inWindow det upper
  let L := site.withMaterialPhases phase wave
  let t := mixedGridCell G.labels a
  let raw := mixedGridWord L G.labels G.origin shape a
  let mask := fun y => G.partition t ((L.chart raw.source).symm y)
  constructor
  · intro b z hz u v
    refine mixedGrid_observed_principal L j U V Z i G.partition G.labels G.origin shape a
      ?_ b z u v hz
    intro x hx
    obtain ⟨inChart, inBody⟩ := G.carries t x hx
    exact ⟨inChart, inside inBody⟩
  obtain ⟨P, ready, imag, body⟩ := MixedPhysicalSite.local_return_mode j dual basis site
    R m depth W a geom inWindow det upper
  have outer : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing geom.compact.isClosed geom.input.2.2.1
  have target : (W a).body ⊆ (site.chart (W a).source).target :=
    outer.trans (geom.sampledBody.trans (geom.sample.trans geom.inChart))
  have read := raw.withFoldedSource_reads j site phase wave U V Z i mask geom.inChart raw.source
  refine ⟨P,ready,imag,body.trans ?_,body.trans ?_⟩
  · exact mixedFoldedBody_subset_partition raw j L U V Z i G.partition t mask (fun _ _ h ↦ h) target
  · exact MixedIntegerWord.body_subset_folded_source (W a) j (L.chart raw.source)
      mask (L.forcing U V Z i raw.source) read geom.inChart target

#print axioms local_return_on_source
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
