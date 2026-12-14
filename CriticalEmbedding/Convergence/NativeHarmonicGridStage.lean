import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# Selecting a stage when there is no mixed word

The selected spectrum may consist entirely of one-letter harmonics,
including the case where it is empty. Attach the realized mean to these
modes and compute the two disjoint bills directly on the original index.
-/

noncomputable section

open Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence

open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

namespace RegisteredGridSpectrum

set_option quotPrecheck false

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ}
  [DecidableEq κ] [Fintype Cut] [DecidableEq Cut] [Fintype J] [DecidableEq J]
  [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)

local notation "live" => site.withMaterialPhases phase wave
local notation "grade" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
local notation "key" => mixedGridLabel G.labels
local notation "cell" => mixedGridCell G.labels

/-- A pure harmonic stage preserves the supplied fields and wavelengths on
their actual grid. In particular, its mixed bill vanishes even if no
material row exists anywhere. -/
theorem native_harmonic_stage
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rates cost U V Z i)
    (move : (cost.meanMovement i:ℝ) ≤ 3) (last : (cost.meanError i:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (key a).support.card ≤ 1 → G.reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade a (p a))
    (one : quarticModeBill (live) i.succ grade harm (fun a ↦ (key a).support.card ≤ 1))
    (pure : ∀ a, (key a).support.card ≤ 1) :
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rates cost U V Z i Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (i.val+2) ∧
      (∀ windows : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
        (∀ a, (key a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) →
        A.output.carriedByRooms windows G.palette) ∧
      ((∀ a, (key a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ closure (localSourceSet site phase wave G a)) →
        (live).uses A.output ((live).forcing U V Z i)) ∧
      ((∀ a, (key a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
          NativePacketBound (site.chart b) z (grade+2) site.δ (p a).imagField (harm.packetValue b z a)) →
        Nonempty (A.output.Native site.chart site.obs (grade+2) site.δ)) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = key t ∧
          A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) := by
  let data : QuarticComponentData n «ι» G.count :=
    {harm with meanValue := mean.value, meanError := mean.error}
  have read (a : Fin G.count) : G.reads data a := (single a (pure a)).1
  have ready (a : Fin G.count) :
      data.ModeReady site.chart site.obs site.reference site.σ site.δ grade a (p a) :=
    (single a (pure a)).2
  have mixed : quarticModeBill (live) i.succ grade data (fun a ↦ 2 ≤ (key a).support.card) := by
    have empty : Finset.univ.filter (fun a : Fin G.count ↦ 2 ≤ (key a).support.card) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact Nat.not_le.mpr (Nat.lt_succ_of_le (pure a)) (Finset.mem_filter.mp ha).2
    intro b z hz
    simp only [empty, Finset.sum_empty, mul_zero]
    exact ⟨mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _),
      fun _ _ ↦ Real.rpow_nonneg site.positive.le _⟩
  let A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rates cost U V Z i Cut :=
    ⟨G,mean,data,p,read,rfl,rfl,move,last,fun a _ ↦ ready a,fun a _ ↦ ready a,one,mixed⟩
  let P := finiteNormalMean Finset.univ mean.summands
  refine ⟨A,rfl,rfl,G.hasLetterOrder data.wavelength P p,?_,?_,?_,?_,pure⟩
  · intro windows _ placed
    exact G.output_carried data.wavelength P p windows G.palette (fun _ _ h ↦ h)
      (fun a ↦ placed a (pure a))
  · intro localSupport
    exact uses_of_local_source site phase wave G data.wavelength P p (fun a ↦ localSupport a (pure a))
  · intro imag
    have physical := physical_mean (q:=q) site phase wave G j β basis r m rates cost mean data read rfl rfl
    exact ⟨MixedPhysicalWeight.nativeOfComponents data P p (mixedGridLabel G.labels)
      (fun b z hz ↦ (physical b z hz).1)
      (fun b z hz a ↦ ⟨(ready a b z hz).1,imag a (pure a) b z hz⟩)⟩
  · intro a _
    exact ⟨a,rfl,rfl,rfl,rfl⟩

#print axioms native_harmonic_stage

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
