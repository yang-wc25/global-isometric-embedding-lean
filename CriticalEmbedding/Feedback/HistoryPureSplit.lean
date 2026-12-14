import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Install the pure spectrum when the mixed set is empty

The complete spectrum and its own registered wavelengths are retained.
Only the two mean fields of the component data are filled from the
installed mean. Both mixed sums vanish by their actual index set.
This branch never constructs a mixed word or a kernel chart.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 3} (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M)
  (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "grade₀" => (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i)
local notation "cell" => mixedGridCell G.labels
theorem history_pure_split
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i)
    (move : (cost.meanMovement i:ℝ) ≤ 3) (last : (cost.meanError i:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a))
    (one : quarticModeBill (live) i.succ grade₀ harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (pure : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) :
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (i.val+2) ∧
      (∀ windows : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
        (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) →
        A.output.carriedByRooms windows G.palette) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ closure (localSourceSet site phase wave G a)) →
        (live).uses A.output ((live).forcing U V Z i)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀+2) site.δ (p a).imagField (harm.packetValue b z a)) →
        Nonempty (A.output.Native site.chart site.obs (grade₀+2) site.δ)) ∧
      (∀ a : Fin A.spectrum.count,
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
          A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
      ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 := by
  let data : QuarticComponentData n «ι» G.count := {
    harm with meanValue := mean.value
              meanError := mean.error }
  have read (a) : G.reads data a := (single a (pure a)).1
  have ready (a) : data.ModeReady site.chart site.obs site.reference site.σ site.δ
      grade₀ a (p a) := (single a (pure a)).2
  let keep := fun a => 2 ≤ (mixedGridLabel G.labels a).support.card
  have empty : Finset.univ.filter keep = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact Nat.not_le.mpr (Nat.lt_succ_of_le (pure a)) (Finset.mem_filter.mp ha).2
  have mixed : quarticModeBill (live) i.succ grade₀ data keep := by
    intro b z hz
    constructor
    · rw [empty,Finset.sum_empty,mul_zero]
      exact mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
    · intro d hd
      rw [empty,Finset.sum_empty,mul_zero]
      exact Real.rpow_nonneg site.positive.le _
  let A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut :=
    ⟨G,mean,data,p,read,rfl,rfl,move,last,fun a _ => ready a,fun a _ => ready a,one,mixed⟩
  let P := finiteNormalMean Finset.univ mean.summands
  refine ⟨A,rfl,rfl,G.hasLetterOrder data.wavelength P p,?_,?_,?_,?_,pure⟩
  · intro windows sub hp
    exact G.output_carried data.wavelength P p windows G.palette (fun _ _ hit => hit)
      (fun a => hp a (pure a))
  · intro hp
    exact uses_of_local_source site phase wave G data.wavelength P p (fun a => hp a (pure a))
  · intro hp
    have physical := physical_mean (q:=q) site phase wave G j β basis r m₀ rawRates cost mean
      data read rfl rfl
    exact ⟨MixedPhysicalWeight.nativeOfComponents data P p (mixedGridLabel G.labels)
      (fun b z hz => (physical b z hz).1)
      (fun b z hz a => ⟨(ready a b z hz).1,hp a (pure a) b z hz⟩)⟩
  · intro a
    exact ⟨a,rfl,rfl,rfl,rfl⟩

#print axioms history_pure_split

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
