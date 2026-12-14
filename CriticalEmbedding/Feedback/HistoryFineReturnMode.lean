import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # The signed pair in the assembled harmonic slot

Read the actual derivative of each of the two retained fields. The
evaluation uses the label from the selected spectrum and the same
cell, including when that label is the negative representative.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Phase1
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
local notation "Word" => MixedIntegerWord (ℕ⊕ℕ) «ι» S (E n) n q
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {t : Fin 2} (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M)
  (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
local notation "live" => site.withMaterialPhases phase wave
local notation "ii" => t.castSucc
variable (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
variable (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
local notation "lab" => mixedGridLabel A.spectrum.labels
local notation "cut" => mixedGridCell A.spectrum.labels
local notation "Index" => Fin A.spectrum.count
local notation "tabₛ" => (fun o => WeightCarrierTable.integer A.output.weight A.output.label ((live).phase o) ((live).wavelength o))

def historyModeVelocity (o : «ι») (letter : (ℕ⊕ℕ) →₀ ℤ)
    (mode : QuarticModeField n M) (x : X) :=
  let e := site.chart o
  let re := (actualVelocity (I:=𝓘(ℝ,X)) mode.realField (e.symm x)).comp (inverseChartTangent e x)
  let im := (actualVelocity (I:=𝓘(ℝ,X)) mode.imagField (e.symm x)).comp (inverseChartTangent e x)
  let a := (materialIntegerPhase letter ((live).phase o) ((live).wavelength o) x)⁻¹
  (a.re • re-a.im • im,(-a.im) • re-a.re • im)

theorem history_fine_return_mode
    (G : RegisteredGridSpectrum (live) U V Z ii Cut)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Index, (lab a).support.card ≤ 1 →
      ∃ b : Fin G.count, cut a = mixedGridCell G.labels b ∧
        lab a = mixedGridLabel G.labels b ∧ A.modes a = p b ∧
        A.data.wavelength a = harm.wavelength b)
    (a : Index) (one : (lab a).support.card ≤ 1) :
    let o := A.spectrum.origin (cut a)
    let T := tabₛ o
    ∃ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 ∧
      cut a = mixedGridCell G.labels b ∧ o = G.origin (mixedGridCell G.labels b) ∧
      lab a = mixedGridLabel G.labels b ∧ A.modes a = p b ∧
      A.data.wavelength a = harm.wavelength b ∧
      (fun x => fullIntegerVelocityOperators T (site.chart o) x (some a)) =
        historyModeVelocity site phase wave (G.origin (mixedGridCell G.labels b))
          (mixedGridLabel G.labels b) (p b) := by
  intro o T
  obtain ⟨b,location,letter,mode,period⟩ := retained a one
  have origin : o = G.origin (mixedGridCell G.labels b) := by
    have sameOrigin := congrArg
      (fun H : RegisteredGridSpectrum (live) U V Z ii Cut => H.origin) same
    exact (congrFun sameOrigin (cut a)).trans (congrArg G.origin location)
  refine ⟨b,letter ▸ one,location,origin,letter,mode,period,?_⟩
  change historyModeVelocity site phase wave o (lab a) (A.modes a) = _
  rw [origin,letter,mode]

#print axioms historyModeVelocity
#print axioms history_fine_return_mode

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
