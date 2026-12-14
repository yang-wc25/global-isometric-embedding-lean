import CriticalEmbedding.Feedback.SpatialPrimarySplit
import CriticalEmbedding.Feedback.SpatialFamilyPayment

/-! Pay the quadratic mean and all three classes of modes, including
the collinear cross terms. The observations expose the exact output
field and the finite common window for each tensor derivative. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Letter" => (ℕ ⊕ ℕ)
variable {idx M Cut : Type*} {n : ℕ} [Fintype Cut]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {L : MixedPhysicalSite Letter idx n M} {U : MixedPhysicalWeight Letter n M}

namespace RegisteredGridSpectrum

/-- Group 0 consists of doubled slots. Group 1 still has a ray
somewhere on the cell. Group 2 has independent differentials throughout. -/
def quadraticFamily (G : RegisteredGridSpectrum L U U U 0 Cut) (a : Fin G.count) : Fin 3 := by
  classical
  let m := mixedGridLabel G.labels a
  let c := mixedGridCell G.labels a
  exact if m.support.card ≤ 1 then 0 else if hasCommonPhaseRay L (G.origin c) (G.body c) m then 1 else 2

theorem quadraticFamily_zero (G : RegisteredGridSpectrum L U U U 0 Cut) (a : Fin G.count) :
    G.quadraticFamily a = 0 ↔ (mixedGridLabel G.labels a).support.card ≤ 1 := by
  classical
  by_cases short : (mixedGridLabel G.labels a).support.card ≤ 1
  · exact iff_of_true (by simp [quadraticFamily,short]) short
  · refine iff_of_false ?_ short
    simp only [quadraticFamily,if_neg short]
    split <;> decide

/-- Discharge an obligation on each actual selected index. For the
ordinary solver supply the positive doubled row up to orientation.
For cross terms identify the two slots and give either the exceptional
ray or the full test for independence on the selecting cell. -/
theorem quadratic_family_cases (G : RegisteredGridSpectrum L U U U 0 Cut)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (want : Fin G.count → Prop)
    (ordinary : ∀ a i, G.quadraticFamily a = 0 →
      (mixedGridLabel G.labels a = sampledDoubleRow (N:=U.weight.count) i ∨
        mixedGridLabel G.labels a = -sampledDoubleRow i) → want a)
    (collinear : ∀ a (i j : Fin U.weight.count), G.quadraticFamily a = 1 →
      i ≠ j → (mixedGridLabel G.labels a).support = {(Sum.inl i.val : Letter),Sum.inl j.val} →
      let c := mixedGridCell G.labels a
      hasCommonPhaseRay L (G.origin c) (G.body c) (mixedGridLabel G.labels a) → want a)
    (independent : ∀ a (i j : Fin U.weight.count), G.quadraticFamily a = 2 →
      i ≠ j → (mixedGridLabel G.labels a).support = {(Sum.inl i.val : Letter),Sum.inl j.val} →
      let c := mixedGridCell G.labels a
      (∀ z ∈ G.body c, ∀ s t : ℝ, s • fderiv ℝ (L.phase (G.origin c) (.inl i.val)) z +
        t • fderiv ℝ (L.phase (G.origin c) (.inl j.val)) z = 0 → s = 0 ∧ t = 0) → want a) :
    ∀ a, want a := by
  classical
  intro a
  let m := mixedGridLabel G.labels a
  let c := mixedGridCell G.labels a
  have hit : m ∈ selectedReturnWordSet (G.palette c) 2 (G.body c) (L.forcing U U U 0 (G.origin c)) :=
    (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,_,_,i,j,_,_,pair⟩ := selected_quadratic_pair L U cover zero named hit
  rcases pair with ⟨_,sign,single⟩ | ⟨ne,support,two⟩
  · exact ordinary a i ((G.quadraticFamily_zero a).2 single.le) sign
  have big : ¬ m.support.card ≤ 1 := by omega
  have tag : G.quadraticFamily a =
      if hasCommonPhaseRay L (G.origin c) (G.body c) m then 1 else 2 := by
    change (if m.support.card ≤ 1 then (0 : Fin 3) else _) = _
    rw [if_neg big]
  by_cases ray : hasCommonPhaseRay L (G.origin c) (G.body c) m
  · rw [if_pos ray] at tag
    exact collinear a i j tag ne support ray
  · rw [if_neg ray] at tag
    obtain ⟨k,l,away,letters,test⟩ :=
      selected_quadratic_independent L U cover zero named hit (by omega) ray
    exact independent a k l tag away letters test

variable (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q:=q) j dual basis site phase wave r m raw cost U U U 0)

/-- The doubled terms use the linear count for the actual primaries.
Both cross families use their own cell estimates. The assembled weight
has the original mean summands, one real and imaginary field per
selected index, and the original signed labels. -/
theorem quadratic_solution
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (data : QuarticComponentData n idx G.count)
    (value : data.meanValue = mean.value) (error : data.meanError = mean.error)
    (W : Cut → Set M) (closed : ∀ c, IsClosed (W c))
    (support : ∀ c, tsupport (G.partition c) ⊆ W c)
    (wavelength : ∀ a, data.wavelength a ≠ 0)
    (carrier : ∀ a b y, y ∈ (site.chart b).target → data.carrier b a y ≠ 0) :
    let live := site.withMaterialPhases phase wave
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
    let localMode := fun a : Fin G.count ↦
      G.reads data a ∧ ∃ P : QuarticModeField n M,
        tsupport P.realField ∪ tsupport P.imagField ⊆ W (mixedGridCell G.labels a) ∧
        tsupport P.realField ∪ tsupport P.imagField ⊆ closure (localSourceSet site phase wave G a) ∧
        ∀ b z, z ∈ live.obs b → (live.chart b).symm z ∈ W (mixedGridCell G.labels a) →
          NativePacketBound (live.chart b) z (grade+2) live.δ P.realField (data.packetValue b z a) ∧
          ∀ k ≤ grade, ∀ u v, Nonempty (QuarticModeGerm P live.reference (live.chart b) u v z k
            live.σ live.δ (data.wavelength a) (data.packetError b z k a * (‖u‖*‖v‖))
            (data.carrier b a) (data.principal b a u v))
    (∀ a (i : Fin U.weight.count), G.quadraticFamily a = 0 →
      (mixedGridLabel G.labels a = sampledDoubleRow i ∨
        mixedGridLabel G.labels a = -sampledDoubleRow i) → localMode a) →
    (∀ a (i j : Fin U.weight.count), G.quadraticFamily a = 1 →
      i ≠ j → (mixedGridLabel G.labels a).support = {(Sum.inl i.val : Letter),Sum.inl j.val} →
      let c := mixedGridCell G.labels a
      hasCommonPhaseRay live (G.origin c) (G.body c) (mixedGridLabel G.labels a) → localMode a) →
    (∀ a (i j : Fin U.weight.count), G.quadraticFamily a = 2 →
      i ≠ j → (mixedGridLabel G.labels a).support = {(Sum.inl i.val : Letter),Sum.inl j.val} →
      let c := mixedGridCell G.labels a
      (∀ z ∈ G.body c, ∀ s t : ℝ, s • fderiv ℝ (live.phase (G.origin c) (.inl i.val)) z +
        t • fderiv ℝ (live.phase (G.origin c) (.inl j.val)) z = 0 → s = 0 ∧ t = 0) → localMode a) →
    G.linearWindowEstimates data W grade 2 (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    G.windowEstimates data W grade (fun a ↦ G.quadraticFamily a = 1) →
    G.windowEstimates data W grade (fun a ↦ G.quadraticFamily a = 2) →
    let normal := finiteNormalMean Finset.univ mean.summands
    let H := mixedLowerForcing live.demand U.weight U.weight U.weight 0
    let movement := (cost.meanMovement 0:ℝ)+3
    let comparison := (cost.meanError 0:ℝ)+3
    ∃ modes : Fin G.count → QuarticModeField n M,
      let out : MixedPhysicalWeight Letter n M :=
        ⟨QuarticWeight.fromComponents data.wavelength normal modes,mixedGridLabel G.labels⟩
      (∀ a, tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ W (mixedGridCell G.labels a)) ∧
      live.uses out (live.forcing U U U 0) ∧
      QuarticComponentSolve live.chart live.obs (0 : Fin 3).succ H live.reference m
        (Real.sqrt live.amplitude) live.σ live.amplitude live.δ movement comparison {out.weight} ∧
      ∀ b z, z ∈ live.obs b → Nonempty (QuarticWeightPrices (0 : Fin 3).succ H out.weight
        live.reference (live.chart b) z m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ
        movement comparison) := by
  classical
  intro live grade localMode ordinary collinear independent linear rays mixed normal H movement comparison
  have actual := G.quadratic_family_cases cover zero named localMode ordinary collinear independent
  have read : ∀ a, G.reads data a := fun a ↦ (actual a).1
  choose modes placed nearbySource active using fun a ↦ (actual a).2
  let table := G.windowPrices data W
  have ready (a : Fin G.count) :
      table.ModeReady live.chart live.obs live.reference live.σ live.δ grade a (modes a) :=
    G.modeReady_windowPrices data W a (modes a) grade (closed _) (support _)
      (fun _ ha ↦ placed a (Or.inl ha)) (wavelength a) (carrier a) (read a) (active a)
  have pay (i : Fin 3) : quarticModeBill live (0 : Fin 3).succ grade table (fun a ↦ G.quadraticFamily a = i) := by
    fin_cases i
    · change quarticModeBill live (0 : Fin 3).succ grade table (fun a ↦ G.quadraticFamily a = 0)
      have same : (Finset.univ.filter fun a ↦ G.quadraticFamily a = 0) =
          (Finset.univ.filter fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
        ext a
        simp only [Finset.mem_filter,quadraticFamily_zero]
      intro b z hz
      rw [same]
      exact G.doubleWindowBill data W grade cover zero linear b z hz
    · exact G.windowBill data W grade _ rays
    · exact G.windowBill data W grade _ mixed
  have full := solve_paid_families (q:=q) site phase wave G j dual basis r m raw cost mean table
    modes G.quadraticFamily read value error ready pay
  have solve : QuarticComponentSolve live.chart live.obs (0 : Fin 3).succ H live.reference m
      (Real.sqrt live.amplitude) live.σ live.amplitude live.δ movement comparison
      {QuarticWeight.fromComponents data.wavelength normal modes} := by
    simp only [Fintype.card_fin,Nat.cast_ofNat] at full
    exact full
  obtain ⟨w,eq,observed⟩ := solve.exists_weight
  have same : w = QuarticWeight.fromComponents data.wavelength normal modes := eq
  subst w
  exact ⟨modes,placed,uses_of_local_source site phase wave G data.wavelength normal modes nearbySource,
    solve,observed⟩

#print axioms quadraticFamily
#print axioms quadraticFamily_zero
#print axioms quadratic_family_cases
#print axioms quadratic_solution

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
