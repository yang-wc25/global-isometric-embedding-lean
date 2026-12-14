import CriticalEmbedding.Convergence.PhysicalPricedGridInputs

/-! # Three registered observations of the actual primary

Compute the coordinate body by applying the owner's chart to the
physical support already in the cover. Its inverse image in the
manifold and every active index set agree exactly with the given
ones. The atlas budget then pays all three source orders.
-/

noncomputable section
open Set Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Endpoint Installation Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

theorem history_native_observation
    (site : MixedPhysicalSite Reg L n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (mean : U.weight.mean = 0)
    (placed : ∀ j, (site.chart (cover.source j)).symm '' cover.body j ⊆ site.window (cover.source j))
    (v : Pos) (small : (v:ℝ) ≤ 1) (τ : ℝ)
    (count : ForcingSeedRate) (mass intensity shape freq : ℝ≥0)
    (amount : cover.countRate ≤ count.coefficient) (loss : (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ)
    (stage m : ℕ) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let C := (mass*intensity)*shape*(1+(2:ℝ≥0)^J*freq)
    let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
    let price := sampledPrimarySeedRate count (mass*intensity) shape freq chart J
    (∀ j : Fin U.weight.count,
      let e := live.chart (cover.source j)
      let Z := e '' (e.symm '' cover.body j)
      let tab := WeightCarrierTable.integer U.weight U.label
        (live.phase (cover.source j)) (live.wavelength (cover.source j))
      let fee := site.amplitude^(-((J:ℝ≥0):ℝ)*τ)*(C:ℝ)
      ∀ N ≤ J, ∃ O : Set X, IsOpen O ∧ Z ⊆ O ∧ O ⊆ e.target ∧
        ForcingJet N v O Z (fun y => (fullIntegerVelocityOperators tab e y (some j)).1) fee ∧
        ForcingJet N v O Z (fun y => (fullIntegerVelocityOperators tab e y (some j)).2) fee) →
    ∀ (i : Fin 3) b z, z ∈ site.obs b →
      live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v price τ 0 z := by
  intro live depth J C chart price native
  let body := fun j => (live.chart (cover.source j)).symm '' cover.body j
  let Z := fun j => (live.chart (cover.source j)) '' body j
  have same (j) : (live.chart (cover.source j)).symm '' Z j = body j := by
    let e := live.chart (cover.source j)
    have cancel (x) (hx : x ∈ body j) : e.symm (e x) = x :=
      e.left_inv (site.inside _ (placed j hx))
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact (cancel x hx).symm ▸ hx
    · exact fun x hx => ⟨_,⟨x,hx,rfl⟩,cancel x hx⟩
  have exactModes (b : L) (z : X) : activeIntegerPacketModes live.chart cover.source Z b z =
      activeIntegerPacketModes live.chart cover.source cover.body b z := by
    ext j
    simp only [activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [same]
  let recorded : MixedPrimaryCover live U := {
    cover with
    body := Z
    closed := fun j => by rw [same]; exact cover.closed j
    realBody := fun j => by rw [same]; exact cover.realBody j
    imagBody := fun j => by rw [same]; exact cover.imagBody j
    count := fun b z hz => by rw [exactModes]; exact cover.count b z hz }
  intro i b z hz
  exact primary_observed_velocity_of_native_jets site phase wave U recorded mean
    (fun j => by
      change (live.chart (cover.source j)).symm '' Z j ⊆ _
      rw [same]
      exact placed j) _ v small τ count C chart J amount loss
    (returnedVelocityAtlasBudget_covers site m depth i)
    (fun j => native j _ (quarticFeedbackSourceOrder_le m depth i)) b z hz

#print axioms history_native_observation

end CriticalEmbedding.Feedback.PhysicalBand
