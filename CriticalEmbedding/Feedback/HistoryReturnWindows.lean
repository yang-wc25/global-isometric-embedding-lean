import CriticalEmbedding.Feedback.HistoryFineReturnCells

/-! # Closed charging windows for the actual harmonic returns

A receiving ball is open, and the realized fields may extend beyond
the original mask. Take the union of that mask and the finitely many
actual harmonic supports in its cell. Empty masks contribute nothing.
Count this union with the original lattice and primary rates.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [DecidableEq Cut] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  {L : MixedPhysicalSite κ «ι» n M}
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

def historyReturnWindow (G : RegisteredGridSpectrum L U V Z i Cut)
    (p : Fin G.count → QuarticModeField n M) (c : Cut) : Set M :=
  tsupport (G.partition c) ∪
    ⋃ a : {a : Fin G.count // (mixedGridLabel G.labels a).support.card ≤ 1 ∧
      mixedGridCell G.labels a = c},
      (tsupport (p a.val).realField ∪ tsupport (p a.val).imagField)

theorem history_return_windows (G : RegisteredGridSpectrum L U V Z i Cut)
    (p : Fin G.count → QuarticModeField n M)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (body : ∀ c, G.body c =
      physicalGridSourceBody L.atlas L.center L.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask L.atlas L.center L.scale origin mesh (G.origin c) (idx c))
    (fits : 2*materialGridRadius n mesh ≤ L.atlas.radius) :
    let W := historyReturnWindow G p
    let cell := mixedGridCell G.labels
    let ob := fun c => L.chart (G.origin c)
    let z := fun c => nativeGridCenter (origin (G.origin c)) mesh (idx c)
    let region := fun c => (ob c).symm '' ball (z c) (materialGridRadius n mesh)
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ region (cell a)) →
    (∀ c, IsClosed (W c) ∧ tsupport (G.partition c) ⊆ W c ∧ W c ⊆ region c ∧
      ∀ x ∈ W c, (tsupport (G.partition c)).Nonempty ∧ x ∈ (ob c).source ∧
        ob c x ∈ closedBall (z c) (materialGridRadius n mesh)) ∧
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (cell a)) := by
  intro W cell ob z region held
  have eq (c : Cut) : G.body c = ob c '' tsupport (G.partition c) := by
    rw [body,mask]
    rfl
  have covered (c : Cut) (x : M) (hx : x ∈ W c) :
      (tsupport (G.partition c)).Nonempty ∧ x ∈ region c := by
    rcases hx with through | placed
    · have drawn := through
      rw [mask] at drawn
      have inSource : x ∈ (ob c).source := L.atlas.subordinate _
        (physicalGridMask_tsupport L.atlas L.center L.scale origin mesh _ _ drawn)
      exact ⟨⟨x,through⟩,ob c x,physicalGridSourceBody_ball L origin mesh _ _ ⟨x,drawn,rfl⟩,
        (ob c).left_inv inSource⟩
    obtain ⟨⟨a,one,same⟩,hx⟩ := Set.mem_iUnion.mp placed
    change cell a = c at same
    have present : (mixedGridLabel G.labels a) ∈ G.labels c := by
      rw [← same]
      exact (mixedGridIndex G.labels a).2.property
    unfold RegisteredGridSpectrum.labels at present
    obtain ⟨_,_,_,v,hv,_⟩ := selectedReturnWordSet_spec present
    rw [eq] at hv
    obtain ⟨y,hy,_⟩ := hv
    exact ⟨⟨y,hy⟩,by rw [← same];exact held a one hx⟩
  constructor
  · intro c
    refine ⟨(isClosed_tsupport _).union (isClosed_iUnion_of_finite fun _ =>
      (isClosed_tsupport _).union (isClosed_tsupport _)),Set.subset_union_left,
      fun x hx => (covered c x hx).2,?_⟩
    intro x hx
    obtain ⟨active,y,hy,rfl⟩ := covered c x hx
    have seen := physicalGrid_closedBall_observed L origin mesh (G.origin c) (idx c) (by
      obtain ⟨u,hu⟩ := active
      rw [← body,eq]
      exact ⟨_,u,hu,rfl⟩) fits
    have hit : y ∈ (ob c).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff _) _ _
        (seen (ball_subset_closedBall hy))
    exact ⟨active,(ob c).map_target hit,by rw [(ob c).right_inv hit];exact ball_subset_closedBall hy⟩
  · intro a one x hx
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨a,one,rfl⟩,hx⟩)

#print axioms historyReturnWindow
#print axioms history_return_windows

variable (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
local notation "live" => site.withMaterialPhases phase wave

theorem history_return_count
    (cover : MixedPrimaryCover (live) U) (rooms : roomPaletteBound site phase wave G cover)
    (τ : ℝ) (primary : ForcingSeedRate)
    (charged : cover.countRate ≤ primary.coefficient)
    (loss : (cover.loss:ℝ) ≤ (primary.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (p : Fin G.count → QuarticModeField n M)
    (body : ∀ c, G.body c =
      physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (fits : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (held : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        (site.chart (G.origin c)).symm '' ball z (materialGridRadius n mesh))
    (x : M) :
    let W := historyReturnWindow G p
    let active := Finset.univ.filter (fun a : Fin G.count =>
      (mixedGridLabel G.labels a).support.card ≤ 1 ∧ x ∈ W (mixedGridCell G.labels a))
    (historyFineCellRate «ι» n primary).Pays site.amplitude site.δ τ 0 (active.card:ℝ) := by
  intro W active
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (G.partition c)).Nonempty ∧
    site.chart (G.origin c) x ∈ closedBall
      (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have placements := (history_return_windows G p origin mesh idx body mask fits held).1
  have bill := history_fine_return_cells site phase wave G cover rooms τ primary charged loss
    origin mesh idx unique x
  apply bill.down (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply G.harmonic_count active cells (fun _ h => (Finset.mem_filter.mp h).2.1)
  intro a ha
  have hit := (placements _).2.2.2 x (Finset.mem_filter.mp ha).2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.1,hit.2.2⟩

#print axioms history_return_count

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
