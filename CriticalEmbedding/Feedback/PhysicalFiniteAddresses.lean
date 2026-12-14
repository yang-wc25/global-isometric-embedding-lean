import CriticalEmbedding.Feedback.HistoryLayerNeighbors
import CriticalEmbedding.Feedback.PhysicalMomentCells

/-! The joint draw is indexed by a finite ordinal, while the spatial
partition uses a finite subset of a manifold. Use the same enumeration
in both directions. No node is sampled again, even for a site whose
subsequent signed mass vanishes. -/

noncomputable section
open Set Function MeasureTheory
open scoped Classical BigOperators
namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
variable {n cnt levels q cap count : ℕ} {Room : Type*}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

private theorem unroll_rooms (index : Fin cnt ≃ Room) (family : Room → Type*)
    (view : ∀ i, family (index i)) :
    ∃ whole : ∀ i, family i, (fun i => whole (index i)) = view := by
  have fill (r : Room) : ∃ x : family r, ∀ i, ∀ h : index i = r, (h ▸ view i : family r) = x := by
    obtain ⟨j,rfl⟩ := index.surjective r
    refine ⟨view j,?_⟩
    intro i h
    obtain rfl := index.injective h
    rfl
  choose whole eqn using fill
  exact ⟨whole,funext fun i => (eqn (index i) i rfl).symm⟩

/-- Restore the actual room indices of an entire registered draw. The
event can involve arbitrary words on the *full* finite label set. -/
theorem restore_joint_draw
    (index : Fin cnt ≃ Room) (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets : Room → ℕ) (step : Fin levels → Pos)
    {V : Room → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
    (body : ∀ i, Set (V i)) (law : ∀ i, Measure (body i)) :
    let sites := fun t i => physicalLatticeSites (K i) (compact i) (step t)
    ∀ event : ∀ slots : Fin cnt → ℕ, (∀ t i, Fin (sheets (index i)) →
        ↥(sites t (index i)) → Fin (slots i) → body (index i)) → Prop,
    (∃ slots : Fin cnt → ℕ, (∀ i, 0 < slots i ∧ slots i ≤ cap) ∧
      ∃ cells : ∀ i, Fin (slots i) → Set (body (index i)),
        (∀ i, JointMomentCells (body (index i)) (law (index i)) q (slots i) (cells i)) ∧
      ∃ node : ∀ t i, Fin (sheets (index i)) → ↥(sites t (index i)) → Fin (slots i) → body (index i),
        (∀ t i j z b, node t i j z b ∈ cells i b) ∧ event slots node) →
    ∃ slots : Room → ℕ, (∀ i, 0 < slots i ∧ slots i ≤ cap) ∧
      ∃ cells : ∀ i, Fin (slots i) → Set (body i),
        (∀ i, JointMomentCells (body i) (law i) q (slots i) (cells i)) ∧
      ∃ node : ∀ t i, Fin (sheets i) → ↥(sites t i) → Fin (slots i) → body i,
        (∀ t i j z b, node t i j z b ∈ cells i b) ∧
        event (fun i => slots (index i)) (fun t i => node t (index i)) := by
  intro sites event purchased
  obtain ⟨s,small,c,paid,a,mem,good⟩ := purchased
  obtain ⟨slots,rfl⟩ := unroll_rooms index (fun _ => ℕ) s
  obtain ⟨cells,rfl⟩ := unroll_rooms index (fun i => Fin (slots i) → Set (body i)) c
  obtain ⟨draw,same⟩ := unroll_rooms index
    (fun i => ∀ t, Fin (sheets i) → ↥(sites t i) → Fin (slots i) → body i)
    (fun i t => a t i)
  have eqn : a = (fun t i => draw (index i) t) :=
    funext fun t => funext fun i => (congrFun (congrFun same i) t).symm
  subst a
  refine ⟨slots,?_,cells,?_,fun t i => draw i t,?_,good⟩
  · intro r
    obtain ⟨i,rfl⟩ := index.surjective r
    exact small i
  · intro r
    obtain ⟨i,rfl⟩ := index.surjective r
    exact paid i
  intro t r
  obtain ⟨i,rfl⟩ := index.surjective r
  exact mem t i

/-- Reinsert the occupied addresses into the exact ordinal event.
Reading the resulting address in the original rooms recovers all three
other indices, including the lattice subtype proof. -/
theorem finite_room_addresses
    (index : Fin cnt ≃ Room) (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ) (step : Pos)
    (locate : Fin count ↪ HistoryLayerLabels K compact sheets slots step) :
    ∃ addr : Fin count ↪ HistoryLayerLabels (fun i => K (index i)) (fun i => compact (index i))
        (fun i => sheets (index i)) (fun i => slots (index i)) step,
      ∀ p, locate p = ⟨index (addr p).1,(addr p).2⟩ := by
  let A := HistoryLayerLabels K compact sheets slots step
  let B := HistoryLayerLabels (fun i => K (index i)) (fun i => compact (index i))
      (fun i => sheets (index i)) (fun i => slots (index i)) step
  let read : B → A := fun x => ⟨index x.1,x.2⟩
  have onto : Surjective read := by
    rintro ⟨i,y⟩
    obtain ⟨j,rfl⟩ := index.surjective i
    exact ⟨⟨j,y⟩,rfl⟩
  choose address eqn using fun p => onto (locate p)
  have one : Injective address := by
    intro p s h
    exact locate.injective ((eqn p).symm.trans ((congrArg read h).trans (eqn s)))
  exact ⟨⟨address,one⟩,fun p => (eqn p).symm⟩

#print axioms restore_joint_draw
#print axioms finite_room_addresses
end CriticalEmbedding.Endpoint.PhysicalAngles
