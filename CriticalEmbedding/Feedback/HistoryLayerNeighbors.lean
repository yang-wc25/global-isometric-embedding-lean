import CriticalEmbedding.Feedback.LayerOccupancy

/-! # Incidence counts for the complete family of physical lattices

Different rooms may use different numbers of sheets and moment cells.
The full label set includes the whole support of each spatial cutoff.
In particular the selecting event is independent of the signed input.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Metric Endpoint Convergence Installation
open scoped Classical BigOperators
variable {n : ℕ} {Room L : Type*} [Fintype Room] [Fintype L]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- A room label records only geometry and indices. -/
abbrev HistoryLayerLabels (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ) (step : Pos) :=
  Σ i : Room, Fin (sheets i) × ↥(physicalLatticeSites (K i) (compact i) step) × Fin (slots i)

theorem history_room_net (n : ℕ) :
    ∃ net : Finset (CriticalEmbedding.E n), ∀ x z : CriticalEmbedding.E n,
    ∀ w : ℝ, 0 < w → dist z x ≤ 17*w → ∃ y ∈ net, dist (x+w • y) z ≤ w := by
  obtain ⟨net,cover⟩ := (isCompact_closedBall (0:CriticalEmbedding.E n) 17).elim_finite_subcover
    (fun y => ball y 1) (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x,mem_ball_self zero_lt_one⟩)
  refine ⟨net,?_⟩
  intro x z w wp nearby
  let u := w⁻¹ • (z-x)
  have hu : u ∈ closedBall (0:CriticalEmbedding.E n) 17 := by
    rw [mem_closedBall,dist_zero_right]
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos wp,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left nearby (inv_nonneg.mpr wp.le)).trans_eq
      (by field_simp [wp.ne'])
  obtain ⟨y,hy,close⟩ := mem_iUnion₂.mp (cover hu)
  have recover : w • u = z-x := by simp [u,smul_smul,wp.ne']
  have difference : (x+w • y)-z = w • (y-u) := by rw [smul_sub,recover]; abel
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,difference,norm_smul,Real.norm_of_nonneg wp.le,← dist_eq_norm,dist_comm y u]
  exact mul_le_of_le_one_right wp.le (mem_ball.mp close).le

#print axioms HistoryLayerLabels
#print axioms history_room_net

/-- Cover an arbitrary chart origin by one fixed net. Only the
multiplicity of the inner room balls enters the price. -/
theorem history_room_cover (owner : Room → L) (center : Room → X)
    (w : Pos) (overlap : ℕ)
    (bound : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
      owner i = b ∧ dist x (center i) ≤ (w:ℝ))).card ≤ overlap) (origin : L → X) :
    ∃ kept : Finset Room, kept.card ≤ Fintype.card L * (history_room_net n).choose.card * overlap ∧
      ∀ i, dist (center i) (origin (owner i)) ≤ 17*(w:ℝ) → i ∈ kept := by
  let net := (history_room_net n).choose
  let row := fun a : L × ↥net => Finset.univ.filter (fun i : Room =>
    owner i = a.1 ∧ dist (origin a.1+(w:ℝ) • a.2.val) (center i) ≤ (w:ℝ))
  refine ⟨Finset.univ.biUnion row,?_,?_⟩
  · have card : (Finset.univ.biUnion row).card ≤ (Finset.univ : Finset (L × ↥net)).card*overlap := by
      apply Finset.card_biUnion_le_card_mul
      intro a _
      exact bound _ _
    simpa only [net,Finset.card_univ,Fintype.card_prod,Fintype.card_coe] using card
  · intro i nearby
    obtain ⟨y,hy,fit⟩ := (history_room_net n).choose_spec _ _ _ w.property nearby
    exact Finset.mem_biUnion.mpr ⟨(owner i,⟨y,hy⟩),Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,fit⟩⟩

#print axioms history_room_cover

theorem history_layer_neighbors {levels : ℕ}
    (owner : Room → L) (center : Room → X) (w : Pos) (overlap : ℕ)
    (bound : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
      owner i = b ∧ dist x (center i) ≤ (w:ℝ))).card ≤ overlap)
    (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (inner : ∀ i, K i ⊆ closedBall (center i) (16*(w:ℝ)))
    (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ)
    (hs : ∀ i, sheets i ≤ maxSheet) (ha : ∀ i, slots i ≤ maxSlot)
    (step : Fin levels → Pos) (halo : ℝ) (nn : 0 ≤ halo) (small : halo ≤ w) :
    let Bank := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let Key := Σ t : Fin levels, Bank t
    let point := fun a : Key => physicalLatticeSite (step a.1:ℝ) a.2.2.2.1.val
    let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
    ∀ (origin : Key → L → X) (zone : Key → Finset Key),
    (∀ a b, b ∈ zone a → dist (point b) (origin a (owner b.2.1)) ≤ halo) →
    ∀ a, (zone a).card ≤ ⌈∑ t : Fin levels, ((roomCap*maxSheet*maxSlot:ℕ):ℝ)*
        (2*(halo/(step t:ℝ))+5)^n⌉₊ := by
  intro Bank Key point roomCap origin zone visible a
  obtain ⟨kept,card,present⟩ := history_room_cover owner center w overlap bound (origin a)
  let row := fun t : Fin levels => Finset.univ.filter (fun b : Bank t =>
    dist (point ⟨t,b⟩) (origin a (owner b.1)) ≤ halo)
  have container : zone a ⊆ (Finset.univ : Finset (Fin levels)).sigma row := by
    rintro ⟨t,b⟩ hb
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,visible a ⟨t,b⟩ hb⟩⟩
  have count (t : Fin levels) : ((row t).card:ℝ) ≤
      ((roomCap*maxSheet*maxSlot:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n := by
    let idx := fun b : Bank t => -b.2.2.1.val
    have fresh : Injective (fun b : Bank t => (b.1,b.2.1.val,b.2.2.2.val,idx b)) := by
      rintro ⟨i,sh,j,k⟩ ⟨i',sh',j',k'⟩ eqn
      have first : i = i' := congrArg Prod.fst eqn
      subst i'
      have col : sh = sh' := Fin.ext (congrArg (fun p => p.2.1) eqn)
      have angle : k = k' := Fin.ext (congrArg (fun p => p.2.2.1) eqn)
      have index : j = j' := Subtype.ext (neg_injective (congrArg (fun p => p.2.2.2) eqn))
      subst sh'; subst k'; subst j'; rfl
    have active (b : Bank t) (hb : b ∈ row t) : b.1 ∈ kept := by
      have site := (mem_physicalLatticeSites (K b.1) (compact b.1) (step t) b.2.2.1.val).mp b.2.2.1.property
      have nearby : dist (point ⟨t,b⟩) (center b.1) ≤ 16*(w:ℝ) := mem_closedBall.mp (inner b.1 site)
      have close : dist (point ⟨t,b⟩) (origin a (owner b.1)) ≤ halo := (Finset.mem_filter.mp hb).2
      apply present
      apply (dist_triangle _ (point ⟨t,b⟩) _).trans
      rw [dist_comm (center b.1)]
      linarith only [nearby,close,small]
    let coordinate := fun i : Room => fun k : Fin n => ((step t:ℝ)⁻¹ • (origin a (owner i)-(0:X))) k
    have rad := div_nonneg nn (step t).property.le
    refine (registered_site_count (row t) kept Sigma.fst (fun b => b.2.1.val) (fun b => b.2.2.2.val)
      idx fresh roomCap maxSheet maxSlot card active (fun b _ => b.2.1.isLt.trans_le (hs b.1))
      (fun b _ => b.2.2.2.isLt.trans_le (ha b.1)) coordinate rad ?_).trans ?_
    · intro b hb
      apply primaryGrid_coordinate_bound (0:X) (origin a (owner b.1)) (step t) (idx b)
      intro k
      rw [← show point ⟨t,b⟩ = CriticalEmbedding.Convergence.Smoothing.nativeGridCenter (0:X) (step t) (idx b) from physicalLatticeSite_original _ _]
      have close : dist (point ⟨t,b⟩) (origin a (owner b.1)) ≤ halo := (Finset.mem_filter.mp hb).2
      have norm : ‖origin a (owner b.1)-point ⟨t,b⟩‖ ≤ halo := by
        rw [← dist_eq_norm,dist_comm]; exact close
      calc
        _ ≤ ‖origin a (owner b.1)-point ⟨t,b⟩‖ := PiLp.norm_apply_le _ _
        _ ≤ halo := norm
        _ = (step t:ℝ)*(halo/(step t:ℝ)) := by field_simp [(step t).property.ne']
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n)
        (Nat.cast_nonneg _)
  apply (Finset.card_le_card container).trans
  rw [Finset.card_sigma]
  have sum := (Finset.sum_le_sum (s:=Finset.univ) (fun t _ => count t)).trans (Nat.le_ceil _)
  exact_mod_cast sum

#print axioms history_layer_neighbors

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
