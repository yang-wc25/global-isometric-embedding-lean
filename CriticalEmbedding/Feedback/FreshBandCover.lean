import CriticalEmbedding.Feedback.FreshBandPrimary
import CriticalEmbedding.Feedback.FreshCenterOverlap
import CriticalEmbedding.Feedback.LayerOccupancy

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance bandCoverFin (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

local notation "Pos₀" => {v : ℝ // 0 < v}

/-- A single slot of the original master lattice. The two copies of β
come from the radius and the step, respectively; neither is an extra
geometric price. -/
theorem broad_box_loss (n : ℕ) (d : Pos₀) {a β : ℝ}
    (ap : 0 < a) (small : a ≤ 1) (bn : 0 ≤ β) :
    (2 * ((d:ℝ)*(2/a^β)/((d:ℝ)*a^β)) + 3)^n ≤
      (7:ℝ)^n * a^(-((2:ℝ)*n*β)) := by
  have dp := d.property
  have rad : (d:ℝ)*(2/a^β)/((d:ℝ)*a^β) = 2*a^(-2*β) := by
    rw [neg_mul,Real.rpow_neg ap.le,two_mul β,Real.rpow_add ap]
    have hp := Real.rpow_pos_of_pos ap β
    field_simp <;> ring
  have one : 1 ≤ a^(-2*β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge ap small (show (-2:ℝ)*β ≤ 0 by linarith)
  rw [rad]
  calc
    _ ≤ (7*a^(-2*β))^n := pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast ap.le,show -2*β*(n:ℝ) = -((2:ℝ)*n*β) by ring]

/-- This is the room data *before* discarding the cover and pointwise
overlap in a retained band. The points need not have equal sheet counts,
and the support is tested at a common physical point, not by measuring
the observing chart in the owner's coordinates. -/
theorem broad_retained_count (site : Site₀) (layer : PhysicalBand n M)
    {Room : Type*} [Fintype Room] (owner : Room → idx)
    (center : Room → X₀) (u d : Pos₀) {β : ℝ}
    (bn : 0 ≤ β) (small : site.amplitude ≤ 1)
    (narrow : (d:ℝ)*(2/site.amplitude^β) ≤ (u:ℝ))
    (overlap count cap : ℕ)
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (sheets slots : Room → ℕ) (sizes : ∀ i, sheets i ≤ count ∧ slots i ≤ cap)
    (K : Room → Set X₀) (compact : ∀ i, IsCompact (K i))
    (body : Fin layer.count → Set M) :
    let h := site.amplitude
    let step : Pos₀ := ⟨(d:ℝ)*h^β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ locate : Fin layer.count ↪
      (Σ i : Room, Fin (sheets i) × ↥(physicalLatticeSites (K i) (compact i) step) × Fin (slots i)),
    (∀ p, let y := locate p
          let z := physicalLatticeSite (step:ℝ) y.2.2.1.val
          body p ⊆ site.window (owner y.1) ∧
          z ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
          ∀ x ∈ body p, ‖site.chart (owner y.1) x-z‖ ≤ (d:ℝ)*(2/h^β)) →
    ∀ x : M, ((Finset.univ.filter (fun p => x ∈ body p)).card:ℝ) ≤
      ((((Fintype.card idx * freshObserverCount n * overlap)*count*cap : ℕ):ℝ)*7^n) *
        h^(-((2:ℝ)*n*β)) := by
  classical
  intro h step locate geom x
  let A := Finset.univ.filter (fun p => x ∈ body p)
  let halo := (d:ℝ)*(2/h^β)
  have hp : 0 < h := site.positive
  have dp := d.property
  have nn : 0 ≤ halo := by dsimp [halo]; positivity
  let room := fun p => (locate p).1
  let sh := fun p => (locate p).2.1.val
  let sl := fun p => (locate p).2.2.2.val
  let code := fun p => -(locate p).2.2.1.val
  let z := fun p => physicalLatticeSite (step:ℝ) (locate p).2.2.1.val
  have inj : Injective (fun p => (room p,sh p,sl p,code p)) := by
    intro p q eq
    apply locate.injective
    dsimp only [room,sh,sl,code] at eq
    generalize locate p = y at eq ⊢
    generalize locate q = v at eq ⊢
    rcases y with ⟨i,j,l,t⟩
    rcases v with ⟨i',j',l',t'⟩
    have a : i = i' := congrArg Prod.fst eq
    subst i'
    have b : j = j' := Fin.ext (congrArg (fun a => a.2.1) eq)
    have c : t = t' := Fin.ext (congrArg (fun a => a.2.2.1) eq)
    have e : l = l' := Subtype.ext (neg_injective (congrArg (fun a => a.2.2.2) eq))
    subst j'; subst t'; subst l'; rfl
  have outer (i : Room) : closedBall (center i) (16*(u:ℝ)) ⊆
      (site.chart (owner i)).target :=
    (closedBall_subset_ball (show 16*(u:ℝ)<32*(u:ℝ) by linarith only [u.property])).trans (inside i)
  let kept := Finset.univ.filter (fun i => x ∈ tsupport
    (materialPhysicalBump (site.chart (owner i)) (center i) (freshObserverWidth u)))
  have keptBound := fresh_observer_overlap site.chart owner center u overlap outer many x
  have live (p) (mem : p ∈ A) : room p ∈ kept := by
    have yes : x ∈ body p := (Finset.mem_filter.mp mem).2
    let e := site.chart (owner (room p))
    have source : x ∈ e.source := site.inside _ ((geom p).1 yes)
    have far : dist (e x) (z p) ≤ (u:ℝ) := by
      rw [dist_eq_norm]
      exact ((geom p).2.2 x yes).trans narrow
    obtain ⟨_, germ⟩ := fresh_observer_plateau e (center (room p)) (z p) (e x) u
      (outer _) (mem_closedBall.mp (geom p).2.1) far
    have one : materialPhysicalBump e (center (room p)) (freshObserverWidth u)
        (e.symm (e x)) = 1 := germ.eq_of_nhds
    rw [e.left_inv source] at one
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,subset_tsupport _ (one.trans_ne one_ne_zero)⟩
  let coord := fun i : Room => fun j : Fin n =>
    ((step:ℝ)⁻¹ • (site.chart (owner i) x - (0:X₀))) j
  have bound := registered_site_count A kept room sh sl code inj
    _ count cap keptBound live
    (fun p _ => (locate p).2.1.isLt.trans_le (sizes _).1)
    (fun p _ => (locate p).2.2.2.isLt.trans_le (sizes _).2) coord
    (div_nonneg nn step.property.le)
  refine (bound ?_).trans ?_
  · intro p mem
    intro j
    refine primaryGrid_coordinate_bound (0:X₀) (site.chart (owner (room p)) x) step (code p) ?_ j
    intro l
    rw [← show z p = nativeGridCenter (0:X₀) step (code p) from physicalLatticeSite_original _ _]
    calc
      _ ≤ ‖site.chart (owner (room p)) x - z p‖ := PiLp.norm_apply_le _ _
      _ ≤ halo := (geom p).2.2 x (Finset.mem_filter.mp mem).2
      _ = (step:ℝ)*(halo/(step:ℝ)) := by field_simp [step.property.ne']
  · rw [mul_assoc, mul_assoc _ ((7:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (broad_box_loss n d hp small bn)
      (Nat.cast_nonneg (Fintype.card idx * freshObserverCount n * overlap * (count * cap)))

private theorem broad_scaled_support (r : ℝ)
    (f : M → CriticalEmbedding.E (criticalDim n)) :
    tsupport (r • f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  intro hz
  exact hx (by simp only [Pi.smul_apply,hz,smul_zero])

/-- One closed support per *original* atom. No duplication of labels
at an overlap and no count of inactive rooms. -/
def broad_primary_cover (site : Site₀) (family : Fin depth → PhysicalBand n M)
    (scales : Fin depth → ℝ) (positive : ∀ i, 0 ≤ scales i)
    (owner : ∀ i, Fin (family i).count → idx)
    (body : ∀ i, Fin (family i).count → Set M)
    (closed : ∀ i j, IsClosed (body i j))
    (inside : ∀ i j, body i j ⊆ site.window (owner i j))
    (re : ∀ i j, tsupport ((family i).primary.realPosition j) ⊆ body i j)
    (im : ∀ i j, tsupport ((family i).primary.imagPosition j) ⊆ body i j)
    (rate loss : ℝ≥0)
    (few : ∀ i x, ((Finset.univ.filter (fun j => x ∈ body i j)).card:ℝ) ≤
      (rate:ℝ)*site.amplitude^(-(loss:ℝ))) :
    MixedPrimaryCover site (total family scales) := by
  classical
  let source := fun a => owner (read family a).1 (read family a).2
  let slot := fun a => body (read family a).1 (read family a).2
  let region := fun a => (site.chart (source a)) '' slot a
  have back (a) : (site.chart (source a)).symm '' region a = slot a := by
    let e := site.chart (source a)
    have stay : slot a ⊆ e.source := (inside _ _).trans (site.inside _)
    change e.symm '' (e '' slot a) = slot a
    rw [Set.image_image]
    calc
      _ = id '' slot a := Set.image_congr (fun x hx => e.left_inv (stay hx))
      _ = _ := Set.image_id _
  refine ⟨source,region,fun i => .inl i.val,?_,?_,?_,fun _ => Or.inl rfl,
    depth * rate,loss,?_⟩
  · intro a
    rw [back]
    exact closed _ _
  · intro a
    change tsupport (((fixedLabelCells (Fintype.card (Label family))).positions
      (primaryAtomicLaw (mass family scales)) id (raw family)).realPosition a) ⊆ _
    rw [back,positions family scales positive]
    exact (broad_scaled_support _ ((raw family).realPosition a)).trans (re _ _)
  · intro a
    change tsupport (((fixedLabelCells (Fintype.card (Label family))).positions
      (primaryAtomicLaw (mass family scales)) id (raw family)).imagPosition a) ⊆ _
    rw [back,positions family scales positive]
    exact (broad_scaled_support _ ((raw family).imagPosition a)).trans (im _ _)
  intro b z _
  let x := (site.chart b).symm z
  let hits := Finset.univ.filter (fun a => x ∈ slot a)
  have incl : activeIntegerPacketModes site.chart source region b z ⊆ hits := by
    intro a ha
    have hit : x ∈ (site.chart (source a)).symm '' region a := (Finset.mem_filter.mp ha).2
    rw [back] at hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
  have split : (hits.card : ℝ) = ∑ i, ((Finset.univ.filter (fun j => x ∈ body i j)).card:ℝ) := by
    let f : Label family → ℝ := fun p => if x ∈ body p.1 p.2 then 1 else 0
    calc
      _ = ∑ a, f (read family a) := by simp only [hits,slot,f,←Finset.sum_filter,
        Finset.sum_const,nsmul_eq_mul,mul_one]
      _ = ∑ p, f p := (read family).sum_comp f
      _ = _ := by
        unfold Label
        rw [Fintype.sum_sigma]
        simp only [f,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr (Finset.card_le_card incl)).trans ?_
  rw [split]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => few i x).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    NNReal.coe_mul,NNReal.coe_natCast,mul_assoc]

#print axioms broad_box_loss
#print axioms broad_retained_count
#print axioms broad_primary_cover
end CriticalEmbedding.Feedback.PhysicalBand
