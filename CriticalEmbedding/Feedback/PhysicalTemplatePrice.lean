import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Convergence.Smoothing.MixedDerivativeTransport
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! Pay the selected offset and the signed response before the family,
slots or state. The configuration uses the original unprojected
columns and the actual linear kernel read at each named label. -/

noncomputable section
open Set Function Filter Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1500000

namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- Same order as the material configuration of the original room.
There is no restriction on the later enumeration of its labels. -/
abbrev PhysicalTemplate (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n m : ℕ) :=
  Fin m → (Fin m → V) × ((V →L[ℝ] CriticalEmbedding.E n) × (ℝ × ℝ))

namespace PhysicalTemplate
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n m : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def vector (a : Fin m) (p : PhysicalTemplate V n m) (j : Fin m) : X :=
  (p a).2.1 ((p a).1 j)

def offset (a : Fin m) : PhysicalTemplate V n m → ℝ :=
  nativeMeanOffset (vector a) (fun p => (p a).2.2.2) a

def response (a : Fin m) : PhysicalTemplate V n m → V →L[ℝ] ℝ :=
  nativeMeanResponse (vector a) (fun p => (p a).2.2.1) (fun p => (p a).2.1) a

def body (a : Fin m) (cap δ : ℝ) : Set (PhysicalTemplate V n m) :=
  {p | ‖p‖ ≤ cap ∧ ∀ u : X, ‖u‖ = 1 → ∃ j, δ ≤ inner ℝ (vector a p j) u}

private def domain (a : Fin m) : Set (PhysicalTemplate V n m) :=
  {p | ∀ u : X, u ≠ 0 → ∃ j, 0 < inner ℝ (vector a p j) u}

private theorem smooth_vector (a j : Fin m) :
    ContDiff ℝ ∞ (fun p : PhysicalTemplate V n m => vector a p j) := by
  have rd : ContDiff ℝ ∞ (fun p : PhysicalTemplate V n m => (p a).2.1) := by fun_prop
  have col : ContDiff ℝ ∞ (fun p : PhysicalTemplate V n m => (p a).1 j) := by fun_prop
  exact rd.clm_apply col

private theorem open_domain (a : Fin m) :
    IsOpen (domain (V:=V) (n:=n) a) := by
  letI : Nonempty (Fin m) := ⟨a⟩
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨W,op,here,_,_,_,_,_,signed⟩ := exists_nativeMean_signed_window univ isOpen_univ
    (vector (V:=V) (n:=n) a) (fun j => (smooth_vector a j).contDiffOn) p (mem_univ p) hp
  exact Filter.mem_of_superset (op.mem_nhds here) (fun z hz => signed z hz)

private theorem compact_body (a : Fin m) (cap δ : ℝ) :
    IsCompact (body (V:=V) (n:=n) a cap δ) := by
  let good : Set (PhysicalTemplate V n m) :=
    ⋂ u : {w : X // ‖w‖ = 1}, ⋃ j : Fin m, {p | δ ≤ inner ℝ (vector a p j) u.val}
  have cl : IsClosed good := isClosed_iInter fun u => isClosed_iUnion_of_finite fun j =>
    isClosed_le continuous_const ((smooth_vector a j).continuous.inner continuous_const)
  have same : body a cap δ = closedBall (0 : PhysicalTemplate V n m) cap ∩ good := by
    ext p
    simp only [body,good,mem_setOf_eq,mem_inter_iff,mem_closedBall,
      dist_zero_right,mem_iInter,mem_iUnion,Subtype.forall]
  rw [same]
  exact (isCompact_closedBall _ _).inter_right cl

private theorem inside (a : Fin m) (cap δ : ℝ) (hd : 0 < δ) :
    body (V:=V) (n:=n) a cap δ ⊆ domain a := by
  intro p hp u hu
  have h : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have unit : ‖‖u‖⁻¹ • u‖ = 1 := by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),h.ne']
  obtain ⟨j,hj⟩ := hp.2 _ unit
  have hit : 0 < ‖u‖⁻¹ * inner ℝ (vector a p j) u := by
    simpa only [real_inner_smul_right] using hd.trans_le hj
  refine ⟨j,?_⟩
  by_contra! non
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h).le non)) hit

private theorem smooth_readers (a : Fin m) :
    ContDiffOn ℝ ∞ (offset (V:=V) (n:=n) a) (domain a) ∧
    ContDiffOn ℝ ∞ (response (V:=V) (n:=n) a) (domain a) := by
  letI : Nonempty (Fin m) := ⟨a⟩
  have op := open_domain (V:=V) (n:=n) a
  have sign : ∀ z ∈ domain (V:=V) (n:=n) a, ∀ u : X, u ≠ 0 →
      ∃ j, 0 < inner ℝ (vector a z j) u := fun _ hz => hz
  have reg (j : Fin m) : ContDiffOn ℝ ∞ (fun p => vector a p j) (domain (V:=V) (n:=n) a) :=
    (smooth_vector a j).contDiffOn
  exact ⟨nativeMeanOffset_smoothOn _ op _ (fun p => (p a).2.2.2) reg (by fun_prop) sign a,
    nativeMeanResponse_smoothOn _ op _ (fun p => (p a).2.2.1) (fun p => (p a).2.1) reg
      (by fun_prop) (by fun_prop) sign a⟩

private theorem compact_price (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n m J : ℕ) (cap δ : ℝ) (hd : 0 < δ) :
    ∃ A ≥ (0:ℝ), ∀ a : Fin m, ∀ k ≤ J, ∀ p ∈ body (V:=V) (n:=n) a cap δ,
      ‖iteratedFDeriv ℝ k (offset a) p‖ ≤ A ∧
      ‖iteratedFDeriv ℝ k (response a) p‖ ≤ A := by
  let K := fun a : Fin m => body (V:=V) (n:=n) a cap δ
  have compact (a) : IsCompact (K a) := compact_body a cap δ
  have localize (a) (p) (hp : p ∈ K a) := (open_domain a).mem_nhds (inside a cap δ hd hp)
  obtain ⟨R,r,base⟩ := exists_compact_coefficient_jet_price K compact offset
    (fun a p hp => (smooth_readers a).1.contDiffAt (localize a p hp)) 0 J
  obtain ⟨U,u,read⟩ := exists_compact_coefficient_jet_price K compact response
    (fun a p hp => (smooth_readers a).2.contDiffAt (localize a p hp)) 0 J
  refine ⟨max R U,r.trans (le_max_left ..),?_⟩
  intro a k hk p hp
  exact ⟨(base a k hk p hp).trans (le_max_left ..),(read a k hk p hp).trans (le_max_right ..)⟩

/-- A uniform price works even when the number of elected labels,
their order, the width and the raw chart configuration are chosen later. -/
theorem uniform_reader_price (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n count J : ℕ) (cap δ slow : ℝ) (hd : 0 < δ) (one : 1 ≤ slow) :
    ∃ fee ≥ (0:ℝ), ∀ m ≤ count, ∀ a : Fin m, ∀ (v : Pos) (O : Set (CriticalEmbedding.E n)), IsOpen O →
      ∀ raw : CriticalEmbedding.E n → PhysicalTemplate V n m, ContDiffOn ℝ ∞ raw O →
      MapsTo raw O (body a cap δ) → WeightedJetBound J v O raw slow →
        ForcingJet J v O O (offset a ∘ raw) fee ∧
        ForcingJet J v O O (response a ∘ raw) fee := by
  choose A pos rows using fun m => compact_price V n m J cap δ hd
  let B := ∑ m ∈ Finset.range (count+1), A m
  have nn : 0 ≤ B := Finset.sum_nonneg (fun m _ => pos m)
  have ns := zero_le_one.trans one
  let pay := (J.factorial:ℝ) * B * slow^J
  have p : 0 ≤ pay := by unfold pay; positivity
  refine ⟨pay,p,?_⟩
  intro m hm a v O op raw reg valid paid
  have bound : A m ≤ B := Finset.single_le_sum (f:=A) (fun k _ => pos k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have maps : MapsTo raw O (domain a) := fun _ hx => inside a cap δ hd (valid hx)
  have compose {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : PhysicalTemplate V n m → Y) (smooth : ContDiffOn ℝ ∞ f (domain a))
      (jets : ∀ k ≤ J, ∀ x ∈ O, ‖iteratedFDeriv ℝ k f (raw x)‖ ≤ A m) :
      ForcingJet J v O O (f ∘ raw) pay := by
    have regular := smooth.comp reg maps
    refine ⟨regular,regular.of_le (by simp),p,?_⟩
    intro k hk x hx
    exact ground_composite_jet_on f raw x J k hk (open_domain a) op hx maps smooth reg
      v.property one (fun j hj => (jets j (hj.trans hk) x hx).trans bound)
      (fun j _ hj => paid.2 j (hj.trans hk) x hx)
  exact ⟨compose _ (smooth_readers a).1 (fun j hj _ hx => (rows m a j hj _ (valid hx)).1),
    compose _ (smooth_readers a).2 (fun j hj _ hx => (rows m a j hj _ (valid hx)).2)⟩

#print axioms uniform_reader_price
end PhysicalTemplate
end CriticalEmbedding.Endpoint
