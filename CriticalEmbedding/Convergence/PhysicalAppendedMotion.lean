import CriticalEmbedding.Convergence.PhysicalAppendedReceiver
import CriticalEmbedding.Convergence.PhysicalSelectedGuardTransfer

/-! Order m+3 movement of the actual new diagonal.  The uncut term is not
a small error.  Its Gaussian lattice fee retains the entire angular loss. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory FreshRadialWindow
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Pos" => {d : ℝ // 0 < d}
local notation "Demand" => TensorSection (I := 𝓘(ℝ,X)) (M := M)


set_option Elab.async false
set_option maxRecDepth 4400
open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06

private theorem measured_smaller {m : ℕ} {d δ : Pos} {O : Set X} {x : X}
    {g : X → ℝ} {fee : ℝ} (scale : (δ:ℝ) ≤ d)
    (jet : ForcingJet m d O {x} g fee) : ForcingJet m δ O {x} g fee := by
  refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
  intro i hi y hy
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le scale i)
    (norm_nonneg _)).trans (jet.budget.2.2 i hi y hy)

/-- The numerical use of sampled_grid_cost below is at normalization one:
the angular ledger, not a decay assumption, pays for the full main term. -/
theorem selected_motion_raw {rate : ℝ} (hr : 0 < rate) (n : ℕ) :
    ∃ lattice > (0:ℝ),
    ∀ {I : Type*} [Fintype I] {O : Set (CriticalEmbedding.E n)} {m : ℕ}
      (A : Set (CriticalEmbedding.E n)) (ca : IsCompact A)
      (step d δ : Pos) (fine : (step:ℝ) ≤ d) (small : (δ:ℝ) ≤ d)
      (r : ℕ) (idx : I ≃ Fin r × ↥(physicalLatticeSites A ca step))
      (count : I → ℕ) (read : ∀ t, Fin (count t) → CriticalEmbedding.E n → ℝ)
      (total : ∀ t, Fin (count t) → ℝ) (mask : CriticalEmbedding.E n → ℝ)
      (x : CriticalEmbedding.E n) (op : IsOpen O) (hx : x ∈ O)
      {gain A₀ budget ledger : ℝ}, 0 ≤ gain → 0 ≤ A₀ → 0 ≤ ledger →
    let jac := ((step:ℝ)/(d:ℝ))^n
    let c := fun t => physicalLatticeSite (step:ℝ) (idx t).2.val
    (∀ t, (mask (c t))^2 ≤ budget^2) →
    (∀ t, (∑ i, |total t i|) ≤ jac*ledger) →
    (∀ t i, ForcingJet m d O {x} (read t i)
      (A₀*Real.exp (-rate*‖primaryOffset (c t) d x‖^2))) →
    ForcingJet m δ O {x} (fun z => gain*(∑ t, ∑ i, total t i*(mask (c t))^2*read t i z))
      ((r:ℝ)*ledger*((gain*(budget^2*A₀))*lattice)) := by
  obtain ⟨lattice,positive,paid⟩ := sampled_grid_cost hr n
  refine ⟨lattice,positive,?_⟩
  intro I _ O m A ca step d δ fine small r idx count read total mask x op hx
    gain A₀ budget ledger gp ap lp jac c cut joint price
  let cost := gain*(budget^2*A₀)
  let charged := fun t i z => gain * (total t i*(mask (c t))^2 * read t i z)
  have all : ForcingJet m δ O {x} (fun z => ∑ t, ∑ i, charged t i z)
      ((r:ℝ)*ledger*(cost*lattice)*(1:ℝ)^(1/8:ℝ)) := by
    refine paid A ca step d δ fine r idx count charged total x op hx
      (a:=1) (loss:=0) (C₀:=cost) (S₀:=ledger) one_pos le_rfl (by norm_num) ?_ lp ?_ ?_
    · dsimp only [cost]; positivity
    · intro t
      simpa only [Real.one_rpow,one_mul] using joint t
    intro t i
    let coeff := gain*(total t i*(mask (c t))^2)
    let p := Real.exp (-rate*‖primaryOffset (c t) d x‖^2)
    have j : ForcingJet m δ O {x} (charged t i) (|coeff| * (A₀*p)) := by
      apply ForcingJet.congr op (singleton_subset_iff.mpr hx)
        (ForcingJet.scale op (singleton_subset_iff.mpr hx) coeff (measured_smaller small (price t i)))
      intro z _
      change gain*(total t i*(mask (c t))^2*read t i z) = coeff*read t i z
      dsimp only [coeff]; ring
    refine j.increase ?_
    have pp : 0 ≤ p := (Real.exp_pos _).le
    have absCoeff : |coeff| = gain*(|total t i| * (mask (c t))^2) := by
      dsimp only [coeff]
      rw [abs_mul,abs_of_nonneg gp,abs_mul,abs_of_nonneg (sq_nonneg (mask (c t)))]
    rw [absCoeff,Real.one_rpow,mul_one]
    calc
      _ ≤ gain*(|total t i| * budget^2)*(A₀*p) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (cut t) (abs_nonneg _)) gp) (mul_nonneg ap pp)
      _ = |total t i| * cost * p := by dsimp only [cost]; ring
  rw [Real.one_rpow,mul_one] at all
  refine ForcingJet.congr op (singleton_subset_iff.mpr hx) all ?_
  intro z _
  simp only [charged,Finset.mul_sum]
#print axioms selected_motion_raw


private theorem measured_blank (e : OpenPartialHomeomorph M X) (x : X) :
    chartTensorField e (0 : Demand) x = 0 := by
  ext u v <;> rfl

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M] [DecidableEq L]

/-- Keep the full m+3 movement of the *powered* selected diagonal.  The
same incidence, atomic weights and guard are used by selected_appended_receiver.
Only the uncut receiver needs a d-scale price; no division by its gate is used. -/
theorem selected_appended_motion_at (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m stage r cap : ℕ) (budget rate rawCost maskCost cloud : ℝ)
    (hr : 0 < rate) (rp : 0 ≤ rawCost) (mp : 0 ≤ maskCost) (cp : 0 ≤ cloud) :
    ∃ price ≥ (0:ℝ), ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A →
    ∀ (step d w : Pos), (step:ℝ) ≤ d → (d:ℝ) ≤ w → (w:ℝ) ≤ 1 → ∀ (wb : Pos),
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X)
      (mask : I → M → ℝ) (O : I → Set X) (loss : ℝ),
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (mask i)
    let h := base.amplitude
    let height := blockExponent stage
    let gain := (h^height)^(-3:ℝ) * h^(-(height/32))
    let tail := (r:ℝ)*cloud*maskCost*h^(1/8:ℝ)
    (δ:ℝ) ≤ d → 0 ≤ loss → loss ≤ 1/40 →
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) wb))).card ≤ cap) →
    (∀ i, K i ⊆ tsupport (materialPhysicalBump (e i) (center i) wb)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    ∀ {angle : I → Type*} [∀ i, MeasurableSpace (angle i)] {law : ∀ i, Measure (angle i)}
      {count : I → ℕ} (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
      (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial base)
      (window : I → Set X) (cw : ∀ i, IsCompact (window i))
      (sheets : I → ℕ) (bound : ∀ i, sheets i ≤ r)
      (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
      (rad : ℝ) (intensity : ∀ i, Fin (count i) → angle i → ℝ)
      (raw : ∀ i t, Fin (atoms i t).count → Fin n → Fin n → X → ℝ),
    let jac := ((step:ℝ)/(d:ℝ))^n
    let z₀ := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (z₀ i t) rad
    let total := fun i t k => (atoms i t).weight k * (jac * intensity i t ((atoms i t).point k))
    let mass := fun i t k => (atoms i t).weight k *
      (jac * ((part i (z₀ i t))^2 * intensity i t ((atoms i t).point k)))
    let V := fun i t => (atoms i t).positions
      (selectedSitePrimary Z (fun _ _ => jac) α intensity i t)
    let bill := fun i t θ => gain * intensity i t θ
    let prim := fun i t => selectedSitePrimary Z (fun _ _ => jac) α bill i t
    let sample := fun a y u v => ∑ i, ∑ t, (atoms i t).diagonal (prim i t) (base.chart a) y u v
    (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) rad) →
    (∀ i, ForcingJet (guardDepth n stage (m+3)) w univ univ (part i) budget) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a l,
      ForcingJet (m+3) w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tail ∧
      ∀ t k, ForcingJet (m+3) d (O i) {e i p} (raw i t k a l)
        (rawCost*Real.exp (-rate*‖primaryOffset (z₀ i t) d (e i p)‖^2))) →
    ∀ a z, z ∈ base.obs a → ∀ u v,
      ForcingJet (m+3) δ (base.chart a).target {z} (fun y => sample a y u v)
        (price*gain*h^(-loss)*‖u‖*‖v‖) := by
  obtain ⟨C,hC,solve⟩ := measured_room_rates A body closed inside (m+3)
  obtain ⟨lattice,lp,totalPrice⟩ := selected_motion_raw hr n
  let price := (cap:ℝ)*C*((r:ℝ)*cloud*(maskCost+budget^2*rawCost*lattice))
  refine ⟨price,by dsimp only [price]; positivity,?_⟩
  intro base eqA
  subst A
  intro step d w fine small hw wb I _ owner center mask O loss δ e b K h height gain tail
    ds lp₀ ls overlap same bodyK op angle _ law count atoms Z window cw sheets bound idx rad intensity raw
    jac z₀ part α total mass V bill prim sample hi names safe pre joint charge a z hz u v
  have ap : 0 < h := base.positive
  have a₁ : h ≤ 1 := base.small
  have hp : 0 < height := blockExponent_pos stage
  have gp : 1 ≤ gain := by
    have f : 1 ≤ (h^height)^(-3:ℝ) := by
      calc
        _ = (h^height)^(0:ℝ) := (Real.rpow_zero _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos ap _)
          (Real.rpow_le_one ap.le a₁ hp.le) (by norm_num)
    have g : 1 ≤ h^(-(height/32)) := by
      calc
        _ = h^(0:ℝ) := (Real.rpow_zero _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ap a₁ (by linarith)
    exact one_le_mul_of_one_le_of_one_le f g
  have lossPaid : 1 ≤ h^(-loss) := by
    rw [← Real.rpow_zero h]
    exact Real.rpow_le_rpow_of_exponent_ge ap a₁ (by linarith)
  have gn : 0 ≤ gain := zero_le_one.trans gp
  have ln : 0 ≤ h^(-loss) := zero_le_one.trans lossPaid
  have hj : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  have active : ∀ i, K i ⊆ (e i).source := fun i => (bodyK i).trans (inside (owner i))
  have sparsity (p : M) : (Finset.univ.filter (fun i : I => p ∈ K i)).card ≤ cap := by
    refine (Finset.card_le_card ?_).trans (overlap p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,same i (Finset.mem_filter.mp hi).2⟩
  have hits : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) _ _ hz
  have supp : ∀ i t k, tsupport ((V i t).realPosition k) ⊆ K i ∧
      tsupport ((V i t).imagPosition k) ⊆ K i := fun i t k =>
    selected_material_support (e i) (mask i) (active i) (Z i t) (z₀ i t) rad
      (names i t) (safe i t) jac (intensity i t) (atoms i t).point (atoms i t).weight k
  let low := (r:ℝ)*(h^(-loss)*cloud)*((gain*(budget^2*rawCost))*lattice)
  have posLow : 0 ≤ low := by dsimp only [low]; positivity
  have posTail : 0 ≤ tail := by dsimp only [tail]; positivity
  let H := fun _ : I => (0 : Demand)
  have fee := solve base.center base.scale base.smallScale a δ ((ds.trans small).trans hw)
    owner cap K O gain tail low sparsity (fun i => isClosed_tsupport (mask i))
    bodyK op posTail posLow V H mass raw supp (fun _ _ _ => rfl)
  have localPay (i : I) (p : M) (hit : p ∈ K i) :
      e i p ∈ O i ∧ ∀ f l,
      ForcingJet (m+3) δ (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b f) (b l)-mass i t k*raw i t k f l y)) tail ∧
      ForcingJet (m+3) δ (O i) {e i p} (fun y => gain*((∑ t, ∑ k, mass i t k*raw i t k f l y)-
        chartTensorField (e i) (H i) y (b f) (b l))) low := by
    obtain ⟨hx,energy⟩ := charge i p hit
    refine ⟨hx,fun f l => ⟨measured_smaller (ds.trans small) (energy f l).1,?_⟩⟩
    have cut (t) : (part i (z₀ i t))^2 ≤ budget^2 := by
      have bound : |part i (z₀ i t)| ≤ budget := by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
          (pre i).budget.2.2 0 (Nat.zero_le _) (z₀ i t) (mem_univ _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) bound _
    have paid := totalPrice (window i) (cw i) step d δ fine ds (sheets i) (idx i)
      (fun t => (atoms i t).count) (fun t k => raw i t k f l) (total i) (part i)
      (e i p) (op i) hx gn rp (mul_nonneg ln cp) cut (joint i) (energy f l).2
    have add : (sheets i:ℝ)*(h^(-loss)*cloud)*((gain*(budget^2*rawCost))*lattice) ≤ low :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound i)) (mul_nonneg ln cp))
        (mul_nonneg (mul_nonneg gn (mul_nonneg (sq_nonneg budget) rp)) lp.le)
    apply ForcingJet.congr (op i) (singleton_subset_iff.mpr hx) (paid.increase add)
    intro y _
    simp only [H,measured_blank,ContinuousLinearMap.zero_apply,sub_zero]
    apply congrArg (gain * ·)
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun k _ => ?_))
    dsimp only [mass,total,z₀]; ring
  have paid := fee localPay z hz u v
  have capCost : (cap:ℝ)*(C*(tail+low)*(‖u‖*‖v‖)) ≤ price*gain*h^(-loss)*‖u‖*‖v‖ := by
    have shrink : h^(1/8:ℝ) ≤ gain*h^(-loss) :=
      (Real.rpow_le_one ap.le a₁ (by norm_num)).trans
        (one_le_mul_of_one_le_of_one_le gp lossPaid)
    have tailCost : tail ≤ (r:ℝ)*cloud*maskCost*(gain*h^(-loss)) :=
      mul_le_mul_of_nonneg_left shrink (by positivity)
    calc
      _ ≤ (cap:ℝ)*(C*((r:ℝ)*cloud*maskCost*(gain*h^(-loss))+low)*(‖u‖*‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add tailCost le_rfl) hC)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (Nat.cast_nonneg _)
      _ = _ := by dsimp only [low,price]; ring
  have diff := (selected_appended_jet atoms Z (fun _ _ => jac) α intensity H gain
    (base.chart a) u v (fun _ _ => hj) hi gn hits (paid.increase capCost)).1
  apply ForcingJet.congr (base.chart a).open_target (singleton_subset_iff.mpr hits)
    (ForcingJet.neg (base.chart a).open_target (singleton_subset_iff.mpr hits) diff)
  intro y _
  simp only [H,measured_blank,ContinuousLinearMap.zero_apply,Finset.sum_const_zero,mul_zero,zero_sub,Pi.neg_apply,neg_neg] <;> rfl

#print axioms selected_appended_motion_at

/-- When the two widths coincide, the original exact-support version follows. -/
theorem selected_appended_motion_sheets (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m stage r cap : ℕ) (budget rate rawCost maskCost cloud : ℝ)
    (hr : 0 < rate) (rp : 0 ≤ rawCost) (mp : 0 ≤ maskCost) (cp : 0 ≤ cloud) :
    ∃ price ≥ (0:ℝ), ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A →
    ∀ (step d w : Pos), (step:ℝ) ≤ d → (d:ℝ) ≤ w → (w:ℝ) ≤ 1 →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X)
      (mask : I → M → ℝ) (O : I → Set X) (loss : ℝ),
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (mask i)
    let h := base.amplitude
    let height := blockExponent stage
    let gain := (h^height)^(-3:ℝ) * h^(-(height/32))
    let tail := (r:ℝ)*cloud*maskCost*h^(1/8:ℝ)
    (δ:ℝ) ≤ d → 0 ≤ loss → loss ≤ 1/40 →
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) w))).card ≤ cap) →
    (∀ i, K i = tsupport (materialPhysicalBump (e i) (center i) w)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    ∀ {angle : I → Type*} [∀ i, MeasurableSpace (angle i)] {law : ∀ i, Measure (angle i)}
      {count : I → ℕ} (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
      (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial base)
      (window : I → Set X) (cw : ∀ i, IsCompact (window i))
      (sheets : I → ℕ) (bound : ∀ i, sheets i ≤ r)
      (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
      (rad : ℝ) (intensity : ∀ i, Fin (count i) → angle i → ℝ)
      (raw : ∀ i t, Fin (atoms i t).count → Fin n → Fin n → X → ℝ),
    let jac := ((step:ℝ)/(d:ℝ))^n
    let z₀ := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (z₀ i t) rad
    let total := fun i t k => (atoms i t).weight k * (jac * intensity i t ((atoms i t).point k))
    let mass := fun i t k => (atoms i t).weight k *
      (jac * ((part i (z₀ i t))^2 * intensity i t ((atoms i t).point k)))
    let V := fun i t => (atoms i t).positions
      (selectedSitePrimary Z (fun _ _ => jac) α intensity i t)
    let bill := fun i t θ => gain * intensity i t θ
    let prim := fun i t => selectedSitePrimary Z (fun _ _ => jac) α bill i t
    let sample := fun a y u v => ∑ i, ∑ t, (atoms i t).diagonal (prim i t) (base.chart a) y u v
    (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) rad) →
    (∀ i, ForcingJet (guardDepth n stage (m+3)) w univ univ (part i) budget) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a l,
      ForcingJet (m+3) w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tail ∧
      ∀ t k, ForcingJet (m+3) d (O i) {e i p} (raw i t k a l)
        (rawCost*Real.exp (-rate*‖primaryOffset (z₀ i t) d (e i p)‖^2))) →
    ∀ a z, z ∈ base.obs a → ∀ u v,
      ForcingJet (m+3) δ (base.chart a).target {z} (fun y => sample a y u v)
        (price*gain*h^(-loss)*‖u‖*‖v‖) := by
  obtain ⟨price,hp,solve⟩ := selected_appended_motion_at A body closed inside
    m stage r cap budget rate rawCost maskCost cloud hr rp mp cp
  refine ⟨price,hp,?_⟩
  intro base eqA step d w fine small hw I _ owner center mask O loss
    δ e b K h height gain tail ds lp₀ ls overlap same bodyK op
  exact solve base eqA step d w fine small hw w owner center mask O loss ds lp₀ ls
    overlap (fun i => (same i).subset) bodyK op

#print axioms selected_appended_motion_sheets

/-- Uniform sheet count specialization with exactly the same points. -/
theorem selected_appended_motion (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m stage r cap : ℕ) (budget rate rawCost maskCost cloud : ℝ)
    (hr : 0 < rate) (rp : 0 ≤ rawCost) (mp : 0 ≤ maskCost) (cp : 0 ≤ cloud) :
    ∃ price ≥ (0:ℝ), ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A →
    ∀ (step d w : Pos), (step:ℝ) ≤ d → (d:ℝ) ≤ w → (w:ℝ) ≤ 1 →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X)
      (mask : I → M → ℝ) (O : I → Set X) (loss : ℝ),
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (mask i)
    let h := base.amplitude
    let height := blockExponent stage
    let gain := (h^height)^(-3:ℝ) * h^(-(height/32))
    let tail := (r:ℝ)*cloud*maskCost*h^(1/8:ℝ)
    (δ:ℝ) ≤ d → 0 ≤ loss → loss ≤ 1/40 →
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) w))).card ≤ cap) →
    (∀ i, K i = tsupport (materialPhysicalBump (e i) (center i) w)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    ∀ {angle : I → Type*} [∀ i, MeasurableSpace (angle i)] {law : ∀ i, Measure (angle i)}
      {count : I → ℕ} (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
      (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial base)
      (window : I → Set X) (cw : ∀ i, IsCompact (window i))
      (idx : ∀ i, Fin (count i) ≃ Fin r × ↥(physicalLatticeSites (window i) (cw i) step))
      (rad : ℝ) (intensity : ∀ i, Fin (count i) → angle i → ℝ)
      (raw : ∀ i t, Fin (atoms i t).count → Fin n → Fin n → X → ℝ),
    let jac := ((step:ℝ)/(d:ℝ))^n
    let z₀ := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (z₀ i t) rad
    let total := fun i t k => (atoms i t).weight k * (jac * intensity i t ((atoms i t).point k))
    let mass := fun i t k => (atoms i t).weight k *
      (jac * ((part i (z₀ i t))^2 * intensity i t ((atoms i t).point k)))
    let V := fun i t => (atoms i t).positions
      (selectedSitePrimary Z (fun _ _ => jac) α intensity i t)
    let bill := fun i t θ => gain * intensity i t θ
    let prim := fun i t => selectedSitePrimary Z (fun _ _ => jac) α bill i t
    let sample := fun a y u v => ∑ i, ∑ t, (atoms i t).diagonal (prim i t) (base.chart a) y u v
    (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) rad) →
    (∀ i, ForcingJet (guardDepth n stage (m+3)) w univ univ (part i) budget) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a l,
      ForcingJet (m+3) w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tail ∧
      ∀ t k, ForcingJet (m+3) d (O i) {e i p} (raw i t k a l)
        (rawCost*Real.exp (-rate*‖primaryOffset (z₀ i t) d (e i p)‖^2))) →
    ∀ a z, z ∈ base.obs a → ∀ u v,
      ForcingJet (m+3) δ (base.chart a).target {z} (fun y => sample a y u v)
        (price*gain*h^(-loss)*‖u‖*‖v‖) := by
  obtain ⟨price,pos,applyPrice⟩ := selected_appended_motion_sheets A body closed inside
    m stage r cap budget rate rawCost maskCost cloud hr rp mp cp
  refine ⟨price,pos,?_⟩
  intro base eqA step d w fine small hw I _ owner center mask O loss δ e b K h height gain tail
    ds lp₀ ls overlap same bodyK op angle _ law count atoms Z window cw idx
  exact applyPrice base eqA step d w fine small hw owner center mask O loss ds lp₀ ls
    overlap same bodyK op atoms Z window cw (fun _ => r) (fun _ => le_rfl) idx

#print axioms selected_appended_motion

/-- The guard theorem chooses its coefficient before S₀ is supplied.
For an original (unpowered) cloud of mass ≤ jac * I this is exactly its
input at loss 1/40, with S₀ adjusted on *that same* cloud. -/
theorem selected_unweighted_cloud {T : Type*} [Fintype T] (weight : T → ℝ)
    {h jac I : ℝ} (ap : 0 < h) (cp : 0 ≤ I) (total : (∑ i, |weight i|) ≤ jac*I) :
    let S₀ := h^(1/40:ℝ)*I
    0 ≤ S₀ ∧ (∑ i, |weight i|) ≤ jac*(h^(-(1/40:ℝ))*S₀) := by
  intro S₀
  refine ⟨mul_nonneg (Real.rpow_nonneg ap.le _) cp,?_⟩
  dsimp only [S₀]
  rw [←mul_assoc (h^(-(1/40:ℝ))) (h^(1/40:ℝ)) I,←Real.rpow_add ap,neg_add_cancel,Real.rpow_zero,one_mul]
  exact total

/-- Pay the requested share before the site and its sample are chosen.
The tail has the extra 1/40 only for the pre-gain cloud above. The high
grid term has 9/8; both the low grid correction and integral still need
their own 1/40. A mere O(h^(1/8)) input does not have this consequence. -/
theorem selected_appended_release (cap r : ℕ) (C I C₁ high low picard ε : ℝ)
    (c₀ : 0 ≤ C) (i₀ : 0 ≤ I) (c₁ : 0 ≤ C₁) (hi : 0 ≤ high)
    (lo : 0 ≤ low) (pic : 0 ≤ picard) (ep : 0 < ε) :
    ∃ h₀ > (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ h₀ →
    let S₀ := h^(1/40:ℝ)*I
    let tail := (r:ℝ)*S₀*C₁*h^(1/8:ℝ)
    let reserve := high*h^(9/8:ℝ) + low*h^(1/8+1/40:ℝ)
    let integral := picard*h^(1/8+1/40:ℝ)
    let price := (cap:ℝ)*C*(tail + (reserve + integral))
    price ≤ ε*h^(1/8:ℝ) ∧
      ∀ (m : ℕ) (δ : Pos) (Ω : Set X) (z u v : X) (diff : X → ℝ), IsOpen Ω → z ∈ Ω →
      ForcingJet m δ Ω {z} diff (price*‖u‖*‖v‖) →
      ForcingJet m δ Ω {z} diff (ε*h^(1/8:ℝ)*‖u‖*‖v‖) ∧
      ∀ k ≤ m, Nonempty (QuarticComponentJet diff z k (δ:ℝ) (ε*h^(1/8:ℝ)*‖u‖*‖v‖)) := by
  let P := (cap:ℝ)*C*((r:ℝ)*I*C₁+(high+low+picard))
  have pp : 0 ≤ P := by dsimp only [P]; positivity
  let t := ε/(1+P)
  have tp : 0 < t := div_pos ep (by positivity)
  refine ⟨t^40,pow_pos tp _,?_⟩
  intro h hp hs small S₀ tail reserve integral price
  have small₁ : h^(1/40:ℝ) ≤ t := by
    refine (Real.rpow_le_rpow hp.le small (by norm_num : (0:ℝ) ≤ 1/40)).trans_eq ?_
    rw [←Real.rpow_natCast t 40,←Real.rpow_mul tp.le]
    norm_num
  have ratio : P*h^(1/40:ℝ) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left small₁ pp).trans ?_
    calc
      _ ≤ (1+P)*t := mul_le_mul_of_nonneg_right (by linarith) tp.le
      _ = ε := mul_div_cancel₀ ε (show 1+P ≠ 0 from (by positivity : 0 < 1+P).ne')
  have release : price ≤ ε*h^(1/8:ℝ) := by
    have highBound : high*h^(9/8:ℝ) ≤ high*h^(1/8+1/40:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hs (by norm_num)) hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ratio (Real.rpow_nonneg hp.le (1/8:ℝ)))
    dsimp only [price,reserve]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (add_le_add (add_le_add highBound le_rfl) le_rfl))
      (mul_nonneg (Nat.cast_nonneg cap) c₀)).trans_eq ?_
    dsimp only [tail,S₀,integral,P]
    rw [Real.rpow_add hp]
    ring
  refine ⟨release,?_⟩
  intro m δ Ω z u v diff op hz paid
  have jet := paid.increase (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right release (norm_nonneg u)) (norm_nonneg v))
  refine ⟨jet,?_⟩
  intro k hk
  have smooth : ContDiffOn ℝ k diff Ω := jet.smooth.of_le (by simp)
  refine ⟨⟨Ω,op,hz,smooth z hz,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op hz]
  exact jet.budget.2.2 k hk z (mem_singleton z)
#print axioms selected_unweighted_cloud
#print axioms selected_appended_release
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
