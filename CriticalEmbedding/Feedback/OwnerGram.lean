import CriticalEmbedding.Feedback.VisitColumn
import CriticalEmbedding.Feedback.PhysicalRevisits

/-! Price an actual occupied Gram change on its source chart.
The owner supplies the phase. Only the resulting raw tensor is moved
to an observation chart. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096


variable [T2Space M] [CompactSpace M]
local notation "Raw" => TensorSection (I:=IM) (M:=M)


open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
variable {stage : ℕ}

def oneSlot (W : QuarticWeight n M) (l : Fin W.count)
    (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField l)) : GlobalSamplingPrimary Unit n M :=
  ⟨fun _ => W.realField l,fun _ => W.imagField l,fun _ => W.realSmooth l,fun _ => sm⟩

def gramChange {W U : QuarticWeight n M} (j : Fin W.count) (l : Fin U.count) : Raw :=
  (physicalHermitianMeanTensor (U.realField l) (U.imagField l)).val -
    (physicalHermitianMeanTensor (W.realField j) (W.imagField j)).val

theorem gram_change_formula {W U : QuarticWeight n M} (j : Fin W.count) (l : Fin U.count)
    (e : OpenPartialHomeomorph M X) :
    chartTensorField e (gramChange (W:=W) (U:=U) j l) = bandGram U l e - bandGram W j e :=
  chartTensorField_sub e _ _

theorem gram_change_chart {W U : QuarticWeight n M}
    (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (S : Set M) (closed : IsClosed S)
    (old : tsupport (W.realField j) ⊆ S ∧ tsupport (W.imagField j) ⊆ S)
    (live : tsupport (U.realField l) ⊆ S ∧ tsupport (U.imagField l) ⊆ S) :
    let f := chartTensorField e (gramChange (W:=W) (U:=U) j l)
    ContDiffOn ℝ ∞ f e.target ∧ ∀ x ∈ e.target, e.symm x ∉ S → f =ᶠ[𝓝 x] fun _ => 0 := by
  rw [gram_change_formula]
  let A := oneSlot W j sw
  let B := oneSlot U l su
  refine ⟨(B.chartMean_smooth e he ()).sub (A.chartMean_smooth e he ()),?_⟩
  intro x hx outside
  filter_upwards [A.chartMean_eventually_zero_off e he S closed (fun _ => old) hx outside,
    B.chartMean_eventually_zero_off e he S closed (fun _ => live) hx outside] with y hy ky
  change B.chartMean e () y - A.chartMean e () y = 0
  exact sub_eq_zero.mpr ((ky ()).trans (hy ()).symm)

#print axioms gram_change_formula
#print axioms gram_change_chart

def visitOrderMass (J : ℕ) (P : ℝ) := visitGramPrice J P * (32^(8*(J+1)))^J

def incomingExponent (par : PhysicalFeedbackParameters n stage) :=
  primaryVisitExponent par - (primaryVisitExponent par+2*par.η)/8

theorem owner_gram_change_on_support (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    {P h : ℝ} (cp : 0 < P) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {W U : QuarticWeight n M} (early : WeightCarrierTable W) (late : WeightCarrierTable U)
    (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (S : Set M) (closed : IsClosed S) (owned : S ⊆ e.source)
    (old : tsupport (W.realField j) ⊆ S ∧ tsupport (W.imagField j) ⊆ S)
    (live : tsupport (U.realField l) ⊆ S ∧ tsupport (U.imagField l) ⊆ S)
    (O : Set X) (op : IsOpen O) (inside : e '' S ⊆ O) (guard : O ⊆ e.target)
    (first : ∀ x ∈ e '' S, registeredPackSize (bandVelocity W j e x) ≤ P*h^(-par.η) ∧
      registeredPackSize (bandVelocity U l e x - bandVelocity W j e x) ≤ P*h^(blockExponent stage/1024))
    (base : RegisteredClockJet (8*(J+1)) d O
      (fun x => fullIntegerVelocityOperators early e x (some j)) (P*h^(-par.η)))
    (last : RegisteredClockJet (8*(J+1)) d O
      (fun x => fullIntegerVelocityOperators late e x (some l)) (P*h^(-par.η))) :
    ForcingJet J d e.target (e '' S) (chartTensorField e (gramChange (W:=W) (U:=U) j l))
      (visitOrderMass J P * h^incomingExponent par) := by
  let T := gramChange (W:=W) (U:=U) j l
  let f := chartTensorField e T
  obtain ⟨regular,away⟩ := gram_change_chart j l sw su e he S closed old live
  have formula : f = bandGram U l e - bandGram W j e := gram_change_formula j l e
  let amount := visitGramPrice J P
  have pn : 0 < amount := by unfold amount visitGramPrice;positivity
  have low (x : X) (hx : x ∈ e '' S) : ‖f x‖ ≤ amount*h^primaryVisitExponent par := by
    obtain ⟨q,a⟩ := first x hx
    rw [formula]
    exact (bandGram_value j l e x par hp unit cp q a).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)) (Real.rpow_nonneg hp.le _))
  have high : ForcingJet (8*(J+1)) d O (e '' S) f (amount*h^(-(2*par.η))) := by
    let M := 8*(J+1)
    let cost := P*h^(-par.η)
    have compare : 2^M*cost*cost + 2^M*cost*cost ≤ amount*h^(-(2*par.η)) := by
      rw [show -(2*par.η) = -par.η + -par.η by ring,Real.rpow_add hp]
      change _ ≤ (3+2*(2:ℝ)^M)*P^2*_
      unfold cost
      have n0 : 0 ≤ (3:ℝ)*P^2*(h^(-par.η)*h^(-par.η)) := by positivity
      linarith only [n0]
    have jet := (ForcingJet.sub op Subset.rfl
      (bandGram_price late l e O op last) (bandGram_price early j e O op base)).increase compare
    rw [formula]
    exact ⟨jet.smooth,jet.budget.1,jet.budget.2.1,fun k hk x hx => jet.budget.2.2 k hk x (inside hx)⟩
  have close : IsClosed (e '' S) := (closed.isCompact.image_of_continuousOn
    (e.continuousOn.mono owned)).isClosed
  have off (x : X) (hx : x ∈ O) (miss : x ∉ e '' S) : f x = 0 :=
    (away x (guard hx) (fun hit => miss ⟨e.symm x,hit,e.right_inv (guard hx)⟩)).eq_of_nhds
  obtain ⟨_,value,bound⟩ := occupied_extension d op close inside f off
    (mul_nonneg pn.le (Real.rpow_nonneg hp.le _)) low high
  have gap : 0 ≤ primaryVisitExponent par + 2*par.η := by
    unfold primaryVisitExponent
    linarith only [blockExponent_pos stage]
  have paid := sampled_jet_interpolation J gap pn hp unit d (O.indicator f)
    (contDiffOn_univ.mp bound.smooth) value bound.budget.2
  refine ⟨regular,regular.of_le (by simp),paid.budget.2.1,?_⟩
  intro k hk x hx
  have eqLocal : f =ᶠ[𝓝 x] O.indicator f := by
    filter_upwards [op.mem_nhds (inside hx)] with y hy
    exact (indicator_of_mem hy f).symm
  change (d:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ _
  rw [(eqLocal.iteratedFDeriv ℝ k).eq_of_nhds]
  exact paid.budget.2.2 k hk x (mem_univ _)

#print axioms owner_gram_change_on_support

theorem owner_gram_change (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    {P h : ℝ} (cp : 0 < P) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {W U : QuarticWeight n M} (early : WeightCarrierTable W) (late : WeightCarrierTable U)
    (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (S : Set M) (closed : IsClosed S) (owned : S ⊆ e.source)
    (old : tsupport (W.realField j) ⊆ S ∧ tsupport (W.imagField j) ⊆ S)
    (live : tsupport (U.realField l) ⊆ S ∧ tsupport (U.imagField l) ⊆ S)
    (O : Set X) (op : IsOpen O) (inside : e '' S ⊆ O) (guard : O ⊆ e.target)
    (first : ∀ x ∈ e.target, registeredPackSize (bandVelocity W j e x) ≤ P*h^(-par.η) ∧
      registeredPackSize (bandVelocity U l e x - bandVelocity W j e x) ≤ P*h^(blockExponent stage/1024))
    (base : RegisteredClockJet (8*(J+1)) d O
      (fun x => fullIntegerVelocityOperators early e x (some j)) (P*h^(-par.η)))
    (last : RegisteredClockJet (8*(J+1)) d O
      (fun x => fullIntegerVelocityOperators late e x (some l)) (P*h^(-par.η))) :
    ForcingJet J d e.target (e '' S) (chartTensorField e (gramChange (W:=W) (U:=U) j l))
      (visitOrderMass J P * h^incomingExponent par) := by
  exact owner_gram_change_on_support par J cp hp unit d e he early late j l sw su S closed owned
    old live O op inside guard (fun x hx => first x (guard (inside hx))) base last

#print axioms owner_gram_change

variable [BoundarylessManifold 𝓘(ℝ,E n) M] {ℓ : ℕ}

/-- Receipts on just the original chart of one atom, before
reweighting by its cell and quadrature mass. -/
def VisitRows (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    (fee solution : Fin (ℓ+1) → ℝ) (initial P freq h : ℝ)
    (d : Pos) (e : OpenPartialHomeomorph M X) {W U : QuarticWeight n M}
    (j : Fin W.count) (l : Fin U.count) (S : Set M) : Prop :=
  ∃ (F H : ℕ → M → Y) (c : X) (ξ : StrongDual ℝ X) (O : Set X)
    (early : WeightCarrierTable W) (late : WeightCarrierTable U),
    ‖ξ‖ ≤ freq ∧ IsOpen O ∧ e '' S ⊆ O ∧ O ⊆ e.target ∧
    let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    let bill := fun i => solution i*h^(-par.η)*vals i.val
    let φ := fun _ : Unit => fun y => ξ (y-c)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    let ell : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
    (∀ i : Fin (ℓ+1),
      let price := P*(d:ℝ)^2*bill i
      ForcingJet 1 ell e.target e.target (F i.val ∘ (e.symm : X → M)) price ∧
      ForcingJet 1 ell e.target e.target (H i.val ∘ (e.symm : X → M)) price ∧
      ∃ re im : X → Y, ForcingJet (8*(J+1)+1) d O O re price ∧
        ForcingJet (8*(J+1)+1) d O O im price ∧
        ∀ x ∈ O,
          F i.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
          H i.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) ∧
    W.realField j = F 0 ∧ W.imagField j = H 0 ∧
    U.realField l = (∑ i ∈ Finset.range (ℓ+1), F i) ∧
    U.imagField l = (∑ i ∈ Finset.range (ℓ+1), H i) ∧
    EqOn (early.phase j) carrier O ∧ EqOn (late.phase l) carrier O

def unweightedVisitPrice (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    (fee solution : Fin (ℓ+1) → ℝ) (initial P freq : ℝ) :=
  let unit := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial
  let base := ∑ i : Fin (ℓ+1), solution i*unit i.val
  max 1 ((1+(2:ℝ)^(8*(J+1)+1)*(2*freq))*(P*base))

theorem priced_owner_column (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000)
    (J : ℕ) (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial P freq : ℝ) (start : 0 ≤ initial) (np : 0 ≤ P) (fq : 0 ≤ freq)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1) (d : Pos) (short : (d:ℝ) ≤ 1)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {W U : QuarticWeight n M} (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (S : Set M) (closed : IsClosed S) (owned : S ⊆ e.source)
    (old : tsupport (W.realField j) ⊆ S ∧ tsupport (W.imagField j) ⊆ S)
    (live : tsupport (U.realField l) ⊆ S ∧ tsupport (U.imagField l) ⊆ S)
    (rows : VisitRows (W:=W) (U:=U) par J fee solution initial P freq h d e j l S) :
    let K := unweightedVisitPrice par J fee solution initial P freq
    ForcingJet J d e.target (e '' S) (chartTensorField e (gramChange (W:=W) (U:=U) j l))
      (visitOrderMass J K * h^incomingExponent par) := by
  intro K
  obtain ⟨F,H,c,ξ,O,early,late,hf,op,inside,guard,rest⟩ := rows
  dsimp only at rest
  obtain ⟨reps,rw₀,iw₀,ru,iu,ph,pl⟩ := rest
  obtain ⟨direct,before,after⟩ := column_visit_prices par smallAngle (8*(J+1)) fee solution
    nf ns initial P freq start np fq h hp unit e he F H d short c ξ hf op guard reps
    early late j l rw₀ iw₀ ru iu ph pl
  let g := 7*(blockExponent stage/5120)
  let u := registeredFineValues fee 1 par.η g initial
  let Z := (1+(2:ℝ)^(8*(J+1)+1)*(2*freq))*(P*(∑ i, solution i*u i.val))
  have fit (t : ℝ) : Z*h^t ≤ K*h^t :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
  have kp : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  apply owner_gram_change par J kp hp unit d e he early late j l sw su S closed owned old live
    O op inside guard
  · exact fun x hx => ⟨(direct x hx).1.trans (fit _),(direct x hx).2.trans (fit _)⟩
  · exact ⟨before.1.increase (fit _),before.2.increase (fit _)⟩
  · exact ⟨after.1.increase (fit _),after.2.increase (fit _)⟩

#print axioms priced_owner_column

end PhysicalBand
end CriticalEmbedding.Feedback
