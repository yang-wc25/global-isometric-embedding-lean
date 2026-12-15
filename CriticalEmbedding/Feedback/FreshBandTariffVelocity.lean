import CriticalEmbedding.Feedback.FreshBandWindow

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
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
open CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "IM₀" => 𝓘(ℝ,X₀)
local notation "Pos₀" => {t:ℝ//0<t}



/-- Cost of the sharp counted cover, including *only* its true overlap
loss 2nβ. An already chosen book charging 2n(β+η) thus retains a strict
exponent even when the highest velocity grade is used. -/
def broadVelocityCount (par:PhysicalFeedbackParameters n stage) (rate:ℝ≥0) : ForcingSeedRate :=
  ⟨rate,⟨2*(n:ℝ)*par.β/(par.β+par.η),
    by have pb := par.beta_pos;have pe := par.eta_pos; positivity⟩⟩

theorem broad_velocity_count (par:PhysicalFeedbackParameters n stage) (rate:ℝ≥0) :
    (((broadVelocityCount par rate).loss:ℝ)*(par.β+par.η))=2*(n:ℝ)*par.β := by
  change 2*(n:ℝ)*par.β/(par.β+par.η)*(par.β+par.η)=_
  rw [div_mul_cancel₀ _ (add_pos par.beta_pos par.eta_pos).ne']

private theorem broad_meter_cap (A C u v gap:ℝ)
    (na:0≤A) (cp:0<C) (pg:0<gap) (sharp:u+gap≤v) :
    ∃ cap>(0:ℝ),∀h,0<h→h≤1→h≤cap→A*h^(-u)≤C*h^(-v) := by
  have pos:0<C/(A+1):=by positivity
  refine ⟨(C/(A+1))^gap⁻¹,Real.rpow_pos_of_pos pos _,?_⟩
  intro h hp unit small
  have ratio:=Real.rpow_le_rpow hp.le small pg.le
  rw [←Real.rpow_mul pos.le,inv_mul_cancel₀ pg.ne',Real.rpow_one] at ratio
  have buy:A*h^gap≤C:=by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hp.le _) : A*h^gap≤(A+1)*h^gap).trans
      ((le_div_iff₀' (by positivity : 0<A+1)).mp ratio)
  have transfer:=Real.rpow_le_rpow_of_exponent_ge hp unit (show gap+ -v≤-u by linarith only [sharp])
  refine (mul_le_mul_of_nonneg_left transfer na).trans ?_
  rw [Real.rpow_add hp,←mul_assoc]
  exact mul_le_mul_of_nonneg_right buy (Real.rpow_nonneg hp.le _)

/-- The original cover can be paid on the pre-existing overlap line.
Its phase labels, source, support sets and primary are definitionally
unchanged; no new choice of a physical site is being made. -/
theorem broad_cover_release (par:PhysicalFeedbackParameters n stage) (pn:0<n)
    (rate:ℝ≥0) (book:ForcingSeedRate)
    (paid:0<(book.coefficient:ℝ)) (reserved:2*(n:ℝ)≤(book.loss:ℝ)) :
    ∃ cap>(0:ℝ),∀ (L:Site₀),L.amplitude≤cap →
      ∀ (U:Weight₀) (cover:MixedPrimaryCover L U),
        cover.countRate≤rate → (cover.loss:ℝ)≤2*(n:ℝ)*par.β →
        ∃ live:MixedPrimaryCover L U, live.source=cover.source ∧ live.body=cover.body ∧
          live.primary=cover.primary ∧ live.countRate=book.coefficient ∧
          (live.loss:ℝ)=(book.loss:ℝ)*(par.β+par.η) := by
  let τ:=par.β+par.η
  let gap:=2*(n:ℝ)*par.η
  have pt:0<τ:=add_pos par.beta_pos par.eta_pos
  have pg:0<gap:=mul_pos (by positivity) par.eta_pos
  have sharp:2*(n:ℝ)*par.β+gap≤(book.loss:ℝ)*τ:=by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right reserved pt.le)
    dsimp only [τ,gap];ring
  obtain ⟨cap,pos,pay⟩:=broad_meter_cap _ _ _ _ _ rate.property paid pg sharp
  refine ⟨cap,pos,?_⟩
  intro L small U cover high low
  let loss:ℝ≥0:=⟨(book.loss:ℝ)*τ,mul_nonneg book.loss.property pt.le⟩
  refine ⟨{ cover with countRate:=book.coefficient,loss:=loss,count:=?_ },rfl,rfl,rfl,rfl,rfl⟩
  intro b z hz
  refine (cover.count b z hz).trans (le_trans ?_ (pay _ L.positive L.small small))
  exact mul_le_mul (show (cover.countRate:ℝ)≤rate by exact_mod_cast high)
    (Real.rpow_le_rpow_of_exponent_ge L.positive L.small (neg_le_neg low))
    (Real.rpow_nonneg L.positive.le _) rate.property

/-- A uniform cap for the original tariff. The ample coefficient need
not dominate the retained profile constants: any *strictly positive*
preselected price suffices, since the physical cover costs 2nβ, not
2n(β+η). No cap in this lemma is selected at an installation. -/
theorem broad_velocity_release (par:PhysicalFeedbackParameters n stage) (pn:0<n)
    (rate sample shape freq chart:ℝ≥0) (order:ℕ) (book:ForcingSeedRate)
    (paid:0<(book.coefficient:ℝ)) (reserved:2*(n:ℝ)+order≤(book.loss:ℝ)) :
    let raw:=sampledPrimarySeedRate (broadVelocityCount par rate) sample shape freq chart order
    ∃ cap>(0:ℝ),∀ h,0<h→h≤1→h≤cap→∀ δ:ℝ,
      raw.value h δ (par.β+par.η) 0 ≤ book.value h δ (par.β+par.η) 0 := by
  intro raw
  let τ:=par.β+par.η
  let gap:=2*(n:ℝ)*par.η
  have pg:0<gap:=mul_pos (by positivity) par.eta_pos
  have pt:0<τ:=add_pos par.beta_pos par.eta_pos
  have sharp:(raw.loss:ℝ)*τ + gap ≤ (book.loss:ℝ)*τ:=by
    have sub: (raw.loss:ℝ)=((broadVelocityCount par rate).loss:ℝ)+(order:ℝ):=by
      change (((broadVelocityCount par rate).loss + (order:ℝ≥0):ℝ≥0):ℝ)=_
      rw [NNReal.coe_add,NNReal.coe_natCast]
    rw [sub,add_mul]
    have cp:((broadVelocityCount par rate).loss:ℝ)*τ=2*(n:ℝ)*par.β := broad_velocity_count _ _
    rw [cp]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right reserved pt.le)
    dsimp only [τ,gap];ring
  obtain ⟨cap,cp,pay⟩:=broad_meter_cap _ _ _ _ _ raw.coefficient.property paid pg sharp
  refine ⟨cap,cp,?_⟩
  intro h hp unit small δ
  simpa only [ForcingSeedRate.value,Nat.cast_zero,neg_zero,mul_zero,zero_div,Real.rpow_zero,
    mul_one,neg_mul,τ] using pay h hp unit small

variable (site:Site₀) (φ:Key₀→M→ℝ) (tune:Key₀→ℝ)
local notation "L₀" => site.withMaterialPhases φ tune

theorem broad_velocity_to_book (par:PhysicalFeedbackParameters n stage) (pn:0<n)
    (rate sample shape freq chart:ℝ≥0) (order:ℕ) (book:ForcingSeedRate)
    (paid:0<(book.coefficient:ℝ)) (reserved:2*(n:ℝ)+order≤(book.loss:ℝ)) :
    let raw:=sampledPrimarySeedRate (broadVelocityCount par rate) sample shape freq chart order
    ∃ cap>(0:ℝ),∀ (L:Site₀),L.amplitude≤cap→
      ∀ (U:Weight₀) b N v z,
        L.observedVelocityWindow U b N v raw (par.β+par.η) 0 z →
        L.observedVelocityWindow U b N v book (par.β+par.η) 0 z := by
  intro raw
  obtain ⟨cap,pos,pay⟩:=broad_velocity_release par pn rate sample shape freq chart order book paid reserved
  refine ⟨cap,pos,?_⟩
  intro L small U b N v z avail
  obtain ⟨O,prices,op,here,target,table,fees⟩:=avail
  exact ⟨O,prices,op,here,target,table,fees.1,
    fees.2.trans (pay _ L.positive L.small small _)⟩

#print axioms broad_cover_release
#print axioms broad_velocity_count
#print axioms broad_velocity_release
#print axioms broad_velocity_to_book
end CriticalEmbedding.Feedback.PhysicalBand
end
