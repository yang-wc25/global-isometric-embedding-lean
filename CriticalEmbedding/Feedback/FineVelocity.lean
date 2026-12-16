import CriticalEmbedding.Feedback.FineValues
import CriticalEmbedding.Feedback.SlowRepresentatives

/-! An arbitrary number of visits, summed at their own width. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)

/-- Reuse the actual two envelopes, on the same open set, with one
common price for all orders. The constant multiplying the single
spectral loss is independent of the amplitude and the carrier sample. -/
theorem registered_fine_slow_velocity_sharp
    {J ℓ k : ℕ} (par : PhysicalFeedbackParameters n k)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial : ℝ) (start : 0 ≤ initial) (P freq : ℝ) (np : 0 ≤ P) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ p : Fin (ℓ+1), solution p*unit p.val
    let K := (1+(2:ℝ)^J*(2*freq))*(P*base)
    ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
      ∀ (U V : ℕ → M → Y) (d₀ : Pos), (d₀:ℝ) ≤ 1 →
      ∀ (c : X) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ freq →
      ∀ {O : Set X}, IsOpen O → O ⊆ e.target →
      let vals := registeredFineValues fee h par.η gain initial
      let φ := fun _ : Unit => fun x => ξ (x-c)
      let wave := fun _ : Unit => (d₀:ℝ)^2
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
      (∀ i : Fin (ℓ+1),
        let price := P*(d₀:ℝ)^2*(solution i*h^(-par.η)*vals i.val)
        ∃ re im : X → Y, ForcingJet J d₀ O O re price ∧ ForcingJet J d₀ O O im price ∧
          ∀ x ∈ O,
            U i.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
            V i.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) →
      let price := K*h^(-par.η)
      0 ≤ K ∧ 0 ≤ price ∧
        ∀ {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count),
          W.realField i = (∑ p ∈ Finset.range (ℓ+1), U p) →
          W.imagField i = (∑ p ∈ Finset.range (ℓ+1), V p) →
          ∀ {B : Set X}, IsOpen B → B ⊆ O → EqOn (tab.phase i) carrier B →
          ∀ l : ℕ, l+1 ≤ J →
            ForcingJet l d₀ B B (fun x => (fullIntegerVelocityOperators tab e x (some i)).1) price ∧
            ForcingJet l d₀ B B (fun x => (fullIntegerVelocityOperators tab e x (some i)).2) price := by
  intro gain unit base K h hp small e chart U V d₀ short c ξ hf O op target vals φ wave carrier jets price
  let A := 1+(2:ℝ)^J*(2*freq)
  have ng := (norm_nonneg ξ).trans hf
  have na : 0 ≤ A := by unfold A; positivity
  let bill := fun i => solution i*h^(-par.η)*vals i.val
  let speed := P*∑ i, bill i
  obtain ⟨nn,re,im,left,right,rotate⟩ :=
    registered_fine_slow_sum (J:=J) e U V d₀ carrier bill P op jets
  obtain ⟨_,nb,total⟩ := registered_fine_values_sharp par fee solution nf ns h initial hp small start
  have nk : 0 ≤ K := mul_nonneg na (mul_nonneg np nb)
  have pay : A*speed ≤ price := by
    change A*(P*∑ i, bill i) ≤ A*(P*base)*h^(-par.η)
    rw [mul_assoc A,mul_assoc P]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total np) na
  refine ⟨nk,mul_nonneg nk (Real.rpow_nonneg hp.le _),?_⟩
  intro W tab i r s B opened sub phase l order
  have lower {f : X → Y} (jet : ForcingJet J d₀ O O f ((d₀:ℝ)^2*speed)) :
      ForcingJet (l+1) d₀ B B f ((d₀:ℝ)^2*speed) :=
    ⟨jet.smooth.mono sub,(jet.smooth.mono sub).of_le (by simp),jet.budget.2.1,
      fun j hj x hx => jet.budget.2.2 j (hj.trans order) x (sub hx)⟩
  have row := registered_fine_slow_table tab e chart i c d₀ ξ hf nn short opened (sub.trans target)
    re im (lower left) (lower right) phase (by rw [r,s]; exact fun x hx => rotate x (sub hx))
  have enough : (1+(2:ℝ)^l*(2*freq))*speed ≤ A*speed :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        ((Nat.le_succ _).trans order)) (by positivity))) nn
  exact ⟨row.1.increase (enough.trans pay),row.2.increase (enough.trans pay)⟩


/-- A plus-one scheduled carrier and the doubled visit have the same
phase at the original clock. Keep the scalar calculation independent of
the returned arrays and their prices. -/
private theorem weighted_return_carrier_eqOn
    {κ:Type*} [DecidableEq κ] (key:κ)
    (φ:κ→X→ℝ) (wave:κ→ℝ) (d b:Pos) (clock:(b:ℝ)^2=2*(d:ℝ)^2)
    (c:X) (ξ:StrongDual ℝ X) {O:Set X}
    (letter:EqOn (φ key) (fun y↦ξ (y-c)) O) (waveEq:wave key=(d:ℝ)^2) :
    EqOn (materialIntegerPhase (Finsupp.single key (1:ℤ)) φ wave)
      (materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ y↦ξ (y-c)) (fun _↦(b:ℝ)^2)) O := by
  intro y hy
  have nz:(d:ℝ)^2≠0:=(sq_pos_of_pos d.property).ne'
  have scale:ξ (y-c)/(d:ℝ)^2=2*ξ (y-c)/(b:ℝ)^2:=by
    rw [clock]
    field_simp [nz] <;> ring
  have carried:=congrArg (fun r:ℝ↦Complex.exp (Complex.I*(r:ℂ))) scale
  have left:=congrFun (integer_carrier_product_eq_exp (Finsupp.single key (1:ℤ)) φ wave) y
  have right:=congrFun (integer_carrier_product_eq_exp (Finsupp.single () (2:ℤ))
    (fun _ y↦ξ (y-c)) (fun _↦(b:ℝ)^2)) y
  exact left.trans (Eq.trans (by simpa [letter hy,waveEq] using carried) right.symm)

/-- Both demodulated velocity rows of the field actually returned by the
visits, carrying their original mass multiplier. The plus-one clock of the
returned weight agrees with the doubled visit clock at the original band. -/
theorem registered_weighted_return_velocity
    {J ℓ k : ℕ} (par : PhysicalFeedbackParameters n k)
    (fee solution : Fin (ℓ+1)→ℝ) (nf : ∀p,0≤fee p) (ns : ∀p,0≤solution p)
    (initial : ℝ) (start : 0 ≤ initial) (P freq : ℝ) (np : 0 ≤ P)
    (h : ℝ) (hp : 0<h) (unit : h≤1)
    (e : OpenPartialHomeomorph M X) (chart : e ∈ maximalAtlas IM ∞ M)
    (F H : ℕ→M→Y) (d b : Pos) (short : (b:ℝ)≤1)
    (clock : (b:ℝ)^2=2*(d:ℝ)^2)
    (c : X) (ξ : StrongDual ℝ X) (hf : ‖ξ‖≤freq)
    {O : Set X} (op : IsOpen O) (target : O⊆e.target)
    (mag : ℝ) (magNN : 0≤mag)
    {W : QuarticWeight n M} (a : Fin W.count)
    (φ : (ℕ⊕ℕ)→X→ℝ) (wave : (ℕ⊕ℕ)→ℝ) (label : Fin W.count→(ℕ⊕ℕ)→₀ℤ)
    (key : ℕ⊕ℕ) (named : label a=Finsupp.single key 1)
    (letter : EqOn (φ key) (fun x=>ξ (x-c)) O)
    (waveEq : wave key=(d:ℝ)^2)
    (real : W.realField a=∑ p∈Finset.range (ℓ+1),mag • F p)
    (imag : W.imagField a=∑ p∈Finset.range (ℓ+1),mag • H p) :
    let vals:=registeredFineValues fee h par.η (7*(blockExponent k/5120)) initial
    let carrier:=materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit=>fun y=>ξ (y-c)) (fun _=>(b:ℝ)^2)
    (∀ i:Fin (ℓ+1),
      let price:=P*(b:ℝ)^2*(solution i*h^(-par.η)*vals i.val)
      ∃ re im : X→Y, ForcingJet J b O O re price ∧ ForcingJet J b O O im price ∧
        ∀ x∈O,F i.val (e.symm x)=(carrier x).re • re x+(-(carrier x).im) • im x ∧
          H i.val (e.symm x)=(carrier x).im • re x+(carrier x).re • im x) →
    let base:=∑ p:Fin (ℓ+1),solution p*(registeredFineValues fee 1 par.η (7*(blockExponent k/5120)) initial) p.val
    let K:=(1+(2:ℝ)^J*(2*freq))*(P*base)
    let T:=WeightCarrierTable.integer W label φ wave
    0≤K ∧ ∀ N : ℕ,N+1≤J →
      ForcingJet N b O O (fun x=>(fullIntegerVelocityOperators T e x (some a)).1) (mag*K*h^(-par.η)) ∧
      ForcingJet N b O O (fun x=>(fullIntegerVelocityOperators T e x (some a)).2) (mag*K*h^(-par.η)) := by
  intro vals carrier jets base K T
  let U := fun p:ℕ=>mag • F p
  let V := fun p:ℕ=>mag • H p
  have rows (i:Fin (ℓ+1)) :
      let price:=(mag*P)*(b:ℝ)^2*(solution i*h^(-par.η)*vals i.val)
      ∃ re im:X→Y,ForcingJet J b O O re price ∧ ForcingJet J b O O im price ∧
        ∀ x∈O,U i.val (e.symm x)=(carrier x).re • re x+(-(carrier x).im) • im x ∧
          V i.val (e.symm x)=(carrier x).im • re x+(carrier x).re • im x := by
    obtain ⟨re,im,hre,him,read⟩:=jets i
    have rePaid:=ForcingJet.scale op Subset.rfl mag hre
    have imPaid:=ForcingJet.scale op Subset.rfl mag him
    have eq : (mag*P)*(b:ℝ)^2*(solution i*h^(-par.η)*vals i.val) =
        |mag| * (P * (b:ℝ)^2 * (solution i * h^(-par.η) * vals i.val)) := by
      rw [abs_of_nonneg magNN]
      ring
    refine ⟨mag • re,mag • im,?_,?_,?_⟩
    · rw [eq]
      exact rePaid
    · rw [eq]
      exact imPaid
    · intro x hx
      obtain ⟨rf,ifield⟩:=read x hx
      dsimp only [U,V,Pi.smul_apply]
      rw [rf,ifield]
      simp only [smul_add,smul_smul,mul_comm, and_self]
  have carrierEq : EqOn (T.phase a) carrier O := by
    change EqOn (materialIntegerPhase (label a) φ wave) carrier O
    rw [named]
    exact weighted_return_carrier_eqOn key φ wave d b clock c ξ letter waveEq
  have bought:=registered_fine_slow_velocity_sharp (J:=J) par fee solution nf ns initial start
    (mag*P) freq (mul_nonneg magNN np) h hp unit e chart U V b short c ξ hf op target rows
  have original:=registered_fine_values_sharp par fee solution nf ns h initial hp unit start
  have freqNN : 0≤freq := (norm_nonneg _).trans hf
  have kNN:0≤K:=mul_nonneg (by positivity) (mul_nonneg np original.2.1)
  refine ⟨kNN,?_⟩
  intro N valid
  have observed:=bought.2.2 T a real imag op Subset.rfl carrierEq N valid
  have scaleEq :
      (1+(2:ℝ)^J*(2*freq))*((mag*P)*base)*h^(-par.η)=mag*K*h^(-par.η) := by
    dsimp only [K]
    ring
  have cost : ∀ {f:X→Y},
      ForcingJet N b O O f ((1+(2:ℝ)^J*(2*freq))*((mag*P)*base)*h^(-par.η)) →
      ForcingJet N b O O f (mag*K*h^(-par.η)) := by
    intro f paid
    exact paid.increase scaleEq.le
  exact ⟨cost observed.1,cost observed.2⟩

#print axioms registered_weighted_return_velocity

#print axioms registered_fine_slow_velocity_sharp

/-- The actual weighted high tape is read on the owner phase window
of the same scheduled slot. The total-field scale is contractive; the
only mass charged is the atom already in the occupied native ledger. -/
theorem registered_scheduled_clock_velocity
    {J ℓ stage:ℕ} (par:PhysicalFeedbackParameters n stage) (N:ℕ) (order:N≤J)
    (fee solution:Fin (ℓ+1)→ℝ) (feeNN:∀ p,0≤fee p) (solNN:∀ p,0≤solution p)
    (initial:ℝ) (init:0 ≤ initial) (lift freq:ℝ) (liftNN:0≤lift)
    (h:ℝ) (hp:0<h) (h1:h≤1) (occupancy:ℝ) (occNN:0≤occupancy)
    (mag:ℝ) (magNN:0≤mag) (massPaid:mag^2≤occupancy*h^(-((n:ℝ)*par.β)))
    (e:OpenPartialHomeomorph M X) (maximal:e∈maximalAtlas IM ∞ M)
    (F H:ℕ→M→Y) (d b:Pos) (short:(b:ℝ)≤1) (clock:(b:ℝ)^2=2*(d:ℝ)^2)
    (c:X) (ξ:StrongDual ℝ X) (bounded:‖ξ‖≤freq)
    {O B:Set X} (op:IsOpen B) (within:B⊆O) (target:B⊆e.target)
    {old U:QuarticWeight n M} (k:Fin old.count) (a:Fin U.count)
    (ρ:ℝ) (ρNN:0≤ρ) (ρOne:ρ≤1)
    (oldReal:old.realField k=∑ p∈Finset.range (ℓ+1),mag • F p)
    (oldImag:old.imagField k=∑ p∈Finset.range (ℓ+1),mag • H p)
    (realRead:U.realField a=ρ • old.realField k) (imagRead:U.imagField a=ρ • old.imagField k)
    (φ:(ℕ⊕ℕ)→X→ℝ) (wave:(ℕ⊕ℕ)→ℝ) (label:Fin U.count→(ℕ⊕ℕ)→₀ℤ)
    (key:ℕ⊕ℕ) (named:label a=Finsupp.single key 1)
    (letter:EqOn (φ key) (fun x=>ξ (x-c)) B) (waveEq:wave key=(d:ℝ)^2) :
    let vals:=registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    let carrier:=materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit=>fun y=>ξ (y-c)) (fun _=>(b:ℝ)^2)
    (∀ p:Fin (ℓ+1),
      let price:=lift*(b:ℝ)^2*(solution p*h^(-par.η)*vals p.val)
      ∃ f g:X→Y,ForcingJet (J+1) b O O f price ∧ ForcingJet (J+1) b O O g price ∧
        ∀ x∈O,F p.val (e.symm x)=(carrier x).re • f x+(-(carrier x).im) • g x ∧
          H p.val (e.symm x)=(carrier x).im • f x+(carrier x).re • g x) →
    let base:=∑ p:Fin (ℓ+1),solution p*(registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial) p.val
    let K:=(1+(2:ℝ)^(J+1)*(2*freq))*(lift*base)
    let price:=Real.sqrt occupancy*K*h^(-((n:ℝ)*par.β+par.η))
    let T:=WeightCarrierTable.integer U label φ wave
    ForcingJet N b B B (fun x=>(fullIntegerVelocityOperators T e x (some a)).1) price ∧
    ForcingJet N b B B (fun x=>(fullIntegerVelocityOperators T e x (some a)).2) price := by
  intro vals carrier tape base K price T
  let retained:=ρ*mag
  have retainedNN:0≤retained:=mul_nonneg ρNN magNN
  have hr : U.realField a=∑ p∈Finset.range (ℓ+1),retained • F p:=by
    rw [realRead,oldReal,Finset.smul_sum]
    simp only [retained,smul_smul]
  have hi : U.imagField a=∑ p∈Finset.range (ℓ+1),retained • H p:=by
    rw [imagRead,oldImag,Finset.smul_sum]
    simp only [retained,smul_smul]
  have lower {g:X→Y} {fee:ℝ} (ticket:ForcingJet (J+1) b O O g fee) :
      ForcingJet (J+1) b B B g fee :=
    ⟨ticket.smooth.mono within,ticket.budget.1.mono within,ticket.budget.2.1,
      fun j hj x hx↦ticket.budget.2.2 j hj x (within hx)⟩
  have proper := registered_weighted_return_velocity (J:=J+1) par fee solution feeNN solNN initial init lift freq liftNN
    h hp h1 e maximal F H d b short clock c ξ bounded op target retained retainedNN a φ wave label key named letter waveEq
    hr hi (fun j↦by
      obtain ⟨f,g,payF,payG,read⟩:=tape j
      exact ⟨f,g,lower payF,lower payG,fun x hx↦read x (within hx)⟩)
  let βloss:=(n:ℝ)*par.β
  have expNN:0≤βloss:=mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le
  have one:1≤h^(-βloss):=by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hp h1 (neg_nonpos.mpr expNN)
  have βsqrt:mag≤Real.sqrt occupancy*h^(-βloss):=by
    apply (sq_le_sq₀ magNN (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt occNN]
    exact massPaid.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [one,sq_nonneg (h^(-βloss)-1)] : h^(-βloss)≤(h^(-βloss))^2) occNN)
  have retainedPaid:retained≤Real.sqrt occupancy*h^(-βloss):=
    (mul_le_of_le_one_left magNN ρOne).trans βsqrt
  have coeff:retained*K*h^(-par.η)≤price:=by
    calc
      _≤(Real.sqrt occupancy*h^(-βloss))*K*h^(-par.η):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right retainedPaid proper.1) (Real.rpow_nonneg hp.le _)
      _=price:=by
        dsimp only [price]
        rw [show -((n:ℝ)*par.β+par.η)=(-βloss)+(-par.η) by dsimp only [βloss]; ring,
          Real.rpow_add hp]
        ring
  obtain ⟨re,im⟩:=proper.2 N (Nat.succ_le_succ order)
  exact ⟨re.increase coeff,im.increase coeff⟩

#print axioms registered_scheduled_clock_velocity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
