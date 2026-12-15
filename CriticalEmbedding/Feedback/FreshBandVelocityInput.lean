import CriticalEmbedding.Feedback.FreshBandTariffVelocity
import CriticalEmbedding.Feedback.FreshBandPlaced

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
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


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)



open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch08 CriticalEmbedding.NewBatch06

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ ord : ℕ}

/-- Use the one purchased PlacedReturn itself in the two velocity
windows. The original comparison probe and carrier-stripped probe
therefore use the identical mask, Hermite history and atomic root. -/
theorem broad_placed_velocity (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin (ℓ+1) → ℝ)
    (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial freq right : ℝ) (start : 0 ≤ initial)
    (site : Site₀) (i : idx) (layer : PhysicalBand n M) (pt : Fin layer.count)
    (g need : ℕ) (grade : ℕ → ℕ)
    (lo : ∀ p, g+1 ≤ grade p) (hi : ∀ p, grade p ≤ need)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X₀) (hc : c ∈ N.domain) (tensor : N.stress = j) (metric : N.metric c = met)
    {O : Set X₀} (op : IsOpen O) (dom : O ⊆ N.domain)
    {v Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice : ℝ}
    (geo : PhysicalSourceRowGeometry N.stress site.slope (site.G ∘ ((site.chart i).symm : X₀ → M))
      N.frame (fun _ : X₀ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
      O O v Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : g+1+1 ≤ ord) (fit : v ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N met ord N.domain τ B₁ invoice)
    (d : Pos₀) (narrow : (registeredPrimaryWidth d:ℝ) ≤ v)
    (small : (registeredPrimaryWidth d:ℝ) ≤ 1)
    (floor : site.amplitude^(blockExponent stage+2*par.β)≤(d:ℝ)^2)
    (mass : ℝ) (Z : Set X₀) (seen : Z⊆O) (target : O⊆(site.chart i).target)
    (mk : PolynomialMark (Fin 1) n (criticalDim n))
    (trace : BroadTrace n) (f f' : M → Y₀)
    (re : layer.primary.realPosition pt = Real.sqrt mass • f)
    (im : layer.primary.imagPosition pt = Real.sqrt mass • f')
    (letter : X₀→ℝ) (loc : EqOn letter (GaussianPrimary.phase mk.frequency c) O)
    (sample shape cap : ℝ≥0) (atom : Real.sqrt mass≤sample) (fq : freq≤cap) :
    let d₀ := registeredPrimaryWidth d
    let Cχ := (history_fine_masks n ℓ need).choose
    let P := registeredFineSlowLiftPrice j k (g+1) cG G₀ Cχ freq right B₁ invoice
    let h := site.amplitude
    let unit := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial
    let base := ∑ p, solution p*unit p.val
    2*|P*base|≤shape →
    ∀ actual : BroadTrace n,
      (∀ β A B a b, actual β A B a b →
        broadChargedTrace par h d mk freq right fee solution initial grade trace β A B a b) →
    PlacedReturn (site:=site) (i:=i) N ℓ (h^par.β) O c d mk actual f f' →
    BroadVelocityInput (site.chart i) Z (layer.primary.realPosition pt)
      (layer.primary.imagPosition pt) letter ((d:ℝ)^2) h (blockExponent stage)
      par.β par.η g sample shape cap := by
  intro d₀ Cχ P h unit base price actual prices placed
  obtain ⟨β,A,B,a,b,record,_,_,_,_,U,V,left,rightEq,pieces⟩ := placed
  obtain ⟨_,hf,rb,profiles⟩ := prices β A B a b record
  let ρ := h^par.β
  let χ := historyFineMask ℓ c d ρ
  have rp : 0 < ρ := Real.rpow_pos_of_pos site.positive _
  have ru : ρ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have masks := ((history_fine_masks n ℓ need).choose_spec.2 grade hi c d ρ rp ru).2.2.2.2.1
  let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
  let bill := fun p => solution p*h^(-par.η)*vals p.val
  let e := site.chart i
  let φ := fun _ : Unit => fun x => mk.frequency (x-c)
  let wav := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wav
  have piecesPaid (p : Fin (ℓ+1)) :
      let raw := P*(d₀:ℝ)^2*bill p
      ∃ R I : X₀ → Y₀,
        ForcingJet (g+1) d₀ O O R raw ∧ ForcingJet (g+1) d₀ O O I raw ∧
        ∀ x ∈ O,
          U () p.val (e.symm x) = (carrier x).re • R x + (-(carrier x).im) • I x ∧
          V () p.val (e.symm x) = (carrier x).im • R x + (carrier x).re • I x := by
    exact registered_fine_slow_fields (J:=g+1) (site:=site) (o:=i) (h₀:=h) (η:=par.η)
      (d₀:=d₀) (mesh:=d₀) (Bβ:=right) (Cχ:=Cχ) (freq:=freq) (ord:=ord)
      N j met c hc tensor metric geo op Subset.rfl Subset.rfl dom dom order le_rfl narrow
      small fit cg hg rows β mk.frequency rb hf A B a b χ grade solution
      (registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial)
      p (lo p.val) (masks p.val O) (profiles p) (U () p.val) (V () p.val)
      (pieces () p).2.2.2.2
  obtain ⟨_,R,I,realPaid,imagPaid,rotate⟩ :=
    registered_fine_slow_sum (J:=g+1) e (U ()) (V ()) d₀ carrier bill P op piecesPaid
  obtain ⟨_,_,total⟩ := registered_fine_values_sharp par fee solution nf ns h initial
    site.positive site.small start
  have pay (F:X₀→Y₀) (jet:ForcingJet (g+1) d₀ O O F ((d₀:ℝ)^2*(P*∑p,bill p))) :
      ForcingJet (g+1) d₀ O Z F ((d₀:ℝ)^2*(|P*base| * h^(-par.η))) := by
    have charge : P*∑p,bill p ≤ |P*base| * h^(-par.η) := by
      have np:0≤P:=abs_nonneg _
      apply (mul_le_mul_of_nonneg_left total np).trans
      change P*(base*h^(-par.η))≤_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg site.positive.le _)
    have lowered : ForcingJet (g+1) d₀ O Z F
        ((max 1 ((d₀:ℝ)/(d₀:ℝ)))^(g+1)*((d₀:ℝ)^2*(P*∑p,bill p))) :=
      jet.change_width (le_refl _) Subset.rfl seen
    rw [div_self d₀.property.ne',max_self,one_pow,one_mul] at lowered
    exact lowered.increase (mul_le_mul_of_nonneg_left charge (sq_nonneg _))
  have narrowD : (d:ℝ) ≤ (d₀:ℝ) := by
    have same : (d₀:ℝ)^2 = 2*(d:ℝ)^2 := registeredPrimaryWidth_sq d
    nlinarith only [same,d₀.property,sq_nonneg (d:ℝ)]
  refine ⟨d,O,c,mk.frequency,R,I,Real.sqrt mass,|P*base|,narrowD.trans small,
    floor,rfl,op,seen,target,loc,?_,abs_nonneg _,price,hf.trans fq,?_,pay R realPaid,pay I imagPaid⟩
  · rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  intro x hx
  obtain ⟨u,v⟩ := rotate x hx
  rw [re,im,left,rightEq]
  simp only [one_smul,Fintype.sum_unique,Pi.smul_apply]
  exact ⟨congrArg (fun y => Real.sqrt mass • y) u,congrArg (fun y => Real.sqrt mass • y) v⟩

#print axioms broad_placed_velocity
end CriticalEmbedding.Feedback.PhysicalBand
end
