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

private theorem signed_native_width_decay (d : Pos₀) (x : X₀) (p : ℕ) :
    let d₀ := registeredPrimaryWidth d
    (1+‖(d:ℝ)⁻¹ • x‖)^p ≤ (2:ℝ)^p*(1+‖(d₀:ℝ)⁻¹ • x‖)^p := by
  intro d₀
  have cmp : (d₀:ℝ) ≤ 2*(d:ℝ) := by
    have same : (d₀:ℝ)^2 = 2*(d:ℝ)^2 := registeredPrimaryWidth_sq d
    nlinarith only [same,d₀.property,d.property,sq_nonneg (d:ℝ)]
  have ip : (d:ℝ)⁻¹ ≤ 2*(d₀:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ d.property d₀.property,one_mul]
    exact cmp
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d.property),
    abs_of_pos (inv_pos.mpr d₀.property)]
  linarith only [mul_le_mul_of_nonneg_right ip (norm_nonneg x)]

/-- The chosen positions are independent of the observation point.  We add
the singleton charges only after fixing the whole unmodulated family. -/
theorem signed_native_weighted_sum
    (e : OpenPartialHomeomorph M X₀) (U V : ℕ → M → Y₀)
    (J p : ℕ) (c : X₀) (d : Pos₀) (carrier : X₀→ℂ)
    (O : Set X₀) (op : IsOpen O)
    (bill : Fin (ℓ+1) → ℝ) (P D cap : ℝ) (nd : 0 ≤ D)
    (nn : 0 ≤ cap) (charge : P*∑i,bill i ≤ cap) :
    let d₀ := registeredPrimaryWidth d
    (∀ i : Fin (ℓ+1), ∃ re im : X₀ → Y₀,
      (∀ x∈O, let fee := D*(P*(d₀:ℝ)^2*bill i)/(1+‖(d₀:ℝ)⁻¹ • (x-c)‖)^p;
              ForcingJet J d₀ O {x} re fee ∧ ForcingJet J d₀ O {x} im fee) ∧
      ∀ x∈O,U i.val (e.symm x)=(carrier x).re • re x+(-(carrier x).im) • im x ∧
            V i.val (e.symm x)=(carrier x).im • re x+(carrier x).re • im x) →
    ∃ re im : X₀ → Y₀,
      (∀ x∈O, ∃ C : ℝ, 0 ≤ C ∧
        (1+‖(d:ℝ)⁻¹ • (x-c)‖)^p*C ≤ (2:ℝ)^p*D*cap ∧
        ForcingJet J d₀ O {x} re ((d₀:ℝ)^2*C) ∧ ForcingJet J d₀ O {x} im ((d₀:ℝ)^2*C)) ∧
      ∀ x∈O, (∑ i∈Finset.range (ℓ+1), U i) (e.symm x) =
        (carrier x).re • re x+(-(carrier x).im) • im x ∧
        (∑ i∈Finset.range (ℓ+1), V i) (e.symm x) =
        (carrier x).im • re x+(carrier x).re • im x := by
  intro d₀ all
  choose re im paid using all
  refine ⟨∑i,re i,∑i,im i,?_,?_⟩
  · intro x hx
    let w := (1+‖(d₀:ℝ)⁻¹ • (x-c)‖)^p
    let fee := fun i => D*(P*(d₀:ℝ)^2*bill i)/w
    have wp : 0 < w := by unfold w; positivity
    have cn : 0 ≤ D*cap/w := by positivity
    have sub : ({x}:Set X₀) ⊆ O := Set.singleton_subset_iff.2 hx
    have bound : ∑i,fee i ≤ (d₀:ℝ)^2*(D*cap/w) := by
      calc
        _ = (d₀:ℝ)^2*(D*(P*∑i,bill i)/w) := by
          simp only [fee,← Finset.sum_div,← Finset.mul_sum];ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left charge nd) wp.le) (sq_nonneg _)
    have both (f : Fin (ℓ+1) → X₀ → Y₀) (jets : ∀ i, ForcingJet J d₀ O {x} (f i) (fee i)) :
        ForcingJet J d₀ O {x} (∑i,f i) ((d₀:ℝ)^2*(D*cap/w)) := by
      apply ForcingJet.congr op sub
        ((ForcingJet.sum op sub Finset.univ f fee (fun i _ => jets i)).increase bound)
      intro y _
      simp only [Finset.sum_apply] <;> rfl
    refine ⟨D*cap/w,cn,?_,both re (fun i => ((paid i).1 x hx).1),
      both im (fun i => ((paid i).1 x hx).2)⟩
    apply (mul_le_mul_of_nonneg_right (signed_native_width_decay d (x-c) p) cn).trans
    change (2:ℝ)^p*w*(D*cap/w) ≤ _
    exact le_of_eq (by field_simp <;> ring)
  intro x hx
  have eq (f : ℕ → M → Y₀) (u v : ℝ)
      (given : ∀ i : Fin (ℓ+1), f i.val (e.symm x) = u • re i x + v • im i x) :
      (∑ i ∈ Finset.range (ℓ+1), f i) (e.symm x) =
        u • (∑ i, re i) x + v • (∑ i, im i) x := by
    simp only [Finset.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
    let term := fun i => f i (e.symm x)
    have toRange : (∑ i : Fin (ℓ+1), term i.val) = ∑ i ∈ Finset.range (ℓ+1), term i := by
      rw [Fin.sum_univ_eq_sum_range]
    exact toRange.symm.trans (Finset.sum_congr rfl fun i _ => given i)
  exact ⟨eq U _ _ (fun i => ((paid i).2 x hx).1),
    eq V _ _ (fun i => ((paid i).2 x hx).2)⟩

/-- Read the original phase in the very same slot, keeping the full
Schwartz moment at the physical width before the self-pair contraction. -/
theorem signed_native_weighted_velocity (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin (ℓ+1) → ℝ)
    (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial freq right : ℝ) (start : 0 ≤ initial)
    (site : Site₀) (i : idx) {W:QuarticWeight n M} (a₀ : Fin W.count)
    (g p need : ℕ) (grade : ℕ → ℕ)
    (lo : ∀ l, g+1+p ≤ grade l) (hi : ∀ l, grade l ≤ need)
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
    (key : Key₀) (tab : WeightCarrierTable W) (phase : Key₀→X₀→ℝ) (wave : Key₀→ℝ)
    (same : tab.phase a₀ = materialIntegerPhase (Finsupp.single key 1) phase wave)
    (seen : O ⊆ (site.chart i).target) (he : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X₀) ∞ M)
    (hs : ContMDiff 𝓘(ℝ,X₀) 𝓘(ℝ,Y₀) ∞ (W.imagField a₀)) (clock : wave key = (d:ℝ)^2)
    (mk : PolynomialMark (Fin 1) n (criticalDim n))
    (trace : BroadTrace n) (f f' : M → Y₀) (scale₀ : ℝ)
    (re : W.realField a₀ = scale₀ • f) (im : W.imagField a₀ = scale₀ • f')
    (letter : EqOn (phase key) (GaussianPrimary.phase mk.frequency c) O) :
    let d₀ := registeredPrimaryWidth d
    let Cχ := (history_fine_masks n ℓ need).choose
    let P := registeredFineSlowLiftPrice j k (g+1) cG G₀ Cχ freq right B₁ invoice
    let h := site.amplitude
    let unit := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial
    let base := ∑ p, solution p*unit p.val
    let D := registeredWeightedCost n (g+1) p
    let F := |scale₀| * (2*((2:ℝ)^p*D*(|P*base|*h^(-par.η))))*(1+(2:ℝ)^g*freq)
    ∀ actual : BroadTrace n,
      (∀ β A B a b, actual β A B a b →
        broadChargedTrace par h d mk freq right fee solution initial grade trace β A B a b) →
    PlacedReturn (site:=site) (i:=i) N ℓ (h^par.β) O c d mk actual f f' →
    ∀ x∈O, ∃ C : ℝ, 0 ≤ C ∧ (1+‖(d:ℝ)⁻¹ • (x-c)‖)^p*C ≤ F ∧
      ForcingJet g d O {x} (fun y => (fullIntegerVelocityOperators tab (site.chart i) y (some a₀)).1) C ∧
      ForcingJet g d O {x} (fun y => (fullIntegerVelocityOperators tab (site.chart i) y (some a₀)).2) C := by
  intro d₀ Cχ P h unit base D F actual prices placed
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
  have np : 0 ≤ P := abs_nonneg _
  have nd : 0 ≤ D := registeredWeightedCost_nonneg n (g+1) p
  have nn : 0 ≤ |P*base|*h^(-par.η) := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg site.positive.le _)
  obtain ⟨_,_,total⟩ := registered_fine_values_sharp par fee solution nf ns h initial
    site.positive site.small start
  have charge : P*∑l,bill l ≤ |P*base|*h^(-par.η) := by
    apply (mul_le_mul_of_nonneg_left total np).trans
    change P*(base*h^(-par.η))≤_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg site.positive.le _)
  obtain ⟨R,I,paid,rotate⟩ :=
    signed_native_weighted_sum e (U ()) (V ()) (g+1) p c d carrier O op bill P D _ nd nn charge
      (fun l => registered_fine_weighted_fields (J:=g+1) (site:=site) (o:=i) (h₀:=h) (η:=par.η)
        (d₀:=d₀) (mesh:=d₀) (Bβ:=right) (Cχ:=Cχ) (freq:=freq) (ord:=ord)
        N j met c hc tensor metric geo op Subset.rfl Subset.rfl dom dom order le_rfl narrow
        small fit cg hg rows β mk.frequency rb hf A B a b χ grade solution vals l p
        (lo l.val) (masks l.val O) (profiles l) (U () l.val) (V () l.val) (pieces () l).2.2.2.2)
  have ds : (d:ℝ) ≤ 1 := by
    refine le_trans ?_ small
    have sameD : (d₀:ℝ)^2 = 2*(d:ℝ)^2 := registeredPrimaryWidth_sq d
    nlinarith only [sameD,d₀.property,sq_nonneg (d:ℝ)]
  have place (y : X₀) (hy : y ∈ O) :
      W.realField a₀ (e.symm y) = scale₀ • ((carrier y).re • R y + (-(carrier y).im) • I y) ∧
      W.imagField a₀ (e.symm y) = scale₀ • ((carrier y).im • R y + (carrier y).re • I y) := by
    rw [re,im,left,rightEq]
    simp only [one_smul,Fintype.sum_unique,Pi.smul_apply]
    obtain ⟨rr,ii⟩ := rotate y hy
    exact ⟨congrArg (fun z => scale₀ • z) rr,congrArg (fun z => scale₀ • z) ii⟩
  intro x hx
  obtain ⟨C,cp,cap,xR,xI⟩ := paid x hx
  have atX := broad_native_velocity a₀ key tab phase wave same e he hs g d ds clock O {x}
    op (Set.singleton_subset_iff.2 hx) seen c mk.frequency R I scale₀ C letter place xR xI
  refine ⟨|scale₀|*(2*C)*(1+(2:ℝ)^g*‖mk.frequency‖),by positivity,?_,atX⟩
  calc
    _ = |scale₀|*(2*((1+‖(d:ℝ)⁻¹ • (x-c)‖)^p*C))*(1+(2:ℝ)^g*‖mk.frequency‖) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (by norm_num)) (abs_nonneg _))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by positivity)))
      (by positivity) (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (by positivity) nd) nn)))

#print axioms signed_native_weighted_sum
#print axioms signed_native_weighted_velocity

end CriticalEmbedding.Feedback.PhysicalBand
end
