import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice

/-! # Joint angular avoidance before the history is evaluated

Use all lattice sites in all layers, including the sites removed later
by zero mass.  The range of the spatial wavelengths stays between the
original two endpoints.  The layer multiplicity therefore costs only a
fixed coefficient in the dependency bound, with unchanged exponents.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ}

def historyLayerSpacing (par : PhysicalFeedbackParameters n stage)
    (h : ℝ) (l : Fin levels) : ℝ :=
  bandWidth par levels h (l.val+1) * h^par.β

theorem history_layer_spacing (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1) (span : ℝ≥0) (i : Fin levels) :
    0 < historyLayerSpacing par h i ∧
    ((span:ℝ)*h^(blockExponent stage/2-par.β)) / historyLayerSpacing par h i ≤
      (span:ℝ)*h^(-(par.β+par.β+par.β)) := by
  let e := blockExponent stage
  have pos : 0 < levels := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have mono : Antitone (bandWidth par levels h) := by
    intro a b le
    have width := (step_range par pos).1
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by positivity))
  have floor : h^(e/2+2*par.β) ≤ historyLayerSpacing par h i := by
    have last : h^(e/2+2*par.β) = bandWidth par levels h levels * h^par.β := by
      rw [(band_endpoints (h:=h) par pos).2,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
        ← Real.rpow_add hp]
      unfold e
      congr 1
      ring
    exact last.trans_le (mul_le_mul_of_nonneg_right (mono i.isLt) (Real.rpow_nonneg hp.le _))
  have fp : 0 < h^(e/2+2*par.β) := Real.rpow_pos_of_pos hp _
  refine ⟨fp.trans_le floor,(div_le_div_of_nonneg_left
    (mul_nonneg span.property (Real.rpow_nonneg hp.le _)) fp floor).trans_eq ?_⟩
  rw [mul_div_assoc,← Real.rpow_sub hp]
  unfold e
  congr 2
  ring

#print axioms historyLayerSpacing
#print axioms history_layer_spacing

/-- The moment-cell mass and all multiplicities are fixed before
the amplitude. A single threshold covers the full incidence relation
of four-letter tests, with both conditional masses exposed. -/
theorem history_layer_cluster (par:PhysicalFeedbackParameters n stage)
    (c:ℝ) (dv levels roomCap sheets slots:ℕ) (span ordinary mixed reserve:ℝ≥0)
    (gap:12*(n:ℝ)*(par.β+par.β+par.β)<min (par.η-par.β) (c*par.η-2*(dv:ℝ)*par.β)) :
    let e:=blockExponent stage
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
      let halo:=(span:ℝ)*h^(e/2-par.β)
      let w:=33*h^(e/2-e/640)/128
      let step:=fun t:Fin levels=>historyLayerSpacing par h t
      let localBound:=∑t:Fin levels,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n
      let m:=⌈localBound⌉₊
      let p:=(ordinary:ℝ)*h^(par.η-par.β)/(reserve:ℝ)+(mixed:ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β)/(reserve:ℝ)^2
      0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  intro e
  let tags:ℕ:=roomCap*sheets*slots
  let shapes:ℕ:=Fintype.card (Option (Fin 4→Fin 3))
  let C:ℝ≥0:=(levels:ℝ≥0)*(tags:ℝ≥0)*(2*span+5)^n+1
  let dep:ℝ≥0:=4*shapes*C^4
  let weight:ℝ≥0:=⟨Real.exp 1,(Real.exp_pos _).le⟩
  obtain ⟨cap,pos,small,paid⟩:=exists_sampling_power_cap par c dv gap (weight*(ordinary/reserve)) (weight*(mixed/reserve^2)) dep
  have gain:0<e/640-par.β:=by
    have bounds:=par.fine_width
    have ep:=blockExponent_pos stage
    dsimp only [e]
    linarith only [bounds,ep]
  let flight:=fixedSourceThreshold (128*(span:ℝ)) (e/640-par.β) 33
  have bought:=fixedSourceThreshold_spec (show 0≤128*(span:ℝ) by positivity) gain (by norm_num:(0:ℝ)<33)
  refine ⟨min cap flight,lt_min pos bought.1,(min_le_left _ _).trans small.le,?_⟩
  intro h hp under halo w step localBound m p
  have h1:h≤1 := (under.trans (min_le_left _ _)).trans small.le
  have first:=bought.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128*(span:ℝ)) (by positivity) le_rfl
  have absorb:h^(e/640-par.β)*(128*(span:ℝ))≤33:=by simpa only [mul_one,one_mul,pow_one] using first
  have splitPower:h^(e/2-par.β)=h^(e/640-par.β)*h^(e/2-e/640):=by
    rw [←Real.rpow_add hp];congr 1;ring
  have haloSmall:halo≤w:=by
    dsimp only [halo,w]
    rw [splitPower]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg hp.le (e/2-e/640))]
  have stepPos(t:Fin levels):0<step t:=(history_layer_spacing par hp h1 span t).1
  let A:=h^(-(par.β+par.β+par.β))
  have Aone:1≤A:=by
    simpa only [A,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(par.β+par.β+par.β)≤0 by linarith only [par.beta_pos])
  have ratio (t:Fin levels):halo/step t≤(span:ℝ)*A:=by
    exact (history_layer_spacing par hp h1 span t).2
  have sNN(t:Fin levels):0≤2*(halo/step t)+5:=by
    have hp₀:0≤halo:=mul_nonneg span.property (Real.rpow_nonneg hp.le _)
    have tp := stepPos t
    positivity
  have size:localBound≤(levels:ℝ)*(tags:ℝ)*(2*(span:ℝ)+5)^n*A^n:=by
    calc
      _ ≤ ∑ _t:Fin levels,(tags:ℝ)*((2*(span:ℝ)+5)*A)^n := Finset.sum_le_sum (by
        intro t _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg tags)
        apply pow_le_pow_left₀ (sNN t) _ n
        nlinarith only [ratio t,Aone])
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow];ring
  have localNN:0≤localBound:=Finset.sum_nonneg (fun t _=>mul_nonneg (Nat.cast_nonneg tags) (pow_nonneg (sNN t) n))
  have An:1≤A^n:=one_le_pow₀ Aone
  have integer:(m:ℝ)≤(C:ℝ)*A^n:=by
    have upper: (m:ℝ)<localBound+1:=Nat.ceil_lt_add_one localNN
    dsimp only [C]
    push_cast
    linarith only [upper.le,size,An]
  have coarse:(A^n)^4≤(A^n)^12:=pow_le_pow_right₀ An (by norm_num)
  have power:(A^n)^12=h^(-(12*(n:ℝ)*(par.β+par.β+par.β))):=by
    dsimp only [A]
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le];congr 1;push_cast;ring
  have neighbor:((4*(shapes*m^4):ℕ):ℝ)≤(dep:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β))):=by
    have lift:=pow_le_pow_left₀ (Nat.cast_nonneg m) integer 4
    rw [mul_pow] at lift
    rw [←power]
    dsimp only [dep]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left
      (lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C.property _)))
      (show 0≤4*(shapes:ℝ) by positivity)]
  refine ⟨mul_nonneg span.property (Real.rpow_nonneg hp.le _),haloSmall,stepPos,?_⟩
  have nonneg:0≤p:=add_nonneg
    (div_nonneg (mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _)) reserve.property)
    (div_nonneg (mul_nonneg mixed.property (Real.rpow_nonneg hp.le _)) (sq_nonneg _))
  have entered:=paid h hp (under.trans (min_le_left _ _))
  have spend : Real.exp 1*p*(1+(dep:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β))))≤1/4:=by
    calc
      _ = (((weight*(ordinary/reserve):ℝ≥0):ℝ)*h^(par.η-par.β)+
          ((weight*(mixed/reserve^2):ℝ≥0):ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β))*
          (1+(dep:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β)))) := by
        simp only [p,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,
          show (weight:ℝ) = Real.exp 1 from rfl]
        ring
      _ ≤ 1/4 := entered
  apply lt_of_le_of_lt _ (by norm_num:(1/4:ℝ)<1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le nonneg)).trans spend
  simpa only [add_comm] using add_le_add_right neighbor 1

#print axioms history_layer_cluster

end CriticalEmbedding.Feedback.PhysicalBand
