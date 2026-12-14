import CriticalEmbedding.Feedback.SlowPair

/-! # Derivatives at the exact positive harmonic

The selected letter is kept at its layer wavelength. At the associated
profile width the microscopic clock is precisely the double representative,
including its constant phase. The two real clock components then pay one
factor of the frequency per derivative at the squared width.
-/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Endpoint Correction.IntegerCarriers Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_harmonic_clock {κ : Type*} [DecidableEq κ]
    (φ : κ → X → ℝ) (wave : κ → ℝ) (l : κ) (h : ℤ) (lo : 1 ≤ h)
    (v : Pos) (clock : (v:ℝ)^2 = 2*wave l/(h:ℝ))
    (c : X) (ξ : StrongDual ℝ X) {Ω : Set X}
    (affine : ∀ z ∈ Ω, φ l =ᶠ[𝓝 z] fun x => ξ (x-c)) :
    EqOn (materialIntegerPhase (Finsupp.single l h) φ wave) (doubleVisitPhase v c ξ) Ω := by
  intro z hz
  have hp : 0 < h := by omega
  have hr : 0 < (h:ℝ) := by exact_mod_cast hp
  have period : 0 < wave l := by
    have paired := (div_pos_iff_of_pos_right hr).mp ((sq_pos_of_pos v.property).trans_eq clock)
    exact pos_of_mul_pos_right paired (by norm_num)
  have first : materialIntegerPhase (Finsupp.single l h) φ wave z =
      Complex.exp (Complex.I*(((h:ℝ)*φ l z/wave l:ℝ):ℂ)) := by
    simpa [materialIntegerPhase,Finsupp.prod,hp.ne'] using
      congrFun (integer_carrier_product_eq_exp (Finsupp.single l h) φ wave) z
  have second : doubleVisitPhase v c ξ z =
      Complex.exp (Complex.I*(((2:ℝ)*ξ (z-c)/(v:ℝ)^2:ℝ):ℂ)) := by
    simpa [doubleVisitPhase,materialIntegerPhase,Finsupp.prod] using
      congrFun (integer_carrier_product_eq_exp (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ => (v:ℝ)^2)) z
  have angle : (h:ℝ)*φ l z/wave l = 2*ξ (z-c)/(v:ℝ)^2 := by
    rw [(affine z hz).eq_of_nhds,clock]
    field_simp [period.ne',hr.ne'] <;> ring
  rw [first,second,angle]

theorem history_clock_jets (J : ℕ) (v : Pos) (c : X) (ξ : StrongDual ℝ X)
    {freq : ℝ} (hf : ‖ξ‖ ≤ freq) {Ω : Set X} (op : IsOpen Ω) :
    let d : Pos := ⟨(v:ℝ)^2,pow_pos v.property 2⟩
    let r := fun y => (doubleVisitPhase v c ξ y).re
    let s := fun y => (doubleVisitPhase v c ξ y).im
    let F := max 1 (2*freq)
    ForcingJet J d Ω Ω r (F^J) ∧ ForcingJet J d Ω Ω s (F^J) := by
  intro d r s F
  let α := (2/(d:ℝ)) • ξ
  have one : 1 ≤ F := le_max_left _ _
  have rate : (d:ℝ)*‖α‖ ≤ F := by
    have h := d.property
    dsimp only [α]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2/(d:ℝ)),
      ← mul_assoc,show (d:ℝ)*(2/(d:ℝ)) = 2 by field_simp]
    exact (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)
  have smooth : ContDiff ℝ ∞ (doubleVisitPhase v c ξ) := by
    have eq : doubleVisitPhase v c ξ = fun y =>
        Complex.exp (Complex.I*(((2:ℝ)*ξ (y-c)/(v:ℝ)^2:ℝ):ℂ)) := by
      funext y
      simpa [doubleVisitPhase,materialIntegerPhase,Finsupp.prod] using
        congrFun (integer_carrier_product_eq_exp (Finsupp.single () (2:ℤ))
          (fun _ : Unit => fun x => ξ (x-c)) (fun _ => (v:ℝ)^2)) y
    rw [eq]
    exact ((contDiff_const (c:=Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_const (c:=(2:ℝ))).mul (ξ.contDiff.comp (contDiff_id.sub contDiff_const))).div_const ((v:ℝ)^2)))).cexp
  have sr : ContDiffOn ℝ ∞ r Ω := (Complex.reCLM.contDiff.comp smooth).contDiffOn
  have ss : ContDiffOn ℝ ∞ s Ω := (Complex.imCLM.contDiff.comp smooth).contDiffOn
  have up (p q : X → ℝ) (smoothP : ContDiffOn ℝ ∞ p Ω)
      (eq : fderiv ℝ p = fun x => q x • α)
      {k : ℕ} (jet : ForcingJet k d Ω Ω q (F^k))
      (bound : ∀ x ∈ Ω, |p x| ≤ 1) :
      ForcingJet (k+1) d Ω Ω p (F^(k+1)) := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ α
    have read := ForcingJet.linear op Subset.rfl L jet
    have cost : (d:ℝ)*‖L‖ ≤ F := by
      simpa only [L,ContinuousLinearMap.norm_toSpanSingleton] using rate
    refine ⟨smoothP,smoothP.of_le (by simp),pow_nonneg (zero_le_one.trans one) _,?_⟩
    intro j hj z hz
    cases j with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero,one_mul,pow_zero,Real.norm_eq_abs] using
        (bound z hz).trans (show 1 ≤ F^(k+1) from one_le_pow₀ one)
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv,eq,pow_succ' (d:ℝ)]
      calc
        _ = (d:ℝ)*((d:ℝ)^j*‖iteratedFDeriv ℝ j (L ∘ q) z‖) := by rw [mul_assoc] <;> rfl
        _ ≤ (d:ℝ)*(‖L‖*F^k) := mul_le_mul_of_nonneg_left
          (read.budget.2.2 j (Nat.le_of_succ_le_succ hj) z hz) d.property.le
        _ ≤ F^(k+1) := by
          rw [← mul_assoc,pow_succ' F]
          exact mul_le_mul_of_nonneg_right cost (pow_nonneg (zero_le_one.trans one) _)
  have ur (z : X) (_ : z ∈ Ω) : |r z| ≤ 1 :=
    (Complex.abs_re_le_norm (doubleVisitPhase v c ξ z)).trans_eq (materialIntegerPhase_unit _ _ _ _)
  have us (z : X) (_ : z ∈ Ω) : |s z| ≤ 1 :=
    (Complex.abs_im_le_norm (doubleVisitPhase v c ξ z)).trans_eq (materialIntegerPhase_unit _ _ _ _)
  induction J with
  | zero =>
    have start (p : X → ℝ) (sm : ContDiffOn ℝ ∞ p Ω) (bound : ∀ z ∈ Ω, |p z| ≤ 1) :
        ForcingJet 0 d Ω Ω p (F^0) := by
      refine ⟨sm,sm.of_le (by simp),by simp,?_⟩
      intro k hk z hz
      simpa only [Nat.eq_zero_of_le_zero hk,norm_iteratedFDeriv_zero,one_mul,pow_zero,
        Real.norm_eq_abs] using bound z hz
    exact ⟨start r sr ur,start s ss us⟩
  | succ j ih =>
    exact ⟨up r (-s) sr (funext fun x => (registered_fine_slow_clock c v ξ x).1.fderiv)
        (ForcingJet.neg op Subset.rfl ih.2) ur,
      up s r ss (funext fun x => (registered_fine_slow_clock c v ξ x).2.fderiv) ih.1 us⟩

#print axioms history_harmonic_clock
#print axioms history_clock_jets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
