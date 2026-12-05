import CriticalEmbedding.Installation.PulseWindowNormalPrice
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation PulseWindowNormalPrice
local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- One honest modal window, nonzero and arbitrarily weak directions
-- both allowed. No regularity, derivative bound or mean-zero premise
-- for an already-integrated pulse field appears in the call.
example (R D : ℝ) (d : 0≤D) : ∃ C>0, ∀ (p b : V) (a : ℝ) (κ : X→L[ℝ] ℝ)
    (c y:X) (s r : {t:ℝ//0<t}) (_ : (s:ℝ)≤r),
    let φ := fun t:X => (κ t)^2
    let x := c+(s:ℝ) • y
    let θ := nativePhase φ c s
    let k := fderiv ℝ φ x
    let K := fun q:X×ℝ => PulseWindowAcceleration.acceleration p (fun _:Fin 1=>1) (fun _=>b) q.2
    let Z := PulseStage.normalPosition (2*Real.pi) K (fun _=>a) θ
    ‖(p,(fun _:Fin 1=>(1:ℝ)),(fun _:Fin 1=>b),a)‖ ≤ R →
    ‖k‖≤D → (r:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖≤D →
    ‖fderiv ℝ (fderiv ℝ Z) y-k.smulRight (k.smulRight (a • K (x,θ y)))‖≤ (s:ℝ)/(r:ℝ)*C := by
  obtain ⟨C,hC,price⟩ := exists_window_normal_price (n:=1) (N:=2) (m:=1) R D d
  refine ⟨C,hC,?_⟩
  intro p b a κ c y s r hsr φ x θ k K Z hh hk hd
  let tuple := (p,(fun _:Fin 1 => (1:ℝ)),(fun _:Fin 1 => (1:ℝ) • b),a)
  have htu : ‖tuple‖≤R := by simpa only [tuple,one_smul] using hh
  have hR := (norm_nonneg tuple).trans htu
  apply price (fun _=>p) (fun _ _=>1) (fun _ _=>b) (fun _=>a) φ c s r hsr y contDiffAt_const _ (by simp)
    (κ.contDiff.pow 2).contDiffAt hk hd
  intro j hj
  by_cases h : j=0
  · subst j
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using htu
  · change (r:ℝ)^j * ‖iteratedFDeriv ℝ j (fun _:X=>tuple) _‖≤R
    simpa only [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero,mul_zero] using hR

#print axioms CriticalEmbedding.Installation.PulseWindowNormalPrice.exists_window_normal_price
