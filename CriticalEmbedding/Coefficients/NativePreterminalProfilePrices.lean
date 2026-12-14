import CriticalEmbedding.Coefficients.NativeInstalledProfileJets
import CriticalEmbedding.Coefficients.NativePreterminalGramElection

/-! Normalize the circle and spare pulse profiles on the chart where
they were installed. The price and ratio ceiling precede the graph
and all later chart grades. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.FiniteStageMetricBudget (prefixRatio totalRatio)
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.NewBatch09
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]

local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)

section PrefixProfilePrices

open Installation.NativeAccelerationJets Installation.NativeCircleJets
  Installation.PulseStageMetricBudget Installation.DonorGramJets
  Installation.PulseCompanion Installation.PulsePrimitive Installation.PulseStage Installation.PulseMetric

private theorem restrict_prefix_weighted {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j g:ℕ} {r s:TerminalMetricBudget.Scale}
    {U S:Set X} {a b:ℝ} {F:X→Y} (grade:j≤g) (width:(s:ℝ)≤r) (inside:S⊆U)
    (fee:a≤b) (old:WeightedJetBound g r U F a) : WeightedJetBound j s S F b :=
  ⟨old.1.trans fee,fun k hk x hx=>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le width k) (norm_nonneg _)).trans
      ((old.2 k (hk.trans grade) x (inside hx)).trans fee)⟩

private theorem ratio_power_fee {s r:TerminalMetricBudget.Scale} {τ B:ℝ}
    (ratio:(s:ℝ)/(r:ℝ)≤τ) (small:τ≤1) (b:0≤B) (k:ℕ) (hk:0<k) :
    ((s:ℝ)/(r:ℝ))^k*B≤τ*B:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (div_nonneg s.property.le r.property.le)
    (pow_le_one₀ (div_nonneg s.property.le r.property.le) (ratio.trans small))).trans ratio) b

/-- At a fixed pulse phase and finite old class, buy one native profile
price for every location, width, height and slope. Both the normal and
the tangential components of the actual physical pulse are measured.
At the final window every order above the Hessian earns a factor s/r. -/
theorem exists_preterminal_pulse_increment_price_of_profiles {n₁ N k:ℕ} (J:ℕ) (ψ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ ψ Ω) (upper lower R:ℝ) (low:0<lower) (money:0≤R) :
    ∃ H>0,∀ (F:E n₁→E N) (p:E n₁→E N) (weights:Fin k→E n₁→ℝ)
      (vec:Fin k→E n₁→E N) (amp:E n₁→ℝ) (P:Set (E n₁)),
      let raw:=fun z:E n₁=>((p z,(fun i=>weights i z),(fun i=>weights i z • vec i z),amp z):
        PulseProfileBudget.Raw (E N) k)
      IsOpen P → P⊆K → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x∈Ω,fderiv ℝ F x∈FirstJetClass.firstJets upper lower) →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → L*(r:ℝ)≤1 → μ=L*(s:ℝ) →
      (s:ℝ)/(r:ℝ)≤τ → τ≤1 → WeightedJetBound (J+3) r₀ P (fderiv ℝ F) R →
      WeightedJetBound (J+3) r₀ P raw R →
      let κ:=pulseAcceleration p weights vec
      let next:=PulsePhysicalStage.physicalMap F (2*Real.pi) κ amp ψ r (L*(r:ℝ))
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨M₀,hM,buyMat⟩:=exists_material_lift_price (N:=N) (J+2) k ψ K Ω hK hΩ sub reg
    upper lower R low money
  obtain ⟨H,hH,buyJoint⟩:=exists_joint_prices (jD:=N) (J+2) k ψ K Ω hK hΩ sub reg M₀ hM.le
  refine ⟨2*H,by positivity,?_⟩
  intro F p weights vec amp P raw hP PK fReg rawReg class₀ r₀ r s L μ τ hr₀ hr hL la slope
    hτ τ₁ fBudget rawBudget κ next c y x hx j hj
  let pulseSlope₀:=L*(r:ℝ)
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have smoothA:ContDiff ℝ ∞ a:=contDiff_const.add (contDiff_id.const_smul (r:ℝ))
  have op:IsOpen O:=hP.preimage smoothA.continuous
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  have toK:MapsTo a O K:=fun _ hu=>PK hu
  let mat:=fun z=>(raw z,TangentPrimitive.coefficient F (fderiv ℝ ψ) z)
  obtain ⟨matReg,matFee⟩:=buyMat F raw x r r₀ O toK hr₀ fReg rawReg class₀
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl fBudget)
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl rawBudget)
  let θ₀:=nativePhase ψ x r
  let pair:=fun u=>jointPosition («V»:=E N) (m:=k) (mat (a u),θ₀ u)
  have pairs:JetBudget (J+2) nativeScale O O pair H:=
    (buyJoint x r r₀ O O mat op Subset.rfl (toK.mono_right sub) toK hr hr₀ matReg matFee).1
  let read:(E N×E N)→L[ℝ] E N:=ContinuousLinearMap.fst ℝ _ _+pulseSlope₀ • ContinuousLinearMap.snd ℝ _ _
  have readCost:‖read‖≤2:=by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (mul_pos hL r.property).le]
    linarith [ContinuousLinearMap.norm_fst_le ℝ (E N) (E N),
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ (E N) (E N))
        (mul_pos hL r.property).le]
  have atPair:=pairs.1.contDiffAt (op.mem_nhds zero)
  have order:((j+2:ℕ):ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right hj 2
  let profile:=read ∘ pair
  have profReg:ContDiffAt ℝ (j+2:ℕ) profile 0:=read.contDiff.contDiffAt.comp 0 (atPair.of_le order)
  have profBound:‖iteratedFDeriv ℝ (j+2) profile 0‖≤2*H:=by
    have h:=read.norm_iteratedFDeriv_comp_left (n:=j+2) atPair order
    have hp:‖iteratedFDeriv ℝ (j+2) pair 0‖≤H:=by
      simpa only [nativeScale,one_pow,one_mul] using pairs.2.2 (j+2) (by omega) 0 zero
    exact h.trans (mul_le_mul readCost hp (norm_nonneg _) (by norm_num))
  have oldReg:ContDiffAt ℝ (j+2:ℕ) F x:=(fReg.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  let npos:=fun u=>amp (a u) • twicePrimitive (2*Real.pi) (fun t=>κ (a u,t)) (θ₀ u)
  let tpos:=fun u=>tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (a u)
  have exactPair (u:E n₁):pair u=(npos u,tpos u):=by
    dsimp only [pair,mat,raw,jointPosition]
    rw [PulseProfileBudget.fields_actual] <;> rfl
  have actual:PulsePhysicalStage.localMap F (2*Real.pi) κ amp ψ x r pulseSlope₀=
      nativePosition F x r+pulseSlope₀ • profile:=by
    funext u
    change nativePosition F x r u+pulseSlope₀ • npos u+
      pulseSlope₀^2 • (tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
        TangentPrimitive.coefficient (nativePosition F x r) (fderiv ℝ (nativePhase ψ x r)) u)=
      nativePosition F x r u+pulseSlope₀ • read (pair u)
    rw [PulsePhysicalStage.dual_coefficient_matches,exactPair]
    change nativePosition F x r u+pulseSlope₀ • npos u+pulseSlope₀^2 • tpos u=
      nativePosition F x r u+pulseSlope₀ • (npos u+pulseSlope₀ • tpos u)
    rw [smul_add,smul_smul pulseSlope₀ pulseSlope₀ (tpos u),pow_two,add_assoc]
  let loc := PulsePhysicalStage.localMap F (2*Real.pi) κ amp ψ x r pulseSlope₀
  have atOwn : nativePosition next x r =ᶠ[𝓝 0]
      fun t => nativePosition F x r t + pulseSlope₀ • profile t - loc 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have center := congrFun (PulsePhysicalStage.native_new_center F (2*Real.pi) κ amp ψ x r pulseSlope₀) t
    simpa only [loc,actual,Pi.add_apply,Pi.smul_apply] using center
  have same := (normalized_native_profile_at_terminal F next c y s r L μ hL slope j profile
    (loc 0) oldReg profReg atOwn).2
  rw [same,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases first:j=0
  · rw [if_pos first]
    simpa only [first,pow_zero,one_mul] using profBound
  · rw [if_neg first]
    exact (mul_le_mul_of_nonneg_left profBound (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee hτ τ₁ (by positivity) j (Nat.pos_of_ne_zero first))

/-- The actual circle at its own width is priced once from the old scalar
and two transported columns. On the same observation its jth further
derivative costs (s/r)^j at the final width. -/
theorem exists_preterminal_circle_increment_price_of_profile {n₁ N m k:ℕ} (J:ℕ) (φ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ φ Ω) (R:ℝ) (money:0≤R) :
    ∃ H>0,∀ (data:Recipe (E n₁) m k) (cols:InitialColumns (E n₁) N m k)
      (h:FiniteInstallationFamily.State (E n₁) N) (i:Fin m) (P:Set (E n₁)),
      data.phase i=φ → IsOpen P → P⊆K → ContDiffOn ℝ ∞ h.F Ω →
      ContDiffOn ℝ ∞ (data.amplitude i) Ω → ContDiffOn ℝ ∞ (h.read (cols.measured i)) Ω →
      ContDiffOn ℝ ∞ (h.read cols.spare) Ω →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → μ=L*(s:ℝ) → (s:ℝ)/(r:ℝ)≤τ → τ≤1 →
      WeightedJetBound (J+2) r₀ P (data.amplitude i) R →
      WeightedJetBound (J+2) r₀ P (h.read (cols.measured i)) R →
      WeightedJetBound (J+2) r₀ P (h.read cols.spare) R →
      let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition h.F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨H,hH,buy⟩:=NativeCircleProfilePrice.exists_unit_circle_jets (n:=n₁) (N:=N)
    (J+2) φ hK hΩ sub reg R money
  refine ⟨H,hH,?_⟩
  intro data cols h i P phase hP PK old regAmp regFirst regSpare r₀ r s L μ τ hr₀
    hr hL slope ratio τ₁ ampFee firstFee spareFee next c y x hx j hj
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have op:IsOpen O:=hP.preimage (continuous_const.add (continuous_id.const_smul (r:ℝ)))
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  let e:=OpenPartialHomeomorph.refl (E n₁)
  let Z:=chartCircle data cols h i e x r
  have cost:ContDiffOn ℝ ∞ Z O ∧ WeightedJetBound (J+2) nativeScale O Z H:=by
    rw [←phase] at buy
    exact buy x r r₀ (hr.trans hr₀) hr O op (data.amplitude i) (h.read (cols.measured i))
      (h.read cols.spare) (fun _ hu=>PK hu) regAmp regFirst regSpare
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl ampFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl firstFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl spareFee)
  have zAt:ContDiffAt ℝ (j+2:ℕ) Z 0:=(cost.1.contDiffAt (op.mem_nhds zero)).of_le (by simp)
  have oldAt:ContDiffAt ℝ (j+2:ℕ) h.F x:=(old.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  have eqn := (ordinary_increment_of_bought_profile data cols h i e c y s r L μ hL slope j
    oldAt zAt).2
  have pure:‖iteratedFDeriv ℝ (j+2) Z 0‖≤H:=by
    simpa only [nativeScale,one_pow,one_mul] using cost.2.2 (j+2) (by omega) 0 zero
  change μ⁻¹ • (_-_) = ((s:ℝ)/(r:ℝ))^j • iteratedFDeriv ℝ (j+2) Z 0 at eqn
  change ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition (next ∘ (e.symm:E n₁→E n₁)) c s) y-
    iteratedFDeriv ℝ (j+2) (nativePosition (h.F ∘ (e.symm:E n₁→E n₁)) c s) y)‖≤_
  rw [eqn,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases zeroOrder:j=0
  · rw [if_pos zeroOrder]
    simpa only [zeroOrder,pow_zero,one_mul] using pure
  · rw [if_neg zeroOrder]
    exact (mul_le_mul_of_nonneg_left pure (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee ratio τ₁ hH.le j (Nat.pos_of_ne_zero zeroOrder))


/-- The previous circle and pulse interfaces use the same preselected
prices. The later differentiability inputs are redundant. -/
theorem exists_preterminal_pulse_increment_price {n₁ N k:ℕ} (J:ℕ) (ψ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ ψ Ω) (upper lower R:ℝ) (low:0<lower) (money:0≤R) :
    ∃ H>0,∀ (F:E n₁→E N) (p:E n₁→E N) (weights:Fin k→E n₁→ℝ)
      (vec:Fin k→E n₁→E N) (amp:E n₁→ℝ) (P:Set (E n₁)),
      let raw:=fun z:E n₁=>((p z,(fun i=>weights i z),(fun i=>weights i z • vec i z),amp z):
        PulseProfileBudget.Raw (E N) k)
      IsOpen P → P⊆K → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x∈Ω,fderiv ℝ F x∈FirstJetClass.firstJets upper lower) →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → L*(r:ℝ)≤1 → μ=L*(s:ℝ) →
      (s:ℝ)/(r:ℝ)≤τ → τ≤1 → WeightedJetBound (J+3) r₀ P (fderiv ℝ F) R →
      WeightedJetBound (J+3) r₀ P raw R →
      let κ:=pulseAcceleration p weights vec
      let next:=PulsePhysicalStage.physicalMap F (2*Real.pi) κ amp ψ r (L*(r:ℝ))
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨H,hH,buy⟩ := exists_preterminal_pulse_increment_price_of_profiles (N:=N) (k:=k)
    J ψ K Ω hK hΩ sub reg upper lower R low money
  refine ⟨H,hH,?_⟩
  intro F p weights vec amp P raw hP PK fReg rawReg class₀ r₀ r s L μ τ hr₀ hr hL la slope
    hτ τ₁ fBudget rawBudget κ next c y x hx _ j hj
  exact buy F p weights vec amp P hP PK fReg rawReg class₀ r₀ r s L μ τ hr₀ hr hL la slope
    hτ τ₁ fBudget rawBudget c y hx j hj

theorem exists_preterminal_circle_increment_price {n₁ N m k:ℕ} (J:ℕ) (φ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ φ Ω) (R:ℝ) (money:0≤R) :
    ∃ H>0,∀ (data:Recipe (E n₁) m k) (cols:InitialColumns (E n₁) N m k)
      (h:FiniteInstallationFamily.State (E n₁) N) (i:Fin m) (P:Set (E n₁)),
      data.phase i=φ → IsOpen P → P⊆K → ContDiffOn ℝ ∞ h.F Ω →
      ContDiffOn ℝ ∞ (data.amplitude i) Ω → ContDiffOn ℝ ∞ (h.read (cols.measured i)) Ω →
      ContDiffOn ℝ ∞ (h.read cols.spare) Ω →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → μ=L*(s:ℝ) → (s:ℝ)/(r:ℝ)≤τ → τ≤1 →
      WeightedJetBound (J+2) r₀ P (data.amplitude i) R →
      WeightedJetBound (J+2) r₀ P (h.read (cols.measured i)) R →
      WeightedJetBound (J+2) r₀ P (h.read cols.spare) R →
      let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition h.F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨H,hH,buy⟩ := exists_preterminal_circle_increment_price_of_profile (N:=N) (m:=m) (k:=k)
    J φ K Ω hK hΩ sub reg R money
  refine ⟨H,hH,?_⟩
  intro data cols h i P phase hP PK old regAmp regFirst regSpare r₀ r s L μ τ hr₀
    hr hL slope ratio τ₁ ampFee firstFee spareFee next c y x hx _ j hj
  exact buy data cols h i P phase hP PK old regAmp regFirst regSpare r₀ r s L μ τ hr₀
    hr hL slope ratio τ₁ ampFee firstFee spareFee c y hx j hj

private theorem prior_width_mono {m₀:ℕ} (base:TerminalMetricBudget.Scale)
    (r:Fin m₀→TerminalMetricBudget.Scale) (down:∀ i,(r i:ℝ)≤previousWidth base r i.val)
    {a k:ℕ} (ak:a≤k) (km:k≤m₀) : (previousWidth base r k:ℝ)≤previousWidth base r a := by
  induction k with
  | zero =>
    have h:a=0:=by omega
    subst a
    exact le_rfl
  | succ k ih =>
    by_cases h:a=k+1
    · subst a; exact le_rfl
    · let i:Fin m₀:=⟨k,by omega⟩
      change (previousWidth base r (i.val+1):ℝ)≤_
      rw [previousWidth_succ]
      exact (down i).trans (ih (by omega) (by omega))

private theorem native_position_jet_congr_on_chart {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g:X→Y} (c y:X) (s:TerminalMetricBudget.Scale) (j:ℕ)
    (same:f =ᶠ[𝓝 (c+(s:ℝ) • y)] g) (reg:ContDiffAt ℝ (j+2:ℕ) g (c+(s:ℝ) • y)) :
    iteratedFDeriv ℝ (j+2) (nativePosition f c s) y =
      iteratedFDeriv ℝ (j+2) (nativePosition g c s) y := by
  rw [iteratedFDeriv_nativePosition_succ f c s (j+1) y (reg.congr_of_eventuallyEq same),
    iteratedFDeriv_nativePosition_succ g c s (j+1) y reg,(same.iteratedFDeriv ℝ (j+2)).eq_of_nhds]

/-- Sum each actual circle increment just once and add the final pulse.
No factor counting the stages is necessary. -/
private theorem prefix_jet_telescope {Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    (stage : ℕ → Y) (last : Y) (circle : Fin m → ℝ) (pulse factor : ℝ)
    (increments : ∀ i : Fin m, ‖stage (i.val+1) - stage i.val‖ ≤ factor * circle i)
    (finish : ‖last - stage m‖ ≤ factor * pulse) :
    ‖last - stage 0‖ ≤ factor * (pulse + ∑ i, circle i) := by
  have telescope : (∑ i : Fin m, (stage (i.val+1) - stage i.val)) = stage m - stage 0 :=
    (Fin.sum_univ_eq_sum_range (fun j => stage (j+1) - stage j) m).trans
      (Finset.sum_range_sub stage m)
  have circles : ‖stage m - stage 0‖ ≤ factor * ∑ i, circle i := by
    rw [← telescope, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => increments i))
  have triangle : ‖last - stage 0‖ ≤ ‖last - stage m‖ + ‖stage m - stage 0‖ := by
    simpa only [dist_eq_norm] using dist_triangle last (stage m) (stage 0)
  rw [mul_add]
  exact triangle.trans (add_le_add finish circles)

/-- On the originally chosen compact collars, the whole physical circle and pulse
history has a single terminal increment estimate. The price precedes every ratio,
every envelope width, and the responding horizontal map. Only the Hessian
requires the undiminished profile price. -/
theorem exists_original_preterminal_history_price_at_payment_grade {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  classical
  let S:=max R P
  have rs:R≤S:=le_max_left _ _
  have ps:P≤S:=le_max_right _ _
  have money:=initialMoney.trans rs
  have nested (l:I₀) {a j:ℕ} (aj:a≤j) (jm:j≤m₀) : U.domain l j⊆U.domain l a := by
    induction j with
    | zero =>
      have h:a=0:=by omega
      subst a
      exact Subset.rfl
    | succ j ih =>
      by_cases h:a=j+1
      · subst a; exact Subset.rfl
      · let i:Fin m₀:=⟨j,by omega⟩
        exact ((U.next_inside l i).trans (U.stage_inside l i)).trans (ih (by omega) (by omega))
  have inverse (l:I₀):=contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart l)
  have circ (l:I₀) (i:Fin m₀):=exists_preterminal_circle_increment_price_of_profile (N:=criticalDim n)
    (m:=m₀) (k:=k) J ((data.inChart (atlas.chart l)).phase i) (U.compactStage l i)
    (U.domain l i.val) (U.stage_compact l i) (U.domain_open l _) (U.stage_inside l i)
    (((phase i).comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l i.val)) S money
  choose H hH circle using circ
  have floorPos (j:ℕ):0<(ordinaryReserves upper lower j).2:=by
    induction j with
    | zero=>exact lowerPos
    | succ j ih=>exact div_pos ih (by norm_num)
  have pul (l:I₀):=exists_preterminal_pulse_increment_price_of_profiles (N:=criticalDim n) (k:=k) J
    (data.inChart (atlas.chart l)).pulsePhase (U.pulse l) (U.domain l m₀)
    (U.pulse_compact l) (U.domain_open l _) (U.pulse_domain l)
    ((pulsePhase.comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l m₀))
    (ordinaryReserves upper lower m₀).1 (ordinaryReserves upper lower m₀).2 S (floorPos _) money
  choose Hp hHp pulse using pul
  let group:=fun l:I₀=>Hp l+∑ i,H l i
  let fee:=1+∑ l,group l
  have nn (l:I₀):0≤group l:=add_nonneg (hHp l).le (Finset.sum_nonneg (fun i _=>(hH l i).le))
  have big (l:I₀):group l≤fee:=by
    have h:=Finset.single_le_sum (fun u _=>nn u) (Finset.mem_univ l)
    dsimp only [fee];linarith
  have feePos:0<fee:=by dsimp only [fee]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun l _=>nn l)]
  refine ⟨fee,feePos,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed payGrade win actual l c y inPatch j jJ
  let e₀:=atlas.chart l
  let d₀:=data.inChart e₀
  let bank₀:=bank.inChart e₀
  let init:=F ∘ (e₀.symm:E n→M)
  let L:=A/(base:ℝ)
  let μ:=A*totalRatio τ t
  let old:=ordinaryPrefix (n:=n) d₀ bank₀ init r (fun i=>L*(r i:ℝ))
  let last:=(pulseStep (n:=n) d₀ bank₀ (old m₀) p (L*(p:ℝ))).F
  let qjet:=(fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (j+2) (nativePosition g c s) y)
  let factor:=if j=0 then (1:ℝ) else τ
  let x:=c+(s:ℝ) • y
  have factorNN:0≤factor:=by dsimp only [factor];split <;> linarith [tau.1]
  have lPos:0<L:=div_pos aSmall.1 base.property
  have cancel (a:ℝ):L*((base:ℝ)*a)=A*a:=by
    dsimp only [L];rw [←mul_assoc,div_mul_cancel₀ _ base.property.ne']
  have rates:(fun i:Fin m₀=>L*(r i:ℝ))=(fun i=>A*prefixRatio t i.castSucc):=by
    funext i;rw [win.ordinary_width i,cancel]
  have pr:L*(p:ℝ)=A*prefixRatio t (Fin.last m₀):=by rw [win.pulse_width,cancel]
  have sr:μ=L*(s:ℝ):=by rw [win.terminal_width,cancel]
  have rho:(s:ℝ)/(p:ℝ)=τ:=by rw [win.terminal_to_pulse];field_simp [p.property.ne']
  have leBase (i:ℕ) (hi:i≤m₀):(previousWidth base r i:ℝ)≤base:=
    prior_width_mono base r win.ordinary_nesting (a:=0) (by omega) hi
  have inDomain (i:ℕ) (hi:i≤m₀):U.patch l⊆U.domain l i:=U.patch_subset_domain l hi
  obtain ⟨start,weights,ampReg,ampFee,_⟩:=initial l
  obtain ⟨history,cap,charts⟩:=fixed
  have chart:=(charts l).2
  rw [←rates,←pr] at chart
  have localReg:ContDiffAt ℝ (J+2:ℕ) last x :=
    (chart.post_smooth.contDiffAt ((U.patch_open l).mem_nhds inPatch)).of_le (by simp)
  have boundOrder:((j+2:ℕ):ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right jJ 2
  have circleStep (i:Fin m₀):‖qjet (old (i.val+1)).F-qjet (old i.val).F‖≤factor*H l i := by
    have prior:=history l i.val i.isLt.le
    have nextEq:(old (i.val+1)).F=(ordinaryStep (n:=n) d₀ bank₀ (old i.val) i (r i) (L*(r i:ℝ))).F:=by
      change (ordinaryPrefix (n:=n) d₀ bank₀ init r (fun t=>L*(r t:ℝ)) (i.val+1)).F=_
      rw [ordinaryPrefix,dif_pos i.isLt]
    have branchPrev:(p:ℝ)≤r i:=by
      have b:=prior_width_mono base r win.ordinary_nesting (k:=m₀) (a:=i.val+1) (by omega) le_rfl
      rw [previousWidth_succ] at b
      exact win.pulse_nesting.trans b
    have ratio:(s:ℝ)/(r i:ℝ)≤τ:=(div_le_iff₀ (r i).property).mpr (by
      rw [win.terminal_to_pulse,mul_comm τ]
      exact mul_le_mul_of_nonneg_right branchPrev tau.1.le)
    have earlier:=nested l (a:=0) (j:=i.val) (by omega) i.isLt.le
    have g₁:J+2≤ordinaryGrade G m₀ 0:=by unfold ordinaryGrade;omega
    have g₂:J+2≤ordinaryGrade G m₀ i.val:=by unfold ordinaryGrade; omega
    have measured:=prior.materials (.inl i)
    have spare:=prior.materials (.inr (.inl ()))
    have p₁:=leBase i.val i.isLt.le
    have b:=circle l i d₀ bank₀ (old i.val) i (U.patch l) rfl (U.patch_open l)
      ((inDomain _ (Nat.succ_le_of_lt i.isLt)).trans (U.next_inside l i)) prior.smooth
      ((start.amplitude i).1.mono earlier) measured.1 spare.1
      (previousWidth base r i.val) (r i) s L μ τ (p₁.trans baseSmall) (win.ordinary_nesting i) lPos sr ratio tau.2
      (restrict_prefix_weighted g₁ p₁ (inDomain 0 (by omega)) rs (start.amplitude i).2)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps measured.2.1)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps spare.2.1)
      c y inPatch j jJ
    rw [nextEq]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b
  have pulseStepBound:‖qjet last-qjet (old m₀).F‖≤factor*Hp l := by
    have prior:=history l m₀ le_rfl
    have enter:=nested l (a:=0) (j:=m₀) (by omega) le_rfl
    have sub:=inDomain m₀ le_rfl
    let r₀:=previousWidth base r m₀
    have prev:(r₀:ℝ)≤base:=leBase m₀ le_rfl
    have oldGrade:J+3≤ordinaryGrade G m₀ m₀:=by unfold ordinaryGrade;omega
    have rawBudget:=pulse_raw_of_transported_columns (J+3) k r₀ (U.domain l m₀) (U.patch l)
      (U.domain_open l _) sub S money (old m₀).G bank₀.spare d₀.weight bank₀.weak d₀.pulseAmplitude
      (prior.materials (.inr (.inl ()))).1 (fun i=>(weights i).1.mono enter)
      (fun i=>(prior.materials (.inr (.inr i))).1) (ampReg.mono enter)
      (restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inl ()))).2.1)
      (fun i=>restrict_prefix_weighted (by omega) prev (sub.trans enter) rs (weights i).2)
      (fun i=>restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inr i))).2.1)
      (restrict_prefix_weighted (by omega) prev (sub.trans enter) rs ampFee)
    have eqn:last=PulsePhysicalStage.physicalMap (old m₀).F (2*Real.pi) (pulseK d₀ bank₀ (old m₀))
        d₀.pulseAmplitude d₀.pulsePhase p (L*(p:ℝ)):=pulseStep_euclidean n (criticalDim n) m₀ k _ _ _ _ _
    have lp:L*(p:ℝ)≤1:=by
      calc L*(p:ℝ)≤L*(base:ℝ):=mul_le_mul_of_nonneg_left (win.pulse_nesting.trans prev) lPos.le
           _=A:=div_mul_cancel₀ _ base.property.ne'
           _≤1:=aSmall.2
    have b:=pulse l (old m₀).F ((old m₀).read bank₀.spare) d₀.weight
      (fun i=>(old m₀).read (bank₀.weak i)) d₀.pulseAmplitude (U.patch l)
      (U.patch_open l) (U.patch_pulse l) prior.smooth rawBudget.2.2.1 prior.first
      r₀ p s L μ τ (prev.trans baseSmall) win.pulse_nesting lPos lp sr rho.le tau.2
      (restrict_prefix_weighted oldGrade le_rfl sub ps prior.raw) rawBudget.2.2.2 c y inPatch j jJ
    rw [eqn]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b
  have «near»:actual ∘ (e₀.symm:E n→M) =ᶠ[𝓝 x] last:=by
    have reading:=chart.after.map_eq.eventuallyEq_of_mem ((U.patch_open l).mem_nhds inPatch)
    simpa only [actual,←rates,←pr] using reading
  change ‖μ⁻¹ • (_-_)‖≤factor*_
  rw [smul_sub,native_position_jet_congr_on_chart c y s j «near» (localReg.of_le boundOrder)]
  change ‖qjet last-qjet init‖ ≤ factor*fee
  have initialMap : (old 0).F = init := by simp only [old,ordinaryPrefix,FiniteInstallationFamily.start]
  rw [← initialMap]
  have total := prefix_jet_telescope (fun i => qjet (old i).F) (qjet last)
    (H l) (Hp l) factor circleStep pulseStepBound
  exact total.trans (mul_le_mul_of_nonneg_left (big l) factorNN)

theorem exists_original_preterminal_history_price {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      NativePrefixPayment U data bank F G t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  obtain ⟨H,hH,priced⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase
    J upper lower R P lowerPos initialMoney stageMoney
  refine ⟨H,hH,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win
  exact priced G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win

end PrefixProfilePrices

section OriginalTerminalCurvature

open Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.NativeCircleJets Installation.DonorGramJets Convergence.Smoothing
  Installation.PolarGap Installation.FirstJetClass GlobalEmbedding.NormalPolar

private theorem divided_window_curvature {Reg Lab Donor Copy:Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n₁ d N grade J:ℕ}
    (w:Window Reg Lab Donor Copy n₁ d N) {K Ω:Set (CriticalEmbedding.E n₁)}
    {invoice:MainPacket.Event Lab d→ℝ} (valid:w.Valid grade K Ω invoice)
    (F:CriticalEmbedding.E n₁→CriticalEmbedding.E N) (offset:CriticalEmbedding.E N)
    (same:EqOn F (fun x=>(w.old+w.Z) x-offset) w.domain)
    (bill:ℝ) (paid:JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill)
    (k:ℕ) (order:k+1≤J) (x:CriticalEmbedding.E n₁) (seen:x∈w.observations)
    (before:ContDiffAt ℝ (k+2:ℕ) w.old x) :
    ‖w.μ⁻¹ • (iteratedFDeriv ℝ (k+2) F x-iteratedFDeriv ℝ (k+2) w.old x)‖≤bill := by
  let delta:=w.μ⁻¹ • w.Z
  have here:=valid.openDomain.mem_nhds (valid.observed seen)
  have horder:k+2≤J+1:=by omega
  have sm:ContDiffAt ℝ (k+2:ℕ) delta x:=
    (paid.1.contDiffAt here).of_le (by exact_mod_cast horder)
  have «near»:F =ᶠ[𝓝 x] fun z=>w.old z+w.μ • delta z-offset:=by
    filter_upwards [same.eventuallyEq_of_mem here] with z eq
    simpa only [delta,Pi.add_apply,Pi.smul_apply,smul_smul,mul_inv_cancel₀ valid.μ_pos.ne',
      one_smul] using eq
  rw [added_profile_positive_jet w.old F delta offset w.μ k before sm «near»,
    smul_smul,inv_mul_cancel₀ valid.μ_pos.ne',one_smul]
  simpa only [nativeScale,one_pow,one_mul] using paid.2.2 (k+2) horder x seen

/-- The original graph, its entire prefix, and the terminal packet on the
same chart and scale. The graph is allowed to fix its base ceiling after
its amplitude is known. A single ratio ceiling pays every positive
derivative of the prefix, before the responding graph is chosen. -/
theorem original_prefix_window_before_chart_grade {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN:0 ≤ initPrice) (stageNN:0≤stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ (A τ:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (G:ℕ),J+1≤G → ∀ (target err column:ℝ),∀ (base:TerminalMetricBudget.Scale) (width:Fin m₀→TerminalMetricBudget.Scale) (p s:TerminalMetricBudget.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,history⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,(1+H)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro A τ t aSmall tSmall ratio rates bank F hF
  obtain ⟨cap,hcap,graph⟩:=initial_graph_normalized_jets F hF atlas.chart atlas.smoothChart
    U.initial U.initial_compact U.initial_target A aSmall.1 J
  refine ⟨cap,hcap,?_⟩
  intro G gJ target err column base width p s limited small ini fixed payGrade win μ pre i center Reg Lab Donor Copy _ _ _
    w K Ω invoice valid which old out offset same B bill z hz material k hk
  let coords : E n → M := (atlas.chart i).symm
  let native:=fun g:M→E (criticalDim n)=>nativePosition (g ∘ coords) center s
  let jet:=fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (k+2) g z
  have μpos:0<μ:=which ▸ valid.μ_pos
  have balance:(s:ℝ)*A=(base:ℝ)*μ:=by dsimp only [μ];rw [win.terminal_width];ring
  have buffered: center+(s:ℝ) • z∈U.initial i:=
    U.starts_inside i (U.patch_subset_domain i (Nat.zero_le _) material)
  have start:‖jet (native F)‖≤1:=graph base s μ limited (win.terminal_below_base.trans small)
    μpos balance i k hk center z buffered
  have move:=history G (by omega) A τ target err column t aSmall tSmall bank F base width p s
    small ini fixed win i center z material k hk
  have ratioPrice:τ*H≤1:=by
    have h:τ*(1+H)≤1:=by
      apply (le_div_iff₀ (by linarith : 0<1+H)).mp
      simpa only [one_div] using ratio
    nlinarith only [h,tSmall.1]
  have prefixJet:‖jet (native pre)-jet (native F)‖≤(if k=0 then H else 1):=by
    change ‖μ⁻¹ • _-μ⁻¹ • _‖≤_
    rw [←smul_sub]
    by_cases h:k=0
    · simpa only [if_pos h,one_mul] using move
    · rw [if_neg h]
      exact move.trans (by simpa only [if_neg h] using ratioPrice)
  have actual:ContDiffAt ℝ (k+2:ℕ) w.old z:=by
    rw [old]
    let x:=center+(s:ℝ) • z
    have targetHit:x∈(atlas.chart i).target:=U.patch_target i material
    have chart:ContDiffAt ℝ (k+2:ℕ) (pre ∘ coords) x:=
      ((((win.smooth_immersed (m₀+1)).1 (coords x)).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas (atlas.smoothChart i) targetHit)).contDiffAt).of_le (by simp)
    have affine:ContDiffAt ℝ (k+2:ℕ) (fun y:E n=>center+(s:ℝ) • y) z:=by
      have fixedCenter : ContDiffAt ℝ (k+2:ℕ) (fun _ : E n => center) z := contDiffAt_const
      have linearPart : ContDiffAt ℝ (k+2:ℕ) (id : E n → E n) z := contDiffAt_id
      exact fixedCenter.add (linearPart.const_smul (s:ℝ))
    exact ((chart.comp z affine).sub contDiffAt_const).const_smul ((s:ℝ)⁻¹)
  have terminal:=divided_window_curvature (J:=J+1) w valid out offset same B bill k (by omega) z hz actual
  rw [which,old,smul_sub] at terminal
  have triangle:‖jet out‖≤‖jet out-jet (native pre)‖+
      ‖jet (native pre)-jet (native F)‖+‖jet (native F)‖:=by
    calc ‖jet out‖=‖((jet out-jet (native pre))+(jet (native pre)-jet (native F)))+jet (native F)‖:=by
           apply congrArg norm;abel
         _≤_ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have final:‖jet out-jet (native pre)‖≤B:=terminal
  exact triangle.trans (by linarith only [final,prefixJet,start])


theorem original_prefix_window_curvature {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN:0 ≤ initPrice) (stageNN:0≤stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ G:ℕ,J+1≤G →
      ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (base:TerminalMetricBudget.Scale) (width:Fin m₀→TerminalMetricBudget.Scale) (p s:TerminalMetricBudget.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,ratio,hRatio,use⟩:=original_prefix_window_before_chart_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,ratio,hRatio,?_⟩
  intro G enough A τ target err column t aSmall tau ratioSmall rates bank F hF
  obtain ⟨cap,hcap,atBase⟩:=use A τ t aSmall tau ratioSmall rates bank F hF
  exact ⟨cap,hcap,atBase G enough target err column⟩

end OriginalTerminalCurvature

#print axioms exists_preterminal_pulse_increment_price_of_profiles
#print axioms exists_preterminal_circle_increment_price_of_profile
#print axioms exists_preterminal_pulse_increment_price
#print axioms exists_preterminal_circle_increment_price
#print axioms exists_original_preterminal_history_price_at_payment_grade
#print axioms exists_original_preterminal_history_price
#print axioms original_prefix_window_before_chart_grade
#print axioms original_prefix_window_curvature

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
