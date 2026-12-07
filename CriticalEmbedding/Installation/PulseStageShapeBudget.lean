import CriticalEmbedding.Installation.PulseStageMetricBudget
import CriticalEmbedding.Installation.NativeShapeJetIdentity
import CriticalEmbedding.Installation.NativeCircleProfilePrice
import CriticalEmbedding.Convergence.Smoothing.PhysicalTransport

/-! # The actual pulse shape update and its physical derivative budget

The same physical pulse supplies the new second fundamental form, the polar
transport and the raw derivative class used by the next finite stage.
Quantitative constants are fixed before the map, material data and widths.
-/
noncomputable section
open Filter Set Metric GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators InnerProductSpace
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.NativeShapeJetIdentity
open CriticalEmbedding.Installation.PulseStageMetricBudget
open CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.PulseStageShapeBudget

section JointPulseHessian

open Filter Set Metric NativeCircleJets NativeAccelerationJets DonorGramJets
open NativeCircleAcceleration PulseStageMetricBudget PulsePrimitive PulseCompanion

variable {phD phN : ℕ}
local notation "Xₕ" => E phD
local notation "Vₕ" => E phN
local notation "Hessₕ" => Xₕ →L[ℝ] Xₕ →L[ℝ] Vₕ

private theorem ph_map {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : U →L[ℝ] W) (hL : ‖L‖ ≤ 1)
    {O S : Set Xₕ} (hO : IsOpen O) (hS : S ⊆ O) {j : ℕ} {f : Xₕ → U} {A : ℝ}
    (hf : JetBudget j nativeScale O S f A) : JetBudget j nativeScale O S (L ∘ f) A := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, hf.2.1, ?_⟩
  intro k hk x hx
  have h := L.norm_iteratedFDeriv_comp_left (hf.1.contDiffAt (hO.mem_nhds (hS hx)))
    (by exact_mod_cast hk : (k:ℕ∞ω) ≤ j)
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_of_le_one_left (norm_nonneg _) hL))
    (pow_nonneg nativeScale.property.le _)).trans (hf.2.2 k hk x hx)

private theorem ph_congr {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {O S : Set Xₕ} (hO : IsOpen O) (hS : S ⊆ O) {j : ℕ} {f g : Xₕ → U} {A : ℝ}
    (eq : EqOn f g O) (hg : JetBudget j nativeScale O S g A) : JetBudget j nativeScale O S f A := by
  refine ⟨hg.1.congr (fun _ hx => eq hx), hg.2.1, ?_⟩
  intro k hk x hx
  rw [((eq.eventuallyEq_of_mem (hO.mem_nhds (hS hx))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact hg.2.2 k hk x hx

private theorem ph_eval {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {O S : Set Xₕ} (hO : IsOpen O) (hS : S ⊆ O) {j : ℕ}
    {f : Xₕ → Xₕ →L[ℝ] U} {A : ℝ} (hf : JetBudget j nativeScale O S f A)
    (v : Xₕ) (hv : ‖v‖ ≤ 1) : JetBudget j nativeScale O S (fun y => f y v) A := by
  refine ⟨hf.1.clm_apply contDiffOn_const, hf.2.1, ?_⟩
  intro k hk x hx
  have h := norm_iteratedFDeriv_clm_apply_const (c:=v) (hf.1.contDiffAt (hO.mem_nhds (hS hx)))
    (by exact_mod_cast hk : (k:ℕ∞ω) ≤ j)
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_of_le_one_left (norm_nonneg _) hv))
    (pow_nonneg nativeScale.property.le _)).trans (hf.2.2 k hk x hx)

private theorem ph_deriv_budget {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {O S : Set Xₕ} (hO : IsOpen O) {j : ℕ} {f : Xₕ → U} {A : ℝ}
    (hf : JetBudget (j+1) nativeScale O S f A) : JetBudget j nativeScale O S (fderiv ℝ f) A := by
  refine ⟨hf.1.fderiv_of_isOpen hO (by simp),hf.2.1,?_⟩
  intro k hk x hx
  simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using
    hf.2.2 (k+1) (by omega) x hx

private theorem ph_hessian_eval {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : Xₕ → U) (x v w : Xₕ) (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = hessian f x v w := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

/-- Differentiate the two ordered first-slot readings before cancelling the pure angular term. -/
private theorem ph_hessian_slot {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : U × ℝ → W) (u : Xₕ → U) (θ : Xₕ → ℝ) (O : Set Xₕ) (hO : IsOpen O)
    (hf : ContDiff ℝ ∞ f) (hu : ContDiffOn ℝ ∞ u O) (hθ : ContDiffOn ℝ ∞ θ O)
    (x v w : Xₕ) (hx : x ∈ O) :
    let q := fun y => (u y,θ y)
    let G := fun z : U × ℝ => fderiv ℝ f z (0,1)
    let slow := materialPart f u θ
    hessian (f ∘ q) x v w -
        (fderiv ℝ θ x v) • ((fderiv ℝ θ x w) • (fderiv ℝ G (q x) (0,1))) =
      fderiv ℝ (fun y => slow y w) x v + hessian θ x v w • G (q x) +
        (fderiv ℝ θ x w) • materialPart G u θ x v := by
  intro q G slow
  have rG : ContDiff ℝ ∞ G := (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have rq : ContDiffOn ℝ ∞ q O := hu.prodMk hθ
  have rjoint := hf.comp_contDiffOn rq
  have rangle := hθ.fderiv_of_isOpen hO (m:=∞) (by simp)
  have rslow : ContDiffOn ℝ ∞ slow O :=
    (((hf.fderiv_right (m:=∞) (by simp)).comp_contDiffOn rq).clm_comp contDiffOn_const).clm_comp
      (hu.fderiv_of_isOpen hO (m:=∞) (by simp))
  have hs := joint_chain_on f hf u θ O hO hu hθ
  have hg := joint_chain_on G rG u θ O hO hu hθ hx
  have near : (fun y => fderiv ℝ (f ∘ q) y w) =ᶠ[𝓝 x]
      (fun y => slow y w) + (fun y => (fderiv ℝ θ y w) • G (q y)) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact congrArg (fun L : Xₕ →L[ℝ] W => L w) (hs hy)
  have hj := ((rjoint.fderiv_of_isOpen hO (m:=∞) (by simp)).contDiffAt
    (hO.mem_nhds hx)).differentiableAt (by simp)
  have hkw := ((rangle.clm_apply (g:=fun _ => w) contDiffOn_const).contDiffAt
    (hO.mem_nhds hx)).differentiableAt (by simp)
  have hs' := ((rslow.clm_apply (g:=fun _ => w) contDiffOn_const).contDiffAt
    (hO.mem_nhds hx)).differentiableAt (by simp)
  have hG' : DifferentiableAt ℝ (fun y => G (q y)) x :=
    ((rG.comp_contDiffOn rq).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hprod : DifferentiableAt ℝ (fun y => (fderiv ℝ θ y w) • G (q y)) x :=
    hkw.smul hG'
  have dG : fderiv ℝ (fun y => G (q y)) x v =
      materialPart G u θ x v + (fderiv ℝ θ x v) • (fderiv ℝ G (q x) (0,1)) :=
    congrArg (fun L : Xₕ →L[ℝ] W => L v) hg
  rw [← ph_hessian_eval _ _ _ _ hj, near.fderiv_eq, fderiv_add hs' hprod,
    fderiv_fun_smul hkw hG']
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, dG, smul_add,
    ph_hessian_eval θ x v w ((rangle.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))]
  rw [smul_comm (fderiv ℝ θ x w) (fderiv ℝ θ x v)]
  abel

private theorem ph_normal_vertical₂ (m : ℕ) (p : Vₕ) (weights : Fin m → ℝ) (v : Fin m → Vₕ)
    (b : ℝ) (l : Vₕ) (θ : ℝ) (hw : ∑ i, weights i = 1) :
    let z : Materials Vₕ m := ((p,weights,(fun i => weights i • v i),b),l)
    let G := fun x : Materials Vₕ m × ℝ => fderiv ℝ jointPosition x (0,1)
    (fderiv ℝ G (z,θ) (0,1)).1 = b • PulseWindowAcceleration.acceleration p weights v θ := by
  intro z G
  let k := PulseWindowAcceleration.acceleration p weights v
  have rG : ContDiff ℝ ∞ G :=
    ((jointPosition_smooth (jD:=phN) m).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have both := (rG.differentiable (by simp) (z,θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ z).prodMk (hasDerivAt_id θ))
  have lift := (ContinuousLinearMap.fst ℝ Vₕ Vₕ).hasFDerivAt.comp_hasDerivAt θ both
  change HasDerivAt (fun t : ℝ => (G (z,t)).1) ((fderiv ℝ G (z,θ) (0,1)).1) θ at lift
  have eq : (fun t : ℝ => (G (z,t)).1) = fun t => b • periodicPrimitive (2*Real.pi) k t := by
    funext t
    exact congrArg Prod.fst (vertical_velocity p weights v b l t hw)
  rw [eq] at lift
  have hk := (PulseWindowAcceleration.acceleration_smooth p weights v).continuous
  have hp := PulseWindowAcceleration.acceleration_periodic p weights v
  have hm : periodMean (2*Real.pi) k = 0 :=
    PulseWindowAcceleration.acceleration_mean_zero p weights v hw
  have real := (periodicPrimitive_hasDerivAt (2*Real.pi) (by positivity) k hk hp θ).const_smul b
  change HasDerivAt (fun t => b • periodicPrimitive (2*Real.pi) k t)
    (b • (k θ - periodMean (2*Real.pi) k)) θ at real
  rw [hm, sub_zero] at real
  exact lift.unique real

private theorem exists_pulse_hessian_prices (J m : ℕ) (ψ : Xₕ → ℝ) (K Ω : Set Xₕ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ H > (0:ℝ), ∀ (F p : Xₕ → Vₕ) (weights : Fin m → Xₕ → ℝ) (v : Fin m → Xₕ → Vₕ)
      (b : Xₕ → ℝ) (c : Xₕ) (s r : Scale) (O S : Set Xₕ),
      let pt := fun y : Xₕ => c+(s:ℝ) • y
      let raw : Xₕ → PulseProfileBudget.Raw Vₕ m := fun x =>
        (p x,(fun i => weights i x),(fun i => weights i x • v i x),b x)
      let k := pulseAcceleration p weights v
      let θ := nativePhase ψ c s
      let Z := fun y => b (pt y) • twicePrimitive (2*Real.pi) (fun τ => k (pt y,τ)) (θ y)
      let Y := fun y => tangentProfile (2*Real.pi) (fun τ => k (pt y,τ)) (b (pt y)) (θ y) •
        TangentPrimitive.coefficient F (fderiv ℝ ψ) (pt y)
      let purchase := fun y => let ξ := fderiv ℝ ψ (pt y)
        ξ.smulRight (ξ.smulRight (b (pt y) • k (pt y,θ y)))
      IsOpen O → S ⊆ O → MapsTo pt O Ω → MapsTo pt S K → (s:ℝ)≤r → (r:ℝ)≤1 →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+2) r (pt '' S) (fderiv ℝ F) R →
      WeightedJetBound (J+2) r (pt '' S) raw R → (∀ y ∈ O, ∑ i, weights i (pt y)=1) →
      ContDiffOn ℝ ∞ Z O ∧ ContDiffOn ℝ ∞ Y O ∧ JetBudget (J+2) nativeScale O S Z H ∧
      JetBudget (J+2) nativeScale O S Y H ∧
      JetBudget J nativeScale O S (fun y => fderiv ℝ (fderiv ℝ Z) y - purchase y) (H*((s:ℝ)/r)) ∧
      JetBudget J nativeScale O S (fderiv ℝ (fderiv ℝ Y)) H := by
  classical
  let f := jointPosition («V»:=Vₕ) (m:=m)
  let G := fun z : Materials Vₕ m × ℝ => fderiv ℝ f z (0,1)
  let A := fun z : Materials Vₕ m × ℝ =>
    (fderiv ℝ G z).comp (ContinuousLinearMap.inl ℝ (Materials Vₕ m) ℝ)
  have rf : ContDiff ℝ ∞ f := jointPosition_smooth m
  have rG : ContDiff ℝ ∞ G := (rf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have rA : ContDiff ℝ ∞ A := (rG.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const
  have perF := jointDeriv_periodic f (2*Real.pi) (jointPosition_periodic m)
  have perG (z : Materials Vₕ m) : Function.Periodic (fun τ => G (z,τ)) (2*Real.pi) :=
    fun τ => congrArg (fun L : (Materials Vₕ m × ℝ) →L[ℝ] (Vₕ × Vₕ) => L (0,1)) (perF z τ)
  have perDG := jointDeriv_periodic G (2*Real.pi) perG
  have perA (z : Materials Vₕ m) : Function.Periodic (fun τ => A (z,τ)) (2*Real.pi) :=
    fun τ => congrArg (fun L : (Materials Vₕ m × ℝ) →L[ℝ] (Vₕ × Vₕ) =>
      L.comp (ContinuousLinearMap.inl ℝ (Materials Vₕ m) ℝ)) (perDG z τ)
  obtain ⟨M,hM,matPrice⟩ := exists_material_lift_price (n:=phD) (N:=phN)
    (J+1) m ψ K Ω hK hΩ hKΩ hψ B a R ha hR
  obtain ⟨P,hP,priceP⟩ := exists_joint_prices (jD:=phN) (J+1) m ψ K Ω hK hΩ hKΩ hψ M hM.le
  obtain ⟨U,hU,priceG⟩ := buy_joint_reading (J:=J) G rG perG ψ K Ω hK hΩ hKΩ hψ M
  obtain ⟨V₁,hV₁,priceA⟩ := buy_joint_reading (J:=J) A rA perA ψ K Ω hK hΩ hKΩ hψ M
  obtain ⟨d,hd,phase⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds hK hΩ hKΩ ψ hψ
  let T := 1 + ∑ j ∈ Finset.range (J+3), d j
  have hsum : 0 ≤ ∑ j ∈ Finset.range (J+3), d j := Finset.sum_nonneg (fun j _ => hd j)
  have hT : 0<T := by dsimp only [T]; linarith
  have dd (j : ℕ) (hj : j ≤ J+2) (x : Xₕ) (hx : x∈K) : ‖iteratedFDeriv ℝ j ψ x‖ ≤ T := by
    have hj' := Finset.single_le_sum (s:=Finset.range (J+3)) (f:=d) (fun j _ => hd j)
      (Finset.mem_range.mpr (by omega : j<J+3))
    exact (phase _ _ hx).trans (by dsimp only [T]; linarith)
  let price := P + 2^J*T*U + 2^J*T*(2^J*V₁*M)
  let H := 1+2*P+price
  have price₀ : 0≤price := by dsimp only [price]; positivity
  have H₀ : 0<H := by dsimp only [H]; linarith
  have HP : 2*P≤H := by dsimp only [H]; linarith
  have HE : price≤H := by dsimp only [H]; linarith
  refine ⟨H,H₀,?_⟩
  intro F p weights v b c s r O S pt raw k θ Z Y purchase hO hSO maps obs hsr hr hF hraw reserve bF braw hw
  let mat := fun x => (raw x,TangentPrimitive.coefficient F (fderiv ℝ ψ) x)
  let u := mat ∘ pt
  let q := fun y => (u y,θ y)
  let joint := f ∘ q
  let slow := materialPart f u θ
  let fast := angularPart f u θ
  let t := (s:ℝ)/(r:ℝ)
  have ht : 0≤t := div_nonneg s.property.le r.property.le
  have ht₁ : t≤1 := (div_le_one r.property).2 hsr
  have hs₁ := hsr.trans hr
  have hst : (s:ℝ)≤t := (le_div_iff₀ r.property).2 (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr s.property.le)
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  obtain ⟨rmat,bmat⟩ := matPrice F raw c s r S obs hr hF hraw reserve bF braw
  have ru : ContDiffOn ℝ ∞ u O := rmat.comp aff.contDiffOn maps
  have rθ : ContDiffOn ℝ ∞ θ O := (hψ.comp aff.contDiffOn maps).const_smul _
  have rq : ContDiffOn ℝ ∞ q O := ru.prodMk rθ
  have rjoint : ContDiffOn ℝ ∞ joint O := rf.comp_contDiffOn rq
  obtain ⟨bjoint,bslow,bfast,decompose⟩ := priceP c s r O S mat hO hSO maps obs hsr hr rmat bmat
  have bjoint' : JetBudget (J+1) nativeScale O S (fderiv ℝ joint) (2*P) :=
    ph_congr hO hSO decompose ((JetBudget.add hO hSO bslow bfast).le
      (by linarith [mul_le_of_le_one_right hP.le ht₁]))
  have full : JetBudget (J+2) nativeScale O S joint (2*P) := by
    refine ⟨rjoint.of_le (by simp),by positivity,?_⟩
    intro j hj x hx
    cases j with
    | zero => exact (bjoint.2.2 0 (Nat.zero_le _) x hx).trans (by linarith)
    | succ j =>
      simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using
        bjoint'.2.2 j (by omega) x hx
  let L := ContinuousLinearMap.fst ℝ Vₕ Vₕ
  let L₂ := ContinuousLinearMap.snd ℝ Vₕ Vₕ
  have actual (x : Xₕ) : joint x = (Z x,Y x) := by
    dsimp only [joint,f,Function.comp_apply,q,u,mat,raw,jointPosition]
    rw [PulseProfileBudget.fields_actual] <;> rfl
  have eqZ : Z = L ∘ joint := funext (fun x => (congrArg Prod.fst (actual x)).symm)
  have eqY : Y = L₂ ∘ joint := funext (fun x => (congrArg Prod.snd (actual x)).symm)
  have rZ : ContDiffOn ℝ ∞ Z O := by rw [eqZ]; exact L.contDiff.comp_contDiffOn rjoint
  have rY : ContDiffOn ℝ ∞ Y O := by rw [eqY]; exact L₂.contDiff.comp_contDiffOn rjoint
  have bz : JetBudget (J+2) nativeScale O S Z H := by
    rw [eqZ]
    exact (ph_map L (ContinuousLinearMap.norm_fst_le _ _ _) hO hSO full).le HP
  have by' : JetBudget (J+2) nativeScale O S Y H := by
    rw [eqY]
    exact (ph_map L₂ (ContinuousLinearMap.norm_snd_le _ _ _) hO hSO full).le HP
  refine ⟨rZ,rY,bz,by',?_, ph_deriv_budget hO (ph_deriv_budget hO by')⟩
  have lower : WeightedJetBound (J+1) r (pt '' S) mat M :=
    ⟨bmat.1,fun j hj => bmat.2 j (by omega)⟩
  have bG := priceG c s r O S mat maps obs hsr hr rmat lower
  have bA := priceA c s r O S mat maps obs hsr hr rmat lower
  have pos := NativeCircleJets.previous_width_positiveJets J S mat c s r hsr M hM.le
    (fun j hj y hy => bmat.2 (j+1) (by omega) _ ⟨y,hy,rfl⟩)
  have du : JetBudget J nativeScale O S (fderiv ℝ u) (t*M) := by
    refine ⟨(ru.fderiv_of_isOpen hO (m:=∞) (by simp)).of_le (by simp),pos.1,?_⟩
    intro j hj y hy
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv,u,pt,t,Function.comp_def]
      using pos.2 j hj y hy
  have slowG : JetBudget J nativeScale O S (materialPart G u θ) (2^J*V₁*(t*M)) :=
    JetBudget.bilinear hO hSO (ContinuousLinearMap.compL ℝ Xₕ (Materials Vₕ m) (Vₕ × Vₕ))
      (ContinuousLinearMap.norm_compL_le ℝ Xₕ (Materials Vₕ m) (Vₕ × Vₕ)) bA du
  have firstθ : positiveJets J S θ T := by
    refine ⟨hT.le,?_⟩
    intro j hj y hy
    rw [iteratedFDeriv_nativePhase_succ ψ c s j y ((hψ.contDiffAt
      (hΩ.mem_nhds (maps (hSO hy)))).of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (pow_nonneg s.property.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le hs₁)).trans
      (dd (j+1) (by omega) (pt y) (obs hy))
  have secondθ (j : ℕ) (hj : j≤J) (y : Xₕ) (hy : y∈S) :
      ‖iteratedFDeriv ℝ (j+2) θ y‖ ≤ t*T := by
    rw [iteratedFDeriv_nativePhase_succ ψ c s (j+1) y ((hψ.contDiffAt
      (hΩ.mem_nhds (maps (hSO hy)))).of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (pow_nonneg s.property.le _)]
    have hs' : (s:ℝ)^(j+1)≤t := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left s.property.le (pow_le_one₀ s.property.le hs₁)).trans hst
    exact mul_le_mul hs' (dd (j+2) (by omega) _ (obs hy)) (norm_nonneg _) ht
  let top := fun z : Materials Vₕ m × ℝ => fderiv ℝ G z (0,1)
  have rtop : ContDiff ℝ ∞ top := (rG.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have vertical (y : Xₕ) (hy : y ∈ O) : L (top (q y)) = b (pt y) • k (pt y,θ y) :=
    ph_normal_vertical₂ m (p (pt y)) (fun i => weights i (pt y)) (fun i => v i (pt y))
      (b (pt y)) (mat (pt y)).2 (θ y) (hw y hy)
  have xi (y : Xₕ) (hy : y∈O) : fderiv ℝ θ y = fderiv ℝ ψ (pt y) :=
    fderiv_nativePhase ψ c s y ((hψ.contDiffAt (hΩ.mem_nhds (maps hy))).differentiableAt (by simp))
  let Bp := fun y => (fderiv ℝ θ y).smulRight ((fderiv ℝ θ y).smulRight (L (top (q y))))
  have eqB : EqOn purchase Bp O := by
    intro y hy
    dsimp only [Bp,purchase]
    rw [vertical y hy,xi y hy]
  have rξ := rθ.fderiv_of_isOpen hO (m:=∞) (by simp)
  have rV := L.contDiff.comp_contDiffOn (rtop.comp_contDiffOn rq)
  have rBp : ContDiffOn ℝ ∞ Bp O := rξ.smulRight (rξ.smulRight rV)
  have rPurchase := rBp.congr (fun _ hx => eqB hx)
  have rH := (rZ.fderiv_of_isOpen hO (m:=∞) (by simp)).fderiv_of_isOpen hO (m:=∞) (by simp)
  let err := fun y => fderiv ℝ (fderiv ℝ Z) y - purchase y
  have reg : ContDiffOn ℝ J err O := (rH.sub rPurchase).of_le (by simp)
  refine ⟨reg,NativeRadialTensorJets.vector_tensor_jet_bound J O S hO hSO err reg (H*t)
    (mul_nonneg H₀.le ht) ?_⟩
  intro v₁ w₁ hv hw'
  let F₁ := fun y => fderiv ℝ (fun z => slow z w₁) y v₁
  let F₂ := fun y => hessian θ y v₁ w₁ • G (q y)
  let F₃ := fun y => fderiv ℝ θ y w₁ • materialPart G u θ y v₁
  have b₁ : JetBudget J nativeScale O S F₁ (P*t) :=
    ph_eval hO hSO (ph_deriv_budget hO (ph_eval hO hSO bslow w₁ hw')) v₁ hv
  have b₂ : JetBudget J nativeScale O S F₂ (2^J*(t*T)*U) :=
    JetBudget.smul hO hSO
      (hessian_slot_jets J O S hO hSO θ v₁ w₁ hv hw' (t*T) (mul_nonneg ht hT.le)
        (rθ.of_le (by simp)) secondθ) bG
  have b₃ : JetBudget J nativeScale O S F₃ (2^J*T*(2^J*V₁*(t*M))) :=
    JetBudget.smul hO hSO (first_slot_jets J O S hO hSO θ w₁ hw' T (rθ.of_le (by simp)) firstθ)
      (ph_eval hO hSO slowG v₁ hv)
  have sumPrice : JetBudget J nativeScale O S (L ∘ (F₁+F₂+F₃)) (price*t) := by
    apply (ph_map L (ContinuousLinearMap.norm_fst_le _ _ _) hO hSO
      (JetBudget.add hO hSO (JetBudget.add hO hSO b₁ b₂) b₃)).le
    exact le_of_eq (by dsimp only [price]; ring)
  apply (ph_congr hO hSO (f:=fun y => err y v₁ w₁) (g:=L ∘ (F₁+F₂+F₃)) ?_
    (sumPrice.le (mul_le_mul_of_nonneg_right HE ht))).2
  intro y hy
  have rj := rjoint.contDiffAt (hO.mem_nhds hy)
  have expr := congrArg (fun C => C ![v₁,w₁]) (L.iteratedFDeriv_comp_left rj (by simp : (2:ℕ∞ω)≤∞))
  have slot : hessian Z y v₁ w₁ = L (hessian joint y v₁ w₁) := by
    rw [eqZ]
    change iteratedFDeriv ℝ 2 (L ∘ joint) y ![v₁,w₁] =
      L (iteratedFDeriv ℝ 2 joint y ![v₁,w₁]) at expr
    simpa [hessian,iteratedFDeriv_two_apply] using expr
  have actualSlot := ph_hessian_slot f u θ O hO rf ru rθ y v₁ w₁ hy
  change hessian Z y v₁ w₁ - purchase y v₁ w₁ = L ((F₁ y+F₂ y)+F₃ y)
  rw [slot, eqB hy]
  change L (hessian joint y v₁ w₁) -
    (fderiv ℝ θ y v₁) • ((fderiv ℝ θ y w₁) • L (top (q y))) = _
  simpa only [map_sub,map_smul] using congrArg L actualSlot

end JointPulseHessian

section PulseInputBudgets

open Set Filter NativeAccelerationJets DonorGramJets
open scoped ContDiff Topology

variable {pin pout : ℕ}
local notation "Xᵢ" => E pin
local notation "Vᵢ" => E pout
local notation "Hᵢ" => Xᵢ →L[ℝ] Xᵢ →L[ℝ] Vᵢ

private theorem pulse_pull_width {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {Ω O S : Set Xᵢ} (c : Xᵢ) (s r : {z : ℝ // 0 < z}) (hsr : (s:ℝ) ≤ r)
    (hmap : MapsTo (fun y : Xᵢ => c+(s:ℝ) • y) O Ω) {f : Xᵢ → G} {R : ℝ}
    (hf : JetBudget k r Ω ((fun y : Xᵢ => c+(s:ℝ) • y) '' S) f R) :
    JetBudget k nativeScale O S (f ∘ fun y => c+(s:ℝ) • y) R := by
  have affine : ContDiff ℝ k (fun y : Xᵢ => c+(s:ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  refine ⟨hf.1.comp affine.contDiffOn hmap, hf.2.1, ?_⟩
  intro j hj y hy
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at scale
  change (1:ℝ)^j * ‖iteratedFDeriv ℝ j (fun z => f (c+(s:ℝ) • z)) y‖ ≤ R
  rw [one_pow, one_mul, scale, norm_smul, Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr j) (norm_nonneg _)).trans
    (hf.2.2 j hj _ ⟨y,hy,rfl⟩)

/-- Derivative prices at the pulse scale from the previous physical map and the two
actual positions. The old Hessian carries the previous physical width. -/
private theorem pulse_input_budgets (J : ℕ) (Ω O S : Set Xᵢ)
    (hΩ : IsOpen Ω) (hO : IsOpen O) (hSO : S ⊆ O) (F : Xᵢ → Vᵢ) (c : Xᵢ)
    (s r : {z : ℝ // 0 < z}) (hsr : (s:ℝ) ≤ r)
    (hmap : MapsTo (fun y : Xᵢ => c+(s:ℝ) • y) O Ω)
    (R H E₀ e μ : ℝ) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (Z Y : Xᵢ → Vᵢ) (err : Xᵢ → Hᵢ) (hF : ContDiffOn ℝ ∞ F Ω)
    (bDF : WeightedJetBound (J+1) r ((fun y : Xᵢ => c+(s:ℝ) • y) '' S) (fderiv ℝ F) R)
    (bZ : JetBudget (J+2) nativeScale O S Z H) (bY : JetBudget (J+2) nativeScale O S Y H)
    (bErr : JetBudget J r Ω ((fun y : Xᵢ => c+(s:ℝ) • y) '' S) err (E₀*e)) :
    let pt := fun y : Xᵢ => c+(s:ℝ) • y
    JetBudget (J+1) nativeScale O S (fderiv ℝ (nativePosition F c s)) R ∧
    JetBudget (J+1) nativeScale O S (fderiv ℝ (Z+μ • Y)) (2*H) ∧
    JetBudget J nativeScale O S ((r:ℝ) • (fderiv ℝ (fderiv ℝ F) ∘ pt)) R ∧
    JetBudget J nativeScale O S (err ∘ pt) (E₀*e) := by
  intro pt
  have affine : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have regDF : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have regDD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ F)) Ω :=
    regDF.fderiv_of_isOpen hΩ (by simp)
  have bPullDF := pulse_pull_width (k:=J+1) c s r hsr hmap
    (f:=fderiv ℝ F) (S:=S) ⟨regDF.of_le (by simp),bDF⟩
  have first : EqOn (fderiv ℝ (nativePosition F c s)) (fderiv ℝ F ∘ pt) O := by
    intro y hy
    exact CriticalEmbedding.Convergence.Smoothing.nativePosition_fderiv F c s y
      ((hF.contDiffAt (hΩ.mem_nhds (hmap hy))).differentiableAt (by simp))
  have amp := JetBudget.const_smul hO hSO μ bY
  have bU := JetBudget.add hO hSO bZ amp
  have bTwo : JetBudget (J+2) nativeScale O S (Z+μ • Y) (2*H) := by
    apply bU.le
    rw [abs_of_nonneg hμ, two_mul]
    exact add_le_add_right (mul_le_of_le_one_left bY.2.1 hμ₁) _
  have rawOld (j : ℕ) (hj : j ≤ J+1) (y : Xᵢ) (hy : y ∈ S) :
      (r:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) F (pt y)‖ ≤ R := by
    simpa only [norm_iteratedFDeriv_fderiv] using bDF.2 j hj (pt y) ⟨y,hy,rfl⟩
  obtain ⟨_, _, _, hessianSample⟩ := NativeTangentialLeakageJets.old_physical_budgets
    J F c s r hsr S Ω hΩ R bDF.1 hF (fun y hy => hmap (hSO hy)) rawOld
  have hessianReg : ContDiffOn ℝ ∞ ((r:ℝ) • (fderiv ℝ (fderiv ℝ F) ∘ pt)) O :=
    (regDD.comp affine.contDiffOn hmap).const_smul (r:ℝ)
  exact ⟨ph_congr hO hSO first bPullDF, ph_deriv_budget (j:=J+1) hO bTwo,
    ⟨hessianReg.of_le (by simp),hessianSample⟩, pulse_pull_width c s r hsr hmap bErr⟩

end PulseInputBudgets

section PhysicalPulseHessian

open Filter Set PulseStageMetricBudget PulsePrimitive PulseCompanion

variable {pxN pxV m : ℕ}
local notation "Xₚ" => E pxN
local notation "Vₚ" => E pxV

/-- Recenter the real physical pulse, and move its two derivatives back through
the same affine chart. Both second derivative slots remain independent. -/
private theorem pulse_physical_jets (F p : Xₚ → Vₚ) (weights : Fin m → Xₚ → ℝ)
    (v : Fin m → Xₚ → Vₚ) (b ψ : Xₚ → ℝ) (c : Xₚ) (s : Scale) (μ : ℝ) (Ω O : Set Xₚ) :
    let pt := fun y : Xₚ => c+(s:ℝ) • y
    let k := pulseAcceleration p weights v
    let θ := nativePhase ψ c s
    let Z := fun y => b (pt y) • twicePrimitive (2*Real.pi) (fun τ => k (pt y,τ)) (θ y)
    let Y := fun y => tangentProfile (2*Real.pi) (fun τ => k (pt y,τ)) (b (pt y)) (θ y) •
      TangentPrimitive.coefficient F (fderiv ℝ ψ) (pt y)
    let P := nativePosition F c s
    let U := Z + μ • Y
    let Q := P + μ • U
    let next := PulsePhysicalStage.physicalMap F (2*Real.pi) k b ψ s μ
    IsOpen Ω → IsOpen O → MapsTo pt O Ω → ContDiffOn ℝ ∞ F Ω →
    ContDiffOn ℝ ∞ Z O → ContDiffOn ℝ ∞ Y O →
    PulsePhysicalStage.localMap F (2*Real.pi) k b ψ c s μ = Q ∧
    nativePosition next c s = (fun y => Q y-Q 0) ∧
    ContDiffOn ℝ ∞ Q O ∧ ContDiffOn ℝ ∞ next (pt '' O) ∧
    ∀ y ∈ O, fderiv ℝ next (pt y) = fderiv ℝ Q y ∧
      (s:ℝ) • fderiv ℝ (fderiv ℝ next) (pt y) =
        (s:ℝ) • fderiv ℝ (fderiv ℝ F) (pt y) + μ • fderiv ℝ (fderiv ℝ U) y := by
  intro pt k θ Z Y P U Q next hΩ hO hmap hF hZ hY
  let period := 2*Real.pi
  let localK := fun q : Xₚ × ℝ => k (pt q.1,q.2)
  let localB := fun y => b (pt y)
  have normal : PulseStage.normalPosition period localK localB θ = Z := rfl
  have tangent : PulseMetric.tangentPosition P period localK localB θ = Y := by
    funext y
    change tangentProfile period (fun t => k (pt y,t)) (b (pt y)) (θ y) •
      TangentPrimitive.coefficient (nativePosition F c s) (fderiv ℝ (nativePhase ψ c s)) y = _
    rw [PulsePhysicalStage.dual_coefficient_matches]
  have localEq : PulsePhysicalStage.localMap F period k b ψ c s μ = Q := by
    change P + μ • PulseStage.normalPosition period localK localB θ +
      μ^2 • PulseMetric.tangentPosition P period localK localB θ = Q
    rw [normal,tangent]
    simp only [Q,U,smul_add,smul_smul,pow_two,add_assoc]
  have centerEq : nativePosition next c s = (fun y => Q y - Q 0) := by
    change nativePosition (PulsePhysicalStage.physicalMap F period k b ψ s μ) c s = _
    rw [PulsePhysicalStage.native_new_center,localEq]
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have rP : ContDiffOn ℝ ∞ P O :=
    ((hF.comp aff.contDiffOn hmap).sub (contDiffOn_const (c:=F c))).const_smul ((s:ℝ)⁻¹)
  have rU : ContDiffOn ℝ ∞ U O := hZ.add (hY.const_smul μ)
  have rQ : ContDiffOn ℝ ∞ Q O := rP.add (rU.const_smul μ)
  let back := fun x : Xₚ => (s:ℝ)⁻¹ • (x-c)
  have rback : ContDiff ℝ ∞ back := (contDiff_id.sub contDiff_const).const_smul _
  have backpt (y : Xₚ) : back (pt y) = y := by
    simp [back,pt,smul_smul,s.property.ne']
  have ptback (x : Xₚ) : pt (back x) = x := by
    change c+(s:ℝ) • ((s:ℝ)⁻¹ • (x-c)) = x
    rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul] <;> abel
  have imageEq : pt '' O = back ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [Set.mem_preimage,backpt] using hy
    · intro hx
      exact ⟨back x,hx,ptback x⟩
  have imageOpen : IsOpen (pt '' O) := by
    rw [imageEq]
    exact hO.preimage rback.continuous
  have onto : MapsTo back (pt '' O) O := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [backpt] using hy
  have actual (y : Xₚ) : next (pt y) = F c+(s:ℝ) • Q y := by
    change PulsePhysicalStage.physicalMap F period k b ψ s μ (c+(s:ℝ) • y) = _
    rw [PulsePhysicalStage.physical_from_old_center,localEq]
  have rnext : ContDiffOn ℝ ∞ next (pt '' O) := by
    have smooth : ContDiffOn ℝ ∞ (fun x => F c + (s:ℝ) • Q (back x)) (pt '' O) :=
      contDiffOn_const.add ((rQ.comp rback.contDiffOn onto).const_smul _)
    apply smooth.congr
    rintro _ ⟨y,hy,rfl⟩
    simpa only [backpt] using actual y
  have dc : fderiv ℝ (nativePosition next c s) = fderiv ℝ Q := by
    rw [centerEq]
    funext y
    simp only [fderiv_sub_const]
  have dsum : EqOn (fderiv ℝ Q) (fderiv ℝ P + μ • fderiv ℝ U) O := by
    intro y hy
    have hp := (rP.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have hu := (rU.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    change fderiv ℝ (P+μ • U) y = _
    rw [fderiv_add hp (hu.const_smul μ),fderiv_const_smul hu] <;> rfl
  refine ⟨localEq,centerEq,rQ,rnext,?_⟩
  intro y hy
  have hn := rnext.contDiffAt (imageOpen.mem_nhds (show pt y ∈ pt '' O from ⟨y,hy,rfl⟩))
  have ho := hF.contDiffAt (hΩ.mem_nhds (hmap hy))
  constructor
  · exact (fderiv_nativePosition next c s y (hn.differentiableAt (by simp))).symm.trans
      (congrFun dc y)
  · have nH : fderiv ℝ (fderiv ℝ Q) y = (s:ℝ) • fderiv ℝ (fderiv ℝ next) (pt y) := by
      rw [← dc]
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b'
      exact native_hessian_apply next c s y a b' (hn.of_le (by simp))
    have oH : fderiv ℝ (fderiv ℝ P) y = (s:ℝ) • fderiv ℝ (fderiv ℝ F) (pt y) := by
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b'
      exact native_hessian_apply F c s y a b' (ho.of_le (by simp))
    have dp := ((rP.fderiv_of_isOpen hO (m:=∞) (by simp)).contDiffAt
      (hO.mem_nhds hy)).differentiableAt (by simp)
    have du := ((rU.fderiv_of_isOpen hO (m:=∞) (by simp)).contDiffAt
      (hO.mem_nhds hy)).differentiableAt (by simp)
    rw [← nH,(dsum.eventuallyEq_of_mem (hO.mem_nhds hy)).fderiv_eq,
      fderiv_add dp (du.const_smul μ),fderiv_const_smul du,oH]

end PhysicalPulseHessian

section PulsePolar

open Set Filter
open scoped Topology ContDiff
open GlobalEmbedding.NormalPolar
open CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativePolarDifferenceJets
open CriticalEmbedding.Installation.NativeTangentialLeakageJets

variable {pn pN : ℕ}
local notation "Xp" => EuclideanSpace ℝ (Fin pn)
local notation "Vp" => EuclideanSpace ℝ (Fin pN)
local notation "Ap" => Xp →L[ℝ] Vp
local notation "Ep" => Vp →L[ℝ] Vp
local notation "Hp" => Xp →L[ℝ] Xp →L[ℝ] Vp

/-- The whole-domain low gap supplies regularity. Derivative ceilings are only
needed at observations, where increasing their common price by one supplies
an open neighborhood for the two quantitative projection estimates. -/
private theorem exists_pulse_polar_prices (J : ℕ) (a M : ℝ) (ha : 0<a) (hM : 0≤M) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ μ : ℝ, 0<μ → μ≤η →
    ∀ (O S : Set Xp), IsOpen O → S ⊆ O → ∀ (f u : Xp → Vp),
    ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O →
    (∀ x ∈ O, ∀ v : Xp, a*‖v‖ ≤ ‖fderiv ℝ f x v‖) →
    (∀ x ∈ O, ‖μ • fderiv ℝ u x‖ < a/6) →
    WeightedJetBound (J+1) nativeScale S (fderiv ℝ f) M →
    WeightedJetBound (J+1) nativeScale S (fderiv ℝ u) M →
    let P := fun x => (firstJetNormal (fderiv ℝ f x)).starProjection
    let N := fun x => (firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection
    let T := fun x => actualPolarOperator (N x) (P x)
    ContDiffOn ℝ ∞ (N-T) O ∧ ContDiffOn ℝ ∞ N O ∧
    JetBudget J nativeScale O S (N-T) (K*μ) ∧ JetBudget J nativeScale O S N K := by
  classical
  let R := M+1
  have hR : 0<R := by dsimp only [R]; linarith
  obtain ⟨d,hd,δ,hδ,buyD⟩ := exists_projection_polar_difference_jets
    (n:=pn) (N:=pN) J a R ha hR.le
  obtain ⟨b,hb,buyN⟩ := NativeCircleProfilePrice.exists_new_normal_jets
    (n:=pn) (N:=pN) J a R ha hR.le
  let η := min δ (min 1 ((a/2)/R))
  let K := max d b
  have hη : 0<η := lt_min hδ (lt_min zero_lt_one (div_pos (half_pos ha) hR))
  have hK : 0<K := hd.trans_le (le_max_left _ _)
  refine ⟨η,hη,K,hK,?_⟩
  intro μ hμ hμη O S hO hSO f u hf hu hl hgap bf bu P N T
  let A := fderiv ℝ f
  let W := fderiv ℝ u
  let Nraw := fun x => (firstJetNormal (A x+μ • W x)).starProjection
  let Draw := fun x => projectionPolarDifference (A x,μ • W x)
  have hA : ContDiffOn ℝ ∞ A O := hf.fderiv_of_isOpen hO (by simp)
  have hW : ContDiffOn ℝ ∞ W O := hu.fderiv_of_isOpen hO (by simp)
  have hWμ : ContDiffOn ℝ ∞ (μ • W) O := hW.const_smul μ
  have hframes (x : Xp) (hx : x∈O) : fderiv ℝ (f+μ • u) x = A x+μ • W x := by
    have df := (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have du := (hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_add df (du.const_smul μ), fderiv_const_smul du]
  have N_eq : EqOn N Nraw O := fun x hx => congrArg (fun Z : Ap =>
    (firstJetNormal Z).starProjection) (hframes x hx)
  have D_eq : EqOn (N-T) Draw O := by
    intro x hx
    change N x-actualPolarOperator (N x) (P x) = projectionPolarDifference (A x,μ • W x)
    rw [N_eq hx,projectionPolarDifference_eq]
  have regP : ContDiffOn ℝ ∞ P O := fun x hx =>
    (UniformPolar.contDiffAt_normalProjection (A x) a ha (hl x hx)).comp_contDiffWithinAt x (hA x hx)
  have regN : ContDiffOn ℝ ∞ Nraw O := by
    intro x hx
    have tiny : (1:ℝ)*‖μ • W x‖ ≤ a/2 := by have hg := hgap x hx; dsimp only [W]; linarith
    have lower : ∀ v, (a/2)*‖v‖ ≤ ‖(A x+μ • W x) v‖ := by
      simpa only [one_smul] using perturbed_frame_lower (A x) (μ • W x) a 1 zero_le_one (hl x hx) tiny
    exact (UniformPolar.contDiffAt_normalProjection (A x+μ • W x) (a/2) (half_pos ha) lower
      ).comp_contDiffWithinAt x ((hA.add hWμ) x hx)
  have regR : ContDiffOn ℝ ∞ (fun x => UniformPolar.transportRemainder (A x,μ • W x)) O := by
    intro x hx
    have outer : ContDiffAt ℝ ∞ UniformPolar.transportRemainder (A x,μ • W x) :=
      UniformPolar.contDiffAt_transportRemainder (A x) (μ • W x) a ha
        (hl x hx) (hgap x hx).le
    have inner : ContDiffWithinAt ℝ ∞ (fun y : Xp => (A y,μ • W y)) O x := by
      simpa only [Pi.smul_apply] using (hA.prodMk hWμ) x hx
    exact outer.comp_contDiffWithinAt x inner
  have regD : ContDiffOn ℝ ∞ Draw O := (regN.sub regP).sub regR
  have hδμ : μ≤δ := hμη.trans (min_le_left _ _)
  have hμ1 : μ≤1 := hμη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμR : μ*R≤a/2 := (le_div_iff₀ hR).mp
    (hμη.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have sample (x : Xp) (hx : x∈S) :
      ∃ U : Set Xp, x∈U ∧
        JetBudget J nativeScale U U Draw (d*μ) ∧ JetBudget J nativeScale U U Nraw b := by
    have hxO := hSO hx
    have near (g : Xp → Ap) (hg : ContDiffOn ℝ ∞ g O)
        (bg : WeightedJetBound (J+1) nativeScale S g M) :
        ∀ᶠ y in 𝓝 x, ∀ k : Fin (J+2), ‖iteratedFDeriv ℝ k.val g y‖ ≤ R := by
      apply Filter.eventually_all.mpr
      intro k
      have hc : ContinuousAt (fun y => ‖iteratedFDeriv ℝ k.val g y‖) x :=
        ((hg.contDiffAt (hO.mem_nhds hxO)).continuousAt_iteratedFDeriv (k:=k.val) (by simp)).norm
      have bound : ‖iteratedFDeriv ℝ k.val g x‖ ≤ M := by
        simpa only [nativeScale,one_pow,one_mul] using bg.2 k.val (by have := k.isLt; omega) x hx
      have strict : ‖iteratedFDeriv ℝ k.val g x‖ < R := by dsimp only [R]; linarith
      have h : ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ k.val g y‖ < R := hc (Iio_mem_nhds strict)
      exact h.mono fun _ hy => hy.le
    let Z := {y : Xp | y∈O ∧ (∀ k : Fin (J+2), ‖iteratedFDeriv ℝ k.val A y‖ ≤ R) ∧
                              (∀ k : Fin (J+2), ‖iteratedFDeriv ℝ k.val W y‖ ≤ R)}
    have mem : Z ∈ 𝓝 x := by
      filter_upwards [hO.mem_nhds hxO, near A hA bf, near W hW bu] with y hy hya hyw
      exact ⟨hy,hya,hyw⟩
    let U := interior Z
    have hxU : x∈U := mem_interior_iff_mem_nhds.mpr mem
    have incl : U ⊆ O := fun y hy => (show y∈Z from interior_subset hy).1
    have aU : WeightedJetBound (J+1) nativeScale U A R := by
      refine ⟨hR.le,?_⟩
      intro j hj y hy
      simpa only [nativeScale,one_pow,one_mul] using
        (show y∈Z from interior_subset hy).2.1 ⟨j,by omega⟩
    have wU : WeightedJetBound (J+1) nativeScale U W R := by
      refine ⟨hR.le,?_⟩
      intro j hj y hy
      simpa only [nativeScale,one_pow,one_mul] using
        (show y∈Z from interior_subset hy).2.2 ⟨j,by omega⟩
    refine ⟨U,hxU,buyD μ hμ.le hδμ U isOpen_interior A W (hA.mono incl) (hW.mono incl)
      (fun y hy => hl y (incl hy)) aU wU,?_⟩
    exact buyN μ hμ.le hμ1 hμR U isOpen_interior A W (hA.mono incl) (hW.mono incl)
      (fun y hy => hl y (incl hy))
      ⟨hR.le,fun j hj y hy => aU.2 j (by omega) y hy⟩
      ⟨hR.le,fun j hj y hy => wU.2 j (by omega) y hy⟩
  have DN := regD.congr (fun x hx => D_eq hx)
  have NN := regN.congr (fun x hx => N_eq hx)
  refine ⟨DN, NN, ⟨DN.of_le (by simp),mul_nonneg hK.le hμ.le,?_⟩,
    ⟨NN.of_le (by simp),hK.le,?_⟩⟩
  · intro j hj x hx
    obtain ⟨U,hxU,paid,_⟩ := sample x hx
    rw [((D_eq.eventuallyEq_of_mem (hO.mem_nhds (hSO hx))).iteratedFDeriv ℝ j).eq_of_nhds]
    exact (paid.2.2 j hj x hxU).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
  · intro j hj x hx
    obtain ⟨U,hxU,_,paid⟩ := sample x hx
    rw [((N_eq.eventuallyEq_of_mem (hO.mem_nhds (hSO hx))).iteratedFDeriv ℝ j).eq_of_nhds]
    exact (paid.2.2 j hj x hxU).trans (le_max_right _ _)

/-- The rightmost factor of the ambient polar operator is the old projection. -/
private theorem pulse_polar_fix_old (N : Ep) (P : Submodule ℝ Vp) :
    (actualPolarOperator N P.starProjection).comp P.starProjection =
      actualPolarOperator N P.starProjection := by
  change actualPolarOperator N P.starProjection * P.starProjection = _
  unfold actualPolarOperator
  rw [mul_assoc _ P.starProjection P.starProjection, P.isIdempotentElem_starProjection]

/-- An algebraic identity of full two-slot tensors. H is the physical old
Hessian, B the pulse purchase, and U the complete unit displacement Hessian. -/
private theorem pulse_shape_four_terms (N T P : Ep) (hfix : T.comp P = T)
    (r s L : ℝ) (hr : 0<r) (hs : 0<s) (hL : 0<L) (H U B M : Hp) :
    (L*s)⁻¹ • postTensor N (s • H + (L*s) • U) - postTensor T (M+B) =
    (L*r)⁻¹ • postTensor (N-T) (r • H) +
      postTensor T (L⁻¹ • postTensor P H - M) + postTensor (N-T) B + postTensor N (U-B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have fix (z : Vp) : T (P z) = T z := congrArg (fun Z : Ep => Z z) hfix
  have cancel (v : ℝ) (hv : 0<v) : (L*v)⁻¹*v=L⁻¹ := by
    field_simp [hL.ne',hv.ne'] <;> ring
  change (L*s)⁻¹ • N (s • H v w + (L*s) • U v w) - T (M v w+B v w) =
    (L*r)⁻¹ • (N-T) (r • H v w) + T (L⁻¹ • P (H v w) - M v w) +
      (N-T) (B v w) + N (U v w-B v w)
  simp only [map_add,map_sub,map_smul,ContinuousLinearMap.sub_apply,smul_add,smul_sub,smul_smul,
    cancel s hs,cancel r hr,inv_mul_cancel₀ (mul_ne_zero hL.ne' hs.ne'),one_smul,fix]
  abel

end PulsePolar

section PulseFourBudget

open Set
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeTangentialLeakageJets

variable {fnDim fN : ℕ}
local notation "X₄" => EuclideanSpace ℝ (Fin fnDim)
local notation "V₄" => EuclideanSpace ℝ (Fin fN)
local notation "Op₄" => V₄ →L[ℝ] V₄
local notation "Hess₄" => X₄ →L[ℝ] X₄ →L[ℝ] V₄

private local instance fourSlotNorm : NormedAddCommGroup (X₄ →L[ℝ] V₄) := inferInstance
private local instance fourSlotSpace : NormedSpace ℝ (X₄ →L[ℝ] V₄) := inferInstance
private local instance fourTensorNorm : NormedAddCommGroup Hess₄ :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance fourTensorSpace : NormedSpace ℝ Hess₄ := inferInstance

private theorem pulse_four_price_le (G R H₀ E₀ t μ e : ℝ)
    (hG : 0 ≤ G) (hR : 0 ≤ R) (hH : 0 ≤ H₀) (hE : 0 ≤ E₀)
    (ht : 0 ≤ t) (hμ : 0 ≤ μ) (he : 0 ≤ e) :
    G*R*t + G*(2*E₀)*e + G*(2*H₀)*μ + G*H₀*(t+μ) ≤
      (1 + G*(R+2*E₀+3*H₀))*(e+t+μ) := by
  let C := 1 + G*(R+2*E₀+3*H₀)
  have ce : G*(2*E₀) ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg hG hR, mul_nonneg hG hH]
  have ct : G*(R+H₀) ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg hG hE, mul_nonneg hG hH]
  have cμ : G*(3*H₀) ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg hG hR, mul_nonneg hG hE]
  calc
    _ = G*(2*E₀)*e + G*(R+H₀)*t + G*(3*H₀)*μ := by ring
    _ ≤ C*e + C*t + C*μ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right ce he) (mul_le_mul_of_nonneg_right ct ht))
      (mul_le_mul_of_nonneg_right cμ hμ)
    _ = _ := by dsimp only [C]; ring

/-- Price the whole two-slot shape difference. The reciprocal old width in
the physical Hessian cancels against the true pulse slope in the polar gap. -/
private theorem exists_pulse_four_term_budget (J : ℕ) (K R H₀ E₀ : ℝ)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hH : 0 ≤ H₀) (hE : 0 ≤ E₀) :
    ∃ C > (0 : ℝ), ∀ (O S : Set X₄), IsOpen O → S ⊆ O →
      ∀ (L r s μ e : ℝ), 0 < L → 0 < r → 0 < s → μ = L*s → μ ≤ 1 → 0 ≤ e →
      ∀ (N T P : X₄ → Op₄) (H U B M : X₄ → Hess₄),
      (∀ x ∈ O, (T x).comp (P x) = T x) →
      JetBudget J nativeScale O S (N-T) (K*μ) →
      JetBudget J nativeScale O S N K →
      JetBudget J nativeScale O S (r • H) R →
      JetBudget J nativeScale O S (fun x => L⁻¹ • postTensor (P x) (H x) - M x) (E₀*e) →
      JetBudget J nativeScale O S B (2*H₀) →
      JetBudget J nativeScale O S (U-B) (H₀*(s/r+μ)) →
      JetBudget J nativeScale O S (fun x =>
        μ⁻¹ • postTensor (N x) (s • H x + μ • U x) - postTensor (T x) (M x + B x))
        (C*(e+s/r+μ)) := by
  let G := (2:ℝ)^J*K
  have hG : 0 ≤ G := mul_nonneg (pow_nonneg (by norm_num) _) hK
  refine ⟨1+G*(R+2*E₀+3*H₀), by positivity, ?_⟩
  intro O S hO hSO L r s μ e hL hr hs hscale hμ₁ he N T P H U B M hfix bD bN bH bE bB bU
  have hμ : 0 < μ := by rw [hscale]; exact mul_pos hL hs
  have ht : 0 ≤ s/r := div_nonneg hs.le hr.le
  have negD : JetBudget J nativeScale O S (-(N-T)) (K*μ) := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
      JetBudget.const_smul hO hSO (-1 : ℝ) bD
  have bT : JetBudget J nativeScale O S T (2*K) := by
    have sum := JetBudget.add hO hSO bN negD
    rw [show N + -(N-T) = T by abel] at sum
    exact JetBudget.le sum (by linarith [mul_le_mul_of_nonneg_left hμ₁ hK])

  let read (F : X₄ → Op₄) (Z : X₄ → Hess₄) := fun x => postTensor (F x) (Z x)
  have buy {F : X₄ → Op₄} {Z : X₄ → Hess₄} {a b : ℝ}
      (hF : JetBudget J nativeScale O S F a) (hZ : JetBudget J nativeScale O S Z b) :
      JetBudget J nativeScale O S (read F Z) ((2:ℝ)^J*a*b) :=
    JetBudget.bilinear hO hSO (postTensor (n:=fnDim) (N:=fN)) norm_postTensor_le hF hZ
  let E := fun x => L⁻¹ • postTensor (P x) (H x) - M x
  let first := (L*r)⁻¹ • read (N-T) (r • H)
  have firstCost : |(L*r)⁻¹| * ((2:ℝ)^J*(K*μ)*R) = G*R*(s/r) := by
    rw [abs_of_pos (inv_pos.mpr (mul_pos hL hr)), hscale]
    dsimp only [G]
    field_simp [hL.ne', hr.ne'] <;> ring
  have b₁ : JetBudget J nativeScale O S first (G*R*(s/r)) :=
    JetBudget.le (JetBudget.const_smul hO hSO (L*r)⁻¹ (buy bD bH)) firstCost.le
  have b₂ : JetBudget J nativeScale O S (read T E) (G*(2*E₀)*e) :=
    JetBudget.le (buy bT bE) (le_of_eq (by dsimp only [G]; ring))
  have b₃ : JetBudget J nativeScale O S (read (N-T) B) (G*(2*H₀)*μ) :=
    JetBudget.le (buy bD bB) (le_of_eq (by dsimp only [G]; ring))
  have b₄ : JetBudget J nativeScale O S (read N (U-B)) (G*H₀*(s/r+μ)) :=
    JetBudget.le (buy bN bU) (le_of_eq (by dsimp only [G]; ring))
  let rhs := first + read T E + read (N-T) B + read N (U-B)
  have paid : JetBudget J nativeScale O S rhs ((1 + G*(R+2*E₀+3*H₀))*(e+s/r+μ)) :=
    JetBudget.le (JetBudget.add hO hSO (JetBudget.add hO hSO
      (JetBudget.add hO hSO b₁ b₂) b₃) b₄)
      (pulse_four_price_le G R H₀ E₀ (s/r) μ e hG hR hH hE ht hμ.le he)
  let lhs := fun x => μ⁻¹ • postTensor (N x) (s • H x + μ • U x) -
    postTensor (T x) (M x + B x)
  have eq : EqOn lhs rhs O := by
    intro x hx
    dsimp only [lhs, rhs, first, read, E, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [hscale]
    exact pulse_shape_four_terms (N x) (T x) (P x) (hfix x hx) r s L hr hs hL
      (H x) (U x) (B x) (M x)
  change JetBudget J nativeScale O S lhs _
  refine ⟨paid.1.congr (fun _ hx => eq hx), paid.2.1, ?_⟩
  intro j hj x hx
  have germ := eq.eventuallyEq_of_mem (hO.mem_nhds (hSO hx))
  rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj x hx

end PulseFourBudget

section PulseRemainderBudgets

open Set
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets

variable {rn rN : ℕ}
local notation "Xᵣ" => EuclideanSpace ℝ (Fin rn)
local notation "Vᵣ" => EuclideanSpace ℝ (Fin rN)
local notation "Hessᵣ" => Xᵣ →L[ℝ] Xᵣ →L[ℝ] Vᵣ

private local instance remainderSlotNorm : NormedAddCommGroup (Xᵣ →L[ℝ] Vᵣ) := inferInstance
private local instance remainderSlotSpace : NormedSpace ℝ (Xᵣ →L[ℝ] Vᵣ) := inferInstance
private local instance remainderTensorNorm : NormedAddCommGroup Hessᵣ :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance remainderTensorSpace : NormedSpace ℝ Hessᵣ := inferInstance

private theorem pulse_remainder_budgets (J : ℕ) (O S : Set Xᵣ) (hO : IsOpen O) (hSO : S ⊆ O)
    (μ t H : ℝ) (hμ : 0 ≤ μ) (ht1 : t ≤ 1) (hH : 0 ≤ H)
    (Z Y : Xᵣ → Vᵣ) (B : Xᵣ → Hessᵣ)
    (hZ : JetBudget (J+2) nativeScale O S Z H)
    (hY : JetBudget (J+2) nativeScale O S Y H)
    (hrem : JetBudget J nativeScale O S (fun x => fderiv ℝ (fderiv ℝ Z) x - B x) (H*t))
    (hdY : JetBudget J nativeScale O S (fderiv ℝ (fderiv ℝ Y)) H) :
    JetBudget J nativeScale O S B (2*H) ∧
    JetBudget J nativeScale O S (fun x => fderiv ℝ (fderiv ℝ (Z + μ • Y)) x - B x)
      (H*(t+μ)) := by
  have z₁ := ph_deriv_budget (j:=J+1) hO hZ
  have y₁ := ph_deriv_budget (j:=J+1) hO hY
  have z₂ := ph_deriv_budget (j:=J) hO z₁
  let rem := fun x => fderiv ℝ (fderiv ℝ Z) x - B x
  have neg : JetBudget J nativeScale O S (-rem) (H*t) := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
      JetBudget.const_smul hO hSO (-1:ℝ) hrem
  constructor
  · have recover : fderiv ℝ (fderiv ℝ Z) + -rem = B := by
      funext x
      change fderiv ℝ (fderiv ℝ Z) x + -(fderiv ℝ (fderiv ℝ Z) x - B x) = B x
      abel
    have both := JetBudget.add hO hSO z₂ neg
    rw [recover] at both
    exact JetBudget.le both (by linarith [mul_le_mul_of_nonneg_left ht1 hH])
  · have scaled : JetBudget J nativeScale O S (μ • fderiv ℝ (fderiv ℝ Y)) (μ*H) := by
      simpa only [abs_of_nonneg hμ] using JetBudget.const_smul hO hSO μ hdY
    have sum : JetBudget J nativeScale O S (rem + μ • fderiv ℝ (fderiv ℝ Y)) (H*(t+μ)) :=
      JetBudget.le (JetBudget.add hO hSO hrem scaled) (le_of_eq (by ring))
    have g₂ : (1 : ℕ∞ω) ≤ (J+2 : ℕ) := by exact_mod_cast (show 1 ≤ J+2 by omega)
    have g₁ : (1 : ℕ∞ω) ≤ (J+1 : ℕ) := by exact_mod_cast (show 1 ≤ J+1 by omega)
    have first : EqOn (fderiv ℝ (Z + μ • Y)) (fderiv ℝ Z + μ • fderiv ℝ Y) O := by
      intro x hx
      have dz := ((hZ.1.of_le g₂).contDiffAt (hO.mem_nhds hx)).differentiableAt_one
      have dy := ((hY.1.of_le g₂).contDiffAt (hO.mem_nhds hx)).differentiableAt_one
      rw [fderiv_add dz (dy.const_smul μ), fderiv_const_smul dy μ] <;> rfl
    apply ph_congr hO hSO ?_ sum
    intro x hx
    have dz := ((z₁.1.of_le g₁).contDiffAt (hO.mem_nhds hx)).differentiableAt_one
    have dy := ((y₁.1.of_le g₁).contDiffAt (hO.mem_nhds hx)).differentiableAt_one
    change fderiv ℝ (fderiv ℝ (Z + μ • Y)) x - B x =
      (fderiv ℝ (fderiv ℝ Z) x - B x) + μ • fderiv ℝ (fderiv ℝ Y) x
    rw [(first.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq,
      fderiv_add dz (dy.const_smul μ), fderiv_const_smul dy μ]
    abel

end PulseRemainderBudgets

section PulseShapeCoordinates

open Set PulseStageMetricBudget NativeTangentialLeakageJets PolarGap GlobalEmbedding.NormalPolar

variable {sidN sidV : ℕ}
local notation "Xₛ" => E sidN
local notation "Vₛ" => E sidV
local notation "Hₛ" => Xₛ →L[ℝ] Xₛ →L[ℝ] Vₛ

private theorem pulse_array_eq_read (g : Xₛ → Vₛ) (x : Xₛ) :
    nativeSecondFormArray g x =
      postTensor (firstJetNormal (fderiv ℝ g x)).starProjection (fderiv ℝ (fderiv ℝ g) x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rfl

/-- The old shape residual and the new polar residual use the same two
physical tangent slots before and after the native change of scale. -/
private theorem pulse_shape_coordinate_eq (O : Set Xₛ) (F next P U Q : Xₛ → Vₛ) (pt : Xₛ → Xₛ)
    (model purchase : Xₛ → Hₛ) (s : Scale) (L μ : ℝ) (hL : 0<L) (hslope : μ=L*(s:ℝ))
    (hDF : ∀ y ∈ O, fderiv ℝ P y = fderiv ℝ F (pt y))
    (hjets : ∀ y ∈ O, fderiv ℝ next (pt y) = fderiv ℝ Q y ∧
      (s:ℝ) • fderiv ℝ (fderiv ℝ next) (pt y) =
        (s:ℝ) • fderiv ℝ (fderiv ℝ F) (pt y) + μ • fderiv ℝ (fderiv ℝ U) y) :
    let P₀ := fun y => (firstJetNormal (fderiv ℝ P y)).starProjection
    let N₀ := fun y => (firstJetNormal (fderiv ℝ Q y)).starProjection
    let T₀ := fun y => actualPolarOperator (N₀ y) (P₀ y)
    let H := fun y => fderiv ℝ (fderiv ℝ F) (pt y)
    let U₂ := fderiv ℝ (fderiv ℝ U)
    let proj := fun (g : Xₛ → Vₛ) y => (firstJetNormal (fderiv ℝ g (pt y))).starProjection
    EqOn (fun y => L⁻¹ • postTensor (P₀ y) (H y) - model (pt y))
      (oldError F L model ∘ pt) O ∧
    EqOn (fun y => L⁻¹ • nativeSecondFormArray next (pt y) -
      postTensor (actualPolarOperator (proj next y) (proj F y)) (model (pt y)+purchase y))
      (fun y => μ⁻¹ • postTensor (N₀ y) ((s:ℝ) • H y + μ • U₂ y) -
        postTensor (T₀ y) (model (pt y)+purchase y)) O := by
  intro P₀ N₀ T₀ H U₂ proj
  have coefficient : μ⁻¹*(s:ℝ) = L⁻¹ := by
    rw [hslope]
    field_simp [hL.ne',s.property.ne'] <;> ring
  constructor
  · intro y hy
    dsimp only [Function.comp_apply,oldError,P₀,H]
    rw [pulse_array_eq_read F (pt y),hDF y hy]
  · intro y hy
    obtain ⟨first,second⟩ := hjets y hy
    dsimp only [proj,T₀,N₀,P₀,H,U₂]
    rw [pulse_array_eq_read next (pt y),first,← hDF y hy,← second,map_smul,smul_smul,coefficient]

end PulseShapeCoordinates

section PhysicalPulseShape

open Set PulsePrimitive PulseCompanion PulseStageMetricBudget NativeAccelerationJets DonorGramJets
open NativeTangentialLeakageJets PolarGap GlobalEmbedding.NormalPolar
open scoped BigOperators ContDiff Topology

variable {n N : ℕ}
local notation "Xₛ" => E n
local notation "Vₛ" => E N
local notation "Hessₛ" => Xₛ →L[ℝ] Xₛ →L[ℝ] Vₛ

/-- At the actual pulse width, the projected physical second form of the new map
is close to the normal polar transport of the old model and the purchased
acceleration. Both prices are chosen before the map, slope and widths. -/
theorem exists_physical_pulse_shape_budget (J m : ℕ) (ψ : Xₛ → ℝ) (K Ω : Set Xₛ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R E₀ : ℝ) (ha : 0 < a) (hR : 0 ≤ R) (hE : 0 ≤ E₀) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ (F p : Xₛ → Vₛ) (weights : Fin m → Xₛ → ℝ) (v : Fin m → Xₛ → Vₛ)
      (b : Xₛ → ℝ) (model : Xₛ → Hessₛ) (c : Xₛ) (s r : Scale) (L μ e : ℝ) (O S : Set Xₛ),
      let pt := fun y : Xₛ => c+(s:ℝ) • y
      let raw : Xₛ → PulseProfileBudget.Raw Vₛ m := fun x =>
        (p x,(fun i => weights i x),(fun i => weights i x • v i x),b x)
      let k := pulseAcceleration p weights v
      let next := PulsePhysicalStage.physicalMap F (2*Real.pi) k b ψ s μ
      let purchase := fun y => let ξ := fderiv ℝ ψ (pt y)
        ξ.smulRight (ξ.smulRight (b (pt y) • k (pt y,nativePhase ψ c s y)))
      IsOpen O → S ⊆ O → MapsTo pt O Ω → MapsTo pt S K → (s:ℝ) ≤ r → (r:ℝ) ≤ 1 →
      0 < L → μ = L*(s:ℝ) → μ ≤ δ → 0 ≤ e →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+2) r (pt '' S) (fderiv ℝ F) R →
      WeightedJetBound (J+2) r (pt '' S) raw R →
      (∀ y ∈ O, ∑ i, weights i (pt y) = 1) →
      JetBudget J r Ω (pt '' S) (oldError F L model) (E₀*e) →
      (∀ y ∈ O, ‖fderiv ℝ next (pt y) - fderiv ℝ F (pt y)‖ < a/6) →
      JetBudget J nativeScale O S (fun y =>
        L⁻¹ • nativeSecondFormArray next (pt y) -
        postTensor (actualPolarOperator
          (firstJetNormal (fderiv ℝ next (pt y))).starProjection
          (firstJetNormal (fderiv ℝ F (pt y))).starProjection) (model (pt y)+purchase y))
        (C*(e+(s:ℝ)/(r:ℝ)+μ)) := by
  obtain ⟨H,hH,buyHess⟩ := exists_pulse_hessian_prices (phN:=N)
    J m ψ K Ω hK hΩ hKΩ hψ B a R ha hR
  let M := R+2*H+1
  have hM : 0 ≤ M := by dsimp only [M]; linarith
  obtain ⟨η,hη,G,hG,buyPolar⟩ := exists_pulse_polar_prices (pn:=n) (pN:=N) J a M ha hM
  obtain ⟨C,hC,buyFour⟩ := exists_pulse_four_term_budget (fnDim:=n) (fN:=N)
    J G R H E₀ hG.le hR hH.le hE
  refine ⟨C,hC,min 1 η,lt_min zero_lt_one hη,?_⟩
  intro F p weights v b model c s r L μ e O S pt raw k next purchase
    hO hSO maps obs hsr hr hL hslope hδ he hF hraw reserve bDF bRaw hsum bErr hgap
  let θ := nativePhase ψ c s
  let Z := fun y => b (pt y) • twicePrimitive (2*Real.pi) (fun τ => k (pt y,τ)) (θ y)
  let Y := fun y => tangentProfile (2*Real.pi) (fun τ => k (pt y,τ)) (b (pt y)) (θ y) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (pt y)
  let P := nativePosition F c s
  let U := Z + μ • Y
  let Q := P + μ • U
  let oldProj := fun y => (firstJetNormal (fderiv ℝ P y)).starProjection
  let newProj := fun y => (firstJetNormal (fderiv ℝ Q y)).starProjection
  let transport := fun y => actualPolarOperator (newProj y) (oldProj y)
  let rawHess := fderiv ℝ (fderiv ℝ F) ∘ pt
  let unitHess := fderiv ℝ (fderiv ℝ U)
  let t := (s:ℝ)/(r:ℝ)
  have t1 : t ≤ 1 := (div_le_one r.property).mpr hsr
  have hμ : 0 < μ := by rw [hslope]; exact mul_pos hL s.property
  have μ1 : μ ≤ 1 := hδ.trans (min_le_left _ _)
  have μη : μ ≤ η := hδ.trans (min_le_right _ _)
  obtain ⟨rZ,rY,bZ,bY,normalRem,tangentHess⟩ :=
    buyHess F p weights v b c s r O S hO hSO maps obs hsr hr hF hraw reserve bDF bRaw hsum
  have low : WeightedJetBound (J+1) r (pt '' S) (fderiv ℝ F) R :=
    ⟨bDF.1,fun j hj => bDF.2 j (by omega)⟩
  obtain ⟨firstP,firstU,oldRaw,sampledErr⟩ := pulse_input_budgets J Ω O S hΩ hO hSO
    F c s r hsr maps R H E₀ e μ hμ.le μ1 Z Y (oldError F L model) hF low bZ bY bErr
  obtain ⟨_,_,_,_,jets⟩ := pulse_physical_jets F p weights v b ψ c s μ Ω O hΩ hO maps hF rZ rY
  have affine : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have rP : ContDiffOn ℝ ∞ P O :=
    ((hF.comp affine.contDiffOn maps).sub (contDiffOn_const (c:=F c))).const_smul ((s:ℝ)⁻¹)
  have rU : ContDiffOn ℝ ∞ U O := rZ.add (rY.const_smul μ)
  have hDF (y : Xₛ) (hy : y∈O) : fderiv ℝ P y = fderiv ℝ F (pt y) :=
    CriticalEmbedding.Convergence.Smoothing.nativePosition_fderiv F c s y
      ((hF.contDiffAt (hΩ.mem_nhds (maps hy))).differentiableAt (by simp))
  have lower (y : Xₛ) (hy : y ∈ O) (z : Xₛ) : a*‖z‖ ≤ ‖fderiv ℝ P y z‖ := by
    rw [hDF y hy]
    exact (reserve _ (maps hy)).2 z
  have gap (y : Xₛ) (hy : y ∈ O) : ‖μ • fderiv ℝ U y‖ < a/6 := by
    have dP := (rP.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have dU := (rU.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have same : fderiv ℝ next (pt y) - fderiv ℝ F (pt y) = μ • fderiv ℝ U y := by
      rw [(jets y hy).1, ← hDF y hy]
      change fderiv ℝ (P+μ • U) y - fderiv ℝ P y = μ • fderiv ℝ U y
      rw [fderiv_add dP (dU.const_smul μ),fderiv_const_smul dU μ]
      abel
    rw [← same]
    exact hgap y hy
  have pm : R ≤ M := by dsimp only [M]; linarith
  have um : 2*H ≤ M := by dsimp only [M]; linarith
  obtain ⟨_,_,bDiff,bProj⟩ := buyPolar μ hμ μη O S hO hSO P U rP rU lower gap
    (firstP.le pm).2 (firstU.le um).2
  obtain ⟨bPurchase,bRemainder⟩ := pulse_remainder_budgets J O S hO hSO μ t H
    hμ.le t1 hH.le Z Y purchase bZ bY normalRem tangentHess
  have fixOld (y : Xₛ) (_ : y∈O) : (transport y).comp (oldProj y) = transport y :=
    pulse_polar_fix_old (newProj y) (firstJetNormal (fderiv ℝ P y))
  obtain ⟨oldCoords,newCoords⟩ := pulse_shape_coordinate_eq O F next P U Q pt model purchase s L μ
    hL hslope hDF jets
  have oldRow := ph_congr hO hSO oldCoords sampledErr
  have price := buyFour O S hO hSO L (r:ℝ) (s:ℝ) μ e hL r.property s.property hslope μ1 he
    newProj transport oldProj rawHess unitHess purchase (model ∘ pt)
    fixOld bDiff bProj oldRaw oldRow bPurchase bRemainder
  exact ph_congr hO hSO newCoords price

end PhysicalPulseShape

section PulseRawTransfer

open Set PulseStageMetricBudget NativeAccelerationJets DonorGramJets

variable {prN prV : ℕ}
local notation "Xᵣ" => E prN
local notation "Vᵣ" => E prV

/-- The native velocity of the same update gives the original physical first
jet, weighted at the current radius in every observed spatial derivative. -/
private theorem pulse_raw_transfer (J : ℕ) (O S : Set Xᵣ) (hO : IsOpen O) (hSO : S ⊆ O)
    (P U next : Xᵣ → Vᵣ) (c : Xᵣ) (s : Scale) (μ R H : ℝ) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hP : ContDiffOn ℝ ∞ P O) (hU : ContDiffOn ℝ ∞ U O)
    (bDP : JetBudget (J+1) nativeScale O S (fderiv ℝ P) R)
    (bDU : JetBudget (J+1) nativeScale O S (fderiv ℝ U) (2*H))
    (same : ∀ y ∈ O, fderiv ℝ next (c+(s:ℝ) • y) = fderiv ℝ (P+μ • U) y) :
    WeightedJetBound (J+1) s ((fun y : Xᵣ => c+(s:ℝ) • y) '' S) (fderiv ℝ next) (R+2*H) := by
  have scaleCost : |μ| * (2*H) ≤ 2*H := by
    rw [abs_of_nonneg hμ]
    exact mul_le_of_le_one_left bDU.2.1 hμ₁
  have priced := (JetBudget.add hO hSO bDP (JetBudget.const_smul hO hSO μ bDU)).le
    (add_le_add_right scaleCost R)
  have pull : EqOn (fun y : Xᵣ => fderiv ℝ next (c+(s:ℝ) • y))
      (fderiv ℝ P + μ • fderiv ℝ U) O := by
    intro y hy
    have dP := (hP.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have dU := (hU.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    change fderiv ℝ next (c+(s:ℝ) • y) = _
    rw [same y hy,fderiv_add dP (dU.const_smul μ),fderiv_const_smul dU] <;> rfl
  have native := ph_congr hO hSO pull priced
  refine ⟨native.2.1,?_⟩
  rintro j hj _ ⟨y,hy,rfl⟩
  have paid := native.2.2 j hj y hy
  simp only [nativeScale,one_pow,one_mul] at paid
  have rescale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    (fderiv ℝ next) c (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at rescale
  rw [rescale,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)] at paid
  exact paid

end PulseRawTransfer

section PulseFirstClass

private theorem pulse_first_class_perturb {jn jN : ℕ} (R a : ℝ) (ha : 0 < a)
    (A B : EuclideanSpace ℝ (Fin jn) →L[ℝ] EuclideanSpace ℝ (Fin jN))
    (hA : A ∈ FirstJetClass.firstJets R a) (hgap : ‖B - A‖ < a/6) :
    B ∈ FirstJetClass.firstJets (R+a/6) (a/2) := by
  have dist : ‖A - B‖ ≤ a/6 := by rw [norm_sub_rev A B]; exact hgap.le
  have hB := FirstJetClass.mem_firstJets_of_perturbation hA dist
  refine ⟨hB.1, ?_⟩
  intro v
  exact (mul_le_mul_of_nonneg_right (show a/2 ≤ a-a/6 by linarith) (norm_nonneg v)).trans
    (hB.2 v)

end PulseFirstClass

section PhysicalPulseShapeAndRaw

open Set PulsePrimitive PulseCompanion PulseStageMetricBudget NativeAccelerationJets DonorGramJets
open NativeTangentialLeakageJets PolarGap GlobalEmbedding.NormalPolar
open scoped BigOperators ContDiff Topology

variable {n N : ℕ}
local notation "Xₛ" => E n
local notation "Vₛ" => E N
local notation "Hessₛ" => Xₛ →L[ℝ] Xₛ →L[ℝ] Vₛ

/-- The shape estimate and the next old-width derivative budget for the same
physical map. The new first-jet reserve holds throughout the actual window. -/
theorem exists_physical_pulse_shape_and_raw_budget (J m : ℕ) (ψ : Xₛ → ℝ) (K Ω : Set Xₛ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R E₀ : ℝ) (ha : 0 < a) (hR : 0 ≤ R) (hE : 0 ≤ E₀) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ (F p : Xₛ → Vₛ) (weights : Fin m → Xₛ → ℝ) (v : Fin m → Xₛ → Vₛ)
      (b : Xₛ → ℝ) (model : Xₛ → Hessₛ) (c : Xₛ) (s r : Scale) (L μ e : ℝ) (O S : Set Xₛ),
      let pt := fun y : Xₛ => c+(s:ℝ) • y
      let raw : Xₛ → PulseProfileBudget.Raw Vₛ m := fun x =>
        (p x,(fun i => weights i x),(fun i => weights i x • v i x),b x)
      let k := pulseAcceleration p weights v
      let next := PulsePhysicalStage.physicalMap F (2*Real.pi) k b ψ s μ
      let purchase := fun y => let ξ := fderiv ℝ ψ (pt y)
        ξ.smulRight (ξ.smulRight (b (pt y) • k (pt y,nativePhase ψ c s y)))
      IsOpen O → S ⊆ O → MapsTo pt O Ω → MapsTo pt S K → (s:ℝ) ≤ r → (r:ℝ) ≤ 1 →
      0 < L → μ = L*(s:ℝ) → μ ≤ δ → 0 ≤ e →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+2) r (pt '' S) (fderiv ℝ F) R →
      WeightedJetBound (J+2) r (pt '' S) raw R →
      (∀ y ∈ O, ∑ i, weights i (pt y) = 1) →
      JetBudget J r Ω (pt '' S) (oldError F L model) (E₀*e) →
      (∀ y ∈ O, ‖fderiv ℝ next (pt y) - fderiv ℝ F (pt y)‖ < a/6) →
      JetBudget J nativeScale O S (fun y =>
        L⁻¹ • nativeSecondFormArray next (pt y) -
        postTensor (actualPolarOperator
          (firstJetNormal (fderiv ℝ next (pt y))).starProjection
          (firstJetNormal (fderiv ℝ F (pt y))).starProjection) (model (pt y)+purchase y))
        (C*(e+(s:ℝ)/(r:ℝ)+μ)) ∧
      WeightedJetBound (J+1) s (pt '' S) (fderiv ℝ next) C ∧
      ContDiffOn ℝ ∞ next (pt '' O) ∧
      ∀ y ∈ O, fderiv ℝ next (pt y) ∈ FirstJetClass.firstJets (B+a/6) (a/2) := by
  obtain ⟨Cshape,hCshape,δshape,hδshape,buyShape⟩ :=
    exists_physical_pulse_shape_budget (N:=N) J m ψ K Ω hK hΩ hKΩ hψ B a R E₀ ha hR hE
  obtain ⟨H,hH,buyHess⟩ := exists_pulse_hessian_prices (phN:=N)
    J m ψ K Ω hK hΩ hKΩ hψ B a R ha hR
  let C := max Cshape (R+2*H)
  have hC : 0 < C := hCshape.trans_le (le_max_left _ _)
  refine ⟨C,hC,min 1 δshape,lt_min zero_lt_one hδshape,?_⟩
  intro F p weights v b model c s r L μ e O S pt raw k next purchase
    hO hSO maps obs hsr hr hL hslope hδ he hF hraw reserve bDF bRaw hsum bErr hgap
  have hμ : 0 < μ := by rw [hslope]; exact mul_pos hL s.property
  have μ1 : μ ≤ 1 := hδ.trans (min_le_left _ _)
  have shape := buyShape F p weights v b model c s r L μ e O S hO hSO maps obs hsr hr
    hL hslope (hδ.trans (min_le_right _ _)) he hF hraw reserve bDF bRaw hsum bErr hgap
  let θ := nativePhase ψ c s
  let Z := fun y => b (pt y) • twicePrimitive (2*Real.pi) (fun τ => k (pt y,τ)) (θ y)
  let Y := fun y => tangentProfile (2*Real.pi) (fun τ => k (pt y,τ)) (b (pt y)) (θ y) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (pt y)
  let P := nativePosition F c s
  let U := Z + μ • Y
  obtain ⟨rZ,rY,bZ,bY,_,_⟩ :=
    buyHess F p weights v b c s r O S hO hSO maps obs hsr hr hF hraw reserve bDF bRaw hsum
  have low : WeightedJetBound (J+1) r (pt '' S) (fderiv ℝ F) R :=
    ⟨bDF.1,fun j hj => bDF.2 j (by omega)⟩
  obtain ⟨bDP,bDU,_,_⟩ := pulse_input_budgets J Ω O S hΩ hO hSO
    F c s r hsr maps R H E₀ e μ hμ.le μ1 Z Y (oldError F L model) hF low bZ bY bErr
  obtain ⟨_,_,_,rnext,jets⟩ := pulse_physical_jets F p weights v b ψ c s μ Ω O hΩ hO maps hF rZ rY
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have rP : ContDiffOn ℝ ∞ P O :=
    ((hF.comp aff.contDiffOn maps).sub (contDiffOn_const (c:=F c))).const_smul ((s:ℝ)⁻¹)
  have rU : ContDiffOn ℝ ∞ U O := rZ.add (rY.const_smul μ)
  have bound := pulse_raw_transfer J O S hO hSO P U next c s μ R H hμ.le μ1 rP rU
    bDP bDU (fun y hy => (jets y hy).1)
  have positive : 0 ≤ e+(s:ℝ)/(r:ℝ)+μ :=
    add_nonneg (add_nonneg he (div_nonneg s.property.le r.property.le)) hμ.le
  refine ⟨shape.le (mul_le_mul_of_nonneg_right (le_max_left _ _) positive),
    ⟨hC.le,fun j hj x hx => (bound.2 j hj x hx).trans (le_max_right _ _)⟩,rnext,?_⟩
  intro y hy
  exact pulse_first_class_perturb B a ha (fderiv ℝ F (pt y)) (fderiv ℝ next (pt y))
    (reserve _ (maps hy)) (hgap y hy)

end PhysicalPulseShapeAndRaw

section PrepaidPhysicalPulseStep

open Set PulsePrimitive PulseCompanion PulseStageMetricBudget NativeAccelerationJets
open NativeTangentialLeakageJets PolarGap GlobalEmbedding.NormalPolar
open scoped BigOperators ContDiff Topology
variable {fsN fsV : ℕ}
local notation "Xₑ" => E fsN
local notation "Vₑ" => E fsV
local notation "Hessₑ" => Xₑ →L[ℝ] Xₑ →L[ℝ] Vₑ

/-- A native observation over the preimage of the whole physical output window
recovers the full weighted jet of the original field at that very radius. -/
private theorem full_pulse_physical_budget {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (j : ℕ) (U : Set Xₑ) (s : Scale) (f : Xₑ → G) (P : ℝ) :
    let pt := fun y : Xₑ => (0:Xₑ)+(s:ℝ) • y
    let O := pt ⁻¹' U
    JetBudget j nativeScale O O (f ∘ pt) P → JetBudget j s U U f P := by
  intro pt O b
  let invPt := fun x : Xₑ => (s:ℝ)⁻¹ • x
  have hit (x : Xₑ) : pt (invPt x) = x := by simp [pt,invPt,smul_smul,s.property.ne']
  have hinv : ContDiff ℝ j invPt := contDiff_id.const_smul _
  have maps : MapsTo invPt U O := fun x hx => by change pt (invPt x) ∈ U; rwa [hit]
  have reg := b.1.comp hinv.contDiffOn maps
  refine ⟨reg.congr (fun x _ => by change f x = f (pt (invPt x)); rw [hit]), b.2.1, ?_⟩
  intro k hk x hx
  have paid := b.2.2 k hk (invPt x) (maps hx)
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    f (0:Xₑ) (inv_ne_zero s.property.ne') k (invPt x)
  simp only [inv_inv] at scale
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y => f ((0:Xₑ)+(s:ℝ) • y)) (invPt x)‖ ≤ P at paid
  rw [one_pow,one_mul,scale,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)] at paid
  change (s:ℝ)^k * ‖iteratedFDeriv ℝ k f (pt (invPt x))‖ ≤ P at paid
  rwa [hit] at paid

/-- Prepay the admissible amplitude of the actual pulse before the widths
and map. The inputs are regular on the input buffer, and their numerical
jet bounds are on the physical output window. Every point of that window
receives the frame gap, shape error and the new first-jet budget. -/
theorem exists_prepaid_physical_pulse_step (J m : ℕ) (ψ : Xₑ → ℝ) (K Ω : Set Xₑ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R E₀ : ℝ) (ha : 0<a) (hR : 0≤R) (hE : 0≤E₀) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ (U : Set Xₑ), IsOpen U → U ⊆ K →
    ∀ (F p : Xₑ → Vₑ) (weights : Fin m → Xₑ → ℝ) (v : Fin m → Xₑ → Vₑ)
      (b : Xₑ → ℝ) (model : Xₑ → Hessₑ) (s r : Scale) (L e : ℝ),
      let μ := L*(s:ℝ)
      let raw : Xₑ → PulseProfileBudget.Raw Vₑ m := fun x =>
        (p x,(fun i => weights i x),(fun i => weights i x • v i x),b x)
      let k := pulseAcceleration p weights v
      let next := PulsePhysicalStage.physicalMap F (2*Real.pi) k b ψ s μ
      let fitted := fun x => let ξ := fderiv ℝ ψ x
        postTensor (actualPolarOperator (firstJetNormal (fderiv ℝ next x)).starProjection
          (firstJetNormal (fderiv ℝ F x)).starProjection)
          (model x + ξ.smulRight (ξ.smulRight (b x • k (x,(s:ℝ)⁻¹*ψ x))))
      (s:ℝ)≤r → (r:ℝ)≤1 → 0<L → μ≤δ → 0≤e →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+2) r U (fderiv ℝ F) R → WeightedJetBound (J+2) r U raw R →
      (∀ x∈U, ∑ i, weights i x = 1) →
      JetBudget J r Ω U (oldError F L model) (E₀*e) →
      JetBudget J s U U (oldError next L fitted) (C*(e+(s:ℝ)/(r:ℝ)+μ)) ∧
      WeightedJetBound (J+1) s U (fderiv ℝ next) C ∧ ContDiffOn ℝ ∞ next U ∧
      ∀ x∈U, ‖fderiv ℝ next x - fderiv ℝ F x‖ < a/6 ∧
        fderiv ℝ next x ∈ FirstJetClass.firstJets (B+a/6) (a/2) := by
  obtain ⟨C,hC,δ₀,hδ₀,shape⟩ := exists_physical_pulse_shape_and_raw_budget (N:=fsV)
    J m ψ K Ω hK hΩ hKΩ hψ B a R E₀ ha hR hE
  obtain ⟨H,hH,hess⟩ := exists_pulse_hessian_prices (phN:=fsV)
    J m ψ K Ω hK hΩ hKΩ hψ B a R ha hR
  let δ := min (min δ₀ 1) ((a/12)/(1+2*H))
  have hδ : 0<δ := lt_min (lt_min hδ₀ zero_lt_one) (by positivity)
  refine ⟨C,hC,δ,hδ,?_⟩
  intro U hU hUK F p weights v b model s r L e μ raw k next fitted
    hsr hr hL small he hF hRaw cls bF bRaw partition bError
  have hμ : 0<μ := mul_pos hL s.property
  have μ₁ : μ≤1 := small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have μ₀ : μ≤δ₀ := small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have μH : μ*(1+2*H) ≤ a/12 :=
    (le_div_iff₀ (by positivity : 0<1+2*H)).mp (small.trans (min_le_right _ _))
  let pt := fun y : Xₑ => (0:Xₑ)+(s:ℝ) • y
  let O := pt ⁻¹' U
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have hO : IsOpen O := hU.preimage aff.continuous
  have onto : pt '' O = U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact hy
    · intro x hx
      have back : pt ((s:ℝ)⁻¹ • x) = x := by simp [pt,smul_smul,s.property.ne']
      exact ⟨(s:ℝ)⁻¹ • x,show pt ((s:ℝ)⁻¹ • x)∈U by rwa [back],back⟩
  have obs : MapsTo pt O K := fun _ hy => hUK hy
  have maps : MapsTo pt O Ω := fun _ hy => hKΩ (obs hy)
  have bDF : WeightedJetBound (J+2) r (pt '' O) (fderiv ℝ F) R := onto.symm ▸ bF
  have braw : WeightedJetBound (J+2) r (pt '' O) raw R := onto.symm ▸ bRaw
  have err : JetBudget J r Ω (pt '' O) (oldError F L model) (E₀*e) := onto.symm ▸ bError
  have sum : ∀ y∈O, ∑ i, weights i (pt y)=1 := fun y hy => partition _ hy
  let θ := nativePhase ψ (0:Xₑ) s
  let Z := fun y => b (pt y) • twicePrimitive (2*Real.pi) (fun τ => k (pt y,τ)) (θ y)
  let Y := fun y => tangentProfile (2*Real.pi) (fun τ => k (pt y,τ)) (b (pt y)) (θ y) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (pt y)
  let unit := Z+μ • Y
  let P := nativePosition F (0:Xₑ) s
  obtain ⟨rZ,rY,bZ,bY,_,_⟩ := hess F p weights v b 0 s r O O hO Subset.rfl maps obs
    hsr hr hF hRaw cls bDF braw sum
  obtain ⟨_,_,_,_,jets⟩ := pulse_physical_jets F p weights v b ψ 0 s μ Ω O hΩ hO maps hF rZ rY
  have low : WeightedJetBound (J+1) r (pt '' O) (fderiv ℝ F) R :=
    ⟨bDF.1,fun j hj => bDF.2 j (by omega)⟩
  obtain ⟨_,bu,_,_⟩ := pulse_input_budgets J Ω O O hΩ hO Subset.rfl F 0 s r hsr maps
    R H E₀ e μ hμ.le μ₁ Z Y (oldError F L model) hF low bZ bY err
  have rP : ContDiffOn ℝ ∞ P O :=
    ((hF.comp aff.contDiffOn maps).sub (contDiffOn_const (c:=F 0))).const_smul ((s:ℝ)⁻¹)
  have ru : ContDiffOn ℝ ∞ unit O := rZ.add (rY.const_smul μ)
  have gap (y : Xₑ) (hy : y∈O) : ‖fderiv ℝ next (pt y) - fderiv ℝ F (pt y)‖ < a/6 := by
    have dP := (rP.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have du := (ru.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have dF : fderiv ℝ P y = fderiv ℝ F (pt y) :=
      CriticalEmbedding.Convergence.Smoothing.nativePosition_fderiv F 0 s y
        ((hF.contDiffAt (hΩ.mem_nhds (maps hy))).differentiableAt (by simp))
    have diff : fderiv ℝ next (pt y) - fderiv ℝ F (pt y) = μ • fderiv ℝ unit y := by
      rw [(jets y hy).1,← dF]
      change fderiv ℝ (P+μ • unit) y - fderiv ℝ P y = μ • fderiv ℝ unit y
      rw [fderiv_add dP (du.const_smul μ), fderiv_const_smul du μ]
      abel
    have amount : ‖fderiv ℝ unit y‖ ≤ 2*H := by
      simpa only [nativeScale,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        bu.2.2 0 (Nat.zero_le _) y hy
    rw [diff,norm_smul,Real.norm_of_nonneg hμ.le]
    calc
      _ ≤ μ*(2*H) := mul_le_mul_of_nonneg_left amount hμ.le
      _ ≤ μ*(1+2*H) := mul_le_mul_of_nonneg_left (by linarith) hμ.le
      _ ≤ a/12 := μH
      _ < a/6 := by linarith
  obtain ⟨shapeNative,rawNew,regNew,clsNew⟩ := shape F p weights v b model 0 s r L μ e O O
    hO Subset.rfl maps obs hsr hr hL rfl μ₀ he hF hRaw cls bDF braw sum err gap
  have native : JetBudget J nativeScale O O (oldError next L fitted ∘ pt)
      (C*(e+(s:ℝ)/(r:ℝ)+μ)) := shapeNative
  refine ⟨full_pulse_physical_budget J U s (oldError next L fitted) _ native,
    onto ▸ rawNew,onto ▸ regNew,?_⟩
  intro x hx
  rw [← onto] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨gap y hy,clsNew y hy⟩

end PrepaidPhysicalPulseStep

end CriticalEmbedding.Installation.PulseStageShapeBudget
