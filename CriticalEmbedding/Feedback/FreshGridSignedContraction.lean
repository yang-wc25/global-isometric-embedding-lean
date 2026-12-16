import CriticalEmbedding.Feedback.FreshGridApproximation
import CriticalEmbedding.Feedback.FreshCenterGridLaw

/-! Positive-width error on the elected joint rule, with directional (not
full mixed angular operator) pricing. The same angular Taylor polynomial
cancels at the selected nodes and against the original continuous law. -/

noncomputable section
open Set Filter MeasureTheory Metric GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n : ℕ} {σ Θ : Type*} [Fintype σ]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {ν : Measure Θ} [IsProbabilityMeasure ν] {coord : Θ → σ → ℝ} {p N : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "V" => EuclideanSpace ℝ σ
local notation "T₀" => (((ℝ × (X₀ × V)) × X₀) × X₀)
local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "M₀" => Fin n → Fin n → ℂ

local notation "Idx" => Fin n → ℤ

/-- Price the true one-dimensional derivative on each ray. The remainder
is integrated against the original law and separately charged at the
actual positive-rule nodes, with no supremum over angular directions. -/
theorem fresh_rule_directional_average {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B]
    (Q : PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) N)
    (hc : Continuous coord) (g : V → B) (sg : ContDiff ℝ ∞ g) (r : ℝ)
    (price : Θ → ℝ) (ip : Integrable price ν)
    (paid : ∀ θ, ∀ τ ∈ Icc (0:ℝ) 1,
      ‖iteratedDeriv (p+1) (lineProfile g 0 (r • angularVector coord θ)) τ‖ ≤ price θ) :
    let read := fun θ => g (r • angularVector coord θ)
    ‖(∑ i, Q.weight i • read (Q.node i)) - ∫ θ, read θ ∂ν‖ ≤
      (∑ i, Q.weight i * (price (Q.node i)/(p.factorial:ℝ))) +
        ∫ θ, price θ/(p.factorial:ℝ) ∂ν := by
  intro read
  let poly := fun θ => frechetTaylor g p 0 (r • angularVector coord θ)
  let err := fun θ => read θ - poly θ
  have ig : Integrable read ν := compact_source_integrable ν _
    (sg.continuous.comp ((angularVector_continuous coord hc).const_smul r))
  have it : Integrable poly ν :=
    compact_source_integrable ν _ (angular_taylor_continuous (P:=p) hc g 0 r)
  have exactness : (∑ i, Q.weight i • poly (Q.node i)) = ∫ θ, poly θ ∂ν :=
    Q.angular_taylor_exact hc g 0 r
  have close (θ : Θ) : ‖err θ‖ ≤ price θ/(p.factorial:ℝ) := by
    let v := r • angularVector coord θ
    have sp : ContDiff ℝ (p+1) (lineProfile g 0 v) :=
      lineProfile_contDiff (sg.of_le (by simp)) 0 v
    have der (τ : ℝ) (ht : τ ∈ Icc (0:ℝ) 1) :
        ‖iteratedDerivWithin (p+1) (lineProfile g 0 v) (Icc (0:ℝ) 1) τ‖ ≤ price θ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) sp.contDiffAt ht]
      exact paid θ τ ht
    have ret := taylor_mean_remainder_bound (a := (0:ℝ)) (b := 1) (x := 1)
      zero_le_one sp.contDiffOn (by simp) der
    rw [taylorWithinEval_lineProfile (sg.of_le (by simp) : ContDiff ℝ p g)] at ret
    simpa only [err,read,poly,v,lineProfile,zero_add,one_smul,sub_zero,one_pow,mul_one] using ret
  have split :
      (∑ i, Q.weight i • read (Q.node i)) - ∫ θ, read θ ∂ν =
      (∑ i, Q.weight i • err (Q.node i)) - ∫ θ, err θ ∂ν := by
    rw [integral_sub ig it]
    simp only [err,smul_sub,Finset.sum_sub_distrib]
    rw [exactness]
    abel
  have selected : ‖∑ i, Q.weight i • err (Q.node i)‖ ≤
      ∑ i, Q.weight i * (price (Q.node i)/(p.factorial:ℝ)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Q.positive i)]
      exact mul_le_mul_of_nonneg_left (close _) (Q.positive i).le)
  have measured : ‖∫ θ, err θ ∂ν‖ ≤ ∫ θ, price θ/(p.factorial:ℝ) ∂ν :=
    (norm_integral_le_integral_norm err).trans
      (integral_mono (ig.sub it).norm (ip.div_const _) close)
  rw [split]
  exact (norm_sub_le _ _).trans (add_le_add selected measured)

/-- The old operator-norm tariff implies the directional tariff at
exactly the former constant; a directional supplier can skip that
stronger estimate. -/
theorem fresh_directional_of_operator {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : V → B) (sg : ContDiff ℝ ∞ g) (k : ℕ) (v : V) (τ A D : ℝ)
    (an : 0 ≤ A) (size : ‖v‖ ≤ D)
    (paid : ‖iteratedFDeriv ℝ k g (τ • v)‖ ≤ A) :
    ‖iteratedDeriv k (lineProfile g 0 v) τ‖ ≤ A*D^k := by
  rw [lineProfile_iteratedDeriv sg 0 v k (by simp) τ,zero_add]
  have hop := (iteratedFDeriv ℝ k g (τ • v)).le_opNorm (fun _ => v)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hop
  exact hop.trans (mul_le_mul paid (pow_le_pow_left₀ (norm_nonneg _) size _)
    (pow_nonneg (norm_nonneg _) _) an)

theorem fresh_grid_directional_site
    (Q : PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) N)
    (hc : Continuous coord) (E : T₀ → ℝ) (w : Pos₀) {h : ℝ}
    (hh : h ∈ Ioc (0:ℝ) 1) (x t : X₀) (f χ : X₀ → ℝ)
    (k : ℕ) (r : ℝ) (price : Θ → ℝ) (ip : Integrable price ν) :
    let d := (w:ℝ)*h
    let H := freshGridSheet E f χ h d
    let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
    let G := fun q => ∫ θ, H (key θ,q) ∂ν
    let err := fun u =>
      (∑ i, Q.weight i • H (key (Q.node i),(t,siteOffset d u t))) - G (t,siteOffset d u t)
    ContDiff ℝ ∞ H →
    (∀ θ,∀ τ∈Icc (0:ℝ) 1,
      ‖iteratedDeriv (p+1) (lineProfile
        (fun v : V => frozenSiteTensor (fun q=>H ((w:ℝ) • v,q)) k (t,siteOffset d x t))
        0 (r • angularVector coord θ)) τ‖ ≤ price θ) →
    ContDiff ℝ ∞ err ∧
      d^k * ‖iteratedFDeriv ℝ k err x‖ ≤
        (∑ i, Q.weight i * (price (Q.node i)/(p.factorial:ℝ))) +
          ∫ θ, price θ/(p.factorial:ℝ) ∂ν := by
  intro d H key G err sh ray
  have hd : 0 < d := mul_pos w.property hh.1
  have ckey : Continuous key := ((angularVector_continuous coord hc).const_smul r).const_smul (w:ℝ)
  have sg : ContDiff ℝ ∞ G := (fresh_grid_on_law H sh ν key ckey).1
  let Z := fun i q => H (key (Q.node i),q)
  let path := fun u => (t,siteOffset d u t)
  have sp : ContDiff ℝ ∞ path := by unfold path siteOffset; fun_prop
  have sz (i) : ContDiff ℝ ∞ (fun u => Z i (path u)) :=
    sh.comp (contDiff_const.prodMk sp)
  have ssum : ContDiff ℝ ∞ (fun u => ∑ i, Q.weight i • Z i (path u)) :=
    ContDiff.sum (fun i _ => (sz i).const_smul _)
  refine ⟨ssum.sub (sg.comp sp),?_⟩
  let y := siteOffset d x t
  let obs := fun θ => frozenSiteTensor (fun q => H (key θ,q)) k (t,y)
  let F := fun v : V × X₀ => H ((w:ℝ) • v.1,(t,v.2))
  have sf : ContDiff ℝ ∞ F := sh.comp ((contDiff_fst.const_smul _).prodMk (contDiff_const.prodMk contDiff_snd))
  let g := fun v : V => frozenSiteTensor (fun q=>H ((w:ℝ) • v,q)) k (t,y)
  have smooth : ContDiff ℝ ∞ g :=
    (spatial_slice_jet_smooth F sf k).comp (contDiff_id.prodMk contDiff_const)
  have actual := fresh_rule_directional_average Q hc g smooth r price ip ray
  have avg : frozenSiteTensor G k (t,y) = ∫ θ,obs θ ∂ν := by
    let F := fun b : V × X₀ => H (b.1,(t,b.2))
    have smooth : ContDiff ℝ ∞ F :=
      sh.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    exact (fresh_grid_on_law F smooth ν key ckey).2 k y
  have dilation : d^k • iteratedFDeriv ℝ k err x =
      (∑ i, Q.weight i • obs (Q.node i)) - ∫ θ,obs θ ∂ν := by
    change d^k • iteratedFDeriv ℝ k ((fun u => ∑ i,Q.weight i • Z i (path u)) - (G ∘ path)) x = _
    rw [iteratedFDeriv_sub_apply (ssum.contDiffAt.of_le (by simp))
      ((sg.comp sp).contDiffAt.of_le (by simp)),
      iteratedFDeriv_fun_sum_apply (f:=fun (i : Fin N) u => Q.weight i • Z i (path u))
        (fun i _ => ((sz i).const_smul (Q.weight i)).contDiffAt.of_le (by simp)),
      smul_sub,Finset.smul_sum]
    refine congrArg₂ (·-·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · change d^k • iteratedFDeriv ℝ k (Q.weight i • (fun u=>Z i (path u))) x = _
      rw [iteratedFDeriv_const_smul_apply' ((sz i).contDiffAt.of_le (by simp)),smul_comm]
      exact congrArg (Q.weight i • ·) (frozenSiteTensor_physical (Z i) ⟨d,hd⟩ k t x)
    · exact (frozenSiteTensor_physical G ⟨d,hd⟩ k t x).trans avg
  have bill : ‖d^k • iteratedFDeriv ℝ k err x‖ ≤
      (∑ i, Q.weight i * (price (Q.node i)/(p.factorial:ℝ))) +
        ∫ θ, price θ/(p.factorial:ℝ) ∂ν := by
    rw [dilation]
    exact actual
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hd k)] at bill
  exact bill

theorem fresh_grid_directional_block (c : ℝ) (pc : 0 < c) :
    ∃ L > (0:ℝ), ∀ (K : Set X₀) (ck : IsCompact K) (s w : Pos₀) (h : ℝ),
    h ∈ Ioc (0:ℝ) 1 → let d := (w:ℝ)*h
    (s:ℝ) ≤ d → let S := physicalLatticeSites K ck s
    ∀ (r size A F : ℝ), 0 ≤ r → 0 ≤ size → 0 ≤ A → 0 ≤ F →
    ∀ (count : S → ℕ)
      (Q : ∀ u, PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u)),
    Continuous coord → (∀ θ, ‖angularVector coord θ‖ ≤ size) →
    ∀ (E : T₀ → ℝ) (x : X₀) (f χ : X₀ → ℝ) (k : ℕ),
    (∀ t, ‖f t‖ ≤ F) →
    let H := freshGridSheet E f χ h d
    let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
    let G := fun q => ∫ θ, H (key θ,q) ∂ν
    let pos := fun u : S => physicalLatticeSite (s:ℝ) u.val
    let err := fun u t =>
      (∑ i, (Q u).weight i • H (key ((Q u).node i),(pos u,siteOffset d t (pos u)))) -
        G (pos u,siteOffset d t (pos u))
    let gap := fun t => ((s:ℝ)/d)^n • (∑ u ∈ S.attach,err u t)
    ContDiff ℝ ∞ H →
    (∀ u : S, ∀ θ, ∀ τ ∈ Icc (0:ℝ) 1,
      let y := siteOffset d x (pos u)
      ‖iteratedDeriv (p+1) (lineProfile (fun v:V=>frozenSiteTensor
        (fun q=>H ((w:ℝ) • v,q)) k (pos u,y)) 0 (r • angularVector coord θ)) τ‖
        ≤ (‖f (pos u)‖ * (A*Real.exp (-c*‖y‖^2))) * (r*size)^(p+1)) →
    ContDiff ℝ ∞ gap ∧ d^k * ‖iteratedFDeriv ℝ k gap x‖ ≤
      (2*((F*A)*(r*size)^(p+1)/(p.factorial : ℝ))) * L := by
  obtain ⟨L,lp,grid⟩ := exists_original_physical_gaussian_lattice_mass n c pc
  refine ⟨L,lp,?_⟩
  intro K ck s w h hh d small S r size A F rp sp an fn count Q hc bounded E x f χ k
    fv H key G pos err gap sh price
  let ess := fun u => Real.exp (-c*‖siteOffset d x (pos u)‖^2)
  let rate := (2*((F*A)*(r*size)^(p+1)/(p.factorial : ℝ)))
  have hd : 0 < d := mul_pos w.property hh.1
  have rn : 0 ≤ rate := by unfold rate; positivity
  have each (u:S) : ContDiff ℝ ∞ (err u) ∧
      d^k * ‖iteratedFDeriv ℝ k (err u) x‖ ≤ rate * ess u := by
    let tariff := (‖f (pos u)‖ * (A*ess u)) * (r*size)^(p+1)
    have one := fresh_grid_directional_site (Q u) hc E w hh x (pos u) f χ k r
      (fun _=>tariff) (integrable_const tariff) sh (price u)
    have raw := one.2
    have oneLaw : ν.real univ = 1 := by simp
    simp only [←Finset.sum_mul,(Q u).total,one_mul,integral_const,oneLaw,one_smul] at raw
    refine ⟨one.1,raw.trans ?_⟩
    rw [←two_mul]
    have exactFee := mul_le_mul_of_nonneg_right (fv (pos u))
      (show 0 ≤ (2*((A*ess u)*(r*size)^(p+1)/(p.factorial:ℝ))) by positivity)
    unfold rate tariff
    convert exactFee using 1 <;> ring
  have reg : ContDiff ℝ ∞ (fun z => ∑ u ∈ S.attach,err u z) :=
    ContDiff.sum (fun u _ => (each u).1)
  have jac : 0 ≤ ((s:ℝ)/d)^n := pow_nonneg (div_nonneg s.property.le hd.le) _
  have total : ((s:ℝ)/d)^n*(∑ u ∈ S.attach,ess u) ≤ L := by
    unfold ess pos
    rw [Finset.sum_attach S (fun t:Idx => Real.exp (-c*‖siteOffset d x (physicalLatticeSite (s:ℝ) t)‖^2))]
    exact grid K ck s d x hd small
  refine ⟨reg.const_smul _,?_⟩
  unfold gap
  rw [iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp)),
      iteratedFDeriv_fun_sum_apply (fun u _ => (each u).1.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg jac,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_sum_le _ _) (pow_nonneg hd.le k)) jac).trans ?_
  rw [Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => (each u).2)) jac).trans ?_
  rw [←Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left total rn


/-- A single increment is verified against one law in its two uses,
irrespective of whether the degree of the radial quadrature exceeds the
order of the spatial material price. -/
theorem fresh_joint_directional_increment (coord:Θ→σ→ℝ) (q j m N p l:ℕ) (KH:Set M₀) (ch:IsCompact KH)
    (c F A B:ℝ) (cp:0<c) (fn:0≤F) (an:0≤A) (bn:0≤B)
    (damp : ∀ H∈KH, ∀ Y,c*‖Y‖^2 ≤ 2*primaryDamping (Matrix.of H) Y) :
    ∃ (T:Finset X₀) (R:ℝ), 0 < R ∧
    (∀ (o x:X₀) (t d:ℝ), 0 ≤ d → d*R ≤ t/64 → x ∈ closedBall o (t/8) →
      ∀ v∈T,x+d • v ∈ closedBall o (9*t/64)) ∧
    ∃ C₁ ≥ (0:ℝ), ∃ C₂ ≥ (0:ℝ), ∃ L > (0:ℝ),∀ (o:X₀) (t₀:ℝ),0<t₀ →
    ∀ (w s:Pos₀) (h:ℝ),h∈Ioc (0:ℝ) 1 → let d := (w:ℝ)*h
    (s:ℝ) ≤ d → ∀ (K:Set X₀) (ck:IsCompact K), let S := physicalLatticeSites K ck s
    ∀ (a f:X₀→ℝ),ContDiff ℝ ∞ (fun t=>a t^2*f t) →
      tsupport a ⊆ closedBall o (t₀/8) → tsupport a ⊆ K →
      let g:=fun t=>a t^2*f t
      WeightedJetBound (q-j) w univ g (F*h^j) →
      ∀ (P:Set V) (r size:ℝ),0 ≤ r → 0 ≤ size →
      ∀ (count:S→ℕ)
      (Q:∀u,PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u)),
      Continuous coord → (∀ θ, ‖angularVector coord θ‖ ≤ size) → (∀ θ,r • angularVector coord θ ∈ P) →
      ∀ (E E₀:T₀→ℝ) (O:Set X₀), IsOpen O →
      (∀ z : X₀ × V, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • z.2 ∈ P →
        ∀ (h':ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h',z),x),Y)] E₀) →
      (∀ u∈O,∀ b Y, ContDiffAt ℝ ∞ E (((h,b),u),Y)) →
      (∀ u∈O,∀ b Y, ‖E (((h,b),u),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) →
      ∀ x∈O,
      let key:=fun θ=>(w:ℝ) • (r • angularVector coord θ)
      (∀ θ, ∀ v:X₀ × V, ∀ Y:X₀, ∀ i≤(q-j)+m,
        ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,key θ)) (((h,v),0),Y)‖ ≤
          A*Real.exp (-c*‖Y‖^2)) →
      (∀ θ,∀ u∈T,FreshGridModes l KH (fun Y=>freshSpatialCut E w h x (key θ) g m Y (h • u))) →
      (∀ t:X₀,g t ≠ 0 → ∀χ:X₀→ℝ,χ =ᶠ[𝓝 x] (fun _=>1) →
        let H:=freshGridSheet E g χ h d
        ContDiff ℝ ∞ H → ∀θ,∀τ∈Icc (0:ℝ) 1,
        let Y:=siteOffset d x t
        ‖iteratedDeriv (p+1) (lineProfile (fun v:V=>frozenSiteTensor
          (fun b=>H ((w:ℝ) • v,b)) m (t,Y)) 0 (r • angularVector coord θ)) τ‖
           ≤ (‖g t‖*(B*Real.exp (-(c/2)*‖Y‖^2))) * (r*size)^(p+1)) →
      ContDiffAt ℝ ∞ (freshMixedGrid a f E₀ h w r s S count Q) x ∧
      (∀ᶠ y in 𝓝 x, Integrable (fun u=> freshCenterFlight E₀ w w
        (fun θ=>r • angularVector coord θ) a f h u y) ((volume:Measure X₀).prod ν)) ∧
      d^m*‖iteratedFDeriv ℝ m (freshMixedGrid a f E₀ h w r s S count Q) x‖ ≤
        (2*((F*B)*(r*size)^(p+1)/(p.factorial:ℝ)))*L + (C₁*((s:ℝ)/d)^N + C₂*h^q) := by
  obtain ⟨T,R,rp₀,fit,C₁,c₁,C₂,c₂,grid⟩ := fresh_spatial_actual (Z:=V) (Θ:=Θ)
    q j m N l KH ch c F A cp fn an damp
  obtain ⟨L,lp,angles⟩ := fresh_grid_directional_block (ν:=ν) (n:=n) (p:=p) (coord:=coord) (c/2) (half_pos cp)
  refine ⟨T,R,rp₀,fit,C₁,c₁,C₂,c₂,L,lp,?_⟩
  intro o t₀ tp w s h hh d sw K ck S a f signed sub cover g fj P r size rp sp
    count Q hc bounded mark E E₀ O op plateau regular cost x hx key paid mode rays
  have sg : ContDiff ℝ ∞ g := signed
  have dead (t) (ht : t ∉ K) : g t = 0 := by
    simp [g,image_eq_zero_of_notMem_tsupport ((fun hp => ht (cover hp)))]
  have bound (t) : ‖g t‖ ≤ F := by
    have price : ‖g t‖ ≤ F*h^j := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
        using fj.2 0 (Nat.zero_le _) t (mem_univ _)
    exact price.trans (mul_le_of_le_one_right fn (pow_le_one₀ hh.1.le hh.2))
  obtain ⟨χ,unit,sh⟩ := fresh_grid_sheet E g h d x O op hx sg regular
  let H := freshGridSheet E g χ h d
  let G := fun q => ∫ θ, H (key θ,q) ∂ν
  let pos := fun u : S => physicalLatticeSite s u.val
  let err := fun u t =>
      (∑ i, (Q u).weight i • H (key ((Q u).node i),(pos u,siteOffset d t (pos u)))) -
      G (pos u,siteOffset d t (pos u))
  let gap := fun t => ((s:ℝ)/d)^n • (∑ u ∈ S.attach,err u t)
  have ckey : Continuous key := ((angularVector_continuous coord hc).const_smul r).const_smul (w:ℝ)
  have sg₁ : ContDiff ℝ ∞ G := (fresh_grid_on_law H sh ν key ckey).1
  have off : ∀ t ∉ K, ∀ y, G (t,y) = 0 := by
    intro t ht y
    simp only [G,H,freshGridSheet,dead t ht,zero_mul,mul_zero,integral_zero]
  let H₁ := fun p : X₀ × X₀ => G (p.1,siteOffset d p.2 p.1)
  have sh₁ : ContDiff ℝ ∞ H₁ := by unfold H₁ siteOffset; fun_prop
  have si := (compact_center_integral_jet K ck H₁ sh₁ (fun t ht y => off t ht _)).1
  have sv : ContDiff ℝ ∞ (physicalLatticeError S s d G) :=
    ((ContDiff.sum (s:=S) (fun _ _ => sh₁.comp (contDiff_const.prodMk contDiff_id))).const_smul _).sub
      (si.const_smul _)
  have step := grid w s h hh sw K ck x g χ E sg dead fj unit ν key ckey (regular x hx) paid mode sh
  have ang := angles K ck s w h hh sw r size B F rp sp bn fn count Q hc bounded E x g χ m bound sh
    (by
      intro u θ τ ht Y
      by_cases live : g (pos u) ≠ 0
      · exact rays (pos u) live χ unit sh θ τ ht
      · have dead' : g (pos u) = 0 := not_not.mp live
        have zero : (fun v:V=>frozenSiteTensor
            (fun b=>H ((w:ℝ) • v,b)) m (pos u,Y)) = (fun _=>0) := by
          funext v
          simp only [frozenSiteTensor,H,freshGridSheet,dead',zero_mul,mul_zero,
            iteratedFDeriv_fun_zero,Pi.zero_apply]
        rw [zero]
        simp [lineProfile,dead'])
  have exactLaw : freshMixedGrid a f E₀ h w r s S count Q =ᶠ[𝓝 x]
      (gap + physicalLatticeError S s d G) := by
    filter_upwards [unit,op.mem_nhds hx] with u hu ou
    exact fresh_grid_masked_unclip (a:=a) (f:=f) tp signed.continuous sub plateau r s h c A hh.1 an cp S count Q hc mark
      u χ hu (regular u ou) (cost u ou)
  have sm : ContDiff ℝ ∞ gap := ang.1
  refine ⟨(sm.add sv).contDiffAt.congr_of_eventuallyEq exactLaw,?_,?_⟩
  · filter_upwards [op.mem_nhds hx] with y hy
    exact fresh_center_masked_integrable (a:=a) (f:=f) (b:=(w:ℝ)) tp w.property
      ((angularVector_continuous coord hc).const_smul r) mark ν signed.continuous sub plateau an cp (regular y hy) (cost y hy)
  rw [(exactLaw.iteratedFDeriv ℝ m).eq_of_nhds,
    iteratedFDeriv_add_apply (sm.contDiffAt.of_le (by simp)) (sv.contDiffAt.of_le (by simp))]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (s.property.le.trans sw) m)).trans
    (by rw [mul_add]; exact add_le_add ang.2 step)

/-- The centre density is a constant for both the observation and the
angular jet. All rays of a vanished masked site cost exactly zero.
In particular, a signed Picard difference is not passed to a square root
or differentiated in the angular variable. -/
theorem fresh_grid_directional_factor (E : T₀ → ℝ) (g χ : X₀ → ℝ)
    (h d w : ℝ) (z Y : X₀) (k ℓ : ℕ) (u : V) (τ C : ℝ)
    (smooth : ContDiff ℝ ∞ (freshGridSheet E (fun _=>1) χ h d)) :
    let read := fun f v =>
      frozenSiteTensor (fun q=>freshGridSheet E f χ h d (w • v,q)) k (z,Y)
    (g z ≠ 0 →
      ‖iteratedDeriv ℓ (lineProfile (read (fun _=>1)) 0 u) τ‖ ≤ C) →
    ‖iteratedDeriv ℓ (lineProfile (read g) 0 u) τ‖ ≤ ‖g z‖*C := by
  intro read paid
  let S := fun v : V × X₀ => freshGridSheet E (fun _=>1) χ h d (w • v.1,(z,v.2))
  have sr : ContDiff ℝ ∞ S :=
    smooth.comp ((contDiff_fst.const_smul _).prodMk (contDiff_const.prodMk contDiff_snd))
  have native : ContDiff ℝ ∞ (read (fun _=>1)) :=
    (spatial_slice_jet_smooth S sr k).comp (contDiff_id.prodMk contDiff_const)
  have factor (v : V) : read g v = g z • read (fun _=>1) v := by
    let J := fun y => S (v,y)
    have sj : ContDiff ℝ ∞ J := sr.comp (contDiff_const.prodMk contDiff_id)
    have same : (fun y=>freshGridSheet E g χ h d (w • v,(z,y))) = g z • J := by
      funext y
      simp only [J,S,Pi.smul_apply,smul_eq_mul,freshGridSheet,one_mul]
      ring
    change iteratedFDeriv ℝ k (fun y=>freshGridSheet E g χ h d (w • v,(z,y))) Y = _
    rw [same,iteratedFDeriv_const_smul_apply' (sj.contDiffAt.of_le (by simp))] <;> rfl
  have onRay : lineProfile (read g) 0 u = g z • lineProfile (read (fun _=>1)) 0 u := by
    funext v
    exact factor _
  by_cases live : g z = 0
  · rw [onRay,live,zero_smul] <;> simp
  have sp := lineProfile_contDiff native 0 u
  rw [onRay,iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_smul_apply'
    (sp.contDiffAt.of_le (by simp)),ContinuousMultilinearMap.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [iteratedDeriv_eq_iteratedFDeriv] using paid live) (norm_nonneg _)

/-- Put the original signed density path into the masked measurement
before estimating its angular part. Only the physical lattice term is
split into Picard increments. The angular rule at each address is fixed
throughout and is applied just to the terminal masked density. -/
theorem fresh_grid_signed_terminal_split {o : X₀} {t₀ : ℝ}
    (small : 0 < t₀) {P : Set V} (a : X₀ → ℝ) (bill : ℕ → X₀ → ℝ) (q : ℕ)
    (K : Set X₀) (ck : IsCompact K) (support : tsupport a ⊆ closedBall o (t₀/8))
    (inside : tsupport a ⊆ K) {E E₀ : T₀ → ℝ} (w step : Pos₀) {h : ℝ}
    (hh : 0 < h) (r c A : ℝ) (an : 0 ≤ A) (cp : 0 < c)
    (hc : Continuous coord) (mark : ∀ θ, r • angularVector coord θ ∈ P)
    (O : Set X₀) (op : IsOpen O) (x : X₀) (hx : x ∈ O)
    (plateau : ∀ z : X₀ × V, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • z.2 ∈ P →
      ∀ (h' : ℝ) (y Y : X₀), E =ᶠ[𝓝 (((h',z),y),Y)] E₀)
    (regular : ∀ u ∈ O, ∀ b Y, ContDiffAt ℝ ∞ E (((h,b),u),Y))
    (bound : ∀ u ∈ O, ∀ b Y, ‖E (((h,b),u),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let S := physicalLatticeSites K ck step
    ∀ (count : S → ℕ)
      (Q : ∀ u, PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u)),
    let first := fun t => a t^2*bill 0 t
    let delta := fun j t => a t^2*(bill (j+1) t-bill j t)
    ContDiff ℝ ∞ first → (∀ j < q,ContDiff ℝ ∞ (delta j)) →
    let d := (w:ℝ)*h
    let term := fun t => a t^2*bill q t
    ∃ χ : X₀ → ℝ, χ =ᶠ[𝓝 x] (fun _=>1) ∧
      let H := fun f : X₀ → ℝ => freshGridSheet E f χ h d
      let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
      let Haar := fun f t => ∫ θ,H f (key θ,t) ∂ν
      let pos := fun u : S => physicalLatticeSite (step:ℝ) u.val
      let angular := fun y =>
        ((step:ℝ)/d)^n • (∑ u ∈ S.attach,
          (∑ i,(Q u).weight i • H term (key ((Q u).node i),(pos u,siteOffset d y (pos u)))) -
            Haar term (pos u,siteOffset d y (pos u)))
      let spatial := fun f => physicalLatticeError S step d (Haar f)
      ContDiff ℝ ∞ (H (fun _=>1)) ∧ ContDiff ℝ ∞ (H term) ∧ ContDiff ℝ ∞ (H first) ∧
      (∀ j < q,ContDiff ℝ ∞ (H (delta j))) ∧
      freshMixedGrid a (bill q) E₀ h w r step S count Q =ᶠ[𝓝 x]
        (fun y => angular y + (spatial first y + ∑ j ∈ Finset.range q,spatial (delta j) y)) := by
  classical
  intro S count Q first delta sfirst sdelta d term
  have telescope (k : ℕ) :
      (fun t => a t^2*bill k t) = first + ∑ j ∈ Finset.range k,delta j := by
    induction k with
    | zero => simp [first]
    | succ k ih =>
      rw [Finset.sum_range_succ,←add_assoc,←ih]
      funext t
      simp only [Pi.add_apply,delta]
      ring
  have full : term = first + ∑ j ∈ Finset.range q,delta j := telescope q
  have st : ContDiff ℝ ∞ term := by
    rw [full]
    exact sfirst.add (ContDiff.sum (fun j hj=>sdelta j (Finset.mem_range.mp hj)))
  obtain ⟨χ,unit,sheetOne⟩ := fresh_grid_sheet E (fun _=>1) h d x O op hx contDiff_const regular
  refine ⟨χ,unit,?_⟩
  let H := fun f : X₀ → ℝ => freshGridSheet E f χ h d
  let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
  let Haar := fun f t => ∫ θ,H f (key θ,t) ∂ν
  let spatial := fun f => physicalLatticeError S step d (Haar f)
  have hk : Continuous key := ((angularVector_continuous coord hc).const_smul r).const_smul (w:ℝ)
  have sh (f : X₀ → ℝ) (smooth : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (H f) := by
    have eq : H f = fun v => f v.2.1 * H (fun _=>1) v := by
      funext v
      simp only [H,freshGridSheet,one_mul]
      ring
    rw [eq]
    exact (smooth.comp (contDiff_fst.comp contDiff_snd)).mul sheetOne
  have lawLinear (t : X₀ × X₀) :
      Haar term t = Haar first t + ∑ j∈Finset.range q,Haar (delta j) t := by
    have hlin (θ : Θ) : H term (key θ,t) =
        H first (key θ,t) + ∑ j∈Finset.range q,H (delta j) (key θ,t) := by
      simp only [H,freshGridSheet,full,Pi.add_apply,Finset.sum_apply,
        add_mul,Finset.sum_mul,mul_add,Finset.mul_sum]
    have i₀ : Integrable (fun θ=>H first (key θ,t)) ν :=
      compact_source_integrable ν _ ((sh _ sfirst).continuous.comp (hk.prodMk continuous_const))
    have ij (j) (hj : j ∈ Finset.range q) : Integrable (fun θ=>H (delta j) (key θ,t)) ν :=
      compact_source_integrable ν _
        ((sh _ (sdelta j (Finset.mem_range.mp hj))).continuous.comp (hk.prodMk continuous_const))
    change (∫ θ,H term (key θ,t) ∂ν) = _
    simp only [hlin]
    rw [integral_add i₀ (integrable_finsetSum _ ij),integral_finsetSum _ ij] <;> rfl
  have integrable (f : X₀ → ℝ) (sf : ContDiff ℝ ∞ f) (off : ∀ z∉K,f z = 0) (y : X₀) :
      Integrable (fun z => Haar f (z,siteOffset d y z)) := by
    have smooth := (fresh_grid_on_law (H f) (sh f sf) ν key hk).1
    have cont : Continuous (fun z=>Haar f (z,siteOffset d y z)) :=
      smooth.continuous.comp (show Continuous (fun z:X₀=>(z,siteOffset d y z)) by
        unfold siteOffset
        fun_prop)
    apply cont.integrable_of_hasCompactSupport (HasCompactSupport.intro ck ?_)
    intro z hz
    simp only [Haar,H,freshGridSheet,off z hz,zero_mul,mul_zero,integral_zero]
  have off₀ (z) (hz : z ∉ K) : first z = 0 := by
    have ha : z ∉ tsupport a := fun ht=>hz (inside ht)
    simp [first,image_eq_zero_of_notMem_tsupport ha]
  have offj (j z) (hz : z ∉ K) : delta j z = 0 := by
    have ha : z ∉ tsupport a := fun ht=>hz (inside ht)
    simp [delta,image_eq_zero_of_notMem_tsupport ha]
  have spatialLinear (y : X₀) :
      spatial term y = spatial first y + ∑ j ∈ Finset.range q,spatial (delta j) y := by
    have i₀ := integrable first sfirst off₀ y
    have ij (j) (hj : j ∈ Finset.range q) := integrable _ (sdelta j (Finset.mem_range.mp hj)) (offj j) y
    have int :
        (∫ z : X₀, Haar term (z,siteOffset d y z)) =
          (∫ z : X₀, Haar first (z,siteOffset d y z)) +
            ∑ j∈Finset.range q,∫ z : X₀, Haar (delta j) (z,siteOffset d y z) := by
      simp only [lawLinear]
      rw [integral_add i₀ (integrable_finsetSum _ ij),integral_finsetSum _ ij]
    have finite :
        (∑ u ∈ S,Haar term (physicalLatticeSite step u,siteOffset d y (physicalLatticeSite step u))) =
          (∑ u ∈ S,Haar first (physicalLatticeSite step u,siteOffset d y (physicalLatticeSite step u))) +
            ∑ j ∈ Finset.range q,∑ u ∈ S,Haar (delta j)
              (physicalLatticeSite step u,siteOffset d y (physicalLatticeSite step u)) := by
      simp only [lawLinear,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s:=S) (t:=Finset.range q)]
    simp only [spatial,physicalLatticeError,int,finite,smul_add,Finset.smul_sum,Finset.sum_sub_distrib]
    abel
  refine ⟨sheetOne,sh _ st,sh _ sfirst,fun j hj=>sh _ (sdelta j hj),?_⟩
  filter_upwards [unit,op.mem_nhds hx] with y hy hyO
  have unclip := fresh_grid_masked_unclip (a:=a) (f:=bill q) small st.continuous support
    plateau r step h c A hh an cp S count Q hc mark y χ hy (regular y hyO) (bound y hyO)
  exact unclip.trans (congrArg (_ + ·) (spatialLinear y))

#print axioms fresh_grid_directional_factor
#print axioms fresh_grid_signed_terminal_split
#print axioms fresh_rule_directional_average
#print axioms fresh_grid_directional_site
#print axioms fresh_joint_directional_increment
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
