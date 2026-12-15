import CriticalEmbedding.Feedback.FreshCenterGridAxis
import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass

noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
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
local notation "Idx" => Fin n → ℤ

private def freshAngleTranslation : V →L[ℝ] T₀ :=
  (((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ X₀ V)).prod
    (0 : V →L[ℝ] X₀)).prod (0 : V →L[ℝ] X₀)

private theorem fresh_grid_read_lift (E : T₀ → ℝ) (f χ : X₀ → ℝ)
    (w : Pos₀) (h : ℝ) (x : X₀) (unit : χ =ᶠ[𝓝 x] fun _ => 1)
    (regular : ∀ p Y, ContDiffAt ℝ ∞ E (((h,p),x),Y)) (v : V) (k : ℕ) (y : X₀) :
    let d := (w:ℝ)*h
    let H := freshGridSheet E f χ h d
    let U := freshCenterZoom E w x (x,0)
    let b : T₀ := (((h,((-h) • y,0)),0),y)
    frozenSiteTensor (fun p => H ((w:ℝ) • v,p)) k (x-d • y,y) =
      f (x-d • y) • freshReceiverAxis U (freshGridObservation h) freshAngleTranslation b k v := by
  intro d H U b
  let L : V →L[ℝ] T₀ := freshAngleTranslation
  let a := (((h,0),0),0) + freshGridMotion (Z:=V) h y
  let z := (w:ℝ) • v
  have eq : freshCenterZoom E w x (x,z) = fun q => U (L v+q) := by
    funext q
    simp only [U,L,freshAngleTranslation,freshCenterZoom,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.inr_apply,Prod.fst_add,Prod.snd_add,
      zero_add,smul_add]
    simp [z,←add_assoc,Prod.mk_add_mk]
  have summ : L v + a = b + L v := by
    simp [a,b,L,freshAngleTranslation,freshGridMotion]
  have read := congrFun (fresh_grid_fiber E w h x z (fun p => H (z,p)) f
    (fresh_grid_sheet_read E f χ h d x unit z)
    (fun t => regular (t,z)) k) y
  change _ = f (x-d • y) •
    (iteratedFDeriv ℝ k (freshCenterZoom E w x (x,z)) a).compContinuousLinearMap
      (fun _ => freshGridObservation h) at read
  rw [eq,iteratedFDeriv_comp_add_left,summ] at read
  exact read

/-- The angular derivative is in the *zoomed* variable. The unscaled
argument of the same physical law is w·r·θ. There is no r/w charge. -/
theorem fresh_grid_angular
    (Q : PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) N)
    (hc : Continuous coord) (E : T₀ → ℝ) (w : Pos₀) {h : ℝ}
    (hh : h ∈ Icc (0:ℝ) 1) (x y : X₀) (f χ : X₀ → ℝ)
    (unit : χ =ᶠ[𝓝 x] fun _ => 1) (k : ℕ)
    (r size A : ℝ) (rp : 0 ≤ r) (an : 0 ≤ A) (bounded : ∀ θ, ‖angularVector coord θ‖ ≤ size)
    (regular : ∀ p Y, ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (price : ∀ v : X₀ × V,
      ‖iteratedFDeriv ℝ (p+1+k) (freshCenterZoom E w x (x,0)) (((h,v),0),y)‖ ≤ A) :
    let d := (w:ℝ)*h
    let H := freshGridSheet E f χ h d
    let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
    let read := fun θ => frozenSiteTensor (fun q => H (key θ,q)) k (x-d • y,y)
    ‖(∑ i, Q.weight i • read (Q.node i)) - ∫ θ,read θ ∂ν‖ ≤
      2*((‖f (x-d • y)‖*A)*(r*size)^(p+1)/(p.factorial : ℝ)) := by
  intro d H key read
  let U := freshCenterZoom E w x (x,0)
  let b : T₀ := (((h,((-h) • y,0)),0),y)
  let L : V →L[ℝ] T₀ := freshAngleTranslation
  let B := freshGridObservation (n:=n) (Z:=V) h
  let g := freshReceiverAxis U B L b k
  have low : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro u
    simp [L,freshAngleTranslation,Prod.norm_def]
  have high : ‖B‖ ≤ 1 := (fresh_grid_axes hh).1
  have act (v : V) : b+L v = (((h,((-h) • y,v)),0),y) := by
    simp [b,L,freshAngleTranslation]
  have reg (v : V) : ContDiffAt ℝ ∞ U (b+L v) := by
    rw [act]
    apply ContDiffAt.comp (g:=E)
      (f:=fun t:T₀ => (((t.1.1.1,(x,(0:V))+(w:ℝ) • t.1.1.2),x+(w:ℝ) • t.1.2),t.2))
    · simp only [smul_zero,add_zero]
      exact regular _ _
    · fun_prop
  have gs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr
    (fun v => (fresh_receiver_axis U B L b k v (reg v) 0).1)
  let F := f (x-d • y) • g
  have fee (v : V) : ‖iteratedFDeriv ℝ (p+1) F v‖ ≤ ‖f (x-d • y)‖*A := by
    unfold F
    rw [iteratedFDeriv_const_smul_apply (gs.contDiffAt.of_le (by simp)),norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (fresh_receiver_axis U B L b k v (reg v) (p+1)).2.trans ?_
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) high)).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) low)).trans ?_
    rw [act]
    exact price _
  have axis : read = fun θ => F (r • angularVector coord θ) :=
    funext fun θ => fresh_grid_read_lift E f χ w h x unit regular _ k y
  rw [axis]
  exact fresh_rule_on_rays Q hc F univ isOpen_univ (gs.const_smul (f (x-d • y))).contDiffOn
    r size _ rp (by positivity) bounded (fun _ _ _ => ⟨mem_univ _,fee _⟩)


/-- Error at a single site, keeping its own positive rule (the cardinal
does not have to be the same as at the next site). -/
theorem fresh_grid_site
    (Q : PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) N)
    (hc : Continuous coord) (E : T₀ → ℝ) (w : Pos₀) {h : ℝ}
    (hh : h ∈ Ioc (0:ℝ) 1) (x t : X₀) (f χ : X₀ → ℝ)
    (unit : χ =ᶠ[𝓝 x] fun _ => 1) (k : ℕ)
    (r size A : ℝ) (rp : 0 ≤ r) (an : 0 ≤ A) (bounded : ∀ θ, ‖angularVector coord θ‖ ≤ size)
    (regular : ∀ p Y, ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (price : ∀ v : X₀ × V,
      ‖iteratedFDeriv ℝ (p+1+k) (freshCenterZoom E w x (x,0))
        (((h,v),0),siteOffset ((w:ℝ)*h) x t)‖ ≤ A) :
    let d := (w:ℝ)*h
    let H := freshGridSheet E f χ h d
    let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
    let G := fun q => ∫ θ, H (key θ,q) ∂ν
    let err := fun u =>
      (∑ i, Q.weight i • H (key (Q.node i),(t,siteOffset d u t))) - G (t,siteOffset d u t)
    ContDiff ℝ ∞ H → ContDiff ℝ ∞ err ∧
      (w:ℝ)^k * ‖iteratedFDeriv ℝ k err x‖ ≤
        ((w:ℝ)/d)^k * (2*((‖f t‖*A)*(r*size)^(p+1)/(p.factorial : ℝ))) := by
  intro d H key G err sh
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
  have hit : x-d • y=t := offset_original_site hd.ne' x t
  let obs := fun θ => frozenSiteTensor (fun q => H (key θ,q)) k (t,y)
  have actual := fresh_grid_angular Q hc E w ⟨hh.1.le,hh.2⟩ x y f χ unit k r size A
    rp an bounded regular price
  dsimp only at actual
  rw [hit] at actual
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
      2*((‖f t‖*A)*(r*size)^(p+1)/(p.factorial : ℝ)) := by
    rw [dilation]
    exact actual
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hd k)] at bill
  have full := mul_le_mul_of_nonneg_left bill (pow_nonneg (div_nonneg w.property.le hd.le) k)
  rwa [←mul_assoc,←mul_pow,div_mul_cancel₀ _ hd.ne'] at full


/-- All positive rules may have different counts and different nodes.
The width gain is paid only once, after forming both signed errors. -/
theorem fresh_grid_angles (c : ℝ) (pc : 0 < c) :
    ∃ L > (0:ℝ), ∀ (K : Set X₀) (ck : IsCompact K) (s w : Pos₀) (h : ℝ),
    h ∈ Ioc (0:ℝ) 1 → let d := (w:ℝ)*h
    (s:ℝ) ≤ d → let S := physicalLatticeSites K ck s
    ∀ (r size A F : ℝ), 0 ≤ r → 0 ≤ size → 0 ≤ A → 0 ≤ F →
    ∀ (count : S → ℕ)
      (Q : ∀ u, PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u)),
    Continuous coord → (∀ θ, ‖angularVector coord θ‖ ≤ size) →
    ∀ (E : T₀ → ℝ) (x : X₀) (f χ : X₀ → ℝ) (k : ℕ),
    χ =ᶠ[𝓝 x] (fun _ => 1) → (∀ t, ‖f t‖ ≤ F) →
    (∀ b Y, ContDiffAt ℝ ∞ E (((h,b),x),Y)) →
    (∀ v : X₀ × V, ∀ y : X₀,
      ‖iteratedFDeriv ℝ (p+1+k) (freshCenterZoom E w x (x,0)) (((h,v),0),y)‖ ≤
        A*Real.exp (-c*‖y‖^2)) →
    let H := freshGridSheet E f χ h d
    let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
    let G := fun q => ∫ θ, H (key θ,q) ∂ν
    let pos := fun u : S => physicalLatticeSite (s:ℝ) u.val
    let err := fun u t =>
      (∑ i, (Q u).weight i • H (key ((Q u).node i),(pos u,siteOffset d t (pos u)))) -
        G (pos u,siteOffset d t (pos u))
    let gap := fun t => ((s:ℝ)/d)^n • (∑ u ∈ S.attach,err u t)
    ContDiff ℝ ∞ H →
    ContDiff ℝ ∞ gap ∧ (w:ℝ)^k * ‖iteratedFDeriv ℝ k gap x‖ ≤
      ((w:ℝ)/d)^k * (2*((F*A)*(r*size)^(p+1)/(p.factorial : ℝ))) * L := by
  obtain ⟨L,lp,grid⟩ := exists_original_physical_gaussian_lattice_mass n c pc
  refine ⟨L,lp,?_⟩
  intro K ck s w h hh d small S r size A F rp sp an fn count Q hc bounded E x f χ k
    unit fv regular price H key G pos err gap sh
  let ess := fun u => Real.exp (-c*‖siteOffset d x (pos u)‖^2)
  let rate := ((w:ℝ)/d)^k * (2*((F*A)*(r*size)^(p+1)/(p.factorial : ℝ)))
  have hd : 0 < d := mul_pos w.property hh.1
  have wp := w.property
  have rn : 0 ≤ rate := by unfold rate; positivity
  have each (u:S) : ContDiff ℝ ∞ (err u) ∧
      (w:ℝ)^k * ‖iteratedFDeriv ℝ k (err u) x‖ ≤ rate * ess u := by
    have pe : 0 ≤ ess u := (Real.exp_pos _).le
    have one := fresh_grid_site (Q u) hc E w hh x (pos u) f χ unit k r size
      (A*ess u) rp (mul_nonneg an pe) bounded regular
      (fun v => price v (siteOffset d x (pos u))) sh
    refine ⟨one.1,one.2.trans ?_⟩
    have exactFee := mul_le_mul_of_nonneg_right (fv (pos u))
      (show 0 ≤ ((w:ℝ)/d)^k * (2*((A*ess u)*(r*size)^(p+1)/(p.factorial:ℝ))) by positivity)
    unfold rate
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
    (norm_sum_le _ _) (pow_nonneg w.property.le k)) jac).trans ?_
  rw [Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => (each u).2)) jac).trans ?_
  rw [←Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left total rn


/-- Literal finite expression after removing the spatial and angular
extensions. The mask is that of the center, **not the observer**. -/
def freshMixedGrid (a f : X₀ → ℝ) (E₀ : T₀ → ℝ) (h w r s : ℝ)
    (S : Finset Idx) (count : S → ℕ)
    (Q : ∀ u, PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u))
    (x : X₀) : ℝ :=
  let d := w*h
  (s/d)^n • (∑ u ∈ S.attach, let t := physicalLatticeSite s u.val
      ∑ i, (Q u).weight i • (a t^2 * f t * E₀ (((h,(t,w • (r • angularVector coord
        ((Q u).node i)))),x),siteOffset d x t))) -
    ∫ z, freshCenterFlight E₀ w w (fun θ => r • angularVector coord θ)
      a f h z x ∂((volume : Measure X₀).prod ν)

theorem fresh_grid_masked_unclip {o : X₀} {t₀ : ℝ} (small : 0 < t₀) {P : Set V}
    {a f : X₀ → ℝ} (smoothDensity : Continuous (fun t => a t^2 * f t))
    (support : tsupport a ⊆ closedBall o (t₀/8))
    {E E₀ : T₀ → ℝ} {w : Pos₀}
    (plateau : ∀ z : X₀ × V, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (r s h c A : ℝ) (hp : 0 < h) (an : 0 ≤ A) (cp : 0 < c)
    (S : Finset Idx) (count : S → ℕ)
    (Q : ∀ u, PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u))
    (hc : Continuous coord) (mark : ∀ θ, r • angularVector coord θ ∈ P)
    (x : X₀) (χ : X₀ → ℝ) (unit : χ x = 1)
    (regular : ∀ b Y,ContDiffAt ℝ ∞ E (((h,b),x),Y))
    (cost : ∀ b Y, ‖E (((h,b),x),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let d := (w:ℝ)*h
    let H := freshGridSheet E (fun t => a t^2*f t) χ h d
    let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
    let G := fun q => ∫ θ, H (key θ,q) ∂ν
    let pos := fun u : S => physicalLatticeSite s u.val
    let err := fun u t =>
      (∑ i, (Q u).weight i • H (key ((Q u).node i),(pos u,siteOffset d t (pos u)))) -
        G (pos u,siteOffset d t (pos u))
    freshMixedGrid a f E₀ h w r s S count Q x =
      (s/d)^n • (∑ u ∈ S.attach,err u x) + physicalLatticeError S s d G x := by
  intro d H key G pos err
  let point := fun θ => r • angularVector coord θ
  have pt : Continuous point := (angularVector_continuous coord hc).const_smul r
  have hd : 0 < d := mul_pos w.property hp
  have agree (t Y : X₀) (he : t+d • Y=x) (θ : Θ) :
      H (key θ,(t,Y)) = a t^2*f t*E₀ (((h,(t,key θ)),x),Y) := by
    unfold H freshGridSheet
    simp only [he,unit,one_mul]
    by_cases yes : t ∈ tsupport a
    · have live := closedBall_subset_closedBall (show t₀/8 ≤ 3*(3*t₀/16)/4 by linarith only [small])
        (support yes)
      have marked : (w:ℝ)⁻¹ • key θ ∈ P := by
        unfold key
        rw [inv_smul_smul₀ w.property.ne']
        exact mark θ
      rw [(plateau (t,key θ) live marked h x Y).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport yes]
  have integralHit : (d^n)⁻¹ • (∫ z : X₀,G (z,siteOffset d x z)) =
      ∫ z, freshCenterFlight E₀ w w point a f h z x ∂((volume : Measure X₀).prod ν) := by
    have ok := fresh_center_masked_integrable (a:=a) (f:=f) small w.property pt mark ν smoothDensity support plateau
      (b:=(w:ℝ)) an cp regular cost
    rw [←shiftedBanachSource_original_volume G hd x,integral_prod _ ok]
    apply integral_congr_ae
    apply ae_of_all
    intro Y
    apply integral_congr_ae
    apply ae_of_all
    intro θ
    simpa only [freshCenterFlight,mul_comm h (w:ℝ)] using
      agree (x-d • Y) Y (sub_add_cancel _ _) θ
  have back (u:S) : pos u + d • siteOffset d x (pos u) = x :=
    (sub_eq_iff_eq_add.mp (offset_original_site hd.ne' x (pos u))).symm
  have cell (u:S) : err u x =
      (∑ i,(Q u).weight i • (a (pos u)^2*f (pos u) *
        E₀ (((h,(pos u,key ((Q u).node i))),x),siteOffset d x (pos u)))) -
        G (pos u,siteOffset d x (pos u)) := by
    unfold err
    simp_rw [agree _ _ (back u)]
  have regroup : (∑ u ∈ S.attach,G (pos u,siteOffset d x (pos u))) =
      ∑ t ∈ S,G (physicalLatticeSite s t,siteOffset d x (physicalLatticeSite s t)) := by
    unfold pos
    exact Finset.sum_attach S (fun t:Idx => G (physicalLatticeSite s t,siteOffset d x (physicalLatticeSite s t)))
  simp only [physicalLatticeError,cell,Finset.sum_sub_distrib,smul_sub,regroup,integralHit]
  rw [sub_add_sub_cancel]
  rfl


theorem fresh_grid_unclip {o : X₀} {t₀ : ℝ} (small : 0 < t₀) {P : Set V}
    {a f : X₀ → ℝ} (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f)
    (support : tsupport a ⊆ closedBall o (t₀/8))
    {E E₀ : T₀ → ℝ} {w : Pos₀}
    (plateau : ∀ z : X₀ × V, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (r s h c A : ℝ) (hp : 0 < h) (an : 0 ≤ A) (cp : 0 < c)
    (S : Finset Idx) (count : S → ℕ)
    (Q : ∀ u, PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u))
    (hc : Continuous coord) (mark : ∀ θ, r • angularVector coord θ ∈ P)
    (x : X₀) (χ : X₀ → ℝ) (unit : χ x = 1)
    (regular : ∀ b Y,ContDiffAt ℝ ∞ E (((h,b),x),Y))
    (cost : ∀ b Y, ‖E (((h,b),x),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let d := (w:ℝ)*h
    let H := freshGridSheet E (fun t => a t^2*f t) χ h d
    let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
    let G := fun q => ∫ θ, H (key θ,q) ∂ν
    let pos := fun u : S => physicalLatticeSite s u.val
    let err := fun u t =>
      (∑ i, (Q u).weight i • H (key ((Q u).node i),(pos u,siteOffset d t (pos u)))) -
        G (pos u,siteOffset d t (pos u))
    freshMixedGrid a f E₀ h w r s S count Q x =
      (s/d)^n • (∑ u ∈ S.attach,err u x) + physicalLatticeError S s d G x := by
  exact fresh_grid_masked_unclip (a:=a) (f:=f) small ((sa.continuous.pow 2).mul sf.continuous)
    support plateau r s h c A hp an cp S count Q hc mark x χ unit regular cost

/-- Simultaneous spatial and angular estimate, with the full loss of
each observing derivative retained. The only prices are the mask times
density and the same normalized sheet price already used in the Picard
step. The orders and angular layout precede the chosen physical grid. -/
theorem fresh_grid_joint (coord : Θ → σ → ℝ) (p N : ℕ) (c : ℝ) (cp : 0 < c) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ (o : X₀) (t₀ : ℝ), 0<t₀ →
    ∀ (w s : Pos₀) (h : ℝ), h ∈ Ioc (0:ℝ) 1 → let d := (w:ℝ)*h
    (s:ℝ) ≤ d → ∀ (K : Set X₀) (ck : IsCompact K), let S := physicalLatticeSites K ck s
    ∀ (a f : X₀ → ℝ) (F : ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ f →
    tsupport a ⊆ closedBall o (t₀/8) → tsupport a ⊆ K →
    WeightedJetBound (N+n+1) w univ (fun t => a t^2*f t) F →
    ∀ (P : Set V) (r size A : ℝ), 0 ≤ r → 0 ≤ size → 0 ≤ A →
    ∀ (count : S → ℕ)
      (Q : ∀ u, PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coord) (count u)),
    Continuous coord → (∀ θ, ‖angularVector coord θ‖ ≤ size) → (∀ θ, r • angularVector coord θ ∈ P) →
    ∀ (E E₀ : T₀ → ℝ) (O : Set X₀), IsOpen O →
    (∀ z : X₀ × V, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀) →
    (∀ u ∈ O, ∀ b Y, ContDiffAt ℝ ∞ E (((h,b),u),Y)) →
    ∀ (k : ℕ),
      (∀ u ∈ O, ∀ b v : X₀ × V, ∀ y : X₀, ∀ i ≤ max (N+n+1) (p+1)+k,
        ‖iteratedFDeriv ℝ i (freshCenterZoom E w u b) (((h,v),0),y)‖ ≤
          A*Real.exp (-c*‖y‖^2)) →
    ∀ x ∈ O, (w:ℝ)^k*‖iteratedFDeriv ℝ k (freshMixedGrid a f E₀ h w r s S count Q) x‖ ≤
      ((w:ℝ)/d)^k * (2*((F*A)*(r*size)^(p+1)/(p.factorial : ℝ))) * L +
      ((w:ℝ)/d)^k * (C*((s:ℝ)/d)^N) * (((N+n+1+1:ℕ):ℝ) *
        ∫ y : X₀, ((2:ℝ)^(N+n+1)*F*A)*Real.exp (-c*‖y‖^2)) := by
  obtain ⟨C,cn,spatial⟩ := fresh_grid_spatial (n:=n) (Z:=V) (Θ:=Θ) N
  obtain ⟨L,ln,angles⟩ := fresh_grid_angles (ν:=ν) (n:=n) (p:=p) (coord:=coord) c cp
  refine ⟨C,L,cn,ln,?_⟩
  intro o t₀ tp w s h hh d sw K ck S a f F sa sf sub cover fj P r size A rp sp an
    count Q hc bounded mark E E₀ O op plateau regular k paid x hx
  let g := fun t => a t^2 * f t
  have sg : ContDiff ℝ ∞ g := (sa.pow 2).mul sf
  have dead (t) (ht : t ∉ K) : g t = 0 := by
    simp [g,image_eq_zero_of_notMem_tsupport ((fun h => ht (cover h)))]
  have bound (t) : ‖g t‖ ≤ F := by
    simpa only [g,pow_zero,one_mul,norm_iteratedFDeriv_zero]
      using fj.2 0 (Nat.zero_le _) t (mem_univ _)
  obtain ⟨χ,unit,sh⟩ := fresh_grid_sheet E g h d x O op hx sg regular
  let H := freshGridSheet E g χ h d
  let key := fun θ => (w:ℝ) • (r • angularVector coord θ)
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
  have step := spatial w s h hh sw K ck x g χ F sg dead fj unit E c A cp an k ν key ckey
    (regular x hx) (fun t v y i hi => paid x hx (x,t) v y i
      (hi.trans (Nat.add_le_add_right (le_max_left _ _) _))) sh
  have ang := angles K ck s w h hh sw r size A F rp sp an fj.1 count Q hc bounded E x g χ k unit
    bound (regular x hx) (fun v y => paid x hx (x,0) v y _
      (Nat.add_le_add_right (le_max_right _ _) _)) sh
  have exactLaw : freshMixedGrid a f E₀ h w r s S count Q =ᶠ[𝓝 x]
      (gap + physicalLatticeError S s d G) := by
    filter_upwards [unit,op.mem_nhds hx] with u hu ou
    exact fresh_grid_unclip tp sa sf sub plateau r s h c A hh.1 an cp S count Q hc mark
      u χ hu (regular u ou) (fun b Y => by
        simpa only [norm_iteratedFDeriv_zero,freshCenterZoom,smul_zero,add_zero] using
          paid u ou b 0 Y 0 (Nat.zero_le _))
  have sm : ContDiff ℝ ∞ gap := ang.1
  rw [(exactLaw.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_add_apply (sm.contDiffAt.of_le (by simp)) (sv.contDiffAt.of_le (by simp))]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le k)).trans
    (by rw [mul_add]; exact add_le_add ang.2 step)


/-- Request the degree **before** the layout.  The same N=p+1 serves
the spatial rule and the angular rule. The m in this price can be the
source quotation's sampling grade, not the result of an installation. -/
theorem fresh_grid_exponents {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (m p : ℕ) (enough : 9/8 + (3+1/32)*blockExponent stage + m*fourthExitSlope stage <
      ((p+1:ℕ):ℝ)*par.β)
    (a : ℝ) (ap : 0 < a) (a₁ : a ≤ 1) (k : ℕ) (hk : k ≤ m) :
    let e := blockExponent stage
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let step := d*a^par.β
    0 < step ∧ step ≤ d ∧
      gain*(w/d)^k*(step/d)^(p+1) ≤ a^(9/8:ℝ) ∧
      ∀ r ≥ (0:ℝ), gain*(w/d)^k*(r*a^par.β)^(p+1) ≤ r^(p+1)*a^(9/8:ℝ) := by
  intro e w d gain step
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have quotient : step/d = a^par.β := by
    dsimp only [step]
    rw [mul_div_cancel_left₀ _ dp.ne']
  have ratio : w/d = a^(-fourthExitSlope stage) := by
    dsimp only [w,d]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ap.le,
      ←Real.rpow_mul ap.le,←Real.rpow_sub ap]
    congr 1
    ring
  have paid : gain*(w/d)^k*(a^par.β)^(p+1) ≤ a^(9/8:ℝ) := by
    unfold gain
    rw [ratio,←Real.rpow_mul_natCast ap.le,←Real.rpow_mul_natCast ap.le,
      ←Real.rpow_mul ap.le,←Real.rpow_add ap,←Real.rpow_add ap,←Real.rpow_add ap]
    apply Real.rpow_le_rpow_of_exponent_ge ap a₁
    have bound := mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ (m:ℝ) by exact_mod_cast hk) (fourthExitSlope_spec stage).1.le
    unfold e
    linarith only [enough,bound]
  refine ⟨mul_pos dp (Real.rpow_pos_of_pos ap _),
    mul_le_of_le_one_right dp.le (Real.rpow_le_one ap.le a₁ par.beta_pos.le),
    by rw [quotient]; exact paid,?_⟩
  intro r rn
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left paid (pow_nonneg rn _)

#print axioms fresh_grid_exponents
#print axioms fresh_grid_angular
#print axioms fresh_grid_angles
#print axioms fresh_grid_masked_unclip
#print axioms fresh_grid_unclip
#print axioms fresh_grid_joint
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
