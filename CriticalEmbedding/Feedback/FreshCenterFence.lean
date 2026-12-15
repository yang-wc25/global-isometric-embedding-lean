import CriticalEmbedding.Feedback.FreshCenterFlight

noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology MatrixOrder ComplexOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {n m : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "X₀" => CriticalEmbedding.E n
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)
local notation "Pos₀" => {v : ℝ // 0 < v}


variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [SecondCountableTopology Θ]

local notation "T₀" => (((ℝ × (X₀ × Z)) × X₀) × X₀)


/-- Once a mark leaves the observer plateau, its displacement consumes a
full coarse bump radius. The order here is independent of the material
jet order, since it is paid from the offset Gaussian alone. -/
theorem fresh_fence_mark (N:ℕ) (w:Pos₀) {b d c A B C:ℝ}
    (wb:(w:ℝ)≤24*b) (dn:0≤d) (cp:0<c) (an:0≤A)
    (o Y:X₀) (O:Set X₀) (op:IsOpen O) (g φ F:X₀→ℝ)
    (mask:ForcingJet m w univ univ g B) (cut:ForcingJet m w univ univ φ C)
    (support:tsupport g ⊆ closedBall o (4*b))
    (plateau:∀x∈closedBall o (5*b),φ =ᶠ[𝓝 x] (fun _=>0))
    (obs:ForcingJet m w O O F (A*Real.exp (-c*‖Y‖^2))) :
    let K:=(2:ℝ)^m*C*((2:ℝ)^m*B*A)
    let factor:=(24:ℝ)^N*((N.factorial:ℝ)*Real.exp (1+1/(2*c)))
    ForcingJet m w O O (fun x=>φ x*(g (x-d • Y)*F x))
      (K*factor*(d/(w:ℝ))^N*Real.exp (-(c/2)*‖Y‖^2)) := by
  intro K factor
  have wp:=w.property
  have bp:0<b:=by linarith only [wb,wp]
  have bn:=mask.budget.2.1
  have cn:=cut.budget.2.1
  have nonneg:0≤K*factor*(d/(w:ℝ))^N*Real.exp (-(c/2)*‖Y‖^2):=by unfold K factor;positivity
  have cover:ForcingJet m w O O φ C:=by
    have sm:=cut.smooth.mono (subset_univ O)
    exact ⟨sm,sm.of_le (by simp),cn,fun k hk x _=>cut.budget.2.2 k hk x (mem_univ _)⟩
  have drift:ForcingJet m w O O (fun x=>g (x-d • Y)) B:=by
    let t:= -(d • Y)
    have smooth:ContDiff ℝ ∞ (fun x=>g (t+x)):=
      (contDiffOn_univ.mp mask.smooth).comp (contDiff_const.add contDiff_id)
    have agree:(fun x=>g (x-d • Y))=(fun x=>g (t+x)):=by
      funext x
      rw [sub_eq_neg_add]
    rw [agree]
    refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),bn,?_⟩
    intro k hk x _
    rw [iteratedFDeriv_comp_add_left]
    exact mask.budget.2.2 k hk _ (mem_univ _)
  have paid:=ForcingJet.product op Subset.rfl cover (ForcingJet.product op Subset.rfl drift obs)
  by_cases far:b≤d*‖Y‖
  · apply paid.increase
    have scaled:1≤(24:ℝ)*(d/(w:ℝ))*(1+‖Y‖):=by
      rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ wp]
      linarith only [wb,far,dn]
    have hn:0≤d/(w:ℝ):=div_nonneg dn wp.le
    have pn:0≤K:=by unfold K;positivity
    calc
      _ = K*Real.exp (-c*‖Y‖^2):=by unfold K;ring
      _ ≤ K*((24*(d/(w:ℝ))*(1+‖Y‖))^N*Real.exp (-c*‖Y‖^2)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le
          (one_le_pow₀ scaled)) pn
      _ = K*((24:ℝ)^N*(d/(w:ℝ))^N)*((1+‖Y‖)^N*Real.exp (-c*‖Y‖^2)):=by
          rw [mul_pow,mul_pow];ring
      _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left
            (absorb_gaussian_power N cp ‖Y‖ (norm_nonneg _)) (by positivity :
              0≤K*((24:ℝ)^N*(d/(w:ℝ))^N))).trans_eq ?_
          unfold factor
          ring
  · have zero:(fun x=>φ x*(g (x-d • Y)*F x))=(0:X₀→ℝ):=by
      funext x
      by_cases live:x-d • Y∈tsupport g
      · have move:dist x (x-d • Y)=d*‖Y‖:=by
          rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg dn]
        have hit:x∈closedBall o (5*b):=mem_closedBall.mpr (by
          linarith only [dist_triangle x (x-d • Y) o,mem_closedBall.mp (support live),
            move,lt_of_not_ge far])
        simp only [(plateau x hit).eq_of_nhds,zero_mul,Pi.zero_apply]
      simp [image_eq_zero_of_notMem_tsupport live]
    rw [zero]
    have vanish:=ForcingJet.scale op Subset.rfl (0:ℝ) paid
    simp only [abs_zero,zero_mul,zero_smul] at vanish
    exact vanish.increase nonneg


/-- The uncut integral is not compactly supported. Estimate its actual
outer part, without inserting any cutoffs into the elected columns.
The order N is paid from the Gaussian, not extra derivatives of g. -/
theorem fresh_fence_integral (N:ℕ) (w:Pos₀) {b d c A B C:ℝ}
    (wb:(w:ℝ)≤24*b) (dn:0≤d) (dw:d≤(w:ℝ)) (cp:0<c) (an:0≤A)
    (o:X₀) (O:Set X₀) (op:IsOpen O) (a f χ:X₀→ℝ)
    (mask:ForcingJet m w univ univ (fun z=>a z^2*f z) B)
    (cut:ForcingJet m w univ univ (fun x=>1-χ x) C)
    (support:tsupport a ⊆ closedBall o (4*b))
    (plateau:∀x∈closedBall o (5*b),χ =ᶠ[𝓝 x] (fun _=>1))
    (ν:Measure Θ) [IsFiniteMeasure ν] (point:Θ→Z) (pt:Continuous point)
    (P:Set Z) (marked:∀θ,point θ∈P) (E E₀:T₀→ℝ)
    (flat:∀ z:X₀ × Z,z.1 ∈ closedBall o (3*(3*(32*b)/16)/4) → (w:ℝ)⁻¹ • z.2∈P →
      ∀ (h:ℝ) (x Y:X₀),E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (regular:∀ x∈O,∀ h∈Icc (0:ℝ) 1,∀ p:X₀×Z,∀Y:X₀,ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (joint:∀ x∈O,∀ p:X₀×Z,∀ h∈Icc (0:ℝ) 1,∀ v:X₀×Z,∀Y:X₀,∀i≤m+1,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x p) (((h,v),0),Y)‖≤A*Real.exp (-c*‖Y‖^2)) :
    let h:=d/(w:ℝ)
    let law:=(volume:Measure X₀).prod ν
    let integral:=fun x=>∫ u,freshCenterFlight E₀ w w point a f h u x ∂law
    let err:=fun x=>integral x-χ x*integral x
    let c₁:=c/2
    let A₁:=A*Real.exp (1+1/(2*c))
    let K:=(2:ℝ)^m*C*((2:ℝ)^m*B*A₁)
    let factor:=(24:ℝ)^N*((N.factorial:ℝ)*Real.exp (1+1/(2*c₁)))
    let fee:=K*factor*(∫ Y:X₀,Real.exp (-(c₁/2)*‖Y‖^2))*ν.real univ
    ∀ x∈O,∀ k≤m,(w:ℝ)^k*‖iteratedFDeriv ℝ k err x‖ ≤ fee*h^N := by
  intro h law integral err c₁ A₁ K factor fee
  let key:=fun θ=>((0:X₀),(w:ℝ) • point θ)
  let L:=ContinuousLinearMap.inl ℝ X₀ Z
  have ct:Continuous key:=continuous_const.prodMk (pt.const_smul (w:ℝ))
  have size:‖L‖≤1:=by
    apply L.opNorm_le_bound zero_le_one
    intro y
    change ‖(y,(0:Z))‖≤1*‖y‖
    simp only [Prod.norm_def,norm_zero,one_mul,max_eq_left (norm_nonneg y),le_refl]
  have wp:=w.property
  have bp:0<b:=by linarith only [wp,wb]
  have bn:=mask.budget.2.1
  have cn:=cut.budget.2.1
  have hn:h∈Icc (0:ℝ) 1:=⟨div_nonneg dn wp.le,(div_le_one wp).mpr dw⟩
  have cpos:0<c₁:=half_pos cp
  let g:=fun z=>a z^2*f z
  let φ:=fun x=>1-χ x
  have cov:tsupport g⊆closedBall o (4*b):=by
    apply Subset.trans _ support
    apply closure_mono
    intro z live
    change g z ≠ 0 at live
    intro hz
    exact live (by simp [g,hz])
  have zero (x) (hx:x∈closedBall o (5*b)):φ =ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [plateau x hx] with y hy
    change χ y=1 at hy
    simp [φ,hy]
  let T:=fun q:T₀=>φ q.1.2*(freshCenterDressed E w g q)
  let row:=freshCenterRow T L key h d
  have paid (u:X₀×Θ):ForcingJet m w O O (row u)
      (K*factor*h^N*Real.exp (-(c₁/2)*‖u.1‖^2)):=by
    have p:=(fresh_center_wire (m:=m) cp an (b:=(w:ℝ)) le_rfl dn dw L size E O op u.1
      (key u.2) (fun x hx t ht z=>regular x hx t ht z u.1)
      (fun x hx z t ht v=>joint x hx z t ht v u.1)).1
    have r:=fresh_fence_mark N w wb dn cpos (show 0≤A₁ by unfold A₁;positivity) o u.1 O op
      g φ (freshCenterRow E L key h d u) mask cut cov zero p
    apply r.congr op Subset.rfl
    intro x _
    simp only [row,T,freshCenterDressed,freshCenterRow,h,div_mul_cancel₀ d wp.ne']
  have reg (x) (hx:x∈O) (z:X₀×Z) (Y:X₀):ContDiffAt ℝ ∞ T (((h,z),x),Y):=by
    have sf:ContDiff ℝ ∞ g:=contDiffOn_univ.mp mask.smooth
    have sc:ContDiff ℝ ∞ φ:=contDiffOn_univ.mp cut.smooth
    have ht:ContDiff ℝ ∞ (fun q:T₀=>g (q.1.2-(q.1.1.1*(w:ℝ)) • q.2)):=
      sf.comp (by fun_prop)
    exact (sc.comp (show ContDiff ℝ ∞ (fun q:T₀=>q.1.2) by fun_prop)).contDiffAt.mul
      (ht.contDiffAt.mul (regular x hx h hn z Y))
  let M:=K*factor*h^N
  let D₀:=fun Y:X₀=>Real.exp (-(c₁/2)*‖Y‖^2)
  have mn:0≤M:=by
    have hp:=hn.1
    unfold M K factor A₁
    positivity
  have integrable:Integrable (fun u:X₀×Θ=>M*D₀ u.1) law:=
    ((integrable_floor_gaussian n (half_pos cpos)).const_mul _).comp_fst ν
  have rows:MaterialIntegralRows m w O law row:={
    openDomain:=op
    regular:=ae_of_all _ fun u=>(paid u).smooth
    measurable:=fun k _ x hx=>(fresh_center_row T L key ct h d x k (reg x hx)).2.1.aestronglyMeasurable
    envelope:=fun _ u=>M*D₀ u.1
    integrable:=fun _ _=>integrable
    nonnegative:=fun _ _=>ae_of_all _ fun u=>mul_nonneg mn (Real.exp_pos _).le
    bound:=fun k hk=>ae_of_all _ fun u x hx=>(paid u).budget.2.2 k hk x hx }
  have support₁:tsupport a⊆closedBall o (32*b/8):=
    support.trans (closedBall_subset_closedBall (by linarith only [bp]))
  have trav:=fresh_center_traverse (by positivity : 0<32*b) wp marked support₁ flat (w:ℝ) f h d
    (div_mul_cancel₀ d wp.ne')
  have same:err=(fun x=>∫ u,row u x ∂law):=by
    funext x
    change integral x-χ x*integral x=_
    rw [show integral x-χ x*integral x=(1-χ x)*integral x by ring]
    unfold integral
    rw [←integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun u=>?_
    rw [←trav]
    rfl
  intro x hx k hk
  rw [same,rows.integral_jet hk hx]
  have eq (v:X₀ [×k]→L[ℝ] ℝ):‖(w:ℝ)^k • v‖=(w:ℝ)^k*‖v‖:=by
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg wp.le k)]
  rw [←eq,←integral_smul]
  apply (norm_integral_le_of_norm_le integrable (ae_of_all _ fun u=>by
    rw [eq]; exact (paid u).budget.2.2 k hk x hx)).trans_eq
  change (∫ u:X₀×Θ,(fun Y:X₀=>M*D₀ Y) u.1 ∂(volume:Measure X₀).prod ν)=_
  rw [integral_fun_fst (μ:=volume) (ν:=ν) (fun Y:X₀=>M*D₀ Y),smul_eq_mul,integral_const_mul]
  unfold M D₀ fee
  ring

#print axioms fresh_fence_integral
#print axioms fresh_fence_mark
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
