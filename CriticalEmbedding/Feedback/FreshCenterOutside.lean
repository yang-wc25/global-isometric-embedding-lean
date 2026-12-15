import CriticalEmbedding.Feedback.FreshCenterGridAxis
import CriticalEmbedding.Feedback.FreshCenterFence
import CriticalEmbedding.Feedback.FourthExitOrders
import CriticalEmbedding.Feedback.FourthShortCenter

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



variable {Θ:Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [FiniteDimensional ℝ Z]
local notation "T₀" => (((ℝ × (X₀ × Z)) × X₀) × X₀)

/-- Qualitative smoothness uses the compact _center_ domain at strictly
positive width, not a false compact support claim in the offset. This
argument does not spend higher-order rates of the paid material table. -/
theorem fresh_open_masked {o:X₀} {t₀:ℝ} (small:0<t₀) {w:Pos₀}
    (h:ℝ) (hp:0<h) (O:Set X₀) (op:IsOpen O)
    (a f:X₀→ℝ) (signed:ContDiff ℝ ∞ (fun t=>a t^2*f t))
    (support:tsupport a⊆closedBall o (t₀/8))
    (ν:Measure Θ) [IsFiniteMeasure ν] (point:Θ→Z) (pt:Continuous point)
    (P:Set Z) (marked:∀θ,point θ∈P) (E E₀:T₀→ℝ)
    (flat:∀ z:X₀×Z,z.1 ∈ closedBall o (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • z.2∈P →
      ∀ (b:ℝ) (x Y:X₀),E =ᶠ[𝓝 (((b,z),x),Y)] E₀)
    (regular:∀ x∈O,∀ p:X₀×Z,∀Y:X₀,ContDiffAt ℝ ∞ E (((h,p),x),Y))
    {c A:ℝ} (an:0≤A) (cp:0<c)
    (fee:∀x∈O,∀ p:X₀×Z,∀ Y:X₀, ‖E (((h,p),x),Y)‖≤A*Real.exp (-c*‖Y‖^2)) :
    ContDiffOn ℝ ∞ (fun x=>∫u,freshCenterFlight E₀ w w point a f h u x
      ∂((volume:Measure X₀).prod ν)) O := by
  intro x hx
  let d:=(w:ℝ)*h
  have dp:0<d:=mul_pos w.property hp
  let g:=fun t=>a t^2*f t
  have sg:ContDiff ℝ ∞ g:=signed
  obtain ⟨χ,unit,sh⟩:=fresh_grid_sheet E g h d x O op hx sg regular
  let H:=freshGridSheet E g χ h d
  let key:=fun θ=>(w:ℝ) • point θ
  let G:=fun q=>∫θ,H (key θ,q) ∂ν
  have smooth:ContDiff ℝ ∞ G:=(fresh_grid_on_law H sh ν key (pt.const_smul (w:ℝ))).1
  let F:=fun q:X₀×X₀=>G (q.1,siteOffset d q.2 q.1)
  have reg:ContDiff ℝ ∞ F:=by unfold F siteOffset;fun_prop
  have off(t)(ht:t∉closedBall o (t₀/8))(y:X₀):F (t,y)=0:=by
    have quiet:=image_eq_zero_of_notMem_tsupport (show t∉tsupport a from fun live=>ht (support live))
    simp [F,G,H,freshGridSheet,g,quiet]
  have si:=(compact_center_integral_jet _ (isCompact_closedBall _ _) F reg off).1
  apply ContDiffAt.contDiffWithinAt
  apply (si.const_smul ((d^n)⁻¹)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [unit,op.mem_nhds hx] with y hy yo
  change (∫u,freshCenterFlight E₀ w w point a f h u y ∂((volume:Measure X₀).prod ν))=
    (d^n)⁻¹ • (∫t:X₀,G (t,siteOffset d y t))
  have ok:=fresh_center_masked_integrable (b:=(w:ℝ)) (a:=a) (f:=f) small w.property pt marked ν signed.continuous
    support flat an cp (regular y yo) (fee y yo)
  rw [←shiftedBanachSource_original_volume G dp y,integral_prod _ ok]
  apply integral_congr_ae
  refine ae_of_all _ fun Y=>?_
  apply integral_congr_ae
  refine ae_of_all _ fun θ=>?_
  change freshCenterFlight E₀ w w point a f h (Y,θ) y=H (key θ,(y-d • Y,Y))
  have agree (t:X₀) (he:t+d • Y=y) : H (key θ,(t,Y))=a t^2*f t*E₀ (((h,(t,key θ)),y),Y):=by
    unfold H freshGridSheet
    simp only [he,hy,one_mul,g]
    by_cases yes:t∈tsupport a
    · have live:=closedBall_subset_closedBall (show t₀/8 ≤ 3*(3*t₀/16)/4 by linarith only [small]) (support yes)
      have hit:(w:ℝ)⁻¹ • key θ∈P:=by
        unfold key
        rw [inv_smul_smul₀ w.property.ne']
        exact marked θ
      rw [(flat (t,key θ) live hit h y Y).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport yes]
  simpa only [freshCenterFlight,mul_comm h (w:ℝ)] using (agree (y-d • Y) (sub_add_cancel _ _)).symm

theorem fresh_open_integral {o:X₀} {t₀:ℝ} (small:0<t₀) {w:Pos₀}
    (h:ℝ) (hp:0<h) (O:Set X₀) (op:IsOpen O)
    (a f:X₀→ℝ) (sa:ContDiff ℝ ∞ a) (sf:ContDiff ℝ ∞ f)
    (support:tsupport a⊆closedBall o (t₀/8))
    (ν:Measure Θ) [IsFiniteMeasure ν] (point:Θ→Z) (pt:Continuous point)
    (P:Set Z) (marked:∀θ,point θ∈P) (E E₀:T₀→ℝ)
    (flat:∀ z:X₀×Z,z.1 ∈ closedBall o (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • z.2∈P →
      ∀ (b:ℝ) (x Y:X₀),E =ᶠ[𝓝 (((b,z),x),Y)] E₀)
    (regular:∀ x∈O,∀ p:X₀×Z,∀Y:X₀,ContDiffAt ℝ ∞ E (((h,p),x),Y))
    {c A:ℝ} (an:0≤A) (cp:0<c)
    (fee:∀x∈O,∀ p:X₀×Z,∀ Y:X₀, ‖E (((h,p),x),Y)‖≤A*Real.exp (-c*‖Y‖^2)) :
    ContDiffOn ℝ ∞ (fun x=>∫u,freshCenterFlight E₀ w w point a f h u x
      ∂((volume:Measure X₀).prod ν)) O :=
  fresh_open_masked small h hp O op a f ((sa.pow 2).mul sf) support ν point pt P marked
    E E₀ flat regular an cp fee

theorem fresh_measured_fence (stage:ℕ) {amp:ℝ} (hp:0<amp) (unit:amp≤1)
    {b c A B C:ℝ}
    (cp:0<c) (an:0≤A)
    (o:X₀) (O:Set X₀) (op:IsOpen O) (a f χ:X₀→ℝ) :
    let N:=nativeGridFeedbackDepth n stage - 520 + 1
    let e:=blockExponent stage
    let w:Pos₀:=⟨Real.sqrt (amp^e),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)⟩
    let d:=Real.sqrt (amp^(e+2*fourthExitSlope stage))
    let gain:=(amp^e)^(-3:ℝ)*amp^(-(e/32))
    ∀ (_wb:(w:ℝ)≤24*b)
    (_mask:ForcingJet m w univ univ (fun z=>a z^2*f z) B)
    (_cut:ForcingJet m w univ univ (fun x=>1-χ x) C)
    (_support:tsupport a ⊆ closedBall o (4*b))
    (_plateau:∀x∈closedBall o (5*b),χ =ᶠ[𝓝 x] (fun _=>1))
    (ν:Measure Θ) [IsFiniteMeasure ν] (point:Θ→Z) (_pt:Continuous point)
    (P:Set Z) (_marked:∀θ,point θ∈P) (E E₀:T₀→ℝ)
    (_flat:∀ z:X₀ × Z,z.1 ∈ closedBall o (3*(3*(32*b)/16)/4) → (w:ℝ)⁻¹ • z.2∈P →
      ∀ (h:ℝ) (x Y:X₀),E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (_regular:∀ x∈O,∀ h∈Icc (0:ℝ) 1,∀ p:X₀×Z,∀Y:X₀,ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (_joint:∀ x∈O,∀ p:X₀×Z,∀ h∈Icc (0:ℝ) 1,∀ v:X₀×Z,∀Y:X₀,∀i≤m+1,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x p) (((h,v),0),Y)‖≤A*Real.exp (-c*‖Y‖^2)),
    let h:=d/(w:ℝ)
    let law:=(volume:Measure X₀).prod ν
    let integral:=fun x=>∫ u,freshCenterFlight E₀ w w point a f h u x ∂law
    let err:=fun x=>integral x-χ x*integral x
    let c₁:=c/2
    let A₁:=A*Real.exp (1+1/(2*c))
    let K:=(2:ℝ)^m*C*((2:ℝ)^m*B*A₁)
    let factor:=(24:ℝ)^N*((N.factorial:ℝ)*Real.exp (1+1/(2*c₁)))
    let fee:=K*factor*(∫ Y:X₀,Real.exp (-(c₁/2)*‖Y‖^2))*ν.real univ
    ContDiffOn ℝ ∞ integral O ∧
    ForcingJet m w O O (gain • err) (fee * amp^(1/8+1/40:ℝ)) := by
  intro N e w d gain wb mask cut support plateau ν _ point pt P marked E E₀ flat regular joint
    h law integral err c₁ A₁ K factor fee
  have wp:=w.property
  have dp:0<d:=Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)
  have dw:d≤(w:ℝ):=(fourth_true_width stage hp unit (β:=0) le_rfl).2
  have bp:0<b:=by linarith only [wp,wb]
  have hpos:0<h:=div_pos dp wp
  have hu:h∈Icc (0:ℝ) 1:=⟨hpos.le,(div_le_one wp).mpr dw⟩
  have bound (x:X₀) (hx:x∈O) (p:X₀×Z) (Y:X₀):
      ‖E (((h,p),x),Y)‖≤A*Real.exp (-c*‖Y‖^2):=by
    simpa only [norm_iteratedFDeriv_zero,freshCenterZoom,smul_zero,add_zero] using
      joint x hx p h hu 0 Y 0 (Nat.zero_le _)
  have support₁:tsupport a⊆closedBall o (32*b/8):=
    support.trans (closedBall_subset_closedBall (by linarith only [bp]))
  have smooth:ContDiffOn ℝ ∞ integral O:=
    fresh_open_masked (by positivity:0<32*b) h hpos O op a f (contDiffOn_univ.mp mask.smooth) support₁
      ν point pt P marked E E₀ flat (fun x hx=>regular x hx h hu) an cp bound
  have es:ContDiffOn ℝ ∞ err O:=by
    have cutO:=cut.smooth.mono (subset_univ O)
    have eq:err=(fun x=>(1-χ x)*integral x):=by funext x; unfold err; ring
    rw [eq]
    exact cutO.mul smooth
  have fn:0≤fee:=by
    have bn:=mask.budget.2.1
    have cn:=cut.budget.2.1
    have good:0≤∫ Y:X₀,Real.exp (-(c₁/2)*‖Y‖^2):=integral_nonneg fun _=> (Real.exp_pos _).le
    have sn:0≤ν.real univ:=ENNReal.toReal_nonneg
    unfold fee K factor A₁
    positivity
  have priced : ForcingJet m w O O err (fee*h^N):=by
    refine ⟨es,es.of_le (by simp),mul_nonneg fn (pow_nonneg hpos.le _),?_⟩
    intro k hk x hx
    exact fresh_fence_integral N w wb dp.le dw cp an o O op a f χ mask cut support plateau
      ν point pt P marked E E₀ flat regular joint x hx k hk
  refine ⟨smooth,(ForcingJet.scale op Subset.rfl gain priced).increase ?_⟩
  have gp:0<gain:=by unfold gain; positivity
  have release:gain*h^N≤amp^(1/8+1/40:ℝ):=fourthExitSlope_zero_price n stage hp unit
  rw [abs_of_pos gp,mul_left_comm gain fee]
  exact mul_le_mul_of_nonneg_left release fn

#print axioms fresh_open_masked
#print axioms fresh_open_integral
#print axioms fresh_measured_fence
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
