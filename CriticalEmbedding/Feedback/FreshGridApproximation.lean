import CriticalEmbedding.Feedback.FreshGridDecay
import CriticalEmbedding.Convergence.PhysicalTranslatedGridRemainder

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



local notation "T₀" => (((ℝ × (X₀ × Z)) × X₀) × X₀)
local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)



open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
local notation "Matrix₀" => Fin n → Fin n → ℂ

local notation "Jetₘ" => (X₀ [×m]→L[ℝ] ℝ)
variable [FiniteDimensional ℝ Z] {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {ν : Measure Θ} [IsProbabilityMeasure ν] {key : Θ → Z}

/-- Smoothness in the angular label for the interpolant is needed
only to carry the same law through the Banach-valued integral. No
bound at high angular or physical orders is inferred here. -/
theorem fresh_interpolant_regular {P:ℕ} (S:Finset X₀) (a : X₀ → FreshStencilWord n P → ℝ)
    (E:T₀→ℝ) (w:Pos₀) (h:ℝ) (x:X₀) (f:X₀→ℝ)
    (reg : ∀ p Y,ContDiffAt ℝ ∞ E (((h,p),x),Y)) :
    ContDiff ℝ ∞ (fun t:Z × X₀ => freshSpatialInterpolant E w h x t.1 f m S a t.2) := by
  classical
  apply ContDiff.sum
  intro u _
  let A := fun t:Z × X₀ => freshStencilWeight (a u) (-t.2)
  have sa : ContDiff ℝ ∞ A := by
    unfold A freshStencilWeight
    simp only [fresh_stencil_eval,freshStencilValue]
    apply ContDiff.sum
    intro j _
    apply ContDiff.mul _ contDiff_const
    apply ContDiff.prod
    intro l _
    exact (PiLp.proj 2 (fun _ : Fin n => ℝ) (j.2 l)).contDiff.comp contDiff_snd.neg
  let p := x+(w:ℝ) • (h • u)
  let tr : Z × X₀ → T₀ := fun t=>(((h,(p,t.1)),x),t.2)
  let L : X₀ →L[ℝ] T₀ :=
    (((0 : X₀ →L[ℝ] ℝ × (X₀ × Z)).prod (((w:ℝ)*h) • ContinuousLinearMap.id ℝ X₀)).prod
      (ContinuousLinearMap.id ℝ X₀))
  let lift : (T₀ [×m]→L[ℝ] ℝ) →L[ℝ] Jetₘ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  have real (t:Z × X₀) : freshSpatialCut E w h x t.1 f m t.2 (h • u) =
      f p • lift (iteratedFDeriv ℝ m E (tr t)) := by
    rw [fresh_grid_observed_cut _ _ _ _ _ _ _ _ (reg _ _)]
    let loc := fun q : T₀ => E (tr t+q)
    have sq : ContDiffAt ℝ ∞ loc (L 0) := by
      apply ContDiffAt.comp (g:=E) (f:=fun q=>tr t+q)
      · rw [map_zero, add_zero]; exact reg _ _
      · fun_prop
    obtain ⟨Ω,nb,cs⟩ := (sq.of_le (by simp : (m:ℕ∞ω)≤∞)).contDiffOn le_rfl (by simp)
    obtain ⟨U,sub,op,hit⟩ := _root_.mem_nhds_iff.mp nb
    have eq := L.iteratedFDerivWithin_comp_right (cs.mono sub) op.uniqueDiffOn
      (op.preimage L.continuous).uniqueDiffOn hit (i:=m) le_rfl
    rw [iteratedFDerivWithin_of_isOpen m (op.preimage L.continuous) hit,
      iteratedFDerivWithin_of_isOpen m op hit] at eq
    change iteratedFDeriv ℝ m (fun r=>E (tr t+L r)) 0 =
      (iteratedFDeriv ℝ m (fun q=>E (tr t+q)) (L 0)).compContinuousLinearMap (fun _=>L) at eq
    rw [iteratedFDeriv_comp_add_left,map_zero,add_zero] at eq
    have act (r:X₀) : tr t+L r = (((h,(p,t.1)),x+((w:ℝ)*h) • r),t.2+r) := by
      simp [tr,L,Prod.mk_add_mk]
    simp only [act] at eq
    exact congrArg (fun J:Jetₘ=> f p • J) eq
  have st : ContDiff ℝ ∞ tr := by unfold tr; fun_prop
  have regular : ContDiff ℝ ∞ (fun t=>iteratedFDeriv ℝ m E (tr t)) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ((reg _ _).iteratedFDeriv_right (m:=∞) (by simp)).comp t st.contDiffAt
  simp_rw [real]
  exact sa.smul ((lift.contDiff.comp regular).const_smul _)


theorem fresh_spatial_interpolant {P:ℕ} (S:Finset X₀) (a:X₀ → FreshStencilWord n P → ℝ)
    (K:Set Matrix₀) (ck:IsCompact K) {c:ℝ} (cp:0<c)
    (damp : ∀ H ∈ K, ∀ Y, c*‖Y‖^2 ≤ 2*primaryDamping (Matrix.of H) Y)
    (q N:ℕ) :
    ∃ C > (0:ℝ), ∀ (E:T₀→ℝ) (w:Pos₀) (h:ℝ) (_:h∈Icc (0:ℝ) 1)
      (x:X₀) (f:X₀→ℝ) (F A:ℝ), ContDiff ℝ ∞ f → WeightedJetBound 0 w univ f F → 0 ≤ A →
    ∀ (ν:Measure Θ) [IsProbabilityMeasure ν] (key:Θ→Z), Continuous key →
    (∀ p Y,ContDiffAt ℝ ∞ E (((h,p),x),Y)) →
    (∀ θ v Y,∀ i≤m, ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,key θ)) (((h,v),0),Y)‖ ≤
        A*Real.exp (-c*‖Y‖^2)) →
    (∀ θ, ∀ u∈S, FreshGridModes q K (fun Y=>freshSpatialCut E w h x (key θ) f m Y (h • u))) →
    ∃ p : SchwartzMap X₀ Jetₘ, (∀ Y,p Y=∫ θ,freshSpatialInterpolant E w h x (key θ) f m S a Y ∂ν) ∧
      (∑ j ∈ Finset.range (N+1),∫ Y,‖iteratedFDeriv ℝ j p Y‖) ≤
        ((N+1:ℕ):ℝ) * (C*(F*A)) * (∫ Y:X₀,Real.exp (-(c/2)*‖Y‖^2)) := by
  choose C pos pay using fun l => fresh_grid_interpolant_cost (m:=m) S a K ck cp damp q l
  refine ⟨C N,pos N,?_⟩
  intro E w h hh x f F A sf fj an ν _ key ckey reg jets modes
  let J := fun p:Z × X₀ => freshSpatialInterpolant E w h x p.1 f m S a p.2
  have sj : ContDiff ℝ ∞ J := fresh_interpolant_regular S a E w h x f reg
  have fn := fj.1
  have bound (θ:Θ) (u Y:X₀) :
      ‖freshSpatialCut E w h x (key θ) f m Y (h • u)‖ ≤ F*A := by
    have jet := (fresh_spatial_cut E w hh x (key θ) f (fun t => reg (t,key θ))
      m 0 an sf fj (by simpa only [zero_add] using jets θ) Y).2 (h • u)
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul] at jet
    exact jet.trans (mul_le_of_le_one_right (mul_nonneg fn an)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le)
        (sq_nonneg _))))
  have law (l:ℕ) (j:ℕ) (hj:j≤l) (θ:Θ) (Y:X₀) :
      ‖iteratedFDeriv ℝ j (fun y => J (key θ,y)) Y‖ ≤
        C l*(F*A)*Real.exp (-(c/2)*‖Y‖^2) :=
    (pay l (fun u y=>freshSpatialCut E w h x (key θ) f m y (h • u)) (F*A) (mul_nonneg fn an)
      (fun u _ => bound θ u) (modes θ)).2 j hj Y
  obtain ⟨p,read,cost⟩ := fresh_grid_schwartz ν key ckey J sj (half_pos cp)
    (fun l => ⟨C l*(F*A),by positivity,law l l le_rfl⟩)
  exact ⟨p,read,cost N _ (law N)⟩


/-- Charge a Gaussian discrepancy against the complete angular law,
before any transport across observer charts. -/
theorem fresh_shifted_law (F:Z × (X₀ × X₀) → ℝ) (J:Z × X₀ → Jetₘ)
    (sf:ContDiff ℝ ∞ F) (sj:ContDiff ℝ ∞ J) (ck:Continuous key)
    (d:ℝ) (x:X₀) (p:SchwartzMap X₀ Jetₘ)
    (read:∀ Y,p Y=∫ θ,J (key θ,Y) ∂ν) (C c:ℝ)
    (bound : ∀ θ Y,
      ‖shiftedBanachSource (frozenSiteTensor (fun u=>F (key θ,u)) m) d x Y - J (key θ,Y)‖ ≤
        C*Real.exp (-c*‖Y‖^2)) :
    let G := fun u => ∫ θ,F (key θ,u) ∂ν
    ∀ Y, ‖shiftedBanachSource (frozenSiteTensor G m) d x Y-p Y‖ ≤ C*Real.exp (-c*‖Y‖^2) := by
  intro G Y
  let B := fun v:Z × X₀ => F (v.1,(x-d • Y,v.2))
  have sb : ContDiff ℝ ∞ B := sf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  let T := fun θ=>iteratedFDeriv ℝ m (fun s=>B (key θ,s)) Y
  have smoothT : Continuous T := by
    let L := ContinuousLinearMap.inr ℝ Z X₀
    let pull : ((Z × X₀) [×m]→L[ℝ] ℝ) →L[ℝ] Jetₘ :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
    have eq : T = fun θ=>pull (iteratedFDeriv ℝ m B (key θ,Y)) := by
      funext θ
      let b := (key θ,(0:X₀))
      have act (u:X₀) : b + L u = (key θ,u) := by simp [b,L]
      simpa only [act] using material_affine_slice_jet B sb b L Y m
    rw [eq]
    exact pull.continuous.comp (((sb.iteratedFDeriv_right (i:=m) (m:=∞) (by simp)).continuous).comp
      (ck.prodMk continuous_const))
  have cost : Integrable T ν := smoothT.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have reg : Continuous (fun θ=>J (key θ,Y)) := sj.continuous.comp (ck.prodMk continuous_const)
  have good : Integrable (fun θ=>J (key θ,Y)) ν :=
    reg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have axis : shiftedBanachSource (frozenSiteTensor G m) d x Y = ∫ θ,T θ ∂ν :=
    (fresh_grid_on_law B sb ν key ck).2 m Y
  rw [axis,read,←integral_sub cost good]
  have mass : ν.real univ = 1 := by simp
  conv_rhs => rw [← mul_one (C*_), ←mass]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun θ => bound θ Y)


universe uFibre

/-- The high-order lattice calculation applies to p only. In particular
the original integrand may have no useful estimate for a centre jet of
order N. The two appearances of the Gaussian mass in the remainder
come from the grid and the continuous integral, respectively. -/
theorem fresh_spatial_remainder (n N:ℕ) {c:ℝ} (cp:0<c) :
    ∃ C > (0:ℝ), ∃ L > (0:ℝ),
    ∀ (B : Type uFibre) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (G : CriticalEmbedding.E n × CriticalEmbedding.E n → B)
    (K:Set (CriticalEmbedding.E n)) (ck:IsCompact K),
    ContDiff ℝ ∞ G → (∀ z ∉ K,∀ y,G (z,y)=0) →
    ∀ (k:ℕ) (p:SchwartzMap (CriticalEmbedding.E n) (CriticalEmbedding.E n [×k]→L[ℝ] B))
      (r d:Pos₀) (x:CriticalEmbedding.E n) (A:ℝ), 0 ≤ A → (r:ℝ) ≤ d →
    (∀ Y, ‖shiftedBanachSource (frozenSiteTensor G k) d x Y-p Y‖ ≤
      A*Real.exp (-c*‖Y‖^2)) →
    (d:ℝ)^k * ‖iteratedFDeriv ℝ k (physicalLatticeError (physicalLatticeSites K ck r) r d G) x‖ ≤
      C*((r:ℝ)/(d:ℝ))^N *
        (∑ j ∈ Finset.range (N+n+1+1),∫ y,‖iteratedFDeriv ℝ j p y‖) +
        A*(L+∫ y : CriticalEmbedding.E n, Real.exp (-c*‖y‖^2)) := by
  obtain ⟨C,pc,L,pl,pay⟩ := translated_grid_physical.{uFibre} n N cp
  refine ⟨C,pc,L,pl,?_⟩
  intro B _ _ _ G K ck sf off k p r d x A an fine rem
  have cont : Continuous (shiftedBanachSource (frozenSiteTensor G k) d x) :=
    (frozenSiteTensor_smooth G sf k).continuous.comp
      ((continuous_const.sub (continuous_id.const_smul _)).prodMk continuous_id)
  have cost := pay (CriticalEmbedding.E n [×k]→L[ℝ] B) (frozenSiteTensor G k) K ck
    (frozenSiteTensor_off G k K off) p r d x A cont an fine rem
  rw [physicalLatticeError_jet K ck G sf off,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg d.property.le _)),←mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero k d.property.ne'),one_mul]
  exact cost

/-- Actual centre-grid error of one Picard increment. The q-j budget
is used only for the spatial interpolation remainder. N is an
independent integer (in particular one may choose it after q) and never
occurs in the spatial-jet assumptions on the original source. -/
theorem fresh_spatial_actual (q j m N l:ℕ) (KH:Set Matrix₀) (ch:IsCompact KH)
    (c F A:ℝ) (cp:0<c) (fn:0≤F) (an:0≤A)
    (damp : ∀ H ∈ KH, ∀ Y,c*‖Y‖^2 ≤ 2*primaryDamping (Matrix.of H) Y) :
    ∃ (S:Finset X₀) (R:ℝ), 0 < R ∧
    (∀ (o x:X₀) (t d:ℝ),0 ≤ d → d*R ≤ t/64 → x ∈ closedBall o (t/8) →
      ∀ u ∈ S, x+d • u ∈ closedBall o (9*t/64)) ∧
    ∃ C₁ ≥ (0:ℝ), ∃ C₂ ≥ (0:ℝ),
    ∀ (w r:Pos₀) (h:ℝ),h ∈ Ioc (0:ℝ) 1 →
      let d := (w:ℝ)*h
      (r:ℝ) ≤ d → ∀ (K:Set X₀) (ck:IsCompact K) (x:X₀)
        (f χ:X₀→ℝ) (E:T₀→ℝ),
      ContDiff ℝ ∞ f → (∀ z ∉ K, f z = 0) →
      WeightedJetBound (q-j) w univ f (F*h^j) →
      χ =ᶠ[𝓝 x] (fun _ => 1) → ∀ (ν:Measure Θ) [IsProbabilityMeasure ν] (key:Θ→Z), Continuous key →
      (∀ p Y,ContDiffAt ℝ ∞ E (((h,p),x),Y)) →
      (∀ θ, ∀ v:X₀ × Z, ∀ Y:X₀, ∀ i ≤ (q-j)+m,
        ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,key θ)) (((h,v),0),Y)‖ ≤
          A*Real.exp (-c*‖Y‖^2)) →
      (∀ θ,∀ u∈S,FreshGridModes l KH (fun Y=>freshSpatialCut E w h x (key θ) f m Y (h • u))) →
      let H := freshGridSheet E f χ h d
      let G := fun p => ∫ θ,H (key θ,p) ∂ν
      ContDiff ℝ ∞ H →
      d^m * ‖iteratedFDeriv ℝ m (physicalLatticeError (physicalLatticeSites K ck r) r d G) x‖ ≤
        C₁*((r:ℝ)/d)^N + C₂*h^q := by
  obtain ⟨S,a,R,rp,fit,pay⟩ := fresh_spatial_order (n:=n) (Z:=Z) q j
  obtain ⟨K₀,kn,rem⟩ := pay c F A cp fn an
  obtain ⟨P,pp,interp⟩ := fresh_spatial_interpolant (m:=m) (Θ:=Θ) (Z:=Z)
    S a KH ch cp damp l (N+n+1)
  obtain ⟨C,pc,L,pl,estimate⟩ := fresh_spatial_remainder.{0} n N (half_pos cp)
  let vol := ∫ Y:X₀,Real.exp (-(c/2)*‖Y‖^2)
  have vp : 0 ≤ vol := integral_nonneg fun _ => (Real.exp_pos _).le
  let bill := ((N+n+1+1:ℕ):ℝ) * (P*(F*A)) * vol
  have bn : 0 ≤ bill := by unfold bill; positivity
  refine ⟨S,R,rp,fit,C*bill,mul_nonneg pc.le bn,
    K₀*(L+vol),mul_nonneg kn (add_nonneg pl.le vp),?_⟩
  intro w r h hh d fine K ck x f χ E sf off fj unit ν _ key ckey regular jets mode H G smooth
  have hd : 0 < d := mul_pos w.property hh.1
  have low : WeightedJetBound 0 w univ f F := by
    refine ⟨fn,?_⟩
    intro i hi y hy
    exact (fj.2 i (hi.trans (Nat.zero_le _)) y hy).trans
      (mul_le_of_le_one_right fn (pow_le_one₀ hh.1.le hh.2))
  have first (θ:Θ) (v:X₀ × Z) (Y:X₀) (i:ℕ) (hi:i≤m) :=
    jets θ v Y i (hi.trans (Nat.le_add_left _ _))
  obtain ⟨p,read,cost⟩ := interp E w h ⟨hh.1.le,hh.2⟩ x f F A sf low an ν key ckey regular first mode
  let J := fun u:Z × X₀=>freshSpatialInterpolant E w h x u.1 f m S a u.2
  have sj : ContDiff ℝ ∞ J := fresh_interpolant_regular S a E w h x f regular
  have err := fresh_shifted_law (ν:=ν) H J smooth sj ckey d x p read (K₀*h^q) (c/2)
    (fun θ => rem E w h ⟨hh.1.le,hh.2⟩ x (key θ) (fun u=>H (key θ,u)) f
      (fresh_grid_sheet_read E f χ h d x unit (key θ))
      (fun t => regular (t,key θ)) m sf fj (jets θ))
  have sg : ContDiff ℝ ∞ G := (fresh_grid_on_law H smooth ν key ckey).1
  have dead : ∀ t ∉ K,∀ y,G (t,y)=0 := by
    intro t ht y
    simp only [G,H,freshGridSheet,off t ht,zero_mul,mul_zero,integral_zero]
  have paid := estimate ℝ G K ck sg dead m p r ⟨d,hd⟩ x (K₀*h^q)
    (mul_nonneg kn (pow_nonneg hh.1.le _)) fine err
  apply paid.trans
  have fee : (∑ l∈Finset.range (N+n+1+1),∫ Y,‖iteratedFDeriv ℝ l p Y‖) ≤ bill := cost
  have bound := mul_le_mul_of_nonneg_left fee
    (mul_nonneg pc.le (pow_nonneg (div_nonneg r.property.le hd.le) N))
  refine (add_le_add bound (le_refl _)).trans ?_
  exact le_of_eq (by unfold vol; ring)

#print axioms fresh_spatial_remainder
#print axioms fresh_spatial_actual
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

