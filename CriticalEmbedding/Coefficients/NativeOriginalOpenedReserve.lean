import CriticalEmbedding.Coefficients.NativeGaussianCrossingRows
import CriticalEmbedding.Coefficients.NativePhysicalGradeBall

/-! The positive ordinary opening retains a closed ratio window and its
single hitting time. Both signed speeds at this exact hit enter the
arithmetic bound for every pair of oscillator degrees. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open scoped Classical BigOperators ContDiff Topology Matrix ComplexOrder Matrix.Norms.Elementwise

section SpectralWindow

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "T" => (ℝ×ℝ)
local notation "D₂" => (Fin 2 → ℝ)

/-- At the physically attained irrational ratio the recentered
compatibility polynomial has a nonzero linear coefficient. This
identifies every root of the polynomial at that mark. -/
private theorem simple_at_irrational_ratio (U A Z : Matrix ι (Fin 2) ℂ)
    (compat : phaseCompatibilityMatrix U A=0) (positive : (phaseRowGram U A).PosDef)
    (gram : twoColumnGram Z=phaseRowGram U A)
    (irr : Irrational (spectralRatio (gramCross Z) (gramDet Z))) :
    ∃ w : ℂ,HasDerivAt (physicalCompatibilityCurve U A) w 0 ∧ w≠0 ∧
      ∀ z : ℂ,physicalCompatibilityCurve U A z=0 ↔ z=0 := by
  have pd : (twoColumnGram Z).PosDef := gram.symm ▸ positive
  have cross : gramCross Z=(phaseRowGram U A 0 1).im :=
    congrArg (fun S : Matrix (Fin 2) (Fin 2) ℂ => (S 0 1).im) gram
  have nonzero : (phaseRowGram U A 0 1).im≠0 := by
    intro zero
    have equal := (congrArg (fun v => spectralRatio v (gramDet Z)) (cross.trans zero)).trans
      (spectralRatio_zero (gramDet_pos_of_posDef Z pd))
    exact not_irrational_one (equal ▸ irr)
  let b : Fin 2 → D₂ := fun ν => Pi.single ν (1:ℝ)
  let M := fun S : Matrix ι (Fin 2) ℂ => Fintype.linearCombination ℝ ![S.map Complex.re,S.map Complex.im]
  have hM (S : Matrix ι (Fin 2) ℂ) : physicalRightColumns (M S) b=S := by
    unfold physicalRightColumns
    simp only [M,b,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have c : phaseCompatibilityMatrix (physicalRightColumns (M U) b) (physicalRightColumns (M A) b) 0 1=0 := by
    rw [hM,hM,compat] <;> rfl
  obtain ⟨hd,hne,hroots⟩ := physicalCompatibility_simple_root (M U) (M A) b c (by simpa only [hM] using nonzero)
  exact ⟨((-4*(phaseRowGram U A 0 1).im:ℝ):ℂ),by simpa only [hM] using hd,
    by simpa only [hM] using hne,by simpa only [hM] using hroots⟩

/-- A closed time interval at one strictly positive opening. The bounds
use the two actual eigenvalues at the elected root. -/
def OriginalOpeningReserve (P V : T → D₂ →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → D₂)
    (whereGood : T → Prop) (δ : ℝ) : Prop :=
  ∃ (p L t R slope gap c upper price : ℝ) (d : ℚ) (root : T → ℂ) (H : T → Matrix ι ι ℂ),
    let U := fun y => rightChartColumns (physicalRightColumns (P y) b) (root y)
    let A := fun y => rightChartColumns (physicalRightColumns (V y) b) (root y)
    let Z := fun y => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
    let pos := fun y => spectralPlus (gramCross (Z y)) (gramDet (Z y))
    let neg := fun y => spectralMinus (gramCross (Z y)) (gramDet (Z y))
    let ratio := fun y => spectralRatio (gramCross (Z y)) (gramDet (Z y))
    0<p ∧ p<δ ∧ 0<L ∧ L<t ∧ t<R ∧ R<δ ∧ 0<slope ∧ 0<gap ∧ 0<c ∧ c<upper ∧ 0<price ∧
      ratio (p,L)+gap<quadraticSurd d ∧ quadraticSurd d+gap<ratio (p,R) ∧
      ratio (p,t)=quadraticSurd d ∧ Irrational (ratio (p,t)) ∧
      (∀ s∈Icc L R,ratio (p,s)=quadraticSurd d ↔ s=t) ∧
      (∀ s∈Icc L R,|s-t|≤|ratio (p,s)-quadraticSurd d|/slope) ∧
      (∀ s∈Icc L R,
        let y := (p,s)
        whereGood y ∧ slope<deriv (fun s' => ratio (p,s')) s ∧ ContDiffAt ℝ ∞ ratio y ∧
          ContDiffAt ℝ ∞ root y ∧ ‖root y‖<1 ∧ ContDiffAt ℝ ∞ (fun x => U x) y ∧ ContDiffAt ℝ ∞ (fun x => A x) y ∧
          phaseCompatibilityMatrix (U y) (A y)=0 ∧ ContDiffAt ℝ ∞ H y ∧ (H y).transpose=H y ∧
          H y*U y=A y ∧ (phaseImaginaryWeight (H y)).PosDef ∧ LinearIndependent ℂ (U y).col ∧
          (phaseRowGram (U y) (A y)).PosDef ∧ twoColumnGram (Z y)=phaseRowGram (U y) (A y) ∧
          c<pos y ∧ pos y<upper ∧ c< |neg y| ∧ |neg y|<upper ∧
          (pos y : ℂ)∈spectrum ℂ (twoColumnOperator (Z y)) ∧ (neg y : ℂ)∈spectrum ℂ (twoColumnOperator (Z y))) ∧
      (∃ w : ℂ,HasDerivAt (physicalCompatibilityCurve (U (p,t)) (A (p,t))) w 0 ∧ w≠0 ∧
        ∀ z : ℂ,physicalCompatibilityCurve (U (p,t)) (A (p,t)) z=0 ↔ z=0) ∧
      (∀ u v : ℕ,price/((u:ℝ)+1)^2 ≤ |((u:ℝ)+1)*pos (p,t)+((v:ℝ)+1)*neg (p,t)| ∧
        0< |((u:ℝ)+1)*pos (p,t)+((v:ℝ)+1)*neg (p,t)|) ∧
      OriginalFiniteGradeWindow pos neg (p,t) d ∧
      ∃ τ : ℝ → ℝ,τ p=t ∧ ContDiffAt ℝ ∞ τ p ∧
        (∀ᶠ p' in 𝓝 p,τ p'∈Ioo L R ∧ ratio (p',τ p')=quadraticSurd d) ∧
        ∃ O : Set ℝ,IsOpen O ∧ p∈O ∧ ∃ width price' : ℝ,0<width ∧ 0<price' ∧
          ∀ p'∈O,∀ K : ℕ,0<K → ∀ y∈Metric.closedBall (p',τ p') (width/(K:ℝ)^2),
            neg y<0 ∧ ∀ u v : ℕ,u+1≤K →
              price'/((u:ℝ)+1)≤|((u:ℝ)+1)*pos y+((v:ℝ)+1)*neg y| ∧
              0< |((u:ℝ)+1)*pos y+((v:ℝ)+1)*neg y|

theorem OriginalOpeningReserve.to_spectrum {P V : T → D₂ →ₗ[ℝ] Matrix ι (Fin 2) ℝ}
    {b : Fin 2 → D₂} {whereGood : T → Prop} {δ : ℝ} (reserve : OriginalOpeningReserve P V b whereGood δ) :
    OriginalOpeningSpectrum P V b whereGood δ := by
  obtain ⟨p,L,t,R,slope,gap,c,upper,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,_,pc,_,_,_,_,hit,irr,_,_,atTime,_⟩ := reserve
  obtain ⟨geom,ds,_,smr,small,_,_,compat,smH,sym,interpolates,im,_,gram,eq,plus,_,minus,_⟩ :=
    atTime t ⟨Lt.le,tR.le⟩
  exact ⟨p,t,c,d,root,H,hp,pb,hL.trans Lt,tR.trans Rb,geom,pc,smr,small,compat,smH,sym,interpolates,
    im,gram,eq,plus,minus,ps.trans ds,hit,irr⟩

set_option maxHeartbeats 900000 in
/-- A geometric restriction valid on the ordinary germ holds throughout
the entire selected closed interval at the same positive opening. -/
theorem buy_original_opening_reserve (P V : T → D₂ →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → D₂)
    (X F : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (δ : ℝ) (hδ : 0<δ)
    (good : T → Prop) (geometry : ∀ᶠ z in 𝓝 ((0,0):T),z.1≠0 → good z)
    (certificate : 0<physicalRealForm X F a a ∧ 0<physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀=0 ∧
      ∀ t : ℝ,physicalCompatibilityRealForm X F a (c₀+t • c₁)=0 ∧
        physicalCompatibilityImagForm X F a (c₀+t • c₁)=0 ∧ physicalImagForm X F a (c₀+t • c₁)=t)
    (positions : ∀ i,∀ᶠ y in 𝓝 ((0,0):T),ContDiffAt ℝ ∞ (fun z => P z (b i)) y)
    (velocities : ∀ i,∀ᶠ y in 𝓝 ((0,0):T),ContDiffAt ℝ ∞ (fun z => V z (b i)) y)
    (central : ∀ᶠ t in 𝓝 (0:ℝ),physicalRightColumns (P (0,t)) b=X*realPairColumns a (c₀+t • c₁) ∧
      physicalRightColumns (V (0,t)) b=F*realPairColumns a (c₀+t • c₁)) :
    OriginalOpeningReserve P V b good δ := by
  obtain ⟨ε,hε,window⟩ := Metric.eventually_nhds_iff.mp geometry
  let bound := min ε δ
  have hbound : 0<bound := lt_min hε hδ
  obtain ⟨q,l,t₀,r,μ,hl,hlt,htr,hr,hμ,hP,hV,matchRows,hzero,hbase,him,hfloor,hcenter⟩ :=
    exists_spectral_inputs_of_physical_crossing P V b 0 X F a c₀ c₁ bound hbound
      certificate.1 certificate.2.1 certificate.2.2.1 certificate.2.2.2 positions velocities central
  obtain ⟨root,H,_,_,_,_,L,R,η,c,cap,ρ,ε',τ,hlL,hLt,htR,hRr,hη,hc,hcap,hρ,hε',_,_,all⟩ :=
    exists_uniform_physical_shifted_divisor_reserve P V b 0 X F a c₀ c₁ q
      hlt htr hμ hP hV matchRows hzero hbase him hfloor hcenter
  let p := min bound ρ/2
  have hp : 0<p := half_pos (lt_min hbound hρ)
  have pb : p<bound := (half_lt_self (lt_min hbound hρ)).trans_le (min_le_left _ _)
  have pr : dist p (0:ℝ)≤ρ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (half_le_self (lt_min hbound hρ).le).trans (min_le_right _ _)
  have strict : p∈Metric.ball (0:ℝ) ρ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (half_lt_self (lt_min hbound hρ)).trans_le (min_le_right _ _)
  obtain ⟨smTime,left,right,atTime,ht,hit,unique,inverse,divisors⟩ := all p pr

  let UU := fun y : T => rightChartColumns (physicalRightColumns (P y) b) (root y)
  let ZZ := fun y : T => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (UU y)
  let plus := fun y : T => spectralPlus (gramCross (ZZ y)) (gramDet (ZZ y))
  let minus := fun y : T => spectralMinus (gramCross (ZZ y)) (gramDet (ZZ y))
  have grade : OriginalFiniteGradeWindow plus minus (p,τ p) q := by
    apply original_finite_grade_window _ _ _ _ hc
    · have inside := (continuous_fst.tendsto ((p,τ p):T)).eventually (Metric.isOpen_ball.mem_nhds strict)
      have time := (continuous_snd.tendsto ((p,τ p):T)).eventually (Ioo_mem_nhds ht.1 ht.2)
      filter_upwards [inside,time] with y yp ys
      obtain ⟨_,_,_,paid,_⟩ := all y.1 (Metric.mem_ball.mp yp).le
      obtain ⟨physical,_,_,lower,_⟩ := paid y.2 ⟨ys.1.le,ys.2.le⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,negative,_⟩ := physical
      have hn : minus y<0 := negative
      change c< |minus y| at lower
      rw [abs_of_neg hn] at lower
      change minus y< -c
      linarith only [lower]
    · obtain ⟨physical,_,_,_,_⟩ := atTime (τ p) ⟨ht.1.le,ht.2.le⟩
      exact physical.2.1
  have moving : ∀ᶠ p' in 𝓝 p,τ p'∈Ioo L R ∧ plus (p',τ p')/|minus (p',τ p')|=quadraticSurd q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds strict] with p' hclose
    obtain ⟨_,_,_,_,time,atTarget,_⟩ := all p' (Metric.mem_ball.mp hclose).le
    exact ⟨time,atTarget⟩
  have bands := grade.moving_centers (fun p' => (p',τ p')) p rfl
    (continuousAt_id.prodMk smTime.continuousAt) (moving.mono fun _ h => h.2)

  refine ⟨p,L,τ p,R,μ/2,η,c,cap,c*ε',q,root,H,hp,pb.trans_le (min_le_right _ _),
    hl.trans hlL,ht.1,ht.2,(hRr.trans hr).trans_le (min_le_right _ _),half_pos hμ,hη,hc,hcap,
    mul_pos hc hε',left,right,hit,?_,unique,inverse,?_,?_,divisors,grade,τ,rfl,smTime,moving,bands⟩
  · rw [hit]
    exact quadraticSurd_irrational q
  · intro s hs
    have hsPos : 0<s := (hl.trans hlL).trans_le hs.1
    have hsBound : s<bound := hs.2.trans_lt (hRr.trans hr)
    have near : dist (p,s) ((0,0):T) < ε := by
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos hsPos] using
        max_lt (pb.trans_le (min_le_left _ _)) (hsBound.trans_le (min_le_left _ _))
    obtain ⟨physical,pfloor,pmax,nfloor,nmax⟩ := atTime s hs
    obtain ⟨ds,sρ,sr,small,sU,sV,compat,sH,sym,interpolates,im,ind,gram,eq,_,_,_,es₁,es₂,_⟩ := physical
    exact ⟨window near hp.ne',ds,sρ,sr,small,sU,sV,compat,sH,sym,interpolates,im,ind,gram,eq,
      pfloor,pmax,nfloor,nmax,es₁,es₂⟩
  · obtain ⟨ph,_,_,_,_⟩ := atTime (τ p) ⟨ht.1.le,ht.2.le⟩
    obtain ⟨_,_,_,_,_,_,compat,_,_,_,_,_,gram,eq,_⟩ := ph
    exact simple_at_irrational_ratio _ _ _ compat gram eq ((congrArg Irrational hit).mpr (quadraticSurd_irrational q))



/-- The two left coordinates are the injected pair of combinations of
all the high rows. A real interval around zero retains a positive
minimum gain for this actual two-column map. -/
theorem crossing_coefficient_gain (a c₀ c₁ : κ → ℝ) (ind : LinearIndependent ℝ ![a,c₀]) :
    ∃ radius gain : ℝ,0<radius ∧ 0<gain ∧ ∀ t : ℝ,|t|≤radius →
      ∀ s : Fin 2 → ℝ,‖s‖=1 → gain≤‖∑ i,s i • ![a,c₀+t • c₁] i‖ := by
  let pair : Fin 2 → κ → ℝ := ![a,c₀]
  let sphere := Metric.sphere (0 : D₂) 1
  let value (v : D₂) := ‖∑ i,v i • pair i‖
  have compact : IsCompact sphere := isCompact_sphere _ _
  have cont : Continuous value :=
    (continuous_finsetSum _ fun i _ =>
      (show Continuous (fun v : D₂ => v i) from continuous_apply i).smul
        (show Continuous (fun _ : D₂ => pair i) from continuous_const)).norm
  have positive (v : D₂) (hv : v∈sphere) : 0<value v := by
    apply norm_pos_iff.mpr
    intro hz
    have eq : v=0 := funext ((Fintype.linearIndependent_iff.mp ind) v hz)
    have unit : ‖v‖=1 := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using hv
    rw [eq,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨k,pk,low⟩ : ∃ k : ℝ,0<k ∧ ∀ v∈sphere,k≤value v := by
    by_cases live : sphere.Nonempty
    · obtain ⟨v,hv,hmin⟩ := compact.exists_isMinOn live cont.continuousOn
      exact ⟨value v,positive v hv,fun _ hw => hmin hw⟩
    · exact ⟨1,zero_lt_one,fun v hv => (live ⟨v,hv⟩).elim⟩
  let cap := ‖c₁‖+1
  have pos : 0<cap := add_pos_of_nonneg_of_pos (norm_nonneg c₁) zero_lt_one
  let r := (k/2)/cap
  have pr : 0<r := div_pos (half_pos pk) pos
  refine ⟨r,k/2,pr,half_pos pk,?_⟩
  intro t ht v hv
  have initial : k≤‖v 0 • a+v 1 • c₀‖ := by
    have mem : v∈sphere := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using hv
    simpa [value,pair,Fin.sum_univ_two] using low v mem
  have scalar : ‖v 1‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hv.le 1
  have budget : |t| * cap≤k/2 := (le_div_iff₀ pos).mp ht
  have error : ‖v 1 • (t • c₁)‖≤k/2 := calc
    ‖v 1 • (t • c₁)‖=‖v 1‖*(|t| * ‖c₁‖) := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ 1*(|t| * ‖c₁‖) := mul_le_mul_of_nonneg_right scalar (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ ≤ |t| * cap := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ ≤ k/2 := budget
  have triangle : ‖v 0 • a+v 1 • c₀‖≤‖v 0 • a+v 1 • (c₀+t • c₁)‖+‖v 1 • (t • c₁)‖ := by
    calc
      _ = ‖(v 0 • a+v 1 • (c₀+t • c₁))-v 1 • (t • c₁)‖ := by
        rw [smul_add]
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
  simpa [Fin.sum_univ_two] using (show k/2≤‖v 0 • a+v 1 • (c₀+t • c₁)‖ by linarith)

/-- Delete a membership test from the reserve without moving any of
its numbers, its root field or its central irrational phase. -/
theorem OriginalOpeningReserve.map {P V : T → D₂ →ₗ[ℝ] Matrix ι (Fin 2) ℝ} {b : Fin 2 → D₂}
    {g g' : T → Prop} {δ : ℝ} (bought : OriginalOpeningReserve P V b g δ) (keep : ∀ z,g z → g' z) :
    OriginalOpeningReserve P V b g' δ := by
  obtain ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,atTime,divisors⟩ := bought
  refine ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,?_,divisors⟩
  intro s hs
  exact ⟨keep (p,s) (atTime s hs).1,(atTime s hs).2⟩

theorem OriginalOpeningReserve.mono_radius {P V : T → D₂ →ₗ[ℝ] Matrix ι (Fin 2) ℝ}
    {b : Fin 2 → D₂} {g : T → Prop} {α β : ℝ} (bought : OriginalOpeningReserve P V b g α) (ab : α≤β) :
    OriginalOpeningReserve P V b g β := by
  obtain ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,tail⟩ := bought
  exact ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb.trans_le ab,hL,Lt,tR,Rb.trans_le ab,tail⟩

end SpectralWindow

#print axioms buy_original_opening_reserve
#print axioms OriginalOpeningReserve.to_spectrum

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
