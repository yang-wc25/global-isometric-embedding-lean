import CriticalEmbedding.SignedPencils.P04.MovingOrdinaryHost
import CriticalEmbedding.Coefficients.NativeOriginalOpenedReserve
import CriticalEmbedding.Coefficients.NativeNormalizedMaterialPhase
import CriticalEmbedding.Coefficients.NativePhysicalGradeBall
import CriticalEmbedding.NewBatch06.SmoothBracketTime

/-! Continue the quadratic target on the original normalized spectrum. The
time bracket and the grade-neighborhood price are paid on the full joint
parameter domain before the oscillator grade is chosen. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function CriticalEmbedding.NewBatch06
open scoped ComplexOrder Classical Topology ContDiff BigOperators Matrix.Norms.Elementwise

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Fintype ι] [DecidableEq ι]
local notation "D" => X×ℝ
local notation "Cols" => Matrix ι (Fin 2) ℂ

/-- The root time is selected once over an open parameter set. The closed
bracket witnesses the inverse estimate; the price applies on balls in all
the parameter and time coordinates simultaneously. -/
def OriginalMaterialTimeWindow (pos neg : D → ℝ) (whereGood : D → Prop)
    (c : X) (oldL t₀ oldR : ℝ) (q : ℚ) : Prop :=
  let ratio (y : D) := pos y/|neg y|
  ∃ L R slope gap width price : ℝ,∃ O : Set X,∃ τ : X → ℝ,
    oldL<L ∧ L<t₀ ∧ t₀<R ∧ R<oldR ∧ 0<slope ∧ 0<gap ∧ 0<width ∧ 0<price ∧
      IsOpen O ∧ c∈O ∧ τ c=t₀ ∧ ContDiffOn ℝ ∞ τ O ∧
      ∀ x∈O,τ x∈Ioo L R ∧ ratio (x,τ x)=quadraticSurd q ∧
        ratio (x,L)+gap<quadraticSurd q ∧ quadraticSurd q+gap<ratio (x,R) ∧
        (∀ t∈Icc L R,whereGood (x,t) ∧ slope≤deriv (fun s => ratio (x,s)) t ∧
          (ratio (x,t)=quadraticSurd q ↔ t=τ x) ∧ |t-τ x|≤|ratio (x,t)-quadraticSurd q|/slope) ∧
        ∀ K : ℕ,0<K → ∀ y∈Metric.closedBall (x,τ x) (width/(K:ℝ)^2),
          neg y<0 ∧ ∀ a b : ℕ,a+1≤K →
            price/((a:ℝ)+1)≤|((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y| ∧
            0 < |((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y|

/-- Bring a transverse reference time germ into a joint normalized spectrum.
Every material point in the final open neighborhood shares the same bracket
and the same quadratic target. -/
theorem original_material_time_window (pos neg : D → ℝ) (good : D → Prop) (c : X) (q : ℚ)
    {L t₀ R σ : ℝ} (ltime : L<t₀) (rtime : t₀<R) (slope : 0<σ) (f₀ : ℝ → ℝ)
    (floor : ∀ t∈Icc L R,σ≤deriv f₀ t) (hit : f₀ t₀=quadraticSurd q)
    (germ : (fun t => pos (c,t)/|neg (c,t)|) =ᶠ[𝓝 t₀] f₀)
    (near : ∀ᶠ y in 𝓝 (c,t₀),good y ∧ neg y<0 ∧ ContDiffAt ℝ ∞ neg y ∧
      ContDiffAt ℝ ∞ (fun v => pos v/|neg v|) y) :
    OriginalMaterialTimeWindow pos neg good c L t₀ R q := by
  let ratio (y : D) := pos y/|neg y|
  let center : D := (c,t₀)
  have at₀ := near.self_of_nhds
  have floor₀ : σ≤deriv (fun s => ratio (c,s)) t₀ := by
    change σ≤deriv (fun s => pos (c,s)/|neg (c,s)|) t₀
    rw [germ.deriv_eq]
    exact floor _ ⟨ltime.le,rtime.le⟩
  have hd := eventually_partial_deriv_gt_half ratio c t₀ (at₀.2.2.2.of_le (by norm_num))
    (slope.trans_le floor₀)
  have common := near.and (hd.mono fun y hy => (div_le_div_of_nonneg_right floor₀ (by norm_num : (0:ℝ)≤2)).trans_lt hy)
  rw [nhds_prod_eq] at common
  obtain ⟨Q,hQ,J,hJ,rect⟩ := Filter.eventually_prod_iff.mp common
  obtain ⟨l,r,η,oldL,lt,tr,oldR,hη,low,high,inside⟩ :=
    exists_inner_closed_bracket_at_same_center ltime rtime slope floor (hJ.and germ)
  have left := inside l (left_mem_Icc.mpr (lt.trans tr).le)
  have right := inside r (right_mem_Icc.mpr (lt.trans tr).le)
  have lc : ContinuousAt (fun x => ratio (x,l)) c :=
    (rect hQ.self_of_nhds left.1).1.2.2.2.continuousAt.comp (f := fun x : X => (x,l))
      (continuousAt_id.prodMk continuousAt_const)
  have rc : ContinuousAt (fun x => ratio (x,r)) c :=
    (rect hQ.self_of_nhds right.1).1.2.2.2.continuousAt.comp (f := fun x : X => (x,r))
      (continuousAt_id.prodMk continuousAt_const)
  have lo : ratio (c,l)+η<quadraticSurd q := by rw [show ratio (c,l)=f₀ l from left.2,←hit]; exact low
  have hi : quadraticSurd q+η<ratio (c,r) := by rw [show ratio (c,r)=f₀ r from right.2,←hit]; exact high
  have lnear : ∀ᶠ x in 𝓝 c,ratio (x,l)+η<quadraticSurd q := (lc.add continuousAt_const).eventually (Iio_mem_nhds lo)
  have rnear : ∀ᶠ x in 𝓝 c,quadraticSurd q+η<ratio (x,r) := rc.eventually (Ioi_mem_nhds hi)
  obtain ⟨O,sub,openO,cO⟩ := mem_nhds_iff.mp ((hQ.and lnear).and rnear)
  have point (x : X) (hx : x∈O) (s : ℝ) (hs : s∈Icc l r) :=
    rect (sub hx).1.1 (inside s hs).1
  obtain ⟨τ,sτ,cert⟩ := exists_contDiffOn_bracket_time_of_residual ratio openO l r (quadraticSurd q) (σ/2)
    (half_pos slope) (by
      intro x hx
      have endpoints := sub hx
      have below : ratio (x,l)<quadraticSurd q :=
        (lt_add_of_pos_right (ratio (x,l)) hη).trans endpoints.1.2
      have above : quadraticSurd q<ratio (x,r) :=
        (lt_add_of_pos_right (quadraticSurd q) hη).trans endpoints.2
      obtain ⟨t,ht,target,_,inv⟩ := exists_unique_interior_center_of_deriv_floor
        (f := fun s => ratio (x,s)) (α := quadraticSurd q) (lt.trans tr) (half_pos slope)
        (fun s hs => (point x hx s hs).2.le) below above
      have ht' := Ioo_subset_Icc_self ht
      exact ⟨t,ht,target,inv,(point x hx t ht').1.2.2.2,((half_pos slope).trans (point x hx t ht').2).ne'⟩)
  have base : τ c=t₀ := (((cert c cO).2.2.1 t₀ ⟨lt.le,tr.le⟩).mp (germ.eq_of_nhds.trans hit)).symm
  let bound := -neg center/2
  have bg : 0<bound := half_pos (neg_pos.mpr at₀.2.1)
  have negative : neg center<0 := at₀.2.1
  have below : neg center < -bound := by dsimp only [bound]; linarith only [negative]
  have ng : ∀ᶠ y in 𝓝 center,neg y < -bound := at₀.2.2.1.continuousAt.eventually (Iio_mem_nhds below)
  have grade := original_finite_grade_window pos neg center q bg ng at₀.2.2.2
  have τbase : (c,τ c)=center := Prod.ext rfl base
  have exacts : ∀ᶠ x in 𝓝 c,pos (x,τ x)/|neg (x,τ x)|=quadraticSurd q :=
    Filter.eventually_of_mem (openO.mem_nhds cO) fun x hx => (cert x hx).2.1
  obtain ⟨O',openO',memO',width,price,hw,hp,bands⟩ := grade.moving_centers (fun x => (x,τ x)) c
    τbase (continuousAt_id.prodMk (sτ.contDiffAt (openO.mem_nhds cO)).continuousAt) exacts
  refine ⟨l,r,σ/2,η,width,price,O∩O',τ,oldL,lt,tr,oldR,half_pos slope,hη,hw,hp,openO.inter openO',
    ⟨cO,memO'⟩,base,sτ.mono inter_subset_left,?_⟩
  intro x hx
  rcases hx with ⟨hx,hx'⟩
  obtain ⟨ht,target,unique,inv⟩ := cert x hx
  refine ⟨ht,target,(sub hx).1.2,(sub hx).2,?_,bands x hx'⟩
  intro s hs
  exact ⟨(point x hx s hs).1.1,(point x hx s hs).2.le,unique s hs,inv s hs⟩

/-- The actual phase graph and the exact old time trace supply a common
closed material-time room. The chosen imaginary weight belongs to the same
unscaled physical columns for every nearby material parameter. -/
theorem original_phase_material_time_price
    (P F : D → Cols) (s : ℝ → ℂ) (H₀ : ℝ → Matrix ι ι ℂ) (c : X) (t₀ : ℝ)
    (good : D → Prop) (localGood : ∀ᶠ y in 𝓝 (c,t₀),good y)
    (smooth : ∀ᶠ y in 𝓝 (c,t₀),ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ F y)
    (ss : ∀ᶠ t in 𝓝 t₀,ContDiffAt ℝ ∞ s t) (small : ‖s t₀‖<1)
    (old : ∀ᶠ t in 𝓝 t₀,
      let U := rightChartColumns (P (c,t)) (s t)
      let V := rightChartColumns (F (c,t)) (s t)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) U
      phaseCompatibilityMatrix U V=0 ∧ (phaseRowGram U V).PosDef ∧ twoColumnGram Z=phaseRowGram U V)
    (q : ℚ) {L R σ : ℝ} (hL : L<t₀) (hR : t₀<R) (hσ : 0<σ)
    (f₀ : ℝ → ℝ) (floor : ∀ t∈Icc L R,σ≤deriv f₀ t) (hit : f₀ t₀=quadraticSurd q)
    (trace : ∀ᶠ t in 𝓝 t₀,
      let U := rightChartColumns (P (c,t)) (s t)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) U
      spectralRatio (gramCross Z) (gramDet Z)=f₀ t) :
    ∃ (θ : D → ℂ) (H : D → Matrix ι ι ℂ),
      (∀ᶠ t in 𝓝 t₀,θ (c,t)=s t) ∧
      let U (y : D) := rightChartColumns (P y) (θ y)
      let Z (y : D) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
      OriginalMaterialTimeWindow (fun y => spectralPlus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => spectralMinus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => good y ∧ OriginalMaterialPhaseAt P F θ H y) c L t₀ R q := by
  have irr := (trace.self_of_nhds.trans hit).symm ▸ quadraticSurd_irrational q
  obtain ⟨θ,H,phase,central⟩ := original_material_spectral_germ P F s H₀ c t₀ smooth ss small old irr
  refine ⟨θ,H,central.mono (fun _ h => h.1),?_⟩
  let U (y : D) := rightChartColumns (P y) (θ y)
  let Z (y : D) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
  let pos (y : D) := spectralPlus (gramCross (Z y)) (gramDet (Z y))
  let neg (y : D) := spectralMinus (gramCross (Z y)) (gramDet (Z y))
  apply original_material_time_window pos neg _ c q hL hR hσ f₀ floor hit
  · filter_upwards [central,trace] with t ht hg
    exact ht.2.2.2.2.trans hg
  · filter_upwards [phase,localGood] with y hy hg
    have hphase := hy
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,negative,_,_,_,sn,sr⟩ := hphase
    exact ⟨⟨hg,hy⟩,negative,sn,sr⟩

#print axioms original_material_time_window
#print axioms original_phase_material_time_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/- Isolated elaboration of the ordinary-spectrum production lemmas while the
physical election chain is pending. Never merge this branch. -/

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpectralLemmas
open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Phase1
open scoped Classical ContDiff BigOperators InnerProductSpace Topology
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

section OpeningTables

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

variable {I K A Y : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem reserve_of_opened_frames
    (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (F : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ)
    (u : ℝ×ℝ → A) (r : ℝ×ℝ → Fin 2 → A) (l : ℝ×ℝ → Fin 2 → Y)
    (u₀ : A) (r₀ : Fin 2 → A) (v : K → Y) (a c₀ c₁ : K → ℝ)
    (ind : LinearIndependent ℝ ![a,c₀])
    (atCenter : ∀ t,u (0,t)=u₀ ∧ r (0,t)=r₀ ∧
      l (0,t)=![∑ i,a i • v i,∑ i,(c₀+t • c₁) i • v i])
    (smooth : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ u y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ ∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y)
    (b : Fin 2 → Fin 2 → ℝ)
    (certificate :
      let P₀ := openingReadTable X r₀ v
      let V₀ := openingReadTable (fun i => F i u₀) r₀ v
      let U := columnsOfRealImag (P₀ (b 0)) (P₀ (b 1))
      let W := columnsOfRealImag (V₀ (b 0)) (V₀ (b 1))
      0<physicalRealForm U W a a ∧ 0<physicalRealForm U W c₀ c₀ ∧ physicalRealForm U W a c₀=0 ∧
      ∀ t : ℝ,physicalCompatibilityRealForm U W a (c₀+t • c₁)=0 ∧
        physicalCompatibilityImagForm U W a (c₀+t • c₁)=0 ∧ physicalImagForm U W a (c₀+t • c₁)=t)
    {frames : ℝ×ℝ → Prop} (hf : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),frames y) :
    ∃ radius gain : ℝ,0<radius ∧ 0<gain ∧
      (∀ t : ℝ,|t|≤radius → ∀ z : Fin 2 → ℝ,‖z‖=1 → gain≤‖∑ i,z i • ![a,c₀+t • c₁] i‖) ∧
      (∀ y∈Metric.ball ((0,0):ℝ×ℝ) radius,frames y) ∧
      ∀ good : ℝ×ℝ → Prop,(∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),y.1≠0 → good y) → ∀ α : ℝ,0<α →
        OriginalOpeningReserve (fun y => openingReadTable X (r y) (l y))
          (fun y => openingReadTable (fun i => F i (u y)) (r y) (l y)) b good (min α radius) := by
  obtain ⟨pSmooth,vSmooth,matched⟩ := opening_gaussian_germs X F u r l u₀ r₀ v a c₀ c₁ atCenter smooth b
  obtain ⟨ρ,gain,pr,pg,low⟩ := crossing_coefficient_gain a c₀ c₁ ind
  have hframes : {y | frames y} ∈ 𝓝 ((0,0):ℝ×ℝ) := hf
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp hframes
  have pos : 0<min ρ δ := lt_min pr hδ
  refine ⟨min ρ δ,gain,pos,pg,fun t ht => low t (ht.trans (min_le_left _ _)),
    fun _ hy => ball (Metric.ball_subset_ball (min_le_right _ _) hy),?_⟩
  intro good hg α hα
  let P₀ := openingReadTable X r₀ v
  let V₀ := openingReadTable (fun i => F i u₀) r₀ v
  exact buy_original_opening_reserve (fun y => openingReadTable X (r y) (l y))
    (fun y => openingReadTable (fun i => F i (u y)) (r y) (l y)) b
    (columnsOfRealImag (P₀ (b 0)) (P₀ (b 1))) (columnsOfRealImag (V₀ (b 0)) (V₀ (b 1)))
    a c₀ c₁ (min α (min ρ δ)) (lt_min hα pos) good hg certificate pSmooth vSmooth (.of_forall matched)

end OpeningTables

private theorem injective_of_two_independent_images
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (x : Fin 2 → X)
    (dim : finrank ℝ X=2) (ind : LinearIndependent ℝ (fun i => T (x i))) :
    Injective T := by
  classical
  let y : Fin 2 → LinearMap.range T := fun i => ⟨T (x i),x i,rfl⟩
  have yi : LinearIndependent ℝ y := LinearIndependent.of_comp (LinearMap.range T).subtype ind
  have bound : 2 ≤ finrank ℝ (LinearMap.range T) := by simpa using yi.fintype_card_le_finrank
  have total := T.finrank_range_add_finrank_ker
  have zero : finrank ℝ (LinearMap.ker T)=0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)

/-- Keep the original interval and every spectral and divisor receipt
while applying a condition proved on its ambient ball. -/
private theorem reserve_map_in_ball {k : ℕ}
    {R S : ℝ×ℝ → (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin 2) ℝ} {v : Fin 2 → (Fin 2 → ℝ)}
    {condition result : ℝ×ℝ → Prop} {δ₀ : ℝ} (res : OriginalOpeningReserve R S v condition δ₀)
    (keep : ∀ y∈Metric.ball ((0,0):ℝ×ℝ) δ₀,condition y → result y) :
    OriginalOpeningReserve R S v result δ₀ := by
  obtain ⟨p,l,t,r,slope,gap,c,cap,price,rat,root,H,hp,pb,hl,lt',tr,rb,ps,pg,pc,cc,pp,
    low,high,hit,irr,unique,inverse,«on»,tail⟩ := res
  refine ⟨p,l,t,r,slope,gap,c,cap,price,rat,root,H,hp,pb,hl,lt',tr,rb,ps,pg,pc,cc,pp,
    low,high,hit,irr,unique,inverse,?_,tail⟩
  intro t' ht'
  have pos' := hl.trans_le ht'.1
  have «near» : (p,t')∈Metric.ball ((0,0):ℝ×ℝ) δ₀ := by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos pos'] using
      max_lt pb (ht'.2.trans_lt rb)
  exact ⟨keep (p,t') «near» («on» t' ht').1,(«on» t' ht').2⟩

private theorem mappedPolarCriterion {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (R : Submodule ℝ X) (criterion : Y → Prop)
    (reads : ∀ v, v ∈ R ↔ criterion (e v)) :
    ∀ y, y ∈ R.map e.toLinearMap ↔ criterion y := by
  intro y
  obtain ⟨v,rfl⟩ := e.surjective y
  refine Iff.trans ?_ (reads v)
  constructor
  · rintro ⟨w,hw,h⟩
    exact e.injective h ▸ hw
  · exact fun hv => ⟨v,hv,rfl⟩

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
private theorem ordinary_two_quadratic_tests {P : Type*} [TopologicalSpace P]
    (co : P → Y) (O : Set P)
    (singles : ∀ G : Set P,IsOpen G → (G∩O).Nonempty → ∀ Q : QuadraticForm ℝ Y,Q≠0 →
      ∃ p∈G∩O,Q (co p)≠0)
    (G G' : Set P) (g : IsOpen G) (g' : IsOpen G') (hit : (G∩O).Nonempty) (hit' : (G'∩O).Nonempty)
    (B : QuadraticMap ℝ Y (QuadraticForm ℝ Y)) (nz : B≠0) :
    ∃ p∈G∩O,∃ p'∈G'∩O,B (co p) (co p')≠0 := by
  obtain ⟨x,hx⟩ : ∃ x,B x≠0 := by
    by_contra! h
    exact nz (DFunLike.ext _ _ h)
  obtain ⟨y,hy⟩ : ∃ y,B x y≠0 := by
    by_contra! h
    exact hx (DFunLike.ext _ _ h)
  let ev : QuadraticForm ℝ Y →ₗ[ℝ] ℝ := {
    toFun := fun Q => Q y
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have neQ : ev.compQuadraticMap B≠0 := fun hz => hy (DFunLike.congr_fun hz x)
  obtain ⟨p,pm,pv⟩ := singles G g hit _ neQ
  have neB : B (co p)≠0 := fun hz => pv (DFunLike.congr_fun hz y)
  obtain ⟨p',pm',pv'⟩ := singles G' g' hit' _ neB
  exact ⟨p,pm,p',pm',pv'⟩
end

private theorem angle_opening_preimage {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (i : X →L[ℝ] Y)
    {U : Set Y} (op : IsOpen U) (origin : (0:Y)∈U) :
    i ⁻¹' U ∈ 𝓝 (0:X) := by
  apply (op.preimage i.continuous).mem_nhds
  change i 0 ∈ U
  rwa [map_zero]

private theorem rank_two_of_mapped_angle {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (R : Submodule ℝ X) (rank : finrank ℝ (R.map e.toLinearMap)=2) : finrank ℝ R=2 :=
  (R.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.trans rank

section Spectrum

variable {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
local notation "AngularTime" => (ℝ×ℝ)
local notation "TwoRows" => (Fin 2 → ℝ)

open CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise

/-- Keep the selected root, Hessian and time when strengthening its
pointwise geometric interpretation. -/
theorem OriginalOpeningSpectrum.map {P V : AngularTime → TwoRows →ₗ[ℝ] Matrix «ι» (Fin 2) ℝ}
    {b : Fin 2 → TwoRows} {g h : AngularTime → Prop} {α : ℝ}
    (bought : OriginalOpeningSpectrum P V b g α) (keep : ∀ z,g z → h z) :
    OriginalOpeningSpectrum P V b h α := by
  obtain ⟨p,t,c,q,root,H,pp,pa,tp,ta,atHit,tail⟩ := bought
  exact ⟨p,t,c,q,root,H,pp,pa,tp,ta,keep (p,t) atHit,tail⟩

end Spectrum

section Pencil

variable {E X H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Correct the angular coordinate of the moving material pencil.
The same Schur matrix is retained for all angular arguments in the
reference chart, including directions outside the defect locus. -/
theorem original_moving_schur_chart
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (z₀ : E) (mem : z₀∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K : Submodule ℝ X)
    (onto : Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp K.subtypeL))) :
    let B := A z₀ ξ
    ∃ θ : E × K → K,(fun a => θ (z₀,a)) =ᶠ[𝓝 0] id ∧
      ∀ᶠ z in 𝓝 (z₀,(0:K)),
        let C := A z.1 (ξ+(θ z:X))
        let C₀ := A z₀ (ξ+(z.2:X))
        z.1∈U ∧ ContDiffAt ℝ ∞ θ z ∧ (fderiv ℝ (fun a => θ (z.1,a)) z.2).IsInvertible ∧
        (rankQBlockA B C).IsInvertible ∧ (rankQBlockA B C₀).IsInvertible ∧
        rankQSchur B C=rankQSchur B C₀ ∧ finrank ℝ C.ker=finrank ℝ C₀.ker := by
  intro B
  let o := (z₀,(0:K))
  let op (z : E × K) := A z.1 (ξ+(z.2:X))
  let S (z : E × K) := rankQSchur B (op z)
  have atBase : op o=B := by simp [op,o,B]
  have domain : ∀ᶠ z : (E×K) in 𝓝 o,z.1∈U :=
    (continuous_fst.tendsto o).eventually (opened.mem_nhds mem)
  have so : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ op z := domain.mono fun z hz =>
    ((smooth.contDiffAt (opened.mem_nhds hz)).comp z contDiffAt_fst).clm_apply
      (contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp z contDiffAt_snd))
  have bInv : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have pi : ∀ᶠ z in 𝓝 o,(rankQBlockA B (op z)).IsInvertible := by
    have cont := (rankQBlockA_contDiff B).continuous.continuousAt.comp so.self_of_nhds.continuousAt
    have pivot : (rankQBlockA B (op o)).IsInvertible := by
      rw [atBase]
      exact bInv
    exact cont.eventually pivot.eventually_nhds
  have ss : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ S z :=
    (so.and pi).mono fun z h => (rankQSchur_contDiffAt B (op z) h.2).comp z h.1
  let v := (A z₀).comp K.subtypeL
  have add (a : K) : op (z₀,0+a)=B+v a := by simp [op,B,v]
  have hd : HasFDerivAt (fun a : K => S (z₀,0+a)) ((rankQNormalBlock B).comp v) 0 := by
    simpa only [S,add] using rankQSchur_hasFDerivAt_add_packet B v
  obtain ⟨θ,here,move⟩ := exists_smooth_schur_level_identification (A := B.ker →L[ℝ] B.rangeᗮ)
    S z₀ 0 ((rankQNormalBlock B).comp v) onto ss hd
  have center : θ (z₀,(0:K))=0 := here.self_of_nhds
  have toNew : Tendsto (fun z : E×K => (z.1,θ z)) (𝓝 o) (𝓝 o) := by
    have hcomp : ContinuousAt (fun z : E×K => (z.1,θ z)) o :=
      continuousAt_fst.prodMk move.self_of_nhds.1.continuousAt
    simpa only [o,center] using hcomp.tendsto
  have toOld : Tendsto (fun z : E×K => (z₀,z.2)) (𝓝 o) (𝓝 o) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  refine ⟨θ,here,?_⟩
  filter_upwards [domain,move,toNew.eventually pi,toOld.eventually pi] with z hz solved fresh old
  have exactSchur : rankQSchur B (op (z.1,θ z))=rankQSchur B (op (z₀,z.2)) := solved.2.1
  have left := (rankQSchurKernelEquiv B (op (z.1,θ z)) fresh).finrank_eq
  have right := (rankQSchurKernelEquiv B (op (z₀,z.2)) old).finrank_eq
  refine ⟨hz,solved.1,solved.2.2,fresh,old,exactSchur,?_⟩
  change finrank ℝ (op (z.1,θ z)).ker=finrank ℝ (op (z₀,z.2)).ker
  rw [←left,←right,exactSchur]

private theorem signed_schur_chart {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (c : E) (hc : c∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K R : Submodule ℝ X) (inside : R≤K)
    (narrow : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp R.subtypeL)))
    (pair : H →L[ℝ] S →L[ℝ] ℝ) (σ₀ : S) (sign : ℝ)
    (positive : 0<sign*pair (A c ξ ξ) σ₀) :
    ∃ θ : E × K → K,(fun a => θ (c,a)) =ᶠ[𝓝 0] id ∧
      ∀ᶠ t : (E × K) × S in 𝓝 ((c,(0:K)),σ₀),
        let v := ξ+(θ t.1:X)
        let w := ξ+(t.1.2:X)
        t.1.1∈U ∧ ContDiffAt ℝ ∞ θ t.1 ∧ (fderiv ℝ (fun a => θ (t.1.1,a)) t.1.2).IsInvertible ∧
        finrank ℝ (A t.1.1 v).ker=finrank ℝ (A c w).ker ∧ 0<sign*pair (A t.1.1 v v) t.2 := by
  have wide : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp K.subtypeL)) := by
    intro y
    obtain ⟨r,hr⟩ := narrow y
    exact ⟨⟨(r:X),inside r.property⟩,hr⟩
  obtain ⟨angle,fixed,vary⟩ := original_moving_schur_chart A U opened c hc smooth ξ K wide
  let z₀ : (E × K) × S := ((c,0),σ₀)
  let direction (t : E × K) := ξ+(angle t:X)
  let signed (t : (E × K) × S) := sign*pair (A t.1.1 (direction t.1) (direction t.1)) t.2
  have ξ₀ : direction (c,0)=ξ := by
    have h : angle (c,0)=0 := fixed.self_of_nhds
    simp [direction,h]
  have start : 0<signed z₀ := by
    change 0<sign*pair (A c (direction (c,0)) (direction (c,0))) σ₀
    rw [ξ₀]
    exact positive
  have sdir : ContinuousAt direction (c,0) :=
    continuousAt_const.add (K.subtypeL.continuous.continuousAt.comp vary.self_of_nhds.2.1.continuousAt)
  have first : ContinuousAt (fun t : (E × K) × S => A t.1.1) z₀ :=
    (smooth.continuousOn.continuousAt (opened.mem_nhds hc)).comp (continuousAt_fst.comp continuousAt_fst)
  have dir : ContinuousAt (fun t : (E × K) × S => direction t.1) z₀ :=
    sdir.comp (f := fun t : (E × K) × S => t.1) (x := z₀) continuousAt_fst
  have cs : ContinuousAt signed z₀ :=
    continuousAt_const.mul ((pair.continuous.continuousAt.comp ((first.clm_apply dir).clm_apply dir)).clm_apply continuousAt_snd)
  refine ⟨angle,fixed,?_⟩
  filter_upwards [(continuous_fst.tendsto z₀).eventually vary,cs.eventually (Ioi_mem_nhds start)] with t ht hs
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.2.2.2,hs⟩

end Pencil

section Rows
variable {X H E T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- For an actual left null vector the graph row is recovered from
its orthogonal projection onto the reference cokernel. -/
theorem original_cokernel_graph_recovers (B C : X →L[ℝ] H)
    (pivot : (rankQBlockA B C).IsInvertible) (l : H) (null : ∀ v,⟪l,C v⟫_ℝ=0) :
    schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l)=l := by
  apply (InnerProductSpace.toDual ℝ H).injective
  ext y
  change ⟪schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l),y⟫_ℝ=⟪l,y⟫_ℝ
  rw [schurCokernelGraph_inner,B.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right]
  let x := rankQRangeSection B ((rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y))
  have zero : B.range.orthogonalProjectionOnto (y-C x)=0 := by
    rw [map_sub]
    change B.range.orthogonalProjectionOnto y-(rankQBlockA B C)
      ((rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y))=0
    rw [pivot.self_apply_inverse,sub_self]
  have mem : y-C x∈B.rangeᗮ := (B.range.orthogonalProjectionOnto_eq_zero_iff).mp zero
  have eq : (schurCokernelProjection B C y:H)=y-C x := by
    calc
      _ = (B.rangeᗮ.orthogonalProjectionOnto (y-C x):H) := by rw [map_sub]; rfl
      _ = _ := congrArg Subtype.val (B.rangeᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y-C x,mem⟩)
  rw [eq,inner_sub_right,null,sub_zero]

/-- Equal Schur residuals transfer both row equations and reproduce
the precise old row on its own slice, for any common pivot. -/
theorem original_schur_pair_transport (B C C' : X →L[ℝ] H)
    (old : (rankQBlockA B C).IsInvertible) (fresh : (rankQBlockA B C').IsInvertible)
    (same : rankQSchur B C'=rankQSchur B C) (r : X) (l : H)
    (right : C r=0) (left : ∀ v,⟪l,C v⟫_ℝ=0) :
    let kr := rankQKernelProjection B r
    let kl := B.rangeᗮ.orthogonalProjectionOnto l
    rankQKernelGraph B C kr=r ∧ schurCokernelGraph B C kl=l ∧
      C' (rankQKernelGraph B C' kr)=0 ∧ ∀ v,⟪schurCokernelGraph B C' kl,C' v⟫_ℝ=0 := by
  intro kr kl
  have rr := rankQKernelGraph_projection_of_mem_ker B C old r right
  have ll := original_cokernel_graph_recovers B C old l left
  refine ⟨rr,ll,?_,?_⟩
  · apply (rankQKernelGraph_mem_ker_iff B C' fresh kr).mpr
    rw [same]
    apply (rankQKernelGraph_mem_ker_iff B C old kr).mp
    change C (rankQKernelGraph B C (rankQKernelProjection B r))=0
    rwa [rr]
  · intro v
    calc
      _ = ⟪kl,rankQSchur B C' (rankQKernelProjection B v)⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C' fresh]
      _ = ⟪kl,rankQSchur B C (rankQKernelProjection B v)⟫_ℝ := by rw [same]
      _ = ⟪schurCokernelGraph B C kl,C v⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C old]
      _ = 0 := by rw [ll]; exact left v

/-- Start with the two entire reference functions along time. The
material and angular variations enter the same smooth graph. Smooth
input curves may have any number of reference time parameters. -/
theorem transport_original_ordinary_rows (A : E → X →L[ℝ] X →L[ℝ] H)
    (U : Set E) (opened : IsOpen U) (z₀ : E) (inU : z₀∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K : Submodule ℝ X)
    (onto : Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp K.subtypeL)))
    (time : T) (displ : T → K) (r : T → Fin 2 → X) (l : T → Fin 2 → H) (atTime : displ time=0)
    (curve : ∀ᶠ t in 𝓝 time,ContDiffAt ℝ ∞ displ t ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧ (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,A z₀ (ξ+(displ t:X)) (r t i)=0) ∧
      ∀ i v,⟪l t i,A z₀ (ξ+(displ t:X)) v⟫_ℝ=0) :
    ∃ (δ : E×T → K) (right : E×T → Fin 2 → X) (left : E×T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time,δ (z₀,t)=displ t ∧ right (z₀,t)=r t ∧ left (z₀,t)=l t) ∧
      ∀ᶠ z in 𝓝 (z₀,time),
        let B := A z.1 (ξ+(δ z:X))
        z.1∈U ∧ ContDiffAt ℝ ∞ δ z ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => right w i) z) ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => left w i) z) ∧
          (∀ i,B (right z i)=0) ∧ (∀ i v,⟪left z i,B v⟫_ℝ=0) ∧
          finrank ℝ B.ker=finrank ℝ (A z₀ (ξ+(displ z.2:X))).ker := by
  let B := A z₀ ξ
  obtain ⟨θ,fix,«near»⟩ := original_moving_schur_chart A U opened z₀ inU smooth ξ K onto
  let argument (z : E×T) := (z.1,displ z.2)
  let δ (z : E×T) := θ (argument z)
  let C (z : E×T) := A z.1 (ξ+(δ z:X))
  let C₀ (t : T) := A z₀ (ξ+(displ t:X))
  let right (z : E×T) (i : Fin 2) := rankQKernelGraph B (C z) (rankQKernelProjection B (r z.2 i))
  let left (z : E×T) (i : Fin 2) := schurCokernelGraph B (C z) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
  have src : Tendsto argument (𝓝 (z₀,time)) (𝓝 (z₀,(0:K))) := by
    have dcont : ContinuousAt (fun w : E×T => displ w.2) (z₀,time) :=
      curve.self_of_nhds.1.continuousAt.comp continuousAt_snd
    have ac : ContinuousAt argument (z₀,time) := continuousAt_fst.prodMk dcont
    have atBase : argument (z₀,time)=(z₀,(0:K)) := Prod.ext rfl atTime
    simpa only [atBase] using ac.tendsto
  have hlocal := src.eventually «near»
  have hcurve := (continuous_snd.tendsto (z₀,time)).eventually curve
  have hdata : ∀ᶠ z : (E×T) in 𝓝 (z₀,time),
      ∀ i,rankQKernelGraph B (C₀ z.2) (rankQKernelProjection B (r z.2 i))=r z.2 i ∧
        schurCokernelGraph B (C₀ z.2) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))=l z.2 i ∧
        C z (right z i)=0 ∧ ∀ v,⟪left z i,C z v⟫_ℝ=0 := by
    filter_upwards [hlocal,hcurve] with z hz hc
    have row (i : Fin 2) := original_schur_pair_transport B (C₀ z.2) (C z)
      hz.2.2.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.1 (r z.2 i) (l z.2 i) (hc.2.2.2.1 i) (hc.2.2.2.2 i)
    exact row
  refine ⟨δ,right,left,?_,?_⟩
  · have line := (continuous_const.prodMk continuous_id :
        Continuous (fun t : T => (z₀,t))).continuousAt (x := time)
    have fixed : ∀ᶠ t in 𝓝 time,θ (z₀,displ t)=displ t := by
      exact curve.self_of_nhds.1.continuousAt.tendsto.eventually
        (show ∀ᶠ a in 𝓝 (displ time),θ (z₀,a)=a from atTime.symm ▸ fix)
    filter_upwards [fixed,line.tendsto.eventually hdata] with t ht rows
    have eq : C (z₀,t)=C₀ t := congrArg (fun a : K => A z₀ (ξ+(a:X))) ht
    refine ⟨ht,funext (fun i => ?_),funext (fun i => ?_)⟩
    · change rankQKernelGraph B (C (z₀,t)) _=r t i
      rw [eq]
      exact (rows i).1
    · change schurCokernelGraph B (C (z₀,t)) _=l t i
      rw [eq]
      exact (rows i).2.1
  · filter_upwards [hlocal,hcurve,hdata] with z hz hc rows
    have sd : ContDiffAt ℝ ∞ δ z := hz.2.1.comp z
      (contDiffAt_fst.prodMk (hc.1.comp z contDiffAt_snd))
    have sc : ContDiffAt ℝ ∞ C z := ((smooth.contDiffAt (opened.mem_nhds hz.1)).comp z contDiffAt_fst).clm_apply
      (contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp z sd))
    have smoothR (i : Fin 2) : ContDiffAt ℝ ∞ (fun w : E×T => r w.2 i) z := by
      have hr : ContDiffAt ℝ ∞ (fun t => r t i) z.2 := hc.2.1 i
      exact hr.comp z contDiffAt_snd
    have smoothL (i : Fin 2) : ContDiffAt ℝ ∞ (fun w : E×T => l w.2 i) z := by
      have hl : ContDiffAt ℝ ∞ (fun t => l t i) z.2 := hc.2.2.1 i
      exact hl.comp z contDiffAt_snd
    have lifts (i : Fin 2) := schur_lifted_pair_smooth B C
      (fun z : E×T => B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
      (fun z : E×T => rankQKernelProjection B (r z.2 i)) z sc
      (B.rangeᗮ.orthogonalProjectionOnto.contDiff.contDiffAt.comp z (smoothL i))
      ((rankQKernelProjection B).contDiff.contDiffAt.comp z (smoothR i)) hz.2.2.2.1
    exact ⟨hz.1,sd,fun i => (lifts i).1,fun i => (lifts i).2,fun i => (rows i).2.2.1,
      fun i => (rows i).2.2.2,hz.2.2.2.2.2.2⟩

/-- Transport rows in an arbitrary presentation of the right kernel and
left pairings. The coordinate space may vary with the base point. -/
private theorem transport_presented_rows {Y : E → Type*}
    [∀ p, AddCommGroup (Y p)] [∀ p, Module ℝ (Y p)]
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (c : E) (hc : c ∈ U) (smooth : ContDiffOn ℝ ∞ A U)
    (K : Submodule ℝ X) (u : X) (time : T) (ψ : T → K)
    (r : T → Fin 2 → X) (l : T → Fin 2 → H)
    (normal : Surjective ((rankQNormalBlock (A c (u + (ψ time : X)))).comp ((A c).comp K.subtypeL)))
    (R : ∀ p, p ∈ U → X → Submodule ℝ X) (cot : ∀ p, p ∈ U → X ≃ₗ[ℝ] Y p)
    (polar : ∀ p, p ∈ U → X → Y p → H → ℝ)
    (ker : ∀ p (h : p ∈ U) ξ, (A p ξ).ker = R p h ξ)
    (pair : ∀ p (h : p ∈ U) ξ v z, ⟪z, A p ξ v⟫_ℝ = polar p h ξ (cot p h v) z)
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u + (ψ t : X)
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, cot c hc (r t i) ∈ (R c hc ξ).map (cot c hc).toLinearMap) ∧
      ∀ i η, polar c hc ξ η (l t i) = 0) :
    ∃ (angle : E × T → X) (right : E × T → Fin 2 → X) (left : E × T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time, angle (c,t) = u + (ψ t : X) ∧ right (c,t) = r t ∧ left (c,t) = l t) ∧
      ∀ᶠ y in 𝓝 (c,time), ∃ h : y.1 ∈ U,
        ContDiffAt ℝ ∞ angle y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
        finrank ℝ (R y.1 h (angle y)) = finrank ℝ (R c hc (u + (ψ y.2 : X))) ∧
        (∀ i, right y i ∈ R y.1 h (angle y)) ∧
        (∀ i, cot y.1 h (right y i) ∈ (R y.1 h (angle y)).map (cot y.1 h).toLinearMap) ∧
        ∀ i η, polar y.1 h (angle y) η (left y i) = 0 := by
  let ξ (t : T) := u + (ψ t : X)
  let inc (t : T) := ψ t - ψ time
  have eq (t : T) : ξ time + (inc t : X) = ξ t := by
    change (u + (ψ time : X)) + ((ψ t - ψ time : K) : X) = u + (ψ t : X)
    rw [Submodule.coe_sub]
    abel
  have reference : ∀ᶠ t in 𝓝 time, ContDiffAt ℝ ∞ inc t ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, A c (ξ time + (inc t : X)) (r t i) = 0) ∧
      ∀ i v, ⟪l t i, A c (ξ time + (inc t : X)) v⟫_ℝ = 0 := by
    filter_upwards [ref] with t h
    rw [eq]
    refine ⟨h.1.sub contDiffAt_const, h.2.1, h.2.2.1, ?_, ?_⟩
    · intro i
      obtain ⟨v, hv, ev⟩ := h.2.2.2.1 i
      have e : v = r t i := (cot c hc).injective ev
      change r t i ∈ (A c (ξ t)).ker
      rw [ker c hc (ξ t), ← e]
      exact hv
    · intro i v
      rw [pair c hc (ξ t) v (l t i)]
      exact h.2.2.2.2 i (cot c hc v)
  obtain ⟨χ, rights, lefts, fixed, vary⟩ :=
    transport_original_ordinary_rows A U opened c hc smooth (ξ time) K normal
      time inc r l (sub_self _) reference
  let dir (y : E × T) := ξ time + (χ y : X)
  refine ⟨dir, rights, lefts, ?_, ?_⟩
  · filter_upwards [fixed] with t h
    exact ⟨(congrArg (fun a : K => ξ time + (a : X)) h.1).trans (eq t), h.2⟩
  · filter_upwards [vary] with y h
    obtain ⟨hy, hχ, hr, hl, rz, lz, dim⟩ := h
    have member (i : Fin 2) : rights y i ∈ R y.1 hy (dir y) := by
      rw [← ker y.1 hy (dir y)]
      exact rz i
    refine ⟨hy, contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp y hχ), hr, hl,
      ?_, member, fun i => ⟨_, member i, rfl⟩, ?_⟩
    · rw [← ker y.1 hy (dir y), ← ker c hc (u + (ψ y.2 : X))]
      rw [eq y.2] at dim
      exact dim
    · intro i η
      obtain ⟨v, rfl⟩ := (cot y.1 hy).surjective η
      exact (pair y.1 hy (dir y) v (lefts y i)).symm.trans (lz i v)

end Rows

theorem OriginalOpeningReserve.map_in_ball {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
    {P V : (ℝ×ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix «ι» (Fin 2) ℝ} {b : Fin 2 → Fin 2 → ℝ}
    {g h : ℝ×ℝ → Prop} {δ : ℝ} (bought : OriginalOpeningReserve P V b g δ)
    (keep : ∀ y∈Metric.ball ((0,0):ℝ×ℝ) δ,g y → h y) : OriginalOpeningReserve P V b h δ := by
  obtain ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,«on»,tail⟩ := bought
  refine ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,?_,tail⟩
  intro s hs
  have small : (p,s)∈Metric.ball ((0,0):ℝ×ℝ) δ := by
    have hpos : 0<s := hL.trans_le hs.1
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos hpos] using
      max_lt pb (hs.2.trans_lt Rb)
  exact ⟨keep _ small («on» s hs).1,(«on» s hs).2⟩

section OrdinaryTableEntries

private theorem paired_read_tables_ext {ι : Type*}
    (left right : ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ) ×
      ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ))
    (agree : ∀ (ν k : Fin 2) (i : ι),
      (left.1 (Pi.single ν 1) i k,left.2 (Pi.single ν 1) i k) =
      (right.1 (Pi.single ν 1) i k,right.2 (Pi.single ν 1) i k)) :
    left = right := by
  apply Prod.ext
  · apply (Pi.basisFun ℝ (Fin 2)).ext
    intro ν
    rw [Pi.basisFun_apply]
    ext i k : 1
    have h := congrArg Prod.fst (agree ν k i)
    exact h
  · apply (Pi.basisFun ℝ (Fin 2)).ext
    intro ν
    rw [Pi.basisFun_apply]
    ext i k : 1
    have h := congrArg Prod.snd (agree ν k i)
    exact h

private theorem paired_read_tables_smooth {ι T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (tab : T → ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ) ×
      ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ))
    (β : Fin 2 → ℝ) (i : ι) (k : Fin 2) (y : T)
    (se : ∀ ν : Fin 2, ContDiffAt ℝ ∞ (fun t =>
      ((tab t).1 (Pi.single ν 1) i k,(tab t).2 (Pi.single ν 1) i k)) y) :
    ContDiffAt ℝ ∞ (fun t => ((tab t).1 β i k,(tab t).2 β i k)) y := by
  have spread : β = ∑ ν, β ν • Pi.single ν (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  have sx : ContDiffAt ℝ ∞ (fun t => ∑ ν, β ν * (tab t).1 (Pi.single ν 1) i k) y :=
    ContDiffAt.sum fun ν _ => contDiffAt_const.mul (se ν).fst
  have sv : ContDiffAt ℝ ∞ (fun t => ∑ ν, β ν * (tab t).2 (Pi.single ν 1) i k) y :=
    ContDiffAt.sum fun ν _ => contDiffAt_const.mul (se ν).snd
  have both (t : T) : ((tab t).1 β i k,(tab t).2 β i k) =
      (∑ ν, β ν * (tab t).1 (Pi.single ν 1) i k,
       ∑ ν, β ν * (tab t).2 (Pi.single ν 1) i k) := by
    conv_lhs => rw [spread]
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact (sx.prodMk sv).congr_of_eventuallyEq (Filter.Eventually.of_forall both)

private theorem open_region_fixed_second {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {region : Set (X × Y)}
    {w : X × Y} (opened : IsOpen region) (hw : w ∈ region) :
    ∀ᶠ p in 𝓝 w.1, (p,w.2) ∈ region := by
  have cont : Continuous (fun p : X => (p,w.2)) := continuous_id.prodMk continuous_const
  exact (cont.tendsto w.1).eventually (opened.mem_nhds (show (w.1,w.2) ∈ region from hw))

end OrdinaryTableEntries

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2200000

section LinearSpeeds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {h : ℕ}

/-- Differentiating the measured output with fixed angular speed
preserves its linear dependence on both the stress and the output
coefficient vector. The derivative on individual output rows suffices. -/
theorem packetDerivativeReads (curve : ℝ → V →ₗ[ℝ] (Fin h → ℝ))
    (read : V → (Fin h → ℝ) → ℝ)
    (hd : ∀ Q e,HasDerivAt (fun t => ∑ i,e i*curve t Q i) (read Q e) 0) :
    ∃ speed : V →L[ℝ] (Fin h → ℝ),∀ Q e,read Q e=∑ i,e i*speed Q i := by
  classical
  let val (Q : V) (i : Fin h) := read Q (Pi.single i 1)
  have single (Q : V) (i : Fin h) : HasDerivAt (fun t => curve t Q i) (val Q i) 0 := by
    simpa [val,Pi.single_apply] using hd Q (Pi.single i 1)
  let speed : V →ₗ[ℝ] (Fin h → ℝ) := {
    toFun := val
    map_add' := by
      intro Q S
      funext i
      apply (single (Q+S) i).unique
      simp only [map_add, Pi.add_apply]
      exact (single Q i).add (single S i)
    map_smul' := by
      intro c Q
      funext i
      apply (single (c • Q) i).unique
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact (single Q i).const_mul c }
  refine ⟨speed.toContinuousLinearMap,?_⟩
  intro Q e
  exact (hd Q e).unique (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (single Q i).const_mul (e i)))

end LinearSpeeds

def openingPost {X Y Z T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (h : Z →L[ℝ] T) (A : X →L[ℝ] Y →L[ℝ] Z) :
    X →L[ℝ] Y →L[ℝ] T := (ContinuousLinearMap.compL ℝ Y Z T h).comp A

def openingPolarCore {X U S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (cot : X ≃ₗ[ℝ] U) (B : S →ₗ[ℝ] LinearMap.BilinForm ℝ U) :
    X →L[ℝ] X →L[ℝ] S →L[ℝ] ℝ :=
  let lift := (LinearMap.toContinuousLinearMap :
    (S →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (S →L[ℝ] ℝ)).toLinearMap
  let read (u : X) := ((lift.comp ((B.flip (cot u)).flip)).comp cot.toLinearMap).toContinuousLinearMap
  LinearMap.toContinuousLinearMap {
    toFun := read
    map_add' := by
      intro u v
      ext r Q
      change B Q (cot (u+v)) (cot r)=B Q (cot u) (cot r)+B Q (cot v) (cot r)
      rw [map_add,map_add,LinearMap.add_apply]
    map_smul' := by
      intro c u
      ext r Q
      change B Q (cot (c • u)) (cot r)=c*(B Q (cot u) (cot r))
      rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] }

theorem openingEntryCore {A Y S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {n h : ℕ} (left : Y →L[ℝ] S) (pol : A →L[ℝ] A →L[ℝ] S →L[ℝ] ℝ)
    (row : Fin n → A) (inverse : (S →L[ℝ] ℝ) →L[ℝ] (Fin h → ℝ))
    (speed : Fin n → S →L[ℝ] (Fin h → ℝ)) :
    ∃ (X : Fin n → A →L[ℝ] Y →L[ℝ] ℝ) (V : Fin n → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ),
      ∀ i u v l, X i v l=pol (row i) v (left l) ∧
        V i u v l=∑ j,inverse (pol u v) j*speed i (left l) j := by
  let X (i : Fin n) := ((ContinuousLinearMap.compL ℝ Y S ℝ).flip left).comp (pol (row i))
  let coeff (j : Fin h) := openingPost ((ContinuousLinearMap.proj j).comp inverse) pol
  let entry (i : Fin n) (j : Fin h) : Y →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp ((speed i).comp left)
  let V (i : Fin n) := ∑ j : Fin h,openingPost ((ContinuousLinearMap.id ℝ ℝ).smulRight (entry i j)) (coeff j)
  refine ⟨X,V,?_⟩

  intro i u v l
  refine ⟨rfl,?_⟩
  simp only [V,ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

section OrdinaryTables
open scoped Matrix.Norms.Elementwise

/-- Smoothness of a pair of physical row matrices along an angular
opening, in the original tangent and normal bases at the fixed material
mark. The basis may be chosen independently on every other fiber. -/
theorem smooth_ordinary_gaussian_tables {A Y T : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
    (X : «ι» → A →L[ℝ] Y →L[ℝ] ℝ) (V : «ι» → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ)
    {at₀ : T} (u : T → A) (v : T → Fin 2 → A) (l : T → Fin 2 → Y) (smoothU : ContDiffAt ℝ ∞ u at₀)
    (smoothV : ∀ i,ContDiffAt ℝ ∞ (fun t => v t i) at₀) (smoothL : ∀ i,ContDiffAt ℝ ∞ (fun t => l t i) at₀) :
    (∀ ν,ContDiffAt ℝ ∞ (fun t => (fun i j => X i (v t ν) (l t j) : Matrix «ι» (Fin 2) ℝ)) at₀) ∧
      ∀ ν,ContDiffAt ℝ ∞ (fun t => (fun i j => V i (u t) (v t ν) (l t j) : Matrix «ι» (Fin 2) ℝ)) at₀ := by
  constructor
  · intro ν
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    have hX : ContDiffAt ℝ ∞ (fun t => X i (v t ν)) at₀ :=
      (X i).contDiff.contDiffAt.comp (f := fun t => v t ν) at₀ (smoothV ν)
    exact hX.clm_apply (smoothL j)
  · intro ν
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    letI : SeminormedAddCommGroup (StrongDual ℝ Y) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Y) (F := ℝ)
    letI : NormedAddCommGroup (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    letI : SeminormedAddCommGroup (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    letI : NormedSpace ℝ (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    have hV : ContDiff ℝ ∞ (V i) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := A) (F := A →L[ℝ] Y →L[ℝ] ℝ) (V i)
    have hu : ContDiffAt ℝ ∞ (fun t => V i (u t)) at₀ :=
      hV.contDiffAt.comp (f := u) at₀ smoothU
    exact (hu.clm_apply (smoothV ν)).clm_apply (smoothL j)

end OrdinaryTables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpectralLemmas
