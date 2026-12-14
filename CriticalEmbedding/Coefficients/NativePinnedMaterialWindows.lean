import CriticalEmbedding.Coefficients.NativePinnedSpectralTime

/-! A single positive divisor price works for all extensions of the original
two material tables. The ratio pays the arithmetic loss before the extension.
Only the size of the material neighborhood and its grade radius are local. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open scoped Classical Topology ContDiff Matrix ComplexOrder Matrix.Norms.Elementwise

universe u

/-- Test the normalized pair (r, −1) in the scalar ratio space.
There is no upper bound on the second oscillator index. -/
theorem scalar_material_grade_price (q : ℚ) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ K : ℕ, 0 < K → ∀ r ∈ Metric.closedBall (quadraticSurd q) (δ/(K:ℝ)^2),
      ∀ a b : ℕ, a+1 ≤ K → η/((a:ℝ)+1) ≤ |((a:ℝ)+1)*r-((b:ℝ)+1)| := by
  have smooth : ContDiffAt ℝ ∞ (fun r : ℝ => r / |(-1:ℝ)|) (quadraticSurd q) := by
    simp only [abs_neg,abs_one,div_one]
    exact contDiffAt_id
  obtain ⟨r,δ,η,hr,hδ,hη,grade⟩ := original_finite_grade_window (fun r : ℝ => r)
    (fun _ => (-1:ℝ)) (quadraticSurd q) q (c := 1/2) (by norm_num)
    (Filter.Eventually.of_forall (fun _ => by norm_num)) smooth
  refine ⟨η,δ,hη,hδ,?_⟩
  intro K hK y hy a b ha
  have bound := (grade (quadraticSurd q) (Metric.mem_ball_self hr)
    (by simp) K hK y hy).2 (a+1) (Nat.succ_pos a) ha ((b:ℤ)+1)
  simpa only [Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_natCast,Int.cast_one,
    mul_neg_one,sub_eq_add_neg] using bound

/-- The central pair of indices (0,0) and the prescribed ratio already
control the size of the negative speed. Both inputs precede the extension. -/
private theorem central_material_speed {x y t P : ℝ} (hp : 0 < P)
    (negative : y < 0) (ratio : x/|y| = t) (central : P ≤ |x+y|) :
    y < -(P / (2*(|t|+1))) := by
  have val : x = t * |y| := (div_eq_iff (abs_pos.mpr negative.ne).ne').mp ratio
  have debit : P ≤ (|t|+1)*|y| := by
    apply (central.trans (abs_add_le x y)).trans
    rw [val,abs_mul,abs_abs,add_mul,one_mul]
  have room : P / (2*(|t|+1)) < |y| := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(|t|+1))).mpr
    calc
      P < 2*P := by linarith only [hp]
      _ ≤ 2*((|t|+1)*|y|) := mul_le_mul_of_nonneg_left debit zero_le_two
      _ = |y| * (2*(|t|+1)) := by ring
  rw [abs_of_neg negative] at room
  linarith only [room]

/-- Pull back the scalar ratio band without changing its arithmetic
price. A local Lipschitz bound is charged entirely to the radius. -/
private theorem pullback_material_grade_price {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (pos neg : Y → ℝ) (anchor : Y) {t c η δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ)
    (grade : ∀ K : ℕ, 0 < K → ∀ r ∈ Metric.closedBall t (δ/(K:ℝ)^2),
      ∀ a b : ℕ, a+1 ≤ K → η/((a:ℝ)+1) ≤ |((a:ℝ)+1)*r-((b:ℝ)+1)|)
    (negative : neg anchor < -c) (cn : ContinuousAt neg anchor)
    (regular : ContDiffAt ℝ ∞ (fun y => pos y / |neg y|) anchor) :
    ∃ r width : ℝ, 0 < r ∧ 0 < width ∧ ∀ z ∈ Metric.ball anchor r,
      pos z/|neg z| = t → ∀ K : ℕ, 0 < K → ∀ y ∈ Metric.closedBall z (width/(K:ℝ)^2),
        neg y < 0 ∧ ∀ a b : ℕ, a+1 ≤ K →
          c*η/((a:ℝ)+1) ≤ |((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y| ∧
          0 < |((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y| := by
  let ratio := fun y => pos y / |neg y|
  obtain ⟨D,U,hU,lip⟩ := (regular.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  have negativeNearby : ∀ᶠ y in 𝓝 anchor, neg y < -c :=
    cn.eventually (Iio_mem_nhds negative)
  obtain ⟨R,hR,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem hU negativeNearby)
  let B := (D:ℝ)+1
  have hB : 0 < B := add_pos_of_nonneg_of_pos D.property zero_lt_one
  let width := min (R/2) (δ/B)
  have hw : 0 < width := lt_min (half_pos hR) (div_pos hδ hB)
  have budget : B*width ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_right _ _)
  refine ⟨R/2,width,half_pos hR,hw,?_⟩
  intro z hz hit K hK y hy
  have one : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have sq : 1 ≤ (K:ℝ)^2 := by nlinarith only [one,sq_nonneg ((K:ℝ)-1)]
  have distY := Metric.mem_closedBall.mp hy
  have distZ := Metric.mem_ball.mp hz
  have small : dist y z ≤ R/2 := (distY.trans (div_le_self hw.le sq)).trans (min_le_left _ _)
  have ymem := inside (Metric.mem_ball.mpr
    (show dist y anchor < R by linarith only [dist_triangle y z anchor,small,distZ]))
  have zmem := inside (Metric.mem_ball.mpr (distZ.trans (half_lt_self hR)))
  have band : ratio y ∈ Metric.closedBall t (δ/(K:ℝ)^2) := by
    apply Metric.mem_closedBall.mpr
    have atZ : ratio z = t := hit
    rw [← atZ]
    calc
      _ ≤ (D:ℝ)*dist y z := lip.dist_le_mul y ymem.1 z zmem.1
      _ ≤ B*(width/(K:ℝ)^2) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) distY dist_nonneg hB.le
      _ = (B*width)/(K:ℝ)^2 := (mul_div_assoc _ _ _).symm
      _ ≤ δ/(K:ℝ)^2 := div_le_div_of_nonneg_right budget (sq_nonneg _)
  have lower : neg y < -c := ymem.2
  have ny : neg y < 0 := lower.trans (neg_lt_zero.mpr hc)
  refine ⟨ny,?_⟩
  intro a b ha
  have coeff : c ≤ |neg y| := by rw [abs_of_neg ny]; linarith only [lower]
  have factor : pos y = ratio y * |neg y| := (div_mul_cancel₀ _ (abs_pos.mpr ny.ne).ne').symm
  have signEq : neg y = -|neg y| := by rw [abs_of_neg ny,neg_neg]
  have bound : c*η/((a:ℝ)+1) ≤ |((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y| := by
    calc
      _ = c*(η/((a:ℝ)+1)) := mul_div_assoc _ _ _
      _ ≤ |neg y| * |((a:ℝ)+1)*ratio y-((b:ℝ)+1)| :=
        mul_le_mul coeff (grade K hK _ band a b ha) (by positivity) (abs_nonneg _)
      _ = abs ((((a:ℝ)+1)*ratio y-((b:ℝ)+1))*|neg y|) := by rw [abs_mul,abs_abs,mul_comm]
      _ = _ := by
        congr 1
        calc
          _ = ((a:ℝ)+1)*(ratio y * |neg y|)+((b:ℝ)+1)*(-|neg y|) := by ring
          _ = _ := by rw [←factor,←signEq]
  exact ⟨bound,lt_of_lt_of_le (by positivity) bound⟩

section FixedWindow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The full time window with an appointed price. The open set, width
and time selector remain inside the existential quantifiers. -/
def FixedMaterialTimeWindow (pos neg : (X × ℝ) → ℝ) (whereGood : (X × ℝ) → Prop)
    (c : X) (oldL t₀ oldR : ℝ) (q : ℚ) (price : ℝ) : Prop :=
  let ratio (y : X × ℝ) := pos y/|neg y|
  ∃ L R slope gap width : ℝ,∃ O : Set X,∃ τ : X → ℝ,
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

theorem FixedMaterialTimeWindow.to_window {pos neg : X × ℝ → ℝ} {good : X × ℝ → Prop}
    {x : X} {L t R : ℝ} {q : ℚ} {price : ℝ}
    (paid : FixedMaterialTimeWindow pos neg good x L t R q price) :
    OriginalMaterialTimeWindow pos neg good x L t R q := by
  obtain ⟨l,r,slope,gap,width,O,τ,all⟩ := paid
  exact ⟨l,r,slope,gap,width,price,O,τ,all⟩

end FixedWindow

/-- One price works for every parameter extension with the central
divisor bound. The original smooth selector is merely restricted to an
open set, and the new width never exceeds the purchased one. -/
theorem material_price_before_extension (q : ℚ) (P : ℝ) (hp : 0 < P) :
    ∃ price > 0, ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (pos neg : X × ℝ → ℝ) (good : X × ℝ → Prop) (x : X) (L t R : ℝ),
      OriginalMaterialTimeWindow pos neg good x L t R q →
      P ≤ |pos (x,t) + neg (x,t)| →
      (good (x,t) → neg (x,t) < 0 ∧ ContinuousAt neg (x,t) ∧
        ContDiffAt ℝ ∞ (fun y => pos y / |neg y|) (x,t)) →
      FixedMaterialTimeWindow pos neg good x L t R q price := by
  obtain ⟨η,δ,hη,hδ,grade⟩ := scalar_material_grade_price q
  let c := P / (2*(|quadraticSurd q|+1))
  have hc : 0 < c := div_pos hp (by positivity)
  refine ⟨c*η,mul_pos hc hη,?_⟩
  intro X normX spaceX completeX pos neg good x L t R window central regular
  obtain ⟨l,r,slope,gap,width,_,O,τ,hL,lt,tr,hR,hs,hg,hw,_,op,mem,atX,sm,cert⟩ := window
  have hit : pos (x,t) / |neg (x,t)| = quadraticSurd q := by
    rw [← atX]
    exact (cert x mem).2.1
  have valid : good (x,t) := ((cert x mem).2.2.2.2.1 t ⟨lt.le,tr.le⟩).1
  obtain ⟨negative,cont,smooth⟩ := regular valid
  have lower : neg (x,t) < -c := central_material_speed hp negative hit central
  obtain ⟨radius,w,hr,hW,band⟩ := pullback_material_grade_price pos neg (x,t)
    hc hη hδ grade lower cont smooth
  let graph (z : X) := (z,τ z)
  have graphCont : ContinuousOn graph O := continuousOn_id.prodMk sm.continuousOn
  let V := O ∩ graph ⁻¹' Metric.ball (x,t) radius
  have opened : IsOpen V := graphCont.isOpen_inter_preimage op Metric.isOpen_ball
  have here : x ∈ V := by
    refine ⟨mem,?_⟩
    change (x,τ x) ∈ Metric.ball (x,t) radius
    rw [atX]
    exact Metric.mem_ball_self hr
  refine ⟨l,r,slope,gap,min width w,V,τ,hL,lt,tr,hR,hs,hg,lt_min hw hW,
    mul_pos hc hη,opened,here,atX,sm.mono inter_subset_left,?_⟩
  intro z hz
  obtain ⟨time,eqn,left,right,body,_⟩ := cert z hz.1
  refine ⟨time,eqn,left,right,body,?_⟩
  intro K hK y hy
  have inside : y ∈ Metric.closedBall (z,τ z) (w/(K:ℝ)^2) :=
    Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_right (min_le_right width w) (sq_nonneg _)) hy
  exact band (z,τ z) hz.2 eqn K hK y inside

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Columns" => Matrix ι (Fin 2) ℂ
local notation "Table" => ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ)

/-- Both prices, the target and the reference root are fixed before
extending the physical columns. Every extension has the same divisor
price on its full moving grade balls, including every secondary index. -/
theorem OriginalOpeningReserve.fixed_material_windows
    {P V : ℝ × ℝ → Table} {β : Fin 2 → Fin 2 → ℝ} {good : ℝ × ℝ → Prop} {α : ℝ}
    (reserve : OriginalOpeningReserve P V β good α) :
    ∃ (p L t R price fee : ℝ) (q : ℚ) (root₀ : ℝ → ℂ) (H₀ : ℝ → Matrix ι ι ℂ),
      let U₀ (s : ℝ) := rightChartColumns (physicalRightColumns (P (p,s)) β) (root₀ s)
      let Z₀ (s : ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H₀ s)) (U₀ s)
      let pos₀ (s : ℝ) := spectralPlus (gramCross (Z₀ s)) (gramDet (Z₀ s))
      let neg₀ (s : ℝ) := spectralMinus (gramCross (Z₀ s)) (gramDet (Z₀ s))
      0<p ∧ p<α ∧ 0<L ∧ L<t ∧ t<R ∧ R<α ∧ 0<price ∧ 0<fee ∧
      (∀ s∈Icc L R,good (p,s)) ∧
      (∀ a b : ℕ, price/((a:ℝ)+1)^2 ≤ |((a:ℝ)+1)*pos₀ t+((b:ℝ)+1)*neg₀ t|) ∧
      ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x : X)
        (A B : X × ℝ → Columns) (valid : X × ℝ → Prop),
        (∀ᶠ y in 𝓝 (x,t),valid y) →
        (∀ᶠ y in 𝓝 (x,t),ContDiffAt ℝ ∞ A y ∧ ContDiffAt ℝ ∞ B y) →
        (∀ᶠ s in 𝓝 t,A (x,s)=physicalRightColumns (P (p,s)) β ∧
          B (x,s)=physicalRightColumns (V (p,s)) β) →
        ∃ (root : X × ℝ → ℂ) (H : X × ℝ → Matrix ι ι ℂ),
          let U (y : X × ℝ) := rightChartColumns (A y) (root y)
          let Z (y : X × ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
          let pos (y : X × ℝ) := spectralPlus (gramCross (Z y)) (gramDet (Z y))
          let neg (y : X × ℝ) := spectralMinus (gramCross (Z y)) (gramDet (Z y))
          FixedMaterialTimeWindow pos neg
            (fun y => valid y ∧ OriginalMaterialPhaseAt A B root H y) x L t R q fee ∧
          (∀ᶠ s in 𝓝 t,root (x,s)=root₀ s ∧ twoColumnGram (Z (x,s))=twoColumnGram (Z₀ s) ∧
            pos (x,s)=pos₀ s ∧ neg (x,s)=neg₀ s) ∧
          ∀ a b : ℕ,price/((a:ℝ)+1)^2 ≤ |((a:ℝ)+1)*pos (x,t)+((b:ℝ)+1)*neg (x,t)| := by
  obtain ⟨p,L,t,R,P₀,q,root₀,H₀,hp,pα,hL,lt,tr,Rα,hP,atTime,central,extend⟩ :=
    OriginalOpeningReserve.fixed_material_trace.{u,_} reserve
  obtain ⟨fee,hfee,pay⟩ := material_price_before_extension.{u} q P₀ hP
  refine ⟨p,L,t,R,P₀,fee,q,root₀,H₀,?_⟩
  intro U₀ Z₀ pos₀ neg₀
  refine ⟨hp,pα,hL,lt,tr,Rα,hP,hfee,atTime,central,?_⟩
  intro X normX spaceX completeX x A B valid here smooth same
  obtain ⟨root,H,window,agree,divisor⟩ := extend x A B valid here smooth same
  refine ⟨root,H,?_⟩
  intro U Z pos neg
  refine ⟨pay pos neg (fun y => valid y ∧ OriginalMaterialPhaseAt A B root H y)
    x L t R window ?_ ?_,agree,divisor⟩
  · simpa only [Nat.cast_zero,zero_add,one_pow,div_one,one_mul] using divisor 0 0
  · intro quality
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,negative,_,_,_,sn,sr⟩ := quality.2
    exact ⟨negative,sn.continuousAt,sr⟩

#print axioms scalar_material_grade_price
#print axioms FixedMaterialTimeWindow.to_window
#print axioms material_price_before_extension
#print axioms OriginalOpeningReserve.fixed_material_windows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
