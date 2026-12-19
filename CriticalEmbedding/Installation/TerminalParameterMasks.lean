import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth square-sum masks on the observed parameter ball

Normalize a finite partition on a compact neighborhood of the base.
A first derivative estimate keeps the closed observation ball in the
same neighborhood as the signed rays. Pullback preserves support there
and gives a factorial bound for each weighted derivative, with a common
radius and price for a finite family.
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module Manifold
open scoped Classical BigOperators ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open CriticalEmbedding.Installation CriticalEmbedding.SignedPencils.P04

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

theorem native_weighted_pullback_on_open_parameters
    {Par : Type*} [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    (J : ℕ) (f : Par → ℝ) (U : Set Par) (openU : IsOpen U) (fReg : ContDiffOn ℝ ∞ f U)
    (rawY : Model → Par) (V obs : Set Model) (openV : IsOpen V) (subObs : obs ⊆ V)
    (reg : ContDiffOn ℝ ∞ rawY V) (into : MapsTo rawY obs U) (P : ℝ) (hP : 0 ≤ P)
    (outerPrice : ∀ i ≤ J, ∀ y ∈ obs, ‖iteratedFDeriv ℝ i f (rawY y)‖ ≤ P)
    (β bw : {r : ℝ // 0 < r}) (Kinner : ℝ) (hbw : (bw:ℝ) ≤ β)
    (rawPaid : ∀ i : ℕ, 1 ≤ i → i ≤ J → ∀ y ∈ obs,
      (β:ℝ)^i * ‖iteratedFDeriv ℝ i rawY y‖ ≤ Kinner) :
    (∀ k ≤ J, ∀ y ∈ obs, (bw:ℝ)^k * ‖iteratedFDeriv ℝ k (f ∘ rawY) y‖ ≤
      (k.factorial:ℝ) * P * (max 1 Kinner)^k) ∧
    WeightedJetBound J bw obs (f ∘ rawY) ((J.factorial:ℝ)*P*(max 1 Kinner)^J) := by
  let W := V ∩ rawY ⁻¹' U
  have openW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have cv := reg.continuousOn.continuousAt (openV.mem_nhds hy.1)
    exact inter_mem (openV.mem_nhds hy.1) (cv (openU.mem_nhds hy.2))
  have subW : obs ⊆ W := fun _ hy => ⟨subObs hy,into hy⟩
  let H := max (1:ℝ) Kinner
  have oneH : 1 ≤ H := le_max_left _ _
  have nnH : 0 ≤ H := zero_le_one.trans oneH
  have sharp (k : ℕ) (hk : k ≤ J) (y : Model) (hy : y ∈ obs) :
      (bw:ℝ)^k * ‖iteratedFDeriv ℝ k (f ∘ rawY) y‖ ≤ (k.factorial:ℝ)*P*H^k := by
    have outerAt (i : ℕ) (hi : i ≤ k) :
        ‖iteratedFDerivWithin ℝ i f U (rawY y)‖ ≤ P := by
      rw [iteratedFDerivWithin_of_isOpen i openU (into hy)]
      exact outerPrice i (hi.trans hk) y hy
    have innerAt (i : ℕ) (one : 1 ≤ i) (hi : i ≤ k) :
        ‖iteratedFDerivWithin ℝ i rawY W y‖ ≤ (H/(β:ℝ))^i := by
      rw [iteratedFDerivWithin_of_isOpen i openW (subW hy),div_pow]
      apply (le_div_iff₀ (pow_pos β.property i)).mpr
      calc
        _ = (β:ℝ)^i * ‖iteratedFDeriv ℝ i rawY y‖ := mul_comm _ _
        _ ≤ Kinner := rawPaid i one (hi.trans hk) y hy
        _ ≤ H := le_max_right _ _
        _ = H^1 := (pow_one H).symm
        _ ≤ H^i := pow_le_pow_right₀ oneH one
    have der := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (N:=∞) (n:=k) (s:=W) (t:=U)
      (x:=y) (g:=f) (f:=rawY) (C:=P) (D:=H/(β:ℝ))
      fReg (reg.mono (fun _ h => h.1)) (by simp) openU.uniqueDiffOn openW.uniqueDiffOn
      (fun _ h => h.2) (subW hy) outerAt innerAt
    rw [iteratedFDerivWithin_of_isOpen k openW (subW hy)] at der
    calc
      _ ≤ (β:ℝ)^k * ((k.factorial:ℝ)*P*(H/(β:ℝ))^k) :=
        mul_le_mul (pow_le_pow_left₀ bw.property.le hbw k) der (norm_nonneg _)
          (pow_nonneg β.property.le _)
      _ = (k.factorial:ℝ)*P*H^k := by
        rw [div_pow]
        field_simp [β.property.ne'] <;> ring
  refine ⟨sharp, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) (pow_nonneg nnH _), ?_⟩
  intro k hk y hy
  have hfact : (k.factorial:ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hk
  exact (sharp k hk y hy).trans (mul_le_mul (mul_le_mul_of_nonneg_right hfact hP)
    (pow_le_pow_right₀ oneH hk) (pow_nonneg nnH _) (mul_nonneg (Nat.cast_nonneg _) hP))

#print axioms native_weighted_pullback_on_open_parameters

section ParameterPartitionPrices

variable {Tag Par : Type*} [Fintype Tag] [NormedAddCommGroup Par] [NormedSpace ℝ Par]
  {bases : Set Par}

abbrev native_parameter_partition_prices
    (part : SmoothPartitionOfUnity Tag 𝓘(ℝ,Par) Par bases) : Prop :=
  ∀ J : ℕ, ∃ P : ℝ, 0 ≤ P ∧
    (∀ a : Tag, ∀ k ≤ J, ∀ w ∈ Metric.cthickening (1:ℝ) bases,
      ‖iteratedFDeriv ℝ k (fun z : Par => part a z) w‖ ≤ P) ∧
    ∀ (a : Tag) (rawY : Model → Par) (V obs : Set Model), IsOpen V → obs ⊆ V →
      ContDiffOn ℝ ∞ rawY V → MapsTo rawY obs (Metric.cthickening (1:ℝ) bases) →
      ∀ (β bw : {r : ℝ // 0 < r}) (Kinner : ℝ), (bw:ℝ) ≤ β →
        (∀ i : ℕ, 1 ≤ i → i ≤ J → ∀ y ∈ obs,
          (β:ℝ)^i * ‖iteratedFDeriv ℝ i rawY y‖ ≤ Kinner) →
        (∀ k ≤ J, ∀ y ∈ obs, (bw:ℝ)^k *
          ‖iteratedFDeriv ℝ k ((fun z : Par => part a z) ∘ rawY) y‖ ≤
          (k.factorial:ℝ) * P * (max 1 Kinner)^k) ∧
        WeightedJetBound J bw obs ((fun z : Par => part a z) ∘ rawY)
          ((J.factorial:ℝ) * P * (max 1 Kinner)^J)

theorem native_parameter_partition_prices_of_compact [FiniteDimensional ℝ Par]
    (part : SmoothPartitionOfUnity Tag 𝓘(ℝ,Par) Par bases) (compact : IsCompact bases) :
    native_parameter_partition_prices (n:=n) part := by
  classical
  intro J
  let f := fun (a : Tag) (w : Par) => part a w
  have smooth (a : Tag) : ContDiff ℝ ∞ (f a) := (part a).contMDiff.contDiff
  obtain ⟨P,hP,price⟩ := CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
    (fun _ : Tag => Metric.cthickening (1:ℝ) bases) (fun _ => compact.cthickening)
    f (fun a _ _ => (smooth a).contDiffAt) 0 J
  have priceAt (a : Tag) (i : ℕ) (hi : i ≤ J) (w : Par)
      (hw : w ∈ Metric.cthickening (1:ℝ) bases) : ‖iteratedFDeriv ℝ i (f a) w‖ ≤ P := by
    simpa only [Nat.add_zero] using price a i hi w hw
  refine ⟨P,hP,priceAt,?_⟩
  intro a rawY V obs openV subObs reg into β bw Kinner hbw rawPaid
  exact native_weighted_pullback_on_open_parameters J (f a) univ isOpen_univ
    (smooth a).contDiffOn rawY V obs openV subObs reg (fun _ _ => Set.mem_univ _)
    P hP (fun i hi y hy => priceAt a i hi _ (into hy)) β bw Kinner hbw rawPaid

#print axioms native_parameter_partition_prices
#print axioms native_parameter_partition_prices_of_compact

end ParameterPartitionPrices

theorem native_parameter_partition_collar_maps
    {Par : Type*} [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    (bases pad : Set Par) (compact : IsCompact bases) (inside : bases ⊆ interior pad) :
    ∃ η > (0:ℝ), Metric.cthickening η bases ⊆ interior pad ∧
      ∀ (rawY : Model → Par) (V : Set Model) (x : Model) (β bw : {r : ℝ // 0 < r})
        (Kraw : ℝ), IsOpen V → ContDiffOn ℝ ∞ rawY V → rawY x ∈ bases →
        Metric.closedBall x (bw:ℝ) ⊆ V →
        (∀ y ∈ Metric.ball x (bw:ℝ), (β:ℝ) * ‖fderiv ℝ rawY y‖ ≤ Kraw) →
        (1+Kraw)*((bw:ℝ)/(β:ℝ)) ≤ min 1 η →
        MapsTo rawY (Metric.closedBall x (bw:ℝ)) (interior pad) ∧
        MapsTo rawY (Metric.closedBall x (bw:ℝ)) (Metric.cthickening (1:ℝ) bases) := by
  obtain ⟨η,hη,buffered⟩ := compact.exists_cthickening_subset_open isOpen_interior inside
  refine ⟨η,hη,buffered,?_⟩
  intro rawY V x β bw Kraw openV reg hx contained rawSlope widthPaid
  have xBall : x ∈ Metric.ball x (bw:ℝ) := Metric.mem_ball_self bw.property
  have hK : 0 ≤ Kraw := (mul_nonneg β.property.le (norm_nonneg _)).trans (rawSlope x xBall)
  have diffOn (y : Model) (hy : y ∈ Metric.ball x (bw:ℝ)) : DifferentiableAt ℝ rawY y :=
    (reg.contDiffAt (openV.mem_nhds (contained (Metric.ball_subset_closedBall hy)))).differentiableAt (by simp)
  have slopeAt (y : Model) (hy : y ∈ Metric.ball x (bw:ℝ)) :
      ‖fderiv ℝ rawY y‖ ≤ Kraw/(β:ℝ) := by
    apply (le_div_iff₀ β.property).mpr
    simpa only [mul_comm (β:ℝ)] using rawSlope y hy
  have onBall : MapsTo rawY (Metric.ball x (bw:ℝ)) (Metric.closedBall (rawY x) (min 1 η)) := by
    intro y hy
    have span : ‖y-x‖ ≤ (bw:ℝ) := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using Metric.ball_subset_closedBall hy
    change Dist.dist (rawY y) (rawY x) ≤ min 1 η
    rw [dist_eq_norm]
    calc
      _ ≤ (Kraw/(β:ℝ))*‖y-x‖ :=
        (convex_ball x (bw:ℝ)).norm_image_sub_le_of_norm_fderiv_le diffOn slopeAt xBall hy
      _ ≤ (Kraw/(β:ℝ))*(bw:ℝ) := mul_le_mul_of_nonneg_left span (div_nonneg hK β.property.le)
      _ = Kraw*((bw:ℝ)/(β:ℝ)) := by ring
      _ ≤ (1+Kraw)*((bw:ℝ)/(β:ℝ)) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (div_nonneg bw.property.le β.property.le)
      _ ≤ min 1 η := widthPaid
  have closedHit := onBall.closure_of_continuousOn (by
    rw [closure_ball x bw.property.ne']
    exact reg.continuousOn.mono contained)
  rw [closure_ball x bw.property.ne', Metric.isClosed_closedBall.closure_eq] at closedHit
  have moved (y : Model) (hy : y ∈ Metric.closedBall x (bw:ℝ)) :
      Dist.dist (rawY y) (rawY x) ≤ min 1 η := closedHit hy
  have into (s₀ : ℝ) (hs : min 1 η ≤ s₀) :
      MapsTo rawY (Metric.closedBall x (bw:ℝ)) (Metric.cthickening s₀ bases) :=
    fun y hy => Metric.mem_cthickening_of_dist_le (rawY y) (rawY x) s₀ bases hx ((moved y hy).trans hs)
  exact ⟨fun _ hy => buffered (into η (min_le_right _ _) hy), into 1 (min_le_left _ _)⟩

#print axioms native_parameter_partition_collar_maps

theorem native_parameter_partition_root_collar
    {X Idx : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype Idx]
    (bases : Set X) (compact : IsCompact bases)
    (part : SmoothPartitionOfUnity Idx 𝓘(ℝ,X) X bases) (region : Idx → Set X)
    (sub : part.IsSubordinate region) :
    let den := fun w:X => ∑ i:Idx,(part i w)^2
    let amp := fun i (w:X) => part i w / Real.sqrt (den w)
    ∃ pad : Set X,IsCompact pad ∧ bases⊆interior pad ∧
      (∀ w∈pad,0<den w ∧ (∑ i:Idx,(amp i w)^2)=1) ∧
      (∀ i w,w∈pad → ContDiffAt ℝ ∞ (amp i) w) ∧
      (∀ i,tsupport (amp i)⊆region i) ∧
      ∀ J:ℕ,∃ fee:ℝ,0≤fee ∧ ∀ i (k:ℕ),k≤J → ∀ w∈pad,‖iteratedFDeriv ℝ k (amp i) w‖≤fee := by
  classical
  intro den amp
  have partReg (i:Idx) : ContDiff ℝ ∞ (fun w:X=>part i w) := (part i).contMDiff.contDiff
  have denReg : ContDiff ℝ ∞ den := ContDiff.sum (s:=Finset.univ) (fun i _=>(partReg i).pow 2)
  let pos := {w:X | 0<den w}
  have openPos : IsOpen pos := isOpen_lt continuous_const denReg.continuous
  have posAt : bases⊆pos := by
    intro w hw
    obtain ⟨i,hi⟩ := part.exists_pos_of_mem hw
    exact (sq_pos_of_pos hi).trans_le (Finset.single_le_sum
      (s:=Finset.univ) (f:=fun j:Idx=>(part j w)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i))
  obtain ⟨pad,hpad,baseIn,padIn⟩ := exists_compact_between compact openPos posAt
  have reg (i:Idx) (w:X) (hw:w∈pad) : ContDiffAt ℝ ∞ (amp i) w := by
    have hd : 0<den w := padIn hw
    exact (partReg i).contDiffAt.div
      ((Real.contDiffAt_sqrt hd.ne').comp w denReg.contDiffAt) (Real.sqrt_pos.mpr hd).ne'
  refine ⟨pad,hpad,baseIn,?_,reg,?_,?_⟩
  · intro w hw
    have hd : 0<den w := padIn hw
    refine ⟨hd,?_⟩
    calc
      (∑ i:Idx,(amp i w)^2) = (∑ i:Idx,(part i w)^2) / den w := by
        simp only [amp,div_pow,Real.sq_sqrt hd.le,Finset.sum_div]
      _ = den w / den w := rfl
      _ = 1 := div_self hd.ne'
  · intro i
    refine (show tsupport (amp i)⊆tsupport (fun w:X=>part i w) from ?_).trans (sub i)
    apply closure_mono
    intro w hw hzero
    exact hw (by change part i w / Real.sqrt (den w) = 0; rw [show part i w=0 from hzero,zero_div])
  · intro J
    simpa only [Nat.add_zero] using CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
      (fun _:Idx=>pad) (fun _=>hpad) amp reg 0 J

#print axioms native_parameter_partition_root_collar

theorem native_same_parameter_masks_on_raw_ball
    {Par Site : Type*} [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    [FiniteDimensional ℝ Par] [Fintype Site]
    (bases rayPad : Set Par) (compactBases : IsCompact bases)
    (insideRay : bases ⊆ interior rayPad)
    (part : SmoothPartitionOfUnity Site 𝓘(ℝ,Par) Par bases)
    (region : Site → Set Par) (sub : part.IsSubordinate region) (J : ℕ) :
    let den := fun w : Par => ∑ s : Site,(part s w)^2
    let amp := fun (s : Site) (w : Par) => part s w / Real.sqrt (den w)
    let rootPad := (native_parameter_partition_root_collar bases compactBases part region sub).choose
    ∃ η > (0:ℝ), ∃ P ≥ (0:ℝ),
      Metric.cthickening η bases ⊆ interior (rootPad ∩ rayPad) ∧
      ∀ (rawY : Model → Par) (V Kbuf : Set Model) (x : Model)
        (β bw : {r : ℝ // 0<r}) (Kinner : ℝ),
        IsOpen V → Kbuf ⊆ V → ContDiffOn ℝ ∞ rawY V → rawY x ∈ bases →
        Metric.closedBall x (bw:ℝ) ⊆ Kbuf → (bw:ℝ) ≤ β →
        (∀ k, 1≤k → k≤J+1 → ∀ y∈Kbuf,
          (β:ℝ)^k*‖iteratedFDeriv ℝ k rawY y‖ ≤ Kinner) →
        (1+Kinner)*((bw:ℝ)/(β:ℝ)) ≤ min 1 η →
        let obs := Metric.closedBall x (bw:ℝ)
        MapsTo rawY obs (interior (rootPad ∩ rayPad)) ∧
        MapsTo rawY obs (Metric.cthickening 1 bases) ∧
        (∀ y∈obs, (∑ s : Site, (amp s (rawY y))^2)=1) ∧
        ∀ s : Site,
          WeightedJetBound J bw obs (amp s ∘ rawY)
            ((J.factorial:ℝ)*P*(max 1 Kinner)^J) ∧
          ∀ y∈obs, y∈tsupport (amp s ∘ rawY) → rawY y∈tsupport (part s) := by
  classical
  intro den amp rootPad
  have cert := (native_parameter_partition_root_collar bases compactBases part region sub).choose_spec
  obtain ⟨_,insideRoot,unitAt,regAt,_,buy⟩ := cert
  have insideJoint : bases ⊆ interior (rootPad ∩ rayPad) := by
    rw [interior_inter]
    exact fun y hy => ⟨insideRoot hy,insideRay hy⟩
  obtain ⟨η,hη,collar,scanAt⟩ :=
    native_parameter_partition_collar_maps (n:=n) bases (rootPad ∩ rayPad) compactBases insideJoint
  obtain ⟨P,hP,price⟩ := buy J
  refine ⟨η,hη,P,hP,collar,?_⟩
  intro rawY V Kbuf x β bw Kinner openV bufInV reg inBases ballInBuf bwLe rawPaid ratio obs
  have ballInV := ballInBuf.trans bufInV
  have first (y : Model) (hy : y∈Metric.ball x (bw:ℝ)) : (β:ℝ)*‖fderiv ℝ rawY y‖ ≤ Kinner := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using
      rawPaid 1 le_rfl (by omega) y (ballInBuf (Metric.ball_subset_closedBall hy))
  obtain ⟨scan,thick⟩ := scanAt rawY V x β bw Kinner openV reg inBases ballInV first ratio
  have scanRoot : MapsTo rawY obs (interior rootPad) :=
    fun y hy => interior_mono (inter_subset_left ..) (scan hy)
  refine ⟨scan,thick,fun y hy => (unitAt _ (interior_subset (scanRoot hy))).2,?_⟩
  intro s
  have regOuter : ContDiffOn ℝ ∞ (amp s) (interior rootPad) :=
    fun y hy => (regAt s y (interior_subset hy)).contDiffWithinAt
  have whole := native_weighted_pullback_on_open_parameters J (amp s) (interior rootPad) isOpen_interior
    regOuter rawY V obs openV ballInV reg scanRoot P hP
    (fun k hk y hy => price s k hk _ (interior_subset (scanRoot hy))) β bw Kinner bwLe
    (fun k hk hJ y hy => rawPaid k hk (by omega) y (ballInBuf hy))
  refine ⟨whole.2,?_⟩
  intro y hy active
  have subPart : tsupport (amp s) ⊆ tsupport (part s) := by
    apply closure_mono
    intro z hz eq
    apply hz
    change part s z / Real.sqrt (den z)=0
    rw [show part s z=0 from eq,zero_div]
  apply subPart
  by_contra off
  have baseCont := reg.continuousOn.continuousAt (openV.mem_nhds (ballInV hy))
  have locallyZero := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto baseCont
  exact (notMem_tsupport_iff_eventuallyEq.mpr locallyZero) active

#print axioms native_same_parameter_masks_on_raw_ball

theorem native_common_parameter_mask_prices
    {Tile Par : Type*} [Fintype Tile] [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    [FiniteDimensional ℝ Par] {Site : Tile → Type*} [∀ a,Fintype (Site a)]
    (bases rayPad : Tile → Set Par) (compact : ∀ a,IsCompact (bases a))
    (inside : ∀ a,bases a ⊆ interior (rayPad a))
    (part : ∀ a,SmoothPartitionOfUnity (Site a) 𝓘(ℝ,Par) Par (bases a))
    (region : ∀ a,Site a → Set Par) (sub : ∀ a,(part a).IsSubordinate (region a)) (J : ℕ) :
    let each := fun a => native_same_parameter_masks_on_raw_ball (n:=n) (bases a) (rayPad a)
      (compact a) (inside a) (part a) (region a) (sub a) J
    ∃ η > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ a:Tile,
      η≤(each a).choose ∧ (each a).choose_spec.2.choose≤P := by
  classical
  intro each
  let ηAt := fun a : Tile => (each a).choose
  let priceAt := fun a : Tile => (each a).choose_spec.2.choose
  have ηPos (a : Tile) : 0<ηAt a := (each a).choose_spec.1
  have priceNN (a : Tile) : 0≤priceAt a := (each a).choose_spec.2.choose_spec.1
  obtain ⟨η,hη,below⟩ := positive_floor_on_finset ηAt ηPos Finset.univ
  refine ⟨η,hη,∑ a : Tile,priceAt a,Finset.sum_nonneg (fun a _ => priceNN a),?_⟩
  intro a
  exact ⟨below a (Finset.mem_univ a),
    Finset.single_le_sum (fun b _ => priceNN b) (Finset.mem_univ a)⟩

#print axioms native_common_parameter_mask_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
