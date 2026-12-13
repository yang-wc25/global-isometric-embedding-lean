import CriticalEmbedding.Feedback.SecondarySpectrum

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

private def fourthConcat {a b : ℕ} {«D» : Type*} (u : Fin a → «D») (v : Fin b → «D»)
    (i : Fin (Fintype.card (Fin a ⊕ Fin b))) : «D» :=
  Sum.elim u v ((Fintype.equivFin (Fin a ⊕ Fin b)).symm i)

private theorem fourthConcat_sum {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    ∑ i, fourthConcat u v i = (∑ i, u i) + ∑ i, v i := by
  exact ((Fintype.equivFin (Fin a ⊕ Fin b)).symm.sum_comp (Sum.elim u v)).trans
    (Fintype.sum_sum_type (Sum.elim u v))

private theorem fourthConcat_cases {a b : ℕ}
    {P : Fin (Fintype.card (Fin a ⊕ Fin b)) → Prop}
    (left : ∀ i : Fin a, P (Fintype.equivFin (Fin a ⊕ Fin b) (.inl i)))
    (right : ∀ i : Fin b, P (Fintype.equivFin (Fin a ⊕ Fin b) (.inr i))) : ∀ i, P i := by
  intro i
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Fin a ⊕ Fin b)).surjective i
  cases j with
  | inl k => exact left k
  | inr k => exact right k

private theorem fourthConcat_principal {a b : ℕ} {«D» : Type*}
    (u p : Fin a → «D» → ℂ) (v q : Fin b → «D» → ℂ) (x : «D») :
    (∑ i, (fourthConcat u v i x * fourthConcat p q i x).re) =
      (∑ i, (u i x * p i x).re) + ∑ i, (v i x * q i x).re := by
  let f := fun i : Fin a ⊕ Fin b ↦ (Sum.elim u v i x * Sum.elim p q i x).re
  exact ((Fintype.equivFin (Fin a ⊕ Fin b)).symm.sum_comp f).trans (Fintype.sum_sum_type f)

variable {κ M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Tensor" => TensorSection (I:=IM) (M:=M)

private theorem fourth_zero_mean_strain (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) :
    linearStrain (I:=IM) σ F (0 : M → Y) = 0 := by
  funext x
  ext u v
  change σ⁻¹ * metricCrossTerm (I:=IM) F (fun _ : M ↦ (0 : Y)) x u v = 0
  rw [←deriv_actual_metric_path F _ smooth contMDiff_const]
  simp

private theorem fourth_add_error {k : ℕ} {z : X} {δ c₁ c₂ : ℝ}
    {f g t : X → ℝ} {U V : Set X} (nn : 0 ≤ δ)
    (hU : IsOpen U) (zu : z ∈ U) (hV : IsOpen V) (zv : z ∈ V)
    (first : ContDiffWithinAt ℝ k f U z) (second : ContDiffWithinAt ℝ k g V z)
    (fa : δ^k * ‖iteratedFDerivWithin ℝ k f U z‖ ≤ c₁)
    (gb : δ^k * ‖iteratedFDerivWithin ℝ k g V z‖ ≤ c₂)
    (same : t = f+g) :
    ContDiffWithinAt ℝ k t (U ∩ V) z ∧
      δ^k * ‖iteratedFDerivWithin ℝ k t (U ∩ V) z‖ ≤ c₁+c₂ := by
  subst t
  have f' := first.mono (show U ∩ V ⊆ U from inter_subset_left)
  have g' := second.mono (show U ∩ V ⊆ V from inter_subset_right)
  have op := hU.inter hV
  have hit : z ∈ U ∩ V := ⟨zu,zv⟩
  refine ⟨f'.add g',?_⟩
  rw [iteratedFDerivWithin_add_apply f' g' op.uniqueDiffOn hit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg nn _)).trans ?_
  rw [mul_add]
  have a : QuarticComponentJet f z k δ c₁ := ⟨U,hU,zu,first,fa⟩
  have b : QuarticComponentJet g z k δ c₂ := ⟨V,hV,zv,second,gb⟩
  exact add_le_add (a.restrict_bound op hit) (b.restrict_bound op hit)

private theorem fourth_transport_bound {k : ℕ} {z : X} {δ c : ℝ}
    {f : X → ℝ} {U V : Set X} (hU : IsOpen U) (zu : z ∈ U) (hV : IsOpen V) (zv : z ∈ V)
    (bound : δ^k * ‖iteratedFDerivWithin ℝ k f U z‖ ≤ c) :
    δ^k * ‖iteratedFDerivWithin ℝ k f V z‖ ≤ c := by
  rwa [iteratedFDerivWithin_of_isOpen k hV zv,←iteratedFDerivWithin_of_isOpen k hU zu]

private theorem fourth_motion_charge {t p q u v k l r : ℝ}
    (nn : 0 ≤ t) (nq : 0 ≤ q) (first : t*(p+u) ≤ k*r) (second : t*(q+v) ≤ l*r) :
    t*(p+(u+v)) ≤ (k+l)*r := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add first second)
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [nq]) nn

section FourthAppend
variable {V W : MixedPhysicalWeight κ n M} {F : M → E (criticalDim n)}
    {e : OpenPartialHomeomorph M (E n)} {z : E n} {σ δ : ℝ}
    {H G : TensorSection (I:=𝓘(ℝ,E n)) (M:=M)}

/-- Concatenate the original carriers and transports on the intersection
of the two actual windows. The zero mean of the second list removes its
entire strain from the principal remainder. -/
theorem QuarticWeightSlot.appendModes {a b : X} {k : ℕ} {u v : ℝ}
    (P : QuarticWeightSlot V.weight H F σ δ e a b z k u)
    (Q : QuarticWeightSlot W.weight G F σ δ e a b z k v)
    (smooth : ContMDiff IM IY ∞ F) (zero : W.weight.mean = 0) (nn : 0 ≤ δ) :
    Nonempty (QuarticWeightSlot (V.appendModes W).weight (H+G) F σ δ e a b z k (u+v)) := by
  let carrier := fourthConcat P.carrier Q.carrier
  let principal := fourthConcat P.principal Q.principal
  let transport := fourthConcat P.transport Q.transport
  let U := P.window ∩ Q.window
  have opened : IsOpen U := P.isOpen.inter Q.isOpen
  have hit : z ∈ U := ⟨P.mem,Q.mem⟩
  let t := fun y ↦ quarticPacketComponent e a b (H+G) y -
    quarticPacketComponent e a b (linearStrain (I:=IM) σ F V.weight.mean) y -
    ∑ j, (carrier j y * principal j y).re
  have mean := fourth_add_error (t:=t) nn P.isOpen P.mem Q.isOpen Q.mem
    P.meanRegular Q.meanRegular P.meanBound Q.meanBound (by
      funext y
      dsimp only [t,carrier,principal,Pi.add_apply]
      rw [fourthConcat_principal,zero,fourth_zero_mean_strain F smooth σ]
      have add : quarticPacketComponent e a b (H+G) y =
          quarticPacketComponent e a b H y + quarticPacketComponent e a b G y := rfl
      rw [add,show quarticPacketComponent e a b (0:Tensor) y = 0 from rfl]
      ring)
  refine ⟨⟨U,opened,hit,carrier,principal,transport,?_,?_,P.meanFee+Q.meanFee,
    fourthConcat P.transportFee Q.transportFee,mean.1,?_,mean.2,?_,?_⟩⟩
  · apply fourthConcat_cases (a:=V.weight.count) (b:=W.weight.count)
    · intro i y hy
      simpa only [carrier,fourthConcat,Equiv.symm_apply_apply,Sum.elim_inl] using P.nonzero i y hy.1
    · intro i y hy
      simpa only [carrier,fourthConcat,Equiv.symm_apply_apply,Sum.elim_inr] using Q.nonzero i y hy.2
  · intro y hy
    apply fourthConcat_cases (a:=V.weight.count) (b:=W.weight.count)
    · intro i
      simpa only [carrier,principal,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inl] using P.demodulated y hy.1 i
    · intro i
      simpa only [carrier,principal,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inr] using Q.demodulated y hy.2 i
  · apply fourthConcat_cases (a:=V.weight.count) (b:=W.weight.count)
    · intro i
      simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inl] using
        (P.transportRegular i).mono (show U ⊆ P.window from inter_subset_left)
    · intro i
      simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inr] using
        (Q.transportRegular i).mono (show U ⊆ Q.window from inter_subset_right)
  · apply fourthConcat_cases (a:=V.weight.count) (b:=W.weight.count)
    · intro i
      simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inl] using
        fourth_transport_bound P.isOpen P.mem opened hit (P.transportBound i)
    · intro i
      simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inr] using
        fourth_transport_bound Q.isOpen Q.mem opened hit (Q.transportBound i)
  · rw [fourthConcat_sum,add_add_add_comm,add_mul]
    exact add_le_add P.total Q.total

/-- Add the two independent charges, keeping the first mean exactly.
No source-use condition on the additional frequency labels is imposed
by this numerical assembly step. -/
theorem QuarticWeightPrices.appendModes {m : ℕ} {i : Fin 4} {t h k l k' l' : ℝ}
    (P : QuarticWeightPrices i H V.weight F e z m t σ h δ k l)
    (Q : QuarticWeightPrices i G W.weight F e z m t σ h δ k' l')
    (smooth : ContMDiff IM IY ∞ F) (zero : W.weight.mean = 0) (nn : 0 ≤ δ) :
    Nonempty (QuarticWeightPrices i (H+G) (V.appendModes W).weight F e z m t σ h δ (k+k') (l+l')) := by
  refine ⟨⟨P.meanPrice,fourthConcat P.packetPrice Q.packetPrice,
    (fun j ↦ P.errorPrice j+Q.errorPrice j),P.mean,?_,?_,?_,?_⟩⟩
  · apply fourthConcat_cases (a:=V.weight.count) (b:=W.weight.count)
    · intro j
      simpa only [fourthConcat,MixedPhysicalWeight.appendModes,Equiv.symm_apply_apply,
        Sum.elim_inl] using P.packet j
    · intro j
      simpa only [fourthConcat,MixedPhysicalWeight.appendModes,Equiv.symm_apply_apply,
        Sum.elim_inr] using Q.packet j
  · rw [fourthConcat_sum]
    exact fourth_motion_charge (pow_nonneg (abs_nonneg _) _) ((norm_nonneg _).trans Q.mean.1)
      P.degree Q.degree
  · intro j hj
    rw [mul_add,add_mul]
    exact add_le_add (P.error j hj) (Q.error j hj)
  · intro j hj a b
    obtain ⟨left⟩ := P.slot j hj a b
    obtain ⟨right⟩ := Q.slot j hj a b
    exact QuarticWeightSlot.appendModes (V:=V) (W:=W) left right smooth zero nn

#print axioms QuarticWeightSlot.appendModes
#print axioms QuarticWeightPrices.appendModes
end FourthAppend
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

private theorem fourth_weight_width {x y fee : ℝ} (hx : 0 ≤ x) (xy : x ≤ y)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (buy : y^k*a ≤ fee) : x^k*a ≤ fee :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx xy k) ha).trans buy

private theorem fourth_weight_degree {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) (k : ℕ) :
    y^(-3*(k:ℝ)/2) ≤ x^(-3*(k:ℝ)/2) := by
  rw [neg_mul,neg_div,Real.rpow_neg hx.le,Real.rpow_neg (hx.le.trans xy)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le xy (by positivity))

private theorem fourth_homogeneous_degree {h δ K t : ℝ} (hp : 0 < h)
    (positive : 0 < δ) (small : δ ≤ 1) (kn : 0 ≤ K)
    (price : |Real.sqrt h| * t ≤ K*h^(1/2-1/40:ℝ)) :
    |Real.sqrt h|^2*t ≤ K*(h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by
  have fee : 1 ≤ δ^(-3/2:ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge positive small
      (show (-3/2:ℝ) ≤ 0 by norm_num)
  calc
    _ = |Real.sqrt h| * (|Real.sqrt h| * t) := by ring
    _ ≤ |Real.sqrt h| * (K*h^(1/2-1/40:ℝ)) := mul_le_mul_of_nonneg_left price (abs_nonneg _)
    _ = K*h^(1-1/40:ℝ) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,mul_left_comm,
        ←Real.rpow_add hp,show (1/2:ℝ)+(1/2-1/40) = 1-1/40 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Real.rpow_nonneg hp.le _) fee) kn

variable {κ M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Tensor" => TensorSection (I:=IM) (M:=M)

/-- Keep every actual carrier, changing only the price of the derivative
width. This can be done separately for each of the old paid stages. -/
def QuarticWeightPrices.atNarrowerWidth {i : Fin 4} {H : Tensor} {W : QuarticWeight n M}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {t σ h x y K L : ℝ} (P : QuarticWeightPrices i H W F e z m t σ h y K L)
    (hp : 0 < h) (xp : 0 < x) (xy : x ≤ y) (kn : 0 ≤ K) :
    QuarticWeightPrices i H W F e z m t σ h x K L := by
  have narrow {f : M → Y} {B : ℝ} (old : NativePacketBound e z (m+2) y f B) :
      NativePacketBound e z (m+2) x f B :=
    ⟨old.1,fun k hk ↦ fourth_weight_width xp.le xy k (norm_nonneg _) (old.2 k hk)⟩
  refine ⟨P.meanPrice,P.packetPrice,P.errorPrice,narrow P.mean,fun i ↦ narrow (P.packet i),
    P.degree.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (fourth_weight_degree xp xy i.val) (Real.rpow_nonneg hp.le _)) kn),P.error,?_⟩
  intro k hk a b
  obtain ⟨q⟩ := P.slot k hk a b
  exact ⟨⟨q.window,q.isOpen,q.mem,q.carrier,q.principal,q.transport,q.nonzero,q.demodulated,
    q.meanFee,q.transportFee,q.meanRegular,q.transportRegular,
    fourth_weight_width xp.le xy k (norm_nonneg _) q.meanBound,
    fun j ↦ fourth_weight_width xp.le xy k (norm_nonneg _) (q.transportBound j),q.total⟩⟩

/-- A homogeneous primary may be used unchanged one power of the
displacement later, including the old total error price. -/
def QuarticWeightPrices.primaryToSecond {W : QuarticWeight n M}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {σ h δ K L : ℝ} (P : QuarticWeightPrices 0 0 W F e z m (Real.sqrt h) σ h δ K L)
    (hp : 0 < h) (small : h ≤ 1) (xp : 0 < δ) (one : δ ≤ 1) (kn : 0 ≤ K) (ln : 0 ≤ L) :
    QuarticWeightPrices 1 0 W F e z m (Real.sqrt h) σ h δ K L := by
  refine ⟨P.meanPrice,P.packetPrice,P.errorPrice,P.mean,P.packet,?_,?_,P.slot⟩
  · have bound : |Real.sqrt h| * (P.meanPrice+∑ i, P.packetPrice i) ≤ K*h^(1/2-1/40:ℝ) := by
      have raw := P.degree
      norm_num at raw ⊢
      exact raw
    have move := fourth_homogeneous_degree hp xp one kn bound
    norm_num at move ⊢
    exact move
  · intro k hk
    have ht : |Real.sqrt h| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt small
    change |Real.sqrt h|^2*P.errorPrice k ≤ _
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (P.error k hk) (abs_nonneg _)).trans
      (mul_le_of_le_one_left (mul_nonneg ln (Real.rpow_nonneg hp.le _)) ht)

private theorem fourth_weight_smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
  W.meanSmooth.add (contMDiff_finsetSum' (t:=Finset.univ) (f:=W.realField)
    (fun j _ ↦ W.realSmooth j))

private theorem fourth_actual_cross (F G : M → Y) (x : M) (u v : TangentSpace IM x) :
    metricCrossTerm (I:=IM) F G x u v =
      inner ℝ (actualVelocity (I:=IM) F x u) (actualVelocity (I:=IM) G x v) +
      inner ℝ (actualVelocity (I:=IM) G x u) (actualVelocity (I:=IM) F x v) := rfl

theorem fourth_third_forcing (U V W : Weight) (zero : W.weight.mean = 0) :
    quarticThirdForcing U.weight (V.appendModes W).weight =
      quarticThirdForcing U.weight V.weight + quarticThirdForcing U.weight W.weight := by
  unfold quarticThirdForcing
  rw [V.appendModes_field W zero]
  funext x
  ext v w
  simp only [Pi.add_apply,Pi.neg_apply,LinearMap.add_apply,LinearMap.neg_apply,fourth_actual_cross]
  have add : actualVelocity (I:=IM) (V.weight.field+W.weight.field) x =
      actualVelocity (I:=IM) V.weight.field x + actualVelocity (I:=IM) W.weight.field x :=
    ambientDerivative_add _ _ (fourth_weight_smooth V.weight) (fourth_weight_smooth W.weight) x
  rw [add]
  simp only [ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
  ring

#print axioms QuarticWeightPrices.atNarrowerWidth
#print axioms QuarticWeightPrices.primaryToSecond
#print axioms fourth_third_forcing
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- The original two paid stages remain unchanged. The secondary
homogeneous family and its mixed cubic return enter as two separate
finite lists. At the last stage only the price for their actual sum
is used. No claim that a fresh frequency belongs to the original
quadratic forcing occurs in the assembly. -/
theorem quarticPacketPrices_of_appendedStages (L : Site) (m d : ℕ) (block : TransferBlock)
    (U : Weight)
    (second : PaidQuarticStage L (quarticFeedbackBase m d 0) U U U 0 (4,4))
    (third : PaidQuarticStage L (quarticFeedbackBase m d 1) U second.output U 1 (4,4))
    (W H Y₄ : Weight) (w0 : W.weight.mean = 0) (h0 : H.weight.mean = 0)
    (δ : ℝ) (xp : 0 < δ) (xy : δ ≤ L.δ)
    (K : ℝ) (enough : 4 ≤ K)
    (budget : 4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice)
    (primary : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 1 1))
    (secondary : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 W.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude δ (K-4) (K-4)))
    (mixed : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight W.weight) H.weight
        L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude δ (K-4) (K-4))) :
    let V' := second.output.appendModes W
    let Z' := third.output.appendModes H
    (∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 3 (quarticFourthForcing U.weight V'.weight Z'.weight) Y₄.weight
        L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude δ K K)) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws) L.demand
      L.reference (L.chart b) z block m (Real.sqrt L.amplitude) L.σ L.amplitude δ) := by
  intro V' Z' last ws b z hz
  have one : δ ≤ 1 := xy.trans (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg)
  have low : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 4).trans enough
  have pos : 0 ≤ K := zero_le_one.trans low
  have spare : 0 ≤ K-4 := sub_nonneg.mpr enough
  have paid : 4+(K-4) ≤ K := by linarith
  refine ⟨quarticPacketPrices_of_weightPrices ws L.demand L.reference (L.chart b) z block m
    (Real.sqrt L.amplitude) L.σ L.amplitude δ K K pos budget.1 budget.2 ?_⟩
  intro r
  rcases r with ⟨_ | _ | _ | _ | j,hj⟩
  · exact ((primary b z hz).some.atNarrowerWidth L.positive xp xy zero_le_one).enlarge
      L.positive.le xp.le low low
  · let old := (second.weightPrices (fun no ↦ by omega) (fun no ↦ by omega) b z hz).some
    let before := (old.lower_order (quarticFeedbackBase_ge m d 0)).atNarrowerWidth
      L.positive xp xy (by norm_num)
    let next₀ := (secondary b z hz).some.primaryToSecond L.positive L.small xp one spare spare
    have join := QuarticWeightPrices.appendModes (V:=second.output) (W:=W)
      before next₀ L.smooth w0 xp.le
    rw [add_zero] at join
    exact join.some.enlarge L.positive.le xp.le paid paid
  · let old := (third.weightPrices (fun _ ↦ second.usesSource) (fun no ↦ by omega) b z hz).some
    let before := (old.lower_order (quarticFeedbackBase_ge m d 1)).atNarrowerWidth
      L.positive xp xy (by norm_num)
    have join := QuarticWeightPrices.appendModes (V:=third.output) (W:=H)
      before (mixed b z hz).some L.smooth h0 xp.le
    change Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight second.output.weight +
      quarticThirdForcing U.weight W.weight) Z'.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude δ (4+(K-4)) (4+(K-4))) at join
    rw [←fourth_third_forcing U second.output W w0] at join
    exact join.some.enlarge L.positive.le xp.le paid paid
  · exact (last b z hz).some
  · omega

#print axioms quarticPacketPrices_of_appendedStages
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- The two returns have different sources. In particular the fresh
cubic correction only uses the mixed product with the new wave. -/
structure SecondarySources (L : Site) (U W B C : Weight) (i : Fin 3) : Prop where
  quadratic : B = W ∨ ∃ V, L.uses V (L.forcing U U U 0) ∧ B = V.appendModes W
  cubic : 2 ≤ i.val → ∃ V Z H, L.uses V (L.forcing U U U 0) ∧
    L.uses Z (L.forcing U V U 1) ∧ L.uses H (L.forcing U W U 1) ∧ C = Z.appendModes H

def cellHasWords (L : Site) («D» : Weight) (b : «ι») (O : Set X) (p : Finset κ)
    (k : ℕ) : Prop :=
  ∀ y ∈ O, ∀ a, (L.chart b).symm y ∈ tsupport («D».weight.realField a) ∪
    tsupport («D».weight.imagField a) → «D».label a ∈ integerPrimaryWords p k

theorem secondary_cell_words (L : Site) (U W B C : Weight) (i : Fin 3)
    (old : MixedPrimaryCover L U) (fresh : MixedPrimaryCover L W)
    (sources : SecondarySources L U W B C i)
    (b : «ι») (O : Set X) (op : IsOpen O) (inside : O ⊆ (L.chart b).target)
    (p : Finset κ) (first : fourierCellPrimaryPalette L U old b O ⊆ p)
    (second : fourierCellPrimaryPalette L W fresh b O ⊆ p) :
    cellHasWords L U b O p 1 ∧ cellHasWords L B b O p 2 ∧
      (2 ≤ i.val → cellHasWords L C b O p 3) := by
  have w₁ : cellHasWords L U b O p 1 := palette_letter_at L U old b O p first
  have new₂ : cellHasWords L W b O p 2 := by
    intro y hy a active
    have hw := palette_letter_at L W fresh b O p second y hy a active
    simpa only [add_zero] using integerPrimaryWords_add hw (integerPrimaryWords_zero_mem p 1)
  have one (y : X) (hy : y ∈ O) := grid_velocities L U p 1 b y (w₁ y hy)
  have old₂ (V : Weight) (paid : L.uses V (L.forcing U U U 0)) : cellHasWords L V b O p 2 :=
    grid_returned_label L V U U U 0 p b O (paid b O op inside)
      one (fun absurd ↦ by omega) (fun absurd ↦ by omega)
  have mixed («D» H : Weight) (two : cellHasWords L «D» b O p 2)
      (paid : L.uses H (L.forcing U «D» U 1)) : cellHasWords L H b O p 3 :=
    grid_returned_label L H U «D» U 1 p b O (paid b O op inside)
      one (fun _ y hy ↦ grid_velocities L «D» p 2 b y (two y hy)) (fun absurd ↦ by omega)
  refine ⟨w₁,?_,?_⟩
  · rcases sources.quadratic with eq | ⟨V,paid,eq⟩
    · rw [eq]
      exact new₂
    · rw [eq]
      intro y hy
      exact appended_label_at V W ((L.chart b).symm y)
        (fun l ↦ l ∈ integerPrimaryWords p 2) (old₂ V paid y hy) (new₂ y hy)
  · intro hi
    obtain ⟨V,Z,H,paid,left,right,eq⟩ := sources.cubic hi
    rw [eq]
    intro y hy
    exact appended_label_at Z H ((L.chart b).symm y)
      (fun l ↦ l ∈ integerPrimaryWords p 3)
      (mixed V Z (old₂ V paid) left y hy) (mixed W H new₂ right y hy)

private theorem secondary_palette_at (L : Site) {U W : Weight}
    (P : MixedPrimaryCover L U) (Q : MixedPrimaryCover L W) (b : «ι») (z : X)
    (hz : z ∈ (L.chart b).target) :
    ∃ O : Set X, IsOpen O ∧ O ⊆ (L.chart b).target ∧ z ∈ O ∧
      fourierCellPrimaryPalette L U P b O ⊆ secondaryObservedPalette L P Q b z ∧
      fourierCellPrimaryPalette L W Q b O ⊆ secondaryObservedPalette L P Q b z := by
  classical
  have shrink {«D» : Weight} (T : MixedPrimaryCover L «D») {A B : Set X} (sub : A ⊆ B) :
      fourierCellPrimaryPalette L «D» T b A ⊆ fourierCellPrimaryPalette L «D» T b B := by
    intro l hl
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hl
    obtain ⟨any,y,hy,body⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨any,y,sub hy,body⟩,eq⟩
  obtain ⟨A,oa,sa,za,ra⟩ := exists_local_primary_palette L U P b z hz
  obtain ⟨B,ob,_,zb,rb⟩ := exists_local_primary_palette L W Q b z hz
  refine ⟨A ∩ B,oa.inter ob,inter_subset_left.trans sa,⟨za,zb⟩,?_,?_⟩
  · intro l hl
    obtain ⟨a,eq,body⟩ := ra l (shrink P inter_subset_left hl)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,body⟩,eq⟩))
  · intro l hl
    obtain ⟨a,eq,body⟩ := rb l (shrink Q inter_subset_right hl)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,body⟩,eq⟩))

variable {J S F Cut : Type*} {q : ℕ} [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
namespace MixedStageInput
variable {L : MixedPhysicalSite κ «ι» n M} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ}
  {U V Z W : MixedPhysicalWeight κ n M} {i : Fin 3} {cover : MixedPrimaryCover L U}
  (S₀ : MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U V Z i cover)
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth

theorem secondary_seed_sum (Q : MixedPrimaryCover L W) (sources : SecondarySources L U W V Z i)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let active := activeIntegerPacketModes L.chart (fun a ↦ (S₀.words a).source) (fun a ↦ (S₀.words a).body) b z
    (∑ a ∈ active, (S₀.words a).seed) ≤
      ((c.cut:ℝ)*(1+2*((cover.countRate:ℝ)+Q.countRate))^(i.val+2)*c.seed)*
      L.amplitude^(-(c.cutLoss+((i.val+2:ℕ):ℝ)*max (cover.loss:ℝ) (Q.loss:ℝ)+c.seedLoss))*
      L.δ^(-3*(i.val:ℝ)/2) := by
  classical
  intro active
  have ht : z ∈ (L.chart b).target := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  let p := secondaryObservedPalette L cover Q b z
  obtain ⟨O,op,inside,zo,left,right⟩ := secondary_palette_at L cover Q b z ht
  obtain ⟨one,two,three⟩ := secondary_cell_words L U W V Z i cover Q sources b O op inside p left right
  have count {«D» : Weight} (P : MixedPrimaryCover L «D») :
      ((integerObservedPrimaries L.chart P.source P.body P.primary b z).card:ℝ) ≤
        (P.countRate:ℝ)*L.amplitude^(-(P.loss:ℝ)) := by
    apply le_trans _ (P.count b z hz)
    exact_mod_cast integerObservedPrimaries_card L.chart P.source P.body P.primary b z
  have many : (p.card:ℝ) ≤ ((cover.countRate:ℝ)+Q.countRate)*L.amplitude^(-max (cover.loss:ℝ) (Q.loss:ℝ)) :=
    marked_union_count _ _ L.positive L.small cover.countRate.2 Q.countRate.2 (count cover) (count Q)
  apply mixedWord_active_source_price active (active.image S₀.cut) S₀.cut (fun a ↦ (S₀.words a).label)
    p (i.val+2) i.val (fun a ↦ (S₀.words a).seed) L.positive L.small (Real.rpow_pos_of_pos L.positive _)
    (add_nonneg cover.countRate.2 Q.countRate.2) c.seed.2 c.cut.2 (le_max_of_le_left cover.loss.2)
    many (S₀.cutCount b z hz) (fun a ha ↦ Finset.mem_image_of_mem _ ha) _ S₀.unique.injOn
    (fun a _ ↦ S₀.seedBound a)
  intro a ha
  have outer : (S₀.words a).body ⊆ (S₀.words a).outerBody :=
    mixedWordBody_subset (S₀.words a).forcing (S₀.geometry a).compact.isClosed (S₀.geometry a).input.2.2.1
  have body := outer.trans
    ((S₀.geometry a).sampledBody.trans ((S₀.geometry a).sample.trans (S₀.geometry a).inChart))
  exact (S₀.words a).body_character j (L.chart (S₀.words a).source) (L.chart b) (S₀.geometry a).inChart
    body (U.carriers (L.phase b) (L.wavelength b)) (V.carriers (L.phase b) (L.wavelength b))
    (Z.carriers (L.phase b) (L.wavelength b)) i p op zo ht (Finset.mem_filter.mp ha).2
    (fun y hy ↦ grid_velocities L U p 1 b y (one y hy))
    (fun _ y hy ↦ grid_velocities L V p 2 b y (two y hy))
    (fun hi y hy ↦ grid_velocities L Z p 3 b y (three hi y hy))
    (S₀.mask a) (fun y hy hit _ ↦ S₀.reads b a y hy hit)

/-- Pay the output of either secondary solve even though the new wave
does not use any word of the old quadratic source. -/
theorem secondary_weight_prices (Q : MixedPrimaryCover L W) (sources : SecondarySources L U W V Z i)
    (tight : c.cutLoss+((i.val+2:ℕ):ℝ)*max (cover.loss:ℝ) (Q.loss:ℝ)+c.seedLoss ≤ 1/160)
    (discount : let bill := mixedChainPrices (q:=q) j β basis L R c m depth (i.val+2) ((cover.countRate:ℝ)+Q.countRate)
      bill.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ bill.2*L.amplitude^(3/160:ℝ) ≤ 1)
    (mean : S₀.RegisteredMeanBounds j β basis) :
    ∀ b z, z ∈ L.obs b → Nonempty (QuarticWeightPrices i.succ
      (mixedLowerForcing L.demand U.weight V.weight Z.weight i) (S₀.output j β basis).weight
      L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 4 4) := by
  classical
  let «D» := S₀.data j β basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j β basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H L.scale L.reference
    L.smooth L.slope L.δ m P (S₀.paidMean j β basis)
  refine fun b z hz ↦ ⟨«D».weightPricesOfComponents (i := i.succ) P modes physicalMean
    (fun a ↦ (S₀.paidModes j β basis a).1) ?_ b z hz⟩
  intro b z hz
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have C₀ : 0 ≤ fees.1 := zero_le_one.trans E.1
  have K₀ : 0 ≤ fees.2 := E.2.1
  have hT : 0 ≤ L.transition m := zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice,packetTransitionPrice]; positivity
  have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice,packetTransportPrice]; positivity
  have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv E.1 K₀
    c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
  let B := (c.cut:ℝ)*(1+2*((cover.countRate:ℝ)+Q.countRate))^(i.val+2)*c.seed
  have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a+x)*L.amplitude^(3/160:ℝ) ≤ 1) :
      x*L.amplitude^(3/160:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
      (Real.rpow_nonneg L.positive.le _)).trans hf
  have pay (k : ℕ) (hk : k ≤ m) := registered_mode_sums (r := i.val) (L := depth) L.positive L.small
    L.exponent_nonneg L.exponent_small (by omega)
    (show 0 ≤ B by dsimp only [B]; positivity)
    nonnegM nonnegE tight S₀.depthGain
    (discounted _ _ c.meanMovement.property discount.1)
    (discounted _ _ c.meanError.property discount.2)
    (S₀.secondary_seed_sum j β basis Q sources b z hz) bound.1 (bound.2 k hk)
  constructor
  · rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mean.1 b z hz) (pay 0 (Nat.zero_le m)).1).trans_eq
      (by rw [←add_mul,show (3:ℝ)+1 = 4 by norm_num] <;> rfl)
  · intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mean.2 b z hz k hk) (pay k hk).2).trans_eq
      (by rw [←add_mul,show (3:ℝ)+1 = 4 by norm_num] <;> rfl)

end MixedStageInput

#print axioms secondary_cell_words
#print axioms MixedStageInput.secondary_seed_sum
#print axioms MixedStageInput.secondary_weight_prices

end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

private theorem registered_split_payment {A : Type*} [Fintype A] (f : A → ℝ) (p : A → Prop)
    [DecidablePred p] {a t r : ℝ} (mean : t*a ≤ 3*r)
    (single : t*(∑ j with p j, f j) ≤ r) (mixed : t*(∑ j with ¬ p j, f j) ≤ r) :
    t*(a+∑ j, f j) ≤ 5*r := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f,mul_add,mul_add]
  linarith only [mean,single,mixed]

variable {κ «ι» M : Type*} {n N : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Tensor" => TensorSection (I:=𝓘(ℝ,E n)) (M:=M)

/-- Use the chosen labels and the actual modes. Only the two price sums
are partitioned by support size. The principal sum in the mean germ is
over the entire set of surviving frequencies. -/
theorem QuarticComponentData.weightPricesOfSplitModes (L : Site) (i : Fin 4) (m : ℕ)
    («D» : QuarticComponentData n «ι» N) (H : Tensor) (P : QuarticMeanField n M)
    (modes : Fin N → QuarticModeField n M) (label : Fin N → κ →₀ ℤ)
    (mean : «D».MeanReady L.chart L.obs H L.reference L.σ L.δ m P)
    (base : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude)^(i.val+1)*«D».meanValue b z ≤
        3*(L.amplitude^(((i.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.val:ℝ)/2)) ∧
      ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.val+1)*«D».meanError b z k ≤ 3*L.amplitude^(2+1/8:ℝ))
    (single : ∀ a, (label a).support.card ≤ 1 →
      «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    (mixed : ∀ a, 2 ≤ (label a).support.card →
      «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    (one : quarticModeBill L i m «D» (fun a ↦ (label a).support.card ≤ 1))
    (many : quarticModeBill L i m «D» (fun a ↦ 2 ≤ (label a).support.card)) :
    let output : Weight := ⟨QuarticWeight.fromComponents «D».wavelength P modes,label⟩
    ∀ b z, z ∈ L.obs b → Nonempty (QuarticWeightPrices i H output.weight L.reference (L.chart b) z m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5) := by
  intro output
  have all (a : Fin N) : «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a) := by
    by_cases small : (label a).support.card ≤ 1
    · exact single a small
    · exact mixed a (by omega)
  have eq : (Finset.univ.filter fun a ↦ ¬ (label a).support.card ≤ 1) =
      (Finset.univ.filter fun a ↦ 2 ≤ (label a).support.card) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  refine fun b z hz ↦ ⟨«D».weightPricesOfComponents (i:=i) P modes mean all ?_ b z hz⟩
  intro b z hz
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · refine registered_split_payment («D».packetValue b z) (fun a ↦ (label a).support.card ≤ 1)
      (base b z hz).1 (one b z hz).1 ?_
    rw [eq]
    exact (many b z hz).1
  · intro k hk
    refine registered_split_payment («D».packetError b z k) (fun a ↦ (label a).support.card ≤ 1)
      ((base b z hz).2 k hk) ((one b z hz).2 k hk) ?_
    rw [eq]
    exact (many b z hz).2 k hk

#print axioms QuarticComponentData.weightPricesOfSplitModes
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- Block assembly for the two modal families. Only individual weight
prices are used here, so a pure harmonic never needs a mixed inverse. -/
theorem quarticPacketPrices_of_splitStages (L : Site) (m : ℕ) (block : TransferBlock)
    (U V Z W H Y₄ : Weight) (w0 : W.weight.mean = 0) (h0 : H.weight.mean = 0)
    (δ : ℝ) (xp : 0 < δ) (xy : δ ≤ L.δ)
    (K : ℝ) (enough : 5 ≤ K)
    (second : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 1 (quarticSecondForcing L.demand U.weight) V.weight
        L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5))
    (third : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight V.weight) Z.weight
        L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5))
    (budget : 4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice)
    (primary : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 1 1))
    (secondary : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 W.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude δ (K-5) (K-5)))
    (mixed : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight W.weight) H.weight
        L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude δ (K-5) (K-5))) :
    let V' := V.appendModes W
    let Z' := Z.appendModes H
    (∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 3 (quarticFourthForcing U.weight V'.weight Z'.weight) Y₄.weight
        L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude δ K K)) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws) L.demand
      L.reference (L.chart b) z block m (Real.sqrt L.amplitude) L.σ L.amplitude δ) := by
  intro V' Z' last ws b z hz
  have one : δ ≤ 1 := xy.trans (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg)
  have low : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 5).trans enough
  have pos : 0 ≤ K := zero_le_one.trans low
  have spare : 0 ≤ K-5 := sub_nonneg.mpr enough
  have paid : 5+(K-5) ≤ K := by linarith
  refine ⟨quarticPacketPrices_of_weightPrices ws L.demand L.reference (L.chart b) z block m
    (Real.sqrt L.amplitude) L.σ L.amplitude δ K K pos budget.1 budget.2 ?_⟩
  intro r
  rcases r with ⟨_ | _ | _ | _ | j,hj⟩
  · exact ((primary b z hz).some.atNarrowerWidth L.positive xp xy zero_le_one).enlarge
      L.positive.le xp.le low low
  · let before := (second b z hz).some.atNarrowerWidth L.positive xp xy (by norm_num)
    let next₀ := (secondary b z hz).some.primaryToSecond L.positive L.small xp one spare spare
    have join := QuarticWeightPrices.appendModes (V:=V) (W:=W)
      before next₀ L.smooth w0 xp.le
    rw [add_zero] at join
    exact join.some.enlarge L.positive.le xp.le paid paid
  · let before := (third b z hz).some.atNarrowerWidth L.positive xp xy (by norm_num)
    have join := QuarticWeightPrices.appendModes (V:=Z) (W:=H)
      before (mixed b z hz).some L.smooth h0 xp.le
    change Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight V.weight +
      quarticThirdForcing U.weight W.weight) Z'.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude δ (5+(K-5)) (5+(K-5))) at join
    rw [←fourth_third_forcing U V W w0] at join
    exact join.some.enlarge L.positive.le xp.le paid paid
  · exact (last b z hz).some
  · omega

#print axioms quarticPacketPrices_of_splitStages
end CriticalEmbedding.Convergence
end
