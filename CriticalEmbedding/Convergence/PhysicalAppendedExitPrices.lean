import CriticalEmbedding.Convergence.PhysicalAppendedExitWidth
import CriticalEmbedding.Convergence.PhysicalAppendedDoubledSource
import CriticalEmbedding.Convergence.PhysicalSelectedSiteSlot

/-! Only the physical two-list assembly of the terminal prices is used
here. The three old weights are narrowed, and the same measured W,
charged cubic return C, and fourth solution all use the final clock. -/
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 4000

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
  · dsimp only [MixedPhysicalWeight.appendModes]
    intro k₀
    obtain ⟨slot₀,rfl⟩ := (Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)).surjective k₀
    rcases slot₀ with i|i
    · intro y hy
      simpa only [carrier,fourthConcat,Equiv.symm_apply_apply,Sum.elim_inl] using P.nonzero i y hy.1
    · intro y hy
      simpa only [carrier,fourthConcat,Equiv.symm_apply_apply,Sum.elim_inr] using Q.nonzero i y hy.2
  · intro y hy
    dsimp only [MixedPhysicalWeight.appendModes]
    intro k₀
    obtain ⟨slot₀,rfl⟩ := (Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)).surjective k₀
    rcases slot₀ with i|i
    · simpa only [carrier,principal,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inl] using P.demodulated y hy.1 i
    · simpa only [carrier,principal,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inr] using Q.demodulated y hy.2 i
  · dsimp only [MixedPhysicalWeight.appendModes]
    intro k₀
    obtain ⟨slot₀,rfl⟩ := (Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)).surjective k₀
    rcases slot₀ with i|i
    · simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inl] using
        (P.transportRegular i).mono (show U ⊆ P.window from inter_subset_left)
    · simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inr] using
        (Q.transportRegular i).mono (show U ⊆ Q.window from inter_subset_right)
  · dsimp only [MixedPhysicalWeight.appendModes]
    intro k₀
    obtain ⟨slot₀,rfl⟩ := (Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)).surjective k₀
    rcases slot₀ with i|i
    · simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inl] using
        fourth_transport_bound P.isOpen P.mem opened hit (P.transportBound i)
    · simpa only [carrier,transport,fourthConcat,MixedPhysicalWeight.appendModes,
        Equiv.symm_apply_apply,Sum.elim_inr] using
        fourth_transport_bound Q.isOpen Q.mem opened hit (Q.transportBound i)
  · dsimp only [MixedPhysicalWeight.appendModes]
    rw [fourthConcat_sum P.transportFee Q.transportFee,add_add_add_comm,add_mul]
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
  · dsimp only [MixedPhysicalWeight.appendModes]
    intro k₀
    obtain ⟨slot₀,rfl⟩ := (Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)).surjective k₀
    rcases slot₀ with j|j
    · simpa only [fourthConcat,MixedPhysicalWeight.appendModes,Equiv.symm_apply_apply,
        Sum.elim_inl] using P.packet j
    · simpa only [fourthConcat,MixedPhysicalWeight.appendModes,Equiv.symm_apply_apply,
        Sum.elim_inr] using Q.packet j
  · dsimp only [MixedPhysicalWeight.appendModes]
    rw [fourthConcat_sum P.packetPrice Q.packetPrice]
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

noncomputable section

open Manifold Set Filter Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline MeasureTheory
open scoped ContDiff Topology BigOperators NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

/-- The registered mixed selection, with its actual gain, phase ordering
and original angular weights. No combined quadratic provenance is assumed:
W enters through the homogeneous primary slot, and C through U×W.
The fourth-order solve is required on the real appended forcing. -/
theorem selected_exit_packet (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (width : site.exponent = blockExponent stage + 2*par.β)
    (m : ℕ) (U V Z C Y₄ : Weight) (c₀ : C.weight.mean = 0)
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (pack : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial site)
    (jac : ℝ) (α : ∀ i, Fin (count i) → ℝ)
    (gain : ℝ) (intensity : ∀ i, Fin (count i) → angle i → ℝ) :
    let d := Real.sqrt (site.amplitude^(blockExponent stage + 2*fourthExitSlope stage))
    let W := secondary (selectedSiteRegister atoms pack (fun _ _ => jac) α
      (fun i t θ => gain * intensity i t θ) d)
    let V' := V.appendModes W
    let Z' := Z.appendModes C
    QuarticComponentSolve site.chart site.obs 3
      (quarticFourthForcing U.weight V'.weight Z'.weight)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude (d^2) 5 5
      {Y₄.weight} →
    ∀ (block : TransferBlock) (K : ℝ), 5 ≤ K →
    (4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude site.δ 1 1)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 1
      (quarticSecondForcing site.demand U.weight) V.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight V.weight) Z.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude (d^2) (K-5) (K-5))) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight W.weight) C.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude (d^2) (K-5) (K-5))) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
      site.demand site.reference (site.chart b) z block m (Real.sqrt site.amplitude)
      site.σ site.amplitude (d^2)) := by
  intro d W V' Z' fourth
  refine selected_exit_receiver site par width m U V Z W C Y₄ ?_
  intro block K enough budget primary second third secondaryPrice cross
  let base := site.fourthExit stage
  have hp : 0 < base.δ := Real.rpow_pos_of_pos site.positive _
  have w₀ : W.weight.mean = 0 := rfl
  refine quarticPacketPrices_of_splitStages base m block U V Z W C Y₄ w₀ c₀
    base.δ hp le_rfl K enough second third budget primary secondaryPrice cross ?_
  obtain ⟨out,selected,price⟩ := QuarticComponentSolve.exists_weight fourth
  have equal : out = Y₄.weight := selected
  subst out
  have clock : d^2 = base.δ := (selected_exit_width site par width m).2.1.symm
  rw [clock] at price
  intro b z hz
  exact ⟨(price b z hz).some.enlarge site.positive.le hp.le enough enough⟩
#print axioms selected_exit_packet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
