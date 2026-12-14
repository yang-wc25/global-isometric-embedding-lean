import CriticalEmbedding.Convergence.PhysicalQuarticComponents

/-!
# Component jets of the actual priced weight

An executed slot may use a different carrier at each point, direction and
derivative order. Its complex first variation, divided by the installed
slope, is independent of that choice. Use this full variation with unit
carrier throughout the chart. The new mean error is the old mean error
minus all the old transport errors, with their original total fee.
No field, wavelength or derivative order changes.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => TensorSection (I := IM) (M := M)

def QuarticWeight.recordedMean (W : QuarticWeight n M) : QuarticMeanField n M :=
  ⟨W.mean,W.meanSmooth⟩

def QuarticWeight.recordedMode (W : QuarticWeight n M) (j : Fin W.count) : QuarticModeField n M :=
  ⟨W.realField j,W.imagField j,W.realSmooth j⟩

/-- The real and imaginary variations of the chosen fields in this slot.
The base point is the only variable of the resulting function. -/
def recordedPair (V : QuarticModeField n M) (F : M → Y) (e : OpenPartialHomeomorph M X)
    (a d y : X) : ℂ :=
  let γ := fun (P : M → Y) (t : ℝ) ↦ quarticPacketComponent e a d
    (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y
  Complex.ofReal (deriv (γ V.realField : ℝ → ℝ) (0 : ℝ)) +
    Complex.I * Complex.ofReal (deriv (γ V.imagField : ℝ → ℝ) (0 : ℝ))

private theorem recorded_real_part {σ w : ℝ} {C P T Z : ℂ} (hs : σ ≠ 0) (hc : C ≠ 0)
    (dem : C⁻¹ * Z = (σ:ℂ) * (P + (w:ℂ) * T)) :
    ((σ:ℂ)⁻¹ * Z).re = (C * P).re + w * (C * T).re := by
  have hσ : (σ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have scale : (σ:ℂ)⁻¹ * (C⁻¹ * Z) = P + (w:ℂ) * T := by
    rw [dem,← mul_assoc,inv_mul_cancel₀ hσ,one_mul]
  have full : (σ:ℂ)⁻¹ * Z = C * P + (w:ℂ) * (C * T) := by
    calc
      _ = C * ((σ:ℂ)⁻¹ * (C⁻¹ * Z)) := by
        rw [mul_left_comm C,← mul_assoc C,mul_inv_cancel₀ hc,one_mul]
      _ = _ := by rw [scale,mul_add,mul_left_comm C (w:ℂ)]
  have realScalar (u : ℂ) : ((w:ℂ) * u).re = w * u.re := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [full,Complex.add_re,realScalar]

/-- The entire paid slot is charged to the mean jet. The new symbol is
fixed for all base points and orders, even if the old carriers were local. -/
theorem QuarticWeightSlot.recorded_jet
    {W : QuarticWeight n M} {H : Tensor} {F : M → Y} {e : OpenPartialHomeomorph M X}
    {a d z : X} {k : ℕ} {σ δ price : ℝ}
    (q : QuarticWeightSlot W H F σ δ e a d z k price)
    (hs : σ ≠ 0) (hδ : 0 ≤ δ) :
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent e a d H y -
      quarticPacketComponent e a d (linearStrain (I:=IM) σ F W.mean) y -
      ∑ j, ((σ:ℂ)⁻¹ * recordedPair (W.recordedMode j) F e a d y).re) z k δ (price * (‖a‖*‖d‖))) := by
  let paid := fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I:=IM) σ F W.mean) y -
      ∑ j, (q.carrier j y * q.principal j y).re
  let err := fun j y ↦ W.wavelength j * (q.carrier j y * q.transport j y).re
  let full := fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I:=IM) σ F W.mean) y -
      ∑ j, ((σ:ℂ)⁻¹ * recordedPair (W.recordedMode j) F e a d y).re
  have same : EqOn full (paid - ∑ j, err j) q.window := by
    intro y hy
    have term (j : Fin W.count) :
        ((σ:ℂ)⁻¹ * recordedPair (W.recordedMode j) F e a d y).re =
          (q.carrier j y * q.principal j y).re + err j y :=
      recorded_real_part (w:=W.wavelength j) (P:=q.principal j y) (T:=q.transport j y)
        hs (q.nonzero j y hy) (q.demodulated y hy j)
    simp only [full,paid,Pi.sub_apply,Finset.sum_apply,term,Finset.sum_add_distrib,sub_add_eq_sub_sub]
  have reg : ContDiffWithinAt ℝ k (∑ j, err j) q.window z := by
    rw [show (∑ j, err j) = (fun y ↦ ∑ j, err j y) by funext y; rw [Finset.sum_apply]]
    exact ContDiffWithinAt.sum (s:=Finset.univ) (f:=err) (fun j _ ↦ q.transportRegular j)
  have clean : ContDiffWithinAt ℝ k paid q.window z := q.meanRegular
  refine ⟨⟨q.window,q.isOpen,q.mem,(clean.sub reg).congr_of_mem (fun _ hy ↦ same hy) q.mem,?_⟩⟩
  change δ^k * ‖iteratedFDerivWithin ℝ k full q.window z‖ ≤ _
  rw [same.iteratedFDerivWithin (𝕜:=ℝ) k q.mem,
    iteratedFDerivWithin_sub_apply clean reg q.isOpen.uniqueDiffOn q.mem,
    iteratedFDerivWithin_sum_apply q.isOpen.uniqueDiffOn q.mem (fun j _ ↦ q.transportRegular j)]
  refine le_trans ?_ q.total
  calc
    _ ≤ δ^k * (‖iteratedFDerivWithin ℝ k paid q.window z‖ +
        ∑ j, ‖iteratedFDerivWithin ℝ k (err j) q.window z‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) (pow_nonneg hδ _)
    _ ≤ _ := by
      rw [mul_add,Finset.mul_sum]
      exact add_le_add q.meanBound (Finset.sum_le_sum fun j _ ↦ q.transportBound j)

/-- A full complex variation has zero residual transport at the original
wavelength. This includes the case of a zero wavelength. -/
theorem QuarticModeField.recorded_germ
    (V : QuarticModeField n M) (F : M → Y) (e : OpenPartialHomeomorph M X)
    (a d z : X) (k : ℕ) (σ δ w : ℝ) (hs : σ ≠ 0) :
    Nonempty (QuarticModeGerm V F e a d z k σ δ w (0 * (‖a‖ * ‖d‖))
      (fun _ ↦ 1) (fun y ↦ (σ:ℂ)⁻¹ * recordedPair V F e a d y)) := by
  refine ⟨⟨fun _ ↦ 0,?_,fun _ _ ↦ one_ne_zero,?_⟩⟩
  · simp only [mul_zero,Complex.zero_re,zero_mul]
    refine ⟨Set.univ,isOpen_univ,Set.mem_univ _,contDiffWithinAt_const,?_⟩
    change δ^k * ‖iteratedFDerivWithin ℝ k (0 : X → ℝ) Set.univ z‖ ≤ (0:ℝ)
    rw [iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
  · intro y _
    change (1:ℂ)⁻¹ * recordedPair V F e a d y =
      (σ:ℂ) * ((σ:ℂ)⁻¹ * recordedPair V F e a d y + (w:ℂ) * 0)
    rw [inv_one,one_mul,mul_zero,add_zero,← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs),one_mul]

/-- Choose one set of component data for this weight. All prices are
read from the original pointwise receipts, with zero extra modal error. -/
theorem QuarticWeight.recorded_data (W : QuarticWeight n M)
    {i : Fin 4} {chart : «ι» → OpenPartialHomeomorph M X} {obs : «ι» → Set X}
    {H : Tensor} {F : M → Y} {m : ℕ} {t σ h δ K fee : ℝ}
    (hs : σ ≠ 0) (hδ : 0 ≤ δ)
    (paid : ∀ b, ∀ z ∈ obs b, Nonempty (QuarticWeightPrices i H W F (chart b) z m t σ h δ K fee)) :
    ∃ data : QuarticComponentData n «ι» W.count,
      data.wavelength = W.wavelength ∧
      data.MeanReady chart obs H F σ δ m W.recordedMean ∧
      (∀ j, data.ModeReady chart obs F σ δ m j (W.recordedMode j)) ∧
      (∀ b, ∀ z ∈ obs b, |t|^(i.val+1) * (data.meanValue b z + ∑ j, data.packetValue b z j) ≤
        K * (h^(((i.val:ℝ)+1)/2-1/40) * δ^(-3*(i.val:ℝ)/2))) ∧
      ∀ b, ∀ z ∈ obs b, ∀ k ≤ m, |t|^(i.val+1) * (data.meanError b z k + ∑ j, data.packetError b z k j) ≤
        fee * h^(2+1/8:ℝ) := by
  classical
  let price := fun b z hz ↦ Classical.choice (paid b z hz)
  let data : QuarticComponentData n «ι» W.count := {
    wavelength := W.wavelength
    carrier := fun _ _ _ ↦ 1
    principal := fun b j a d y ↦ (σ:ℂ)⁻¹ * recordedPair (W.recordedMode j) F (chart b) a d y
    meanValue := fun b z ↦ if hz : z ∈ obs b then (price b z hz).meanPrice else 0
    packetValue := fun b z j ↦ if hz : z ∈ obs b then (price b z hz).packetPrice j else 0
    meanError := fun b z k ↦ if hz : z ∈ obs b then (price b z hz).errorPrice k else 0
    packetError := fun _ _ _ _ ↦ 0 }
  refine ⟨data,rfl,?_,?_,?_,?_⟩
  · intro b z hz
    refine ⟨?_,?_⟩
    · simpa only [data,QuarticWeight.recordedMean,dif_pos hz] using (price b z hz).mean
    intro k hk a d
    obtain ⟨slot⟩ := (price b z hz).slot k hk a d
    simpa only [data,QuarticWeight.recordedMean,dif_pos hz,one_mul] using slot.recorded_jet hs hδ
  · intro j b z hz
    refine ⟨?_,?_⟩
    · simpa only [data,QuarticWeight.recordedMode,dif_pos hz] using (price b z hz).packet j
    intro k _ a d
    exact QuarticModeField.recorded_germ (W.recordedMode j) F (chart b) a d z k σ δ (W.wavelength j) hs
  · intro b z hz
    simpa only [data,dif_pos hz] using (price b z hz).degree
  · intro b z hz k hk
    simpa only [data,dif_pos hz,Finset.sum_const_zero,add_zero] using (price b z hz).error k hk

#print axioms QuarticWeightSlot.recorded_jet
#print axioms QuarticModeField.recorded_germ
#print axioms QuarticWeight.recorded_data

end CriticalEmbedding.Convergence
end
