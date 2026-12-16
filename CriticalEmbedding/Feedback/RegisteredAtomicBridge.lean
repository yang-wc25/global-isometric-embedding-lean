import CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
import CriticalEmbedding.Feedback.Neon2SingleLetterHarmonicBridge

/-! The pre-state menu and independent charge for the measured order are chosen
before the failed state. The output grade of the actual packet is the next
block grade, not the observer order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.RegisteredAtomicBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)
variable {I M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype I] [DecidableEq I]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

structure RegisteredAtomicTier where
  rawRates : Fin 3 → MixedInverseRates
  kernels : Fin 3 → MaterialGridKernelCosts
  stable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i
  C_prim : ℝ≥0
  C_cnt : ℝ≥0
  L_cnt : ℝ≥0
  C_mean0 : ℝ≥0
  C_P : ℝ≥0
  C_M : ℝ≥0
  freq : ℝ≥0
  K_slow : ℝ≥0
  C_err : ℝ≥0
  rawCost₀ : NativeGridSeedCosts
  γ_err : ℝ
  hγ : 2 ≤ γ_err
  fraction : Pos
  fee : ℝ
  hfee : 1 ≤ fee

variable (atlas : BufferedScalarAtlas I n M) (geo : MixedPriceGeometry atlas)

def atomicSampling (r : ℕ) (offer : RegisteredAtomicTier basis) : PhysicalFeedbackParameters n r :=
  let m₀ := samplingGrade r
  let rawRates := offer.rawRates
  let C_prim := offer.C_prim
  let C_cnt := offer.C_cnt
  let L_cnt := offer.L_cnt
  let C_mean0 := offer.C_mean0
  let C_P := offer.C_P
  let freq := offer.freq
  let K_slow := offer.K_slow
  let fee := offer.fee
  let hfee := offer.hfee
  let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
  let cutsₛ := nativeGridCountRate I n
  let win := geo
  let pricesOf := fun K : NativeGridSeedCosts =>
    K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let bookOf := fun K : NativeGridSeedCosts =>
    prepaidGridBook (κ := Reg) («ι» := I) (q := q) (M := M) j dual basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
  let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
  let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
  let singleCount₀ := historyFineCellRate I n (pricesOf cost₁).primaryCount
  let src₀ := ((bookOf cost₁).1 0).positiveRate
  let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
  let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
  let middle₁ := historyFineReturnBook cost₁ 0 extra₀
  let singleCount₁ := historyFineCellRate I n (pricesOf middle₁).primaryCount
  let src₁ := ((bookOf middle₁).1 1).positiveRate
  let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
  let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
  twoTierSampling (q := q) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P

section AtomicOrder
variable (r m : ℕ)

private def SameSeedLoss (U V : NativeGridSeedCosts) : Prop :=
  U.primary.loss=V.primary.loss ∧ U.primaryCount.loss=V.primaryCount.loss ∧
    ∀ a, (U.mean a).loss=(V.mean a).loss

private theorem SameSeedLoss.add_receipt {U V : NativeGridSeedCosts} (h : SameSeedLoss U V)
    (a : Fin 2) (x y : ℝ≥0) :
    SameSeedLoss (historyFineReturnBook U a x) (historyFineReturnBook V a y) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  by_cases e : i=a
  · subst i
    simpa only [historyFineReturnBook,if_pos rfl,ite_true] using h.2.2 a
  · simpa only [historyFineReturnBook,if_neg e] using h.2.2 i

local notation "d₀" => nativeGridFeedbackDepth n r
local notation "cuts₀" => nativeGridCountRate I n
local notation:max "rates₀" R:arg => (fun i : Fin 3 => (R i).buffered)
local notation:max "prices₀" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K atlas geo.window geo.closed geo.inside r m)
local notation:max "book₀" R:arg K:arg =>
  (prepaidGridBook (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis m d₀ (rates₀ R) (prices₀ K) cuts₀)
local notation:max "loss₀" R:arg K:arg =>
  (nativeGridParameterLoss (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis r m
    (rates₀ R) (prices₀ K) cuts₀)

/-- Return constants vary with the actual shape, but the returned exponent
is the prescribed finite order plus two. No equality of unit inverses. -/
private theorem fixed_return_losses
    (R T : Fin 3 → MixedInverseRates) (U V : NativeGridSeedCosts) (same : SameSeedLoss U V) :
    let a := book₀ R U
    let b := book₀ T V
    (∀ i,(a.1 i).loss=(b.1 i).loss) ∧ ∀ i,(a.2 i).loss=(b.2 i).loss := by
  intro a b
  let wordLoss := fun (S₁ : Fin 3 → MixedInverseRates) (W : NativeGridSeedCosts) (i : Fin 2) =>
    (prepaidGridReturn (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
      (S₁ i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
      ((prices₀ W).det i.castSucc)).2.loss
  have ew : ∀ i, wordLoss R U i = wordLoss T V i := by
    intro i
    exact (prepaidGridReturn_spec (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
      (R i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
      ((prices₀ U).det i.castSucc)).2.trans
      (prepaidGridReturn_spec (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
        (T i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
        ((prices₀ V).det i.castSucc)).2.symm
  let pair := fun p q : ℝ≥0 => (0+0)+max (0+p+q) (0+p+q)
  let mixed := fun p q : ℝ≥0 => max (0+p+q) (0+q+p)
  let twice := fun v : ℝ≥0 => (0+0)+max v v
  let recost := fun (i : ℕ) (c b x w : ℝ≥0) => max b ((0+(i:ℝ≥0)*c)+(0+(x+w)))
  have f₀ : (a.1 0).loss=(b.1 0).loss :=
    congrArg (fun p => pair p p) same.1
  have v₁ : (a.2 1).loss=(b.2 1).loss := by
    change recost 2 U.primaryCount.loss (U.mean 0).loss (a.1 0).loss (wordLoss R U 0) =
      recost 2 V.primaryCount.loss (V.mean 0).loss (b.1 0).loss (wordLoss T V 0)
    rw [same.2.1,same.2.2 0,f₀,ew 0]
  have f₁ : (a.1 1).loss=(b.1 1).loss :=
    congrArg₂ (fun p v => twice (mixed p v)) same.1 v₁
  have v₂ : (a.2 2).loss=(b.2 2).loss := by
    change recost 3 U.primaryCount.loss (U.mean 1).loss (a.1 1).loss (wordLoss R U 1) =
      recost 3 V.primaryCount.loss (V.mean 1).loss (b.1 1).loss (wordLoss T V 1)
    rw [same.2.1,same.2.2 1,f₁,ew 1]
  have f₂ : (a.1 2).loss=(b.1 2).loss := by
    let sum₃ := fun p y z : ℝ≥0 => twice (max (mixed p z) (0+y+y))
    change sum₃ U.primary.loss (a.2 1).loss (a.2 2).loss =
      sum₃ V.primary.loss (b.2 1).loss (b.2 2).loss
    rw [same.1,v₁,v₂]
  exact ⟨by intro i; fin_cases i; exact f₀; exact f₁; exact f₂,
    by intro i; fin_cases i; exact same.1; exact v₁; exact v₂⟩

/-- Both tiers rely on the very same early count loss. The feedback
parameters are equal even when the inverse costs change, since the
geometric input contributes no further loss to the unit prices. -/
private theorem same_double_parameters
    (R T : Fin 3 → MixedInverseRates) (U V : NativeGridSeedCosts) (same : SameSeedLoss U V)
    (X₀ X₁ P Y₀ Y₁ Q : ℝ≥0) :
    twoTierSampling (q:=q) j dual basis atlas geo r m R U X₀ X₁ P =
    twoTierSampling (q:=q) j dual basis atlas geo r m T V Y₀ Y₁ Q := by
  let U₂ := twoTierCost₂ (q:=q) j dual basis atlas geo r m R U X₀ X₁ P
  let V₂ := twoTierCost₂ (q:=q) j dual basis atlas geo r m T V Y₀ Y₁ Q
  have e₂ : SameSeedLoss U₂ V₂ := by
    refine ⟨same.1,same.2.1,?_⟩
    have middle := same.add_receipt 0 X₀ Y₀
    have last := middle.add_receipt 1 X₁ Y₁
    have k₀ := fixed_return_losses (q:=q) j dual basis atlas geo r m R T U V same
    have k₁ := fixed_return_losses (q:=q) j dual basis atlas geo r m R T _ _ middle
    have k₂ := fixed_return_losses (q:=q) j dual basis atlas geo r m R T _ _ last
    intro i
    fin_cases i
    · exact congrArg₂ (max : ℝ≥0 → ℝ≥0 → ℝ≥0) (k₁.2 1)
        (congrArg₂ (fun p z : ℝ≥0 => p+(z/2+1)) same.1 (k₀.1 2))
    · exact congrArg₂ (max : ℝ≥0 → ℝ≥0 → ℝ≥0) (k₂.2 2) (same.2.2 1)
  have equal := fixed_return_losses (q:=q) j dual basis atlas geo r m R T U₂ V₂ e₂
  have fees : loss₀ R U₂ = loss₀ T V₂ := by
    funext i
    exact congrArg₂ (fun c f : ℝ≥0 => ((i.val+2:ℕ):ℝ)*(c:ℝ)+(f:ℝ))
      e₂.2.1 (equal.1 i)
  exact congrArg (fun x : Fin 3 → ℝ =>
    physicalSamplingParameters n r (feedbackLossTotal Finset.univ x)
      (feedbackLossTotal_nonneg Finset.univ x)) fees

/-- Order-only sampling can be locked before the immersion and the
window are priced. This is equality of the complete physical sampler,
not just its beta, and it implies no equality of the entry caps. -/
theorem atomic_sampling_loss_congr
    (U V : RegisteredAtomicTier basis) (same : U.L_cnt=V.L_cnt) :
    atomicSampling (q:=q) j dual basis atlas geo r U =
    atomicSampling (q:=q) j dual basis atlas geo r V := by
  let cost := fun W : RegisteredAtomicTier basis =>
    twoTierBaseCost n r (samplingGrade r) W.C_prim W.C_cnt W.L_cnt W.C_mean0 W.fee W.hfee
  have exactLoss : SameSeedLoss (cost U) (cost V) := by
    refine ⟨congrArg (fun z : ℝ≥0 =>
      z+((quarticFeedbackOrder (samplingGrade r) d₀:ℕ):ℝ≥0)) same,same,?_⟩
    intro i
    fin_cases i <;> rfl
  unfold atomicSampling
  try dsimp only
  exact same_double_parameters (q:=q) j dual basis atlas geo r (samplingGrade r)
    U.rawRates V.rawRates (cost U) (cost V) exactLoss _ _ _ _ _ _

#print axioms atomic_sampling_loss_congr

/-- Recover the exponent table from the actual native prepaid book.
The word loss is proved by its paid return; no geometric amplitude
coefficient is equated to its numerical specialization. -/
private theorem prepaid_loss_book_exact
    (R : Fin 3 → MixedInverseRates) (U : NativeGridSeedCosts) :
    let B := book₀ R U
    let N := nativeRegisteredReturnLossBook n r m U.primary.loss U.primaryCount.loss
      (U.mean 0).loss (U.mean 1).loss
    (∀ i,(B.1 i).loss=N.1 i) ∧ ∀ i,(B.2 i).loss=N.2 i := by
  intro B N
  let word : Fin 2 → ℝ≥0 := fun i =>
    (prepaidGridReturn (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
      (R i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
      ((prices₀ U).det i.castSucc)).2.loss
  have wt (i:Fin 2) : word i = ((quarticFeedbackBase m d₀ i.castSucc+2:ℕ):ℝ≥0) :=
    (prepaidGridReturn_spec (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis
      (R i.castSucc).buffered (quarticFeedbackBase m d₀ i.castSucc) d₀
      ((prices₀ U).det i.castSucc)).2
  let p := U.primary.loss
  let c := U.primaryCount.loss
  let pair := fun a b : ℝ≥0 => max (0+a+b) (0+b+a)
  let both := fun a : ℝ≥0 => (0+0)+max a a
  let recost := fun (i : ℕ) (old x w : ℝ≥0) => max old ((0+(i:ℝ≥0)*c)+(0+(x+w)))
  have f₀ : (B.1 0).loss=N.1 0 := rfl
  have v₁ : (B.2 1).loss=N.2 1 := by
    change recost 2 (U.mean 0).loss (B.1 0).loss (word 0) =
      recost 2 (U.mean 0).loss (N.1 0) _
    rw [f₀,wt 0]
  have f₁ : (B.1 1).loss=N.1 1 :=
    congrArg (fun z => both (pair p z)) v₁
  have v₂ : (B.2 2).loss=N.2 2 := by
    change recost 3 (U.mean 1).loss (B.1 1).loss (word 1) =
      recost 3 (U.mean 1).loss (N.1 1) _
    rw [f₁,wt 1]
  have f₂ : (B.1 2).loss=N.1 2 :=
    congrArg₂ (fun y z => both (max (pair p z) (0+y+y))) v₁ v₂
  exact ⟨by intro i; fin_cases i; exact f₀; exact f₁; exact f₂,
    by intro i; fin_cases i; rfl; exact v₁; exact v₂⟩

/-- The Q232 physical sampler, including its determinant exponent, is
the numerical two-tier sampler on the same locked count loss. -/
theorem atomic_sampling_eq_native_registered_two_tier (offer : RegisteredAtomicTier basis) :
    atomicSampling (q:=q) j dual basis atlas geo r offer =
      nativeRegisteredTwoTierSampling n r (samplingGrade r) offer.L_cnt := by
  let c := offer.L_cnt
  let m := samplingGrade r
  let d := nativeGridFeedbackDepth n r
  let U := twoTierBaseCost n r m offer.C_prim offer.C_cnt c offer.C_mean0 offer.fee offer.hfee
  let R := offer.rawRates
  have exactInventory (x₀ x₁ P : ℝ≥0) :
      nativeGridParameterLoss (κ:=Reg) («ι»:=I) (q:=q) (M:=M) j dual basis r m
        (fun i => (R i).buffered)
        ((twoTierCost₂ (q:=q) j dual basis atlas geo r m R U x₀ x₁ P).physicalAtlasPrices
          atlas geo.window geo.closed geo.inside r m) (nativeGridCountRate I n) =
      nativeRegisteredTwoTierLoss n r m c := by
    let A := historyFineReturnBook U 0 x₀
    let B := historyFineReturnBook A 1 x₁
    let C := twoTierCost₂ (q:=q) j dual basis atlas geo r m R U x₀ x₁ P
    let p := c + ((quarticFeedbackOrder m d : ℕ) : ℝ≥0)
    let w : ℝ≥0 := ((8*(quarticFeedbackBase m d 0+3):ℕ):ℝ≥0)
    let N := nativeRegisteredReturnLossBook n r m p c 0 w
    have u := prepaid_loss_book_exact (q:=q) j dual basis atlas geo r m R U
    have a := prepaid_loss_book_exact (q:=q) j dual basis atlas geo r m R A
    have b := prepaid_loss_book_exact (q:=q) j dual basis atlas geo r m R B
    have l_A₁ : (A.mean 1).loss=w := by simp [A,historyFineReturnBook,U,twoTierBaseCost,w,m,d]
    have l_A₀ : (A.mean 0).loss=0 := by simp [A,historyFineReturnBook,U,twoTierBaseCost]
    have l_B₀ : (B.mean 0).loss=0 := by simpa [B,historyFineReturnBook] using l_A₀
    have l_B₁ : (B.mean 1).loss=w := by simpa [B,historyFineReturnBook] using l_A₁
    have base₁ := u.1 2
    have mid₁ := a.2 1
    have last₂ := b.2 2
    dsimp only at base₁ mid₁ last₂
    rw [l_A₀,l_A₁] at mid₁
    rw [l_B₀,l_B₁] at last₂
    have hC₀ : (C.mean 0).loss = max (N.2 1) (p+(N.1 2/2+1)) := by
      simp only [C,twoTierCost₂,if_pos rfl,twoTierAuxPrimaryLoss,twoTierTightLoss]
      rw [mid₁,base₁]
    have hC₁ : (C.mean 1).loss = max (N.2 2) w := by
      simp only [C,twoTierCost₂,show (1:Fin 2)≠0 by decide,if_false]
      rw [last₂]
    have paid := prepaid_loss_book_exact (q:=q) j dual basis atlas geo r m R C
    funext i
    have e := paid.1 i
    dsimp only at e
    rw [hC₀,hC₁] at e
    change ((i.val+2:ℕ):ℝ)*(c:ℝ)+(((book₀ R C).1 i).loss:ℝ) = _
    rw [e]
    rfl
  unfold atomicSampling
  try dsimp only
  apply congrArg (fun x : Fin 3 → ℝ =>
    physicalSamplingParameters n r (feedbackLossTotal Finset.univ x)
      (feedbackLossTotal_nonneg Finset.univ x))
  apply exactInventory

#print axioms atomic_sampling_eq_native_registered_two_tier

/-- The count loss is determined by the finite spectral calibration, not
by the number of selected cells or the size of the W1 velocities. -/
def calibratedCountLoss {J : Type*} [Fintype J] (n : ℕ) (dv : J → ℕ) (power : J → Pos) : ℝ≥0 :=
  (samplingGridCountRate n 1 2 dv power).loss+2

def registeredAtomicOffer
    (R : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (L B P H freq : ℝ≥0) (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee) :
    RegisteredAtomicTier basis where
  rawRates := fun i => MaterialGridKernelCosts.rates basis (R i)
  kernels := kernels
  stable := fun _ => rfl
  C_prim := max 1 B
  C_cnt := 2
  L_cnt := L
  C_mean0 := 1
  C_P := max 1 P
  C_M := max 1 H
  freq := freq
  K_slow := 1
  C_err := 1
  rawCost₀ := twoTierBaseCost n r (samplingGrade r) (max 1 B) 2 L 1 fee hfee
  γ_err := 2
  hγ := le_rfl
  fraction := fraction
  fee := fee
  hfee := hfee

theorem registered_offer_rates
    {J : Type*} [Fintype J] (dv : J → ℕ) (power : J → Pos)
    (R : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (B P H freq : ℝ≥0) (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee) :
    let k := registeredAtomicOffer basis r R kernels (calibratedCountLoss n dv power)
      B P H freq fraction fee hfee
    (∀ i, (k.rawRates i).rightInverse = (R i).rightInverse ∧
      (k.rawRates i).immersion = (R i).immersion) ∧
    1 ≤ k.C_mean0 ∧ 0 < k.C_cnt ∧ 0 < k.C_prim ∧
    (∀ slots, (samplingGridCountRate n slots 2 dv power).loss < k.L_cnt) ∧
    1 ≤ k.rawCost₀.meanMovement 2 ∧ 1 ≤ k.rawCost₀.meanError 2 := by
  intro k
  have enough (slots : ℕ) : (samplingGridCountRate n slots 2 dv power).loss < k.L_cnt := by
    change (samplingGridCountRate n 1 2 dv power).loss <
      (samplingGridCountRate n 1 2 dv power).loss+2
    exact lt_add_of_pos_right _ (by norm_num)
  exact ⟨fun _ => ⟨rfl,rfl⟩,le_rfl,show (0:ℝ≥0)<2 by norm_num,
    zero_lt_one.trans_le (le_max_left _ _),enough,
    show (1:ℝ≥0)≤3 by norm_num,show (1:ℝ≥0)≤3 by norm_num⟩

/-- A pure exponent model. Its amplitudes and absolute prices will
never be charged to a physical site. -/
def registeredOrderModel (L : ℝ≥0) : RegisteredAtomicTier basis :=
  registeredAtomicOffer basis r
    (fun _ => ⟨1,1,1,1,1,1,1,⟨1,one_pos⟩,1⟩)
    (fun _ => ⟨1,1,1⟩) L 1 1 1 1 ⟨1,one_pos⟩ 1 le_rfl

theorem registered_sampling_from_order
    (L : ℝ≥0) (offer : RegisteredAtomicTier basis) (loss : offer.L_cnt = L) :
    atomicSampling (q:=q) j dual basis atlas geo r offer =
      atomicSampling (q:=q) j dual basis atlas geo r (registeredOrderModel basis r L) :=
  atomic_sampling_loss_congr (q:=q) j dual basis atlas geo r offer _ loss

#print axioms registered_offer_rates
#print axioms registered_sampling_from_order

/-- The finite determinant test budget is paid in exactly the count
loss that was used to fix the physical sampler. Extra calibration margin
is allowed, but does not change the quoted physical sampler. -/
theorem registered_atomic_sampling_window
    {J : Type*} [Fintype J] (dv : J → ℕ) (power : J → Pos)
    (offer : RegisteredAtomicTier basis)
    (loss : calibratedCountLoss n dv power ≤ offer.L_cnt) :
    let par := atomicSampling (q:=q) j dual basis atlas geo r offer
    par.β < par.η ∧ spatialPrimaryLoss n par.β par.β ≤ 1/40 ∧
    par.β + par.β ≤ 2 * (par.β + par.η) ∧
    par.detLoss < physicalFeedbackMargin r - par.β - par.β ∧
    ∀ i : J, 12*(n:ℝ)*(par.β+par.β+par.β) <
      min (par.η-par.β) ((power i:ℝ)*par.η-2*(dv i:ℝ)*par.β) := by
  let cost := twoTierBaseCost n r (samplingGrade r) offer.C_prim offer.C_cnt
    offer.L_cnt offer.C_mean0 offer.fee offer.hfee
  have enter (x y : ℝ≥0) :
      let par := twoTierSampling (q:=q) j dual basis atlas geo r (samplingGrade r)
        offer.rawRates cost x y offer.C_P
      par.β < par.η ∧ spatialPrimaryLoss n par.β par.β ≤ 1/40 ∧
      par.β + par.β ≤ 2 * (par.β + par.η) ∧
      par.detLoss < physicalFeedbackMargin r - par.β - par.β ∧
      ∀ i : J, 12*(n:ℝ)*(par.β+par.β+par.β) <
        min (par.η-par.β) ((power i:ℝ)*par.η-2*(dv i:ℝ)*par.β) := by
    let K := twoTierCost₂ (q:=q) j dual basis atlas geo r (samplingGrade r)
      offer.rawRates cost x y offer.C_P
    have counted : (samplingGridCountRate n 1 2 dv power).loss ≤ offer.L_cnt :=
      (le_add_of_nonneg_right (show (0 : ℝ≥0)≤2 from bot_le)).trans loss
    exact nativeGridFeedbackParameters_sampling_window (κ:=Reg) («ι»:=I) (q:=q) (M:=M)
      j dual basis r (samplingGrade r) (fun i => (offer.rawRates i).buffered)
      (K.physicalAtlasPrices atlas geo.window geo.closed geo.inside r (samplingGrade r))
      (nativeGridCountRate I n) dv power
      ((samplingGridCountRate_spatial n 1 2 dv power).trans (NNReal.coe_le_coe.mpr counted))
      (fun i => (samplingGridCountRate_spectral n 1 2 dv power i).trans counted)
  unfold atomicSampling
  try dsimp only
  exact enter _ _

#print axioms registered_atomic_sampling_window

/-- Fund the original unnormalised finite cover before choosing the state.
The stored base book is updated along with the outward count field, so that
neither consumer can accidentally read the pre-funding coefficient. -/
def fundedNativeStageOneOffer (offer : RegisteredAtomicTier basis) (nativeCount : ℝ≥0) :
    RegisteredAtomicTier basis :=
  let paid := max offer.C_cnt nativeCount
  { offer with
    C_cnt := paid
    rawCost₀ := twoTierBaseCost n r (samplingGrade r) offer.C_prim paid offer.L_cnt
      offer.C_mean0 offer.fee offer.hfee }

@[simp] theorem fundedNativeStageOneOffer_rawRates
    (offer : RegisteredAtomicTier basis) (nativeCount : ℝ≥0) :
    (fundedNativeStageOneOffer basis r offer nativeCount).rawRates = offer.rawRates := rfl

/-- Extract the *same* two charged harmonic extras as `atomicSampling`.
The raised count changes absolute tariffs, not the sampling exponents. -/
def fundedNativeStageOneBook (offer : RegisteredAtomicTier basis) (nativeCount : ℝ≥0) :
    NativeGridSeedCosts :=
  let offer := fundedNativeStageOneOffer basis r offer nativeCount
  let m₀ := samplingGrade r
  let rawRates := offer.rawRates
  let C_prim := offer.C_prim
  let C_cnt := offer.C_cnt
  let L_cnt := offer.L_cnt
  let C_mean0 := offer.C_mean0
  let C_P := offer.C_P
  let freq := offer.freq
  let K_slow := offer.K_slow
  let fee := offer.fee
  let hfee := offer.hfee
  let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
  let cutsₛ := nativeGridCountRate I n
  let win := geo
  let pricesOf := fun K : NativeGridSeedCosts =>
    K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let bookOf := fun K : NativeGridSeedCosts =>
    prepaidGridBook (κ := Reg) («ι» := I) (q := q) (M := M) j dual basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
  let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
  let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
  let singleCount₀ := historyFineCellRate I n (pricesOf cost₁).primaryCount
  let src₀ := ((bookOf cost₁).1 0).positiveRate
  let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
  let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
  let middle₁ := historyFineReturnBook cost₁ 0 extra₀
  let singleCount₁ := historyFineCellRate I n (pricesOf middle₁).primaryCount
  let src₁ := ((bookOf middle₁).1 1).positiveRate
  let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
  let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
  twoTierCost₁Padded (q := q) j dual basis atlas geo r m₀ rawRates cost₁ extra₀ extra₁ C_P

theorem fundedNativeStageOneBook_sampling
    (offer : RegisteredAtomicTier basis) (nativeCount : ℝ≥0) :
    pricedGridParameters (κ:=Reg) (q:=q) j dual basis atlas geo r (samplingGrade r)
      offer.rawRates (fundedNativeStageOneBook (q:=q) j dual basis atlas geo r offer nativeCount) =
      atomicSampling (q:=q) j dual basis atlas geo r offer := by
  let funded := fundedNativeStageOneOffer basis r offer nativeCount
  calc
    _ = atomicSampling (q:=q) j dual basis atlas geo r funded := by
      dsimp only [fundedNativeStageOneBook,atomicSampling]
      exact (twoTier_same_sampling_eq (q:=q) j dual basis atlas geo r (samplingGrade r)
        funded.rawRates _ _ _ _).1
    _ = _ := atomic_sampling_loss_congr (q:=q) j dual basis atlas geo r funded offer rfl

/-- Select the concrete first quadratic book and retain its native stage-one
consumer tariffs. All data are available before a failed state is supplied. -/
theorem fundedNativeStageOneBook_receipts
    (offer : RegisteredAtomicTier basis) (nativeCount : ℝ≥0)
    (positive : 0<offer.C_prim) (floor : 2≤offer.L_cnt) :
    let m₀ := samplingGrade r
    let K := fundedNativeStageOneBook (q:=q) j dual basis atlas geo r offer nativeCount
    let par := atomicSampling (q:=q) j dual basis atlas geo r offer
    let N := quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 0
    pricedGridParameters (κ:=Reg) (q:=q) j dual basis atlas geo r m₀ offer.rawRates K = par ∧
    nativeCount≤K.primaryCount.coefficient ∧
    2≤K.primaryCount.loss ∧
    0<K.primary.coefficient ∧
    K.primaryCount.loss+(N:ℝ≥0)≤K.primary.loss ∧
    (K.meanMovement 0:ℝ)≤3 ∧ (K.meanError 0:ℝ)≤3 ∧
    (n:ℝ)*par.β≤par.η ∧ par.β≤par.η ∧
    par.η<blockExponent r/400000 := by
  intro m₀ K par N
  have countPaid : nativeCount≤K.primaryCount.coefficient := le_max_right _ _
  have enough : 2≤K.primaryCount.loss := floor
  have stageOrder : N = quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) := by
    simpa only [N,quarticFeedbackOrder] using
      (quarticFeedbackSourceOrder_values m₀ (nativeGridFeedbackDepth n r)).1
  have priceOrder : K.primaryCount.loss+(N:ℝ≥0)≤K.primary.loss := by
    rw [stageOrder]
    exact le_rfl
  refine ⟨fundedNativeStageOneBook_sampling (q:=q) j dual basis atlas geo r offer nativeCount,
    countPaid,enough,positive,priceOrder,le_rfl,le_rfl,?_⟩
  let losses := nativeRegisteredTwoTierLoss n r m₀ offer.L_cnt
  let B := feedbackLossTotal Finset.univ losses
  have bNN : 0≤B := feedbackLossTotal_nonneg Finset.univ losses
  have eq : par = physicalSamplingParameters n r B bNN :=
    atomic_sampling_eq_native_registered_two_tier (q:=q) j dual basis atlas geo r offer
  let d:=nativeGridFeedbackDepth n r
  let order:=quarticFeedbackOrder m₀ d
  have margin : physicalFeedbackMargin r≤(32/10000:ℝ) := by
    unfold physicalFeedbackMargin
    exact mul_le_of_le_one_right (by norm_num) (by linarith only [blockExponent_le r])
  have deep : (1250:ℝ)<(d:ℝ)+1 := by
    have enough := (nativeGridFeedbackDepth_spec n r).1
    change 4 < (((d+1:ℕ):ℝ)*physicalFeedbackMargin r) at enough
    have bound := enough.trans_le (mul_le_mul_of_nonneg_left margin (Nat.cast_nonneg _))
    push_cast at bound
    linarith only [bound]
  have orderPaid : (1250:ℝ)≤(order:ℝ) := by
    dsimp only [order,quarticFeedbackOrder]
    push_cast
    linarith only [deep,Nat.cast_nonneg (α:=ℝ) m₀,Nat.cast_nonneg (α:=ℝ) d]
  have loss₀ : losses 0=2*(offer.L_cnt:ℝ)+
      (((offer.L_cnt+(order:ℝ≥0))+(offer.L_cnt+(order:ℝ≥0)):ℝ≥0):ℝ) := by
    simp only [losses,nativeRegisteredTwoTierLoss,nativeRegisteredReturnLossBook,Fin.val_zero,
      zero_add,add_zero,max_self,Matrix.cons_val_zero,Nat.cast_ofNat,order,d]
  have wordPaid : (order:ℝ)≤losses 0 := by
    rw [loss₀]
    push_cast
    linarith only [offer.L_cnt.property,Nat.cast_nonneg (α:=ℝ) order]
  have paid : (1250:ℝ)≤B :=
    orderPaid.trans (wordPaid.trans (feedbackLossTotal_term Finset.univ losses (Finset.mem_univ _)))
  have den := physicalSamplingParameters_balance n r B bNN
  have enoughDim : (n:ℝ)≤feedbackSamplingDenominator n B := by
    have high := (feedbackSamplingDenominator_bounds n bNN).2.1
    linarith only [high,Nat.cast_nonneg (α:=ℝ) n]
  rw [eq]
  refine ⟨(mul_le_mul_of_nonneg_right enoughDim (physicalSamplingParameters n r B bNN).beta_pos.le).trans den.symm,
    (physicalSamplingParameters_separated n r B bNN).le,?_⟩
  have high : (400000:ℝ)<320*(1+B) := by linarith only [paid]
  have eta := feedbackSamplingEta_block n r B
  exact eta.trans_lt (div_lt_div_of_pos_left (blockExponent_pos r) (by norm_num) high)

#print axioms fundedNativeStageOneBook_sampling
#print axioms fundedNativeStageOneBook_receipts

end AtomicOrder

end CriticalEmbedding.Feedback.RegisteredAtomicBridge
end
