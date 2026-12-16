import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Convergence.PhysicalReturnedVelocityTables
import CriticalEmbedding.Convergence.PhysicalPrimaryVelocityTables

/-! Buy the physical atlas partition and returning chart prices at the
three feedback orders, before electing the shared beta and eta. The stage
below then uses the precise finite cardinal grid of the material cells,
the same lower positions, and the same two stress rows. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

/-- The three coefficients refer to the fixed cube and original atlas
partition at the actual receiving source orders. Their h-loss is zero. -/
def NativeGridSeedCosts.withPhysicalMasks (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (r m : ℕ) : NativeGridSeedCosts :=
  { K with
    mask := fun i ↦ ForcingSeedRate.fixed
      (carrierObservationCutoffPrice A (quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) i)) }

/-- Fixed determinant buffering, observed-coordinate tariffs and physical
cardinal masks are installed before the parameter selection reads K. -/
def NativeGridSeedCosts.physicalAtlasPrices (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ a, IsClosed (window a)) (inside : ∀ a, window a ⊆ (A.chart a).source)
    (r m : ℕ) : NativeGridSeedCosts :=
  (K.buffered.withReturnedAtlas A window closed inside m (nativeGridFeedbackDepth n r)).withPhysicalMasks A r m

theorem NativeGridSeedCosts.physicalAtlasPrices_spec (K : NativeGridSeedCosts) (L : Site) (r m : ℕ) :
    let d := nativeGridFeedbackDepth n r
    let Q := K.physicalAtlasPrices L.atlas L.window L.closed L.inside r m
    (∀ i, Q.mask i = ForcingSeedRate.fixed (carrierObservationCutoffPrice L.atlas (quarticFeedbackSourceOrder m d i))) ∧
    (∀ i, (Q.det i:ℝ) = 2*(K.det i:ℝ)) ∧ ∀ i : Fin 2, ∀ k : Fin 3,
      let N := quarticFeedbackSourceOrder m d k
      returnedVelocityChartPrice (L.atlas.returnedVelocityTransition L.window L.closed L.inside N) N ≤ Q.chart i :=
  ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun _ k ↦ returnedVelocityAtlasBudget_covers L m (nativeGridFeedbackDepth n r) k⟩

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)

/-- Early parameter election from the actual installed coefficients.
No late grid, source chart origin, determinant reading or h occurs in
this scalar choice. -/
def pricedGridParameters (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) : PhysicalFeedbackParameters n r :=
  nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m
    (fun i ↦ (rates i).buffered) (raw.physicalAtlasPrices A windows.window windows.closed windows.inside r m)
    (nativeGridCountRate «ι» n)

/-- A numerical early loss book expressed as sums and two maxima,
independently of the real atlas coefficients of the priced book. -/
private theorem nativeRegisteredReturnLossBook_scalar (n r m:ℕ) (p c a b:ℝ≥0) :
    let d:=nativeGridFeedbackDepth n r
    let g₀:ℝ≥0:=((quarticFeedbackBase m d 0+2:ℕ):ℝ≥0)
    let g₁:ℝ≥0:=((quarticFeedbackBase m d 1+2:ℕ):ℝ≥0)
    let y:=max a (2*c+(p+p+g₀))
    let z:=max b (3*c+(p+y+g₁))
    nativeRegisteredReturnLossBook n r m p c a b =
      (![p+p,p+y,max (p+z) (y+y)],![p,y,z]) := by
  intro d g₀ g₁ y z
  simp [nativeRegisteredReturnLossBook,d,g₀,g₁,y,z,add_assoc,add_left_comm,add_comm]

private def nativeRegisteredLossInvoice (count:ℝ≥0) (word:Fin 3→ℝ≥0) : Fin 3→ℝ :=
  fun i=>((i.val+2:ℕ):ℝ)*(count:ℝ)+(word i:ℝ)

private theorem nativeRegisteredLossInvoice_total (count:ℝ≥0) (word:Fin 3→ℝ≥0) :
    feedbackLossTotal Finset.univ (nativeRegisteredLossInvoice count word) =
      9*(count:ℝ)+(word 0:ℝ)+(word 1:ℝ)+(word 2:ℝ) := by
  have nonneg (i:Fin 3) : 0≤nativeRegisteredLossInvoice count word i := by
    dsimp only [nativeRegisteredLossInvoice]
    positivity
  unfold feedbackLossTotal
  rw [Fin.sum_univ_three, max_eq_right (nonneg 0), max_eq_right (nonneg 1), max_eq_right (nonneg 2)]
  change (2*(count:ℝ)+(word 0:ℝ))+(3*(count:ℝ)+(word 1:ℝ))+
    (4*(count:ℝ)+(word 2:ℝ))=_
  ring

/-- There is a concrete first-book padding before the actual atlas or
physical return is chosen. It equalizes the same *total* loss, not the
three individual word prices; the first two words retain their base rows. -/
theorem exists_native_registered_first_padding (n r m:ℕ) (c:ℝ≥0) :
    let d:=nativeGridFeedbackDepth n r
    let p:=c+((quarticFeedbackOrder m d:ℕ):ℝ≥0)
    ∃ pad:ℝ≥0,
      ((8*(quarticFeedbackBase m d 0+3):ℕ):ℝ≥0)≤pad ∧
      feedbackLossTotal Finset.univ
        (nativeRegisteredLossInvoice c (nativeRegisteredReturnLossBook n r m p c 0 pad).1) =
        feedbackLossTotal Finset.univ (nativeRegisteredTwoTierLoss n r m c) := by
  intro d p
  let w:ℝ≥0:=((8*(quarticFeedbackBase m d 0+3):ℕ):ℝ≥0)
  let j₀:ℝ≥0:=((quarticFeedbackBase m d 0+2:ℕ):ℝ≥0)
  let j₁:ℝ≥0:=((quarticFeedbackBase m d 1+2:ℕ):ℝ≥0)
  let y:ℝ≥0:=2*c+(p+p+j₀)
  let z:ℝ≥0:=max w (3*c+(p+y+j₁))
  let y':ℝ≥0:=max y (p+(max (p+z) (y+y)/2+1))
  let z':ℝ≥0:=max (max z w) (3*c+(p+y'+j₁))
  let top:ℝ≥0:=max (p+z') (y'+y')
  let pad:ℝ≥0:=(y'-y)+(top-p)
  have firstBook : nativeRegisteredReturnLossBook n r m p c 0 w =
      (![p+p,p+y,max (p+z) (y+y)],![p,y,z]) := by
    simpa only [d,j₀,j₁,y,z,max_eq_right (zero_le (2*c+(p+p+j₀)))]
      using nativeRegisteredReturnLossBook_scalar n r m p c 0 w
  have yInc : y≤y' := le_max_left _ _
  have lastBook : nativeRegisteredReturnLossBook n r m p c y' (max z w) =
      (![p+p,p+y',top],![p,y',z']) := by
    simpa only [d,j₀,j₁,y,z',top,max_eq_left yInc] using
      nativeRegisteredReturnLossBook_scalar n r m p c y' (max z w)
  have topBound : p≤top:=(le_add_of_nonneg_right (zero_le z')).trans (le_max_left _ _)
  have topEq : p+(top-p)=top := add_tsub_cancel_of_le topBound
  have topPad : top≤p+pad := calc
    top=p+(top-p):=topEq.symm
    _≤p+pad:=add_le_add_left (le_add_of_nonneg_left (zero_le (y'-y))) p
  have zInc : z≤z' := (le_max_left _ _).trans (le_max_left _ _)
  have below : z'≤top-p := by
    apply (add_le_add_iff_left p).mp
    rw [topEq]
    exact le_max_left _ _
  have fits : z≤pad := zInc.trans (below.trans (le_add_of_nonneg_left (zero_le _)))
  have padBound : 3*c+(p+y+j₁)≤pad := (le_max_right _ _).trans fits
  have twoY : y+y≤p+pad :=
    (add_le_add yInc yInc).trans ((le_max_right _ _).trans topPad)
  have padBook : nativeRegisteredReturnLossBook n r m p c 0 pad =
      (![p+p,p+y,p+pad],![p,y,pad]) := by
    simpa only [d,j₀,j₁,y,max_eq_right (zero_le (2*c+(p+p+j₀))),
      max_eq_left padBound,max_eq_left twoY]
      using nativeRegisteredReturnLossBook_scalar n r m p c 0 pad
  have invoice :
      nativeRegisteredTwoTierLoss n r m c=nativeRegisteredLossInvoice c ![p+p,p+y',top] := by
    let B:=nativeRegisteredReturnLossBook n r m p c 0 w
    change nativeRegisteredLossInvoice c
      (nativeRegisteredReturnLossBook n r m p c
        (max (B.2 1) (p+(B.1 2/2+1))) (max (B.2 2) w)).1=_
    rw [show B= _ from firstBook]
    change nativeRegisteredLossInvoice c
      (nativeRegisteredReturnLossBook n r m p c y' (max z w)).1=_
    rw [lastBook]
  refine ⟨pad,(le_max_left _ _).trans fits,?_⟩
  rw [padBook,invoice,nativeRegisteredLossInvoice_total,nativeRegisteredLossInvoice_total]
  change 9*(c:ℝ)+((p+p:ℝ≥0):ℝ)+((p+y:ℝ≥0):ℝ)+((p+pad:ℝ≥0):ℝ)=
    9*(c:ℝ)+((p+p:ℝ≥0):ℝ)+((p+y':ℝ≥0):ℝ)+(top:ℝ)
  have yEq : y+(y'-y)=y':=add_tsub_cancel_of_le yInc
  have costSum : y+(p+pad)=y'+top := calc
    _=(y+(y'-y))+(p+(top-p)) := by dsimp only [pad]; ring
    _=_:=by rw [yEq,topEq]
  have realSum := congrArg (fun v:ℝ≥0=>(v:ℝ)) costSum
  push_cast at realSum ⊢
  linarith only [realSum]

/-- The first native quadratic tariff is funded once. The native geometry
uses the same numerical exponents as the unified later return, with the
original mean, mask, and determinant types. -/
def nativeFundedFirstSplitBook (n r m:ℕ) (primary nativeCount countLoss mean:ℝ≥0)
    (det:ℝ) (detOne:1≤det) : NativeGridSeedCosts where
  mask := fun _=>ForcingSeedRate.fixed 1
  primary := ⟨primary,countLoss+((quarticFeedbackOrder m (nativeGridFeedbackDepth n r):ℕ):ℝ≥0)⟩
  primaryCount := ⟨max 2 nativeCount,countLoss⟩
  mean := fun i=>if i=0 then ⟨mean,0⟩ else ⟨1,(exists_native_registered_first_padding n r m countLoss).choose⟩
  chart := fun _=>1
  determinant := fun _=>⟨2*det,by linarith only [detOne]⟩
  meanMovement := fun _=>3
  meanError := fun _=>3

private theorem nativeActualPrepaidLossBook
    (A:BufferedScalarAtlas «ι» n M) (win:MixedPriceGeometry A)
    (r m:ℕ) (R:Fin 3→MixedInverseRates) (U:NativeGridSeedCosts) :
    let d:=nativeGridFeedbackDepth n r
    let P:=U.physicalAtlasPrices A win.window win.closed win.inside r m
    let R':=fun i:Fin 3=>(R i).buffered
    let B:=prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R' P (nativeGridCountRate «ι» n)
    let N := nativeRegisteredReturnLossBook n r m U.primary.loss U.primaryCount.loss
      (U.mean 0).loss (U.mean 1).loss
    (∀ i,(B.1 i).loss=N.1 i) ∧ ∀ i,(B.2 i).loss=N.2 i := by
  intro d P R' B N
  let word : Fin 2 → ℝ≥0 := fun i =>
    (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
      (R i.castSucc).buffered (quarticFeedbackBase m d i.castSucc ) d
      (P.det i.castSucc)).2.loss
  have wt (i:Fin 2) : word i = ((quarticFeedbackBase m d i.castSucc+2:ℕ):ℝ≥0) :=
    (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
      (R i.castSucc).buffered (quarticFeedbackBase m d i.castSucc ) d
      (P.det i.castSucc)).2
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

/-- The root reads the same numerical sampler from the actual first split
book. Changing an absolute rate, the chart constants, or the funded count
coefficient cannot change a previously installed physical width. -/
theorem pricedGridParameters_nativeFundedFirstSplitBook
    (A:BufferedScalarAtlas «ι» n M) (win:MixedPriceGeometry A)
    (r m:ℕ) (rates:Fin 3→MixedInverseRates) (primary nativeCount countLoss mean:ℝ≥0)
    (det:ℝ) (detOne:1≤det) :
    pricedGridParameters (κ:=κ) (q:=q) j β basis A win r m rates
        (nativeFundedFirstSplitBook n r m primary nativeCount countLoss mean det detOne) =
      nativeRegisteredTwoTierSampling n r m countLoss := by
  let K:=nativeFundedFirstSplitBook n r m primary nativeCount countLoss mean det detOne
  let P:=K.physicalAtlasPrices A win.window win.closed win.inside r m
  let rates' := fun i:Fin 3=>(rates i).buffered
  let count:=nativeGridCountRate «ι» n
  have book := nativeActualPrepaidLossBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis A win r m rates K
  have inventory : nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rates' P count =
      nativeRegisteredLossInvoice countLoss
        (nativeRegisteredReturnLossBook n r m (countLoss+((quarticFeedbackOrder m (nativeGridFeedbackDepth n r):ℕ):ℝ≥0))
          countLoss 0 (exists_native_registered_first_padding n r m countLoss).choose).1 := by
    funext i
    change ((i.val+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ)+
      (((prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m
        (nativeGridFeedbackDepth n r) rates' P count).1 i).loss:ℝ)=_
    rw [book.1 i] <;> rfl
  have total := (exists_native_registered_first_padding n r m countLoss).choose_spec.2
  unfold pricedGridParameters nativeGridFeedbackParameters nativeRegisteredTwoTierSampling
  dsimp only
  apply congrArg (fun x : {p:ℝ//0≤p} => physicalSamplingParameters n r x.val x.property)
  apply Subtype.ext
  exact (congrArg (feedbackLossTotal Finset.univ) inventory).trans total

#print axioms pricedGridParameters_nativeFundedFirstSplitBook

/-- The stage-one profile recurrence reads the already paid angular
contraction. Its strict angle cap follows from the genuine feedback depth,
not a newly imposed lower bound on the room coefficient. -/
theorem nativeRegisteredTwoTierAngularBounds (n r m:ℕ) (countLoss:ℝ≥0) :
    let par:=nativeRegisteredTwoTierSampling n r m countLoss
    (n:ℝ)*par.β≤par.η ∧ par.β≤par.η ∧ par.η<blockExponent r/400000 ∧
      ∀ J≤quarticFeedbackOrder m (nativeGridFeedbackDepth n r),(J:ℝ)*par.β≤par.η/128 := by
  intro par
  let d:=nativeGridFeedbackDepth n r
  let order:=quarticFeedbackOrder m d
  let losses:=nativeRegisteredTwoTierLoss n r m countLoss
  let B:=feedbackLossTotal Finset.univ losses
  have bNN:0≤B:=feedbackLossTotal_nonneg Finset.univ losses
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
    linarith only [deep,(Nat.cast_nonneg m:0≤(m:ℝ)),(Nat.cast_nonneg d:0≤(d:ℝ))]
  have loss₀ : losses 0=2*(countLoss:ℝ)+
      (((countLoss+(order:ℝ≥0))+(countLoss+(order:ℝ≥0)):ℝ≥0):ℝ) := by
    simp only [losses,nativeRegisteredTwoTierLoss,nativeRegisteredReturnLossBook,Fin.val_zero,
      zero_add,add_zero,max_self,Matrix.cons_val_zero,Nat.cast_ofNat,order,d]
  have wordPaid : (order:ℝ)≤losses 0 := by
    rw [loss₀]
    push_cast
    linarith only [countLoss.property,(Nat.cast_nonneg order:0≤(order:ℝ))]
  have orderCharge : (order:ℝ)≤B :=
    wordPaid.trans (feedbackLossTotal_term Finset.univ losses (Finset.mem_univ _))
  have paid : (1250:ℝ)≤B := orderPaid.trans orderCharge
  have den := physicalSamplingParameters_balance n r B bNN
  have enoughDim : (n:ℝ)≤feedbackSamplingDenominator n B := by
    have high := (feedbackSamplingDenominator_bounds n bNN).2.1
    linarith only [high,(Nat.cast_nonneg n:0≤(n:ℝ))]
  change (n:ℝ)*(physicalSamplingParameters n r B bNN).β≤_ ∧ _∧_∧_
  refine ⟨(mul_le_mul_of_nonneg_right enoughDim (physicalSamplingParameters n r B bNN).beta_pos.le).trans den.symm,
    (physicalSamplingParameters_separated n r B bNN).le,?_,?_⟩
  · have high : (400000:ℝ)<320*(1+B) := by linarith only [paid]
    have eta := feedbackSamplingEta_block n r B
    exact eta.trans_lt (div_lt_div_of_pos_left (blockExponent_pos r) (by norm_num) high)
  · intro J hJ
    have jB : (J:ℝ)≤B := (show (J:ℝ)≤(order:ℝ) by exact_mod_cast hJ).trans orderCharge
    have jden : 128*(J:ℝ)≤feedbackSamplingDenominator n B := by
      calc
        _≤128*(1+B):=by linarith only [jB]
        _≤_:=by
          unfold feedbackSamplingDenominator
          nlinarith only [(Nat.cast_nonneg n:0≤(n:ℝ)),mul_nonneg (Nat.cast_nonneg n) bNN]
    have sold := mul_le_mul_of_nonneg_right jden (physicalSamplingParameters n r B bNN).beta_pos.le
    have bound : (J:ℝ)*par.β*128 ≤ par.η := by
      change (J:ℝ)*(physicalSamplingParameters n r B bNN).β*128 ≤
        (physicalSamplingParameters n r B bNN).η
      rw [den]
      nlinarith only [sold]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mpr bound

#print axioms nativeRegisteredTwoTierAngularBounds

/-- Buy the low geometric fraction of the grid and both unit gains
under a single positive amplitude cap, with the newly selected rates. -/
def pricedGridAmplitudeCap (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos) : ℝ :=
  min (physicalFeedbackEntryCap r (fraction:ℝ)⁻¹ 1)
    (prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m (nativeGridFeedbackDepth n r)
      (fun i ↦ (rates i).buffered) (raw.physicalAtlasPrices A windows.window windows.closed windows.inside r m))

theorem pricedGridAmplitudeCap_spec (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos) :
    let val := pricedGridAmplitudeCap (κ := κ) (q := q) j β basis A windows r m rates raw fraction
    let d := nativeGridFeedbackDepth n r
    let Q := raw.physicalAtlasPrices A windows.window windows.closed windows.inside r m
    0 < val ∧ val < 1 ∧ val ≤ physicalFeedbackEntryCap r (fraction:ℝ)⁻¹ 1 ∧
      val ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d (fun i ↦ (rates i).buffered) Q := by
  intro val d Q
  have grid := physicalFeedbackEntryCap_spec (r := r) (inv_pos.mpr fraction.property) (le_refl (1:ℝ))
  have word := prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d (fun i ↦ (rates i).buffered) Q
  exact ⟨lt_min grid.1 word.1,(min_le_left _ _).trans_lt grid.2.1,min_le_left _ _,min_le_right _ _⟩

/-- A single early cap pays the normalized fourth source of any actual
velocity tables carrying the three rates from this same physical book.
The cap also retains the original grid and unit-inverse entry conditions. -/
theorem exists_priced_normalized_fourth_source_cap
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (fraction : Pos) (N : ℕ) (target : ℝ) (htarget : 0 < target) :
    let cost := raw.physicalAtlasPrices A windows.window windows.closed windows.inside r m
    let d := nativeGridFeedbackDepth n r
    let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d
      (fun i ↦ (rates i).buffered) cost (nativeGridCountRate «ι» n)
    let P := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates raw
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧
      cap ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j β basis A windows r m rates raw fraction ∧
      ∀ h : ℝ, 0 < h → h ≤ cap →
      ∀ (W₀ W₁ W₂ : QuarticWeight n M)
        (p₀ : WeightCarrierTable W₀) (p₁ : WeightCarrierTable W₁) (p₂ : WeightCarrierTable W₂)
        (k₀ : LiftedWeightCarriers p₀ Row) (k₁ : LiftedWeightCarriers p₁ Row)
        (k₂ : LiftedWeightCarriers p₂ Row) (ob : OpenPartialHomeomorph M X)
        (ell : Pos) (O K : Set X), IsOpen O → K ⊆ O →
      ∀ (a₀ : Option (Fin W₀.count) → ℝ) (a₁ : Option (Fin W₁.count) → ℝ)
        (a₂ : Option (Fin W₂.count) → ℝ),
        FullVelocityJetTable p₀ ob N ell O K a₀ →
        FullVelocityJetTable p₁ ob N ell O K a₁ →
        FullVelocityJetTable p₂ ob N ell O K a₂ →
        (book.2 0).Pays h (h^(blockExponent r+2*P.β)) (P.β+P.η) 0 (∑ l, a₀ l) →
        (book.2 1).Pays h (h^(blockExponent r+2*P.β)) (P.β+P.η) 1 (∑ l, a₁ l) →
        (book.2 2).Pays h (h^(blockExponent r+2*P.β)) (P.β+P.η) 2 (∑ l, a₂ l) →
        ForcingJet N ell O K
          (((h^blockExponent r)^(-3:ℝ)*h^(-(blockExponent r/32)))⁻¹ •
            fun z ↦ (quarticIntegerBinary k₀ k₁ k₂ ob z 0 2).1) target := by
  intro cost d book P
  let fee := quarticGramSeedRate N (book.2 0) (book.2 1) (book.2 2) 2
  let gain := blockExponent r/32-(fee.loss:ℝ)*(P.β+P.η)-6*P.β
  have reserve : (fee.loss:ℝ)*(P.β+P.η)+6*P.β < blockExponent r/64 :=
    nativeGridFeedbackParameters_fourth_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m (fun i ↦ (rates i).buffered) cost (nativeGridCountRate «ι» n) N
  have positive : 0 < gain := by
    dsimp only [gain]
    linarith only [reserve, blockExponent_pos r]
  let entry := fixedSourceThreshold (fee.coefficient:ℝ) gain target
  have numeric := fixedSourceThreshold_spec fee.coefficient.property positive htarget
  have grid := pricedGridAmplitudeCap_spec (κ := κ) (q := q) j β basis
    A windows r m rates raw fraction
  refine ⟨min entry (pricedGridAmplitudeCap (κ := κ) (q := q) j β basis
    A windows r m rates raw fraction), lt_min numeric.1 grid.1,
    (min_le_left _ _).trans_lt numeric.2.1, min_le_right _ _, ?_⟩
  intro h hh hc W₀ W₁ W₂ p₀ p₁ p₂ k₀ k₁ k₂ ob ell O K ho hk
    a₀ a₁ a₂ j₀ j₁ j₂ paid₀ paid₁ paid₂
  have entryBound : h ≤ entry := hc.trans (min_le_left _ _)
  have small : h ≤ 1 := entryBound.trans numeric.2.1.le
  have jet := normalized_fourth_seed_fee k₀ k₁ k₂ ob N ell O K ho hk a₀ a₁ a₂
    (book.2 0) (book.2 1) (book.2 2) (e := blockExponent r)
    (x := blockExponent r+2*P.β) hh small (add_nonneg P.beta_pos.le P.eta_pos.le)
    j₀ j₁ j₂ paid₀ paid₁ paid₂
  apply jet.increase
  change (fee.coefficient:ℝ)*h^(blockExponent r/32-(fee.loss:ℝ)*(P.β+P.η)-
    3*((blockExponent r+2*P.β)-blockExponent r)) ≤ target
  rw [show blockExponent r/32-(fee.loss:ℝ)*(P.β+P.η)-
    3*((blockExponent r+2*P.β)-blockExponent r) = gain by dsimp only [gain]; ring]
  simpa only [one_mul,pow_one,mul_comm] using
    numeric.2.2 h 1 hh entryBound zero_lt_one le_rfl 1 le_rfl
      (fee.coefficient:ℝ) fee.coefficient.property le_rfl

/-- The actual power radius pays any fixed positive tube allowance in both
physical width bands. This cap keeps the original grid purchase and changes
neither the early sampling parameters nor a subsequently selected field. -/
theorem exists_priced_grid_radius_cap
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (fraction : Pos) (flight : ℝ) (positive : 0 < flight) :
    let P := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates raw
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧
      cap ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j β basis A windows r m rates raw fraction ∧
      ∀ h : ℝ, 0 < h → h ≤ cap → ∀ x : ℝ,
        (x = blockExponent r ∨ x = blockExponent r+2*P.β) →
        Real.sqrt (h^x) / h^P.β ≤ flight := by
  intro P
  let gain := blockExponent r/2-P.β
  have gain_pos : 0 < gain := by
    dsimp only [gain]
    linarith only [P.fine_width, blockExponent_pos r]
  let entry := fixedSourceThreshold 1 gain flight
  have numeric := fixedSourceThreshold_spec (K := (1:ℝ)) zero_le_one gain_pos positive
  have grid := pricedGridAmplitudeCap_spec (κ := κ) (q := q) j β basis
    A windows r m rates raw fraction
  refine ⟨min entry (pricedGridAmplitudeCap (κ := κ) (q := q) j β basis
    A windows r m rates raw fraction),lt_min numeric.1 grid.1,
    (min_le_left _ _).trans_lt numeric.2.1,min_le_right _ _,?_⟩
  intro h hh hc x band
  have below : h ≤ entry := hc.trans (min_le_left _ _)
  have small : h ≤ 1 := below.trans numeric.2.1.le
  have paid : h^gain ≤ flight := by
    simpa only [one_mul,pow_one,mul_one] using
      numeric.2.2 h 1 hh below zero_lt_one le_rfl 1 le_rfl 1 zero_le_one le_rfl
  have exponent : blockExponent r ≤ x := by
    rcases band with equal | equal
    · exact equal.ge
    · rw [equal]
      linarith only [P.beta_pos]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le, ← Real.rpow_sub hh,
    show x * (1 / 2 : ℝ) = x / 2 by ring]
  exact (Real.rpow_le_rpow_of_exponent_ge hh small
    (show gain ≤ x/2-P.β by dsimp only [gain]; linarith only [exponent])).trans paid

/-- Use the same early P in the grid spacing of an attained standard
state. The finite cardinal truncation is chosen only after that spacing,
without changing the early prices. -/
theorem exists_priced_grid_spacing {A : BufferedScalarAtlas «ι» n M} (windows : MixedPriceGeometry A)
    {c : «ι» → X} {s : Pos} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
    {metric : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)} {Fstar : M → Y} {σ : ℝ}
    {r : ℕ} (m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (fraction : Pos) (fraction1 : (fraction:ℝ) ≤ 1) (p : PhysicalIterationState (n := n) (M := M))
    (standard : PhysicalIterationStandard A c s hs blocks metric Fstar σ r p) (exp : (blocks r).ε = blockExponent r/2048)
    (cap : p.amplitude ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j β basis A windows r m rates raw fraction)
    (o : «ι» → X) :
    let P := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates raw
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing p.amplitude p.width (blocks r).ε P.detLoss fraction ∧ (b:ℝ) ≤ 1 ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (p.amplitude^y) ≤ b) ∧
      (∀ C Δ : ℝ, p.amplitude^P.detLoss ≤ C*Δ →
        (b:ℝ) ≤ (fraction:ℝ)*(p.width*p.amplitude^(blocks r).ε)*(C*Δ)) ∧
      ∃ box : Finset (Fin n → ℤ), ∀ a x, x ∈ tsupport (A.part a) →
        gridCardinalStencil (nativeChart (A.nativeCharts c s a) (o a) b x) ⊆ box := by
  intro P
  have limits := pricedGridAmplitudeCap_spec (κ := κ) (q := q) j β basis A windows r m rates raw fraction
  let base := p.width * p.amplitude ^ (blocks r).ε
  let d := p.amplitude ^ P.detLoss
  have basePos : 0 < base := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have dPos : 0 < d := Real.rpow_pos_of_pos p.positive _
  have hε : 0 ≤ (blocks r).ε := by
    rw [exp]
    exact div_nonneg (blockExponent_pos r).le (by norm_num)
  have baseSmall : base ≤ 1 := mul_le_one₀ p.width_le_one (Real.rpow_nonneg p.positive.le _)
    (Real.rpow_le_one p.positive.le p.small.le hε)
  have dSmall : d ≤ 1 := Real.rpow_le_one p.positive.le p.small.le
    (add_nonneg P.eta_pos.le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) P.beta_pos.le))
  let b : Pos := ⟨(fraction:ℝ) * base * d, mul_pos (mul_pos fraction.2 basePos) dPos⟩
  have small : (b:ℝ) ≤ 1 := mul_le_one₀ (mul_le_one₀ fraction1 basePos.le baseSmall) dPos.le dSmall
  refine ⟨b,rfl,small,?_,fun _ _ bound ↦
    mul_le_mul_of_nonneg_left bound (mul_nonneg fraction.2.le basePos.le),
    exists_gridStencil_truncation A c s o b⟩
  intro y kind
  have reserve : p.amplitude ^ P.detLoss ≤ (fraction:ℝ)⁻¹ * ((fraction:ℝ) * d) := by
    exact le_of_eq (by rw [← mul_assoc, inv_mul_cancel₀ fraction.2.ne', one_mul])
  have bands := PhysicalIterationStandard.feedback_windows standard exp P
    (x := y) (inv_pos.mpr fraction.2) reserve kind
  have paid := ((physicalFeedbackEntryCap_spec (r := r) (inv_pos.mpr fraction.2)
    (le_refl (1:ℝ))).2.2 _ p.positive (cap.trans limits.2.2.1)).2
  have size : Real.sqrt (p.amplitude ^ y) ≤ base * ((fraction:ℝ) * d) :=
    (div_le_one (mul_pos basePos (mul_pos fraction.2 dPos))).mp (bands.2.2.2.2.2.2.2.1.trans paid)
  exact size.trans_eq (by change base * ((fraction:ℝ) * d) = (fraction:ℝ) * base * d; ring)

section Material
variable (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "Lᵖ" => site.withMaterialPhases phase wave
local notation "dᵖ" => nativeGridFeedbackDepth n r
local notation "Qᵖ" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "Rᵖ" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "Pᵖ" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m Rᵖ Qᵖ (nativeGridCountRate «ι» n)
local notation "τᵖ" => ((Pᵖ).β+(Pᵖ).η)
local notation "bookᵖ" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m dᵖ Rᵖ Qᵖ (nativeGridCountRate «ι» n)
local notation "capᵖ" => prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵖ Rᵖ Qᵖ
variable (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
  (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
local notation "Iᵖ" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
local notation "πᵖ" => physicalGridPartition site.atlas site.center site.scale o b box enough
local notation "baseᵖ" => (fun a : Iᵖ ↦ a.val.1)
local notation "bodyᵖ" => (fun a : Iᵖ ↦ physicalGridSourceBody site.atlas site.center site.scale o b a.val.1 a.val.2)
local notation "searchᵖ" => (fun a : Iᵖ ↦ nativeGridPaletteWindow Lᵖ o b a.val.1 a.val.2)
variable (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "gradeᵖ" => quarticFeedbackBase m dᵖ i
local notation "Nᵖ" => quarticFeedbackSourceOrder m dᵖ i
local notation "cᵖ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵖ Rᵖ Qᵖ (nativeGridCountRate «ι» n) Pᵖ i
local notation "feesᵖ" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (Rᵖ i) gradeᵖ dᵖ
local notation "paletteᵖ" => (fun a : Iᵖ ↦ fourierCellPrimaryPalette Lᵖ U cover a.val.1 (searchᵖ a))
local notation "selectedᵖ" => (fun a : Iᵖ ↦ selectedReturnWordSet (paletteᵖ a) (i.val+2) (bodyᵖ a) ((Lᵖ).forcing U V Z i a.val.1))

set_option maxHeartbeats 2800000 in
/-- Select the material grid before asking for its two genuine mean
errors. Then construct the full stage with the previously constructed
primary and returned-weight windows. The selected cut/label pairs keep
their original material exponents, determinant floors and symbols,
which the next stage needs to read its lower weights. -/
theorem exists_priced_material_grid_stage_with_mean
    (priorV : 1 ≤ i.val → (Lᵖ).uses V ((Lᵖ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (Lᵖ).uses Z ((Lᵖ).forcing U V U 1))
    (patch : ∀ a : Iᵖ, Row → MaterialWordPatch Lᵖ j a.val.1 F q)
    (material : ∀ a l, l ∈ selectedᵖ a →
      ((patch a l).atGridMask o b a.val.2).Measured β basis (rawRates i) Nᵖ l)
    (kind : ∀ a l, l ∈ selectedᵖ a →
      (patch a l).exponent = blockExponent r ∨ (patch a l).exponent = blockExponent r+2*(Pᵖ).β)
    (floor : ∀ a l, l ∈ selectedᵖ a → site.amplitude^(Pᵖ).detLoss ≤ (rawCost.det i:ℝ)*(patch a l).determinant)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pᵖ).β →
      Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r+2*(Pᵖ).β) (amplitudeCap : site.amplitude ≤ capᵖ)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τᵖ)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (lower : ∀ (a : «ι») (y : ℝ), (y = blockExponent r ∨ y = blockExponent r+2*(Pᵖ).β) →
      ∀ z ∈ (Lᵖ).obs a,
      let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (Lᵖ).observedVelocityWindow U a Nᵖ ell ((bookᵖ).2 0) τᵖ 0 z ∧
      (1 ≤ i.val → (Lᵖ).observedVelocityWindow V a Nᵖ ell ((bookᵖ).2 1) τᵖ 1 z) ∧
      (2 ≤ i.val → (Lᵖ).observedVelocityWindow Z a Nᵖ ell ((bookᵖ).2 2) τᵖ 2 z)) :
    ∃ grid : MixedFourierCells (Cut := Iᵖ) (S := S) (F := F) (q := q) Lᵖ U V Z i,
      grid.origin = baseᵖ ∧ grid.palette = paletteᵖ ∧ grid.window = bodyᵖ ∧ grid.partition = πᵖ ∧
      ∀ (nMean : ℕ) (means : Fin nMean → QuarticMeanField n M)
        (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ),
      (∀ a z, z ∈ (Lᵖ).obs a →
        meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((Lᵖ).chart a).symm : X → M))
          z gradeᵖ (Lᵖ).δ ≤ meanValue a z) →
      grid.RemainingMeanErrors site phase wave U V Z i j dᵖ gradeᵖ (feesᵖ).1 (feesᵖ).2
        ((Lᵖ).transition gradeᵖ) (Lᵖ).δ meanValue meanError (Lᵖ).slope Finset.univ means →
      (∀ a z, z ∈ (Lᵖ).obs a → (Real.sqrt site.amplitude)^(i.succ.val+1)*meanValue a z ≤
        (rawCost.meanMovement i:ℝ)*(site.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*(Lᵖ).δ^(-3*(i.succ.val:ℝ)/2))) →
      (∀ a z, z ∈ (Lᵖ).obs a → ∀ k ≤ gradeᵖ, (Real.sqrt site.amplitude)^(i.succ.val+1)*meanError a z k ≤
        (rawCost.meanError i:ℝ)*site.amplitude^(2+1/8:ℝ)) →
      ∃ step : MixedStageInput (Cut := Iᵖ) (q := q) j β basis Lᵖ (Rᵖ i) cᵖ gradeᵖ dᵖ U V Z i cover,
        (finiteNormalMean Finset.univ step.summands).field = (finiteNormalMean Finset.univ means).field ∧
        ∀ a, let «D» := step.words a
        («D».exponent = blockExponent r ∨ «D».exponent = blockExponent r+2*(Pᵖ).β) ∧
        site.amplitude^(Pᵖ).detLoss ≤ ((Qᵖ).det i:ℝ)*«D».determinant ∧
        «D».phase = (Lᵖ).phase «D».source ∧ «D».wavelength = (Lᵖ).wavelength «D».source := by
  classical
  obtain ⟨G,originEq,paletteEq,windowEq,partEq,_overlap,raw⟩ :=
    exists_materialCarrier_observation_grid Lᵖ o b box enough j β basis (rawRates i) Nᵖ U V Z i cover
      priorV priorZ patch material
  refine ⟨G,originEq,paletteEq,windowEq,partEq,?_⟩
  intro nMean means meanValue meanError upper remaining move err
  let labels := fun a : Iᵖ ↦ selectedReturnWordSet (G.palette a) (i.val+2) (G.window a)
    ((Lᵖ).forcing U V Z i (G.origin a))
  let count := Fintype.card (MixedGridEntries labels)
  let cell := mixedGridCell labels
  let «D» := mixedGridWord Lᵖ labels G.origin G.geometry
  let mask := fun (a : Fin count) ↦ G.partition (cell a) ∘ (((Lᵖ).chart («D» a).source).symm : X → M)
  have selectedEq : labels = selectedᵖ := by
    dsimp only [labels]
    rw [paletteEq, windowEq, originEq] <;> rfl
  have facts : ∀ a : Fin count,
      let t := cell a
      let l := mixedGridLabel labels a
      («D» a).source = t.val.1 ∧ («D» a).exponent = (patch t l).exponent ∧
      («D» a).determinant = (patch t l).determinant/2 ∧
      («D» a).samples = bodyᵖ t ∧ («D» a).outerBody = bodyᵖ t ∧ («D» a).samples ⊆ (Lᵖ).obs («D» a).source ∧
      («D» a).domain ∩ tsupport (mask a) ⊆ («D» a).outerBody ∧
      ((Lᵖ).chart («D» a).source).symm '' («D» a).outerBody = tsupport (G.partition t) ∧
      (∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ («D» a).outerBody ⊆ («D» a).domain) ∧
      (Rᵖ i).words j β basis ({(«D» a).blank with seed := 1} : Word)
        ((Lᵖ).chart («D» a).source) (Lᵖ).G (Lᵖ).slope (Lᵖ).amplitude Nᵖ := by
    dsimp only [cell, «D», mask, count]
    rw [selectedEq]
    exact raw
  have blank (a : Fin count) := (facts a).2.2.2.2.2.2.2.2.2
  have isKind (a : Fin count) :
      («D» a).exponent = blockExponent r ∨ («D» a).exponent = blockExponent r+2*(Pᵖ).β := by
    rw [(facts a).2.1]
    apply kind
    rw [← selectedEq]
    exact (mixedGridIndex labels a).2.property
  have floor' (a : Fin count) : site.amplitude^(Pᵖ).detLoss ≤ ((Qᵖ).det i:ℝ)*(«D» a).determinant := by
    rw [(facts a).2.2.1]
    apply rawCost.buffered_floor
    apply floor
    rw [← selectedEq]
    exact (mixedGridIndex labels a).2.property
  have carry (a : Fin count) : ((Lᵖ).chart («D» a).source).symm '' («D» a).outerBody ⊆ (Lᵖ).window («D» a).source := by
    rw [(facts a).2.2.2.2.2.2.2.1,partEq,(facts a).1]
    exact (physicalGridMask_tsupport site.atlas site.center site.scale o b (cell a).val.1 (cell a).val.2).trans (carried _)
  have sub : G.partition.IsSubordinate (fun a : Iᵖ ↦ nativeGridWindow (site.chart a.val.1)
      (site.chart a.val.1).source (o a.val.1) b a.val.2) := by
    rw [partEq]
    exact (physicalGridPartition_spec site.atlas site.center site.scale o b box enough).2.1
  have point (a : Fin count) (z : X) (hz : z ∈ («D» a).samples ∩ tsupport (mask a)) :
      Nonempty (MixedCellPointTables («D» a) Lᵖ U V Z i Nᵖ (mask a) ((Qᵖ).mask i)
        ((bookᵖ).2 0) ((bookᵖ).2 1) ((bookᵖ).2 2) τᵖ z) := by
    have fs := facts a
    have same : mask a = physicalGridMask site.atlas site.center site.scale o b («D» a).source (cell a).val.2 ∘
        (((Lᵖ).chart («D» a).source).symm : X → M) := by
      dsimp only [mask]
      rw [partEq,fs.1]
      rfl
    have body : z ∈ physicalGridSourceBody site.atlas site.center site.scale o b («D» a).source (cell a).val.2 := by
      rw [fs.1]
      change z ∈ bodyᵖ (cell a)
      rw [← fs.2.2.2.1]
      exact hz.1
    have old := lower («D» a).source («D» a).exponent (isKind a) z (fs.2.2.2.2.2.1 hz.1)
    rw [same]
    exact («D» a).observedGridPointTable Lᵖ o b (cell a).val.2 Nᵖ small (fits _ (isKind a))
      (blank a).openDomain (blank a).inChart z ((blank a).sample hz.1) body
      U V Z i ((bookᵖ).2 0) ((bookᵖ).2 1) ((bookᵖ).2 2) τᵖ old.1 old.2.1 old.2.2
  let step := mixedStageInput_of_prepaid_native_grid_on_mask (base := site.chart) (window := fun a ↦ (site.chart a).source)
    (o := o) (s := b) (I := Iᵖ) (subordinate := sub) (site := site) (phase := phase) (wavelength := wave)
    (R := Rᵖ) (K := Qᵖ) (r := r) (m := m) (U := U) (B := V) (C := Z) (i := i) (cover := cover) (grid := G)
    (j := j) (β := β) (basis := basis) width amplitudeCap loss blank (fun a ↦ (facts a).2.2.2.2.2.2.1)
    (fun a z hz ↦ Classical.choice (point a z hz)) carry isKind floor' nMean means meanValue meanError upper remaining move err
  refine ⟨step,rfl,?_⟩
  intro a
  exact ⟨isKind a,floor' a,rfl,rfl⟩

/-- The same priced grid stage, retaining only the symbol and band data. -/
theorem exists_priced_material_grid_stage
    (priorV : 1 ≤ i.val → (Lᵖ).uses V ((Lᵖ).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (Lᵖ).uses Z ((Lᵖ).forcing U V U 1))
    (patch : ∀ a : Iᵖ, Row → MaterialWordPatch Lᵖ j a.val.1 F q)
    (material : ∀ a l, l ∈ selectedᵖ a →
      ((patch a l).atGridMask o b a.val.2).Measured β basis (rawRates i) Nᵖ l)
    (kind : ∀ a l, l ∈ selectedᵖ a →
      (patch a l).exponent = blockExponent r ∨ (patch a l).exponent = blockExponent r+2*(Pᵖ).β)
    (floor : ∀ a l, l ∈ selectedᵖ a → site.amplitude^(Pᵖ).detLoss ≤ (rawCost.det i:ℝ)*(patch a l).determinant)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pᵖ).β →
      Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r+2*(Pᵖ).β) (amplitudeCap : site.amplitude ≤ capᵖ)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τᵖ)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (lower : ∀ (a : «ι») (y : ℝ), (y = blockExponent r ∨ y = blockExponent r+2*(Pᵖ).β) →
      ∀ z ∈ (Lᵖ).obs a,
      let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (Lᵖ).observedVelocityWindow U a Nᵖ ell ((bookᵖ).2 0) τᵖ 0 z ∧
      (1 ≤ i.val → (Lᵖ).observedVelocityWindow V a Nᵖ ell ((bookᵖ).2 1) τᵖ 1 z) ∧
      (2 ≤ i.val → (Lᵖ).observedVelocityWindow Z a Nᵖ ell ((bookᵖ).2 2) τᵖ 2 z)) :
    ∃ grid : MixedFourierCells (Cut := Iᵖ) (S := S) (F := F) (q := q) Lᵖ U V Z i,
      grid.origin = baseᵖ ∧ grid.palette = paletteᵖ ∧ grid.window = bodyᵖ ∧ grid.partition = πᵖ ∧
      ∀ (nMean : ℕ) (means : Fin nMean → QuarticMeanField n M)
        (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ),
      (∀ a z, z ∈ (Lᵖ).obs a →
        meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((Lᵖ).chart a).symm : X → M))
          z gradeᵖ (Lᵖ).δ ≤ meanValue a z) →
      grid.RemainingMeanErrors site phase wave U V Z i j dᵖ gradeᵖ (feesᵖ).1 (feesᵖ).2
        ((Lᵖ).transition gradeᵖ) (Lᵖ).δ meanValue meanError (Lᵖ).slope Finset.univ means →
      (∀ a z, z ∈ (Lᵖ).obs a → (Real.sqrt site.amplitude)^(i.succ.val+1)*meanValue a z ≤
        (rawCost.meanMovement i:ℝ)*(site.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*(Lᵖ).δ^(-3*(i.succ.val:ℝ)/2))) →
      (∀ a z, z ∈ (Lᵖ).obs a → ∀ k ≤ gradeᵖ, (Real.sqrt site.amplitude)^(i.succ.val+1)*meanError a z k ≤
        (rawCost.meanError i:ℝ)*site.amplitude^(2+1/8:ℝ)) →
      ∃ step : MixedStageInput (Cut := Iᵖ) (q := q) j β basis Lᵖ (Rᵖ i) cᵖ gradeᵖ dᵖ U V Z i cover,
        ∀ a, let «D» := step.words a
        («D».exponent = blockExponent r ∨ «D».exponent = blockExponent r+2*(Pᵖ).β) ∧
        site.amplitude^(Pᵖ).detLoss ≤ ((Qᵖ).det i:ℝ)*«D».determinant ∧
        «D».phase = (Lᵖ).phase «D».source ∧ «D».wavelength = (Lᵖ).wavelength «D».source := by
  obtain ⟨G,ho,hp,hw,hπ,use⟩ := exists_priced_material_grid_stage_with_mean j β basis site phase wave r m
    rawRates rawCost o b box enough U V Z i cover priorV priorZ patch material kind floor small fits width
    amplitudeCap loss carried lower
  refine ⟨G,ho,hp,hw,hπ,?_⟩
  intro nMean means meanValue meanError upper remaining move err
  obtain ⟨step,_,receipt⟩ := use nMean means meanValue meanError upper remaining move err
  exact ⟨step,receipt⟩

end Material

section Returned
variable {Cut : Type*} [DecidableEq Cut]
variable (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "Lᵥ" => site.withMaterialPhases phase wave
local notation "dᵥ" => nativeGridFeedbackDepth n r
local notation "Qᵥ" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "Rᵥ" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "Pᵥ" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m Rᵥ Qᵥ (nativeGridCountRate «ι» n)
local notation "τᵥ" => ((Pᵥ).β+(Pᵥ).η)
local notation "bookᵥ" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m dᵥ Rᵥ Qᵥ (nativeGridCountRate «ι» n)
local notation "capᵥ" => prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵥ Rᵥ Qᵥ
variable (U V Z : MixedPhysicalWeight κ n M) (i : Fin 2) (k : Fin 3)
local notation "gᵥ" => quarticFeedbackBase m dᵥ i.castSucc
local notation "Nᵥ" => quarticFeedbackSourceOrder m dᵥ k
local notation "cᵥ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵥ Rᵥ Qᵥ (nativeGridCountRate «ι» n) Pᵥ i.castSucc
variable {cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U}
  (previous :
    let depth := nativeGridFeedbackDepth n r
    let rates := fun k : Fin 3 ↦ (rawRates k).buffered
    let prices := rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let params := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m rates prices (nativeGridCountRate «ι» n)
    let chosen := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m depth rates prices (nativeGridCountRate «ι» n) params i.castSucc
    MixedStageInput (Cut := Cut) (q := q) j β basis (site.withMaterialPhases phase wave)
      (rates i.castSucc) chosen (quarticFeedbackBase m depth i.castSucc) depth U V Z i.castSucc cover)

/-- Read an actual lower weight produced by the preceding material
stage at the new receiver's order and width. The common mean in this
statement is explicitly the sum of that same stage's chosen means. -/
theorem MixedStageInput.priced_grid_return_window
    (width : site.exponent = blockExponent r+2*(Pᵥ).β) (small : site.amplitude ≤ capᵥ) (earlier : i.castSucc < k)
    (receipt : ∀ a, let «D» := previous.words a
      («D».exponent = blockExponent r ∨ «D».exponent = blockExponent r+2*(Pᵥ).β) ∧
      site.amplitude^(Pᵥ).detLoss ≤ ((Qᵥ).det i.castSucc:ℝ)*«D».determinant ∧
      «D».phase = (Lᵥ).phase «D».source ∧ «D».wavelength = (Lᵥ).wavelength «D».source)
    (history : 1 ≤ i.castSucc.val → (Lᵥ).uses V ((Lᵥ).forcing U U U 0))
    (overlap : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τᵥ)
    (y : ℝ) (kind : y = blockExponent r ∨ y = blockExponent r+2*(Pᵥ).β)
    (a : «ι») (z : X) (hz : z ∈ (Lᵥ).obs a) (meanFee : ℝ)
    (meanPaid : (rawCost.mean i).Pays site.amplitude (Lᵥ).δ τᵥ (i.val+1) meanFee) :
    let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ t ≤ Nᵥ, (ell:ℝ)^t*‖iteratedFDeriv ℝ (t+1) ((finiteNormalMean Finset.univ previous.summands).field ∘
      (((Lᵥ).chart a).symm : X → M)) z‖ ≤ meanFee) →
    (Lᵥ).observedVelocityWindow (previous.output j β basis) a Nᵥ ell ((bookᵥ).2 i.succ) τᵥ (i.val+1) z := by
  intro ell meanJet
  have chartFee := (rawCost.physicalAtlasPrices_spec Lᵥ r m).2.2 i k
  refine previous.returned_velocity_window j β basis r m dᵥ Rᵥ Qᵥ (nativeGridCountRate «ι» n)
    Pᵥ site phase wave U V Z i k width small earlier y kind (fun a ↦ (receipt a).1)
    (fun a ↦ (receipt a).2.1) ?_ history overlap loss chartFee a z hz meanFee meanPaid meanJet
  intro l
  let «D» := previous.words l
  change materialIntegerPhase «D».label ((Lᵥ).phase «D».source) ((Lᵥ).wavelength «D».source) =
    materialIntegerPhase «D».label «D».phase «D».wavelength
  rw [(receipt l).2.2.1,(receipt l).2.2.2]

end Returned

section Sampled

/-- Install the common quadrature price before buying three returns.
The largest order also pays the change between both spatial radii.
The two mass roots and the Gaussian profiles are kept separate. -/
def NativeGridSeedCosts.withSampledPrimary (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ a, IsClosed (window a)) (inside : ∀ a, window a ⊆ (A.chart a).source)
    (r m : ℕ) (mass intensity shape freq : ℝ≥0) : NativeGridSeedCosts :=
  let d := nativeGridFeedbackDepth n r
  let chart := returnedVelocityAtlasBudget A window closed inside m d
  {K with primary := sampledPrimarySeedRate K.primaryCount (mass*intensity) shape freq chart (quarticFeedbackOrder m d)}

private def sampledPrimaryMaterialChartBudget (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ a, IsClosed (window a)) (inside : ∀ a, window a ⊆ (A.chart a).source)
    (order : ℕ) : ℝ≥0 :=
  ∑ k ∈ Finset.range (order+1), returnedVelocityChartPrice (A.returnedVelocityTransition window closed inside k) k

/-- Reserve every requested observer order at the original material radius. The
chart tariffs and Gaussian derivatives change the coefficient. The amplitude
exponent comes entirely from the number of occupied source slots. -/
def NativeGridSeedCosts.withSampledPrimaryAtMaterialWidth (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ a, IsClosed (window a)) (inside : ∀ a, window a ⊆ (A.chart a).source)
    (order : ℕ) (mass mark shape freq : ℝ≥0) : NativeGridSeedCosts :=
  let chart := sampledPrimaryMaterialChartBudget A window closed inside order
  {K with primary := K.primaryCount.times (ForcingSeedRate.fixed
    (chart*((mass*mark)*shape*(1+(2:ℝ≥0)^order*freq))))}

/-- The same beta and eta serve a higher finite reserve at the material
radius, even when its mass, profile, and frequency caps have all changed. -/
theorem pricedGridParameters_material_width_eq (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) (N N' : ℕ)
    (mass mark shape freq mass' mark' shape' freq' : ℝ≥0) :
    let raw := K.withSampledPrimaryAtMaterialWidth A windows.window windows.closed windows.inside N mass mark shape freq
    let other := K.withSampledPrimaryAtMaterialWidth A windows.window windows.closed windows.inside N' mass' mark' shape' freq'
    pricedGridParameters (κ := κ) (q := q) j β basis A windows r m R raw =
      pricedGridParameters (κ := κ) (q := q) j β basis A windows r m R other := by
  intro raw other
  let inventory (U : NativeGridSeedCosts) := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m (fun i ↦ (R i).buffered)
    (U.physicalAtlasPrices A windows.window windows.closed windows.inside r m) (nativeGridCountRate «ι» n)
  have same : inventory raw = inventory other := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (fun loss : Fin 3 → ℝ ↦
    physicalSamplingParameters n r (feedbackLossTotal Finset.univ loss) (feedbackLossTotal_nonneg Finset.univ loss)) same

variable {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] {radius : ℝ}
local notation "Key" => (ℕ ⊕ ℕ)
variable (cells : MeanSamplingCells Θ radius) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (intensity : Θ → ℝ)
  (waves : Fin cells.count → ℝ) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
local notation "Lₛ" => site.withMaterialPhases phase wave
local notation "Gₛ" => G.reweight intensity
variable {m₀ d₀ : ℕ} {K₀ E₀ : ℝ}
variable (cost : SampledPrimaryCosts cells law pick (G.reweight intensity) waves (site.withMaterialPhases phase wave) m₀ d₀ K₀ E₀)
local notation "Uₛ" => (cost.components cells law pick Gₛ waves).selected
variable (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
  (mass mark shape freq : ℝ≥0)
local notation "dₛ" => nativeGridFeedbackDepth n r
local notation "Hₛ" => quarticFeedbackOrder m dₛ
local notation "rawₛ" => K.withSampledPrimary site.atlas site.window site.closed site.inside r m mass mark shape freq
local notation "Qₛ" => (rawₛ).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "Rₛ" => (fun k : Fin 3 ↦ (R k).buffered)
local notation "Pₛ" => nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m Rₛ Qₛ (nativeGridCountRate «ι» n)
local notation "bookₛ" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis m dₛ Rₛ Qₛ (nativeGridCountRate «ι» n)

/-- Supply the first slot of the actual three-stage seed book. The
chosen primary, its mark, its radius and its support are those of the
same finite quadrature. Only its primitive profile, material frequency,
mass and overlap enter here. Each receiver uses its own observation
order and either of the two elected bands. -/
theorem sampledPrimary_priced_grid_window (cover : MixedPrimaryCover Lₛ Uₛ)
    (material : ∀ a : Fin cells.count, SampledGaussianMaterial ((Lₛ).chart (cover.source a)) (cover.body a)
      (G.realPosition (pick a)) (G.imagPosition (pick a)) ((Lₛ).phase (cover.source a) (.inl a.val))
      (wave (.inl a.val)) Hₛ)
    (carried : ∀ a, ((Lₛ).chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (x : Fin cells.count → ℝ) (radiusEq : ∀ a, ((material a).spatial:ℝ) = Real.sqrt (site.amplitude^(x a)))
    (bands : ∀ a, x a = blockExponent r ∨ x a = blockExponent r+2*(Pₛ).β)
    (countBound : cover.countRate ≤ K.primaryCount.coefficient)
    (lossBound : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*((Pₛ).β+(Pₛ).η))
    (lawCap : law.real univ ≤ (mass:ℝ)^2) (markCap : ∀ a, intensity (pick a) ≤ (mark:ℝ)^2)
    (shapeCap : ∀ a, (material a).profile ≤ shape) (freqCap : ∀ a, ‖(material a).frequency‖ ≤ freq)
    (i : Fin 3) (y : ℝ) (kind : y = blockExponent r ∨ y = blockExponent r+2*(Pₛ).β)
    (a : «ι») (z : X) (hz : z ∈ (Lₛ).obs a) :
    let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (Lₛ).observedVelocityWindow Uₛ a (quarticFeedbackSourceOrder m dₛ i) ell ((bookₛ).2 0) ((Pₛ).β+(Pₛ).η) 0 z := by
  let N := quarticFeedbackSourceOrder m dₛ i
  let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m dₛ
  have massCap (k : Fin cells.count) : Real.sqrt (cells.weight law k)*Real.sqrt (intensity (pick k)) ≤ (mass*mark:ℝ≥0) :=
    sampledPrimary_mass_bound cells law pick intensity k mass mark lawCap (markCap k)
  exact sampledPrimary_observed_velocity_window cells law pick G intensity waves site phase wave cost cover
    Hₛ N (quarticFeedbackSourceOrder_le m dₛ i) material carried (blockExponent r) (Pₛ).β (Pₛ).η
    (blockExponent_pos r).le (Pₛ).beta_pos.le (Pₛ).eta_pos.le x radiusEq bands y kind K.primaryCount
    (mass*mark) shape freq chart countBound lossBound massCap shapeCap freqCap
    (returnedVelocityAtlasBudget_covers Lₛ m dₛ i) a z hz

variable (order : ℕ)
local notation "nativeRaw" => K.withSampledPrimaryAtMaterialWidth site.atlas site.window site.closed site.inside
  order mass mark shape freq
local notation "nativeCost" => (nativeRaw).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "nativeP" => nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M)
  j β basis r m Rₛ nativeCost (nativeGridCountRate «ι» n)
local notation "nativeBook" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M)
  j β basis m dₛ Rₛ nativeCost (nativeGridCountRate «ι» n)

theorem sampledPrimary_material_book_loss :
    ((nativeBook).2 0).loss = K.primaryCount.loss := by
  change K.primaryCount.loss+0 = _
  exact add_zero _

/-- Read the original marked positions at their common paid radius. This is
the sharp first entry of the elected grid book at every reserved order. -/
theorem sampledPrimary_priced_grid_window_at_material_width (cover : MixedPrimaryCover Lₛ Uₛ)
    (material : ∀ a : Fin cells.count, SampledGaussianMaterial ((Lₛ).chart (cover.source a)) (cover.body a)
      (G.realPosition (pick a)) (G.imagPosition (pick a)) ((Lₛ).phase (cover.source a) (.inl a.val))
      (wave (.inl a.val)) order)
    (carried : ∀ a, ((Lₛ).chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (y : ℝ) (band : y = blockExponent r ∨ y = blockExponent r+2*(nativeP).β)
    (radiusEq : ∀ a, ((material a).spatial:ℝ) = Real.sqrt (site.amplitude^y))
    (countBound : cover.countRate ≤ K.primaryCount.coefficient)
    (lossBound :
    let params := nativeGridFeedbackParameters (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
      j β basis r m (fun k : Fin 3 ↦ (R k).buffered)
      ((K.withSampledPrimaryAtMaterialWidth site.atlas site.window site.closed site.inside
        order mass mark shape freq).physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
      (nativeGridCountRate «ι» n)
    (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*(params.β+params.η))
    (lawCap : law.real univ ≤ (mass:ℝ)^2) (markCap : ∀ a, intensity (pick a) ≤ (mark:ℝ)^2)
    (shapeCap : ∀ a, (material a).profile ≤ shape) (freqCap : ∀ a, ‖(material a).frequency‖ ≤ freq)
    (N : ℕ) (grade : N ≤ order) (a : «ι») (z : X) (hz : z ∈ (Lₛ).obs a) :
    let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (Lₛ).observedVelocityWindow Uₛ a N ell ((nativeBook).2 0) ((nativeP).β+(nativeP).η) 0 z := by
  intro ell
  let chart := sampledPrimaryMaterialChartBudget site.atlas site.window site.closed site.inside order
  have chartBound : returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart :=
    Finset.single_le_sum
      (f := fun k ↦ returnedVelocityChartPrice
        (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k)
      (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le grade))
  have y0 : 0 ≤ y := by
    rcases band with h | h
    · simpa only [h] using (blockExponent_pos r).le
    · rw [h]
      exact add_nonneg (blockExponent_pos r).le (mul_nonneg (by norm_num) (nativeP).beta_pos.le)
  have small : (ell:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small y0)).trans_eq Real.sqrt_one
  have massCap (k : Fin cells.count) : Real.sqrt (cells.weight law k)*Real.sqrt (intensity (pick k)) ≤ (mass*mark:ℝ≥0) :=
    sampledPrimary_mass_bound cells law pick intensity k mass mark lawCap (markCap k)
  exact sampledPrimary_observed_velocity_at_material_width cells law pick G intensity waves site phase wave cost cover
    order N grade material carried ell small (fun i ↦ Subtype.ext (radiusEq i)) ((nativeP).β+(nativeP).η)
    K.primaryCount (mass*mark) shape freq chart countBound lossBound massCap shapeCap freqCap chartBound a z hz

section FineBand
local notation "fineExp" => (blockExponent r+2*(nativeP).β)
local notation "fineWidth" => (⟨Real.sqrt (site.amplitude^fineExp),
  Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)

/-- The fine observer buys both material bands from the original primary
entry. Its chart tariff uses the reserved derivative order, while its
amplitude loss is exactly the loss of the observed count. -/
theorem sampledPrimary_priced_grid_window_at_fine_band
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) (cost.components cells law pick (G.reweight intensity) waves).selected)
    (material : ∀ a : Fin cells.count, SampledGaussianMaterial ((site.withMaterialPhases phase wave).chart (cover.source a)) (cover.body a)
      (G.realPosition (pick a)) (G.imagPosition (pick a)) ((site.withMaterialPhases phase wave).phase (cover.source a) (.inl a.val))
      (wave (.inl a.val)) order)
    (carried : ∀ a, ((site.withMaterialPhases phase wave).chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (x : Fin cells.count → ℝ) (radii : ∀ a, ((material a).spatial:ℝ) = Real.sqrt (site.amplitude^(x a)))
    (bands :
      let params := nativeGridFeedbackParameters (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
        j β basis r m (fun k : Fin 3 ↦ (R k).buffered)
        ((K.withSampledPrimaryAtMaterialWidth site.atlas site.window site.closed site.inside
          order mass mark shape freq).physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
        (nativeGridCountRate «ι» n)
      ∀ a, x a = blockExponent r ∨ x a = blockExponent r+2*params.β)
    (countBound : cover.countRate ≤ K.primaryCount.coefficient)
    (lossBound :
      let params := nativeGridFeedbackParameters (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
        j β basis r m (fun k : Fin 3 ↦ (R k).buffered)
        ((K.withSampledPrimaryAtMaterialWidth site.atlas site.window site.closed site.inside
          order mass mark shape freq).physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
        (nativeGridCountRate «ι» n)
      (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*(params.β+params.η))
    (lawCap : law.real univ ≤ (mass:ℝ)^2) (markCap : ∀ a, intensity (pick a) ≤ (mark:ℝ)^2)
    (shapeCap : ∀ a, (material a).profile ≤ shape) (freqCap : ∀ a, ‖(material a).frequency‖ ≤ freq)
    (N : ℕ) (grade : N ≤ order) (a : «ι») (z : X) (hz : z ∈ (Lₛ).obs a) :
    (Lₛ).observedVelocityWindow Uₛ a N fineWidth ((nativeBook).2 0) ((nativeP).β+(nativeP).η) 0 z := by
  let chart := sampledPrimaryMaterialChartBudget site.atlas site.window site.closed site.inside order
  have chartBound : returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart :=
    Finset.single_le_sum
      (f := fun k ↦ returnedVelocityChartPrice
        (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k)
      (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le grade))
  have massCap (k : Fin cells.count) : Real.sqrt (cells.weight law k)*Real.sqrt (intensity (pick k)) ≤ (mass*mark:ℝ≥0) :=
    sampledPrimary_mass_bound cells law pick intensity k mass mark lawCap (markCap k)
  exact sampledPrimary_observed_velocity_at_fine_band cells law pick G intensity waves site phase wave cost cover
    order N grade material carried (blockExponent r) (nativeP).β (blockExponent_pos r).le (nativeP).beta_pos.le
    x radii bands ((nativeP).β+(nativeP).η) K.primaryCount (mass*mark) shape freq chart countBound lossBound
    massCap shapeCap freqCap chartBound a z hz

/-- An actual fine-band word receives its primary and grid-mask tables at
the same sample. Its later two slots retain their original stage orders,
observed fields and prices. -/
theorem sampledPrimary_fine_grid_point_tables
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) (cost.components cells law pick (G.reweight intensity) waves).selected)
    (material : ∀ a : Fin cells.count, SampledGaussianMaterial ((site.withMaterialPhases phase wave).chart (cover.source a)) (cover.body a)
      (G.realPosition (pick a)) (G.imagPosition (pick a)) ((site.withMaterialPhases phase wave).phase (cover.source a) (.inl a.val))
      (wave (.inl a.val)) order)
    (carried : ∀ a, ((site.withMaterialPhases phase wave).chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (x : Fin cells.count → ℝ) (radii : ∀ a, ((material a).spatial:ℝ) = Real.sqrt (site.amplitude^(x a)))
    (bands :
      let params := nativeGridFeedbackParameters (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
        j β basis r m (fun k : Fin 3 ↦ (R k).buffered)
        ((K.withSampledPrimaryAtMaterialWidth site.atlas site.window site.closed site.inside
          order mass mark shape freq).physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
        (nativeGridCountRate «ι» n)
      ∀ a, x a = blockExponent r ∨ x a = blockExponent r+2*params.β)
    (countBound : cover.countRate ≤ K.primaryCount.coefficient)
    (lossBound :
      let params := nativeGridFeedbackParameters (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
        j β basis r m (fun k : Fin 3 ↦ (R k).buffered)
        ((K.withSampledPrimaryAtMaterialWidth site.atlas site.window site.closed site.inside
          order mass mark shape freq).physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
        (nativeGridCountRate «ι» n)
      (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*(params.β+params.η))
    (lawCap : law.real univ ≤ (mass:ℝ)^2) (markCap : ∀ a, intensity (pick a) ≤ (mark:ℝ)^2)
    (shapeCap : ∀ a, (material a).profile ≤ shape) (freqCap : ∀ a, ‖(material a).frequency‖ ≤ freq)
    (stage : Fin 3)
    (grade : quarticFeedbackSourceOrder m dₛ stage ≤ order)
    («D» : MixedIntegerWord Key «ι» S F n q) (fine : «D».exponent = fineExp)
    (o : «ι» → X) (b : Pos) (cell : Fin n → ℤ) (small : (b:ℝ) ≤ 1)
    (fit : Real.sqrt (site.amplitude^«D».exponent) ≤ b)
    (opened : IsOpen «D».domain) (inside : «D».domain ⊆ ((Lₛ).chart «D».source).target)
    (z : X) (here : z ∈ «D».domain)
    (body : z ∈ physicalGridSourceBody site.atlas site.center site.scale o b «D».source cell)
    (V W : MixedPhysicalWeight Key n M) :
    let N := quarticFeedbackSourceOrder m dₛ stage
    let τ := (nativeP).β+(nativeP).η
    let cut := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N)
    let mask := physicalGridMask site.atlas site.center site.scale o b «D».source cell ∘
      (((Lₛ).chart «D».source).symm : X → M)
    (1 ≤ stage.val → (Lₛ).observedVelocityWindow V «D».source N fineWidth ((nativeBook).2 1) τ 1 z) →
    (2 ≤ stage.val → (Lₛ).observedVelocityWindow W «D».source N fineWidth ((nativeBook).2 2) τ 2 z) →
    Nonempty (MixedCellPointTables «D» Lₛ Uₛ V W stage N mask cut
      ((nativeBook).2 0) ((nativeBook).2 1) ((nativeBook).2 2) τ z) := by
  intro N τ cut mask second third
  have seen : z ∈ (Lₛ).obs «D».source :=
    (physicalGridSourceBody_spec site.atlas site.center site.scale o b «D».source cell site.smallScale).2.1 body
  have primary := sampledPrimary_priced_grid_window_at_fine_band (j := j) (β := β) (basis := basis)
    (cells := cells) (law := law) (pick := pick) (G := G) (intensity := intensity) (waves := waves)
    (site := site) (phase := phase) (wave := wave) (cost := cost) (r := r) (m := m) (R := R) (K := K)
    (mass := mass) (mark := mark) (shape := shape) (freq := freq) (order := order)
    (cover := cover) (material := material) (carried := carried) (x := x) (radii := radii)
    (bands := bands) (countBound := countBound) (lossBound := lossBound) (lawCap := lawCap)
    (markCap := markCap) (shapeCap := shapeCap) (freqCap := freqCap)
    (N := N) (grade := grade) (a := «D».source) (z := z) (hz := seen)
  apply «D».observedGridPointTable Lₛ o b cell N small fit opened inside z here body
    Uₛ V W stage ((nativeBook).2 0) ((nativeBook).2 1) ((nativeBook).2 2) τ
  · simpa only [fine] using! primary
  · simpa only [fine] using! second
  · simpa only [fine] using! third

end FineBand
end Sampled

#print axioms sampledPrimary_priced_grid_window
#print axioms sampledPrimary_priced_grid_window_at_material_width
#print axioms sampledPrimary_priced_grid_window_at_fine_band
#print axioms sampledPrimary_fine_grid_point_tables
#print axioms pricedGridParameters_material_width_eq
#print axioms sampledPrimary_material_book_loss
#print axioms NativeGridSeedCosts.physicalAtlasPrices_spec
#print axioms exists_priced_normalized_fourth_source_cap
#print axioms exists_priced_grid_radius_cap
#print axioms pricedGridAmplitudeCap_spec
#print axioms exists_priced_grid_spacing
#print axioms exists_priced_material_grid_stage
#print axioms MixedStageInput.priced_grid_return_window
end CriticalEmbedding.Convergence
end

