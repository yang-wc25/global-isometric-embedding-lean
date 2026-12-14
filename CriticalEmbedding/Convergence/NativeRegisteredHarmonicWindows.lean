import CriticalEmbedding.Convergence.NativeRegisteredReturnWindows
import CriticalEmbedding.Convergence.NativeHarmonicWindows

/-!
# The single-letter part of a registered velocity window

A slot keeps its signed material phase at the original observation.
Its two slow envelopes give the full pair of velocity operators by
differentiation. Count slots on the actual closed harmonic balls, and
use the spare loss in the previously selected velocity book.
-/

noncomputable section
open Filter Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace RegisteredGridSpectrum

/-- This quantity only reads the atlas count, dimension and numerical
tariffs. It is independent of the mesh and every carrier. -/
def registeredHarmonicCap (idx : Type*) [Fintype idx] (n : ℕ)
    (palette : ForcingSeedRate) (bound : ℝ≥0) (η : ℝ) : ℝ :=
  fixedSourceThreshold (((nativeHarmonicMultiplicity idx n:ℝ)*8*(palette.coefficient:ℝ))*(bound:ℝ)) η (1/2)

theorem registered_harmonic_cap_pos (idx : Type*) [Fintype idx] (n : ℕ)
    (palette : ForcingSeedRate) (bound : ℝ≥0) {η : ℝ} (positive : 0 < η) :
    0 < registeredHarmonicCap idx n palette bound η :=
  (fixedSourceThreshold_spec (K:=((nativeHarmonicMultiplicity idx n:ℝ)*8*(palette.coefficient:ℝ))*(bound:ℝ))
    (by positivity) positive (show (0:ℝ) < 1/2 by norm_num)).1

/-- One numerical price for both quadratures. The loss includes the
palette at this order and one spare eta factor. -/
def registeredSlotAllowance (palette rate : ForcingSeedRate)
    (bound : ℝ≥0) (h δ τ η : ℝ) (k : ℕ) : ℝ :=
  (bound:ℝ)*h^(η+(palette.loss:ℝ)*τ-(rate.loss:ℝ)*τ)*δ^(-3*(k:ℝ)/2)

private theorem registered_slot_charge {A : Type*} {idx : Type*} [Fintype idx] {n : ℕ}
    (active : Finset A) (palette rate : ForcingSeedRate) (bound : ℝ≥0) (h δ τ η : ℝ) (k : ℕ)
    (hh : 0 < h) (hδ : 0 < δ) (hη : 0 < η)
    (entered : h ≤ registeredHarmonicCap idx n palette bound η)
    (one : 1 ≤ rate.coefficient)
    (count : (active.card:ℝ) ≤ ((nativeHarmonicMultiplicity idx n:ℝ)*8*(palette.coefficient:ℝ))*
      h^(-((palette.loss:ℝ)*τ))) :
    (∑ _ ∈ active,registeredSlotAllowance palette rate bound h δ τ η k) ≤ rate.value h δ τ k/2 := by
  let C := (nativeHarmonicMultiplicity idx n:ℝ)*8*(palette.coefficient:ℝ)
  let debit := C*(bound:ℝ)
  have nonneg : 0 ≤ debit := by dsimp only [debit,C]; positivity
  have cheap : h^η*debit ≤ 1/2 := by
    simpa only [one_mul,pow_one] using
      (fixedSourceThreshold_spec nonneg hη (show (0:ℝ) < 1/2 by norm_num)).2.2
        h 1 hh entered zero_lt_one le_rfl 1 le_rfl debit nonneg le_rfl
  have full : h^η*debit ≤ (rate.coefficient:ℝ)/2 :=
    cheap.trans (div_le_div_of_nonneg_right (by exact_mod_cast one) (by norm_num))
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right count
    (show 0 ≤ registeredSlotAllowance palette rate bound h δ τ η k by
      unfold registeredSlotAllowance
      positivity)).trans
  have amount :
      C*h^(-((palette.loss:ℝ)*τ))*registeredSlotAllowance palette rate bound h δ τ η k =
      (h^η*debit)*(h^(-(rate.loss:ℝ)*τ)*δ^(-3*(k:ℝ)/2)) := by
    have combine : h^(-((palette.loss:ℝ)*τ))*h^(η+(palette.loss:ℝ)*τ-(rate.loss:ℝ)*τ) =
        h^η*h^(-(rate.loss:ℝ)*τ) := by
      rw [← Real.rpow_add hh,← Real.rpow_add hh]
      congr 1
      ring
    dsimp only [registeredSlotAllowance,debit]
    calc
      _ = C*(bound:ℝ)*(h^(-((palette.loss:ℝ)*τ))*h^(η+(palette.loss:ℝ)*τ-(rate.loss:ℝ)*τ))*δ^(-3*(k:ℝ)/2) := by ring
      _ = _ := by rw [combine]; ring
  rw [amount]
  apply (mul_le_mul_of_nonneg_right full
    (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hδ.le _))).trans_eq
  dsimp only [ForcingSeedRate.value]
  ring

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [T2Space M] [Fintype Cut] [DecidableEq «ι»] [CompactSpace M] [DecidableEq Cut]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight κ n M

/-- The slow position data, phase gradients and actual placement at a
single observer. The envelope derivative is taken one order further
than its amplitude. -/
def registeredEnvelopeAt (W : QuarticWeight n M) (labels : Fin W.count → κ →₀ ℤ)
    (φ : κ → X → ℝ) (speed : κ → ℝ) (e : OpenPartialHomeomorph M X)
    (a : Fin W.count) (N : ℕ) (v : Pos) (z : X) (allowance : ℝ) : Prop :=
  let label := labels a
  let T := WeightCarrierTable.integer W labels φ speed
  ∃ (O : Set X) (P Q : X → Y) (w A debit slope : ℝ), IsOpen O ∧ z ∈ O ∧ O ⊆ e.target ∧
    0 < w ∧ 0 ≤ slope ∧ (∀ l ∈ label.support, w ≤ speed l) ∧
    ForcingEnvelopePrices N v O {z} w P Q A debit ∧
    (∀ l ∈ label.support, ContDiffOn ℝ ∞ (φ l) O) ∧
    (∀ l ∈ label.support, ForcingJet N v O {z} (fderiv ℝ (φ l)) slope) ∧
    (∀ y ∈ O, ∀ c : Fin (criticalDim n),
      (fun x ↦ (W.realField a (e.symm x) c:ℂ)+Complex.I*(W.imagField a (e.symm x) c:ℂ))
        =ᶠ[𝓝 y] fun x ↦ T.phase a x*integerComplexEnvelope P Q c x) ∧
    debit+(2:ℝ)^N*(4*slope)*A ≤ allowance

theorem registered_envelope_velocity (W : QuarticWeight n M) (labels : Fin W.count → κ →₀ ℤ)
    (φ : κ → X → ℝ) (speed : κ → ℝ) (e : OpenPartialHomeomorph M X)
    (smooth : e ∈ maximalAtlas IM ∞ M) (a : Fin W.count)
    (N : ℕ) (v : Pos) (z : X) (allowance : ℝ)
    (mass : (∑ l ∈ (labels a).support, |(labels a l:ℝ)|) ≤ 4)
    (envelope : registeredEnvelopeAt W labels φ speed e a N v z allowance) :
    let T := WeightCarrierTable.integer W labels φ speed
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).1) allowance ∧
      ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).2) allowance := by
  intro T
  obtain ⟨O,P,Q,w,A,debit,slope,opened,marked,inside,positive,nonneg,fast,env,reg,der,placed,limit⟩ := envelope
  obtain ⟨left,right⟩ := fullIntegerVelocityOperators_of_envelope_germ T e smooth a (labels a) φ speed
    w positive rfl fast N v O {z} opened (Set.singleton_subset_iff.mpr marked) inside P Q (fun _ ↦ slope)
    A debit env reg der placed
  have bound := forcingSeed_phase_sum (labels a) speed positive nonneg fast mass
  have fit := (add_le_add (le_refl debit) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℝ)^N by positivity))
    env.amplitudeReal.budget.2.1)).trans limit
  exact ⟨O,opened,marked,left.increase fit,right.increase fit⟩

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
  {U V Z : MixedPhysicalWeight κ n M} (i : Fin 2) (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)

local notation "live" => site.withMaterialPhases phase wave
local notation "stageᵢ" => i.castSucc

variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i.castSucc Cut)
  (r m : ℕ) (cost : NativeGridSeedCosts) (inverse : Fin 3 → MixedInverseRates)
local notation "cell" => mixedGridCell G.labels
local notation "key" => mixedGridLabel G.labels
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "chosenRaw" => (fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t))
local notation "buf₀" => (fun t : Fin 3 ↦ (chosenRaw t).buffered)
local notation "par₀" => (pricedGridParameters (κ:=κ) (q:=q) j β basis site.atlas windowsₛ r m chosenRaw cost)
local notation "tau₀" => ((par₀).β+(par₀).η)
local notation "pbook₀" => (prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ buf₀ pricesₛ countₛ)
variable (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
variable (normal : MaterialGridMeanData (q:=q) j β basis site phase wave r m
    (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost U V Z i.castSucc)
  (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M)

local notation "actual" => (⟨QuarticWeight.fromComponents data.wavelength
   (finiteNormalMean Finset.univ normal.summands) modes, mixedGridLabel G.labels⟩ : Weight)
local notation "band₀" => (fun y : ℝ ↦ y = blockExponent r ∨ y = blockExponent r+2*(par₀).β)

variable (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)

local notation "selected₀" => (registeredSplitOutputAt (q:=q) j β basis site phase wave G r m chosenRaw cost normal harm p data modes)

variable (o : «ι» → CriticalEmbedding.E n) (mesh : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
local notation:max "windowₕ" c:arg => nativeHarmonicWindow site o mesh (G.origin c) (index c)
local notation:max "ballₕ" c:arg => nativeHarmonicBall site o mesh (G.origin c) (index c)
local notation "pureWeight" => (QuarticWeight.fromComponents harm.wavelength
   (finiteNormalMean Finset.univ normal.summands) p)
local notation "pureRate" => ((pbook₀).2 i.succ)
local notation:max "allowanceₕ" bound:arg =>
  registeredSlotAllowance cost.primaryCount pureRate bound site.amplitude site.δ tau₀ (par₀).η (i.val+1)

private theorem registered_harmonic_readings
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (placed : ∀ a, (key a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cell a))
    (bound : ℝ≥0)
    (entered : site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount bound (par₀).η)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (free : normal.count = 0 ∨ (cost.mean i).loss = 0)
    (positive : 1 ≤ (cost.mean i).coefficient)
    (k : Fin 3) (y : ℝ) (b : «ι») (z : X)
    (localJet : ∀ a, (key a).support.card ≤ 1 →
      (site.chart b).symm z ∈ tsupport (p a).realField ∪ tsupport (p a).imagField →
      let N := quarticFeedbackSourceOrder m depthₛ k
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let T := WeightCarrierTable.integer pureWeight (mixedGridLabel G.labels) ((live).phase b) ((live).wavelength b)
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).1) (allowanceₕ bound) ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).2) (allowanceₕ bound)) :
    registeredHarmonicObservation (q:=q) j β basis i site phase wave G
      r m cost inverse normal harm p k y b z := by
  classical
  let x := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c ↦ x ∈ windowₕ c)
  let A := Finset.univ.filter (fun a : Fin G.count ↦ (key a).support.card ≤ 1 ∧
    cell a ∈ cells ∧ x ∈ tsupport (p a).realField ∪ tsupport (p a).imagField)
  have sub : ∀ a ∈ A, (key a).support.card ≤ 1 := fun _ ha ↦ (Finset.mem_filter.mp ha).2.1
  have used : ∀ a ∈ A, cell a ∈ cells := fun _ ha ↦ (Finset.mem_filter.mp ha).2.2.1
  have atLabel := native_harmonic_label_window site o mesh phase wave G index body
  let H := nativeHarmonicMultiplicity «ι» n
  let R := (cost.primaryCount.loss:ℝ)*tau₀
  let K := (cost.primaryCount.coefficient:ℝ)
  have mass : (A.card:ℝ) ≤ ((H:ℝ)*8*K)*site.amplitude^(-R) := by
    have pos := site.positive
    have kc : 0 ≤ K := cost.primaryCount.coefficient.2
    have count := G.harmonic_count A cells sub used
    have card : (cells.card:ℝ) ≤ (H:ℝ) :=
      Nat.cast_le.mpr (native_harmonic_overlap site o mesh G.origin index unique collar x)
    calc
      _ ≤ ((∑ t ∈ cells, 8 * (G.palette t).card : ℕ):ℝ) := by exact_mod_cast count
      _ ≤ ∑ _t ∈ cells, 8 * (K*site.amplitude^(-R)) := by
        push_cast
        exact Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left
          (native_harmonic_palette site o mesh phase wave G index maskOn cover rooms
            cost.primaryCount.coefficient R many loss c (x:=x) (Finset.mem_filter.mp hc).2) (by norm_num)
      _ = (cells.card:ℝ) * (8*(K*site.amplitude^(-R))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (H:ℝ) * (8*(K*site.amplitude^(-R))) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by ring
  obtain ⟨coe,_,margin⟩ :=
    registered_harmonic_reserve (q:=q) j β basis i site phase wave r m cost inverse normal half free
  have charge := registered_slot_charge A cost.primaryCount pureRate bound site.amplitude site.δ
    tau₀ (par₀).η (i.val+1) site.positive (Real.rpow_pos_of_pos site.positive _)
    (par₀).eta_pos entered (positive.trans coe) mass
  refine ⟨A,fun _ ↦ allowanceₕ bound,sub,?_,charge.trans margin,?_⟩
  · intro a ha support
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,support⟩
    change x ∈ windowₕ (cell a)
    rw [atLabel]
    exact placed a ha support
  · intro a ha
    exact localJet a (sub a ha) (Finset.mem_filter.mp ha).2.2.2

/-- Each visible harmonic slot is read in its original chart, with
the exact signed label inherited from the selected spectrum. The
bound applies to both quadratures together. -/
theorem registered_harmonic_observation
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (placed : ∀ a, (key a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cell a))
    (bound : ℝ≥0)
    (entered : site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount bound (par₀).η)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (free : normal.count = 0 ∨ (cost.mean i).loss = 0)
    (positive : 1 ≤ (cost.mean i).coefficient)
    (k : Fin 3) (y : ℝ) (b : «ι») (z : X)
    (localCost : ∀ a, (key a).support.card ≤ 1 → (site.chart b).symm z ∈ ballₕ (cell a) →
      let N := quarticFeedbackSourceOrder m depthₛ k
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      registeredEnvelopeAt pureWeight (mixedGridLabel G.labels) ((live).phase b)
        ((live).wavelength b) (site.chart b) a N v z (allowanceₕ bound)) :
    registeredHarmonicObservation (q:=q) j β basis i site phase wave G
      r m cost inverse normal harm p k y b z := by
  refine registered_harmonic_readings (q:=q) j β basis i site phase wave G r m cost inverse
    cover normal harm p o mesh index body maskOn unique collar rooms many loss placed bound
    entered half free positive k y b z ?_
  intro a ha hit
  have selected : key a ∈ selectedReturnWordSet (G.palette (cell a)) ((stageᵢ).val+2)
      (G.body (cell a)) ((live).forcing U V Z stageᵢ (G.origin (cell a))) :=
    (mixedGridIndex G.labels a).2.property
  have l1 := (selectedReturnWordSet_spec selected).2.2.1
  exact registered_envelope_velocity pureWeight (mixedGridLabel G.labels) ((live).phase b)
    ((live).wavelength b) (site.chart b) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) a
    (quarticFeedbackSourceOrder m depthₛ k)
    ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ z
    (allowanceₕ bound) (l1.trans (by exact_mod_cast (show (stageᵢ).val+2 ≤ 4 by omega)))
    (localCost a ha (placed a ha hit))

/-- The combined exact velocity window for the next visit. Here the
mask count is used for mixed modes, and the larger harmonic count
enters only through the separately reserved ceiling. -/
theorem registered_window_of_envelopes (selected : selected₀)
    (stored : (∀ a, (key a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
        registeredReturnedRows (q:=q) j β basis site phase wave G r m chosenRaw cost normal geometry data modes ∧
        registeredPaidCells (q:=q) j β basis site phase wave G r m cost geometry inverse)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (placed : ∀ a, (key a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cell a))
    (bound : ℝ≥0)
    (entered : site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount bound (par₀).η)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (free : normal.count = 0 ∨ (cost.mean i).loss = 0)
    (positive : 1 ≤ (cost.mean i).coefficient)
    (k : Fin 3) (earlier : stageᵢ < k) (y : ℝ) (kind : band₀ y) (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (localCost : ∀ a, (key a).support.card ≤ 1 → (site.chart b).symm z ∈ ballₕ (cell a) →
      let N := quarticFeedbackSourceOrder m depthₛ k
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      registeredEnvelopeAt pureWeight (mixedGridLabel G.labels) ((live).phase b)
        ((live).wavelength b) (site.chart b) a N v z (allowanceₕ bound)) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (live).observedVelocityWindow actual b (quarticFeedbackSourceOrder m depthₛ k) v
      ((pbook₀).2 i.succ) tau₀ (i.val+1) z := by
  exact registered_return_window (q:=q) j β basis i site phase wave G r m cost inverse
    cover normal data modes harm p selected stored (Or.inr rooms) overlap many loss half k earlier y kind b z hz
    (registered_harmonic_observation (q:=q) j β basis i site phase wave G r m cost inverse
      cover normal harm p o mesh index body maskOn unique collar rooms many loss placed bound
      entered half free positive k y b z localCost)

/-- Use the whole fixed outer cutoff. A returned harmonic slot may
extend beyond the support of the partition. -/
def registeredHarmonicAtlasPrice (A : BufferedScalarAtlas «ι» n M) (m d : ℕ) : ℝ≥0 :=
  returnedVelocityAtlasBudget A A.observationBody (fun b ↦ (A.compact_observationBody b).isClosed)
    A.observationBody_subset_source m d

/-- Before widening a row, the unused eta part can pay for its local
loss. The change of scale itself only spends the beta part. -/
def registeredOwnerAllowance (bound : ℝ≥0) (h δ η : ℝ) (g k : ℕ) : ℝ :=
  (bound:ℝ)*h^(-((g+1:ℕ):ℝ)*η)*δ^(-3*(k:ℝ)/2)

private theorem registered_owner_charge {h δ a x y β₀ η : ℝ}
    (palette rate : ForcingSeedRate) (bound chart : ℝ≥0) (g k N : ℕ)
    (hh : 0 < h) (small : h ≤ 1) (hd : 0 < δ) (bp : 0 ≤ β₀) (ep : 0 ≤ η)
    (fromBand : x = a ∨ x = a+2*β₀) (toBand : y = a ∨ y = a+2*β₀)
    (order : N ≤ g+2) (loss : (palette.loss:ℝ)+((g+2:ℕ):ℝ) ≤ (rate.loss:ℝ)) :
    (chart:ℝ)*((max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N *
      registeredOwnerAllowance bound h δ η g k) ≤
    registeredSlotAllowance palette rate (chart*bound) h δ (β₀+η) η k := by
  have width := forcingSeed_width_ratio hh small bp (le_refl (0:ℝ)) fromBand toBand N
  rw [add_zero] at width
  have power : η+(palette.loss:ℝ)*(β₀+η)-(rate.loss:ℝ)*(β₀+η) ≤
      -(N:ℝ)*β₀ + -((g+1:ℕ):ℝ)*η := by
    have ticket := mul_le_mul_of_nonneg_right loss (add_nonneg bp ep)
    have fits := mul_le_mul_of_nonneg_right
      (show (N:ℝ) ≤ ((g+2:ℕ):ℝ) by exact_mod_cast order) bp
    push_cast at ticket fits ⊢
    linarith only [ticket,fits]
  have charged : (max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N * h^(-((g+1:ℕ):ℝ)*η) ≤
      h^(η+(palette.loss:ℝ)*(β₀+η)-(rate.loss:ℝ)*(β₀+η)) := by
    apply (mul_le_mul_of_nonneg_right width (Real.rpow_nonneg hh.le _)).trans
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh small power
  have paid := mul_le_mul_of_nonneg_left charged
    (show 0 ≤ (chart:ℝ)*(bound:ℝ)*δ^(-3*(k:ℝ)/2) by positivity)
  unfold registeredSlotAllowance registeredOwnerAllowance
  rw [NNReal.coe_mul]
  calc
    _ = (chart:ℝ)*(bound:ℝ)*δ^(-3*(k:ℝ)/2) *
        ((max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N*h^(-((g+1:ℕ):ℝ)*η)) := by ring
    _ ≤ _ := paid
    _ = _ := by ring

local notation "gradeₕ" => quarticFeedbackBase m depthₛ stageᵢ

theorem registered_harmonic_loss :
    (cost.primaryCount.loss:ℝ)+((gradeₕ+2:ℕ):ℝ) ≤ ((pureRate).loss:ℝ) := by
  have paid := prepaidGridBook_returned (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis m depthₛ buf₀ pricesₛ countₛ i
  have exponent := (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
    (buf₀ stageᵢ) gradeₕ depthₛ ((pricesₛ).det stageᵢ)).2
  have bound : cost.primaryCount.loss+((gradeₕ+2:ℕ):ℝ≥0) ≤ (pureRate).loss := by
    rw [paid,← exponent]
    refine le_trans ?_ (le_max_right _ _)
    apply add_le_add
    · refine le_trans ?_ (le_add_of_nonneg_left (by exact bot_le))
      exact le_mul_of_one_le_left (show 0 ≤ cost.primaryCount.loss from bot_le)
        (by exact_mod_cast (show 1 ≤ i.val+2 by omega))
    · refine le_trans ?_ (le_add_of_nonneg_left (by exact bot_le))
      exact le_add_of_nonneg_left (by exact bot_le)
  exact_mod_cast bound

/-- A pair of readings in its own chart at one of the two genuine
widths. The set where the jets are estimated need only contain the
physical support. -/
def registeredOwnerJets (W : Weight) (a : Fin W.weight.count)
    (s : «ι») (N : ℕ) (width : Pos) (fee : ℝ) : Prop :=
  let T := WeightCarrierTable.integer W.weight W.label ((live).phase s) ((live).wavelength s)
  ∃ Ω : Set X, IsOpen Ω ∧ Ω ⊆ (site.chart s).target ∧
    tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆ (site.chart s).symm '' Ω ∧
    ForcingJet N width Ω Ω (fun y ↦ (fullIntegerVelocityOperators T (site.chart s) y (some a)).1) fee ∧
    ForcingJet N width Ω Ω (fun y ↦ (fullIntegerVelocityOperators T (site.chart s) y (some a)).2) fee

private theorem registered_owner_at_observer (W : Weight) (a : Fin W.weight.count)
    (s b : «ι») (z : X) (hz : z ∈ site.obs b)
    (hit : (site.chart b).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a))
    (regions : «ι» → Set M) (compact : ∀ t, IsClosed (regions t))
    (located : ∀ t, regions t ⊆ (site.atlas.chart t).source)
    (present : (site.chart b).symm z ∈ regions s)
    (m d : ℕ) (k : Fin 3) (N₀ : ℕ) (width v : Pos) (hv : (v:ℝ) ≤ 1)
    (fee total : ℝ) (localJets : registeredOwnerJets site phase wave W a s N₀ width fee) :
    let N := quarticFeedbackSourceOrder m d k
    let T := WeightCarrierTable.integer W.weight W.label ((live).phase b) ((live).wavelength b)
    let chart := returnedVelocityAtlasBudget site.atlas regions compact located m d
    N ≤ N₀ → (chart:ℝ)*((max 1 ((v:ℝ)/(width:ℝ)))^N*fee) ≤ total →
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators T (site.chart b) y (some a)).1) total ∧
      ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators T (site.chart b) y (some a)).2) total := by
  intro N T chart order paid
  obtain ⟨Ω,opened,inside,covered,re,im⟩ := localJets
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  have avail : (site.chart b).symm z ∈ (site.chart s).source :=
    located s present
  have atSource : site.chart s ((site.chart b).symm z) ∈ Ω := by
    obtain ⟨w,hw,back⟩ := covered hit
    rw [← back,(site.chart s).right_inv (inside hw)]
    exact hw
  let transition := fun p ↦ site.atlas.returnedVelocityTransition regions compact located p
  have bill := site.atlas.integerPacketTransitionCost_spec regions compact located N
  obtain ⟨O,op,mark,left,right⟩ :=
    returnedVelocity_at_observer W site phase wave s b (some a) N v hv Ω Ω opened z target avail
      (transition N) (by exact_mod_cast bill.1) atSource atSource
      (fun t ht hN ↦ bill.2 site.center site.scale site.smallScale _ _ z hz present t ht (by omega))
      _ ⟨re.change_width (v:=v) order Subset.rfl Subset.rfl,
         im.change_width (v:=v) order Subset.rfl Subset.rfl⟩
  have price : returnedVelocityChartPrice (transition N) N ≤ chart :=
    Finset.single_le_sum (f:=fun t : Fin 3 ↦
      returnedVelocityChartPrice (transition (quarticFeedbackSourceOrder m d t)) (quarticFeedbackSourceOrder m d t))
      (fun _ _ ↦ bot_le) (Finset.mem_univ k)
  have coveredFee := (mul_le_mul_of_nonneg_right
    (show (returnedVelocityChartPrice (transition N) N:ℝ) ≤ (chart:ℝ) by exact_mod_cast price)
    (show 0 ≤ (max 1 ((v:ℝ)/(width:ℝ)))^N*fee from
      mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) re.budget.2.1)).trans paid
  exact ⟨O,op,mark,left.increase coveredFee,right.increase coveredFee⟩

/-- Move an actual slot from the owner chart to every later observer,
including the case of a harmonic window meeting a different cell's
mask. Only the owner's two velocity jets are needed. -/
theorem registered_window_of_material_owner (selected : selected₀)
    (stored : (∀ a, (key a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
        registeredReturnedRows (q:=q) j β basis site phase wave G r m chosenRaw cost normal geometry data modes ∧
        registeredPaidCells (q:=q) j β basis site phase wave G r m cost geometry inverse)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (placed : ∀ a, (key a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cell a))
    (regions : «ι» → Set M) (compact : ∀ t, IsClosed (regions t))
    (located : ∀ t, regions t ⊆ (site.atlas.chart t).source) (owner : ℝ≥0)
    (entered : site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount
      (returnedVelocityAtlasBudget site.atlas regions compact located m depthₛ * owner) (par₀).η)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (free : normal.count = 0 ∨ (cost.mean i).loss = 0)
    (positive : 1 ≤ (cost.mean i).coefficient)
    (k : Fin 3) (earlier : stageᵢ < k) (y : ℝ) (kind : band₀ y) (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (owners : ∀ a, (key a).support.card ≤ 1 → ∃ (s : «ι») (x : ℝ), band₀ x ∧
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ regions s ∧
      registeredOwnerJets site phase wave (⟨pureWeight,mixedGridLabel G.labels⟩ : Weight)
        a s (gradeₕ+2)
        ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        (registeredOwnerAllowance owner site.amplitude site.δ (par₀).η gradeₕ (i.val+1))) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (live).observedVelocityWindow actual b (quarticFeedbackSourceOrder m depthₛ k) v
      ((pbook₀).2 i.succ) tau₀ (i.val+1) z := by
  let chart := returnedVelocityAtlasBudget site.atlas regions compact located m depthₛ
  refine registered_return_window (q:=q) j β basis i site phase wave G r m cost inverse
    cover normal data modes harm p selected stored (Or.inr rooms) overlap many loss half k earlier y kind b z hz ?_
  refine registered_harmonic_readings (q:=q) j β basis i site phase wave G r m cost inverse
    cover normal harm p o mesh index body maskOn unique collar rooms many loss placed (chart*owner)
    entered half free positive k y b z ?_
  intro a ha hit
  obtain ⟨s,x,old,covered,jets⟩ := owners a ha
  have y0 : 0 ≤ y := by
    rcases kind with eq | eq
    · rw [eq]; exact (blockExponent_pos r).le
    · rw [eq]; exact add_nonneg (blockExponent_pos r).le (mul_nonneg (by norm_num) (par₀).beta_pos.le)
  have unit : Real.sqrt (site.amplitude^y) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small y0)).trans_eq Real.sqrt_one
  have rank := quarticFeedback_earlier_order m depthₛ stageᵢ k earlier
  have tariff := registered_harmonic_loss (q:=q) j β basis i site r m cost inverse
  have charged := registered_owner_charge cost.primaryCount pureRate owner chart gradeₕ (i.val+1)
    (quarticFeedbackSourceOrder m depthₛ k) site.positive site.small
    (show 0 < site.δ from Real.rpow_pos_of_pos site.positive _) (par₀).beta_pos.le (par₀).eta_pos.le
    old kind rank tariff
  exact registered_owner_at_observer site phase wave (⟨pureWeight,mixedGridLabel G.labels⟩ : Weight)
    a s b z hz hit regions compact located (covered hit) m depthₛ k (gradeₕ+2) _
    ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    unit _ _ jets rank charged

/-- A source-grid owner is one valid choice of material chart. The
support of a selected slot is inside its fixed physical cutoff. -/
theorem registered_grid_slot_owner
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius) (a : Fin G.count) :
    ballₕ (cell a) ⊆ site.atlas.observationBody (G.origin (cell a)) := by
  have selectedWord : key a ∈ selectedReturnWordSet (G.palette (cell a)) ((stageᵢ).val+2)
      (G.body (cell a)) ((live).forcing U V Z stageᵢ (G.origin (cell a))) :=
    (mixedGridIndex G.labels a).2.property
  obtain ⟨w,hw,_⟩ := (selectedReturnWordSet_spec selectedWord).2.2.2
  rw [body] at hw
  have seen := physicalGrid_closedBall_observed site o mesh (G.origin (cell a))
    (index (cell a)) ⟨w,hw⟩ collar
  rintro _ ⟨x,hx,rfl⟩
  have point := seen hx
  change x ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff (G.origin (cell a)))
    (site.center (G.origin (cell a))) site.scale) at point
  rw [nativeOuterCutoff_tsupport] at point
  exact ⟨site.center (G.origin (cell a))+(site.scale:ℝ) • x,point,rfl⟩

/-- Specialization when the slot was placed in the cell chart itself. -/
theorem registered_window_of_owner (selected : selected₀)
    (stored : (∀ a, (key a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
        registeredReturnedRows (q:=q) j β basis site phase wave G r m chosenRaw cost normal geometry data modes ∧
        registeredPaidCells (q:=q) j β basis site phase wave G r m cost geometry inverse)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (placed : ∀ a, (key a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cell a))
    (owner : ℝ≥0)
    (entered : site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount
      (registeredHarmonicAtlasPrice site.atlas m depthₛ * owner) (par₀).η)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (free : normal.count = 0 ∨ (cost.mean i).loss = 0)
    (positive : 1 ≤ (cost.mean i).coefficient)
    (k : Fin 3) (earlier : stageᵢ < k) (y : ℝ) (kind : band₀ y) (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (owners : ∀ a, (key a).support.card ≤ 1 → ∃ x : ℝ, band₀ x ∧
      registeredOwnerJets site phase wave (⟨pureWeight,mixedGridLabel G.labels⟩ : Weight)
        a (G.origin (cell a)) (gradeₕ+2)
        ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        (registeredOwnerAllowance owner site.amplitude site.δ (par₀).η gradeₕ (i.val+1))) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (live).observedVelocityWindow actual b (quarticFeedbackSourceOrder m depthₛ k) v
      ((pbook₀).2 i.succ) tau₀ (i.val+1) z := by
  refine registered_window_of_material_owner (q:=q) j β basis i site phase wave G r m cost inverse
    cover normal data modes harm p o mesh index selected stored overlap body maskOn unique collar
    rooms many loss placed site.atlas.observationBody (fun s ↦ (site.atlas.compact_observationBody s).isClosed)
    site.atlas.observationBody_subset_source owner entered half free positive k earlier y kind b z hz ?_
  intro a ha
  obtain ⟨x,old,jets⟩ := owners a ha
  exact ⟨G.origin (cell a),x,old,(placed a ha).trans
    (registered_grid_slot_owner i site phase wave G o mesh index body collar a),jets⟩

/-- Use the quadratic output itself, including its selected mixed
letters. The next mean is identically zero by the character of each
actual quadratic label. This does not require a small numerical
coefficient for either of the quadratic mean tariffs. -/
theorem registered_cubic_mean
    (A : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (first : MaterialGridMeanData (q:=q) j β basis site phase wave r m chosenRaw cost U U U 0)
    (values : QuarticComponentData n «ι» A.count)
    (fields : Fin A.count → QuarticModeField n M)
    (primary : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean = 0) :
    let out := (⟨QuarticWeight.fromComponents values.wavelength
      (finiteNormalMean Finset.univ first.summands) fields, mixedGridLabel A.labels⟩ : Weight)
    ∃ mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m chosenRaw cost U out U 1,
      mean.count = 0 ∧ (∀ b z, mean.value b z = 0) ∧ (∀ b z k, mean.error b z k = 0) := by
  intro out
  have selected (a : Fin out.weight.count) :
      ∃ (b : «ι») (palette : Finset κ) (O : Set X),
        out.label a ∈ selectedReturnWordSet palette 2 O ((live).forcing U U U 0 b) := by
    let c := mixedGridCell A.labels a
    exact ⟨A.origin c,A.palette c,A.body c,(mixedGridIndex A.labels a).2.property⟩
  exact ⟨selectedQuadratic_cubicMeanData (q:=q) j β basis site phase wave r m chosenRaw cost
    U out U primary zero selected,rfl,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩

#print axioms registeredHarmonicCap
#print axioms registered_harmonic_cap_pos
#print axioms registeredSlotAllowance
#print axioms registeredEnvelopeAt
#print axioms registered_envelope_velocity
#print axioms registered_harmonic_observation
#print axioms registered_window_of_envelopes
#print axioms registeredHarmonicAtlasPrice
#print axioms registeredOwnerAllowance
#print axioms registered_harmonic_loss
#print axioms registeredOwnerJets
#print axioms registered_window_of_material_owner
#print axioms registered_grid_slot_owner
#print axioms registered_window_of_owner
#print axioms registered_cubic_mean

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
