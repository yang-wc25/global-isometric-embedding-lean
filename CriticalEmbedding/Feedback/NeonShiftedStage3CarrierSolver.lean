import CriticalEmbedding.Feedback.NeonDisplacedMeanAndGridLift
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# Shifted Stage-2 Homogeneous Appends and Direct Stage-3 Carrier Solver (`mass ≤ 4`)

This module closes the direct Stage-2 → Stage-3 architectural bridge discovered across
Seats 00 and 02, completely bypassing the fixed-`U` three-wing polarization `ker(II_G)`
obstruction proved in `NeonDisplacedMeanAndGridLift`:

1. **Homogeneous Stage-2 shifts (`appendWeight`, `appendMixed`) and `2 + 3 = 5` budget addition**:
   - At Stage 2 (`i = 1`, cubic stage), `cubicMaterialGridMeanData` has `value = 0` and
     `error = 0`, so `RegisteredSplitStage.solve_of_meanCap` / `.solve_zero_mean` uses only
     `0 + 1 + 1 = 2` out of the `5` allowed budget units — freeing **`3` full units**!
   - Appending any Stage-2 homogeneous normal shift `H` solving `QuarticComponentSolve ... 2 0 ... 3 3 {H.weight}`
     via `Z := appendMixed Z₀ H` keeps total Stage-2 cost within `2 + 3 = 5`
     (`quarticWeightPrices_append_homogeneous`, `quarticComponentSolve_append_homogeneous`,
     `shifted_stage2_componentSolve`).

2. **`LocalCarrierAncestry`, `hasLetterOrder`, `carriedByRooms`, `roomPaletteBound`,
   `observedVelocityWindow`, and Stage-3 `mass ≤ 4` invariance under `appendMixed Z₀ H`**:
   - Even though `Z := appendMixed Z₀ H` need NOT satisfy `L.uses Z (L.forcing U V U 1)`
     (since `H` injects primary labels where `forcing 1` may vanish), `Z` unconditionally
     preserves `LocalCarrierAncestry L Z 3`, `hasLetterOrder 3`, `carriedByRooms`,
     `roomPaletteBound`, and slow-width `observedVelocityWindow`!
   - Every pairwise interaction in Stage-3 forcing `L.forcing U V Z 2` (`gram(U, Z)`,
     `gram(Z, U)`, `gram(V, V)`) combines degrees `(1, 3)` or `(2, 2)`, so **every active
     integer word has `l¹`-mass `≤ 4`** (`CarrierAncestryAt.stage3Forcing_tableOn`,
     `stage3Forcing_selected_mass_le_four`) — standard canonical `R.buffered.words` works
     with ZERO `massCap = 6` degradation and ZERO `L.uses Z (L.forcing U V U 1)` hypothesis!

3. **Direct Stage-3 split-mode carrier solver (`Stage3LocalAncestry`,
   `purchase_stage3_mixed_entries_of_localAncestry`, `stage3_solve_of_shifted_material_grid`)**:
   - Takes `RegisteredGridSpectrum live U V Z 2 Cut`, `Stage3LocalAncestry live U V Z countRate loss`,
     a single-letter harmonic solver (`|l.support| ≤ 1`), multi-letter `MaterialWordPatch.Measured`
     (`2 ≤ |l.support|`, `mass ≤ 4`, standard `R.buffered.words`), slow-width
     `observedVelocityWindow` for `(U, V, Z₀, H)`, and Stage-3 mean data (`Stage3MeanPacket`,
     `MaterialGridMeanData ... 2`, or `CommonGridFourthNormalMeans`), and produces
     `QuarticComponentSolve live.chart live.obs 3 (quarticFourthForcing U.weight V.weight Z.weight) ... 5 5 {W₄}`.

4. **End-to-end wiring into `PhysicalQuarticPacketSolve`**:
   - `physical_packet_of_shifted_stage2_and_stage3_split_carrier` (Stage 0 `U` [price 1] +
     Stage 1 `V` [price 5] + shifted Stage 2 `Z := appendMixed Z₀ H` [price `2 + 3 = 5`] +
     Stage 3 `W₄` [price 5] via `Stage3MeanPacket` / `MaterialWordPatch.Measured` → `PhysicalQuarticPacketSolve`).
   - `physical_packet_of_shifted_stage2_and_common_normal_exit` (same shifted Stage 2 wired
     to `CommonGridFourthNormalMeans` at exit width `w ≤ site.δ` → `PhysicalQuarticPacketSolve`).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open NeonFourthDisplaced NeonHighDegreeCarrier NeonDisplacedMeanGrid

namespace NeonShiftedStage3

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ### Section 1: Homogeneous shift appending and Stage-2 `2 + 3 = 5` budget addition -/

section AppendWeightAndHomogeneousShift

variable {κ «ι» M : Type*} {n : ℕ} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Append two `QuarticWeight`s by summing their global means and concatenating their finite
mode tables via `Fin.addCases`. -/
def appendWeight (W₁ W₂ : QuarticWeight n M) : QuarticWeight n M where
  count := W₁.count + W₂.count
  mean := W₁.mean + W₂.mean
  realField := Fin.addCases W₁.realField W₂.realField
  imagField := Fin.addCases W₁.imagField W₂.imagField
  meanSmooth := W₁.meanSmooth.add W₂.meanSmooth
  realSmooth := fun j ↦
    Fin.addCases (motive := fun j ↦ ContMDiff IM IY ∞ (Fin.addCases W₁.realField W₂.realField j))
      (fun i ↦ by simpa only [Fin.addCases_left] using W₁.realSmooth i)
      (fun k ↦ by simpa only [Fin.addCases_right] using W₂.realSmooth k) j
  wavelength := Fin.addCases W₁.wavelength W₂.wavelength

theorem appendWeight_field (W₁ W₂ : QuarticWeight n M) :
    (appendWeight W₁ W₂).field = W₁.field + W₂.field := by
  unfold QuarticWeight.field appendWeight
  dsimp only
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin W₁.count, Fin.addCases W₁.realField W₂.realField (Fin.castAdd W₂.count i)) =
      ∑ i : Fin W₁.count, W₁.realField i :=
    Finset.sum_congr rfl fun i _ ↦ Fin.addCases_left i
  have h2 : (∑ j : Fin W₂.count, Fin.addCases W₁.realField W₂.realField (Fin.natAdd W₁.count j)) =
      ∑ j : Fin W₂.count, W₂.realField j :=
    Finset.sum_congr rfl fun j _ ↦ Fin.addCases_right j
  rw [h1, h2]
  abel

/-- Append two `MixedPhysicalWeight`s preserving all labels via `Fin.addCases`. -/
def appendMixed (W₁ W₂ : Weight) : Weight where
  weight := appendWeight W₁.weight W₂.weight
  label := Fin.addCases W₁.label W₂.label

theorem appendMixed_field (W₁ W₂ : Weight) :
    (appendMixed W₁ W₂).weight.field = W₁.weight.field + W₂.weight.field :=
  appendWeight_field W₁.weight W₂.weight

omit [IsManifold IM ∞ M] in
private theorem nativePacketBound_add_local {e : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f g : M → Y} (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g) {P R : ℝ}
    (hfP : NativePacketBound e z m δ f P) (hgR : NativePacketBound e z m δ g R) :
    NativePacketBound e z m δ (f + g) (P + R) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hfP.1 hgR.1), ?_⟩
  intro j hj
  have hreg (u : M → Y) (hu : ContMDiff IM IY ∞ u) : ContDiffAt ℝ (j + 1 : ℕ) (u ∘ (e.symm : X → M)) z :=
    ((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have hcomp : ((f + g) ∘ (e.symm : X → M)) = (f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M)) := rfl
  rw [hcomp, iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz,
    iteratedFDeriv_add_apply (hreg f hf) (hreg g hg)]
  have h1 := hfP.2 j hj
  have h2 := hgR.2 j hj
  rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz] at h1 h2
  calc
    δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z +
        iteratedFDeriv ℝ (j + 1) (g ∘ (e.symm : X → M)) z‖
        ≤ δ ^ j * (‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖ +
            ‖iteratedFDeriv ℝ (j + 1) (g ∘ (e.symm : X → M)) z‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ j)
    _ = δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖ +
          δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (g ∘ (e.symm : X → M)) z‖ := mul_add _ _ _
    _ ≤ P + R := add_le_add h1 h2

omit [IsManifold IM ∞ M] in
private theorem linearStrain_add_right (σ : ℝ) (F U₁ U₂ : M → Y)
    (hU₁ : ContMDiff IM IY ∞ U₁) (hU₂ : ContMDiff IM IY ∞ U₂)
    (x : M) (v w : TangentSpace IM x) :
    linearStrain (I := IM) σ F (U₁ + U₂) x v w =
      linearStrain (I := IM) σ F U₁ x v w + linearStrain (I := IM) σ F U₂ x v w := by
  have hvel : actualVelocity (I := IM) (U₁ + U₂) x =
      actualVelocity (I := IM) U₁ x + actualVelocity (I := IM) U₂ x :=
    ambientDerivative_add U₁ U₂ hU₁ hU₂ x
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) (U₁ + U₂) x w) +
      inner ℝ (actualVelocity (I := IM) (U₁ + U₂) x v) (actualVelocity (I := IM) F x w)) =
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) U₁ x w) +
      inner ℝ (actualVelocity (I := IM) U₁ x v) (actualVelocity (I := IM) F x w)) +
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) U₂ x w) +
      inner ℝ (actualVelocity (I := IM) U₂ x v) (actualVelocity (I := IM) F x w))
  rw [hvel]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

omit [IsManifold IM ∞ M] in
private theorem quarticPacketComponent_zero_eq (e : OpenPartialHomeomorph M X) (a d y : X) :
    quarticPacketComponent e a d (0 : Tensor) y = 0 := by
  change (0 : Tensor) (e.symm y) (inverseChartTangent e y a) (inverseChartTangent e y d) = 0
  rfl

private theorem fin_addCases_sum {m₁ m₂ : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin m₁ → α) (g : Fin m₂ → α) :
    (∑ j : Fin (m₁ + m₂), Fin.addCases f g j) = (∑ i : Fin m₁, f i) + (∑ k : Fin m₂, g k) := by
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Fin.addCases_left i
  · exact Finset.sum_congr rfl fun k _ ↦ Fin.addCases_right k

private theorem fin_addCases_apply_pair {m₁ m₂ : ℕ} {α β γ : Type*}
    (f₁ : Fin m₁ → α) (f₂ : Fin m₂ → α) (g₁ : Fin m₁ → β) (g₂ : Fin m₂ → β) (op : α → β → γ)
    (j : Fin (m₁ + m₂)) :
    op (Fin.addCases f₁ f₂ j) (Fin.addCases g₁ g₂ j) =
      Fin.addCases (fun i ↦ op (f₁ i) (g₁ i)) (fun k ↦ op (f₂ k) (g₂ k)) j := by
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
  · simp only [Fin.addCases_left]
  · simp only [Fin.addCases_right]

/-- Append a homogeneous solution `W₂` (forcing `0`, budget `(K₂, E₂)`) to any weight `W₁`
(forcing `H`, budget `(K₁, E₁)`) at the level of `QuarticWeightPrices`, adding both budgets! -/
def quarticWeightPrices_append_homogeneous {i : Fin 4} {H : Tensor}
    {W₁ W₂ : QuarticWeight n M} {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X}
    {m : ℕ} {t σ h v K₁ E₁ K₂ E₂ : ℝ}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (hv : 0 ≤ v)
    (q₁ : QuarticWeightPrices i H W₁ F e z m t σ h v K₁ E₁)
    (q₂ : QuarticWeightPrices i 0 W₂ F e z m t σ h v K₂ E₂) :
    QuarticWeightPrices i H (appendWeight W₁ W₂) F e z m t σ h v (K₁ + K₂) (E₁ + E₂) where
  meanPrice := q₁.meanPrice + q₂.meanPrice
  packetPrice := Fin.addCases q₁.packetPrice q₂.packetPrice
  errorPrice := fun k ↦ q₁.errorPrice k + q₂.errorPrice k
  mean := nativePacketBound_add_local he hz hv W₁.meanSmooth W₂.meanSmooth q₁.mean q₂.mean
  packet := fun j ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · simpa only [appendWeight, Fin.addCases_left] using q₁.packet i
    · simpa only [appendWeight, Fin.addCases_right] using q₂.packet k
  degree := by
    change |t| ^ (i.val + 1) * ((q₁.meanPrice + q₂.meanPrice) +
          ∑ j : Fin (W₁.count + W₂.count), Fin.addCases q₁.packetPrice q₂.packetPrice j) ≤
        (K₁ + K₂) * (h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i.val : ℝ) / 2))
    rw [fin_addCases_sum]
    have hsum : |t| ^ (i.val + 1) * ((q₁.meanPrice + q₂.meanPrice) +
          ((∑ j, q₁.packetPrice j) + ∑ j, q₂.packetPrice j)) =
        |t| ^ (i.val + 1) * (q₁.meanPrice + ∑ j, q₁.packetPrice j) +
        |t| ^ (i.val + 1) * (q₂.meanPrice + ∑ j, q₂.packetPrice j) := by ring
    rw [hsum, add_mul]
    exact add_le_add q₁.degree q₂.degree
  error := fun k hk ↦ by
    rw [mul_add, add_mul]
    exact add_le_add (q₁.error k hk) (q₂.error k hk)
  slot := fun k hk a d ↦ by
    obtain ⟨s₁⟩ := q₁.slot k hk a d
    obtain ⟨s₂⟩ := q₂.slot k hk a d
    let O := s₁.window ∩ s₂.window
    have hO : IsOpen O := s₁.isOpen.inter s₂.isOpen
    have hzO : z ∈ O := ⟨s₁.mem, s₂.mem⟩
    let car : Fin (W₁.count + W₂.count) → X → ℂ :=
      Fin.addCases (motive := fun _ ↦ X → ℂ) s₁.carrier s₂.carrier
    let pri : Fin (W₁.count + W₂.count) → X → ℂ :=
      Fin.addCases (motive := fun _ ↦ X → ℂ) s₁.principal s₂.principal
    let tr : Fin (W₁.count + W₂.count) → X → ℂ :=
      Fin.addCases (motive := fun _ ↦ X → ℂ) s₁.transport s₂.transport
    let tfee : Fin (W₁.count + W₂.count) → ℝ :=
      Fin.addCases (motive := fun _ ↦ ℝ) s₁.transportFee s₂.transportFee
    have hmean_eq : ∀ y : X,
        (quarticPacketComponent e a d H y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F (W₁.mean + W₂.mean)) y -
          ∑ j : Fin (W₁.count + W₂.count), (car j y * pri j y).re) =
        (quarticPacketComponent e a d H y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₁.mean) y -
          ∑ j₁ : Fin W₁.count, (s₁.carrier j₁ y * s₁.principal j₁ y).re) +
        (quarticPacketComponent e a d 0 y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₂.mean) y -
          ∑ j₂ : Fin W₂.count, (s₂.carrier j₂ y * s₂.principal j₂ y).re) := by
      intro y
      have hlin : quarticPacketComponent e a d (linearStrain (I := IM) σ F (W₁.mean + W₂.mean)) y =
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₁.mean) y +
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₂.mean) y :=
        linearStrain_add_right σ F W₁.mean W₂.mean W₁.meanSmooth W₂.meanSmooth (e.symm y)
          (inverseChartTangent e y a) (inverseChartTangent e y d)
      have hsum : (∑ j : Fin (W₁.count + W₂.count), (car j y * pri j y).re) =
          (∑ j₁ : Fin W₁.count, (s₁.carrier j₁ y * s₁.principal j₁ y).re) +
          (∑ j₂ : Fin W₂.count, (s₂.carrier j₂ y * s₂.principal j₂ y).re) := by
        have heq (j : Fin (W₁.count + W₂.count)) :
            (car j y * pri j y).re =
            Fin.addCases (motive := fun _ ↦ ℝ)
              (fun j₁ ↦ (s₁.carrier j₁ y * s₁.principal j₁ y).re)
              (fun j₂ ↦ (s₂.carrier j₂ y * s₂.principal j₂ y).re) j :=
          fin_addCases_apply_pair s₁.carrier s₂.carrier s₁.principal s₂.principal
            (fun f g ↦ (f y * g y).re) j
        simp_rw [heq]
        exact fin_addCases_sum _ _
      rw [hlin, hsum, quarticPacketComponent_zero_eq]
      ring
    have hj₁ : QuarticComponentJet (fun y ↦ quarticPacketComponent e a d H y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₁.mean) y -
          ∑ j₁ : Fin W₁.count, (s₁.carrier j₁ y * s₁.principal j₁ y).re) z k v s₁.meanFee :=
      ⟨s₁.window, s₁.isOpen, s₁.mem, s₁.meanRegular, s₁.meanBound⟩
    have hj₂ : QuarticComponentJet (fun y ↦ quarticPacketComponent e a d 0 y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₂.mean) y -
          ∑ j₂ : Fin W₂.count, (s₂.carrier j₂ y * s₂.principal j₂ y).re) z k v s₂.meanFee :=
      ⟨s₂.window, s₂.isOpen, s₂.mem, s₂.meanRegular, s₂.meanBound⟩
    have hj := QuarticComponentJet.congr (fun y ↦ (hmean_eq y).symm)
      (QuarticComponentJet.add hv hj₁ hj₂)
    let O' := O ∩ hj.window
    have hO' : IsOpen O' := hO.inter hj.isOpen
    have hzO' : z ∈ O' := ⟨hzO, hj.mem⟩
    refine ⟨⟨O', hO', hzO', car, pri, tr,
      ?_, ?_, s₁.meanFee + s₂.meanFee, tfee,
      hj.reg.mono Set.inter_subset_right, ?_, ?_, ?_, ?_⟩⟩
    · intro j y hy
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simpa only [car, Fin.addCases_left] using s₁.nonzero j₁ y hy.1.1
      · simpa only [car, Fin.addCases_right] using s₂.nonzero j₂ y hy.1.2
    · intro y hy j
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simpa only [appendWeight, car, pri, tr, Fin.addCases_left] using s₁.demodulated y hy.1.1 j₁
      · simpa only [appendWeight, car, pri, tr, Fin.addCases_right] using s₂.demodulated y hy.1.2 j₂
    · intro j
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simpa only [appendWeight, car, tr, Fin.addCases_left] using
          (s₁.transportRegular j₁).mono (Set.inter_subset_left.trans Set.inter_subset_left)
      · simpa only [appendWeight, car, tr, Fin.addCases_right] using
          (s₂.transportRegular j₂).mono (Set.inter_subset_left.trans Set.inter_subset_right)
    · rw [iteratedFDerivWithin_of_isOpen k hO' hzO', ← iteratedFDerivWithin_of_isOpen k hj.isOpen hj.mem]
      exact hj.bound
    · intro j
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simp only [appendWeight, car, tr, tfee, Fin.addCases_left]
        rw [iteratedFDerivWithin_of_isOpen k hO' hzO', ← iteratedFDerivWithin_of_isOpen k s₁.isOpen s₁.mem]
        exact s₁.transportBound j₁
      · simp only [appendWeight, car, tr, tfee, Fin.addCases_right]
        rw [iteratedFDerivWithin_of_isOpen k hO' hzO', ← iteratedFDerivWithin_of_isOpen k s₂.isOpen s₂.mem]
        exact s₂.transportBound j₂
    · change (s₁.meanFee + s₂.meanFee) +
          ∑ j : Fin (W₁.count + W₂.count), Fin.addCases s₁.transportFee s₂.transportFee j ≤
        (q₁.errorPrice k + q₂.errorPrice k) * (‖a‖ * ‖d‖)
      rw [fin_addCases_sum]
      calc
        (s₁.meanFee + s₂.meanFee) + ((∑ j₁, s₁.transportFee j₁) + ∑ j₂, s₂.transportFee j₂)
            = (s₁.meanFee + ∑ j₁, s₁.transportFee j₁) + (s₂.meanFee + ∑ j₂, s₂.transportFee j₂) := by ring
        _ ≤ q₁.errorPrice k * (‖a‖ * ‖d‖) + q₂.errorPrice k * (‖a‖ * ‖d‖) :=
            add_le_add s₁.total s₂.total
        _ = (q₁.errorPrice k + q₂.errorPrice k) * (‖a‖ * ‖d‖) := (add_mul _ _ _).symm

/-- Append a homogeneous `QuarticComponentSolve` (`H = 0`, budget `(K₂, E₂)`) to any
`QuarticComponentSolve` (`H`, budget `(K₁, E₁)`), yielding budget `(K₁ + K₂, E₁ + E₂)` on
`{appendWeight W₁ W₂}`. In particular, Stage 2's zero-mean cubic solve `(2, 2)` plus a
homogeneous normal shift `(3, 3)` fits inside `(5, 5)`! -/
theorem quarticComponentSolve_append_homogeneous {chart : «ι» → OpenPartialHomeomorph M X}
    {obs : «ι» → Set X} {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ}
    {t σ h v K₁ E₁ K₂ E₂ : ℝ} {W₁ W₂ : QuarticWeight n M}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    (hv : 0 ≤ v)
    (s₁ : QuarticComponentSolve chart obs i H F m t σ h v K₁ E₁ {W₁})
    (s₂ : QuarticComponentSolve chart obs i 0 F m t σ h v K₂ E₂ {W₂}) :
    QuarticComponentSolve chart obs i H F m t σ h v (K₁ + K₂) (E₁ + E₂) {appendWeight W₁ W₂} := by
  classical
  obtain ⟨N₁, D₁, means₁, modes₁, hsub₁, hdeg₁, herr₁, ⟨P₁, hP₁, hmean₁⟩, hmod₁⟩ := s₁
  obtain ⟨N₂, D₂, means₂, modes₂, hsub₂, hdeg₂, herr₂, ⟨P₂, hP₂, hmean₂⟩, hmod₂⟩ := s₂
  choose V₁ hV₁ hready₁ using hmod₁ P₁ hP₁ hmean₁
  choose V₂ hV₂ hready₂ using hmod₂ P₂ hP₂ hmean₂
  have eqW₁ : QuarticWeight.fromComponents D₁.wavelength P₁ V₁ = W₁ :=
    hsub₁ ⟨P₁, hP₁, V₁, hV₁, rfl⟩
  have eqW₂ : QuarticWeight.fromComponents D₂.wavelength P₂ V₂ = W₂ :=
    hsub₂ ⟨P₂, hP₂, V₂, hV₂, rfl⟩
  let P : QuarticMeanField n M := ⟨P₁.field + P₂.field, P₁.smooth.add P₂.smooth⟩
  let V : Fin (N₁ + N₂) → QuarticModeField n M := Fin.addCases V₁ V₂
  let D₀ : QuarticComponentData n «ι» (N₁ + N₂) := {
    wavelength := Fin.addCases D₁.wavelength D₂.wavelength
    carrier := fun b ↦ Fin.addCases (D₁.carrier b) (D₂.carrier b)
    principal := fun b ↦ Fin.addCases (D₁.principal b) (D₂.principal b)
    meanValue := fun b z ↦ D₁.meanValue b z + D₂.meanValue b z
    packetValue := fun b z ↦ Fin.addCases (D₁.packetValue b z) (D₂.packetValue b z)
    meanError := fun b z k ↦ D₁.meanError b z k + D₂.meanError b z k
    packetError := fun b z k ↦ Fin.addCases (D₁.packetError b z k) (D₂.packetError b z k) }
  have hW_eq : QuarticWeight.fromComponents D₀.wavelength P V = appendWeight W₁ W₂ := by
    rw [← eqW₁, ← eqW₂]
    cases P₁; cases P₂
    dsimp only [QuarticWeight.fromComponents, appendWeight, D₀, P, V]
    congr 1
    · funext j; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j <;> simp
    · funext j; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j <;> simp
  refine ⟨N₁ + N₂, D₀, {P}, fun _ j ↦ {V j}, ?_, ?_, ?_, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro W ⟨P', hP', V', hV', rfl⟩
    have eP : P' = P := hP'
    have eV : V' = V := funext fun j ↦ hV' j
    subst P' V'
    exact hW_eq
  · intro b z hz
    dsimp only [D₀]
    rw [fin_addCases_sum]
    have hsum : |t| ^ (i.val + 1) * ((D₁.meanValue b z + D₂.meanValue b z) +
          ((∑ j, D₁.packetValue b z j) + ∑ j, D₂.packetValue b z j)) =
        |t| ^ (i.val + 1) * (D₁.meanValue b z + ∑ j, D₁.packetValue b z j) +
        |t| ^ (i.val + 1) * (D₂.meanValue b z + ∑ j, D₂.packetValue b z j) := by ring
    rw [hsum, add_mul]
    exact add_le_add (hdeg₁ b z hz) (hdeg₂ b z hz)
  · intro b z hz k hk
    dsimp only [D₀]
    rw [fin_addCases_sum]
    have hsum : |t| ^ (i.val + 1) * ((D₁.meanError b z k + D₂.meanError b z k) +
          ((∑ j, D₁.packetError b z k j) + ∑ j, D₂.packetError b z k j)) =
        |t| ^ (i.val + 1) * (D₁.meanError b z k + ∑ j, D₁.packetError b z k j) +
        |t| ^ (i.val + 1) * (D₂.meanError b z k + ∑ j, D₂.packetError b z k j) := by ring
    rw [hsum, add_mul]
    exact add_le_add (herr₁ b z hz k hk) (herr₂ b z hz k hk)
  · intro b z hz
    refine ⟨nativePacketBound_add_local (hchart b) (hobs b hz) hv P₁.smooth P₂.smooth
      (hmean₁ b z hz).1 (hmean₂ b z hz).1, ?_⟩
    intro k hk a d
    obtain ⟨j₁⟩ := (hmean₁ b z hz).2 k hk a d
    obtain ⟨j₂⟩ := (hmean₂ b z hz).2 k hk a d
    have hmean_eq : ∀ y : X,
        (quarticPacketComponent (chart b) a d H y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P.field) y -
          ∑ j : Fin (N₁ + N₂), (D₀.carrier b j y * D₀.principal b j a d y).re) =
        (quarticPacketComponent (chart b) a d H y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₁.field) y -
          ∑ j₁ : Fin N₁, (D₁.carrier b j₁ y * D₁.principal b j₁ a d y).re) +
        (quarticPacketComponent (chart b) a d 0 y -
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₂.field) y -
          ∑ j₂ : Fin N₂, (D₂.carrier b j₂ y * D₂.principal b j₂ a d y).re) := by
      intro y
      have hlin : quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P.field) y =
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₁.field) y +
          quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P₂.field) y :=
        linearStrain_add_right σ F P₁.field P₂.field P₁.smooth P₂.smooth ((chart b).symm y)
          (inverseChartTangent (chart b) y a) (inverseChartTangent (chart b) y d)
      have hsum : (∑ j : Fin (N₁ + N₂), (D₀.carrier b j y * D₀.principal b j a d y).re) =
          (∑ j₁ : Fin N₁, (D₁.carrier b j₁ y * D₁.principal b j₁ a d y).re) +
          (∑ j₂ : Fin N₂, (D₂.carrier b j₂ y * D₂.principal b j₂ a d y).re) := by
        have heq (j : Fin (N₁ + N₂)) :
            (D₀.carrier b j y * D₀.principal b j a d y).re =
            Fin.addCases (fun j₁ ↦ (D₁.carrier b j₁ y * D₁.principal b j₁ a d y).re)
              (fun j₂ ↦ (D₂.carrier b j₂ y * D₂.principal b j₂ a d y).re) j :=
          fin_addCases_apply_pair (D₁.carrier b) (D₂.carrier b) (D₁.principal b) (D₂.principal b)
            (fun f g ↦ (f y * g a d y).re) j
        simp_rw [heq]
        exact fin_addCases_sum _ _
      rw [hlin, hsum, quarticPacketComponent_zero_eq]
      ring
    have hadd := QuarticComponentJet.congr (fun y ↦ (hmean_eq y).symm)
      (QuarticComponentJet.add hv j₁ j₂)
    exact ⟨QuarticComponentJet.enlarge (le_of_eq (add_mul _ _ _).symm) hadd⟩
  · intro _ _ _ j
    refine ⟨V j, rfl, ?_⟩
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · intro b z hz
      simpa only [QuarticComponentData.ModeReady, D₀, V, Fin.addCases_left] using hready₁ j₁ b z hz
    · intro b z hz
      simpa only [QuarticComponentData.ModeReady, D₀, V, Fin.addCases_right] using hready₂ j₂ b z hz

/-- Unconditional antitone width narrowing on `QuarticComponentSolve` (`0 < w ≤ v`):
any component solve certified at sampling width `v` automatically holds at any smaller
exit width `w ≤ v` with the exact same weight and budgets! -/
theorem quarticComponentSolve_narrow_width {chart : «ι» → OpenPartialHomeomorph M X}
    {obs : «ι» → Set X} {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ}
    {t σ h v w K E : ℝ} {out : Set (QuarticWeight n M)}
    (hh : 0 ≤ h) (hw : 0 < w) (hfit : w ≤ v) (hK : 0 ≤ K)
    (raw : QuarticComponentSolve chart obs i H F m t σ h v K E out) :
    QuarticComponentSolve chart obs i H F m t σ h w K E out := by
  obtain ⟨N, D₀, means, modes, hsub, hdeg, herr, ⟨P, hP, hmean⟩, hmod⟩ := raw
  let narrow_jet {f : X → ℝ} {z : X} {k : ℕ} {fee : ℝ}
      (p : QuarticComponentJet f z k v fee) : QuarticComponentJet f z k w fee :=
    ⟨p.window, p.isOpen, p.mem, p.reg,
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hfit k) (norm_nonneg _)).trans p.bound⟩
  have narrow_native {f : M → Y} {e : OpenPartialHomeomorph M X} {z : X} {price : ℝ}
      (p : NativePacketBound e z (m + 2) v f price) : NativePacketBound e z (m + 2) w f price :=
    ⟨p.1, fun j hj ↦
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hfit j) (norm_nonneg _)).trans (p.2 j hj)⟩
  have hfee : v ^ (-3 * (i.val : ℝ) / 2) ≤ w ^ (-3 * (i.val : ℝ) / 2) := by
    rw [neg_mul, neg_div, Real.rpow_neg hw.le, Real.rpow_neg (hw.le.trans hfit)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le hfit (by positivity))
  choose V hV hready using hmod P hP hmean
  refine ⟨N, D₀, {P}, fun _ j ↦ {V j}, ?_, ?_, herr, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro W ⟨P', hP', V', hV', rfl⟩
    have eP : P' = P := hP'
    have eV : V' = V := funext fun j ↦ hV' j
    subst P' V'
    exact hsub ⟨P, hP, V, hV, rfl⟩
  · intro b z hz
    exact (hdeg b z hz).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfee (Real.rpow_nonneg hh _)) hK)
  · intro b z hz
    refine ⟨narrow_native (hmean b z hz).1, fun k hk a d ↦ ?_⟩
    obtain ⟨j⟩ := (hmean b z hz).2 k hk a d
    exact ⟨narrow_jet j⟩
  · intro _ _ _ j
    refine ⟨V j, rfl, fun b z hz ↦ ⟨narrow_native (hready j b z hz).1, fun k hk a d ↦ ?_⟩⟩
    obtain ⟨g⟩ := (hready j b z hz).2 k hk a d
    exact ⟨⟨g.transport, narrow_jet g.jet, g.nonzero, g.demodulated⟩⟩

/-- **Sharp budget reading for `RegisteredSplitStage`**:
if a `RegisteredSplitStage` spends at most `(M_cap, E_cap)` on its mean, its total
`QuarticComponentSolve` budget is `(M_cap + 2, E_cap + 2)` (mean `M_cap` + pure `1` + mixed `1`).
In particular, at Stage 2 (`i = 1`) with `cubicMaterialGridMeanData` (`M_cap = E_cap = 0`),
the cubic stage uses only **`(2, 2)`**, leaving **`(3, 3)`** free for a homogeneous normal shift! -/
theorem RegisteredSplitStage.solve_of_meanCap [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
    [T2Space M] [CompactSpace M] {J S F Cut : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [Fintype Cut] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ «ι» n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {raw : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight} {i : Fin 3}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost U V Z i Cut)
    {M_cap E_cap : ℝ} (hM : (cost.meanMovement i : ℝ) ≤ M_cap)
    (hE : (cost.meanError i : ℝ) ≤ E_cap) :
    let live := site.withMaterialPhases phase wave
    QuarticComponentSolve live.chart live.obs i.succ
      (mixedLowerForcing live.demand U.weight V.weight Z.weight i)
      live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ
      (M_cap + 2) (E_cap + 2) {A.output.weight} := by
  classical
  intro live
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
  let P := finiteNormalMean Finset.univ A.mean.summands
  have full := RegisteredGridSpectrum.physical_mean (q := q) site phase wave A.spectrum
    j β basis r m raw cost A.mean A.data A.read A.value A.error
  have width : 0 ≤ live.δ := Real.rpow_nonneg site.positive.le _
  have hsplit_sum {N : ℕ} (f : Fin N → ℝ) (p : Fin N → Prop) [DecidablePred p] :
      (∑ a : Fin N, f a) = (∑ a with p a, f a) + (∑ a with ¬ p a, f a) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have heq_filt : (Finset.univ.filter fun a : Fin A.spectrum.count ↦
        ¬ (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) =
      (Finset.univ.filter fun a : Fin A.spectrum.count ↦
        2 ≤ (mixedGridLabel A.spectrum.labels a).support.card) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine quarticComponentSolve_retain_field (N := grade) (K := M_cap + 2) (fee := E_cap + 2)
    (W := A.output.weight) ?_
    (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) i)
    site.positive.le width le_rfl le_rfl rfl
  refine ⟨A.spectrum.count, A.data, {P}, fun _ a ↦ {A.modes a}, ?_, ?_, ?_, ⟨P, rfl, full⟩, ?_⟩
  · rintro W ⟨P', hP', V', hV', rfl⟩
    have eP : P' = P := hP'
    have eV : V' = A.modes := funext fun a ↦ hV' a
    subst P' V'
    rfl
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmean_bd : (Real.sqrt live.amplitude) ^ (i.succ.val + 1) * A.data.meanValue b z ≤
        M_cap * (live.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
          live.δ ^ (-3 * (i.succ.val : ℝ) / 2)) := by
      rw [A.value]
      exact (A.mean.paidPosition b z hz).trans (mul_le_mul_of_nonneg_right hM
        (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg width _)))
    have h1 := (A.singlePrice b z hz).1
    have h2 := (A.mixedPrice b z hz).1
    rw [hsplit_sum (A.data.packetValue b z) (fun a ↦ (mixedGridLabel A.spectrum.labels a).support.card ≤ 1),
      heq_filt]
    have hdist : (Real.sqrt live.amplitude) ^ (i.succ.val + 1) *
          (A.data.meanValue b z +
            ((∑ a with (mixedGridLabel A.spectrum.labels a).support.card ≤ 1, A.data.packetValue b z a) +
             ∑ a with 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card, A.data.packetValue b z a)) =
        (Real.sqrt live.amplitude) ^ (i.succ.val + 1) * A.data.meanValue b z +
        (Real.sqrt live.amplitude) ^ (i.succ.val + 1) *
          (∑ a with (mixedGridLabel A.spectrum.labels a).support.card ≤ 1, A.data.packetValue b z a) +
        (Real.sqrt live.amplitude) ^ (i.succ.val + 1) *
          (∑ a with 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card, A.data.packetValue b z a) := by
      ring
    rw [hdist]
    linarith only [hmean_bd, h1, h2]
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmean_bd : (Real.sqrt live.amplitude) ^ (i.succ.val + 1) * A.data.meanError b z k ≤
        E_cap * live.amplitude ^ (2 + 1 / 8 : ℝ) := by
      rw [A.error]
      exact (A.mean.paidError b z hz k hk).trans
        (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg site.positive.le _))
    have h1 := (A.singlePrice b z hz).2 k hk
    have h2 := (A.mixedPrice b z hz).2 k hk
    rw [hsplit_sum (A.data.packetError b z k) (fun a ↦ (mixedGridLabel A.spectrum.labels a).support.card ≤ 1),
      heq_filt]
    have hdist : (Real.sqrt live.amplitude) ^ (i.succ.val + 1) *
          (A.data.meanError b z k +
            ((∑ a with (mixedGridLabel A.spectrum.labels a).support.card ≤ 1, A.data.packetError b z k a) +
             ∑ a with 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card, A.data.packetError b z k a)) =
        (Real.sqrt live.amplitude) ^ (i.succ.val + 1) * A.data.meanError b z k +
        (Real.sqrt live.amplitude) ^ (i.succ.val + 1) *
          (∑ a with (mixedGridLabel A.spectrum.labels a).support.card ≤ 1, A.data.packetError b z k a) +
        (Real.sqrt live.amplitude) ^ (i.succ.val + 1) *
          (∑ a with 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card, A.data.packetError b z k a) := by
      ring
    rw [hdist]
    linarith only [hmean_bd, h1, h2]
  · intro _ _ _ a
    refine ⟨A.modes a, rfl, ?_⟩
    by_cases small : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · exact A.singleMode a small
    · exact A.mixedMode a (by omega)

/-- Zero-mean specialization: when `cost.meanMovement i = 0` and `cost.meanError i = 0`
(as in Stage 2's `cubicMaterialGridMeanData`), `A.output` solves with budget **`(2, 2)`**. -/
theorem RegisteredSplitStage.solve_zero_mean [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
    [T2Space M] [CompactSpace M] {J S F Cut : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [Fintype Cut] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ «ι» n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {raw : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight} {i : Fin 3}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost U V Z i Cut)
    (hM : cost.meanMovement i = 0) (hE : cost.meanError i = 0) :
    let live := site.withMaterialPhases phase wave
    QuarticComponentSolve live.chart live.obs i.succ
      (mixedLowerForcing live.demand U.weight V.weight Z.weight i)
      live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ
      2 2 {A.output.weight} := by
  have h := RegisteredSplitStage.solve_of_meanCap A (M_cap := 0) (E_cap := 0)
    (by simp [hM]) (by simp [hE])
  simpa only [zero_add] using h

/-- **Shifted Stage-2 `2 + 3 = 5` Budget Theorem**:
appending a homogeneous normal shift `H` (budget `(3, 3)`) to a zero-mean cubic
`RegisteredSplitStage` `A₁` (budget `(2, 2)`) produces a valid Stage-2 `QuarticComponentSolve`
for `Z := appendMixed A₁.output H` with total budget **`(5, 5)`**! -/
theorem shifted_stage2_componentSolve [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
    [T2Space M] [CompactSpace M] {J S F Cut : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [Fintype Cut] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ «ι» n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {raw : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z₀_in : Weight}
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost U V Z₀_in 1 Cut)
    (hM : cost.meanMovement 1 = 0) (hE : cost.meanError 1 = 0)
    (H : Weight)
    (hH : let live := site.withMaterialPhases phase wave
      QuarticComponentSolve live.chart live.obs 2 0 live.reference m (Real.sqrt live.amplitude)
        live.σ live.amplitude live.δ 3 3 {H.weight}) :
    let live := site.withMaterialPhases phase wave
    QuarticComponentSolve live.chart live.obs 2 (quarticThirdForcing U.weight V.weight)
      live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ 5 5
      {(appendMixed A₁.output H).weight} := by
  intro live
  have h1 := RegisteredSplitStage.solve_zero_mean A₁ hM hE
  have hcomb := quarticComponentSolve_append_homogeneous
    (fun b ↦ nativeChart_mem_maximalAtlas (live.atlas.smoothChart b) _ _)
    (fun b z hz ↦ nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff b) _ _ hz)
    (Real.rpow_nonneg live.positive.le _) h1 hH
  rw [show (2 : ℝ) + 3 = 5 by norm_num] at hcomb
  exact hcomb

end AppendWeightAndHomogeneousShift

/-! ### Section 2: `LocalCarrierAncestry`, `roomPaletteBound`, `observedVelocityWindow`, and `mass ≤ 4` -/

section ShiftedAncestryAndVelocity

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- `CarrierAncestryAt` is closed under `appendMixed` whenever `d₁ ≤ d₀`. -/
theorem CarrierAncestryAt.appendMixed {L : Site} {Z₀ H : Weight} {d₀ d₁ : ℕ} {b : «ι»}
    {O : Set X} {P : Finset κ} (hd : d₁ ≤ d₀)
    (hZ₀ : CarrierAncestryAt L Z₀ d₀ b O P) (hH : CarrierAncestryAt L H d₁ b O P) :
    CarrierAncestryAt L (appendMixed Z₀ H) d₀ b O P := by
  change ∀ y ∈ O, ∀ a : Fin (Z₀.weight.count + H.weight.count),
    (L.chart b).symm y ∈
      tsupport (Fin.addCases Z₀.weight.realField H.weight.realField a) ∪
        tsupport (Fin.addCases Z₀.weight.imagField H.weight.imagField a) →
    Fin.addCases Z₀.label H.label a ∈ integerPrimaryWords P d₀
  intro y hy a
  refine Fin.addCases (fun i act ↦ ?_) (fun j act ↦ ?_) a
  · simp only [Fin.addCases_left] at act ⊢
    exact hZ₀ y hy i act
  · simp only [Fin.addCases_right] at act ⊢
    exact integerPrimaryWords_mono_degree hd (hH y hy j act)

/-- Any homogeneous shift `H` whose active modes carry `U`'s primary labels inside `cover`'s
bodies inherits `CarrierAncestryAt L H 1` on the exact same open patch and palette as `cover`. -/
theorem CarrierAncestryAt.of_primary_cover_shift {L : Site} {U H : Weight}
    (cover : MixedPrimaryCover L U) (b : «ι») (z : X) (hz : z ∈ L.obs b)
    (hshift : ∀ a : Fin H.weight.count, ∃ u : Fin U.weight.count,
      H.label a = U.label u ∧
      tsupport (H.weight.realField a) ∪ tsupport (H.weight.imagField a) ⊆
        (L.chart (cover.source u)).symm '' cover.body u) :
    ∃ (O : Set X) (P : Finset κ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart b).target ∧
      (P.card : ℝ) ≤ (cover.countRate : ℝ) * L.amplitude ^ (-(cover.loss : ℝ)) ∧
      CarrierAncestryAt L U 1 b O P ∧ CarrierAncestryAt L H 1 b O P := by
  classical
  have ht : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  obtain ⟨U₀, openU, center, hnear⟩ :=
    exists_primary_patch_at_observation L.chart cover.source cover.body cover.closed b z ht
  let O := U₀ ∩ (L.chart b).target
  let P := integerObservedPrimaries L.chart cover.source cover.body cover.primary b z
  have hcount : (P.card : ℝ) ≤ (cover.countRate : ℝ) * L.amplitude ^ (-(cover.loss : ℝ)) :=
    (show (P.card : ℝ) ≤ ((activeIntegerPacketModes L.chart cover.source cover.body b z).card : ℝ) by
      exact_mod_cast integerObservedPrimaries_card L.chart cover.source cover.body cover.primary b z).trans
      (cover.count b z hz)
  have hU : CarrierAncestryAt L U 1 b O P := by
    intro y hy u act
    have hbody : (L.chart b).symm y ∈ (L.chart (cover.source u)).symm '' cover.body u :=
      act.elim (fun h ↦ cover.realBody u h) (fun h ↦ cover.imagBody u h)
    have hact : u ∈ activeIntegerPacketModes L.chart cover.source cover.body b y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbody⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2
      (Or.inr ⟨cover.primary u, Finset.mem_image.mpr ⟨u, hnear y hy.1 hact, rfl⟩, cover.label u⟩))
  have hH : CarrierAncestryAt L H 1 b O P := by
    intro y hy a act
    obtain ⟨u, hlab, hsub⟩ := hshift a
    have hbody : (L.chart b).symm y ∈ (L.chart (cover.source u)).symm '' cover.body u := hsub act
    have hact : u ∈ activeIntegerPacketModes L.chart cover.source cover.body b y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbody⟩
    rw [hlab]
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2
      (Or.inr ⟨cover.primary u, Finset.mem_image.mpr ⟨u, hnear y hy.1 hact, rfl⟩, cover.label u⟩))
  exact ⟨O, P, openU.inter (L.chart b).open_target, ⟨center, ht⟩, Set.inter_subset_right,
    hcount, hU, hH⟩

/-- General union closure of `LocalCarrierAncestry` under `appendMixed` (independent palettes). -/
theorem LocalCarrierAncestry.appendMixed_union {L : Site} {Z₀ H : Weight} {d₀ d₁ : ℕ}
    {C₀ L₀ C₁ L₁ : ℝ≥0}
    (hZ₀ : LocalCarrierAncestry L Z₀ d₀ C₀ L₀) (hH : LocalCarrierAncestry L H d₁ C₁ L₁) :
    LocalCarrierAncestry L (appendMixed Z₀ H) (max d₀ d₁) (C₀ + C₁) (max L₀ L₁) := by
  classical
  intro b z hz
  obtain ⟨O₀, P₀, op₀, z₀, sub₀, cnt₀, anc₀⟩ := hZ₀ b z hz
  obtain ⟨O₁, P₁, op₁, z₁, sub₁, cnt₁, anc₁⟩ := hH b z hz
  let O := O₀ ∩ O₁
  let P := P₀ ∪ P₁
  have hmono_loss (a : ℝ≥0) (ha : a ≤ max L₀ L₁) :
      L.amplitude ^ (-(a : ℝ)) ≤ L.amplitude ^ (-((max L₀ L₁ : ℝ≥0) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge L.positive L.small (neg_le_neg (NNReal.coe_le_coe.mpr ha))
  have hcard : (P.card : ℝ) ≤ ((C₀ + C₁ : ℝ≥0) : ℝ) * L.amplitude ^ (-((max L₀ L₁ : ℝ≥0) : ℝ)) := by
    have hle : (P.card : ℝ) ≤ (P₀.card : ℝ) + (P₁.card : ℝ) := by
      exact_mod_cast Finset.card_union_le P₀ P₁
    have h0 : (P₀.card : ℝ) ≤ (C₀ : ℝ) * L.amplitude ^ (-((max L₀ L₁ : ℝ≥0) : ℝ)) :=
      cnt₀.trans (mul_le_mul_of_nonneg_left (hmono_loss L₀ (le_max_left _ _)) C₀.2)
    have h1 : (P₁.card : ℝ) ≤ (C₁ : ℝ) * L.amplitude ^ (-((max L₀ L₁ : ℝ≥0) : ℝ)) :=
      cnt₁.trans (mul_le_mul_of_nonneg_left (hmono_loss L₁ (le_max_right _ _)) C₁.2)
    calc
      (P.card : ℝ) ≤ (P₀.card : ℝ) + (P₁.card : ℝ) := hle
      _ ≤ (C₀ : ℝ) * L.amplitude ^ (-((max L₀ L₁ : ℝ≥0) : ℝ)) +
          (C₁ : ℝ) * L.amplitude ^ (-((max L₀ L₁ : ℝ≥0) : ℝ)) := add_le_add h0 h1
      _ = ((C₀ + C₁ : ℝ≥0) : ℝ) * L.amplitude ^ (-((max L₀ L₁ : ℝ≥0) : ℝ)) := by
          rw [NNReal.coe_add, add_mul]
  have hanc₀ : CarrierAncestryAt L Z₀ (max d₀ d₁) b O P := fun y hy a act ↦
    integerPrimaryWords_mono_palette Finset.subset_union_left _
      (integerPrimaryWords_mono_degree (le_max_left d₀ d₁) (anc₀ y hy.1 a act))
  have hanc₁ : CarrierAncestryAt L H (max d₀ d₁) b O P := fun y hy a act ↦
    integerPrimaryWords_mono_palette Finset.subset_union_right _
      (integerPrimaryWords_mono_degree (le_max_right d₀ d₁) (anc₁ y hy.2 a act))
  exact ⟨O, P, op₀.inter op₁, ⟨z₀, z₁⟩, Set.inter_subset_left.trans sub₀, hcard,
    CarrierAncestryAt.appendMixed le_rfl hanc₀ hanc₁⟩

/-- **Joint local carrier ancestry for Stage 3 (`U` deg 1, `V` deg 2, `Z` deg 3)**:
replaces `L.uses Z (L.forcing U V U 1)` completely! Every active word of `L.forcing U V Z 2`
near `z ∈ L.obs b` lies in `integerPrimaryWords P 4` (`l¹`-mass `≤ 4`). -/
def Stage3LocalAncestry (L : Site) (U V Z : Weight) (countRate loss : ℝ≥0) : Prop :=
  ∀ b z, z ∈ L.obs b →
    ∃ (O : Set X) (P : Finset κ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart b).target ∧
      (P.card : ℝ) ≤ (countRate : ℝ) * L.amplitude ^ (-(loss : ℝ)) ∧
      CarrierAncestryAt L U 1 b O P ∧
      CarrierAncestryAt L V 2 b O P ∧
      CarrierAncestryAt L Z 3 b O P

/-- Construct `Stage3LocalAncestry` from three independent `LocalCarrierAncestry` certificates. -/
theorem Stage3LocalAncestry.of_separate {L : Site} {U V Z : Weight}
    {C₁ L₁ C₂ L₂ C₃ L₃ : ℝ≥0}
    (hU : LocalCarrierAncestry L U 1 C₁ L₁) (hV : LocalCarrierAncestry L V 2 C₂ L₂)
    (hZ : LocalCarrierAncestry L Z 3 C₃ L₃) :
    Stage3LocalAncestry L U V Z (C₁ + C₂ + C₃) (max L₁ (max L₂ L₃)) := by
  classical
  intro b z hz
  obtain ⟨O₁, P₁, op₁, z₁, sub₁, cnt₁, anc₁⟩ := hU b z hz
  obtain ⟨O₂, P₂, op₂, z₂, sub₂, cnt₂, anc₂⟩ := hV b z hz
  obtain ⟨O₃, P₃, op₃, z₃, sub₃, cnt₃, anc₃⟩ := hZ b z hz
  let O := O₁ ∩ (O₂ ∩ O₃)
  let P := P₁ ∪ (P₂ ∪ P₃)
  let Lmax := max L₁ (max L₂ L₃)
  have hmono (a : ℝ≥0) (ha : a ≤ Lmax) :
      L.amplitude ^ (-(a : ℝ)) ≤ L.amplitude ^ (-(Lmax : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge L.positive L.small (neg_le_neg (NNReal.coe_le_coe.mpr ha))
  have hcard : (P.card : ℝ) ≤ ((C₁ + C₂ + C₃ : ℝ≥0) : ℝ) * L.amplitude ^ (-(Lmax : ℝ)) := by
    have hle : (P.card : ℝ) ≤ (P₁.card : ℝ) + ((P₂.card : ℝ) + (P₃.card : ℝ)) := by
      have h123 : P.card ≤ P₁.card + (P₂.card + P₃.card) :=
        (Finset.card_union_le P₁ (P₂ ∪ P₃)).trans (Nat.add_le_add_left (Finset.card_union_le P₂ P₃) _)
      exact_mod_cast h123
    have h1 := cnt₁.trans (mul_le_mul_of_nonneg_left (hmono L₁ (le_max_left _ _)) C₁.2)
    have h2 := cnt₂.trans (mul_le_mul_of_nonneg_left
      (hmono L₂ ((le_max_left _ _).trans (le_max_right _ _))) C₂.2)
    have h3 := cnt₃.trans (mul_le_mul_of_nonneg_left
      (hmono L₃ ((le_max_right _ _).trans (le_max_right _ _))) C₃.2)
    calc
      (P.card : ℝ) ≤ (P₁.card : ℝ) + ((P₂.card : ℝ) + (P₃.card : ℝ)) := hle
      _ ≤ (C₁ : ℝ) * L.amplitude ^ (-(Lmax : ℝ)) +
          ((C₂ : ℝ) * L.amplitude ^ (-(Lmax : ℝ)) + (C₃ : ℝ) * L.amplitude ^ (-(Lmax : ℝ))) :=
        add_le_add h1 (add_le_add h2 h3)
      _ = ((C₁ + C₂ + C₃ : ℝ≥0) : ℝ) * L.amplitude ^ (-(Lmax : ℝ)) := by
        simp only [NNReal.coe_add]; ring
  refine ⟨O, P, op₁.inter (op₂.inter op₃), ⟨z₁, z₂, z₃⟩, Set.inter_subset_left.trans sub₁, hcard,
    ?_, ?_, ?_⟩
  · exact fun y hy a act ↦
      integerPrimaryWords_mono_palette Finset.subset_union_left _ (anc₁ y hy.1 a act)
  · exact fun y hy a act ↦
      integerPrimaryWords_mono_palette (Finset.subset_union_left.trans Finset.subset_union_right) _
        (anc₂ y hy.2.1 a act)
  · exact fun y hy a act ↦
      integerPrimaryWords_mono_palette (Finset.subset_union_right.trans Finset.subset_union_right) _
        (anc₃ y hy.2.2 a act)

/-- **Zero-inflation `Stage3LocalAncestry` for shifted Stage 2 `Z := appendMixed Z₀ H`**:
given `cover : MixedPrimaryCover L U`, `L.uses V (L.forcing U U U 0)`,
`L.uses Z₀ (L.forcing U V U 1)`, and a primary-label shift `H` supported inside `cover`'s bodies,
`appendMixed Z₀ H` satisfies `Stage3LocalAncestry L U V (appendMixed Z₀ H) cover.countRate cover.loss`
with **ZERO count or loss inflation** and **NO `L.uses Z (L.forcing U V U 1)`**! -/
theorem Stage3LocalAncestry.shifted_stage2_from_cover {L : Site} {U V Z₀ H : Weight}
    (cover : MixedPrimaryCover L U)
    (priorV : L.uses V (L.forcing U U U 0))
    (priorZ₀ : L.uses Z₀ (L.forcing U V U 1))
    (hshift : ∀ a : Fin H.weight.count, ∃ u : Fin U.weight.count,
      H.label a = U.label u ∧
      tsupport (H.weight.realField a) ∪ tsupport (H.weight.imagField a) ⊆
        (L.chart (cover.source u)).symm '' cover.body u) :
    Stage3LocalAncestry L U V (appendMixed Z₀ H) cover.countRate cover.loss := by
  intro b z hz
  obtain ⟨O, P, opO, zO, subO, hcount, hU, hH⟩ :=
    CarrierAncestryAt.of_primary_cover_shift cover b z hz hshift
  have hV : CarrierAncestryAt L V 2 b O P := fun y hy a act ↦
    grid_returned_label L V U U U 0 P b O (priorV b O opO subO)
      hU.velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) y hy a act
  have hZ₀ : CarrierAncestryAt L Z₀ 3 b O P := fun y hy a act ↦
    grid_returned_label L Z₀ U V U 1 P b O (priorZ₀ b O opO subO)
      hU.velocityWords (fun _ ↦ hV.velocityWords) (fun bad ↦ by omega) y hy a act
  exact ⟨O, P, opO, zO, subO, hcount, hU, hV,
    CarrierAncestryAt.appendMixed (by omega : 1 ≤ 3) hZ₀ hH⟩

/-- **Stage-3 `mass ≤ 4` Table Theorem**:
for ANY `(U, V, Z)` with carrier degrees `(1, 2, 3)` on `(O, P)` (in particular for
`Z = appendMixed Z₀ H`!), EVERY integer frequency in Stage-3 forcing `L.forcing U V Z 2`
(`gram(U, Z)`, `gram(Z, U)`, `gram(V, V)`) lies in `integerPrimaryWords P 4`! -/
theorem CarrierAncestryAt.stage3Forcing_tableOn {L : Site} {U V Z : Weight} {b : «ι»}
    {O : Set X} {P : Finset κ}
    (hU : CarrierAncestryAt L U 1 b O P)
    (hV : CarrierAncestryAt L V 2 b O P)
    (hZ : CarrierAncestryAt L Z 3 b O P) :
    ∀ y ∈ O, ∀ u v : X, IntegerTableOn P 4 (L.forcing U V Z 2 b u v y) := fun y hy u v ↦
  (quartic_physical_integer_word_tables
    (U.carriers (L.phase b) (L.wavelength b))
    (V.carriers (L.phase b) (L.wavelength b))
    (Z.carriers (L.phase b) (L.wavelength b))
    P (L.chart b) y u v (hU.velocityWords y hy) (hV.velocityWords y hy) (hZ.velocityWords y hy)).2.2

/-- Every selected word in Stage-3 forcing has `l¹`-mass strictly `≤ 4` (directly compatible
with standard canonical `MixedInverseRates.words` without any `massCap = 6` inflation!). -/
theorem stage3Forcing_selected_mass_le_four {L : Site} {U V Z : Weight} {b : «ι»}
    {P : Finset κ} {body : Set X} {m : Row}
    (hm : m ∈ selectedReturnWordSet P 4 body (L.forcing U V Z 2 b)) :
    (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 := by
  simpa only [Nat.cast_ofNat] using (selectedReturnWordSet_spec hm).2.2.1

/-- Build canonical `RegisteredGridSpectrum L U V Z 2 Cut` directly from degree `(1, 2, 3)`
`CarrierAncestryAt` (requiring NO `L.uses Z (L.forcing U V U 1)`). -/
def RegisteredGridSpectrum.of_stage3_ancestry {Cut : Type*} (L : Site) (U V Z : Weight)
    (origin : Cut → «ι») (palette : Cut → Finset κ) (body : Cut → Set X)
    (partition : SmoothPartitionOfUnity Cut IM M univ)
    (hU : ∀ c, CarrierAncestryAt L U 1 (origin c) (body c) (palette c))
    (hV : ∀ c, CarrierAncestryAt L V 2 (origin c) (body c) (palette c))
    (hZ : ∀ c, CarrierAncestryAt L Z 3 (origin c) (body c) (palette c))
    (carries : ∀ c x, partition c x ≠ 0 →
      x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ body c) :
    RegisteredGridSpectrum L U V Z 2 Cut where
  origin := origin
  palette := palette
  body := body
  partition := partition
  support := fun c y hy u v ↦
    CarrierAncestryAt.stage3Forcing_tableOn (hU c) (hV c) (hZ c) y hy u v
  carries := carries

/-- `hasLetterOrder` is closed under `appendMixed` (`d₁ ≤ d₀`). -/
theorem hasLetterOrder_appendMixed {Z₀ H : Weight} {d₀ d₁ : ℕ} (hd : d₁ ≤ d₀)
    (hZ₀ : Z₀.hasLetterOrder d₀) (hH : H.hasLetterOrder d₁) :
    (appendMixed Z₀ H).hasLetterOrder d₀ := by
  intro a
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · simpa only [appendMixed, Fin.addCases_left] using hZ₀ i
  · obtain ⟨P, hP⟩ := hH j
    refine ⟨P, ?_⟩
    simpa only [appendMixed, Fin.addCases_right] using integerPrimaryWords_mono_degree hd hP

omit [DecidableEq κ] in
/-- `carriedByRooms` is closed under `appendMixed` whenever `H`'s room palette is contained in
`Z₀`'s room palette. -/
theorem carriedByRooms_appendMixed {Cut : Type*} {Z₀ H : Weight} {w : Cut → Set M}
    {P Q : Cut → Finset κ} (hsub : ∀ c, Q c ⊆ P c)
    (hZ₀ : Z₀.carriedByRooms w P) (hH : H.carriedByRooms w Q) :
    (appendMixed Z₀ H).carriedByRooms w P := by
  intro a
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · simpa only [appendMixed, appendWeight, Fin.addCases_left] using hZ₀ i
  · obtain ⟨c, hlab, hsupp⟩ := hH j
    simp only [appendMixed, appendWeight, Fin.addCases_right]
    exact ⟨c, hlab.trans (hsub c), hsupp⟩

/-- **Direct Path-B compatibility with upstream `PhysicalSpatialQuarticAssembly.exists_prepaid_split_stage`**:
if `Z₀` is carried by `w₃` with palette `U.occupiedLetters (room t) ∪ V.occupiedLetters (room t)`
and the homogeneous shift `H` is carried by `w₃` with primary palette `U.occupiedLetters (room t)`,
then `Z := appendMixed Z₀ H` satisfies canonical `roomPaletteBound site phase wave G cover`! -/
theorem roomPaletteBound_of_shifted_stage2 [Fintype «ι»] [T2Space M]
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ) (U V Z₀ H : Weight)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V (appendMixed Z₀ H) 2 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (room w₂ w₃ : Cut → Set M)
    (second : V.carriedByRooms w₂ (fun t ↦ U.occupiedLetters (room t)))
    (third₀ : Z₀.carriedByRooms w₃ (fun t ↦ U.occupiedLetters (room t) ∪ V.occupiedLetters (room t)))
    (shiftH : H.carriedByRooms w₃ (fun t ↦ U.occupiedLetters (room t)))
    (source : ∀ t, G.palette t ⊆ occupiedFeedbackPalette (n := n) (M := M) U V (appendMixed Z₀ H) 2 (room t))
    (occupied : ∀ x : M,
      let B := returnSourceRegion room (fun t ↦ tsupport (G.partition t)) {x}
      ((U.occupiedModes (returnSourceRegion room w₂ (returnSourceRegion room w₃ B))).card : ℝ) ≤
        cover.countRate * site.amplitude ^ (-(cover.loss : ℝ))) :
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover :=
  RegisteredGridSpectrum.roomPaletteBound_of_supports site phase wave G cover room w₂ w₃
    (fun _ ↦ second)
    (fun _ ↦ carriedByRooms_appendMixed (fun _ ↦ Finset.subset_union_left) third₀ shiftH)
    source occupied

omit [DecidableEq κ] in
private theorem fullVel_append_mean {Z₀ H : Weight} (φ : κ → X → ℝ) («λ₀» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z : X) :
    let W := appendMixed Z₀ H
    let TZ := WeightCarrierTable.integer Z₀.weight Z₀.label φ «λ₀»
    let TH := WeightCarrierTable.integer H.weight H.label φ «λ₀»
    let TW := WeightCarrierTable.integer W.weight W.label φ «λ₀»
    (fullIntegerVelocityOperators TW e z none).1 =
      (fullIntegerVelocityOperators TZ e z none).1 + (fullIntegerVelocityOperators TH e z none).1 ∧
    (fullIntegerVelocityOperators TW e z none).2 =
      (fullIntegerVelocityOperators TZ e z none).2 + (fullIntegerVelocityOperators TH e z none).2 := by
  intro W TZ TH TW
  have hm : actualVelocity (I := IM) (Z₀.weight.mean + H.weight.mean) (e.symm z) =
      actualVelocity (I := IM) Z₀.weight.mean (e.symm z) +
      actualVelocity (I := IM) H.weight.mean (e.symm z) :=
    ambientDerivative_add Z₀.weight.mean H.weight.mean Z₀.weight.meanSmooth H.weight.meanSmooth (e.symm z)
  have hzero : (actualVelocity (I := IM) (0 : M → Y) (e.symm z)).comp (inverseChartTangent e z) = 0 := by
    have h0 : (0 : M → Y) = fun _ : M ↦ (0 : Y) := rfl
    unfold actualVelocity
    rw [h0, mfderiv_const, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, weightRealSlot, weightImagSlot,
      inv_one, Complex.one_re, Complex.one_im, one_smul, zero_smul, neg_zero,
      sub_zero, add_zero, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hzero, W, appendMixed, appendWeight, hm]

omit [DecidableEq κ] in
private theorem fullVel_append_left {Z₀ H : Weight} (φ : κ → X → ℝ) («λ₀» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z : X) (i : Fin Z₀.weight.count) :
    let W := appendMixed Z₀ H
    let TZ := WeightCarrierTable.integer Z₀.weight Z₀.label φ «λ₀»
    let TW := WeightCarrierTable.integer W.weight W.label φ «λ₀»
    fullIntegerVelocityOperators TW e z (some (Fin.castAdd H.weight.count i)) =
      fullIntegerVelocityOperators TZ e z (some i) := by
  intro W TZ TW
  have hph : TW.phase (Fin.castAdd H.weight.count i) = TZ.phase i := by
    simp only [TW, TZ, WeightCarrierTable.integer, W, appendMixed, Fin.addCases_left]
  simp only [fullIntegerVelocityOperators, weightPhaseSlot, weightRealSlot, weightImagSlot,
    hph, W, appendMixed, appendWeight, Fin.addCases_left]

omit [DecidableEq κ] in
private theorem fullVel_append_right {Z₀ H : Weight} (φ : κ → X → ℝ) («λ₀» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z : X) (j : Fin H.weight.count) :
    let W := appendMixed Z₀ H
    let TH := WeightCarrierTable.integer H.weight H.label φ «λ₀»
    let TW := WeightCarrierTable.integer W.weight W.label φ «λ₀»
    fullIntegerVelocityOperators TW e z (some (Fin.natAdd Z₀.weight.count j)) =
      fullIntegerVelocityOperators TH e z (some j) := by
  intro W TH TW
  have hph : TW.phase (Fin.natAdd Z₀.weight.count j) = TH.phase j := by
    simp only [TW, TH, WeightCarrierTable.integer, W, appendMixed, Fin.addCases_right]
  simp only [fullIntegerVelocityOperators, weightPhaseSlot, weightRealSlot, weightImagSlot,
    hph, W, appendMixed, appendWeight, Fin.addCases_right]

/-- Combined `ForcingSeedRate` for `appendMixed Z₀ H` at the same prior stage index `p`. -/
def appendSeedRate (r₀ r₁ : ForcingSeedRate) : ForcingSeedRate :=
  ⟨r₀.coefficient + r₁.coefficient, max r₀.loss r₁.loss⟩

omit [DecidableEq κ] in
/-- **Slow-width `observedVelocityWindow` transfer for `appendMixed Z₀ H`**:
works at *any* width `ell = √w`, *any* derivative order `N`, and *any* prior stage `p`
with ZERO `(ell / δ)^N` blowup and exact fee addition `r₀ + r₁`! -/
theorem observedVelocityWindow_appendMixed [Fintype «ι»] [DecidableEq «ι»]
    [CompactSpace M] [T2Space M]
    (L : Site) (Z₀ H : Weight) (b : «ι») (N : ℕ) (ell : {r : ℝ // 0 < r})
    (r₀ r₁ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (p : ℕ) (z : X)
    (hZ₀ : L.observedVelocityWindow Z₀ b N ell r₀ τ p z)
    (hH : L.observedVelocityWindow H b N ell r₁ τ p z) :
    L.observedVelocityWindow (appendMixed Z₀ H) b N ell (appendSeedRate r₀ r₁) τ p z := by
  obtain ⟨O₀, f₀, op₀, z₀, sub₀, tab₀, pay₀⟩ := hZ₀
  obtain ⟨O₁, f₁, op₁, z₁, sub₁, tab₁, pay₁⟩ := hH
  let O := O₀ ∩ O₁
  have opO : IsOpen O := op₀.inter op₁
  have zO : z ∈ O := ⟨z₀, z₁⟩
  have subO : O ⊆ (L.chart b).target := Set.inter_subset_left.trans sub₀
  have singO : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr zO
  let W := appendMixed Z₀ H
  let feesW : Option (Fin W.weight.count) → ℝ
    | none => f₀ none + f₁ none
    | some j => Fin.addCases (fun i ↦ f₀ (some i)) (fun k ↦ f₁ (some k)) j
  have rest {U' : Set X} {g : X → (X →L[ℝ] Y)} {K : ℝ} (sub : O ⊆ U')
      (h : ForcingJet N ell U' {z} g K) : ForcingJet N ell O {z} g K :=
    ⟨h.smooth.mono sub, h.budget.1.mono sub, h.budget.2.1, h.budget.2.2⟩
  refine ⟨O, feesW, opO, zO, subO, ?_, ?_⟩
  · intro s
    cases s with
    | none =>
      have c1 := (rest Set.inter_subset_left (tab₀ none).1).add opO singO
        (rest Set.inter_subset_right (tab₁ none).1)
      have c2 := (rest Set.inter_subset_left (tab₀ none).2).add opO singO
        (rest Set.inter_subset_right (tab₁ none).2)
      have h1 : (fun x ↦ (fullIntegerVelocityOperators
          (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)) (L.chart b) x none).1) =
          (fun x ↦ (fullIntegerVelocityOperators
            (WeightCarrierTable.integer Z₀.weight Z₀.label (L.phase b) (L.wavelength b)) (L.chart b) x none).1 +
            (fullIntegerVelocityOperators
            (WeightCarrierTable.integer H.weight H.label (L.phase b) (L.wavelength b)) (L.chart b) x none).1) :=
        funext fun x ↦ (fullVel_append_mean (L.phase b) (L.wavelength b) (L.chart b) x).1
      have h2 : (fun x ↦ (fullIntegerVelocityOperators
          (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)) (L.chart b) x none).2) =
          (fun x ↦ (fullIntegerVelocityOperators
            (WeightCarrierTable.integer Z₀.weight Z₀.label (L.phase b) (L.wavelength b)) (L.chart b) x none).2 +
            (fullIntegerVelocityOperators
            (WeightCarrierTable.integer H.weight H.label (L.phase b) (L.wavelength b)) (L.chart b) x none).2) :=
        funext fun x ↦ (fullVel_append_mean (L.phase b) (L.wavelength b) (L.chart b) x).2
      rw [h1, h2]
      exact ⟨c1, c2⟩
    | some j =>
      refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
      · have heq (x : X) := fullVel_append_left (Z₀ := Z₀) (H := H) (L.phase b) (L.wavelength b) (L.chart b) x i
        have hfee : feesW (some (Fin.castAdd H.weight.count i)) = f₀ (some i) :=
          Fin.addCases_left (motive := fun _ ↦ ℝ) i
        have h1 : (fun x ↦ (fullIntegerVelocityOperators
            (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)) (L.chart b) x
            (some (Fin.castAdd H.weight.count i))).1) =
            (fun x ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer Z₀.weight Z₀.label (L.phase b) (L.wavelength b)) (L.chart b) x
              (some i)).1) :=
          funext fun x ↦ congrArg Prod.fst (heq x)
        have h2 : (fun x ↦ (fullIntegerVelocityOperators
            (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)) (L.chart b) x
            (some (Fin.castAdd H.weight.count i))).2) =
            (fun x ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer Z₀.weight Z₀.label (L.phase b) (L.wavelength b)) (L.chart b) x
              (some i)).2) :=
          funext fun x ↦ congrArg Prod.snd (heq x)
        rw [hfee, h1, h2]
        exact ⟨rest Set.inter_subset_left (tab₀ (some i)).1,
               rest Set.inter_subset_left (tab₀ (some i)).2⟩
      · have heq (x : X) := fullVel_append_right (Z₀ := Z₀) (H := H) (L.phase b) (L.wavelength b) (L.chart b) x k
        have hfee : feesW (some (Fin.natAdd Z₀.weight.count k)) = f₁ (some k) :=
          Fin.addCases_right (motive := fun _ ↦ ℝ) k
        have h1 : (fun x ↦ (fullIntegerVelocityOperators
            (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)) (L.chart b) x
            (some (Fin.natAdd Z₀.weight.count k))).1) =
            (fun x ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer H.weight H.label (L.phase b) (L.wavelength b)) (L.chart b) x
              (some k)).1) :=
          funext fun x ↦ congrArg Prod.fst (heq x)
        have h2 : (fun x ↦ (fullIntegerVelocityOperators
            (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)) (L.chart b) x
            (some (Fin.natAdd Z₀.weight.count k))).2) =
            (fun x ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer H.weight H.label (L.phase b) (L.wavelength b)) (L.chart b) x
              (some k)).2) :=
          funext fun x ↦ congrArg Prod.snd (heq x)
        rw [hfee, h1, h2]
        exact ⟨rest Set.inter_subset_right (tab₁ (some k)).1,
               rest Set.inter_subset_right (tab₁ (some k)).2⟩
  · have hsum : (∑ a : Option (Fin W.weight.count), feesW a) = (∑ a, f₀ a) + (∑ a, f₁ a) := by
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      change (f₀ none + f₁ none) +
          (∑ j : Fin (Z₀.weight.count + H.weight.count),
            Fin.addCases (fun i ↦ f₀ (some i)) (fun k ↦ f₁ (some k)) j) =
        (f₀ none + ∑ i, f₀ (some i)) + (f₁ none + ∑ k, f₁ (some k))
      rw [fin_addCases_sum]
      ring
    rw [hsum]
    have hδ_pos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have hloss0 : L.amplitude ^ (-(r₀.loss : ℝ) * τ) ≤
        L.amplitude ^ (-((max r₀.loss r₁.loss : ℝ≥0) : ℝ) * τ) :=
      Real.rpow_le_rpow_of_exponent_ge L.positive L.small
        (mul_le_mul_of_nonneg_right (neg_le_neg (NNReal.coe_le_coe.mpr (le_max_left _ _))) hτ)
    have hloss1 : L.amplitude ^ (-(r₁.loss : ℝ) * τ) ≤
        L.amplitude ^ (-((max r₀.loss r₁.loss : ℝ≥0) : ℝ) * τ) :=
      Real.rpow_le_rpow_of_exponent_ge L.positive L.small
        (mul_le_mul_of_nonneg_right (neg_le_neg (NNReal.coe_le_coe.mpr (le_max_right _ _))) hτ)
    have h0 : (∑ a, f₀ a) ≤ (r₀.coefficient : ℝ) *
        L.amplitude ^ (-((max r₀.loss r₁.loss : ℝ≥0) : ℝ) * τ) * L.δ ^ (-3 * (p : ℝ) / 2) :=
      pay₀.bound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hloss0 r₀.coefficient.2) (Real.rpow_nonneg hδ_pos.le _))
    have h1 : (∑ a, f₁ a) ≤ (r₁.coefficient : ℝ) *
        L.amplitude ^ (-((max r₀.loss r₁.loss : ℝ≥0) : ℝ) * τ) * L.δ ^ (-3 * (p : ℝ) / 2) :=
      pay₁.bound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hloss1 r₁.coefficient.2) (Real.rpow_nonneg hδ_pos.le _))
    refine ⟨add_nonneg pay₀.nonneg pay₁.nonneg, ?_⟩
    change (∑ a, f₀ a) + (∑ a, f₁ a) ≤
      (((r₀.coefficient + r₁.coefficient : ℝ≥0) : ℝ) *
        L.amplitude ^ (-((max r₀.loss r₁.loss : ℝ≥0) : ℝ) * τ) * L.δ ^ (-3 * (p : ℝ) / 2))
    rw [NNReal.coe_add]
    linarith only [h0, h1]

end ShiftedAncestryAndVelocity

/-! ### Section 3: Direct Stage-3 split-mode carrier solver (`mass ≤ 4`, NO `L.uses Z (forcing 1)`) -/

section DirectStage3SplitCarrierSolver

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [Fintype «ι»] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q

open scoped Classical in
omit [Fintype «ι»] [T2Space M] [ChartedSpace X M] [IsManifold IM ∞ M] in
/-- Parameter-stripped filtered charges on an index subset `I ⊆ Fin N` (for multi-letter
Stage-3 modes `2 ≤ |l.support|`, standard `mass ≤ 4`). -/
private theorem stage3_filtered_charges {N : ℕ} (I : Finset (Fin N)) (W : Fin N → Word)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (chart : «ι» → OpenPartialHomeomorph M X) (L m : ℕ)
    {μ h C K T v c g : ℝ}
    (hh : 0 < h) (hμ : |μ| ≤ 1) (hv : 0 < v) (hC : 1 ≤ C) (hK : 0 ≤ K) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (small : C * (c * h ^ g) ≤ 1) (seed : ∀ a ∈ I, 0 ≤ (W a).seed)
    (band : ∀ a ∈ I, let w := h ^ (W a).exponent
      v ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧ v ^ (1 / 2 : ℝ) ≤ c * (W a).determinant ∧
        w / (Real.sqrt w * (W a).determinant) ≤ c * h ^ g)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) (b : «ι») (z : X) :
    let D₀ := mixedComponentData W j chart L m μ h C K T v meanValue meanError
    let active := I.filter (fun a ↦ (chart b).symm z ∈ (chart (W a).source).symm '' (W a).body)
    (∑ a ∈ I, D₀.packetValue b z a) ≤ mixedMovementPrice T c K m L * v ^ (-3 / 2 : ℝ) * (∑ a ∈ active, (W a).seed) ∧
    ∀ k ≤ m, (∑ a ∈ I, D₀.packetError b z k a) ≤ mixedLastPrice T C c K m L * h ^ (g * ((L + 1 : ℕ) : ℝ)) * (∑ a ∈ active, (W a).seed) := by
  intro D₀ active
  have pos : 0 ≤ packetTransitionPrice T (m + 2) := by unfold packetTransitionPrice; positivity
  have tensor (k : ℕ) : 0 ≤ packetTransportPrice T k := by unfold packetTransportPrice; positivity
  have charges (a : Fin N) (ha : a ∈ I) := (W a).charges L hh hv hC hK hc (seed a ha) (band a ha).1
    (band a ha).2.1 (band a ha).2.2.1 (band a ha).2.2.2.1 (band a ha).2.2.2.2 small (μ := μ)
  have width (a : Fin N) (ha : a ∈ I) := integerModeWidthCost_of_le (hv.trans_le (band a ha).1) (band a ha).1 (m + 2)
  have unit : |μ| * K + K ≤ 2 * K := by nlinarith [mul_le_mul_of_nonneg_right hμ hK]
  dsimp only [D₀, mixedComponentData, integerPacketComponentData]
  constructor
  · rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun a hit ↦ ?_
    have ha := (Finset.mem_filter.mp hit).1
    rw [integerModeNativePrice, width a ha, one_mul, max_self]
    refine (mul_le_mul_of_nonneg_left (charges a ha).1 pos).trans ?_
    unfold mixedMovementPrice
    calc
      _ = |μ| * K * ((W a).seed * (packetTransitionPrice T (m + 2) * ((L + 1 : ℕ) : ℝ) * c * v ^ (-3 / 2 : ℝ))) +
          K * ((W a).seed * (packetTransitionPrice T (m + 2) * ((L + 1 : ℕ) : ℝ) * c * v ^ (-3 / 2 : ℝ))) := by ring
      _ ≤ (2 * K) * ((W a).seed * (packetTransitionPrice T (m + 2) * ((L + 1 : ℕ) : ℝ) * c * v ^ (-3 / 2 : ℝ))) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right unit (mul_nonneg (seed a ha) (by positivity))
      _ = _ := by ring
  · intro k hk
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun a hit ↦ ?_
    have ha := (Finset.mem_filter.mp hit).1
    rw [width a ha, one_mul]
    have upto : packetTransportPrice T k ≤ ∑ d ∈ Finset.range (m + 1), packetTransportPrice T d :=
      Finset.single_le_sum (fun d _ ↦ tensor d) (Finset.mem_range.mpr (by omega))
    refine (mul_le_mul_of_nonneg_left (charges a ha).2 (tensor k)).trans ?_
    simpa only [mixedLastPrice, mul_assoc] using mul_le_mul_of_nonneg_right upto
      (mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (mul_nonneg (zero_le_one.trans hC) hc) _))
        (Real.rpow_nonneg hh.le _)) (seed a ha))

/-- Parameter-stripped Stage-3 unit-price mode sum arithmetic (general `loss₀ + disc ≤ 1 / 40`). -/
private theorem stage3_unit_mode_sums {h A g B K E₀ S₀ velocity error loss₀ disc : ℝ} {L : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1 / 100)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (hsum : loss₀ + disc ≤ 1 / 40) (depth : 3 ≤ g * ((L + 1 : ℕ) : ℝ))
    (move : K * B * h ^ disc ≤ 1) (last : E₀ * B * h ^ disc ≤ 1) :
    let v := h ^ A
    S₀ ≤ B * h ^ (-loss₀) * v ^ (-3 * (2 : ℝ) / 2) →
    velocity ≤ K * v ^ (-3 / 2 : ℝ) * S₀ →
    error ≤ E₀ * h ^ (g * ((L + 1 : ℕ) : ℝ)) * S₀ →
    (Real.sqrt h) ^ 4 * velocity ≤ h ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (3 : ℝ) / 2) ∧
    (Real.sqrt h) ^ 4 * error ≤ h ^ (2 + 1 / 8 : ℝ) := by
  intro v active movement residual
  have charged : S₀ ≤ (B * h ^ disc) * h ^ (-(loss₀ + disc)) * v ^ (-3 * (2 : ℝ) / 2) := by
    rw [mul_assoc B, ← Real.rpow_add hh, show disc + -(loss₀ + disc) = -loss₀ by ring]
    exact active
  have paid := integerReturn_quartic_purchase (r := 2) (L := L) hh h1 hA smallA le_rfl
    (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE hsum depth charged movement residual
  rw [mul_assoc] at move last
  have vv : 0 < v := Real.rpow_pos_of_pos hh _
  exact ⟨(paid.1.trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg vv.le _)))).trans_eq (one_mul _),
    (paid.2.trans (mul_le_mul_of_nonneg_right last
      (Real.rpow_nonneg hh.le _))).trans_eq (one_mul _)⟩

omit [DecidableEq κ] [Fintype «ι»] [T2Space M] in
/-- Build `MixedCellPointTables` at Stage 3 (`i = 2`) directly from slow-width
`observedVelocityWindow` for `(U, V, Z)` and a cutoff `ForcingJet`. -/
theorem stage3_mixedCellPointTables_of_observedVelocityWindow
    (D₀ : Word) (L : Site) (U V Z : Weight) (N : ℕ) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (z : X)
    (openDom : IsOpen D₀.domain) (zDom : z ∈ D₀.domain) :
    let ell : {t : ℝ // 0 < t} :=
      ⟨Real.sqrt (L.amplitude ^ D₀.exponent), Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    L.observedVelocityWindow U D₀.source N ell primary τ 0 z →
    L.observedVelocityWindow V D₀.source N ell second τ 1 z →
    L.observedVelocityWindow Z D₀.source N ell third τ 2 z →
    (∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
      ForcingJet N ell patchM {z} mask cutoffFee ∧ cut.Pays L.amplitude L.δ τ 0 cutoffFee) →
    Nonempty (MixedCellPointTables D₀ L U V Z 2 N mask cut primary second third τ z) := by
  intro ell hU hV hZ hM
  obtain ⟨OU, fU, opU, zU, _, tabU, payU⟩ := hU
  obtain ⟨OV, fV, opV, zV, _, tabV, payV⟩ := hV
  obtain ⟨OZ, fZ, opZ, zZ, _, tabZ, payZ⟩ := hZ
  obtain ⟨OM, feeM, opM, zM, jetM, payM⟩ := hM
  let patch := D₀.domain ∩ (OM ∩ (OU ∩ (OV ∩ OZ)))
  have openP : IsOpen patch := openDom.inter (opM.inter (opU.inter (opV.inter opZ)))
  have hitP : z ∈ patch := ⟨zDom, zM, zU, zV, zZ⟩
  have subDom : patch ⊆ D₀.domain := Set.inter_subset_left
  have subM : patch ⊆ OM := Set.inter_subset_right.trans Set.inter_subset_left
  have subU : patch ⊆ OU := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_left)
  have subV : patch ⊆ OV := Set.inter_subset_right.trans
    (Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_left))
  have subZ : patch ⊆ OZ := Set.inter_subset_right.trans
    (Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_right))
  have rest {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U' : Set X} {g : X → E'}
      {K : ℝ} (sub : patch ⊆ U') (h : ForcingJet N ell U' {z} g K) :
      ForcingJet N ell patch {z} g K :=
    ⟨h.smooth.mono sub, h.budget.1.mono sub, h.budget.2.1, h.budget.2.2⟩
  refine ⟨⟨patch, openP, hitP, subDom, fU, fV, fZ, feeM, ?_⟩⟩
  exact ⟨rest subM jetM, payM,
    fun a ↦ ⟨rest subU (tabU a).1, rest subU (tabU a).2⟩, payU,
    fun _ ↦ ⟨fun a ↦ ⟨rest subV (tabV a).1, rest subV (tabV a).2⟩, payV⟩,
    fun _ ↦ ⟨fun a ↦ ⟨rest subZ (tabZ a).1, rest subZ (tabZ a).2⟩, payZ⟩⟩

/-- **Core Stage-3 Multi-Letter Purchase Theorem (ONLY `Stage3LocalAncestry`, standard `mass ≤ 4`)**:
purchases all multi-letter Stage-3 entries (`2 ≤ |l.support|`) of `G : RegisteredGridSpectrum live U V Z 2 Cut`
using canonical `R.words` and `mixedUnitFees`, requiring **NO `live.uses Z (live.forcing U V U 1)`**
and **NO `roomPaletteBound`** — ONLY `Stage3LocalAncestry live U V Z countRate loss`! -/
theorem purchase_stage3_mixed_entries_of_localAncestry [Fintype Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (geometry : Cut → Row → Word) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth : ℕ) (countRate loss : ℝ≥0)
    (anc : Stage3LocalAncestry (site.withMaterialPhases phase wave) U V Z countRate loss)
    (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    {loss₀ disc : ℝ} (_hdisc : 0 ≤ disc)
    (hres : c.cutLoss + (4 : ℝ) * (loss : ℝ) + c.seedLoss ≤ loss₀)
    (hsum : loss₀ + disc ≤ 1 / 40)
    (hbill : let bill := mixedChainPrices (q := q) j β basis (site.withMaterialPhases phase wave) R c m depth 4 countRate;
      bill.1 * site.amplitude ^ disc ≤ 1 ∧ bill.2 * site.amplitude ^ disc ≤ 1)
    (depthGain : 3 ≤ c.gap * ((depth + 1 : ℕ) : ℝ))
    (smallGain : (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth).1 *
      ((c.determinant : ℝ) * site.amplitude ^ c.gap) ≤ 1)
    (cuts : ∀ x, ((G.partition.fintsupport x).card : ℝ) ≤ (c.cut : ℝ) * site.amplitude ^ (-c.cutLoss)) :
    let live := site.withMaterialPhases phase wave
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    let cell := mixedGridCell G.labels
    let baseWord := mixedGridWord live G.labels G.origin geometry
    let maskAt := fun a : Fin G.count ↦ fun y : X ↦ G.partition (cell a) ((live.chart (baseWord a).source).symm y)
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j β basis ((baseWord a).withFoldedSource j live U V Z 2 (maskAt a))
      (live.chart (baseWord a).source) live.G live.slope site.amplitude (m + 3 + depth)) →
    (∀ a, keep a → G.body (cell a) ⊆ (baseWord a).domain) →
    (∀ a, keep a → (live.chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆
      live.window (baseWord a).source) →
    (∀ a, keep a → let w := site.amplitude ^ (baseWord a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (baseWord a).determinant ∧
      site.δ ^ (1 / 2 : ℝ) ≤ c.determinant * (baseWord a).determinant ∧
      w / (Real.sqrt w * (baseWord a).determinant) ≤ c.determinant * site.amplitude ^ c.gap) →
    (∀ a, keep a → (baseWord a).seed ≤ (c.seed : ℝ) * site.amplitude ^ (-c.seedLoss) * site.δ ^ (-3 * (2 : ℝ) / 2)) →
    let W := fun a ↦ (baseWord a).withFoldedSource j live U V Z 2 (maskAt a)
    let data := mixedComponentData W j live.chart depth m site.slope site.amplitude fees.1 fees.2
      (site.transition m) site.δ value error
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m + 2) site.δ P.imagField (data.packetValue b z a))) ∧
    quarticModeBill live 3 m data keep := by
  classical
  intro live fees cell baseWord maskAt keep geom inside inWindow band seed W data
  have outer (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing (geom a ha).compact.isClosed (geom a ha).input.2.2.1
  have target (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (live.chart (W a).source).target :=
    (outer a ha).trans ((geom a ha).sampledBody.trans ((geom a ha).sample.trans (geom a ha).inChart))
  have carried (a : Fin G.count) (ha : keep a) :
      (live.chart (W a).source).symm '' (W a).body ⊆ tsupport (G.partition (cell a)) :=
    mixedFoldedBody_subset_partition (baseWord a) j live U V Z 2 G.partition (cell a) (maskAt a)
      (fun _ _ h ↦ h) (target a ha)
  constructor
  · intro a ha
    constructor
    · intro b z hz u v
      refine mixedGrid_observed_principal live j U V Z 2 G.partition G.labels G.origin geometry a ?_ b z u v hz
      intro x hx
      obtain ⟨inChart, inBody⟩ := G.carries (cell a) x hx
      exact ⟨inChart, inside a ha inBody⟩
    let D₀ := W a
    have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    have cc : 0 ≤ fees.1 := zero_le_one.trans E.1
    have kk : 0 ≤ fees.2 := E.2.1
    have hw : 0 < live.amplitude ^ D₀.exponent := Real.rpow_pos_of_pos live.positive _
    have hd : 0 < D₀.determinant := (band a ha).2.2.1
    have hs : 0 ≤ D₀.seed := (geom a ha).seed_pos.le
    have hvel : 0 ≤ D₀.velocity depth live.slope live.amplitude fees.1 fees.2 := by
      dsimp [MixedIntegerWord.velocity, integerReturnRawVelocity]; positivity
    have herr : 0 ≤ D₀.error depth live.amplitude fees.1 fees.2 := by
      dsimp [MixedIntegerWord.error, integerReturnRawError]; positivity
    have paid := E.2.2 D₀ (live.chart D₀.source) (nativeChart_mem_maximalAtlas (live.atlas.smoothChart _) _ _) live.G
      (contMDiff_const_rescale live.reference live.smooth (live.scale : ℝ)⁻¹) live.slope live.amplitude
      live.slope_ne live.positive hd (band a ha).2.1 (geom a ha)
    have ready := mixedPurchasedPiece_ready W j live.atlas live.window live.closed live.inside live.center
      live.scale live.smallScale live.reference live.smooth m depth live.slope live.amplitude fees.1 fees.2
      live.δ (Real.rpow_pos_of_pos live.positive _)
      (Real.rpow_le_one live.positive.le live.small live.exponent_nonneg) value error a
      (geom a ha).openDomain (geom a ha).inChart
      ((geom a ha).compact.of_isClosed_subset isClosed_closure (outer a ha))
      ((outer a ha).trans (geom a ha).sampledBody) (geom a ha).sample
      ((Set.image_mono (outer a ha)).trans (inWindow a ha)) hvel herr paid
    exact ⟨paid.some.mode, ready.1, fun b z hz ↦ (ready.2 b z hz).2⟩
  · intro b z hz
    let I := Finset.univ.filter fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    let active := I.filter fun a ↦ (live.chart b).symm z ∈ (live.chart (W a).source).symm '' (W a).body
    have kept {a} (ha : a ∈ I) : keep a := (Finset.mem_filter.mp ha).2
    obtain ⟨O, P, opO, zO, subO, hcount, hU, hV, hZ⟩ := anc b z hz
    have ht : z ∈ (live.chart b).target := subO zO
    have seeds : (∑ a ∈ active, (W a).seed) ≤
        ((c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ 4 * c.seed) *
        live.amplitude ^ (-(c.cutLoss + ((4 : ℕ) : ℝ) * (loss : ℝ) + c.seedLoss)) *
        live.δ ^ (-3 * ((2 : ℕ) : ℝ) / 2) := by
      have hv₀ : 0 < live.δ := Real.rpow_pos_of_pos live.positive _
      exact mixedWord_active_source_price active (G.partition.fintsupport ((live.chart b).symm z)) cell
        (fun a ↦ (W a).label) P 4 2 (fun a ↦ (W a).seed)
        live.positive live.small hv₀
        countRate.2 c.seed.2 c.cut.2 loss.2 hcount (cuts _)
        (fun a ha ↦ by
          obtain ⟨mem, hit⟩ := Finset.mem_filter.mp ha
          exact (G.partition.mem_fintsupport_iff _ _).mpr (carried a (kept mem) hit))
        (fun a ha ↦ by
          obtain ⟨mem, hit⟩ := Finset.mem_filter.mp ha
          have h := kept mem
          have read := (baseWord a).withFoldedSource_reads j site phase wave U V Z 2 (maskAt a) (geom a h).inChart b
          exact (W a).body_character j (live.chart (W a).source) (live.chart b) (geom a h).inChart
            (target a h) (U.carriers (live.phase b) (live.wavelength b))
            (V.carriers (live.phase b) (live.wavelength b))
            (Z.carriers (live.phase b) (live.wavelength b)) 2 P opO zO ht hit
            hU.velocityWords (fun _ ↦ hV.velocityWords) (fun _ ↦ hZ.velocityWords)
            (maskAt a) (fun y hy hit _ ↦ read y hy hit))
        (mixedGridCell_label_injective G.labels).injOn
        (fun a ha ↦ by
          have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
          rw [h2]
          exact seed a (kept (Finset.mem_filter.mp ha).1))
    have seeds₀ : (∑ a ∈ active, (W a).seed) ≤
        ((c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ 4 * c.seed) *
        live.amplitude ^ (-loss₀) * live.δ ^ (-3 * (2 : ℝ) / 2) := by
      have h4 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
      have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [h4, h2] at seeds
      refine seeds.trans ?_
      have hpow : live.amplitude ^ (-(c.cutLoss + (4 : ℝ) * (loss : ℝ) + c.seedLoss)) ≤
          live.amplitude ^ (-loss₀) :=
        Real.rpow_le_rpow_of_exponent_ge live.positive live.small (neg_le_neg hres)
      have hB : 0 ≤ (c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ 4 * c.seed := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB)
        (Real.rpow_nonneg (Real.rpow_nonneg live.positive.le _) _)
    have spec := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    have C₀ : 0 ≤ fees.1 := zero_le_one.trans spec.1
    have K₀ : 0 ≤ fees.2 := spec.2.1
    have hT : 0 ≤ live.transition m :=
      zero_le_one.trans (live.atlas.integerPacketTransitionCost_spec live.window live.closed live.inside m).1
    have hv : 0 < live.δ := Real.rpow_pos_of_pos live.positive _
    have nonnegM : 0 ≤ mixedMovementPrice (live.transition m) c.determinant fees.2 m depth := by
      dsimp only [mixedMovementPrice, packetTransitionPrice]; positivity
    have nonnegE : 0 ≤ mixedLastPrice (live.transition m) fees.1 c.determinant fees.2 m depth := by
      dsimp only [mixedLastPrice, packetTransportPrice]; positivity
    have bound := stage3_filtered_charges I W j live.chart depth m live.positive live.slope_le hv
      spec.1 K₀ c.determinant.2 hT smallGain (fun a ha ↦ (geom a (kept ha)).seed_pos.le)
      (fun a ha ↦ band a (kept ha)) value error b z
    let B := (c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ 4 * c.seed
    have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a + x) * live.amplitude ^ disc ≤ 1) :
        x * live.amplitude ^ disc ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
        (Real.rpow_nonneg live.positive.le _)).trans hf
    have hpay (k : ℕ) (hk : k ≤ m) :=
      stage3_unit_mode_sums live.positive live.small live.exponent_nonneg live.exponent_small
        (show 0 ≤ B by dsimp only [B]; positivity) nonnegM nonnegE hsum depthGain
        (discounted _ _ c.meanMovement.property hbill.1)
        (discounted _ _ c.meanError.property hbill.2)
        seeds₀ bound.1 (bound.2 k hk)
    exact ⟨(hpay 0 (Nat.zero_le m)).1, fun k hk ↦ (hpay k hk).2⟩

/-- Self-contained Stage-3 (`i = 3 : Fin 4`) normal-mean approximation packet targeting
`(mixedChartLift L U V Z 2).formalMean` with movement and error caps `(M_cap, E_cap)`. -/
structure Stage3MeanPacket (L : Site) (m : ℕ) (U V Z : Weight) (M_cap E_cap : ℝ) where
  count : ℕ
  summands : Fin count → QuarticMeanField n M
  meanValue : «ι» → X → ℝ
  meanError : «ι» → X → ℕ → ℝ
  meanPos : ∀ b z, z ∈ L.obs b →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((L.chart b).symm : X → M))
      z m L.δ ≤ meanValue b z
  meanMove : ∀ b z, z ∈ L.obs b →
    (Real.sqrt L.amplitude) ^ 4 * meanValue b z ≤
      M_cap * (L.amplitude ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * L.δ ^ (-3 * (3 : ℝ) / 2))
  meanLast : ∀ b z, z ∈ L.obs b → ∀ k ≤ m,
    (Real.sqrt L.amplitude) ^ 4 * meanError b z k ≤ E_cap * L.amplitude ^ (2 + 1 / 8 : ℝ)
  approx : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
    ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (e₁ e₂ : ℝ),
      IsOpen O ∧ z ∈ O ∧
      (∀ a, NormalMeanReading L.G (L.chart b) L.slope (summands a) O (read a)) ∧
      e₁ + e₂ ≤ meanError b z k * (‖u‖ * ‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦
        (mixedChartLift L U V Z 2).formalMean b (L.chart b) u v y - continuum y) z k L.δ e₁) ∧
      Nonempty (QuarticComponentJet (fun y ↦ continuum y - ∑ a, read a u v y) z k L.δ e₂)

/-- Convert canonical `MaterialGridMeanData ... U V Z 2` directly into `Stage3MeanPacket`. -/
def Stage3MeanPacket.of_materialGridMeanData [DecidableEq «ι»] [CompactSpace M]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : κ → M → ℝ} {wave : κ → ℝ}
    {r m : ℕ} {raw : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight}
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m raw cost U V Z 2) :
    Stage3MeanPacket (site.withMaterialPhases phase wave) m U V Z
      (cost.meanMovement 2 : ℝ) (cost.meanError 2 : ℝ) where
  count := mean.count
  summands := mean.summands
  meanValue := mean.value
  meanError := mean.error
  meanPos := fun b z hz ↦ by
    have hle : m ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2 :=
      quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 2
    have hmono : meanObservationPrice ((finiteNormalMean Finset.univ mean.summands).field ∘
          (((site.withMaterialPhases phase wave).chart b).symm : X → M)) z m
          (site.withMaterialPhases phase wave).δ ≤
        meanObservationPrice ((finiteNormalMean Finset.univ mean.summands).field ∘
          (((site.withMaterialPhases phase wave).chart b).symm : X → M)) z
          (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)
          (site.withMaterialPhases phase wave).δ := by
      unfold meanObservationPrice
      refine max_le (le_max_left _ _) ((?_ : _ ≤ _).trans (le_max_right _ _))
      have hcast : m + 3 ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2 + 3 :=
        Nat.add_le_add_right hle 3
      let g : ℕ → ℝ := fun k ↦ (site.withMaterialPhases phase wave).δ ^ k *
        ‖iteratedFDeriv ℝ k (fderiv ℝ ((finiteNormalMean Finset.univ mean.summands).field ∘
          (((site.withMaterialPhases phase wave).chart b).symm : X → M))) z‖
      have h1 : (∑ t : Fin (m + 3), g t.val) = ∑ k ∈ Finset.range (m + 3), g k := Fin.sum_univ_eq_sum_range g _
      have h2 : (∑ t : Fin (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2 + 3), g t.val) =
          ∑ k ∈ Finset.range (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2 + 3), g k :=
        Fin.sum_univ_eq_sum_range g _
      change (∑ t : Fin (m + 3), g t.val) ≤ _
      rw [h1, h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcast)
        fun k _ _ ↦ mul_nonneg (pow_nonneg (Real.rpow_nonneg site.positive.le _) k) (norm_nonneg _)
    exact hmono.trans (mean.movement b z hz)
  meanMove := fun b z hz ↦ mean.paidPosition b z hz
  meanLast := fun b z hz k hk ↦
    mean.paidError b z hz k (hk.trans (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 2))
  approx := fun b z hz k hk u v ↦ by
    obtain ⟨O, read, cont, e₁, e₂, opO, zO, hread, hle, j₁, j₂⟩ :=
      mean.remaining b z hz k (hk.trans (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 2)) u v
    exact ⟨O, read, cont, e₁, e₂, opO, zO, fun a ↦ hread a (Finset.mem_univ a), hle, j₁, j₂⟩

omit [DecidableEq Cut] [Fintype «ι»] [T2Space M] in
/-- Recover `QuarticComponentData.MeanReady` for Stage 3 from ANY `Stage3MeanPacket` and
`G : RegisteredGridSpectrum live U V Z 2 Cut`. -/
theorem Stage3MeanPacket.meanReady [Fintype Cut]
    {site : Site} {phase : κ → M → ℝ} {wave : κ → ℝ} {m : ℕ} {U V Z : Weight} {M_cap E_cap : ℝ}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (P : Stage3MeanPacket (site.withMaterialPhases phase wave) m U V Z M_cap E_cap)
    (D₀ : QuarticComponentData n «ι» G.count) (read : ∀ a, G.reads D₀ a)
    (hval : D₀.meanValue = P.meanValue) (herr : D₀.meanError = P.meanError) :
    let live := site.withMaterialPhases phase wave
    D₀.MeanReady live.chart live.obs (quarticFourthForcing U.weight V.weight Z.weight)
      live.reference live.σ live.δ m (finiteNormalMean Finset.univ P.summands) := by
  intro live
  let Q := mixedChartSelection live.demand U V Z live.phase live.wavelength 2
  refine QuarticComponentData.MeanReady.of_normalized_reference D₀ live.chart live.obs
    (quarticFourthForcing U.weight V.weight Z.weight) live.scale live.reference live.smooth
    live.slope live.δ m (finiteNormalMean Finset.univ P.summands) ?_
  change D₀.MeanReady live.chart live.obs (mixedLowerForcing live.demand U.weight V.weight Z.weight 2)
    live.G live.slope live.δ m (finiteNormalMean Finset.univ P.summands)
  rw [← mixedChartSelection_tensor live.demand U V Z live.phase live.wavelength 2]
  refine meanReady_of_actual_fourier_sampling Q D₀ live.chart live.obs live.G
    (contMDiff_const_rescale live.reference live.smooth (live.scale : ℝ)⁻¹)
    (fun b ↦ nativeChart_mem_maximalAtlas (live.atlas.smoothChart b) _ _)
    (fun b ↦ nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff b) _ _)
    live.slope_ne (Real.rpow_nonneg live.positive.le _) m Finset.univ P.summands ?_ ?_
  · rw [hval]
    exact P.meanPos
  · intro b z hz k hk u v
    obtain ⟨O, row, cont, e₁, e₂, opO, hitO, normal, bound, ⟨left⟩, right⟩ := P.approx b z hz k hk u v
    rw [herr]
    refine ⟨O, row, cont, e₁, e₂, opO, hitO, fun a _ ↦ normal a, bound, ?_, right⟩
    have target := nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff b) _ _ hz
    let T := left.window ∩ (live.chart b).target
    have ot : IsOpen T := left.isOpen.inter (live.chart b).open_target
    have there : z ∈ T := ⟨left.mem, target⟩
    have same : EqOn (fun x ↦ Q.observed b (live.chart b) x u v -
          (∑ a, (D₀.carrier b a x * D₀.principal b a u v x).re) - cont x)
        (fun x ↦ (mixedChartLift live U V Z 2).formalMean b (live.chart b) u v x - cont x) T :=
      fun x hx ↦ congrArg (fun y ↦ y - cont x)
        (RegisteredGridSpectrum.principal_sum site phase wave G D₀ read b x u v hx.2)
    refine ⟨⟨T, ot, there, ?_, ?_⟩⟩
    · exact (left.reg.mono Set.inter_subset_left).congr_of_eventuallyEq_of_mem
        (same.eventuallyEq_of_mem self_mem_nhdsWithin) there
    · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k there]
      exact left.restrict_bound ot there

/-- Parameter-stripped single-word prepaid geometry at Stage 3 (`i = 2`), isolating `whnf` from
`mixedGridWord` / `dite` / `Classical.choose` unfolding. -/
private theorem stage3_word_prepaid_geometry
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (live : Site) (R : MixedInverseRates)
    (U V Z : Weight) (order : ℕ) (cut r₀ r₁ r₂ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (D₀ : Word) (mask : X → ℝ)
    (hblank : R.words j β basis ({D₀.blank with seed := 1} : Word)
      (live.chart D₀.source) live.G live.slope live.amplitude order)
    (hopen : IsOpen D₀.domain) (hsub : D₀.samples ⊆ D₀.domain)
    (hoff : ∀ y ∈ D₀.domain, y ∉ D₀.outerBody → mask y = 0)
    (hw1 : live.amplitude ^ D₀.exponent ≤ 1)
    (hseed : D₀.seed = (foldedPhysicalSeedRate j order 1 cut r₀ r₁ r₂ 2).positiveRate.value
      live.amplitude live.δ τ 2)
    (hvel : ∀ z ∈ D₀.samples ∩ tsupport mask,
      let ell : {t : ℝ // 0 < t} :=
        ⟨Real.sqrt (live.amplitude ^ D₀.exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩
      live.observedVelocityWindow U D₀.source order ell r₀ τ 0 z ∧
      live.observedVelocityWindow V D₀.source order ell r₁ τ 1 z ∧
      live.observedVelocityWindow Z D₀.source order ell r₂ τ 2 z)
    (hmask : ∀ z ∈ D₀.samples ∩ tsupport mask,
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet order
          ⟨Real.sqrt (live.amplitude ^ D₀.exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩
          patchM {z} mask cutoffFee ∧
        cut.Pays live.amplitude live.δ τ 0 cutoffFee) :
    R.words j β basis (D₀.withFoldedSource j live U V Z 2 mask)
      (live.chart D₀.source) live.G live.slope live.amplitude order := by
  have hpre := D₀.prepaid_geometry_of_mask_samples j β basis live R U V Z 2 order
    mask cut r₀ r₁ r₂ τ hτ hblank hoff hw1 (fun z hz ↦ by
      obtain ⟨hU, hV, hZ⟩ := hvel z hz
      exact (stage3_mixedCellPointTables_of_observedVelocityWindow D₀ live U V Z order
        mask cut r₀ r₁ r₂ τ z hopen (hsub hz.1) hU hV hZ (hmask z hz)).some)
  have hsame : D₀.prepaidMaterialCell j live U V Z 2 mask order cut r₀ r₁ r₂ τ =
      D₀.withFoldedSource j live U V Z 2 mask := by
    unfold MixedIntegerWord.prepaidMaterialCell
    have hsd : (D₀.withFoldedSource j live U V Z 2 mask).seed =
        (foldedPhysicalSeedRate j order 1 cut r₀ r₁ r₂ 2).positiveRate.value
          live.amplitude live.δ τ 2 := hseed
    cases h : D₀.withFoldedSource j live U V Z 2 mask
    rw [h] at hsd
    dsimp only at hsd
    subst hsd
    rfl
  rwa [hsame] at hpre

omit [DecidableEq Cut] [Fintype «ι»] [T2Space M] in
/-- Parameter-stripped Stage-3 split-data assembly: combines single-letter harmonic modes
(`|l.support| ≤ 1`), multi-letter mixed modes (`2 ≤ |l.support|`), and a `Stage3MeanPacket` into
`QuarticComponentSolve ... 3 ... 5 5 {W₄}`. -/
private theorem stage3_assemble_split_data [Fintype Cut]
    (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ) (m : ℕ) (U V Z : Weight)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (harm mixed : QuarticComponentData n «ι» G.count)
    (p : Fin G.count → QuarticModeField n M)
    {M_cap E_cap : ℝ} (hM : M_cap ≤ 3) (hE : E_cap ≤ 3)
    (meanP : Stage3MeanPacket (site.withMaterialPhases phase wave) m U V Z M_cap E_cap)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) 3 m harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (entries : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      G.reads mixed a ∧ ∃ P : QuarticModeField n M,
        mixed.ModeReady site.chart site.obs site.reference site.σ site.δ m a P)
    (bill : quarticModeBill (site.withMaterialPhases phase wave) 3 m mixed
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card)) :
    let live := site.withMaterialPhases phase wave
    ∃ W₄ : QuarticWeight n M,
      QuarticComponentSolve live.chart live.obs 3 (quarticFourthForcing U.weight V.weight Z.weight)
        live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ 5 5 {W₄} := by
  classical
  intro live
  let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
  let data : QuarticComponentData n «ι» G.count := {
    wavelength := fun a ↦ if keep a then mixed.wavelength a else harm.wavelength a
    carrier := fun b a ↦ if keep a then mixed.carrier b a else harm.carrier b a
    principal := fun b a ↦ if keep a then mixed.principal b a else harm.principal b a
    meanValue := meanP.meanValue
    meanError := meanP.meanError
    packetValue := fun b z a ↦ if keep a then mixed.packetValue b z a else harm.packetValue b z a
    packetError := fun b z k a ↦ if keep a then mixed.packetError b z k a else harm.packetError b z k a }
  let modes : Fin G.count → QuarticModeField n M := fun a ↦
    if h : keep a then (entries a h).2.choose else p a
  have hsmall_lbl {a : Fin G.count} (h : ¬ keep a) : (mixedGridLabel G.labels a).support.card ≤ 1 := by
    change ¬ 2 ≤ (mixedGridLabel G.labels a).support.card at h; omega
  have hlarge_lbl {a : Fin G.count} (h : (mixedGridLabel G.labels a).support.card ≤ 1) : ¬ keep a :=
    Nat.not_le.mpr (Nat.lt_succ_of_le h)
  have hread (a : Fin G.count) : G.reads data a := by
    by_cases h : keep a
    · simpa only [RegisteredGridSpectrum.reads, data, h, ↓reduceIte] using (entries a h).1
    · simpa only [RegisteredGridSpectrum.reads, data, h, ↓reduceIte] using (single a (hsmall_lbl h)).1
  have hmeanReady := Stage3MeanPacket.meanReady G meanP data hread rfl rfl
  have hmode_single (a : Fin G.count) (h : (mixedGridLabel G.labels a).support.card ≤ 1) :
      data.ModeReady live.chart live.obs live.reference live.σ live.δ m a (modes a) := by
    have hn : ¬ keep a := hlarge_lbl h
    change data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)
    simpa only [QuarticComponentData.ModeReady, data, modes, hn, ↓reduceIte, ↓reduceDIte] using
      (single a h).2
  have hmode_mixed (a : Fin G.count) (h : 2 ≤ (mixedGridLabel G.labels a).support.card) :
      data.ModeReady live.chart live.obs live.reference live.σ live.δ m a (modes a) := by
    have hk : keep a := h
    change data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)
    simpa only [QuarticComponentData.ModeReady, data, modes, hk, ↓reduceIte, ↓reduceDIte] using
      (entries a hk).2.choose_spec
  have hbill_single : quarticModeBill live 3 m data (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
    intro b z hz
    have hv_eq : (∑ a with (mixedGridLabel G.labels a).support.card ≤ 1, data.packetValue b z a) =
        ∑ a with (mixedGridLabel G.labels a).support.card ≤ 1, harm.packetValue b z a :=
      Finset.sum_congr rfl fun a ha ↦ by
        have hn : ¬ keep a := hlarge_lbl (Finset.mem_filter.mp ha).2
        simp only [data, hn, ↓reduceIte]
    have he_eq (k : ℕ) : (∑ a with (mixedGridLabel G.labels a).support.card ≤ 1, data.packetError b z k a) =
        ∑ a with (mixedGridLabel G.labels a).support.card ≤ 1, harm.packetError b z k a :=
      Finset.sum_congr rfl fun a ha ↦ by
        have hn : ¬ keep a := hlarge_lbl (Finset.mem_filter.mp ha).2
        simp only [data, hn, ↓reduceIte]
    exact ⟨by rw [hv_eq]; exact (one b z hz).1, fun k hk ↦ by rw [he_eq k]; exact (one b z hz).2 k hk⟩
  have hbill_mixed : quarticModeBill live 3 m data keep := by
    intro b z hz
    have hv_eq : (∑ a with keep a, data.packetValue b z a) = ∑ a with keep a, mixed.packetValue b z a :=
      Finset.sum_congr rfl fun a ha ↦ by
        have hk : keep a := (Finset.mem_filter.mp ha).2
        simp only [data, hk, ↓reduceIte]
    have he_eq (k : ℕ) : (∑ a with keep a, data.packetError b z k a) =
        ∑ a with keep a, mixed.packetError b z k a :=
      Finset.sum_congr rfl fun a ha ↦ by
        have hk : keep a := (Finset.mem_filter.mp ha).2
        simp only [data, hk, ↓reduceIte]
    exact ⟨by rw [hv_eq]; exact (bill b z hz).1, fun k hk ↦ by rw [he_eq k]; exact (bill b z hz).2 k hk⟩
  have hbase : ∀ b z, z ∈ live.obs b →
      (Real.sqrt live.amplitude) ^ ((3 : Fin 4).val + 1) * data.meanValue b z ≤
        3 * (live.amplitude ^ ((((3 : Fin 4).val : ℝ) + 1) / 2 - 1 / 40) *
          live.δ ^ (-3 * ((3 : Fin 4).val : ℝ) / 2)) ∧
      ∀ k ≤ m, (Real.sqrt live.amplitude) ^ ((3 : Fin 4).val + 1) * data.meanError b z k ≤
        3 * live.amplitude ^ (2 + 1 / 8 : ℝ) := fun b z hz ↦
    ⟨(meanP.meanMove b z hz).trans (mul_le_mul_of_nonneg_right hM
        (mul_nonneg (Real.rpow_nonneg live.positive.le _)
          (Real.rpow_nonneg (Real.rpow_nonneg live.positive.le _) _))),
     fun k hk ↦ (meanP.meanLast b z hz k hk).trans
        (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg live.positive.le _))⟩
  exact ⟨QuarticWeight.fromComponents data.wavelength (finiteNormalMean Finset.univ meanP.summands) modes,
    QuarticComponentData.solveOfSplitModes live 3 m data
      (quarticFourthForcing U.weight V.weight Z.weight)
      (finiteNormalMean Finset.univ meanP.summands) modes (mixedGridLabel G.labels)
      hmeanReady hbase hmode_single hmode_mixed hbill_single hbill_mixed⟩

/-- **Direct Stage-3 Split-Mode Carrier Solver (`mass ≤ 4`, NO `live.uses Z (forcing 1)`)**:
from:
- `G : RegisteredGridSpectrum live U V Z 2 Cut` (automatically built from `CarrierAncestryAt` deg 1, 2, 3),
- `Stage3LocalAncestry live U V Z countRate loss` (automatically satisfied by `Z = appendMixed Z₀ H`!),
- a single-letter harmonic solver (`|l.support| ≤ 1`, cost `≤ 1`),
- multi-letter `MaterialWordPatch.Measured` (`2 ≤ |l.support|`, standard `mass ≤ 4`!),
- slow-width `observedVelocityWindow` for `(U, V, Z)` and cutoff `ForcingJet`, and
- a Stage-3 normal-mean packet `Stage3MeanPacket live m U V Z M_cap E_cap` (`M_cap ≤ 3, E_cap ≤ 3`),
constructs the complete Stage-3 weight `W₄` and proves
`QuarticComponentSolve live.chart live.obs 3 (quarticFourthForcing U.weight V.weight Z.weight) live.reference m (Real.sqrt h) live.σ h live.δ 5 5 {W₄}`! -/
theorem stage3_solve_of_material_grid_and_localAncestry [Fintype Cut] [DecidableEq «ι»]
    [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth : ℕ)
    (U V Z : Weight) (countRate loss : ℝ≥0)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (anc : Stage3LocalAncestry (site.withMaterialPhases phase wave) U V Z countRate loss)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) 3 m harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (patch : ∀ c : Cut, Row → MaterialWordPatch (site.withMaterialPhases phase wave) j (G.origin c) F q)
    (cut r₀ r₁ r₂ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    {M_cap E_cap : ℝ} (hM : M_cap ≤ 3) (hE : E_cap ≤ 3)
    (meanP : Stage3MeanPacket (site.withMaterialPhases phase wave) m U V Z M_cap E_cap) :
    let live := site.withMaterialPhases phase wave
    let order := m + 3 + depth
    let rate := foldedPhysicalSeedRate j order 1 cut r₀ r₁ r₂ 2
    let c := rate.stageRates base τ
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R.buffered m depth
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → (patch c₀ l).Measured β basis R order l) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → G.body c₀ ⊆ (patch c₀ l).samples) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → ∀ z ∈ (patch c₀ l).domain, z ∉ (patch c₀ l).body →
      G.partition c₀ ((live.chart (G.origin c₀)).symm z) = 0) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
      ∀ z ∈ (patch c₀ l).samples ∩ tsupport (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)),
      live.observedVelocityWindow U (G.origin c₀) order
        ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₀ τ 0 z ∧
      live.observedVelocityWindow V (G.origin c₀) order
        ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₁ τ 1 z ∧
      live.observedVelocityWindow Z (G.origin c₀) order
        ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₂ τ 2 z) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
      ∀ z ∈ (patch c₀ l).samples ∩ tsupport (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)),
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet order
          ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩
          patchM {z} (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)) cutoffFee ∧
        cut.Pays live.amplitude live.δ τ 0 cutoffFee) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
      (live.chart (G.origin c₀)).symm '' (patch c₀ l).body ⊆ live.window (G.origin c₀)) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → let w := live.amplitude ^ (patch c₀ l).exponent
      live.δ ≤ w ∧ w ≤ 1 ∧ 0 < (patch c₀ l).determinant / 2 ∧
      live.δ ^ (1 / 2 : ℝ) ≤ base.determinant * ((patch c₀ l).determinant / 2) ∧
      w / (Real.sqrt w * ((patch c₀ l).determinant / 2)) ≤ base.determinant * live.amplitude ^ base.gap) →
    3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
    fees.1 * ((base.determinant : ℝ) * live.amplitude ^ base.gap) ≤ 1 →
    (∀ x, ((G.partition.fintsupport x).card : ℝ) ≤ (base.cut : ℝ) * live.amplitude ^ (-base.cutLoss)) →
    ∀ {loss₀ disc : ℝ}, 0 ≤ disc →
    c.cutLoss + (4 : ℝ) * (loss : ℝ) + c.seedLoss ≤ loss₀ →
    loss₀ + disc ≤ 1 / 40 →
    (let bill := mixedChainPrices (q := q) j β basis live R.buffered c m depth 4 countRate;
      bill.1 * live.amplitude ^ disc ≤ 1 ∧ bill.2 * live.amplitude ^ disc ≤ 1) →
    ∃ W₄ : QuarticWeight n M,
      QuarticComponentSolve live.chart live.obs 3 (quarticFourthForcing U.weight V.weight Z.weight)
        live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ 5 5 {W₄} := by
  classical
  intro live order rate c fees hmeas hwinIn hoff hvel hmask hinWin hband hdepth hsmall hcuts
    loss₀ disc hdisc hres hsum hbill
  let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
  obtain ⟨domain, hdom⟩ : ∃ domain : Cut → Row → Set X,
      ∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
        IsOpen (domain c₀ l) ∧ (patch c₀ l).samples ⊆ domain c₀ l ∧ domain c₀ l ⊆ (patch c₀ l).domain ∧
        R.buffered.words j β basis ({((patch c₀ l).cell l (domain c₀ l)).blank with seed := 1} : Word)
          (live.chart (G.origin c₀)) live.G live.slope live.amplitude order := by
    have getBlank (c₀ : Cut) (l : Row) (hit : l ∈ G.labels c₀) (hmany : 2 ≤ l.support.card) :=
      MaterialWordPatch.Measured.unitBlank_at_mass (hmeas c₀ l hit hmany)
        (stage3Forcing_selected_mass_le_four hit)
    refine ⟨fun c₀ l ↦ if h : l ∈ G.labels c₀ ∧ 2 ≤ l.support.card then (getBlank c₀ l h.1 h.2).choose
      else (patch c₀ l).domain, fun c₀ l hit hmany ↦ ?_⟩
    have hcond : l ∈ G.labels c₀ ∧ 2 ≤ l.support.card := ⟨hit, hmany⟩
    have hdeq : (if h : l ∈ G.labels c₀ ∧ 2 ≤ l.support.card then (getBlank c₀ l h.1 h.2).choose
        else (patch c₀ l).domain) = (getBlank c₀ l hit hmany).choose := by
      simp only [hcond, and_self, ↓reduceDIte]
    have b := (getBlank c₀ l hit hmany).choose_spec.choose_spec
    dsimp only
    rw [hdeq]
    exact ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.toRaw (by norm_num)⟩
  let charge := rate.positiveRate.value live.amplitude live.δ τ 2
  let geometry : Cut → Row → Word := fun c₀ l ↦ {((patch c₀ l).cell l (domain c₀ l)) with seed := charge}
  let cell := mixedGridCell G.labels
  let baseWord := mixedGridWord live G.labels G.origin geometry
  let maskAt : Fin G.count → X → ℝ := fun a y ↦ G.partition (cell a) ((live.chart (baseWord a).source).symm y)
  have hgeom (a : Fin G.count) (ha : keep a) :
      R.buffered.words j β basis ((baseWord a).withFoldedSource j live U V Z 2 (maskAt a))
        (live.chart (baseWord a).source) live.G live.slope live.amplitude order := by
    let c₀ := cell a
    let l₀ := mixedGridLabel G.labels a
    have hit : l₀ ∈ G.labels c₀ := (mixedGridIndex G.labels a).2.property
    have hs := hdom c₀ l₀ hit ha
    exact stage3_word_prepaid_geometry j β basis live R.buffered U V Z order cut r₀ r₁ r₂ τ hτ
      (baseWord a) (maskAt a) hs.2.2.2 hs.1 hs.2.1
      (fun y hy hout ↦ hoff c₀ l₀ hit ha y (hs.2.2.1 hy) hout)
      (hband c₀ l₀ hit ha).2.1 rfl
      (hvel c₀ l₀ hit ha) (hmask c₀ l₀ hit ha)
  have hseed (a : Fin G.count) (_ : keep a) :
      (baseWord a).seed ≤ (c.seed : ℝ) * live.amplitude ^ (-c.seedLoss) * live.δ ^ (-3 * (2 : ℝ) / 2) :=
    ((baseWord a).prepaidMaterialCell_seed_value j live U V Z 2 order (maskAt a) cut r₀ r₁ r₂ τ base).le
  obtain ⟨entries, bill⟩ := purchase_stage3_mixed_entries_of_localAncestry j β basis site phase wave G
    geometry R.buffered c m depth countRate loss anc meanP.meanValue meanP.meanError hdisc hres hsum hbill
    hdepth hsmall hcuts hgeom
    (fun a ha ↦ (hwinIn (cell a) (mixedGridLabel G.labels a) (mixedGridIndex G.labels a).2.property ha).trans
      (hdom (cell a) (mixedGridLabel G.labels a) (mixedGridIndex G.labels a).2.property ha).2.1)
    (fun a ha ↦ hinWin (cell a) (mixedGridLabel G.labels a) (mixedGridIndex G.labels a).2.property ha)
    (fun a ha ↦ hband (cell a) (mixedGridLabel G.labels a) (mixedGridIndex G.labels a).2.property ha)
    hseed
  let W := fun a ↦ (baseWord a).withFoldedSource j live U V Z 2 (maskAt a)
  let mixed := mixedComponentData W j live.chart depth m site.slope site.amplitude fees.1 fees.2
    (site.transition m) site.δ meanP.meanValue meanP.meanError
  exact stage3_assemble_split_data site phase wave m U V Z G harm mixed p hM hE meanP single one
    (fun a ha ↦ ⟨(entries a ha).1, (entries a ha).2.choose, (entries a ha).2.choose_spec.1⟩) bill

/-- **Shifted-Stage-2 specialization of `stage3_solve_of_material_grid_and_localAncestry`**:
automatically builds `Stage3LocalAncestry` (with zero count/loss inflation!) AND combines
slow-width `observedVelocityWindow` for `Z₀` and `H` into `Z := appendMixed Z₀ H`! -/
theorem stage3_solve_of_shifted_stage2_material_grid [Fintype Cut] [DecidableEq «ι»]
    [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth : ℕ)
    (U V Z₀ H : Weight)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (priorV : (site.withMaterialPhases phase wave).uses V
      ((site.withMaterialPhases phase wave).forcing U U U 0))
    (priorZ₀ : (site.withMaterialPhases phase wave).uses Z₀
      ((site.withMaterialPhases phase wave).forcing U V U 1))
    (hshift : ∀ a : Fin H.weight.count, ∃ u : Fin U.weight.count,
      H.label a = U.label u ∧
      tsupport (H.weight.realField a) ∪ tsupport (H.weight.imagField a) ⊆
        ((site.withMaterialPhases phase wave).chart (cover.source u)).symm '' cover.body u)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V (appendMixed Z₀ H) 2 Cut)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) 3 m harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (patch : ∀ c : Cut, Row → MaterialWordPatch (site.withMaterialPhases phase wave) j (G.origin c) F q)
    (cut r₀ r₁ r₂₀ r₂₁ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    {M_cap E_cap : ℝ} (hM : M_cap ≤ 3) (hE : E_cap ≤ 3)
    (meanP : Stage3MeanPacket (site.withMaterialPhases phase wave) m U V (appendMixed Z₀ H) M_cap E_cap) :
    let live := site.withMaterialPhases phase wave
    let Z := appendMixed Z₀ H
    let order := m + 3 + depth
    let r₂ := appendSeedRate r₂₀ r₂₁
    let rate := foldedPhysicalSeedRate j order 1 cut r₀ r₁ r₂ 2
    let c := rate.stageRates base τ
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R.buffered m depth
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → (patch c₀ l).Measured β basis R order l) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → G.body c₀ ⊆ (patch c₀ l).samples) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → ∀ z ∈ (patch c₀ l).domain, z ∉ (patch c₀ l).body →
      G.partition c₀ ((live.chart (G.origin c₀)).symm z) = 0) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
      ∀ z ∈ (patch c₀ l).samples ∩ tsupport (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)),
      live.observedVelocityWindow U (G.origin c₀) order
        ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₀ τ 0 z ∧
      live.observedVelocityWindow V (G.origin c₀) order
        ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₁ τ 1 z ∧
      live.observedVelocityWindow Z₀ (G.origin c₀) order
        ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₂₀ τ 2 z ∧
      live.observedVelocityWindow H (G.origin c₀) order
        ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₂₁ τ 2 z) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
      ∀ z ∈ (patch c₀ l).samples ∩ tsupport (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)),
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet order
          ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩
          patchM {z} (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)) cutoffFee ∧
        cut.Pays live.amplitude live.δ τ 0 cutoffFee) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
      (live.chart (G.origin c₀)).symm '' (patch c₀ l).body ⊆ live.window (G.origin c₀)) →
    (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → let w := live.amplitude ^ (patch c₀ l).exponent
      live.δ ≤ w ∧ w ≤ 1 ∧ 0 < (patch c₀ l).determinant / 2 ∧
      live.δ ^ (1 / 2 : ℝ) ≤ base.determinant * ((patch c₀ l).determinant / 2) ∧
      w / (Real.sqrt w * ((patch c₀ l).determinant / 2)) ≤ base.determinant * live.amplitude ^ base.gap) →
    3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
    fees.1 * ((base.determinant : ℝ) * live.amplitude ^ base.gap) ≤ 1 →
    (∀ x, ((G.partition.fintsupport x).card : ℝ) ≤ (base.cut : ℝ) * live.amplitude ^ (-base.cutLoss)) →
    ∀ {loss₀ disc : ℝ}, 0 ≤ disc →
    c.cutLoss + (4 : ℝ) * (cover.loss : ℝ) + c.seedLoss ≤ loss₀ →
    loss₀ + disc ≤ 1 / 40 →
    (let bill := mixedChainPrices (q := q) j β basis live R.buffered c m depth 4 cover.countRate;
      bill.1 * live.amplitude ^ disc ≤ 1 ∧ bill.2 * live.amplitude ^ disc ≤ 1) →
    ∃ W₄ : QuarticWeight n M,
      QuarticComponentSolve live.chart live.obs 3 (quarticFourthForcing U.weight V.weight Z.weight)
        live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ 5 5 {W₄} := by
  intro live Z order r₂ rate c fees hmeas hwinIn hoff hvel hmask hinWin hband hdepth hsmall hcuts
    loss₀ disc hdisc hres hsum hbill
  have hanc : Stage3LocalAncestry live U V Z cover.countRate cover.loss :=
    Stage3LocalAncestry.shifted_stage2_from_cover cover priorV priorZ₀ hshift
  refine stage3_solve_of_material_grid_and_localAncestry j β basis site phase wave R base m depth
    U V Z cover.countRate cover.loss G hanc harm p single one patch cut r₀ r₁ r₂ τ hτ hM hE meanP
    hmeas hwinIn hoff ?_ hmask hinWin hband hdepth hsmall hcuts hdisc hres hsum hbill
  intro c₀ l hit hmany z hz
  obtain ⟨hU, hV, hZ₀, hH⟩ := hvel c₀ l hit hmany z hz
  exact ⟨hU, hV, observedVelocityWindow_appendMixed live Z₀ H (G.origin c₀) order
    ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₂₀ r₂₁ τ hτ 2 z hZ₀ hH⟩

end DirectStage3SplitCarrierSolver

/-! ### Section 4: End-to-end wiring into `PhysicalQuarticPacketSolve` -/

section ReachedShiftedPacketClosure

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

/-- **End-to-End Closure A (`PhysicalQuarticPacketSolve` via Shifted Stage 2 + Direct Stage-3
Split-Mode Carrier Solver at `mass ≤ 4`)**:
wires:
- Stage 0: `primary` (`U`, price `1`),
- Stage 1: `second : RegisteredSplitStage ... 0` (`V`, price `5`),
- Stage 2: zero-mean `third₀ : RegisteredSplitStage ... 1` (price `2`) + homogeneous shift `H`
  (price `3`) → `Z := appendMixed third₀.output H` (price `2 + 3 = 5`, ZERO `ker(II_G)` obstruction!),
- Stage 3: direct split-mode carrier solver `W₄` (price `5`, `mass ≤ 4`, ZERO `L.uses Z (forcing 1)`!)
directly into canonical `PhysicalQuarticPacketSolve`! -/
theorem physical_packet_of_shifted_stage2_and_stage3_split_carrier
    {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄] [DecidableEq C₄]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X)
    (s : {t : ℝ // 0 < t}) (hs : (s : ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (budget : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    (R : MixedInverseRates) (base : MixedStageRates) (depth : ℕ)
    (cut r₀ r₁ r₂₀ r₂₁ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    {M_cap E_cap : ℝ} (hM : M_cap ≤ 3) (hE : E_cap ≤ 3) :
    let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    let m := (B.block (r + 1)).grade
    let live := site.withMaterialPhases phase wave
    let order := m + 3 + depth
    let r₂ := appendSeedRate r₂₀ r₂₁
    let rate := foldedPhysicalSeedRate j order 1 cut r₀ r₁ r₂ 2
    let st := rate.stageRates base τ
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R.buffered m depth
    ∀ (primary : PrimaryFeedbackComponents live m 1 1)
      (cover : MixedPrimaryCover live primary.selected)
      (second : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost
        primary.selected primary.selected primary.selected 0 C₂)
      (third₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost
        primary.selected second.output primary.selected 1 C₃)
      (H : Weight),
      cost.meanMovement 1 = 0 →
      cost.meanError 1 = 0 →
      QuarticComponentSolve live.chart live.obs 2 0 live.reference m (Real.sqrt live.amplitude)
        live.σ live.amplitude live.δ 3 3 {H.weight} →
      live.uses second.output (live.forcing primary.selected primary.selected primary.selected 0) →
      live.uses third₀.output (live.forcing primary.selected second.output primary.selected 1) →
      (∀ a : Fin H.weight.count, ∃ u : Fin primary.selected.weight.count,
        H.label a = primary.selected.label u ∧
        tsupport (H.weight.realField a) ∪ tsupport (H.weight.imagField a) ⊆
          (live.chart (cover.source u)).symm '' cover.body u) →
      ∀ (G : RegisteredGridSpectrum live primary.selected second.output (appendMixed third₀.output H) 2 C₄)
        (harm : QuarticComponentData n «ι» G.count) (p₀ : Fin G.count → QuarticModeField n M),
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p₀ a)) →
      quarticModeBill live 3 m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
      ∀ (patch : ∀ c₀ : C₄, Row → MaterialWordPatch live j (G.origin c₀) F q),
      Stage3MeanPacket live m primary.selected second.output (appendMixed third₀.output H) M_cap E_cap →
      (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → (patch c₀ l).Measured β basis R order l) →
      (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → G.body c₀ ⊆ (patch c₀ l).samples) →
      (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → ∀ z ∈ (patch c₀ l).domain, z ∉ (patch c₀ l).body →
        G.partition c₀ ((live.chart (G.origin c₀)).symm z) = 0) →
      (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
        ∀ z ∈ (patch c₀ l).samples ∩ tsupport (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)),
        live.observedVelocityWindow primary.selected (G.origin c₀) order
          ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₀ τ 0 z ∧
        live.observedVelocityWindow second.output (G.origin c₀) order
          ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₁ τ 1 z ∧
        live.observedVelocityWindow third₀.output (G.origin c₀) order
          ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₂₀ τ 2 z ∧
        live.observedVelocityWindow H (G.origin c₀) order
          ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩ r₂₁ τ 2 z) →
      (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
        ∀ z ∈ (patch c₀ l).samples ∩ tsupport (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)),
        ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
          ForcingJet order
            ⟨Real.sqrt (live.amplitude ^ (patch c₀ l).exponent),
              Real.sqrt_pos.2 (Real.rpow_pos_of_pos live.positive _)⟩
            patchM {z} (fun y ↦ G.partition c₀ ((live.chart (G.origin c₀)).symm y)) cutoffFee ∧
          cut.Pays live.amplitude live.δ τ 0 cutoffFee) →
      (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card →
        (live.chart (G.origin c₀)).symm '' (patch c₀ l).body ⊆ live.window (G.origin c₀)) →
      (∀ c₀ l, l ∈ G.labels c₀ → 2 ≤ l.support.card → let w := live.amplitude ^ (patch c₀ l).exponent
        live.δ ≤ w ∧ w ≤ 1 ∧ 0 < (patch c₀ l).determinant / 2 ∧
        live.δ ^ (1 / 2 : ℝ) ≤ base.determinant * ((patch c₀ l).determinant / 2) ∧
        w / (Real.sqrt w * ((patch c₀ l).determinant / 2)) ≤ base.determinant * live.amplitude ^ base.gap) →
      3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
      fees.1 * ((base.determinant : ℝ) * live.amplitude ^ base.gap) ≤ 1 →
      (∀ x, ((G.partition.fintsupport x).card : ℝ) ≤ (base.cut : ℝ) * live.amplitude ^ (-base.cutLoss)) →
      ∀ {loss₀ disc : ℝ}, 0 ≤ disc →
      st.cutLoss + (4 : ℝ) * (cover.loss : ℝ) + st.seedLoss ≤ loss₀ →
      loss₀ + disc ≤ 1 / 40 →
      (let bill := mixedChainPrices (q := q) j β basis live R.buffered st m depth 4 cover.countRate;
        bill.1 * live.amplitude ^ disc ≤ 1 ∧ bill.2 * live.amplitude ^ disc ≤ 1) →
      PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s : ℝ) * μ) r (blockExponent r / 8192) p := by
  intro site m live order r₂ rate st fees primary cover second third₀ H hM1 hE1 hH priorV priorZ₀
    hshift G harm p₀ single one patch meanP hmeas hwinIn hoff hvel hmask hinWin hband hdepth
    hsmall hcuts loss₀ disc hdisc hres hsum hbill
  let Z := appendMixed third₀.output H
  have hstage2 := shifted_stage2_componentSolve third₀ hM1 hE1 H hH
  obtain ⟨W₄, hstage3⟩ := stage3_solve_of_shifted_stage2_material_grid j β basis site phase wave
    R base m depth primary.selected second.output third₀.output H cover priorV priorZ₀ hshift G
    harm p₀ single one patch cut r₀ r₁ r₂₀ r₂₁ τ hτ hM hE meanP hmeas hwinIn hoff hvel hmask
    hinWin hband hdepth hsmall hcuts hdisc hres hsum hbill
  let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have hfit : w ≤ site.δ := by
    change p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192)) ≤
      p.amplitude ^ (blockExponent r + 2 * sampling.β)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by linarith only [sampling.fine_width])
  have hstage3_exit := quarticComponentSolve_narrow_width site.positive.le hw hfit (by norm_num) hstage3
  exact physicalQuarticPacketSolve_of_two_widths A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p
    windows primary.selected.weight second.output.weight Z.weight W₄ budget
    primary.componentSolve second.solve hstage2 hstage3_exit

/-- **End-to-End Closure B (`PhysicalQuarticPacketSolve` via Shifted Stage 2 +
`CommonGridFourthNormalMeans` at Exit Width `w ≤ site.δ`)**:
directly pairs the shifted Stage-2 `2 + 3 = 5` solver (`Z := appendMixed third₀.output H`) with
upstream `solve_terminal_common_normal_at_exit`, matching Seat 00's `CommonGridFourthNormalMeans`
pipeline verbatim! -/
theorem physical_packet_of_shifted_stage2_and_common_normal_exit
    {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X)
    (s : {t : ℝ // 0 < t}) (hs : (s : ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (budget : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    let m := (B.block (r + 1)).grade
    let live := site.withMaterialPhases phase wave
    let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
    ∀ (primary : PrimaryFeedbackComponents live m 1 1)
      (second : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost
        primary.selected primary.selected primary.selected 0 C₂)
      (third₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m raw cost
        primary.selected second.output primary.selected 1 C₃)
      (H : Weight),
      cost.meanMovement 1 = 0 →
      cost.meanError 1 = 0 →
      QuarticComponentSolve live.chart live.obs 2 0 live.reference m (Real.sqrt live.amplitude)
        live.σ live.amplitude live.δ 3 3 {H.weight} →
      ∀ (G : RegisteredGridSpectrum live primary.selected second.output (appendMixed third₀.output H) 2 C₄),
      CommonGridFourthNormalMeans cost site phase wave r m primary.selected second.output
        (appendMixed third₀.output H) →
      (cost.meanMovement 2 : ℝ) ≤ 3 →
      (cost.meanError 2 : ℝ) ≤ 3 →
      ∀ (data : QuarticComponentData n «ι» G.count), (∀ a, G.reads data a) →
      ∀ (modes : Fin G.count → QuarticModeField n M),
      (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)) →
      quarticModeBill live 3 m (data.exitPrices site.δ w)
        (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
      quarticModeBill live 3 m (data.exitPrices site.δ w)
        (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) →
      PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s : ℝ) * μ) r (blockExponent r / 8192) p := by
  intro site m live w primary second third₀ H hM1 hE1 hH G receipt hM2 hE2 data read modes
    hready hone hmany
  let Z := appendMixed third₀.output H
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have hfit : w ≤ site.δ := by
    change p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192)) ≤
      p.amplitude ^ (blockExponent r + 2 * sampling.β)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by linarith only [sampling.fine_width])
  have hstage2 := shifted_stage2_componentSolve third₀ hM1 hE1 H hH
  have hstage3 := RegisteredGridSpectrum.solve_terminal_common_normal_at_exit site phase wave G
    receipt hM2 hE2 w hw hfit data read modes hready hone hmany
  exact physicalQuarticPacketSolve_of_two_widths A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p
    windows primary.selected.weight second.output.weight Z.weight
    (QuarticWeight.fromComponents data.wavelength (finiteNormalMean Finset.univ receipt.means) modes)
    budget primary.componentSolve second.solve hstage2 hstage3

end ReachedShiftedPacketClosure

end NeonShiftedStage3
end CriticalEmbedding.Convergence
end
