import CriticalEmbedding.Coefficients.ComplexSliceRank
import CriticalEmbedding.Endpoint.MaterialProviderAssembly
import CriticalEmbedding.Endpoint.FundedRowRealization

/-!
# Absolute dimension on the real coefficient slice

Complex plane and sparse witness parameters both contribute twice their complex
coordinate counts.  The prefix now has size `ceilSqrt n / 4`.  A sequence with
at most `32 * ceilSqrt n` stalls leaves `13603 * ceilSqrt n` directions in
addition to the linear inventory defect.  The dimension below pays these costs
before the register coefficients, scalar jets, material manifold or atlas are
chosen.  The rank and prefix hypotheses concern the same evaluated matrix.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Manifold Matrix Module Coefficients Coefficients.Continuation Incidence
open Incidence.LargeSupport
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

/-- One absolute dimension for the three real registers and the complex tests
on the real scalar slice. -/
def realSliceDimensionThreshold : ℕ := max materialProviderThreshold (absoluteDimensionThreshold 13603)

theorem realSlice_provider {n : ℕ} (hn : realSliceDimensionThreshold ≤ n) :
    materialProviderThreshold ≤ n := (le_max_left _ _).trans hn

theorem realSlice_fixed {n : ℕ} (hn : realSliceDimensionThreshold ≤ n) :
    fixedDimensionThreshold ≤ n := (le_max_left _ _).trans (realSlice_provider hn)

theorem realSlice_numericTail {n : ℕ} (hn : realSliceDimensionThreshold ≤ n) :
    absoluteDimensionThreshold 13603 ≤ n := (le_max_right _ _).trans hn

theorem realSlice_numerics {n : ℕ} (hn : realSliceDimensionThreshold ≤ n) :
    AbsoluteDimensionNumerics n 13603 := absoluteDimensionNumerics 13603 n (realSlice_numericTail hn)

theorem realSlice_scale {n : ℕ} (hn : realSliceDimensionThreshold ≤ n) :
    10000000000 * sqrtAllowance 13603 n ≤ n := by
  obtain ⟨_, hroot⟩ := max_le_iff.mp (realSlice_numericTail hn)
  have hs := sqrtLossBudget hroot (le_refl ((100000000*(13603+1))*ceilSqrt n))
  unfold sqrtAllowance
  nlinarith only [hs, Nat.zero_le (ceilSqrt n)]

/-- Reserve room in the same vertical names for the whole retained graph and
both payment programs, even when the additional bill uses the larger loss. -/
theorem realSlice_named_injection {n extra : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (he : extra ≤ 13603*(n*ceilSqrt n)) :
    let hp := (realSlice_numerics hn).positive
    Nonempty ((RetainedPlanePoint n ⊕
      (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hp) ⊕
      (Fin (templateSlots (retainedOldDegree n)) ⊕
      (Fin ⌈2*(n : ℝ)*Real.sqrt n⌉₊ ⊕ Fin extra)))) ↪ Fin (verticalSlotCount n)) := by
  have htail : arithmeticThreshold 13603 ≤ n :=
    (arithmeticThreshold_monotone (by norm_num : 13603 ≤ 100000000*(13603+1))).trans (realSlice_numericTail hn)
  exact retainedNames_embed_held htail (realSlice_numerics hn).positive (le_refl _) he

private theorem direction_budget (n : ℕ) : 13603*ceilSqrt n ≤ sqrtAllowance 13603 n := by
  unfold sqrtAllowance
  omega

private theorem entry_budget (n : ℕ) : 13603*(n*ceilSqrt n) ≤ n*sqrtAllowance 13603 n := by
  calc
    _ = n*(13603*ceilSqrt n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left n (direction_budget n)

/-- Rank 17 is the limiting case.  The normal rank is counted over ℂ once,
whereas each graph coordinate and each projective pivot slot is counted twice. -/
theorem realSlice_smallRank_fee {n a Δ r c loss : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (ha : a ≤ n) (ha' : n-2 ≤ a) (hΔ : Δ+1 ≤ 846*ceilSqrt n)
    (hr : 17 ≤ r) (hr' : r ≤ 10000) (hc : c ≤ a) (hcr : 2*c ≤ r)
    (hl : loss ≤ 13603*ceilSqrt n) :
    n+n/20+loss+2*(a*(n-a))+2*(r*(Δ+1)-1) < (a-c)*(r-c) := by
  have hscale := realSlice_scale hn
  unfold sqrtAllowance at hscale
  have hbig := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  have hrow := Nat.mul_le_mul hr' hΔ
  have hgrass := Nat.mul_le_mul ha (by omega : n-a ≤ 2)
  have hcod := Nat.mul_le_mul (by omega : n-5002 ≤ a-c) (by omega : 9 ≤ r-c)
  omega

/-- The graph coordinates and pivot witness in this expression are the actual
spaces used by the complex Gram incidence chart. -/
theorem realSlice_planeWitness_fee {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {n v a Δ r c loss : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (hstar : ∀ j, (star j).card ≤ Δ+1) (ha : a ≤ n) (ha' : n-2 ≤ a)
    (hΔ : Δ+1 ≤ 846*ceilSqrt n) (hr : 17 ≤ r) (hr' : r ≤ 10000)
    (hc : c ≤ a) (hcr : 2*c ≤ r) (hl : loss ≤ 13603*ceilSqrt n)
    (hH : Module.finrank ℝ H ≤ n+n/20+loss) :
    Module.finrank ℝ (H × ((Fin a → Fin (n-a) → ℂ) × SparseWitnessCoordinates ℂ star i z)) <
      (a-c)*(r-c) := by
  rw [Module.finrank_prod]
  exact (Nat.add_le_add hH (complexPlaneWitness_realDimension (a := a) (d := n-a) star i z Δ hstar)).trans_lt
    (by simpa only [Nat.add_assoc] using realSlice_smallRank_fee hn ha ha' hΔ hr hr' hc hcr hl)

/-- The `32S` branch pays the material point, four real linear plane fees,
the torus dimension and the indicated exceptional directions. -/
theorem realSlice_stall_fee {n loss : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hl : loss ≤ 13603*ceilSqrt n) :
    5*n+n/20+loss < (32*ceilSqrt n)*(ceilSqrt n/4) := by
  let S := ceilSqrt n
  have hs : n ≤ S^2 := dimension_le_ceilSqrt_sq n
  have hround : S ≤ 4*(S/4)+3 := by omega
  have hprod := Nat.mul_le_mul_left (8*S) hround
  have hnpos := (realSlice_numerics hn).positive
  have hscale := realSlice_scale hn
  change 10000000000*((13603+1)*S) ≤ n at hscale
  change loss ≤ 13603*S at hl
  have hfee : loss+24*S ≤ n := by omega
  have hdiv : n/20 ≤ n := by omega
  change _ < (32*S)*(S/4)
  nlinarith only [hs, hprod, hnpos, hdiv, hfee]

/-- The radical coordinates can be charged separately at each singular
block. The sum below is the sum of those actual local rank lower bounds. -/
theorem realSlice_markedStall_fee {n m loss : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hl : loss ≤ 13603*ceilSqrt n) (hm : 32*ceilSqrt n ≤ m)
    (rank : Fin m → ℕ) (singular : Finset (Fin m))
    (hreg : ∀ i, i ∉ singular → ceilSqrt n/4 ≤ rank i)
    (hsing : ∀ i ∈ singular, ceilSqrt n+3 ≤ rank i) :
    5*n+n/20+loss+singular.card*(2*(ceilSqrt n/4-1)) < ∑ i, rank i := by
  have ha := Nat.mul_le_mul_right (ceilSqrt n/4) hm
  have hb := complexStalls_realDimensionBill rank singular hreg hsing
  have hc := realSlice_stall_fee hn hl
  omega

/-- The same doubled charges also fit the projected register when the
formal rank exceeds 10000.  The first branch charges only the pivot star,
the second pays every potentially nonzero entry. -/
theorem realSlice_largeRank_fees {n Δ loss entries : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hΔ : Δ+1 ≤ 846*ceilSqrt n) (hl : loss ≤ 13603*ceilSqrt n)
    (he : entries ≤ 13603*(n*ceilSqrt n)) :
    (∀ r > 10000, 4*(5*n+n/20+loss+2*(r*(Δ+1))) < r*projectedRegister n) ∧
    8*(5*n+n/20+loss+2*entries) < projectedRegister n^2 := by
  let p := projectedRegister n
  let B := sqrtAllowance 13603 n
  have hbig := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  have hn400 : n ≤ 400*p := by dsimp [p, projectedRegister]; omega
  have hp : 0 < p := by
    have hpos := (realSlice_numerics hn).positive
    omega
  have hscale : 10000000000*B ≤ n := realSlice_scale hn
  have hbudget : loss ≤ B := hl.trans (direction_budget n)
  have hentry : entries ≤ n*B := he.trans (entry_budget n)
  have hdeg : Δ+1 ≤ B := hΔ.trans (by dsimp [B, sqrtAllowance]; omega)
  have hregister : 8*(Δ+1)+n/400 ≤ p := by dsimp [p, projectedRegister]; omega
  have hlin : 4*(5*n+n/20+loss) < 10001*(n/400) := by omega
  constructor
  · intro r hr
    have ha := Nat.mul_le_mul_left r hregister
    have hb := Nat.mul_le_mul_right (n/400) (by omega : 10001 ≤ r)
    change _ < r*p
    nlinarith only [ha, hb, hlin]
  · have hpayed : 32000*B < p := by omega
    have hB : 1 ≤ B := by
      have hs := dimension_le_ceilSqrt_sq n
      have hspos : 0 < ceilSqrt n := by
        by_contra! h
        have heq : ceilSqrt n = 0 := by omega
        rw [heq, zero_pow (by decide)] at hs
        omega
      dsimp [B, sqrtAllowance]; omega
    have hN : n ≤ n*B := by simpa using Nat.mul_le_mul_left n hB
    have ha := Nat.mul_le_mul_right B hn400
    have hb := Nat.mul_lt_mul_of_pos_left hpayed hp
    have hquad : 80*(n*B) < p^2 := by nlinarith only [ha,hb]
    change _ < p^2
    omega

section ComplexMarkedProjection

variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]
  {p d n a v r : ℕ} (star : Fin v → Finset (Fin v))
  (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)

local notation "Host" => H × ((Fin a → Fin (n-a) → ℂ) × SparseWitnessCoordinates ℂ star i z)

/-- A graph chart in the small-rank range. Its effective sampled rank may
change across the locus. The strict dimension comparison at every profile
follows from the single absolute tail and the material host inventory. -/
theorem realSlice_smallRank_projection_null {Δ loss : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hstar : ∀ j, (star j).card ≤ Δ+1) (ha : a ≤ n) (ha' : n-2 ≤ a)
    (hΔ : Δ+1 ≤ 846*ceilSqrt n) (hr : 17 ≤ r) (hr' : r ≤ 10000)
    (hl : loss ≤ 13603*ceilSqrt n) (hH : Module.finrank ℝ H ≤ n+n/20+loss)
    (U : Set ((Fin p → ℝ) × Host)) (hU : IsOpen U)
    (raw : (Fin p → ℝ) × Host → Fin d → ℝ) (hraw : ContDiffOn ℝ ∞ raw U)
    (G : Host → (Fin d → ℂ) → F)
    (hsm : ContDiffOn ℝ ∞ (fun q : (Fin p → ℝ) × Host => G q.2 (realCoefficientSlice d (raw q))) U)
    (R : Set ((Fin p → ℝ) × Host))
    (hR : ∀ q ∈ R, q ∈ U ∧ G q.2 (realCoefficientSlice d (raw q)) = 0)
    (hsub : ∀ q ∈ R, Function.Surjective (fderiv ℝ (fun t => raw (t,q.2)) q.1))
    (hhol : ∀ q ∈ R, DifferentiableAt ℂ (G q.2) (realCoefficientSlice d (raw q)))
    (hprofile : ∀ q ∈ R, ∃ c ≤ a, 2*c ≤ r ∧ (a-c)*(r-c) ≤
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (G q.2) (realCoefficientSlice d (raw q))).toLinearMap)) :
    volume (Prod.fst '' R) = 0 := by
  apply complexMarked_realParameter_projection_null U hU raw hraw G hsm R hR hsub hhol
  intro q hq
  obtain ⟨c, hc, hcr, hrank⟩ := hprofile q hq
  exact (realSlice_planeWitness_fee hn star i z hstar ha ha' hΔ hr hr' hc hcr hl hH).trans_le hrank

/-- A common zero chart for a list of stalls. Each singular radical mark
contributes its real dimension. The input on the simultaneous derivative
requires its range to pay the sum of the branch ranks. -/
theorem realSlice_stall_projection_null {m loss : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hl : loss ≤ 13603*ceilSqrt n) (hm : 32*ceilSqrt n ≤ m)
    (singular : Finset (Fin m))
    (hH : Module.finrank ℝ H ≤ 5*n+n/20+loss+singular.card*(2*(ceilSqrt n/4-1)))
    (U : Set ((Fin p → ℝ) × H)) (hU : IsOpen U)
    (raw : (Fin p → ℝ) × H → Fin d → ℝ) (hraw : ContDiffOn ℝ ∞ raw U)
    (G : H → (Fin d → ℂ) → F)
    (hsm : ContDiffOn ℝ ∞ (fun q : (Fin p → ℝ) × H => G q.2 (realCoefficientSlice d (raw q))) U)
    (R : Set ((Fin p → ℝ) × H))
    (hR : ∀ q ∈ R, q ∈ U ∧ G q.2 (realCoefficientSlice d (raw q)) = 0)
    (hsub : ∀ q ∈ R, Function.Surjective (fderiv ℝ (fun t => raw (t,q.2)) q.1))
    (hhol : ∀ q ∈ R, DifferentiableAt ℂ (G q.2) (realCoefficientSlice d (raw q)))
    (rank : (Fin p → ℝ) × H → Fin m → ℕ)
    (hreg : ∀ q ∈ R, ∀ j, j ∉ singular → ceilSqrt n/4 ≤ rank q j)
    (hsing : ∀ q ∈ R, ∀ j ∈ singular, ceilSqrt n+3 ≤ rank q j)
    (hjoint : ∀ q ∈ R, ∑ j, rank q j ≤
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (G q.2) (realCoefficientSlice d (raw q))).toLinearMap)) :
    volume (Prod.fst '' R) = 0 := by
  apply complexMarked_realParameter_projection_null U hU raw hraw G hsm R hR hsub hhol
  intro q hq
  exact (hH.trans_lt (realSlice_markedStall_fee hn hl hm (rank q) singular
    (hreg q hq) (hsing q hq))).trans_le (hjoint q hq)

end ComplexMarkedProjection

/-- Apply the quarter-root rank count to the actual elementary star and to the image of the changed sites. -/
theorem realSlice_retainedDirectionKernel {n v m d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ↪ FundedVertex n O)
    (B : Matrix (Fin m) (Fin d) ℂ) (rows : Fin m → Matrix (Fin v) (Fin v) ℂ)
    (hfaith : Function.Injective (fundedFormalCombination rows))
    (hsupported : ∀ b i j, name j ∉ fundedClosedStar hn (name i) → rows b i j = 0)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (fundedFormalCombination rows c).IsSymm ∧ (fundedFormalCombination rows c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ))
    (active : Finset Site) (target : Site → Fin (verticalSlotCount n))
    (color : Site → Fin (fundedColors n)) (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 4) B.mulVecLin.ker scores ≤ 32 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel B.mulVecLin.ker scores) ≤ extra + 13603 * ceilSqrt n := by
  let S := ceilSqrt n
  have hQ := retainedPlaneOrder_le_ceilSqrt hn
  have hpow : 0 < (2 : ℕ) ^ retainedPlaneExponent n := by positivity
  have hS : 0 < S := by dsimp [S]; omega
  let Δ := 846 * S - 1
  have hclosed : Δ + 1 = 846 * S := by dsimp [Δ]; omega
  have hdegree (i : Fin v) : (fundedCoordinateStar hn name i).card ≤ Δ + 1 := by
    rw [hclosed]; exact fundedCoordinateStar_card hn name i
  have hdrop : (active.image target).card ≤ 35 * S := activeTargetCount_le hn active target color hunq
  have hbounded := Coefficients.realSlice_oneTwoDirectionAbsoluteBound (S := S) (Δ := Δ)
    (Cdegree := 846) (Comitted := 35) B (fundedFormalCombination rows) hfaith
    (fundedCoordinateStar hn name) hdegree
    (fun c hc => ⟨(hformal c hc).1, (hformal c hc).2,
      fundedFormalCombination_supported hn name rows hsupported c⟩)
    scores hinventory hclosed.le hdrop hstalls
  exact hbounded

/-- Row footprints suffice for the real-slice count on the evaluated table. -/
theorem realSlice_retainedDirectionKernel_of_shapes {n v m d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ↪ FundedVertex n O) (shape : Fin m → RetainedRowShape n O hn)
    (B : Matrix (Fin m) (Fin d) ℂ) (rows : Fin m → Matrix (Fin v) (Fin v) ℂ)
    (hfaith : Function.Injective (fundedFormalCombination rows))
    (hentries : ∀ b i j, rows b i j ≠ 0 → name i ∈ (shape b).footprint ∧ name j ∈ (shape b).footprint)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (fundedFormalCombination rows c).IsSymm ∧ (fundedFormalCombination rows c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (color : Site → Fin (fundedColors n))
    (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 4) B.mulVecLin.ker scores ≤ 32 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel B.mulVecLin.ker scores) ≤ extra + 13603 * ceilSqrt n := by
  refine realSlice_retainedDirectionKernel hn name B rows hfaith ?_ hformal scores active target color hunq hinventory hstalls
  intro b i j hout
  by_contra hne
  obtain ⟨hi, hj⟩ := hentries b i j hne
  exact hout ((shape b).footprint_supported _ _ hi hj)

/-- The material readout and its formal synthesis use the very same funded rows. -/
theorem realSlice_fundedMaterialKernel {n m v a d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ↪ FundedVertex n O) (shift : FundedShift n ℂ)
    (slot : Fin m → FundedMeasurement n) (A : Matrix (Fin a) (Fin v) ℂ)
    (Q : Fin d → (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ) →ₗ[ℂ] ℂ)
    (hfaith : Function.Injective (fundedFormalCombination (fun r => (slot r).matrix shift name)))
    (hrank : ∀ c ∈ (fundedMaterialTable name shift slot A Q).transpose.mulVecLin.ker,
      (fundedFormalCombination (fun r => (slot r).matrix shift name) c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (color : Site → Fin (fundedColors n))
    (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 4)
      (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores ≤ 32 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores) ≤
      extra + 13603 * ceilSqrt n := by
  exact realSlice_retainedDirectionKernel_of_shapes hn name (fun r => (slot r).shape hn)
    (fundedMaterialTable name shift slot A Q) (fun r => (slot r).matrix shift name) hfaith
    (fun r i j h => (slot r).matrix_entries hn shift name i j h)
    (fun t ht => ⟨fundedCombination_isSymm name shift slot t, hrank t ht⟩)
    scores active target color hunq hinventory hstalls

/-- A list of distinct funded measurements supplies its own formal faithfulness. -/
theorem realSlice_realizedFundedKernel {n m v a d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ≃ FundedVertex n O) (shift : FundedShift n ℂ)
    (hshift : ∀ f c p q, p ≠ q → shift f c p q ≠ 0) (slot : Fin m ↪ FundedMeasurement n)
    (A : Matrix (Fin a) (Fin v) ℂ) (Q : Fin d → (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ) →ₗ[ℂ] ℂ)
    (hrank : ∀ c ∈ (fundedMaterialTable name shift slot A Q).transpose.mulVecLin.ker,
      (fundedFormalCombination (fun r => (slot r).matrix shift name) c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (color : Site → Fin (fundedColors n))
    (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 4)
      (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores ≤ 32 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores) ≤
      extra + 13603 * ceilSqrt n :=
  realSlice_fundedMaterialKernel hn name.toEmbedding shift slot A Q (fundedCombination_injective hn name shift hshift slot)
    hrank scores active target color hunq hinventory hstalls

/-- The extra 24 square-root losses in the repaired inventory are paid before selecting ordinary rows. -/
theorem realSlice_ordinary_rank_inventory {n count : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hcount : verticalSlotCount n ≤ count + inertiaBatchSlots n + 13603 * (n * ceilSqrt n)) :
    49 * n ^ 2 ≤ 200 * count := by
  have hnum := realSlice_numerics hn
  have hpos := hnum.positive
  have hS : 0 < ceilSqrt n := by
    by_contra! hz
    have hs : ceilSqrt n = 0 := by omega
    have hdim := dimension_le_ceilSqrt_sq n
    rw [hs, zero_pow (by decide)] at hdim
    omega
  have hB : 0 < sqrtAllowance 13603 n := Nat.mul_pos (by decide) hS
  have hquad := quadraticReserve_of_sqrtAllowance hnum.positive hB
    (realSlice_scale hn) (entry_budget n)
  have htri : n * (n + 1) ≤ 2 * criticalDim n + 1 := by
    unfold criticalDim
    omega
  have hsplit := hnum.reference.1
  have hheld : n ^ 2 ≤ 2 * verticalSlotCount n + 3 * n := by
    have hm : 1 ≤ 2 * n := by omega
    have hd : 2 * n - 1 + 1 = 2 * n := by omega
    nlinarith only [htri, hsplit, hd]
  have ht : 2 * (n / 2) ≤ n := by omega
  have ht2 : 4 * (n / 2) ^ 2 ≤ n ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left ht 2]
  have hbatch : inertiaBatchSlots n ≤ (n / 2) * (n / 2 + 1) := by
    unfold inertiaBatchSlots
    omega
  have hbatch4 : 4 * inertiaBatchSlots n ≤ n ^ 2 + 2 * n := by
    nlinarith only [hbatch, ht, ht2]
  have hpaid : n ^ 2 ≤ 4 * count + 4 * (13603 * (n * ceilSqrt n)) + 8 * n := by
    nlinarith only [hheld, hbatch4, hcount]
  nlinarith only [hpaid, hquad, Nat.zero_le n, Nat.zero_le (13603 * (n * ceilSqrt n))]

/-- Use the same deletion cost for the real rank/inertia reserve and the
complex rank reserve on all basic subspaces of dimension at least `n/400`. -/
theorem realSlice_deletedRank_margins {n lost omitted : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hl : lost ≤ 13603*(n*ceilSqrt n)) (ho : omitted ≤ 35*ceilSqrt n) :
    InertiaDimensionMargins n lost omitted ∧ ComplexRankDimensionMargins n lost := by
  have hnum := realSlice_numerics hn
  have hpaid := hl.trans (entry_budget n)
  have homit : omitted ≤ sqrtAllowance 13603 n := by unfold sqrtAllowance; omega
  exact ⟨hnum.inertia lost hpaid omitted homit, hnum.complexRank lost hpaid⟩

/-- The budget on the measured complex kernel also pays the logarithmic pencil terms after the restriction. -/
theorem realSlice_pencilCharges {n J : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hJ : J ≤ 13603*ceilSqrt n) :
    PencilExclusionMargins n J ∧
    (∀ l, n/20 ≤ l+1 → n+n/20+1+64*(J+128*ceilSqrt n+pencilTestDimension n) < 64*l) ∧
    n+n/20+1+2*(J+4*ceilSqrt n+pencilTestDimension n) < 2*n := by
  have hnum := realSlice_numerics hn
  have hfit : J ≤ 64*sqrtAllowance 13603 n := by
    have hb := hJ.trans (direction_budget n)
    omega
  exact ⟨hnum.restrictedDirections J hfit, hnum.restrictedSchur J hfit, hnum.fullSchur J hfit⟩

section Inertia

variable {p n : ℕ} {E H M N D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Countable D]

/-- Project the ordinary bad rows using the repaired inventory in each deletion. The polar form and the material parameters are held fixed across these tests. -/
theorem ae_realSliceOrdinaryPolarRank
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hn : realSliceDimensionThreshold ≤ n)
    (hinv : ∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13603 * (n * ceilSqrt n)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (x : M) (d : D)
      (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)), Q ≠ 0 →
      (∀ i, Q (mvfderiv I (affineGlobalField A f₀ (coords t) (live d i)) x) = 0) →
      inertiaRankCutoff n < Module.finrank ℝ Q.polarBilin.range := by
  let bad (c : A.centers) (d : D) := {t : Fin p → ℝ | ∃ y ∈ (extChartAt I (c : M)).target,
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 7*n/25 ∧
      ∀ i, let α := fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c (t,y) a i
           coordinateStress n P α α = 0}
  have hlarge := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  have hnull (c : A.centers) (d : D) : volume (bad c d) = 0 :=
    affineOrdinaryInertia_projection_null A coords f₀ hf b (live d) c
      (by omega) hdim (realSlice_ordinary_rank_inventory hn (hinv d))
  have havoid := measure_eq_zero_iff_ae_notMem.mp
    (measure_iUnion_null fun c => measure_iUnion_null (hnull c))
  filter_upwards [havoid] with t ht
  intro x d Q hQ hord
  obtain ⟨c, hc, _⟩ := A.covers x
  let e := extChartAt I (c : M)
  obtain ⟨P, hP, hsym, hr, hread⟩ := materialPolarWitness (I := I) (M := M) b (c : M) x hc Q hQ
  rw [← hr]
  apply lt_of_not_ge
  intro hlow
  apply ht
  refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨d, e x, e.map_source hc, P, hP, hsym, hlow, ?_⟩⟩
  intro i
  let g := affineGlobalField A f₀ (coords t) (live d i)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := (hf _).add (finiteJetField_contMDiff A _ _)
  have he := hread g (hs.mdifferentiableAt (by simp))
  dsimp only at he
  rw [show Q (mvfderiv I g x) = 0 from hord i, mul_zero] at he
  exact he

/-- Both signs have index at least `n/8` on the same scalar tuple that supplies the joint and basic spans. -/
theorem ae_realSliceRankInertia {Site : Type*} (hn : realSliceDimensionThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2))))
    (siteColor : Site → Fin (fundedColors n)) (hcolor : ∀ d, Set.InjOn siteColor (↑(active d) : Set Site))
    (hinv : ∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13603*(n*ceilSqrt n))
    (hsize : ∀ d a, a ∈ (active d).image name → a.card ≤ 2) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), MaterialRankInertia I (affineGlobalField A f₀ (coords t))
      joint basic color count live active name := by
  filter_upwards [ae_jointInertiaFirstSpan A coords f₀ hf b hdim joint,
    ae_basicFirstSpan A coords f₀ hf b hdim basic,
    ae_realSliceOrdinaryPolarRank A coords f₀ hf b hdim count live hn hinv] with t hj hb hr
  refine ⟨hj, hb, hr, ?_⟩
  dsimp only
  intro x d Q hQ hord hsingle hpair
  obtain ⟨c, hc, _⟩ := A.covers x
  obtain ⟨D₁, _⟩ := isInvertible_mfderiv_extChartAt hc
  let T := D₁.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I (c : M) x))
  have hV : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = n :=
    (cotangentFrameCoordinates T b).finrank_eq.trans (by simp)
  exact indices_on_fixed_tail_of_material_rows (realSlice_fixed hn) hV Q color _ (active d) name siteColor (hcolor d)
    (hsize d) (hj x) (hr x d Q hQ hord) hsingle hpair

end Inertia

section CommonParameter

variable {E H M N O Lf Rt Jh A₁ B₁ U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
  {n p v : ℕ}
local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt
local notation "Plane" => MaterialRegisteredPlane E M N O Lf Rt Jh A₁ B₁ U n v

/-- Select the three real registers and then one material tuple in the prescribed window. The larger paid inventory, both inertia indices and the actual register readings refer to this same tuple. -/
theorem elect_realSlice_material_score_providers
    {Γ Λ Ω D Site K L : Type*} [Countable Γ] [Countable Λ] [Countable Ω] [Countable D]
    [Fintype K] [Fintype L] {k m d f : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (h₀ : n/20 - 2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card Lf) (h₂ : (n/20)/5 ≤ Fintype.card Rt)
    (window : Set (Cells → ℝ)) (ho : IsOpen window) (hne : window.Nonempty) :
    ∃ w ∈ window, ∀ (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
      (f₀ : N → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) →
      ∀ (b : Module.Basis (Fin n) ℝ E) (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N)
        (color : Fin (2*(n/2)) → Bool) (count : D → ℕ) (live : ∀ j, Fin (count j) ↪ N)
        (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n)),
      (∀ j, Set.InjOn siteColor (↑(active j) : Set Site)) →
      (∀ j, verticalSlotCount n ≤ count j + inertiaBatchSlots n + 13603*(n*ceilSqrt n)) →
      (∀ j a, a ∈ (active j).image name → a.card ≤ 2) →
      ∀ (Q : A.centers → MaterialScoreChart n E K L) (protectedNames : Finset (Fin (verticalSlotCount n)))
        (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (T : Γ → Plane)
        (B : Λ → OrdinaryFirstInventory E M N n) (center : Ω → M)
        (S : Ω → MaterialSupportChart n (f+1) k m E N (Mark n d f m)),
      f+1 = (n-1).choose 2 → d+1+2*m < n →
      (∀ j, MapsTo (S j).foot (S j).host (extChartAt I (center j)).target) →
      ∀ (extra : FiniteJetParameters A N → Prop), (∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), extra (coords u)) →
      ∀ near : Set (FiniteJetParameters A N), IsOpen near → near.Nonempty →
        ∃ u : Fin p → ℝ, coords u ∈ near ∧ extra (coords u) ∧
          (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (affineGlobalField A f₀ (coords u) i)) ∧
          MaterialRankInertia I (affineGlobalField A f₀ (coords u)) joint basic color count live active name ∧
          MaterialIncidenceReadings A coords f₀ w T B center S u ∧
          ∀ c : A.centers, (Q c).measured A coords f₀ w T center S u c protectedNames names →
            (Q c).excludes protectedNames names (extChartAt I (c : M)).target
              (fun y ↦ materialScoreJets A coords f₀ c (u,y)) := by
  obtain ⟨w,hw,planes⟩ := elect_registered_material_planes (I := I) (M := M) (N := N) (p := p)
    (v := v) (Jh := Jh) (realSlice_provider hn) h₀ h₁ h₂ window ho hne
  refine ⟨w,hw,?_⟩
  intro A coords f₀ hf b joint basic color count live active name siteColor hc hinv hnames
    Q protectedNames names T B center S hq hm hfoot extra hx near hopen hnear
  have fixed : fixedDimensionThreshold ≤ n := realSlice_fixed hn
  have large := (fixedDimensionThreshold_covers fixed).1
  have dim : Module.finrank ℝ E = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have inc := ae_material_incidence_readings A coords f₀ hf w T B center S
    (planes A coords f₀ hf T) (by omega) hq hm hfoot
  have ranks := ae_realSliceRankInertia hn A coords f₀ hf b dim joint basic color count live
    active name siteColor hc hinv hnames
  have scores := ae_allMaterialScoreCharts fixed A coords f₀ hf dim Q protectedNames names v
  have hwin : IsOpen (coords ⁻¹' near) := hopen.preimage coords.continuous
  obtain ⟨t, ht⟩ := hnear
  have hmem : (coords ⁻¹' near).Nonempty := ⟨coords.symm t, by simpa using ht⟩
  obtain ⟨u, hu, hextra, hinc, hri, hraw⟩ :=
    ((frequently_ae_mem_iff.mpr (hwin.measure_pos volume hmem).ne').and_eventually
      (hx.and (inc.and (ranks.and scores)))).exists
  refine ⟨u, hu, hextra, fun i => (hf i).add (finiteJetField_contMDiff A _ i), hri, hinc, ?_⟩
  intro c rows
  exact hinc.excludes Q protectedNames names hraw c rows

end CommonParameter

end CriticalEmbedding.Endpoint
