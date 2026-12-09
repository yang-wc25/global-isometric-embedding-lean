import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain
import CriticalEmbedding.Convergence.PhysicalSourcePacket

/-!
# Buy all mixed-weight prices before the physical operation

The three inverse tables are bought at their actual successive grades.
Only the fixed physical atlas and carrier buffers enter the coordinate
change price. The center, common spatial scale, map, phase, amplitude,
number of words and the incoming sources are quantified afterwards.

The common amplitude cap pays every internal feedback contraction. A
single transfer block then pays the real four-weight velocity and the
full quartic error, including the fifth through eighth degree products.
The block retains the current kernel grade while its source observation
table is bought at the larger quartic feedback order.
-/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [T2Space M] [Fintype J] [DecidableEq J]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- Physical carrier buffers, independent of every late native origin
and of the spatial normalization of that same physical chart. -/
structure MixedPriceGeometry (A : BufferedScalarAtlas «ι» n M) where
  window : «ι» → Set M
  closed : ∀ b, IsClosed (window b)
  inside : ∀ b, window b ⊆ (A.chart b).source

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- This expression contains no operation, incoming map or amplitude.
The factors are the same ones used by the actual mixed-weight theorem. -/
def earlyMixedPrice (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth degree : ℕ) (primaryRate : ℝ) : ℝ × ℝ :=
  let T := A.integerPacketTransitionCost P.window P.closed P.inside m
  let f := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  let C := (c.cut:ℝ)*(1+2*primaryRate)^degree*c.seed
  (c.meanMovement+mixedMovementPrice T c.determinant f.2 m depth*C,
    c.meanError+mixedLastPrice T f.1 c.determinant f.2 m depth*C)

theorem earlyMixedPrice_nonneg (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth degree : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ (earlyMixedPrice (κ := κ) (q := q) j β basis A P R c m depth degree p).1 ∧
    0 ≤ (earlyMixedPrice (κ := κ) (q := q) j β basis A P R c m depth degree p).2 := by
  have inverse := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have hC := zero_le_one.trans inverse.1
  have hK := inverse.2.1
  have hT : 0 ≤ A.integerPacketTransitionCost P.window P.closed P.inside m :=
    zero_le_one.trans (A.integerPacketTransitionCost_spec P.window P.closed P.inside m).1
  constructor <;>
    dsimp only [earlyMixedPrice,mixedMovementPrice,mixedLastPrice,packetTransitionPrice,packetTransportPrice] <;>
    positivity

/-- Equality of the actual physical buffers suffices. Proofs of their
closedness and inclusion do not add any late dependence to the price. -/
theorem mixedSite_transition_eq_early (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (L : Site) (atlas : L.atlas = A) (window : L.window = P.window) (m : ℕ) :
    L.transition m = A.integerPacketTransitionCost P.window P.closed P.inside m := by
  unfold MixedPhysicalSite.transition
  simp only [atlas,window]

theorem mixedChainPrices_eq_early (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (L : Site) (atlas : L.atlas = A) (window : L.window = P.window)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth degree : ℕ) (p : ℝ) :
    mixedChainPrices (q := q) j β basis L R c m depth degree p =
      earlyMixedPrice (κ := κ) (q := q) j β basis A P R c m depth degree p := by
  unfold mixedChainPrices earlyMixedPrice
  rw [mixedSite_transition_eq_early A P L atlas window m]

def earlyMixedWeightPrices (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (m depth : ℕ) (R : Fin 3 → MixedInverseRates) (rates : Fin 3 → MixedStageRates)
    (p : ℝ) (i : Fin 3) : ℝ × ℝ :=
  earlyMixedPrice (κ := κ) (q := q) j β basis A P (R i) (rates i)
    (quarticFeedbackBase m depth i) depth (i.val+2) p

def earlyMixedTotals (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (m depth : ℕ) (R : Fin 3 → MixedInverseRates) (rates : Fin 3 → MixedStageRates)
    (p primaryMovement primaryError : ℝ) : ℝ × ℝ :=
  let fees := earlyMixedWeightPrices (κ := κ) (q := q) j β basis A P m depth R rates p
  (max 0 primaryMovement+∑ i, (fees i).1,max 0 primaryError+∑ i, (fees i).2)

/-- Finite sums are taken over the three weight prices, not the active
word set. The latter remains a late geometric output of the operation. -/
theorem earlyMixedTotals_spec (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (m depth : ℕ) (R : Fin 3 → MixedInverseRates) (rates : Fin 3 → MixedStageRates)
    {p : ℝ} (hp : 0 ≤ p) (primaryMovement primaryError : ℝ) :
    let fees := earlyMixedWeightPrices (κ := κ) (q := q) j β basis A P m depth R rates p
    let total := earlyMixedTotals (κ := κ) (q := q) j β basis A P m depth R rates p primaryMovement primaryError
    0 ≤ total.1 ∧ 0 ≤ total.2 ∧ primaryMovement ≤ total.1 ∧ primaryError ≤ total.2 ∧
      ∀ i, (fees i).1 ≤ total.1 ∧ (fees i).2 ≤ total.2 := by
  intro fees total
  have positive (i : Fin 3) : 0 ≤ (fees i).1 ∧ 0 ≤ (fees i).2 :=
    earlyMixedPrice_nonneg j β basis A P (R i) (rates i) _ _ _ hp
  have h1 : 0 ≤ ∑ i, (fees i).1 := Finset.sum_nonneg (fun i _ ↦ (positive i).1)
  have h2 : 0 ≤ ∑ i, (fees i).2 := Finset.sum_nonneg (fun i _ ↦ (positive i).2)
  change 0 ≤ max 0 primaryMovement+∑ i, (fees i).1 ∧
    0 ≤ max 0 primaryError+∑ i, (fees i).2 ∧ _
  refine ⟨add_nonneg (le_max_left _ _) h1,add_nonneg (le_max_left _ _) h2,
    (le_max_right _ _).trans (le_add_of_nonneg_right h1),
    (le_max_right _ _).trans (le_add_of_nonneg_right h2),?_⟩
  intro i
  exact ⟨(Finset.single_le_sum (fun a _ ↦ (positive a).1) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (le_max_left _ _)),
    (Finset.single_le_sum (fun a _ ↦ (positive a).2) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (le_max_left _ _))⟩

/-- The finite return depth and all source-dependent coefficients are
fixed before this cap. Increasing a determinant price to one plus its
value also covers the harmless case of a zero formal price. -/
def earlyMixedStageCap (r m depth : ℕ) (R : MixedInverseRates) (c : MixedStageRates) : ℝ :=
  physicalFeedbackEntryCap r (1+(c.determinant:ℝ))
    (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth).1

theorem earlyMixedStageCap_spec (r m depth : ℕ) (R : MixedInverseRates) (c : MixedStageRates) :
    let cap := earlyMixedStageCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m depth R c
    let inverse := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    0 < cap ∧ cap < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap → physicalFeedbackGain r ≤ c.gap →
      inverse.1*((c.determinant:ℝ)*h^c.gap) ≤ 1 := by
  intro cap inverse
  have coeff := (mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth).1
  have bound := physicalFeedbackEntryCap_spec (r := r) (by positivity : 0 < 1+(c.determinant:ℝ)) coeff
  refine ⟨bound.1,bound.2.1,?_⟩
  intro h hh small gap
  have h1 : h ≤ 1 := small.trans bound.2.1.le
  have powers := Real.rpow_le_rpow_of_exponent_ge hh h1 gap
  have scaled : (c.determinant:ℝ)*h^c.gap ≤ (1+(c.determinant:ℝ))*h^(physicalFeedbackGain r) :=
    mul_le_mul (by linarith) powers (Real.rpow_nonneg hh.le _) (by positivity)
  exact (mul_le_mul_of_nonneg_left scaled (zero_le_one.trans coeff)).trans (bound.2.2 h hh small).1

def earlyMixedAmplitudeCap (r m depth : ℕ) (R : Fin 3 → MixedInverseRates)
    (rates : Fin 3 → MixedStageRates) : ℝ :=
  let cap := fun i : Fin 3 ↦ earlyMixedStageCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    r (quarticFeedbackBase m depth i) depth (R i) (rates i)
  min (cap 0) (min (cap 1) (cap 2))

theorem earlyMixedAmplitudeCap_spec (r m depth : ℕ) (R : Fin 3 → MixedInverseRates)
    (rates : Fin 3 → MixedStageRates) :
    let cap := earlyMixedAmplitudeCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m depth R rates
    0 < cap ∧ cap < 1 ∧ ∀ i : Fin 3, ∀ h : ℝ, 0 < h → h ≤ cap →
      physicalFeedbackGain r ≤ (rates i).gap →
      (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i)
        (quarticFeedbackBase m depth i) depth).1*((rates i).determinant*h^(rates i).gap) ≤ 1 := by
  intro cap
  let each := fun i : Fin 3 ↦ earlyMixedStageCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    r (quarticFeedbackBase m depth i) depth (R i) (rates i)
  have paid (i : Fin 3) := earlyMixedStageCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r (quarticFeedbackBase m depth i) depth (R i) (rates i)
  have below (i : Fin 3) : cap ≤ each i := by
    change min (each 0) (min (each 1) (each 2)) ≤ each i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨lt_min (paid 0).1 (lt_min (paid 1).1 (paid 2).1),
    (below 0).trans_lt (paid 0).2.1,?_⟩
  intro i h hh small gap
  exact (paid i).2.2 h hh (small.trans (below i)) gap

/-- A finite list of additional early restrictions keeps one positive
amplitude cap and all of the already purchased feedback contractions. -/
theorem earlyMixedAmplitudeCap_with_initial (r m depth : ℕ) (R : Fin 3 → MixedInverseRates)
    (rates : Fin 3 → MixedStageRates) {initial : ℝ} (positive : 0 < initial) :
    ∃ cap : ℝ, 0 < cap ∧ cap ≤ initial ∧ cap < 1 ∧ ∀ i : Fin 3, ∀ h : ℝ,
      0 < h → h ≤ cap → physicalFeedbackGain r ≤ (rates i).gap →
      (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i)
        (quarticFeedbackBase m depth i) depth).1*((rates i).determinant*h^(rates i).gap) ≤ 1 := by
  let paid := earlyMixedAmplitudeCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m depth R rates
  let a := earlyMixedAmplitudeCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m depth R rates
  exact ⟨min initial a,lt_min positive paid.1,min_le_left _ _,(min_le_right _ _).trans_lt paid.2.1,
    fun i h hh bound gap ↦ paid.2.2 i h hh (bound.trans (min_le_right _ _)) gap⟩

/-- Buy the complete block before its late physical site exists. Its
source order is the quartic cascade order, not the one-word order. -/
theorem exists_early_mixedBlock (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (r depth : ℕ) (R : Fin 3 → MixedInverseRates) (rates : Fin 3 → MixedStageRates)
    {p : ℝ} (hp : 0 ≤ p) (primaryMovement primaryError : ℝ) :
    let m := Checks.outputGrade (blockExponent (r+1))
    ∃ K E cap : ℝ, 0 ≤ K ∧ 0 ≤ E ∧ primaryMovement ≤ K ∧ primaryError ≤ E ∧ 0 < cap ∧ cap < 1 ∧
    ∃ block : TransferBlock,
      block.grade = Checks.outputGrade (blockExponent r) ∧ block.ε = blockExponent r/2048 ∧
      4*K ≤ block.velocityPrice ∧ 4*E+2^m*(10*K^2) ≤ block.comparisonPrice ∧
      CorrectionSourceObservation A block (quarticFeedbackOrder m depth) ∧
      ∀ L : Site, L.atlas = A → L.window = P.window →
        (∀ i : Fin 3, let fee := mixedChainPrices (q := q) j β basis L (R i) (rates i)
          (quarticFeedbackBase m depth i) depth (i.val+2) p
          fee.1 ≤ K ∧ fee.2 ≤ E) ∧
        (L.amplitude ≤ cap → ∀ i : Fin 3, physicalFeedbackGain r ≤ (rates i).gap →
          (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i)
            (quarticFeedbackBase m depth i) depth).1*((rates i).determinant*L.amplitude^(rates i).gap) ≤ 1) := by
  intro m
  let total := earlyMixedTotals (κ := κ) (q := q) j β basis A P m depth R rates p primaryMovement primaryError
  have totalSpec := earlyMixedTotals_spec (κ := κ) (q := q) j β basis A P m depth R rates hp primaryMovement primaryError
  have movementNonneg : 0 ≤ total.1 := totalSpec.1
  have errorNonneg : 0 ≤ total.2 := totalSpec.2.1
  let cap := earlyMixedAmplitudeCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m depth R rates
  have capSpec := earlyMixedAmplitudeCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m depth R rates
  let velocity : ℝ≥0 := ⟨4*total.1,by positivity⟩
  let error : ℝ≥0 := ⟨4*total.2+2^m*(10*total.1^2),by positivity⟩
  obtain ⟨block,grade,exponent,comparison,movement,observation⟩ := exists_correctionOrder_block A r
    (quarticFeedbackOrder m depth) error velocity
  refine ⟨total.1,total.2,cap,totalSpec.1,totalSpec.2.1,totalSpec.2.2.1,totalSpec.2.2.2.1,
    capSpec.1,capSpec.2.1,block,grade,exponent,?_,?_,observation,?_⟩
  · simpa only [movement] using (le_refl (4*total.1))
  · simpa only [comparison] using (le_refl (4*total.2+2^m*(10*total.1^2)))
  intro L atlas window
  constructor
  · intro i
    rw [mixedChainPrices_eq_early j β basis A P L atlas window]
    exact totalSpec.2.2.2.2 i
  · intro small i gap
    exact capSpec.2.2 i L.amplitude L.positive small gap

/-- Both the native and physical pair use the very same smoothing
output. This site is determined by an attained finite state. -/
def physicalMixedSite (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (block : TransferBlock) (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1)
    (r : ℕ) (fine : ℝ) (hFine : 0 ≤ fine) (smallFine : 2*fine ≤ blockExponent r/4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ) : Site := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let σ := (s:ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair block.grade (p.width*p.amplitude^block.ε)
    atlas.part atlas.chart atlas.cutoff p.position «D»
  have actualSmooth : ContMDiff IM IY ∞ (installedPosition Fstar p.position σ) :=
    smooth.add (contMDiff_const_rescale _ p.smooth σ)
  have tensor := incoming_tensor_total_contMDiff g (installedPosition Fstar p.position σ)
    actualSmooth p.positive.ne' «D» (originalTransferDemand_spec g _ σ p.amplitude p.positive)
  have paired := smoothedCorrectionPair_spec block.grade (p.width*p.amplitude^block.ε)
    atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff (fun a ↦ (atlas.regular a).1)
    (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2) p.position p.smooth «D» tensor
  exact {
    atlas := A
    window := P.window
    closed := P.closed
    inside := P.inside
    center := c
    scale := s
    smallScale := hs
    reference := installedPosition Fstar pair.1 σ
    smooth := smooth.add (contMDiff_const_rescale _ paired.2.2.1 σ)
    demand := pair.2
    slope := μ
    amplitude := p.amplitude
    exponent := blockExponent r+2*fine
    slope_ne := positive.ne'
    slope_le := by rw [abs_of_pos positive]; exact unit
    positive := p.positive
    small := p.small.le
    exponent_nonneg := by linarith only [blockExponent_pos r,hFine]
    exponent_small := by linarith only [blockExponent_le r,smallFine]
    phase := phase
    wavelength := wavelength }

/-- Any actual family bought at this site solves the original finite
packet problem, without changing the map, demand or physical multiplier. -/
theorem physicalQuarticPacketSolve_of_mixedSite (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1)
    (r : ℕ) (fine : ℝ) (hFine : 0 ≤ fine) (smallFine : 2*fine ≤ blockExponent r/4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ) :
    let L := physicalMixedSite A P c s hs (blocks r) g Fstar smooth μ positive unit r fine hFine smallFine p phase wavelength
    (∃ Q : QuarticPacketFamily n M, ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticPacketPrices Q L.demand L.reference (L.chart b) z (blocks r) (blocks (r+1)).grade
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ)) →
    PhysicalQuarticPacketSolve A c s hs blocks g Fstar ((s:ℝ)*μ) r fine p := by
  intro L packets
  exact packets

/-- The correction consumed by the global continuation is the finite
displacement of the family just supplied at this actual source site. -/
theorem physicalCorrection_of_mixedSite (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1)
    (r : ℕ) (fine : ℝ) (hFine : 0 ≤ fine) (smallFine : 2*fine ≤ blockExponent r/4096)
    (order : (blocks r).grade ≤ (blocks (r+1)).grade)
    (p : PhysicalIterationState (n := n) (M := M))
    (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ) :
    let L := physicalMixedSite A P c s hs (blocks r) g Fstar smooth μ positive unit r fine hFine smallFine p phase wavelength
    (∃ Q : QuarticPacketFamily n M, ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticPacketPrices Q L.demand L.reference (L.chart b) z (blocks r) (blocks (r+1)).grade
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ)) →
    ∃ U : M → Y, ContMDiff IM IY ∞ U ∧
      (∀ x, ‖U x‖ ≤ (blocks r).velocityPrice*p.amplitude^(2/5:ℝ)) ∧
      ∀ b z, z ∈ A.observationSet c s b →
        ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) (blocks r) (blocks (r+1)).grade
          g Fstar p.position U ((s:ℝ)*μ) p.amplitude p.width
          (p.amplitude^(blockExponent r+2*fine)) (A.nativeCharts c s b) z := by
  intro L packets
  exact physicalCorrection_of_quarticPackets A c s hs blocks g Fstar ((s:ℝ)*μ) smooth
    (mul_pos s.property positive).ne' r fine smallFine order p
    (physicalQuarticPacketSolve_of_mixedSite A P c s hs blocks g Fstar smooth μ positive unit
      r fine hFine smallFine p phase wavelength packets)

#print axioms exists_early_mixedBlock
#print axioms earlyMixedAmplitudeCap_spec
#print axioms physicalQuarticPacketSolve_of_mixedSite
#print axioms physicalCorrection_of_mixedSite

end CriticalEmbedding.Convergence
end
