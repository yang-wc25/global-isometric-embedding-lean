import CriticalEmbedding.Convergence.PhysicalQuarticContinuation

/-! Successive construction of the four coefficient fields of one finite
physical correction. Each weight is solved against a forcing determined
by the already realized lower positions. -/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- The actual positions produced by one weight solve. The real fields are
summed after the finite set of modes and its global mean have been chosen. -/
structure QuarticWeight (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  count : ℕ
  mean : M → E (criticalDim n)
  realField : Fin count → M → E (criticalDim n)
  imagField : Fin count → M → E (criticalDim n)
  meanSmooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ mean
  realSmooth : ∀ j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (realField j)
  wavelength : Fin count → ℝ

def QuarticWeight.field (W : QuarticWeight n M) : M → Y := W.mean + ∑ j, W.realField j

def QuarticPacketFamily.ofWeights (weights : Fin 4 → QuarticWeight n M) : QuarticPacketFamily n M where
  count := fun i ↦ (weights i).count
  mean := fun i ↦ (weights i).mean
  realField := fun i ↦ (weights i).realField
  imagField := fun i ↦ (weights i).imagField
  meanSmooth := fun i ↦ (weights i).meanSmooth
  realSmooth := fun i ↦ (weights i).realSmooth
  wavelength := fun i ↦ (weights i).wavelength

private theorem prefix_forcing_values {V R : Type*} (f h : Fin 4 → V)
    (base : R) (second : V → R) (third : V → V → R) (fourth : V → V → V → R)
    (i : Fin 4) (same : ∀ j : Fin 4, j.val < i.val → f j = h j) :
    ![base,second (f 0),third (f 0) (f 1),fourth (f 0) (f 1) (f 2)] i =
    ![base,second (h 0),third (h 0) (h 1),fourth (h 0) (h 1) (h 2)] i := by
  fin_cases i
  · rfl
  · exact congrArg second (same 0 (by decide))
  · exact congrArg₂ third (same 0 (by decide)) (same 1 (by decide))
  · change fourth (f 0) (f 1) (f 2) = fourth (h 0) (h 1) (h 2)
    rw [same 0 (by decide),same 1 (by decide),same 2 (by decide)]

/-- The corrector at the current weight does not occur in its right-hand
side. Agreement of the already installed prefix suffices even when every
future field and its mode count are different. -/
theorem QuarticPacketFamily.forcing_eq_of_prefix (Q P : QuarticPacketFamily n M)
    (T : SymTensor) (i : Fin 4) (earlierFields : ∀ j : Fin 4, j.val < i.val → Q.field j = P.field j) :
    Q.forcing T i = P.forcing T i :=
  prefix_forcing_values Q.field P.field (0 : Tensor)
    (fun A => T.val - inducedMetric (I := IM) A)
    (fun A B => -metricCrossTerm (I := IM) A B)
    (fun A B C => -(metricCrossTerm (I := IM) A C + inducedMetric (I := IM) B))
    i earlierFields

/-- A single-weight solver records the raw carrier identity and the
measured forcing-minus-mean-minus-principal error in the supplied tensor
slots. Its input forcing is fixed before this weight is selected. -/
structure QuarticWeightSlot (W : QuarticWeight n M) (H : Tensor)
    (F : M → Y) (σ δ : ℝ) (e : OpenPartialHomeomorph M X) (a d z : X) (k : ℕ) (price : ℝ) where
  window : Set X
  isOpen : IsOpen window
  mem : z ∈ window
  carrier : Fin (W.count) → X → ℂ
  principal : Fin (W.count) → X → ℂ
  transport : Fin (W.count) → X → ℂ
  nonzero : ∀ j, ∀ y ∈ window, carrier j y ≠ 0
  demodulated : ∀ y ∈ window, ∀ j,
    let γ := fun (P : M → Y) (t : ℝ) ↦ quarticPacketComponent e a d
      (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y
    (carrier j y)⁻¹ * (Complex.ofReal (deriv (γ (W.realField j) : ℝ → ℝ) (0 : ℝ)) +
      Complex.I * Complex.ofReal (deriv (γ (W.imagField j) : ℝ → ℝ) (0 : ℝ))) =
      (σ : ℂ) * (principal j y + (W.wavelength j : ℂ) * transport j y)
  meanFee : ℝ
  transportFee : Fin (W.count) → ℝ
  meanRegular : ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I := IM) σ F W.mean) y -
      ∑ j, (carrier j y * principal j y).re) window z
  transportRegular : ∀ j, ContDiffWithinAt ℝ k
    (fun y ↦ W.wavelength j * (carrier j y * transport j y).re) window z
  meanBound : δ^k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I := IM) σ F W.mean) y -
      ∑ j, (carrier j y * principal j y).re) window z‖ ≤ meanFee
  transportBound : ∀ j, δ^k * ‖iteratedFDerivWithin ℝ k
    (fun y ↦ W.wavelength j * (carrier j y * transport j y).re) window z‖ ≤ transportFee j
  total : meanFee + ∑ j, transportFee j ≤ price * (‖a‖ * ‖d‖)

/-- Install the numerical certificate of the elected weight without
changing a mode, a coordinate direction or its finite carrier sum. -/
def QuarticWeightSlot.install (weights : Fin 4 → QuarticWeight n M) (T : SymTensor)
    (F : M → Y) (σ δ : ℝ) (e : OpenPartialHomeomorph M X) (i : Fin 4)
    (a d z : X) (k : ℕ) (P : ℝ)
    (q : QuarticWeightSlot (weights i) ((QuarticPacketFamily.ofWeights weights).forcing T i)
      F σ δ e a d z k P) :
    QuarticPacketSlot (QuarticPacketFamily.ofWeights weights) T F σ δ e i a d z k P :=
  ⟨q.window, q.isOpen, q.mem, q.carrier, q.principal, q.transport, q.nonzero,
    q.demodulated, q.meanFee, q.transportFee, q.meanRegular, q.transportRegular,
    q.meanBound, q.transportBound, q.total⟩

/-- Input from one weight of the guarded finite mean and nonzero-mode
solver. All amplitudes here are the returned fields' own values and jets. -/
structure QuarticWeightPrices (i : Fin 4) (H : Tensor) (W : QuarticWeight n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (t σ h v K L : ℝ) where
  meanPrice : ℝ
  packetPrice : Fin W.count → ℝ
  errorPrice : ℕ → ℝ
  mean : NativePacketBound e z (m+2) v W.mean meanPrice
  packet : ∀ j, NativePacketBound e z (m+2) v (W.realField j) (packetPrice j)
  degree : |t| ^ (i.val + 1) * (meanPrice + ∑ j, packetPrice j) ≤
    K * (h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i.val : ℝ) / 2))
  error : ∀ k ≤ m, |t|^(i.val+1) * errorPrice k ≤ L * h ^ (2 + 1 / 8 : ℝ)
  slot : ∀ k ≤ m, ∀ a d, Nonempty (QuarticWeightSlot W H F σ v e a d z k (errorPrice k))

def quarticPacketPrices_of_weightPrices (weights : Fin 4 → QuarticWeight n M) (T : SymTensor)
    (F : M → Y) (e : OpenPartialHomeomorph M X) (z : X) (b : TransferBlock) (m : ℕ)
    (t σ h v K L : ℝ) (hK : 0 ≤ K) (velocity : 4*K ≤ b.velocityPrice)
    (comparison : 4*L + 2^m*(10*K^2) ≤ b.comparisonPrice)
    (q : ∀ i, QuarticWeightPrices i ((QuarticPacketFamily.ofWeights weights).forcing T i)
      (weights i) F e z m t σ h v K L) :
    QuarticPacketPrices (QuarticPacketFamily.ofWeights weights) T F e z b m t σ h v where
  K := K
  L := L
  nonnegative := hK
  meanPrice := fun i ↦ (q i).meanPrice
  packetPrice := fun i ↦ (q i).packetPrice
  errorPrice := fun k i ↦ (q i).errorPrice k
  velocityPrice := velocity
  comparisonPrice := comparison
  mean := fun i ↦ (q i).mean
  packet := fun i ↦ (q i).packet
  degree := fun i ↦ (q i).degree
  error := fun k hk i ↦ (q i).error k hk
  slot := fun k hk i a d ↦ ((q i).slot k hk a d).map
    (QuarticWeightSlot.install weights T F σ v e i a d z k ((q i).errorPrice k))

def quarticSecondForcing (T : SymTensor) (A : QuarticWeight n M) : Tensor :=
  T.val - inducedMetric (I := IM) A.field

def quarticThirdForcing (A B : QuarticWeight n M) : Tensor :=
  -metricCrossTerm (I := IM) A.field B.field

def quarticFourthForcing (A B C : QuarticWeight n M) : Tensor :=
  -(metricCrossTerm (I := IM) A.field C.field + inducedMetric (I := IM) B.field)

/-- Output relations of the successive single-weight algorithms. For
example, the first can retain the prescribed primary sampling law. These
relations mention only the fields actually chosen at or before their stage. -/
structure QuarticWeightSelections (W : Type*) where
  primary : Set W
  second : W → Set W
  third : W → W → Set W

/-- A later weight receives both the actual earlier fields and the facts
that the preceding algorithms emitted those fields. The solve is required
only along those prefixes. -/
structure SuccessiveQuarticWeightSolvers (T : SymTensor)
    (selected : QuarticWeightSelections (QuarticWeight n M))
    (Good : Fin 4 → Tensor → QuarticWeight n M → Prop) : Prop where
  first : ∃ A ∈ selected.primary, Good 0 0 A
  second : ∀ A ∈ selected.primary, Good 0 0 A →
    ∃ B ∈ selected.second A, Good 1 (quarticSecondForcing T A) B
  third : ∀ A ∈ selected.primary, ∀ B ∈ selected.second A,
    Good 0 0 A → Good 1 (quarticSecondForcing T A) B →
    ∃ C ∈ selected.third A B, Good 2 (quarticThirdForcing A B) C
  fourth : ∀ A ∈ selected.primary, ∀ B ∈ selected.second A, ∀ C ∈ selected.third A B,
    Good 0 0 A → Good 1 (quarticSecondForcing T A) B →
    Good 2 (quarticThirdForcing A B) C → ∃ «D», Good 3 (quarticFourthForcing A B C) «D»

/-- The successive choices satisfy the equations for their single
assembled family at all four weights, including both quadratic terms of
the last equation. -/
theorem SuccessiveQuarticWeightSolvers.exists_weights {T : SymTensor}
    {selected : QuarticWeightSelections (QuarticWeight n M)}
    {Good : Fin 4 → Tensor → QuarticWeight n M → Prop} (solvers : SuccessiveQuarticWeightSolvers T selected Good) :
    ∃ W : Fin 4 → QuarticWeight n M, ∀ i, Good i ((QuarticPacketFamily.ofWeights W).forcing T i) (W i) := by
  obtain ⟨A, a, hA⟩ := solvers.first
  obtain ⟨B, b, hB⟩ := solvers.second A a hA
  obtain ⟨C, c, hC⟩ := solvers.third A a B b hA hB
  obtain ⟨«D», hD⟩ := solvers.fourth A a B b C c hA hB hC
  refine ⟨![A,B,C,«D»], ?_⟩
  intro i
  fin_cases i
  · exact hA
  · exact hB
  · exact hC
  · exact hD

variable [Fintype «ι»]
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The finite correction source at an actual physical state, in the
order a primary and three correction solvers can supply it. The common
price allocations may vary on a native chart but precede all four solves. -/
def PhysicalSuccessiveQuarticSolves
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State)
    (selected : QuarticWeightSelections (QuarticWeight n M)) : Prop :=
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let d : SymTensor := originalTransferDemand (n := n) (M := M) g
    (installedPosition (n := n) (M := M) Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.cutoff p.position d
  let m := (b (r+1)).grade
  ∃ K L : «ι» → X → ℝ,
    (∀ a, ∀ z ∈ A.observationSet c s a, 0 ≤ K a z ∧ 4*K a z ≤ (b r).velocityPrice ∧
      4*L a z + 2^m*(10*(K a z)^2) ≤ (b r).comparisonPrice) ∧
    SuccessiveQuarticWeightSolvers pair.2 selected (fun i H W ↦
      ∀ a, ∀ z ∈ A.observationSet c s a, Nonempty (QuarticWeightPrices i H W
        (installedPosition Fstar pair.1 σ) (atlas.chart a) z m (Real.sqrt p.amplitude)
        σ p.amplitude v (K a z) (L a z)))

theorem physicalQuarticPacketSolve_of_successiveWeights
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State)
    {selected : QuarticWeightSelections (QuarticWeight n M)}
    (supply : PhysicalSuccessiveQuarticSolves A c s hs b g Fstar σ r β p selected) :
    PhysicalQuarticPacketSolve A c s hs b g Fstar σ r β p := by
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let d : SymTensor := originalTransferDemand (n := n) (M := M) g
    (installedPosition (n := n) (M := M) Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.cutoff p.position d
  obtain ⟨K, L, cap, solvers⟩ := supply
  obtain ⟨W, solved⟩ := solvers.exists_weights
  refine ⟨QuarticPacketFamily.ofWeights W, ?_⟩
  intro a z hz
  obtain ⟨nonneg, velocity, comparison⟩ := cap a z hz
  exact ⟨quarticPacketPrices_of_weightPrices W pair.2 (installedPosition Fstar pair.1 σ)
    (atlas.chart a) z (b r) (b (r+1)).grade (Real.sqrt p.amplitude) σ p.amplitude v
    (K a z) (L a z) nonneg velocity comparison (fun i ↦ (solved i a z hz).some)⟩

#print axioms QuarticPacketFamily.forcing_eq_of_prefix
#print axioms SuccessiveQuarticWeightSolvers.exists_weights
#print axioms physicalQuarticPacketSolve_of_successiveWeights

/-- The degree and error allowances of one chosen field are monotone in
the two numerical coefficients. All returned fields and raw fees stay
fixed. The inequalities are applied only at positive real widths. -/
def QuarticWeightPrices.enlarge {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v K L K' L' : ℝ}
    (q : QuarticWeightPrices i H W F e z m t σ h v K L)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hK : K ≤ K') (hL : L ≤ L') :
    QuarticWeightPrices i H W F e z m t σ h v K' L' where
  meanPrice := q.meanPrice
  packetPrice := q.packetPrice
  errorPrice := q.errorPrice
  mean := q.mean
  packet := q.packet
  degree := q.degree.trans (mul_le_mul_of_nonneg_right hK
    (mul_nonneg (Real.rpow_nonneg hh _) (Real.rpow_nonneg hv _)))
  error := fun k hk ↦ (q.error k hk).trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hh _))
  slot := q.slot

def quarticBlockVelocityPrice (K : Fin 4 → ℝ≥0) : ℝ≥0 := 4 * ∑ i, K i

def quarticBlockComparisonPrice (m : ℕ) (K L : Fin 4 → ℝ≥0) : ℝ≥0 :=
  4 * (∑ i, L i) + 2^m * (10 * (∑ i, K i)^2)

/-- The separate fees depend only on the weight and the elected block.
They can be supplied before the centers, common physical scale, initial
map or the actual amplitudes are chosen. -/
def PhysicalIndividualQuarticSolves
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State)
    (K L : Fin 4 → ℝ≥0) (selected : QuarticWeightSelections (QuarticWeight n M)) : Prop :=
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let d : SymTensor := originalTransferDemand (n := n) (M := M) g
    (installedPosition (n := n) (M := M) Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.cutoff p.position d
  SuccessiveQuarticWeightSolvers pair.2 selected (fun i H W ↦
    ∀ a, ∀ z ∈ A.observationSet c s a, Nonempty (QuarticWeightPrices i H W
      (installedPosition Fstar pair.1 σ) (atlas.chart a) z (b (r+1)).grade (Real.sqrt p.amplitude)
      σ p.amplitude v (K i) (L i)))

theorem physicalQuarticPacketSolve_of_individualWeights
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State)
    (K L : Fin 4 → ℝ≥0) (hv : quarticBlockVelocityPrice K ≤ (b r).velocityPrice)
    (hc : quarticBlockComparisonPrice (b (r+1)).grade K L ≤ (b r).comparisonPrice)
    {selected : QuarticWeightSelections (QuarticWeight n M)}
    (supply : PhysicalIndividualQuarticSolves A c s hs b g Fstar σ r β p K L selected) :
    PhysicalQuarticPacketSolve A c s hs b g Fstar σ r β p := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let d : SymTensor := originalTransferDemand (n := n) (M := M) g
    (installedPosition (n := n) (M := M) Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.cutoff p.position d
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  have sub (P : Fin 4 → ℝ≥0) (i : Fin 4) : P i ≤ ∑ j, P j :=
    Finset.single_le_sum (f := P) (fun j _ ↦ (P j).property) (Finset.mem_univ i)
  have hsK (i : Fin 4) : (K i : ℝ) ≤ ((∑ j, K j : ℝ≥0) : ℝ) := by exact_mod_cast sub K i
  have hsL (i : Fin 4) : (L i : ℝ) ≤ ((∑ j, L j : ℝ≥0) : ℝ) := by exact_mod_cast sub L i
  have vel : 4 * ((∑ i, K i : ℝ≥0) : ℝ) ≤ (b r).velocityPrice := by
    unfold quarticBlockVelocityPrice at hv
    exact_mod_cast hv
  have cmp : 4 * ((∑ i, L i : ℝ≥0) : ℝ) + 2^(b (r+1)).grade * (10 * ((∑ i, K i : ℝ≥0) : ℝ)^2) ≤
      (b r).comparisonPrice := by
    unfold quarticBlockComparisonPrice at hc
    exact_mod_cast hc
  obtain ⟨W, solved⟩ := SuccessiveQuarticWeightSolvers.exists_weights supply
  refine ⟨QuarticPacketFamily.ofWeights W, ?_⟩
  intro a z hz
  exact ⟨quarticPacketPrices_of_weightPrices W pair.2 (installedPosition Fstar pair.1 σ)
    (atlas.chart a) z (b r) (b (r+1)).grade (Real.sqrt p.amplitude) σ p.amplitude v
    (∑ i, K i : ℝ≥0) (∑ i, L i : ℝ≥0) (∑ i, K i : ℝ≥0).property vel cmp
    (fun i ↦ (solved i a z hz).some.enlarge p.positive.le (Real.rpow_nonneg p.positive.le _) (hsK i) (hsL i))⟩

/-- Elect the physical block family from the four separate per-block fees.
The geometry, including the next-grade observation tables, and the
single-weight solver use the resulting same block prices. -/
theorem exists_physicalBlockFamily_of_weightPrices (A : BufferedScalarAtlas «ι» n M) (K L : ℕ → Fin 4 → ℝ≥0) :
    ∃ b' : ℕ → TransferBlock,
      (∀ r, (b' r).grade = Checks.outputGrade (blockExponent r) ∧
        (b' r).ε = blockExponent r / 2048 ∧
        (b' r).comparisonPrice = quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (L r) ∧ (b' r).velocityPrice = quarticBlockVelocityPrice (K r)) ∧
      ∀ (c' : «ι» → X) (s' : {v : ℝ // 0 < v}) (hs' : (s' : ℝ) ≤ 1),
        (∀ r a z, z ∈ A.observationSet c' s' a →
          ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c' s' hs') (b' r)
            (b' (r + 1)).grade (A.nativeCharts c' s' a) z) ∧
        ∀ (g' : MetricData) (F' : M → Y) (σ' : ℝ) (r : ℕ) (β' : ℝ) (p' : State)
          (selected : QuarticWeightSelections (QuarticWeight n M)),
          PhysicalIndividualQuarticSolves A c' s' hs' b' g' F' σ' r β' p' (K r) (L r) selected →
          PhysicalQuarticPacketSolve A c' s' hs' b' g' F' σ' r β' p' := by
  obtain ⟨b', shape, observations⟩ := exists_physicalBlockFamily A
    (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1))) (K r) (L r))
    (fun r ↦ quarticBlockVelocityPrice (K r))
  refine ⟨b', shape, ?_⟩
  intro c' s' hs'
  refine ⟨observations c' s' hs', ?_⟩
  intro g' F' σ' r β' p' selected source
  refine physicalQuarticPacketSolve_of_individualWeights A c' s' hs' b' g' F' σ' r β' p' (K r) (L r)
    (le_of_eq (shape r).2.2.2.symm) ?_ source
  simpa only [(shape (r+1)).1, (shape r).2.2.1] using
    (le_refl (quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1))) (K r) (L r)))

#print axioms physicalQuarticPacketSolve_of_individualWeights
#print axioms exists_physicalBlockFamily_of_weightPrices

end CriticalEmbedding.Convergence
end
