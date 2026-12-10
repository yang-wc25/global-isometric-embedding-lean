import CriticalEmbedding.Endpoint.FinitePhaseMean
import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import CriticalEmbedding.Convergence.PhysicalMixedWeightAssembly

/-!
# Selected phase rows and the neutral principal

A nonzero folded row of the selected Fourier forcing determines the
admissible phase degree of an actual returned mode. The original placed
integer mode supplies both global components and its imaginary smoothness.
For primary samples the old labels are the actual, independently chosen
slots of the sample. Their neutral Gram is the sampled Hermitian tensor.
-/

noncomputable section

open Set Filter Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology ComplexConjugate Classical

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation

variable {O J : Type*} [Fintype O] [Fintype J]
local notation "Row" => (O ⊕ J) →₀ ℤ
local notation "Table" => (Row →₀ ℝ) × (Row →₀ ℝ)

/-- Outside the weighted old/fine box, both real coefficients vanish.
The predicate is applied to the existing signed production table before
combining equal labels modulo sign. -/
def PhaseTableOn (p : ℕ) (f : Table) : Prop :=
  ∀ k, ¬ PhaseDegree (phaseExponentEquiv k) p → f.1 k = 0 ∧ f.2 k = 0

namespace PhaseTableOn

theorem add {p : ℕ} {f g : Table} (hf : PhaseTableOn p f) (hg : PhaseTableOn p g) :
    PhaseTableOn p (f+g) := by
  intro k outside
  obtain ⟨a,b⟩ := hf k outside
  obtain ⟨c,d⟩ := hg k outside
  simp [a,b,c,d]

theorem neg {p : ℕ} {f : Table} (h : PhaseTableOn p f) : PhaseTableOn p (-f) := by
  intro k outside
  obtain ⟨a,b⟩ := h k outside
  simp [a,b]

/-- The folded nonzero test is exactly the one used by the finite
orientation selection, including the coefficient at the opposite label. -/
theorem of_folded {p : ℕ} {f : Table} (h : PhaseTableOn p f) {k : Row}
    (active : f.1 k+f.1 (-k) ≠ 0 ∨ f.2 k-f.2 (-k) ≠ 0) : PhaseDegree (phaseExponentEquiv k) p := by
  by_contra no
  have rev : ¬ PhaseDegree (phaseExponentEquiv (-k)) p := fun yes ↦ no (by simpa using yes.neg)
  obtain ⟨a,b⟩ := h k no
  obtain ⟨c,d⟩ := h (-k) rev
  simp [a,b,c,d] at active

/-- A member of B's oriented patch support has an actual observed
nonzero folded coefficient. Neither an ancestral tree nor a separate
weighted label bound is requested of that member. -/
theorem selected {Z : Type*} {domain : Set Z} {f : Z → Table} {s : Finset (O ⊕ J)} {p budget : ℕ}
    (h : ∀ z ∈ domain, PhaseTableOn p (f z)) {k : Row} (mem : k ∈ integerPatchActive s budget domain f) :
    k ≠ 0 ∧ PhaseDegree (phaseExponentEquiv k) p := by
  obtain ⟨_,nz,z,hz,read⟩ := Finset.mem_filter.mp (orientIntegerRows_subset _ mem)
  exact ⟨nz, (h z hz).of_folded read⟩

end PhaseTableOn

section Source

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

variable {A B C : QuarticWeight n M} {T : WeightCarrierTable A} {U : WeightCarrierTable B} {V : WeightCarrierTable C}

/-- Only the two genuine supports of an ordered Gram interact. An
absent block of the disjoint-union table contributes the zero pair of
coefficients, even if its nominal label has a larger degree. -/
theorem physicalGram_phaseTable {a b : ℕ} (P : PhysicalPhaseLabels O J A a) (Q : PhysicalPhaseLabels O J B b)
    (K : LiftedWeightCarriers T Row) (L : LiftedWeightCarriers U Row)
    (pk : K.oldFine.label = P.label) (ql : L.oldFine.label = Q.label)
    (e : OpenPartialHomeomorph M X) (z u v : X) : PhaseTableOn (a+b) (physicalGramCoefficients K L e z u v) := by
  classical
  intro k away
  let eval : Table →+ ℝ × ℝ := {
    toFun := fun f ↦ (f.1 k,f.2 k)
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }
  have eval_pair (f g : Row →₀ ℝ) : eval (f,g) = (f k,g k) := rfl
  have first (i : Option (Fin A.count)) : phaseExponentEquiv (K.slotLabel i) = P.slot i := by
    cases i with
    | none => exact map_zero _
    | some i => exact congrFun pk i
  have second (j : Option (Fin B.count)) : phaseExponentEquiv (L.slotLabel j) = Q.slot j := by
    cases j with
    | none => exact map_zero _
    | some j => exact congrFun ql j
  have pair (i : Option (Fin A.count)) (j : Option (Fin B.count)) :
      K.slotLabel i - L.slotLabel j ≠ k ∧ K.slotLabel i + L.slotLabel j ≠ k := by
    constructor
    · rintro rfl
      exact away (by rw [map_sub,first,second]; exact (P.slot_bounded i).sub (Q.slot_bounded j))
    · rintro rfl
      exact away (by rw [map_add,first,second]; exact (P.slot_bounded i).add (Q.slot_bounded j))
  have vanish : eval (physicalGramCoefficients K L e z u v) = 0 := by
    simp only [physicalGramCoefficients,trigGramCoefficients,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    cases i with
    | inr i => simp [eval_pair,jointLeftVelocity]
    | inl i =>
      cases j with
      | inl j => simp [eval_pair,jointRightVelocity]
      | inr j =>
        obtain ⟨dif,add⟩ := pair i j
        simp [eval_pair,jointVelocityLabels,Finsupp.single_apply,dif,add,Ne.symm dif,Ne.symm add]
  exact ⟨congrArg Prod.fst vanish, congrArg Prod.snd vanish⟩

/-- The successive original signed forcing tables have weighted
degrees two, three and four. This uses the actual full-velocity Gram
coefficient construction, including the self pairing of the second
weight and both orderings of the first/third pairing. -/
theorem quartic_phaseTable (P : PhysicalPhaseLabels O J A 1) (Q : PhysicalPhaseLabels O J B 2)
    (R : PhysicalPhaseLabels O J C 3) (K : LiftedWeightCarriers T Row)
    (L : LiftedWeightCarriers U Row) (N : LiftedWeightCarriers V Row)
    (pk : K.oldFine.label = P.label) (ql : L.oldFine.label = Q.label) (nr : N.oldFine.label = R.label)
    (e : OpenPartialHomeomorph M X) (u v z : X) (i : Fin 3) :
    PhaseTableOn (i.val+2) (integerQuarticForcingTable K L N e u v z i) := by
  have aa := physicalGram_phaseTable P P K K pk pk e z u v
  have ab := physicalGram_phaseTable P Q K L pk ql e z u v
  have ba := physicalGram_phaseTable Q P L K ql pk e z u v
  have ac := physicalGram_phaseTable P R K N pk nr e z u v
  have ca := physicalGram_phaseTable R P N K nr pk e z u v
  have bb := physicalGram_phaseTable Q Q L L ql ql e z u v
  fin_cases i
  · exact aa.neg
  · exact (ab.add ba).neg
  · exact ((ac.add ca).add bb).neg

/-- A concrete elected patch row can occur in several placed modes.
All of those copies carry the same original signed integer exponent,
without identifying their positions or their supports. -/
theorem selected_quartic_phase_degree (P : PhysicalPhaseLabels O J A 1) (Q : PhysicalPhaseLabels O J B 2)
    (R : PhysicalPhaseLabels O J C 3) (K : LiftedWeightCarriers T Row)
    (L : LiftedWeightCarriers U Row) (N : LiftedWeightCarriers V Row)
    (pk : K.oldFine.label = P.label) (ql : L.oldFine.label = Q.label) (nr : N.oldFine.label = R.label)
    (e : OpenPartialHomeomorph M X) (window : Set X) (sites : Finset (O ⊕ J)) (budget : ℕ) (i : Fin 3) {k : Row}
    (mem : k ∈ integerPatchActive sites budget {t : X × X × X | t.1 ∈ window}
      (fun t ↦ integerQuarticForcingTable K L N e t.2.1 t.2.2 t.1 i)) :
    k ≠ 0 ∧ PhaseDegree (phaseExponentEquiv k) (i.val+2) :=
  PhaseTableOn.selected (fun t _ ↦ quartic_phaseTable P Q R K L N pk ql nr e t.2.1 t.2.2 t.1 i) mem

/-- A placed integer component retains the two physical fields and
the proof of imaginary smoothness from placement. The source labels
range over an already elected finite patch support. The source order
can be fixed from its physical table rather than from the unweighted
cardinality cutoff used in the orientation enumeration. -/
def selectedPlacedPhaseLabels {Z : Type*} {count order budget : ℕ} (sites : Finset (O ⊕ J))
    (domain : Set Z) (f : Z → Table) (hf : ∀ z ∈ domain, PhaseTableOn order (f z))
    (pieces : Fin count → {k // k ∈ integerPatchActive sites budget domain f})
    (mean : QuarticMeanField n M) (phase : Fin count → (O ⊕ J) → X → ℝ) (wavelength : Fin count → (O ⊕ J) → ℝ)
    {G : M → Y} {e : Fin count → OpenPartialHomeomorph M X} {Ω obs body : Fin count → Set X}
    {σ w value speed fee : Fin count → ℝ} {grade : Fin count → ℕ}
    {principal transport : Fin count → X → X → X → ℂ}
    {realPos imagPos : Fin count → X → Y}
    (paid : ∀ j, PlacedIntegerMode G (e j) (Ω j) (obs j) (body j) (σ j) (w j) (grade j)
      (value j) (speed j) (fee j) (materialIntegerPhase (pieces j).val (phase j) (wavelength j))
      (principal j) (transport j) (realPos j) (imagPos j)) :
    PhysicalPhaseLabels O J (QuarticWeight.fromComponents w mean (fun j ↦ (paid j).mode)) order where
  label j := phaseExponentEquiv (pieces j).val
  bounded j := (PhaseTableOn.selected hf (pieces j).property).2
  imagSmooth j := (paid j).imagSmooth


/-- Elect the nonzero second-weight rows directly from the first
physical weight. No third or fourth field is needed to make this choice. -/
theorem selected_second_phase_degree (P : PhysicalPhaseLabels O J A 1) (K : LiftedWeightCarriers T Row)
    (pk : K.oldFine.label = P.label) (e : OpenPartialHomeomorph M X) (window : Set X)
    (sites : Finset (O ⊕ J)) (budget : ℕ) {k : Row} (mem : k ∈ integerPatchActive sites budget
      {t : X × X × X | t.1 ∈ window} (fun t ↦ -physicalGramCoefficients K K e t.1 t.2.1 t.2.2)) :
    k ≠ 0 ∧ PhaseDegree (phaseExponentEquiv k) 2 :=
  PhaseTableOn.selected (fun t _ ↦ (physicalGram_phaseTable P P K K pk pk e t.1 t.2.1 t.2.2).neg) mem

/-- The next stage uses only the already placed first and second
weights. Both ordered cross rows contribute to this same table. -/
theorem selected_third_phase_degree (P : PhysicalPhaseLabels O J A 1) (Q : PhysicalPhaseLabels O J B 2)
    (K : LiftedWeightCarriers T Row) (L : LiftedWeightCarriers U Row)
    (pk : K.oldFine.label = P.label) (ql : L.oldFine.label = Q.label)
    (e : OpenPartialHomeomorph M X) (window : Set X) (sites : Finset (O ⊕ J)) (budget : ℕ) {k : Row}
    (mem : k ∈ integerPatchActive sites budget {t : X × X × X | t.1 ∈ window}
      (fun t ↦ -(physicalGramCoefficients K L e t.1 t.2.1 t.2.2 + physicalGramCoefficients L K e t.1 t.2.1 t.2.2))) :
    k ≠ 0 ∧ PhaseDegree (phaseExponentEquiv k) 3 := by
  apply PhaseTableOn.selected _ mem
  intro t _
  exact ((physicalGram_phaseTable P Q K L pk ql e t.1 t.2.1 t.2.2).add
    (physicalGram_phaseTable Q P L K ql pk e t.1 t.2.1 t.2.2)).neg

end Source

private def rootOnWords (d : QuarticPhaseGrid O J) : AddChar Row ℂ where
  toFun k := quarticRootCharacter (phaseExponentEquiv k) d
  map_zero_eq_one' := by simp
  map_add_eq_mul' k l := by simp only [map_add,quarticRootCharacter_add]

private theorem rootOnWords_sum (d : QuarticPhaseGrid O J) {α : Type*} (s : Finset α) (f : α → Row) :
    rootOnWords d (∑ i ∈ s, f i) = ∏ i ∈ s, rootOnWords d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]

/-- The multiplier of a signed integer word is the product of the
multipliers of its actual primitive carriers, with the same exponents.
The sign of a conjugated ancestor is already in that integer exponent. -/
theorem quarticRootCharacter_word (d : QuarticPhaseGrid O J) (k : Row) :
    quarticRootCharacter (phaseExponentEquiv k) d =
      ∏ i ∈ k.support, (quarticRootCharacter (phaseExponentEquiv (Finsupp.single i 1)) d) ^ k i := by
  classical
  have expand : (∑ i ∈ k.support, (k i) • (Finsupp.single i 1 : Row)) = k := by
    simpa only [Finsupp.sum,Finsupp.smul_single_one] using k.sum_single
  change rootOnWords d k = ∏ i ∈ k.support, (rootOnWords d (Finsupp.single i 1)) ^ k i
  calc
    _ = rootOnWords d (∑ i ∈ k.support, (k i) • (Finsupp.single i 1 : Row)) := congrArg _ expand.symm
    _ = _ := by rw [rootOnWords_sum]; simp only [AddChar.map_zsmul_eq_zpow]

/-- Rephase each primitive *before* multiplying the material phases of
the elected word. The cover, envelopes and cutoffs are held fixed. -/
def phasePrincipalCarrier {n : ℕ} (d : QuarticPhaseGrid O J) (k : Row)
    (φ : (O ⊕ J) → E n → ℝ) («λ₀» : (O ⊕ J) → ℝ) (z : E n) : ℂ :=
  ∏ i ∈ k.support, (quarticRootCharacter (phaseExponentEquiv (Finsupp.single i 1)) d *
    Complex.exp (Complex.I * ((φ i z / «λ₀» i : ℝ) : ℂ))) ^ k i

theorem phasePrincipalCarrier_factor {n : ℕ} (d : QuarticPhaseGrid O J) (k : Row)
    (φ : (O ⊕ J) → E n → ℝ) («λ₀» : (O ⊕ J) → ℝ) (z : E n) :
    phasePrincipalCarrier d k φ «λ₀» z = quarticRootCharacter (phaseExponentEquiv k) d * materialIntegerPhase k φ «λ₀» z := by
  rw [quarticRootCharacter_word]
  simp only [phasePrincipalCarrier,mul_zpow,Finset.prod_mul_distrib,materialIntegerPhase,Finsupp.prod]

/-- Averaging the actual rephased principal over the same grid kills
every mode selected from the folded nonzero patch support. Distinct
physical pieces need not have distinct selected labels. -/
theorem selected_principal_phase_average {Z : Type*} {N n order budget : ℕ}
    (sites : Finset (O ⊕ J)) (domain : Set Z) (f : Z → Table) (size : order ≤ 4)
    (reg : ∀ z ∈ domain, PhaseTableOn order (f z))
    (pieces : Fin N → {k // k ∈ integerPatchActive sites budget domain f})
    (φ : Fin N → (O ⊕ J) → E n → ℝ) («λ₀» : Fin N → (O ⊕ J) → ℝ) (z : E n) (principal : Fin N → ℂ) :
    quarticPhaseAverage O J (fun d ↦ ∑ j, (phasePrincipalCarrier d (pieces j).val (φ j) («λ₀» j) z * principal j).re) = 0 := by
  classical
  let terms := fun (j : Fin N) (d : QuarticPhaseGrid O J) ↦
    (quarticRootCharacter (phaseExponentEquiv (pieces j).val) d *
      (materialIntegerPhase (pieces j).val (φ j) («λ₀» j) z * principal j)).re
  have eq : (fun d ↦ ∑ j, (phasePrincipalCarrier d (pieces j).val (φ j) («λ₀» j) z * principal j).re) = ∑ j, terms j := by
    funext d
    simp [terms,phasePrincipalCarrier_factor,mul_assoc,Finset.sum_apply]
  rw [eq,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨nz,bound⟩ := PhaseTableOn.selected reg (pieces j).property
  have nonzero : phaseExponentEquiv (pieces j).val ≠ 0 := by simpa using nz
  exact (quarticPhaseAverage_character (bound.mono size) _).trans (if_neg nonzero)


section PurchasedRows

variable {«ι» M H F : Type*} {n q N : ℕ} [Fintype «ι»] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Word" => MixedIntegerWord (O ⊕ J) «ι» H F n q

/-- The multiplier commutes with observation of the *product* of a
carrier and its principal. Off the solve overlap the observed carrier is
one while its observed principal is zero. On the overlap the two tangent
arguments are transported by the true chart derivative. -/
theorem observed_phase_principal (k : Row) (d : QuarticPhaseGrid O J) (e ob : OpenPartialHomeomorph M X)
    (Ω : Set X) (φ : (O ⊕ J) → X → ℝ) («λ₀» : (O ⊕ J) → ℝ)
    (p : X → X → X → ℂ) (u v z : X) :
    observedIntegerCarrier e ob Ω (phasePrincipalCarrier d k φ «λ₀») z * observedIntegerPrincipal e ob Ω p u v z =
      quarticRootCharacter (phaseExponentEquiv k) d *
        (observedIntegerCarrier e ob Ω (materialIntegerPhase k φ «λ₀») z * observedIntegerPrincipal e ob Ω p u v z) := by
  by_cases overlap : z ∈ integerModeSolveOverlap e ob Ω <;>
    simp [observedIntegerCarrier,observedIntegerPrincipal,overlap,phasePrincipalCarrier_factor,mul_assoc]

/-- Consume the purchased mixed integer packet itself: the output
weight uses its two paid global fields, its purchased physical width,
and the native signed source label. The selected patch fixes its degree
and the same purchase supplies the imaginary smoothness. -/
def mixedPurchased_phaseLabels {Z : Type*} {budget order : ℕ} (sites : Finset (O ⊕ J)) (dom : Set Z)
    (source : Z → Table) (grade : ∀ z ∈ dom, PhaseTableOn order (source z)) (W : Fin N → Word)
    (selected : ∀ i, (W i).label ∈ integerPatchActive sites budget dom source) (stress : H ≃ₗ[ℝ] SymmetricSquare X)
    (chart : «ι» → OpenPartialHomeomorph M X) (G : M → Y) (m L : ℕ) (μ h C K : ℝ)
    (op : ∀ i, IsOpen (W i).domain) (ic : ∀ i, (W i).domain ⊆ (chart (W i).source).target)
    (pay : ∀ i, (W i).sourcePlaced stress (chart (W i).source) G m L μ h C K) (mean : QuarticMeanField n M) :
    let piece := fun i ↦ (W i).purchasedPiece stress (chart (W i).source) G m L μ h C K (op i) (ic i) (pay i)
    PhysicalPhaseLabels O J (QuarticWeight.fromComponents (fun i ↦ (piece i).geometry.width) mean
      (fun i ↦ (piece i).paid.mode)) order := by
  intro piece
  exact selectedPlacedPhaseLabels sites dom source grade (fun i ↦ ⟨(W i).label,selected i⟩) mean
    (fun i ↦ (W i).phase) (fun i ↦ (W i).wavelength) (fun i ↦ (piece i).paid)

/-- On an arbitrary observing chart the *actual* fixed principal table
of the mixed solve has zero phase mean. This also applies to words on
different solving charts, with repeated returned labels and empty bodies. -/
theorem mixed_component_principals_phase_mean {Z : Type*} {budget order : ℕ} (sites : Finset (O ⊕ J)) (dom : Set Z)
    (source : Z → Table) (grade : ∀ z ∈ dom, PhaseTableOn order (source z)) (size : order ≤ 4)
    (W : Fin N → Word) (selected : ∀ i, (W i).label ∈ integerPatchActive sites budget dom source)
    (stress : H ≃ₗ[ℝ] SymmetricSquare X) (chart : «ι» → OpenPartialHomeomorph M X) (L m : ℕ)
    (μ h C K T δ : ℝ) (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (b : «ι») (u v z : X) :
    let «D» := mixedComponentData W stress chart L m μ h C K T δ value error
    let terms := fun (d : QuarticPhaseGrid O J) i ↦
      (observedIntegerCarrier (chart (W i).source) (chart b) (W i).domain
        (phasePrincipalCarrier d (W i).label (W i).phase (W i).wavelength) z * «D».principal b i u v z).re
    (∀ i, terms 0 i = («D».carrier b i z * «D».principal b i u v z).re) ∧
      quarticPhaseAverage O J (fun d ↦ ∑ i, terms d i) = 0 := by
  classical
  intro «D» terms
  have ident (d : QuarticPhaseGrid O J) (i : Fin N) : terms d i =
      (quarticRootCharacter (phaseExponentEquiv (W i).label) d * («D».carrier b i z * «D».principal b i u v z)).re :=
    congrArg Complex.re (observed_phase_principal (W i).label d (chart (W i).source) (chart b) (W i).domain
      (W i).phase (W i).wavelength (integerReturnPrincipal stress (W i).forcing) u v z)
  have sum : (fun d ↦ ∑ i, terms d i) = ∑ i : Fin N, (fun d ↦
      (quarticRootCharacter (phaseExponentEquiv (W i).label) d * («D».carrier b i z * «D».principal b i u v z)).re) := by
    funext d
    simp only [Finset.sum_apply,ident]
  refine ⟨fun i ↦ by rw [ident 0 i]; simp,?_⟩
  rw [sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨nz,bnd⟩ := PhaseTableOn.selected grade (selected i)
  have nonzero : phaseExponentEquiv (W i).label ≠ 0 := by simpa using nz
  exact (quarticPhaseAverage_character (bnd.mono size) _).trans (if_neg nonzero)

end PurchasedRows

section Primary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable {Γ «ι» : Type*} [PseudoMetricSpace Γ] [CompactSpace Γ] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

variable {r : ℝ} (S : MeanSamplingCells Θ r) (μ : Measure Θ) [IsFiniteMeasure μ]
variable (pick : Fin S.count → Θ) (G : GlobalSamplingPrimary Θ n M) (w : Fin S.count → ℝ)

/-- Independent old characters are indexed by the actual sites of this
finite sample. Repeated marking data do not identify two sampled sites. -/
def sampleOldLabel {N : ℕ} (i : Fin N) : PhaseExponent (Fin N) J := (Pi.single i 1,0)

private theorem sampleOldLabel_injective {N : ℕ} : Function.Injective (sampleOldLabel (J := J) (N := N)) := by
  intro a b same
  by_contra ne
  have h := congrArg (fun k : PhaseExponent (Fin N) J ↦ k.1 a) same
  simpa [sampleOldLabel,Pi.single_apply,ne,Ne.symm ne] using h

private theorem sampleOldLabel_sum_ne_zero {N : ℕ} (a b : Fin N) :
    sampleOldLabel (J := J) a + sampleOldLabel b ≠ 0 := by
  intro eq
  have h := congrArg (fun k : PhaseExponent (Fin N) J ↦ k.1 a) eq
  by_cases he : a=b <;> simp [sampleOldLabel,Pi.single_apply,he,eq_comm] at h

def MeanSamplingCells.oldPhaseLabels : PhysicalPhaseLabels (Fin S.count) J (S.weightField μ pick G w) 1 where
  label := sampleOldLabel
  bounded i := by
    let leaf := PhysicalPhaseWord.old (J := J) i
    exact leaf.bounded
  imagSmooth := (S.positions μ pick G).imagSmooth

/-- A reading in which the entire physical phase is already present in
the selected global fields. The net character remains the global site
label even when viewing those fields on a different observation chart. -/
private def sampledNativeTable (W : QuarticWeight n M) : WeightCarrierTable W :=
  ⟨fun _ _ ↦ 1,fun _ _ ↦ norm_one⟩

private def sampledNativeLift (W : QuarticWeight n M) :
    LiftedWeightCarriers (sampledNativeTable W) (PhaseExponent (Fin W.count) J) where
  label := sampleOldLabel
  angle _ := 0
  reads _ _ := by simp [sampledNativeTable]

private theorem sampledNative_vel (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (z u : X) (i : Option (Fin W.count)) :
    realVelocityCoefficients (sampledNativeTable W) e z u i =
      (weightChartVelocity e (weightRealSlot W i) z u, -weightChartVelocity e (weightImagSlot W i) z u) := by
  have unit : weightPhaseSlot (sampledNativeTable W).phase i z = 1 := by cases i <;> rfl
  have coord (c : Fin (criticalDim n)) : weightFourierVelocity W (sampledNativeTable W).phase e i z u c =
      ⟨weightChartVelocity e (weightRealSlot W i) z u c,weightChartVelocity e (weightImagSlot W i) z u c⟩ := by
    unfold weightFourierVelocity demodulatedVelocity
    rw [unit,inv_one,one_mul]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  apply Prod.ext
  · ext c
    change (weightFourierVelocity W (sampledNativeTable W).phase e i z u c).re = _
    rw [coord]
  · ext c
    change -(weightFourierVelocity W (sampledNativeTable W).phase e i z u c).im = _
    rw [coord] <;> exact (PiLp.neg_apply _ _ c).symm

private theorem sampledNative_zero (e : OpenPartialHomeomorph M X) (z u : X) :
    weightChartVelocity e (0 : M → Y) z u = 0 := by
  change mfderiv IM IY (fun _ : M ↦ (0 : Y)) (e.symm z) (inverseChartTangent e z u) = 0
  rw [mfderiv_const,ContinuousLinearMap.zero_apply]

/-- The finite phase average of the actual primary Gram is the literal
weighted Hermitian diagonal. Each site is already weighted by its true
cell mass in the selected global positions. All off-diagonal terms
vanish under independent characters, even if two sampled marks agree. -/
theorem selected_primary_phase_diagonal (e : OpenPartialHomeomorph M X) (z u v : X) :
    let P := S.oldPhaseLabels (J := J) μ pick G w
    quarticPhaseAverage (Fin S.count) J (fun d ↦ quarticPacketComponent e u v
      (inducedMetric (I := IM) (P.rephase d).field) z) =
      ∑ j, (S.positions μ pick G).chartMean e j z u v := by
  classical
  intro P
  let W := S.weightField μ pick G w
  let K := sampledNativeLift (J := J) W
  let coef := fun t i ↦ realVelocityCoefficients (sampledNativeTable W) e z t i
  let slot := fun i j ↦ neutralPhaseSlot (K.slotLabel i) (K.slotLabel j) (coef u i) (coef v j)
  have zero (t : X) : coef t none = 0 := by
    dsimp only [coef]
    rw [sampledNative_vel]
    change (weightChartVelocity e (0 : M → Y) z t,-weightChartVelocity e (0 : M → Y) z t) = 0
    simp [sampledNative_zero]
  have noneL (j) : slot none j = 0 := by simp [slot,zero,neutralPhaseSlot]
  have noneR (i) : slot i none = 0 := by simp [slot,zero,neutralPhaseSlot]
  have sumSlots (i : Option (Fin W.count)) :
      (∑ j : Option (Fin W.count), slot i j) = ∑ j : Fin W.count, slot i (some j) := by
    rw [Fintype.sum_option,noneR i,zero_add]
  have pair (i j : Fin S.count) : slot (some i) (some j) =
      if i=j then (S.positions μ pick G).chartMean e i z u v else 0 := by
    change neutralPhaseSlot (sampleOldLabel (J := J) i) (sampleOldLabel j)
      (realVelocityCoefficients (sampledNativeTable W) e z u (some i))
      (realVelocityCoefficients (sampledNativeTable W) e z v (some j)) = _
    rw [sampledNative_vel,sampledNative_vel]
    by_cases h : i=j
    · subst j
      simp only [neutralPhaseSlot,if_pos rfl,if_neg (sampleOldLabel_sum_ne_zero (J := J) i i),add_zero,
        inner_neg_left,inner_neg_right,neg_neg]
      change (inner ℝ (weightChartVelocity e (W.realField i) z u) (weightChartVelocity e (W.realField i) z v) +
        inner ℝ (weightChartVelocity e (W.imagField i) z u) (weightChartVelocity e (W.imagField i) z v))/2 =
        (1/2:ℝ) * (inner ℝ (weightChartVelocity e (W.realField i) z u) (weightChartVelocity e (W.realField i) z v) +
        inner ℝ (weightChartVelocity e (W.imagField i) z u) (weightChartVelocity e (W.imagField i) z v))
      ring
    · have ne : sampleOldLabel (J := J) i ≠ sampleOldLabel j := fun eq ↦ h (sampleOldLabel_injective (J := J) eq)
      simp [neutralPhaseSlot,h,ne,sampleOldLabel_sum_ne_zero]
  calc
    _ = formalTrigMean (physicalGramCoefficients K K e z u v) :=
      rephased_gram_formalMean P P K K rfl rfl (by decide) e z u v rfl
    _ = ∑ i, ∑ j, slot i j := physicalGramCoefficients_mean_slots K K e z u v
    _ = ∑ i : Fin S.count, ∑ j : Fin S.count, slot (some i) (some j) := by
      change (∑ i : Option (Fin W.count), ∑ j : Option (Fin W.count), slot i j) =
        ∑ i : Fin W.count, ∑ j : Fin W.count, slot (some i) (some j)
      rw [Fintype.sum_option,show (∑ j : Option (Fin W.count), slot none j) = 0
        from Finset.sum_eq_zero (fun j _ ↦ noneL j),zero_add]
      exact Finset.sum_congr rfl (fun i _ ↦ sumSlots (some i))
    _ = _ := by simp [pair]


/-- The actual old site exponents written in the native integer-carrier
group. This is the table used to select the second-weight nonzero returns. -/
def sampledIntegerLift (φ : (Fin S.count ⊕ J) → X → ℝ) («λ₀» : (Fin S.count ⊕ J) → ℝ) :
    LiftedWeightCarriers (WeightCarrierTable.integer (S.weightField μ pick G w)
      (fun j ↦ Finsupp.single (Sum.inl j) 1) φ «λ₀») ((Fin S.count ⊕ J) →₀ ℤ) :=
  LiftedWeightCarriers.integer _ _ φ «λ₀»

theorem sampledIntegerLift_labels (φ : (Fin S.count ⊕ J) → X → ℝ) («λ₀» : (Fin S.count ⊕ J) → ℝ) :
    (sampledIntegerLift S μ pick G w φ «λ₀»).oldFine.label = (S.oldPhaseLabels (J := J) μ pick G w).label := by
  classical
  funext j
  change Fin S.count at j
  apply Prod.ext
  · funext i
    change Finsupp.single (Sum.inl j : Fin S.count ⊕ J) (1:ℤ) (.inl i) =
      (Pi.single j (1:ℤ) : Fin S.count → ℤ) i
    by_cases same : i = j
    · subst i
      simp [Finsupp.single_apply,Pi.single_apply]
    · simp [Finsupp.single_apply,Pi.single_apply,same,Ne.symm same]
  · funext i
    change Finsupp.single (Sum.inl j : Fin S.count ⊕ J) (1:ℤ) (.inr i) = 0
    simp

def sampledSecondTable (φ : (Fin S.count ⊕ J) → X → ℝ) («λ₀» : (Fin S.count ⊕ J) → ℝ)
    (e : OpenPartialHomeomorph M X) (t : X × X × X) :=
  let K := sampledIntegerLift S μ pick G w φ «λ₀»;
  -(physicalGramCoefficients K K e t.1 t.2.1 t.2.2)

def sampledSecondSites (φ : (Fin S.count ⊕ J) → X → ℝ) («λ₀» : (Fin S.count ⊕ J) → ℝ)
    (e : OpenPartialHomeomorph M X) (domain : Set X) (sites : Finset (Fin S.count ⊕ J)) (budget : ℕ) :=
  integerPatchActive sites budget {t : X × X × X | t.1 ∈ domain} (sampledSecondTable S μ pick G w φ «λ₀» e)

private theorem sampledSecondTable_phaseOn
    (φ : (Fin S.count ⊕ J) → X → ℝ) (width : (Fin S.count ⊕ J) → ℝ)
    (e : OpenPartialHomeomorph M X) (t : X × X × X) :
    PhaseTableOn 2 (sampledSecondTable S μ pick G w φ width e t) := by
  let W := S.weightField μ pick G w
  let T : WeightCarrierTable W := WeightCarrierTable.integer W
    (fun i ↦ Finsupp.single (Sum.inl i : Fin S.count ⊕ J) (1 : ℤ)) φ width
  let P : PhysicalPhaseLabels (Fin S.count) J W 1 := S.oldPhaseLabels μ pick G w
  let K : LiftedWeightCarriers T ((Fin S.count ⊕ J) →₀ ℤ) :=
    sampledIntegerLift S μ pick G w φ width
  have pk : K.oldFine.label = P.label := sampledIntegerLift_labels S μ pick G w φ width
  change PhaseTableOn 2 (-(physicalGramCoefficients K K e t.1 t.2.1 t.2.2))
  exact (physicalGram_phaseTable (O := Fin S.count) (J := J) (n := n) (M := M)
    (A := W) (B := W) (T := T) (U := T) (a := 1) (b := 1)
    P P K K pk pk e t.1 t.2.1 t.2.2).neg

/-- Full physical second forcing, less each of the chosen nonzero
principal symbols at its rephased primitive carrier. The actual target,
selected primary, repeated returns and original positions all remain in
the argument. The identity root gives the unmodified summed principal. -/
def selectedPhasePrincipalRow (T : Demand) (e : OpenPartialHomeomorph M X) {N : ℕ}
    (label : Fin N → (Fin S.count ⊕ J) →₀ ℤ) (φ : Fin N → (Fin S.count ⊕ J) → X → ℝ)
    («λ₀» : Fin N → (Fin S.count ⊕ J) → ℝ) (principal : Fin N → X → X → X → ℂ)
    (u v y : X) (d : QuarticPhaseGrid (Fin S.count) J) : ℝ :=
  quarticPacketComponent e u v (quarticSecondForcing T ((S.oldPhaseLabels μ pick G w).rephase d)) y -
    ∑ j, (phasePrincipalCarrier d (label j) (φ j) («λ₀» j) y * principal j u v y).re

theorem selectedPhasePrincipalRow_identity (T : Demand) (e : OpenPartialHomeomorph M X) {N : ℕ}
    (label : Fin N → (Fin S.count ⊕ J) →₀ ℤ) (φ : Fin N → (Fin S.count ⊕ J) → X → ℝ)
    («λ₀» : Fin N → (Fin S.count ⊕ J) → ℝ) (principal : Fin N → X → X → X → ℂ) (u v y : X) :
    selectedPhasePrincipalRow S μ pick G w T e label φ «λ₀» principal u v y 0 =
      quarticPacketComponent e u v (quarticSecondForcing T (S.weightField μ pick G w)) y -
        ∑ j, (materialIntegerPhase (label j) (φ j) («λ₀» j) y * principal j u v y).re := by
  simp [selectedPhasePrincipalRow,PhysicalPhaseLabels.rephase_zero,phasePrincipalCarrier_factor]

private theorem phaseAverage_second_sub_principal {W : QuarticWeight n M} {a : ℕ}
    (P : PhysicalPhaseLabels O J W a) (T : Demand) (e : OpenPartialHomeomorph M X)
    (u v y : X) (principal : QuarticPhaseGrid O J → ℝ) (diagonal : ℝ)
    (gram : quarticPhaseAverage O J (fun d ↦ quarticPacketComponent e u v
      (inducedMetric (I := IM) (P.rephase d).field) y) = diagonal)
    (principalMean : quarticPhaseAverage O J principal = 0) :
    quarticPhaseAverage O J (fun d ↦ quarticPacketComponent e u v (quarticSecondForcing T (P.rephase d)) y -
      principal d) = quarticPacketComponent e u v T.val y - diagonal := by
  change quarticPhaseAverage O J (((fun _ ↦ quarticPacketComponent e u v T.val y) -
    (fun d ↦ quarticPacketComponent e u v (inducedMetric (I := IM) (P.rephase d).field) y)) - principal) = _
  rw [map_sub,map_sub,quarticPhaseAverage_const,gram,principalMean,sub_zero]

private theorem sampledPhaseAverage_second_sub
    (T : Demand) (e : OpenPartialHomeomorph M X) (u v y : X)
    (principal : QuarticPhaseGrid (Fin S.count) J → ℝ)
    (neutral : quarticPhaseAverage (Fin S.count) J principal = 0) :
    quarticPhaseAverage (Fin S.count) J (fun d ↦
      quarticPacketComponent e u v
        (quarticSecondForcing T ((S.oldPhaseLabels (J := J) μ pick G w).rephase d)) y
      - principal d) = quarticPacketComponent e u v T.val y
        - ∑ j, (S.positions μ pick G).chartMean e j y u v :=
  phaseAverage_second_sub_principal (O := Fin S.count) (J := J)
    (n := n) (M := M) (W := S.weightField μ pick G w) (a := 1)
    (S.oldPhaseLabels μ pick G w) T e u v y principal _
    (selected_primary_phase_diagonal (J := J) S μ pick G w e y u v) neutral

/-- Every principal is selected from a nonzero folded coefficient of
this very primary Gram. Exact finite averaging removes those principal
terms and retains the Hermitian diagonal, with its original minus sign. -/
theorem sampled_second_principal_neutral (T : Demand) (e : OpenPartialHomeomorph M X)
    (originalPhase : (Fin S.count ⊕ J) → X → ℝ) (originalWidth : (Fin S.count ⊕ J) → ℝ)
    (domain : Set X) (sites : Finset (Fin S.count ⊕ J)) (budget : ℕ) {N : ℕ}
    (pieces : Fin N → {k // k ∈ sampledSecondSites S μ pick G w originalPhase originalWidth e domain sites budget})
    (φ : Fin N → (Fin S.count ⊕ J) → X → ℝ) («λ₀» : Fin N → (Fin S.count ⊕ J) → ℝ)
    (principal : Fin N → X → X → X → ℂ) (u v y : X) :
    quarticPhaseAverage (Fin S.count) J (selectedPhasePrincipalRow S μ pick G w T e
      (fun j ↦ (pieces j).val) φ «λ₀» principal u v y) =
    quarticPacketComponent e u v T.val y - ∑ j, (S.positions μ pick G).chartMean e j y u v := by
  unfold selectedPhasePrincipalRow
  apply sampledPhaseAverage_second_sub (J := J) S μ pick G w T e u v y
    (fun d ↦ ∑ i, (phasePrincipalCarrier d (pieces i).val (φ i) («λ₀» i) y * principal i u v y).re)
  exact selected_principal_phase_average
    (O := Fin S.count) (J := J) (Z := X × X × X) (N := N) (n := n)
    (order := 2) (budget := budget) sites {t : X × X × X | t.1 ∈ domain}
    (sampledSecondTable S μ pick G w originalPhase originalWidth e) (by decide)
    (fun t _ ↦ sampledSecondTable_phaseOn S μ pick G w originalPhase originalWidth e t)
    (fun i ↦ ⟨(pieces i).val, by
      refine Eq.mp (congrArg
        (fun d : DecidableEq (Fin S.count ⊕ J) ↦
          (pieces i).val ∈ @integerPatchActive (Fin S.count ⊕ J) d (X × X × X)
            sites budget {t : X × X × X | t.1 ∈ domain}
            (sampledSecondTable S μ pick G w originalPhase originalWidth e))
        (Subsingleton.elim
          (@instDecidableEqSum (Fin S.count) J (instDecidableEqFin S.count)
            (fun a b : J ↦ Classical.propDecidable (a = b)))
          (@instDecidableEqSum (Fin S.count) J
            (fun a b : Fin S.count ↦ Classical.propDecidable (a = b))
            (fun a b : J ↦ Classical.propDecidable (a = b))))) ?_
      simpa only [sampledSecondSites] using (pieces i).property⟩)
    φ «λ₀» y (fun i ↦ principal i u v y)

variable {m : ℕ} (A : GlobalPrimaryObservations Γ «ι» Θ n M m)

/-- The common global angular sampling theorem applied to the actual
neutral principal row. Only after choosing one finite partition and one
allowed mark per cell are the material input and its nonzero returns
chosen. The uniform jet price is inherited from the physical Hermitian
tensor, before any costs for the spatial Taylor expansion. -/
theorem exists_sampled_principal_neutral_jet (μ : Measure Θ) [IsFiniteMeasure μ] (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ r > 0, ∃ S : MeanSamplingCells Θ r, ∀ pick : Fin S.count → Θ, (∀ i, dist (pick i) (S.origin i) < r) →
    ∀ (p : Γ) (w : Fin S.count → ℝ) (T : Demand) (b : «ι») (old : (Fin S.count ⊕ J) → X → ℝ)
      (width : (Fin S.count ⊕ J) → ℝ) (dom : Set X) (sites : Finset (Fin S.count ⊕ J)) (budget N : ℕ)
      (pieces : Fin N → {l // l ∈ sampledSecondSites S μ pick (A.primary p) w old width (A.chart b) dom sites budget})
      (φ : Fin N → (Fin S.count ⊕ J) → X → ℝ) («λ₀» : Fin N → (Fin S.count ⊕ J) → ℝ)
      (principal : Fin N → X → X → X → ℂ), ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun y ↦ continuumForcing A μ p T b u v y -
          quarticPhaseAverage (Fin S.count) J (selectedPhasePrincipalRow S μ pick (A.primary p) w T (A.chart b)
            (fun j ↦ (pieces j).val) φ «λ₀» principal u v y)) z k δ (ε * (‖u‖*‖v‖))) := by
  obtain ⟨r,hr,S,quad⟩ := A.exists_global_primary_sample μ δ ε hδ hε
  refine ⟨r,hr,S,?_⟩
  intro pick admissible p w T b old width dom sites budget N pieces φ «λ₀» principal z hz k hk u v
  have eq : (fun y ↦ continuumForcing A μ p T b u v y -
      quarticPhaseAverage (Fin S.count) J (selectedPhasePrincipalRow S μ pick (A.primary p) w T (A.chart b)
      (fun j ↦ (pieces j).val) φ «λ₀» principal u v y)) =
      fun y ↦ A.finiteDiagonal S μ pick p b y u v - A.continuum μ p b y u v := by
    funext y
    rw [sampled_second_principal_neutral S μ pick (A.primary p) w T (A.chart b) old width dom sites budget pieces]
    simp only [continuumForcing,GlobalPrimaryObservations.finiteDiagonal,ContinuousLinearMap.sum_apply]
    ring
  rw [eq]
  exact quad pick admissible p b z hz k hk u v



section MixedPrimary

variable {H F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [T2Space M] {q N : ℕ}
local notation "Wrd" => MixedIntegerWord (Fin S.count ⊕ J) «ι» H F' n q

/-- The actual observed B principal table and the sampled global old
weight use one and the same phase element. The identity element recovers
the original source row; its finite average is the prescribed target
minus the physically sampled Hermitian tensor. No imaginary smoothness,
ancestry certificate, or neutral-principal assumption is an input. -/
theorem mixed_sampled_second_principal_neutral (target : Demand) (chart : «ι» → OpenPartialHomeomorph M X)
    (b : «ι») (old : (Fin S.count ⊕ J) → X → ℝ) (width : (Fin S.count ⊕ J) → ℝ)
    (dom : Set X) (sites : Finset (Fin S.count ⊕ J)) (budget : ℕ) (W : Fin N → Wrd)
    (selected : ∀ i, (W i).label ∈ sampledSecondSites S μ pick G w old width (chart b) dom sites budget)
    (stress : H ≃ₗ[ℝ] SymmetricSquare X) (L m : ℕ) (μ₀ h C K T₀ δ : ℝ)
    (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ) (u v z : X) :
    let «D» := mixedComponentData W stress chart L m μ₀ h C K T₀ δ value error
    let P := S.oldPhaseLabels (J := J) μ pick G w
    let test := fun (d : QuarticPhaseGrid (Fin S.count) J) ↦ quarticPacketComponent (chart b) u v
      (quarticSecondForcing target (P.rephase d)) z - ∑ j,
      (observedIntegerCarrier (chart (W j).source) (chart b) (W j).domain
        (phasePrincipalCarrier d (W j).label (W j).phase (W j).wavelength) z * «D».principal b j u v z).re
    test 0 = quarticPacketComponent (chart b) u v (quarticSecondForcing target (S.weightField μ pick G w)) z -
      ∑ j, («D».carrier b j z * «D».principal b j u v z).re ∧
      quarticPhaseAverage (Fin S.count) J test =
        quarticPacketComponent (chart b) u v target.val z - ∑ j, (S.positions μ pick G).chartMean (chart b) j z u v := by
  intro «D» P test
  let tab := sampledSecondTable S μ pick G w old width (chart b)
  obtain ⟨atZero,neutral⟩ := mixed_component_principals_phase_mean
    (O := Fin S.count) (J := J) (Z := X × X × X) (n := n) (M := M)
    («ι» := «ι») (H := H) (F := F') (q := q) (N := N) (budget := budget) (order := 2)
    sites {t : X × X × X | t.1 ∈ dom} tab
    (fun t _ ↦ sampledSecondTable_phaseOn S μ pick G w old width (chart b) t)
    (by decide) W (fun i ↦ by
      refine Eq.mp (congrArg
        (fun d : DecidableEq (Fin S.count ⊕ J) ↦
          (W i).label ∈ @integerPatchActive (Fin S.count ⊕ J) d (X × X × X)
            sites budget {t : X × X × X | t.1 ∈ dom} tab)
        (Subsingleton.elim
          (@instDecidableEqSum (Fin S.count) J (instDecidableEqFin S.count)
            (fun a b : J ↦ Classical.propDecidable (a = b)))
          (@instDecidableEqSum (Fin S.count) J
            (fun a b : Fin S.count ↦ Classical.propDecidable (a = b))
            (fun a b : J ↦ Classical.propDecidable (a = b))))) ?_
      simpa only [sampledSecondSites, tab] using selected i)
    stress chart L m μ₀ h C K T₀ δ value error b u v z
  constructor
  · dsimp only [test]
    exact congrArg₂ (fun x y : ℝ ↦ x - y)
      (congrArg (fun weight : QuarticWeight n M ↦
        quarticPacketComponent (chart b) u v (quarticSecondForcing target weight) z) P.rephase_zero)
      (Finset.sum_congr rfl (fun i _ ↦ atZero i))
  · exact sampledPhaseAverage_second_sub (J := J) S μ pick G w target (chart b) u v z
      (fun d ↦ ∑ i, (observedIntegerCarrier (chart (W i).source) (chart b) (W i).domain
        (phasePrincipalCarrier d (W i).label (W i).phase (W i).wavelength) z * «D».principal b i u v z).re) neutral

end MixedPrimary

section PlacedNormal

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {l : ℕ} {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {«D» : NormalMeanChart (n := n) H l F e σ} {cover : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω}

abbrev PrimaryMarkChoice (cover : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω) :=
  (z : «D».domain) × (i : Fin (cover z).count) × Fin ((cover z).menu i).count

/-- Each mark names a concrete source of the same material table that
constructs the normal. Its center, true finite-width fields and physical
density are used before cell-mass weighting. The angular law of the
chosen sampler is kept explicit. -/
def MaterialPrimaryTable.selectedAngularFields (table : MaterialPrimaryTable cover) {d : ℝ} (hd : 0 < d)
    (chooseSite : Θ → PrimaryMarkChoice cover) (offset : Θ → X) (angle : Θ → Ω) : GlobalSamplingPrimary Θ n M :=
  let src : Θ → MaterialPrimarySource cover :=
    fun θ ↦ table.source (chooseSite θ).1 (chooseSite θ).2.1 (chooseSite θ).2.2
  let U : GlobalSamplingPrimary Θ n M :=
    ⟨fun θ ↦ (src θ).realPosition d (src θ).center (angle θ),
     fun θ ↦ (src θ).imagPosition d (src θ).center (angle θ),
     fun θ ↦ (src θ).realSmooth d hd (src θ).center (angle θ),
     fun θ ↦ (src θ).imagSmooth d hd (src θ).center (angle θ)⟩
  U.reweight (fun θ ↦ (src θ).scalar d (src θ).center (offset θ) (angle θ))

/-- The actual selected source at a mark is a contribution to the
operator at precisely the menu declared by that mark. -/
theorem MaterialPrimaryTable.selectedAngularFields_reading (table : MaterialPrimaryTable cover) {d : ℝ} (hd : 0 < d)
    (chooseSite : Θ → PrimaryMarkChoice cover) (offset : Θ → X) (angle : Θ → Ω)
    (pos : ∀ θ : Θ, let L : MaterialPrimarySource cover := table.source (chooseSite θ).1 (chooseSite θ).2.1 (chooseSite θ).2.2
      0 ≤ L.scalar d L.center (offset θ) (angle θ)) (θ : Θ) (ob : OpenPartialHomeomorph M X) (y : X) :
    let L : MaterialPrimarySource cover := table.source (chooseSite θ).1 (chooseSite θ).2.1 (chooseSite θ).2.2
    L.site L.center = some (chooseSite θ) ∧
    (table.selectedAngularFields hd chooseSite offset angle).chartMean ob θ y =
      L.scalar d L.center (offset θ) (angle θ) • chartTensorField ob
        (physicalHermitianMeanTensor (L.realPosition d L.center (angle θ)) (L.imagPosition d L.center (angle θ))).val y := by
  intro L
  constructor
  · exact table.elected (chooseSite θ).1 (chooseSite θ).2.1 (chooseSite θ).2.2
  · unfold MaterialPrimaryTable.selectedAngularFields
    apply GlobalSamplingPrimary.chartMean_reweight _ _ pos

/-- On a plateau of the actual placed normal, the difference between
the remaining continuous Taylor row and the observed neutral return
minus its true strain is *exactly* the finite Hermitian quadrature
error. This is an identity on a set, and hence of all within-jets.
It uses one table, one target and the same selected normal throughout. -/
theorem NormalMeanChart.exists_selected_principal_kernel_row [T2Space M]
    («D» : NormalMeanChart (n := n) H l F e σ) (cover : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω)
    (table : MaterialPrimaryTable cover) (T : Demand) (C : ℝ)
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M) (smooth : ContMDiff IM IY ∞ F) (hσ : σ ≠ 0)
    (cut : X → ℝ) (hw : ContDiffOn ℝ ∞ («D».materialMeanDifference cover table T C 0) «D».domain)
    (hc : ContDiffOn ℝ ∞ cut «D».domain) (outside : ∀ y ∈ «D».domain, y ∉ «D».support → cut y = 0)
    {d : ℝ} (hd : 0 < d) (chooseSite : Θ → PrimaryMarkChoice cover) (offset : Θ → X) (angle : Θ → Ω)
    (μ : Measure Θ) [IsFiniteMeasure μ] :
    let G := table.selectedAngularFields hd chooseSite offset angle
    let avg := fun u v y ↦ (∫ θ, G.chartMean e θ y ∂μ) u v
    let row := fun u v y ↦ -(cut y * «D».materialMeanDifference cover table T C 0 y
      («D».stress.symm (symmetricSquareProduct X u v)))
    ∃ V : QuarticMeanField n M, tsupport V.field ⊆ e.symm '' «D».support ∧ NormalMeanReading F e σ V «D».domain row ∧
      ∀ O ⊆ «D».domain, (∀ y ∈ O, cut y=1) → ∀ (r : ℝ) (S : MeanSamplingCells Θ r) (pick : Fin S.count → Θ)
        (w : Fin S.count → ℝ) (old : (Fin S.count ⊕ J) → X → ℝ) (width : (Fin S.count ⊕ J) → ℝ)
        (dom : Set X) (sites : Finset (Fin S.count ⊕ J)) (budget N : ℕ)
        (pieces : Fin N → {k // k ∈ sampledSecondSites S μ pick G w old width e dom sites budget})
        (φ : Fin N → (Fin S.count ⊕ J) → X → ℝ) («λ₀» : Fin N → (Fin S.count ⊕ J) → ℝ)
        (principal : Fin N → X → X → X → ℂ) (u v : X),
        let neutral := fun y ↦ quarticPhaseAverage (Fin S.count) J (selectedPhasePrincipalRow S μ pick G w T e
          (fun j ↦ (pieces j).val) φ «λ₀» principal u v y)
        let full := fun y ↦ («D».primaryMeanLeadingOnChart cover table T C y («D».stress.symm (symmetricSquareProduct X u v)) -
          avg u v y) - (neutral y - quarticPacketComponent e u v (linearStrain (I := IM) σ F V.field) y)
        let quadrature := fun y ↦ (∑ j, (S.positions μ pick G).chartMean e j y u v) - avg u v y
        EqOn full quadrature O ∧ ∀ k, EqOn (iteratedFDerivWithin ℝ k full O) (iteratedFDerivWithin ℝ k quadrature O) O := by
  intro G avg row
  obtain ⟨V,support,reading,identity⟩ := «D».exists_sampling_continuousPrimary_row cover table T C chart smooth hσ
    cut hw hc outside G μ
  refine ⟨V,support,reading,?_⟩
  intro O inside plateau r S pick w old width dom sites budget N pieces φ «λ₀» principal u v neutral full quadrature
  have eq : EqOn full quadrature O := by
    intro y hy
    have op := (identity O inside plateau u v).1 hy
    change quarticPacketComponent e u v T.val y - avg u v y -
      quarticPacketComponent e u v (linearStrain (I := IM) σ F V.field) y =
      «D».primaryMeanLeadingOnChart cover table T C y («D».stress.symm (symmetricSquareProduct X u v)) - avg u v y at op
    have modes : neutral y = quarticPacketComponent e u v T.val y - ∑ j, (S.positions μ pick G).chartMean e j y u v :=
      sampled_second_principal_neutral S μ pick G w T e old width dom sites budget pieces φ «λ₀» principal u v y
    dsimp only [full,quadrature]
    linarith
  exact ⟨eq,fun k ↦ eq.iteratedFDerivWithin k⟩

end PlacedNormal

end Primary
end CriticalEmbedding.Endpoint
end
