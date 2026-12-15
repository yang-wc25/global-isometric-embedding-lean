import CriticalEmbedding.Convergence.PhysicalAppendedHaloRelease

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory FreshRadialWindow
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Pos" => {d : ℝ // 0 < d}
local notation "Demand" => TensorSection (I := 𝓘(ℝ,X)) (M := M)

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M] [DecidableEq L]

/-- The public registered-stage output retains membership per word,
not the private enumeration used in the constructor. No equality of
the two Fin-indexing types or injectivity assumption is needed. -/
private theorem fourth_named_slot {C : Type*} [Fintype C]
    (labels : C → Finset (Key →₀ ℤ))
    (old : ∀ a j, mixedGridLabel labels a (.inr j) = 0)
    (r : Key →₀ ℤ) (hr : ∃ c, r ∈ labels c) (j : ℕ) : r (.inr j) = 0 := by
  obtain ⟨c,hit⟩ := hr
  let a := (mixedGridIndex labels).symm ⟨c,⟨r,hit⟩⟩
  have same : mixedGridLabel labels a = r := by
    change ((mixedGridIndex labels) ((mixedGridIndex labels).symm ⟨c,⟨r,hit⟩⟩)).2.1 = r
    rw [Equiv.apply_symm_apply]
  exact (congrArg (fun q : Key →₀ ℤ ↦ q (.inr j)) same).symm.trans (old a j)

section OldSlots
private theorem phase_ext {P : QuarticWeight n M} (p q : WeightCarrierTable P)
    (h : p.phase = q.phase) : p = q := by
  rcases p with ⟨f,u⟩
  rcases q with ⟨g,v⟩
  change f = g at h
  subst g
  rfl

private theorem same_carrier_table (base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (old newF : Key → M → ℝ) (freq nextF : Key → ℝ)
  (eq : ∀ j, newF (.inl j) = old (.inl j))
  (eq' : ∀ j, nextF (.inl j) = freq (.inl j))
    (T : Weight) (first : ∀ i j, T.label i (.inr j) = 0)
    (a : L) :
    WeightCarrierTable.integer T.weight T.label ((base.withMaterialPhases newF nextF).phase a) ((base.withMaterialPhases newF nextF).wavelength a) =
    WeightCarrierTable.integer T.weight T.label ((base.withMaterialPhases old freq).phase a) ((base.withMaterialPhases old freq).wavelength a) := by
  apply phase_ext
  funext i z
  change (∏ l ∈ (T.label i).support, Complex.exp (Complex.I *
    ((newF l ((base.chart a).symm z) / nextF l:ℝ):ℂ)) ^ (T.label i l)) =
    (∏ l ∈ (T.label i).support, Complex.exp (Complex.I *
    ((old l ((base.chart a).symm z) / freq l:ℝ):ℂ)) ^ (T.label i l))
  refine Finset.prod_congr rfl ?_
  intro l hl
  cases l with
  | inl j => rw [eq j,eq' j]
  | inr j => exact (Finsupp.mem_support_iff.mp hl (first i j)).elim

private theorem same_ordered_gram (base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (old newF : Key → M → ℝ) (freq nextF : Key → ℝ)
  (eq : ∀ j, newF (.inl j) = old (.inl j))
  (eq' : ∀ j, nextF (.inl j) = freq (.inl j))
    (P Q : Weight)
    (p : ∀ i j, P.label i (.inr j) = 0) (q : ∀ i j, Q.label i (.inr j) = 0)
    (a : L) (u v z : X) :
    let after := fun T : Weight ↦ T.carriers ((base.withMaterialPhases newF nextF).phase a) ((base.withMaterialPhases newF nextF).wavelength a)
    let before := fun T : Weight ↦ T.carriers ((base.withMaterialPhases old freq).phase a) ((base.withMaterialPhases old freq).wavelength a)
    physicalGramCoefficients (after P) (after Q) (base.chart a) z u v =
      physicalGramCoefficients (before P) (before Q) (base.chart a) z u v := by
  intro after before
  let read := fun (A : WeightCarrierTable P.weight) (B : WeightCarrierTable Q.weight) ↦
    let left := jointLeftVelocity (B := Q.weight) A (base.chart a) z u
    let right := jointRightVelocity (A := P.weight) B (base.chart a) z v
    trigGramCoefficients Finset.univ (jointVelocityLabels (before P) (before Q))
      (fun j ↦ (left j).1) (fun j ↦ (left j).2) (fun j ↦ (right j).1) (fun j ↦ (right j).2)
  exact congrArg₂ read (same_carrier_table base old newF freq nextF eq eq' P p a)
    (same_carrier_table base old newF freq nextF eq eq' Q q a)

/-- Freeze all three registered orders *before* buying any of the
new letters. The zero tensor is an equality on the original manifold,
not only an identity in a fixed observer or after projection. -/
theorem fourth_previous_seed (base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (old newF : Key → M → ℝ) (freq nextF : Key → ℝ)
  (eq : ∀ j, newF (.inl j) = old (.inl j))
  (eq' : ∀ j, nextF (.inl j) = freq (.inl j))
    (U V Z : Weight)
    (hu : ∀ i j, U.label i (.inr j) = 0) (hv : ∀ i j, V.label i (.inr j) = 0)
    (hz : ∀ i j, Z.label i (.inr j) = 0) :
    mixedFourthZeroTensor (base.withMaterialPhases newF nextF) U V Z = mixedFourthZeroTensor (base.withMaterialPhases old freq) U V Z ∧
    ((base.withMaterialPhases newF nextF).uses V ((base.withMaterialPhases newF nextF).forcing U U U 0) ↔ (base.withMaterialPhases old freq).uses V ((base.withMaterialPhases old freq).forcing U U U 0)) ∧
    ((base.withMaterialPhases newF nextF).uses Z ((base.withMaterialPhases newF nextF).forcing U V U 1) ↔ (base.withMaterialPhases old freq).uses Z ((base.withMaterialPhases old freq).forcing U V U 1)) := by
  have matchG := same_ordered_gram base old newF freq nextF eq eq'
  have two : (base.withMaterialPhases newF nextF).forcing U U U 0 = (base.withMaterialPhases old freq).forcing U U U 0 := by
    funext a u v z
    exact congrArg Neg.neg (matchG U U hu hu a u v z)
  have three : (base.withMaterialPhases newF nextF).forcing U V U 1 = (base.withMaterialPhases old freq).forcing U V U 1 := by
    funext a u v z
    exact congrArg Neg.neg (congrArg₂ (· + ·) (matchG U V hu hv a u v z)
      (matchG V U hv hu a u v z))
  have four : (base.withMaterialPhases newF nextF).forcing U V Z 2 = (base.withMaterialPhases old freq).forcing U V Z 2 := by
    funext a u v z
    exact congrArg Neg.neg (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (matchG U Z hu hz a u v z) (matchG Z U hz hu a u v z))
      (matchG V V hv hv a u v z))
  refine ⟨?_,?_,?_⟩
  · have same : mixedFourthZeroForm (base.withMaterialPhases newF nextF) U V Z = mixedFourthZeroForm (base.withMaterialPhases old freq) U V Z := by
      funext a z
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      have read (L' : Site) : mixedFourthZeroForm L' U V Z a z u v =
          (L'.forcing U V Z 2 a u v z).1 0 := by
        let k := fun T : Weight ↦ T.carriers (L'.phase a) (L'.wavelength a)
        exact (quarticIntegerBinary_apply (k U) (k V) (k Z) (L'.chart a) z u v 0 2).1
      rw [read (base.withMaterialPhases newF nextF),read (base.withMaterialPhases old freq),four]
    apply Subtype.ext
    funext x
    have witness : ∃ a, x ∈ (base.chart a).source := by
      obtain ⟨a,ha⟩ := base.atlas.part.exists_pos_of_mem (mem_univ x)
      exact ⟨a,base.atlas.subordinate a (subset_tsupport _ ha.ne')⟩
    let a := witness.choose
    exact congrArg (fun Q : L → X → ChartForm X ↦
      (maximalTensorReconstruct (base.chart a) (Q a) x).toLinearMap₁₂) same
  · have h := congrArg ((base.withMaterialPhases newF nextF).uses V) two
    exact ⟨Eq.mp h,Eq.mpr h⟩
  · have h := congrArg ((base.withMaterialPhases newF nextF).uses Z) three
    exact ⟨Eq.mp h,Eq.mpr h⟩
#print axioms fourth_previous_seed
end OldSlots

/-- Only the terminal, sampled charges are restricted to an interval.
Both the original smooth density after multiplication by the square
partition and the actual guard at the chosen centres are unchanged.
No smoothness of the clipping map is used. -/
def fourthPointRate (F u : ℝ) : ℝ := max 0 (min F u)

theorem fourthPointRate_bounds {F : ℝ} (fp : 0 ≤ F) (u : ℝ) :
    fourthPointRate F u ∈ Icc 0 F :=
  ⟨le_max_left _ _,max_le fp (min_le_left _ _)⟩

theorem fourth_masked_rate (f a : X → ℝ) (F : ℝ)
    (live : ∀ x ∈ tsupport a, f x ∈ Icc 0 F) :
    (fun x ↦ a x ^ 2 * fourthPointRate F (f x)) = (fun x ↦ a x ^ 2 * f x) ∧
    ∀ x r, freshRadialCenter a x r ^ 2 * fourthPointRate F (f x) =
      freshRadialCenter a x r ^ 2 * f x := by
  have eq (x : X) : a x ^ 2 * fourthPointRate F (f x) = a x ^ 2 * f x := by
    by_cases h : a x = 0
    · simp [h]
    have hr := live x (subset_tsupport a (show x ∈ Function.support a from h))
    rw [fourthPointRate,min_eq_right hr.2,max_eq_right hr.1]
  refine ⟨funext eq,?_⟩
  intro x r
  unfold freshRadialCenter
  split
  · exact eq x
  · simp

/-- Read the grid discrepancy on the very atoms used by the physical
fourth receiver. The normalized rule has its original mass restored once.
Clipping affects neither the weighted summand nor any observer derivative. -/
theorem fourth_same_rule_grid_charge {Θ V : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {sheets count slots : ℕ} {prob : Measure Θ} (law : Measure Θ) (massPos : 0 < law.real univ)
    (moment : Θ → V) (window : Set X) (cw : IsCompact window) (step d : Pos)
    (idx : Fin count ≃ Fin sheets × ↥(physicalLatticeSites window cw step))
    (Q : ∀ _q : Fin sheets, ∀ _u : ↥(physicalLatticeSites window cw step),
      PositiveMomentRule prob moment slots)
    (a : X → ℝ) (F : ℝ) (tab : Fin sheets → ℕ → X → ℝ) (q : ℕ)
    (live : ∀ t z, z ∈ tsupport a → tab t (q+1) z ∈ Icc 0 F)
    (flight : Fin sheets → X → Θ → X → ℝ)
    (continuum : X → ℝ) (x : X) (m : ℕ) (δ gain reserve : ℝ) :
    let terminal := fun s => tab s (q+1)
    let z := fun t : Fin count => physicalLatticeSite (step:ℝ) (idx t).2.val
    let rule := fun t : Fin count => Q (idx t).1 (idx t).2
    let jac := ((step:ℝ)/(d:ℝ))^n
    let atoms := fun t => meteredAtoms law massPos (Equiv.refl Θ) (rule t)
    let raw := fun t θ y => if a (z t) = 0 then 0 else flight (idx t).1 (z t) θ y
    let recorded := fun y => ∑ t, ∑ k,
      ((atoms t).weight k * (jac * (a (z t)^2 *
        fourthPointRate F (terminal (idx t).1 (z t))))) *
          raw t ((atoms t).point k) y
    let exactGrid := fun y => ∑ t, ∑ k,
      (law.real univ * (rule t).weight k) *
        (jac * (a (z t)^2 * terminal (idx t).1 (z t))) *
          flight (idx t).1 (z t) ((rule t).node k) y
    (∀ j ≤ m, ∃ fee : ℝ, δ^j *
      ‖iteratedFDeriv ℝ j (fun y => exactGrid y - continuum y) x‖ ≤ fee ∧
        |gain| * fee ≤ reserve) →
    recorded = exactGrid ∧
    ∀ j ≤ m, ∃ fee : ℝ, δ^j *
      ‖iteratedFDeriv ℝ j (fun y => recorded y - continuum y) x‖ ≤ fee ∧
        |gain| * fee ≤ reserve := by
  classical
  intro terminal z rule jac atoms raw recorded exactGrid grid
  have same : recorded = exactGrid := by
    funext y
    dsimp only [recorded,exactGrid]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun (k : Fin slots) _ => ?_
    change (law.real univ * (rule t).weight k) *
      (jac * (a (z t)^2 * fourthPointRate F (terminal (idx t).1 (z t)))) *
      (if a (z t) = 0 then 0 else flight (idx t).1 (z t) ((rule t).node k) y) =
      (law.real univ * (rule t).weight k) *
      (jac * (a (z t)^2 * terminal (idx t).1 (z t))) *
      flight (idx t).1 (z t) ((rule t).node k) y
    by_cases zero : a (z t) = 0
    · simp [zero]
    · rw [if_neg zero]
      exact congrArg (fun b => (law.real univ * (rule t).weight k) *
        (jac * b) * flight (idx t).1 (z t) ((rule t).node k) y)
        (congrFun (fourth_masked_rate (terminal (idx t).1) a F (live (idx t).1)).1 (z t))
  refine ⟨same,?_⟩
  intro j hj
  obtain ⟨fee,price,paid⟩ := grid j hj
  refine ⟨fee,?_,paid⟩
  cases j with
  | zero =>
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at price ⊢
    rw [same]
    exact price
  | succ j =>
    rw [same]
    exact price

#print axioms fourth_same_rule_grid_charge

theorem fourth_point_charge {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (atoms : OriginalAngularAtoms μ)
    {bound F jac : ℝ} (jp : 0 ≤ jac) (fp : 0 ≤ F) (mass : μ.real univ ≤ bound)
    (u : ℝ) (corr : T → ℝ) (box : ∀ t, corr t ∈ Icc 0 (3/2:ℝ)) :
    let bill := fun t ↦ fourthPointRate F u * corr t
    (∀ t, 0 ≤ bill t) ∧
    (∑ k, |atoms.weight k * (jac * bill (atoms.point k))|) ≤ jac*(bound*(F*(3/2))) := by
  intro bill
  have rb := fourthPointRate_bounds fp u
  have pay (t : T) : 0 ≤ bill t := mul_nonneg rb.1 (box t).1
  refine ⟨pay,?_⟩
  calc
    _ ≤ ∑ k, atoms.weight k * (jac * (F*(3/2))) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have pn := (atoms.positive k).le
      rw [abs_of_nonneg (mul_nonneg pn (mul_nonneg jp (pay _)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul rb.2 (box _).2 (box _).1 fp) jp) pn
    _ = jac*(μ.real univ*(F*(3/2))) := by rw [←Finset.sum_mul,atoms.mass]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right mass (by positivity)) jp

open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06

/-- The cost of movement is fixed before the required tolerance is
known. Shrinking the threshold once, *without changing the table*,
buys both orders of that same sample. The continuous, lattice and tail
bounds are distinct inputs and are charged on their actual domains. -/
theorem fourth_shared_selection (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m stage cap rank : ℕ) (budget rate rawCost bound F cutoff high low picard : ℝ)
    (hr : 0 < rate) (rp : 0 ≤ rawCost) (bp : 0 ≤ bound) (fp : 0 ≤ F)
    (cg : 0 ≤ cutoff) (hi : 0 ≤ high) (lo : 0 ≤ low) (pi₀ : 0 ≤ picard) :
    let cloud := bound*(F*(3/2))
    ∃ sampleFee ≥ (0:ℝ), ∀ tol old : Pos, ∃ paid : Pos, (paid:ℝ) ≤ old ∧
    ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A → base.amplitude ≤ (paid:ℝ) →
    ∀ (other : Key → M → ℝ) (later : Key → ℝ) (U : Weight),
    let orig := base.withMaterialPhases other later
    (∀ i j, U.label i (.inr j) = 0) →
    ∀ {S₂ S₃ : Type*} [Fintype S₂] [Fintype S₃]
      (G₂ : RegisteredGridSpectrum orig U U U 0 S₂) (U₂ : Weight),
    (∀ i, ∃ c, U₂.label i ∈ G₂.labels c) →
    ∀ (G₃ : RegisteredGridSpectrum orig U U₂ U 1 S₃) (U₃ : Weight),
    (∀ i, ∃ c, U₃.label i ∈ G₃.labels c) →
    let seed₀ := mixedFourthZeroTensor orig U U₂ U₃
    ∀ (step d w : Pos), (step:ℝ) ≤ d → (d:ℝ) ≤ w → (w:ℝ) ≤ 1 → ∀ (wb : Pos),
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X)
      (mask : I → M → ℝ) (O : I → Set X),
    let h := base.amplitude
    let gain := (h^(blockExponent stage))^(-3:ℝ) * h^(-(blockExponent stage/32))
    let tail := (rank:ℝ)*cloud*cutoff*h^(1/8:ℝ)
    let tailFee := (rank:ℝ)*(h^(1/40:ℝ)*cloud)*cutoff*h^(1/8:ℝ)
    let reserve := high*h^(9/8:ℝ) + low*h^(1/8+1/40:ℝ)
    let integralFee := picard*h^(1/8+1/40:ℝ)
    let δ : Pos := ⟨base.δ, Real.rpow_pos_of_pos base.positive _⟩
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (materialPhysicalBump (e i) (center i) (freshObserverWidth wb))
    (∀ i, Metric.closedBall (center i) (16*(wb:ℝ)) ⊆ (e i).target) →
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) wb))).card ≤ cap) →
    (∀ i, tsupport (mask i) ⊆ tsupport (materialPhysicalBump (e i) (center i) wb)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    ∀ {angle : I → Type*} [∀ i, MeasurableSpace (angle i)] {law : ∀ i, Measure (angle i)}
      {count : I → ℕ} (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
      (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial base)
      (window : I → Set X) (cw : ∀ i, IsCompact (window i))
      (sheets : I → ℕ) (boundS : ∀ i, sheets i ≤ rank)
      (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
      (r : ℝ) (f : ∀ i, Fin (sheets i) → X → ℝ) (correct : ∀ i, Fin (count i) → angle i → ℝ)
      (H : I → Demand) (continuum : I → Fin n → Fin n → X → ℝ)
      (raw : ∀ i t, Fin (atoms i t).count → Fin n → Fin n → X → ℝ)
      (C₃ : Weight),
    let part := fun i => materialChartPart (e i) (mask i)
    let jac := ((step:ℝ)/(d:ℝ))^n
    let z₀ := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let intensity := fun i t θ => fourthPointRate F (f i (idx i t).1 (z₀ i t))*correct i t θ
    let α := fun i t => freshRadialCenter (part i) (z₀ i t) r
    let mass := fun i t k => (atoms i t).weight k *
      (jac * ((part i (z₀ i t))^2 * intensity i t ((atoms i t).point k)))
    let V := fun i t => (atoms i t).positions
      (selectedSitePrimary Z (fun _ _ => jac) α intensity i t)
    let bill := fun i t θ => gain * intensity i t θ
    let W := secondary (selectedSiteRegister atoms Z (fun _ _ => jac) α bill (d:ℝ))
    let phase := selectedSitePhases atoms Z α (other ∘ Sum.swap) ∘ Sum.swap
    let clock := selectedSiteWaves atoms (d:ℝ) (later ∘ Sum.swap) ∘ Sum.swap
    let site := base.withMaterialPhases phase clock
    let prim := fun i t => selectedSitePrimary Z (fun _ _ => jac) α bill i t
    let sample := fun a y u v => ∑ i, ∑ t, (atoms i t).diagonal (prim i t) (base.chart a) y u v
    let physical := fun a y u v => gain * (∑ i, chartTensorField (base.chart a) (H i) y u v)
    let err := (tol:ℝ)*h^(1/8:ℝ)
    (δ:ℝ) ≤ d → (∀ i, (law i).real univ ≤ bound) →
    (∀ i t θ, correct i t θ ∈ Icc (0:ℝ) (3/2)) →
    (∀ i s, ∀ z ∈ tsupport (part i), f i s z ∈ Icc (0:ℝ) F) →
    (∀ i, ForcingJet (guardDepth n stage (m+3)) w univ univ (part i) budget) →
    (∀ i p, p ∈ tsupport (mask i) → ∀ a l,
      ForcingJet (m+3) w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tail ∧
      ∀ t k, ForcingJet (m+3) d (O i) {e i p} (raw i t k a l)
        (rawCost*Real.exp (-rate*‖primaryOffset (z₀ i t) d (e i p)‖^2))) →
    ∀ (_ : MixedPrimaryCover site U), U.weight.mean = 0 →
    site.uses C₃ (site.forcing U W U 1) →
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) r) →
    (∀ i, O i ⊆ (e i).target) →
    (∀ i, ContDiffOn ℝ ∞ (chartTensorField (e i) (H i)) (O i)) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a l,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*(continuum i a l y -
        chartTensorField (e i) (H i) y (b a) (b l))) integralFee ∧
      ∀ j ≤ m, ∃ fee : ℝ, (δ:ℝ)^j *
        ‖iteratedFDeriv ℝ j (fun y => (∑ t, ∑ k, mass i t k*raw i t k a l y) -
          continuum i a l y) (e i p)‖ ≤ fee ∧ |gain| * fee ≤ reserve) →
    let quad := fun a u v y ↦ sample a y u v
    let seed := mixedFourthZeroTensor site U U₂ U₃
    let T := mixedFourthZeroTensor site U (U₂.appendModes W) (U₃.appendModes C₃)
    seed = seed₀ ∧
    (∀ depth : ℕ,
      (∀ a z, z ∈ orig.obs a → ∃ O' : Set X, IsOpen O' ∧ z ∈ O' ∧
        O' ⊆ (orig.chart a).target ∧ ForcingJet (quarticFeedbackSourceOrder m depth 2) w
          O' {z} (gain⁻¹ • chartTensorField (orig.chart a) seed₀.val) 1) →
      ∀ a z, z ∈ site.obs a → ∃ O' : Set X, IsOpen O' ∧ z ∈ O' ∧
        O' ⊆ (site.chart a).target ∧ ForcingJet (m+3) δ O' {z}
          (gain⁻¹ • chartTensorField (site.chart a) seed.val) 1) ∧
    (site.uses U₂ (site.forcing U U U 0) ↔ orig.uses U₂ (orig.forcing U U U 0)) ∧
    (site.uses U₃ (site.forcing U U₂ U 1) ↔ orig.uses U₃ (orig.forcing U U₂ U 1)) ∧
    (∀ i t θ, 0 ≤ intensity i t θ) ∧
    (∀ i s, (fun x ↦ part i x ^ 2 * fourthPointRate F (f i s x)) =
      (fun x ↦ part i x ^ 2 * f i s x)) ∧
    (∀ i t θ, α i t ^ 2 * bill i t θ =
      α i t ^ 2 * (gain * (f i (idx i t).1 (z₀ i t) * correct i t θ))) ∧
    (∀ a z, z ∈ (site.chart a).target → ∀ u v,
      chartTensorField (site.chart a) T.val z u v =
        chartTensorField (site.chart a) seed.val z u v - quad a u v z) ∧
    (∀ a z, z ∈ site.obs a → ∀ u v,
      ForcingJet (m+3) δ (site.chart a).target {z} (quad a u v)
        (sampleFee*gain*h^(-(0:ℝ))*‖u‖*‖v‖)) ∧
    (0 ≤ err ∧ err ≤ (tol:ℝ)*site.amplitude^(1/8:ℝ)) ∧
    ∀ a z, z ∈ site.obs a → ∀ u v,
      ForcingJet m δ (site.chart a).target {z}
        (fun y ↦ physical a y u v - quad a u v y) (err*‖u‖*‖v‖) := by
  intro cloud
  have cp : 0 ≤ cloud := by dsimp only [cloud]; positivity
  obtain ⟨sampleFee,hfee,movement⟩ := selected_appended_motion_at A body closed inside
    m stage rank cap budget rate rawCost cutoff cloud hr rp cg cp
  refine ⟨sampleFee,hfee,?_⟩
  intro tol old
  obtain ⟨limit,lp,release⟩ := selected_appended_halo_release A body closed inside
    m stage cap rank cloud cutoff high low picard (tol:ℝ) cp cg hi lo pi₀ tol.property
  refine ⟨⟨min (old:ℝ) limit,lt_min old.property lp⟩,min_le_left _ _,?_⟩
  intro base eqA tiny other later U orig first S₂ S₃ _ _ G₂ U₂ two G₃ U₃ three seed₀
    step d w fine small hw wb I _ owner center mask O h gain tail tailFee
    reserve integralFee δ e b K outer overlap narrow bodyK op angle _ law count atoms Z window cw
    sheets boundS idx r f correct H continuum raw C₃ part jac z₀ intensity α
    mass V bill W phase clock site prim sample physical err ds massLe good live pre motion
    cover u0 uses names safe target regular off charge quad seed T
  have second : ∀ i j, U₂.label i (.inr j) = 0 :=
    fun i ↦ fourth_named_slot G₂.labels (selected_quadratic_old orig U first G₂) _ (two i)
  have third : ∀ i j, U₃.label i (.inr j) = 0 :=
    fun i ↦ fourth_named_slot G₃.labels (selected_cubic_old orig U U₂ first second G₃) _ (three i)
  obtain ⟨fixedSeed,qOld,cOld⟩ := fourth_previous_seed base other phase later clock
    (fun _ ↦ rfl) (fun _ ↦ rfl) U U₂ U₃ first second third
  have hj : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  have paid (i : I) (t : Fin (count i)) := fourth_point_charge (atoms i t) hj fp
    (massLe i) (f i (idx i t).1 (z₀ i t)) (correct i t) (good i t)
  have nonneg : ∀ i t θ, 0 ≤ intensity i t θ := fun i t ↦ (paid i t).1
  have incl (i : I) : tsupport (mask i) ⊆ K i :=
    (narrow i).trans (selected_halo_support (e i) (center i) wb (outer i)).1
  have tiny₀ : base.amplitude ≤ limit := tiny.trans (min_le_right (old:ℝ) limit)
  obtain ⟨eq,price⟩ := release base eqA tiny₀ w hw wb owner center mask O outer overlap narrow
    bodyK op atoms Z z₀ r d jac intensity H continuum raw other later U U₂ U₃ C₃
    ds small hj nonneg cover u0 first second uses names safe target regular off charge
  refine ⟨fixedSeed,?_,qOld,cOld,nonneg,fun i s ↦ (fourth_masked_rate _ _ _ (live i s)).1,?_,
    fun a z hz u v ↦ eq a z u v hz,?_,?_,fun a z hz u v ↦ (price a z hz u v).1⟩
  · intro depth original a z hz
    obtain ⟨O',opened,here,inc,source⟩ := original a z hz
    have keep : seed = seed₀ := fixedSeed
    rw [keep]
    refine ⟨O',opened,here,inc,source.smooth,source.smooth.of_le (by simp),source.budget.2.1,?_⟩
    intro k hk x hx
    have ok : k ≤ quarticFeedbackSourceOrder m depth 2 := by
      rw [(quarticFeedbackSourceOrder_values m depth).2.2]
      omega
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ δ.property.le (ds.trans small) k)
      (norm_nonneg (iteratedFDeriv ℝ k
        (gain⁻¹ • chartTensorField (orig.chart a) seed₀.val) x))).trans
      (source.budget.2.2 k ok x hx)
  · intro i t θ
    have keep := (fourth_masked_rate _ _ _ (live i (idx i t).1)).2 (z₀ i t) r
    change α i t ^ 2 * (gain * (fourthPointRate F (f i (idx i t).1 (z₀ i t)) *
      correct i t θ)) = _
    change α i t ^ 2 * fourthPointRate F (f i (idx i t).1 (z₀ i t)) =
      α i t ^ 2 * f i (idx i t).1 (z₀ i t) at keep
    calc
      _ = gain*((α i t ^ 2 * fourthPointRate F (f i (idx i t).1 (z₀ i t))) * correct i t θ) := by ring
      _ = _ := by rw [keep]; ring
  · refine movement base eqA step d w fine small hw wb owner center mask O 0 ds le_rfl
      (by norm_num) overlap narrow (fun i ↦ (incl i).trans (bodyK i)) op atoms Z
      window cw sheets boundS idx r intensity raw nonneg names safe pre ?_ ?_
    · intro i t
      rw [neg_zero,Real.rpow_zero,one_mul]
      exact (paid i t).2
    · exact fun i p hp ↦ ⟨(charge i p (incl i hp)).1,motion i p hp⟩
  · exact ⟨mul_nonneg tol.property.le (Real.rpow_nonneg base.positive.le _),le_rfl⟩
#print axioms fourth_masked_rate
#print axioms fourth_point_charge
#print axioms fourth_shared_selection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
