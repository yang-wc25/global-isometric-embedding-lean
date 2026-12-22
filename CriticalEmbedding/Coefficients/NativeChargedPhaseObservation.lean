import CriticalEmbedding.Coefficients.NativeChargedGridMeanAndCount

/-!
# Charged Phase Observation & Whole Cell Words

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

section ChargedPhaseObservation

variable {U : MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {cover : MixedPrimaryCover layoutSite U} {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}

/-- Read the selected node in its measured chart. The other register entries keep
their previously installed scalar on this observer. -/
def chargedObservedPhase {k : ℕ} (charts : L → OpenPartialHomeomorph M Model)
    (geometry : Fin k → L × Model × StrongDual ℝ Model) (other : (ℕ⊕ℕ)→M→ℝ)
    (ob : OpenPartialHomeomorph M Model) : (ℕ⊕ℕ)→Model→ℝ
  | .inl j => if h:j<k then
      fun z => (geometry ⟨j,h⟩).2.2 ((charts (geometry ⟨j,h⟩).1) (ob.symm z) - (geometry ⟨j,h⟩).2.1)
    else other (.inl j) ∘ (ob.symm:Model→M)
  | .inr j => other (.inr j) ∘ (ob.symm:Model→M)

def chargedObservedFrequency {k : ℕ} (charts : L → OpenPartialHomeomorph M Model)
    (geometry : Fin k → L × Model × StrongDual ℝ Model) (other : (ℕ⊕ℕ)→M→ℝ)
    (ob : OpenPartialHomeomorph M Model) (z : Model) : (ℕ⊕ℕ)→StrongDual ℝ Model
  | .inl j => if h:j<k then (geometry ⟨j,h⟩).2.2.comp
      (fderiv ℝ (((charts (geometry ⟨j,h⟩).1):M→Model) ∘ (ob.symm:Model→M)) z)
    else fderiv ℝ (other (.inl j) ∘ (ob.symm:Model→M)) z
  | .inr j => fderiv ℝ (other (.inr j) ∘ (ob.symm:Model→M)) z

/-- Both the complex carrier and the rescaled covector used by the physical inverse
come from the same selected node for every primary letter in the actual integer word. -/
theorem ChargedPhaseLayout.material_word {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {q₁ : ℕ} (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ) (d : ℝ) (o : L) (m : (ℕ⊕ℕ)→₀ℤ)
    {z : Model} (hz : z∈(site.chart o).target)
    (active : ∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
      (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) :
    let ob := site.chart o
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let ψ := chargedObservedPhase site.chart geometry other ob
    let ξ := chargedObservedFrequency site.chart geometry other ob z
    ∀(patch:MaterialWordPatch installed tensor o F₁ q₁) (O:Set Model) (w:ℝ),
      let word := patch.cell m O
      (word.carrier =ᶠ[𝓝 z] materialIntegerPhase m ψ wave) ∧
      (∀k:ℕ,iteratedFDeriv ℝ k word.carrier z =
        iteratedFDeriv ℝ k (materialIntegerPhase m ψ wave) z) ∧
      word.xi w z=∑l∈m.support, ((m l:ℝ)*(w/wave l)) • ξ l := by
  classical
  intro ob wave installed ψ ξ patch O w word
  have letter (l:ℕ⊕ℕ) (mem:l∈m.support) :
      (installed.phase o l =ᶠ[𝓝 z] ψ l) ∧ fderiv ℝ (installed.phase o l) z=ξ l := by
    cases l with
    | inl j =>
        by_cases hj:j<U.weight.count
        · let a : Fin U.weight.count := ⟨j,hj⟩
          have source := (layout a).1
          have live := active a mem
          have germ := layout.observer_germ other a ob hz live
          have deriv := layout.observer_covector other a o hz live
          constructor
          · change chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
              chargedObservedPhase site.chart geometry other ob (.inl j)
            simpa only [chargedObservedPhase,dif_pos hj,source] using germ
          · change fderiv ℝ (chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M)) z =
              chargedObservedFrequency site.chart geometry other ob z (.inl j)
            simpa only [chargedObservedFrequency,dif_pos hj,source] using deriv
        · change (chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
              chargedObservedPhase site.chart geometry other ob (.inl j)) ∧
            fderiv ℝ (chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M)) z =
              chargedObservedFrequency site.chart geometry other ob z (.inl j)
          constructor
          · simpa only [chargedPhaseRegister,chargedObservedPhase,dif_neg hj] using
              (Filter.EventuallyEq.rfl : (other (.inl j) ∘ (ob.symm:Model→M)) =ᶠ[𝓝 z] _)
          · simp only [chargedPhaseRegister,chargedObservedFrequency,dif_neg hj]
    | inr j => exact ⟨Filter.EventuallyEq.rfl,rfl⟩
  have same := materialIntegerPhase_germ_of_local_phases m (installed.phase o) ψ wave
    (fun l hl => (letter l hl).1)
  refine ⟨same,fun k => (same.iteratedFDeriv ℝ k).eq_of_nhds,?_⟩
  change (∑l∈m.support, ((m l:ℝ)*(w/wave l)) • fderiv ℝ (installed.phase o l) z) = _
  exact Finset.sum_congr rfl fun l hl => congrArg (fun a : StrongDual ℝ Model =>
    ((m l:ℝ)*(w/wave l)) • a) (letter l hl).2

/-- Every named primary in an admissible integer word comes from its own physical
body at the observer point. The bound is the original integer multiplicity bound. -/
theorem charged_primary_word_support {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover : MixedPrimaryCover layoutSite U) (chart : L→OpenPartialHomeomorph M Model)
    (o : L) (z : Model) (degree : ℕ) (m : (ℕ⊕ℕ)→₀ℤ)
    (word : m∈integerPrimaryWords (integerObservedPrimaries chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree) :
    (∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
      (chart o).symm z∈(chart (cover.source a)).symm '' cover.body a) ∧
    (∑l∈m.support, |(m l:ℝ)|)≤(degree:ℝ) := by
  classical
  obtain ⟨inside,mass⟩ := integerPrimaryWords_support_mass word
  refine ⟨?_,mass⟩
  intro a ha
  obtain ⟨b,hb,eqn⟩ := Finset.mem_image.mp (inside ha)
  have eqv : b=a := Fin.ext (Sum.inl.inj eqn)
  subst b
  exact (Finset.mem_filter.mp hb).2

/-- The oriented label of any localized physical forcing carries the same letters
and total integer order, including the second and third feedback tables. -/
theorem charged_patch_word_support {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover : MixedPrimaryCover layoutSite U) (chart : L→OpenPartialHomeomorph M Model)
    (o : L) (z : Model) (degree : ℕ) (O : Set Model)
    (f : Model→(((ℕ⊕ℕ)→₀ℤ)→₀ℝ) × (((ℕ⊕ℕ)→₀ℤ)→₀ℝ)) (m : (ℕ⊕ℕ)→₀ℤ)
    (seen : m∈integerPatchActive (integerObservedPrimaries chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree O f) :
    (∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
      (chart o).symm z∈(chart (cover.source a)).symm '' cover.body a) ∧
    (∑l∈m.support, |(m l:ℝ)|)≤(degree:ℝ) :=
  charged_primary_word_support cover chart o z degree m (integerPatchActive_subset _ _ _ _ seen)

/-- The first folded physical table already enforces the simultaneous source bodies
of every primary in either nonzero sign of its actual row. -/
theorem charged_first_gram_word_support {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover : MixedPrimaryCover layoutSite U)
    (named : ∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (o : L) (z u v : Model) (m : (ℕ⊕ℕ)→₀ℤ) :
    let ob := layoutSite.chart o
    let prim := U.carriers (layoutSite.phase o) (layoutSite.wavelength o)
    let f := -(physicalGramCoefficients prim prim ob z u v)
    (f.1 m+f.1 (-m)≠0 ∨ f.2 m-f.2 (-m)≠0) →
      (∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
        ob.symm z∈(layoutSite.chart (cover.source a)).symm '' cover.body a) ∧
      (∑l∈m.support, |(m l:ℝ)|)≤2 := by
  classical
  intro ob prim f seen
  let P : Finset (ℕ⊕ℕ) := integerObservedPrimaries layoutSite.chart cover.source cover.body (fun a=>Sum.inl a.val) o z
  have letter (a:Fin U.weight.count) : prim.label a=Finsupp.single (Sum.inl a.val) 1 ∨
      prim.label a=Finsupp.single (Sum.inl a.val) (-1) := Or.inl (named a)
  have atPoint (t:Model) : IntegerVelocityWordsAt prim P 1 ob z t :=
    integerPrimaryVelocity_of_placements prim layoutSite.chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z t cover.realBody cover.imagBody letter
  have onTable : IntegerTableOn P 2 f :=
    (physicalGram_integerTableOn prim prim P 1 1 ob z u v (atPoint u) (atPoint v)).neg
  have member : m∈integerPrimaryWords P 2 := by
    by_contra hm
    have minus : -m∉integerPrimaryWords P 2 := fun h => hm (by simpa only [neg_neg] using integerPrimaryWords_neg h)
    obtain ⟨c,s⟩ := onTable m hm
    obtain ⟨nc,ns⟩ := onTable (-m) minus
    rcases seen with h | h <;> simp [c,s,nc,ns] at h
  simpa only [Nat.cast_ofNat] using charged_primary_word_support cover layoutSite.chart o z 2 m member

theorem ReachedGaussianPartition.chargedGridPhaseData_norm (order : ℕ) (step:{t:ℝ//0<t}) (d:ℝ)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (rate value:ℝ) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    ∀a,‖(E₀.chargedGridPhaseData R order step d atoms a).2.2‖≤value := by
  intro a
  let layout:=Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let node := (Fintype.equivFin layout).symm a
  let i:=node.1.1
  let pick:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
  let c:=physicalLatticeSite (step:ℝ) pick.2.val
  let θ:=(atoms i node.1.2).point node.2.2
  have inDomain : c∈(E₀.equation R i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp pick.2.property
  have receipt := (R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value (early i) pick.1 θ ⟨c,inDomain⟩ d
  change ‖(((E₀.gaussian R order i).menu pick.1).mark θ (d,c)).frequency‖≤value
  exact (le_max_left _ _).trans receipt.2

/-- The two phase prices in the material inverse use the actual sampled frequency cap
and the prepaid atlas overlap. The determinant floor is compared with the receiver width. -/
theorem ChargedPhaseLayout.word_phase_prices (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ) (d:ℝ) (o:L) {z:Model}
    (observed:z∈site.obs o) (m:(ℕ⊕ℕ)→₀ℤ) (degree N:ℕ)
    (admissible:m∈integerPrimaryWords (integerObservedPrimaries site.chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree) (value:ℝ) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (ell Δ:ℝ) (positive:0≤ell) (small:ell≤1) (buffer:ell≤Δ) :
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) (chargedWaveRegister U.weight.count d later)
    ∀l∈m.support, ContDiffAt ℝ ∞ (installed.phase o l) z ∧
      ‖fderiv ℝ (installed.phase o l) z‖≤value*T ∧
      ∀k,1≤k→ k≤N→ ell^k*‖iteratedFDeriv ℝ (k+1) (installed.phase o l) z‖≤(value*T^(N+1))*Δ := by
  classical
  intro T installed l hl
  have inRegister:=(integerPrimaryWords_support_mass admissible).1 hl
  obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp inRegister
  subst l
  have p:=layout.phase_price other a o z observed (Finset.mem_filter.mp ha).2 N
  have chart:=site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  have oneT:1≤T:=chart.1
  have T₀:0≤T:=zero_le_one.trans oneT
  have v₀:0≤value:=(norm_nonneg _).trans (bounded a)
  have first:=p.2 1 le_rfl (by omega)
  rw [norm_iteratedFDeriv_one,pow_one] at first
  refine ⟨p.1,first.trans (mul_le_mul_of_nonneg_right (bounded a) T₀),?_⟩
  intro k one enough
  have row:=p.2 (k+1) (by omega) (by omega)
  have amount : ell^k≤Δ :=
    (by simpa only [pow_one] using pow_le_pow_of_le_one positive small one : ell^k≤ell).trans buffer
  have cap : ‖iteratedFDeriv ℝ (k+1) (installed.phase o (.inl a.val)) z‖≤value*T^(N+1) :=
    row.trans (mul_le_mul (bounded a) (pow_le_pow_right₀ oneT (by omega)) (pow_nonneg T₀ _) v₀)
  exact (mul_le_mul amount cap (norm_nonneg _) (positive.trans buffer)).trans_eq (mul_comm _ _)

/-- On one selected band the normalized physical pencil has exactly one factor
of the receiver/source wavelength ratio in each row of the original determinant. -/
theorem ChargedPhaseLayout.band_word_determinant {F₁ BIdx : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [Fintype BIdx] [DecidableEq BIdx] {q₁ : ℕ} (layout : ChargedPhaseLayout cover src geometry)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (kernel : Module.Basis BIdx ℝ F₁)
    (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ) (d : ℝ) (o : L) {z : Model}
    (hz:z∈(site.chart o).target) (m:(ℕ⊕ℕ)→₀ℤ) (degree:ℕ)
    (admissible:m∈integerPrimaryWords (integerObservedPrimaries site.chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree) :
    let ob:=site.chart o
    let wave:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
    let V:=∑l∈m.support,(m l:ℝ) • chargedObservedFrequency site.chart geometry other ob z l
    ∀(patch:MaterialWordPatch installed tensor o F₁ q₁) (O:Set Model) (w:ℝ),
      let word:=patch.cell m O
      word.xi w z=(w/d^2) • V ∧
        word.kernelDet tensor dual kernel w z=|w/d^2|^(Fintype.card BIdx)*
          |Matrix.det (fun i l=>coordinatePencilOperator tensor V (ContinuousLinearMap.id ℝ S)
             (dual l) (patch.kernel.inclusion z (kernel i)))| := by
  classical
  intro ob wave installed V patch O w word
  obtain ⟨active,_⟩:=charged_primary_word_support cover site.chart o z degree m admissible
  have frequency:=(layout.material_word (tensor:=tensor) other later d o m hz active patch O w).2.2
  have inRegister:=(integerPrimaryWords_support_mass admissible).1
  have scaled : word.xi w z=(w/d^2) • V := by
    rw [frequency]
    change _ = (w/d^2) • ∑l∈m.support,(m l:ℝ) • _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨a,_,equal⟩:=Finset.mem_image.mp (inRegister hl)
    have live : chargedWaveRegister U.weight.count d later l = d^2 := by
      rw [←equal]
      simp only [chargedWaveRegister,if_pos a.isLt]
    rw [live,smul_smul,mul_comm]
    dsimp only [ob]
  refine ⟨scaled,?_⟩
  let A : Matrix BIdx BIdx ℝ := fun i l=>coordinatePencilOperator tensor V (ContinuousLinearMap.id ℝ S)
    (dual l) (patch.kernel.inclusion z (kernel i))
  have matrix : (fun i l=>coordinatePencilOperator tensor (word.xi w z) (ContinuousLinearMap.id ℝ S)
      (dual l) (word.kernel.inclusion z (kernel i)) : Matrix BIdx BIdx ℝ)=(w/d^2) • A := by
    rw [scaled]
    ext i l
    rfl
  change |Matrix.det _|=|w/d^2|^Fintype.card BIdx*|Matrix.det A|
  simp only [matrix,Matrix.det_smul,smul_eq_mul,abs_mul,abs_pow]

/-- The support of the physical amplitude stays in the inner part of the original
flight room.  The outer ball is available for extending one phase per lattice mark. -/
theorem ReachedGaussianPartition.charged_flight_phase_balls
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (i:↥E₀.labels)
    (flight:(R i.val).radius=32*(w:ℝ)) :
    let e:=site.chart (owner i.val)
    let x:=(R i.val).center
    Metric.closedBall x (8*(w:ℝ))⊆(E₀.equation R i).domain∩e.target ∧
      ∀y∈tsupport (E₀.amplitude R i),y∈e.source ∧ dist (e y) x≤4*(w:ℝ) := by
  intro e x
  obtain ⟨hw,_,inside,_,_,support,_⟩:=bumps
  have outer:Metric.closedBall x (8*(w:ℝ))⊆(E₀.equation R i).domain∩e.target:=by
    intro z hz
    have hdist:=Metric.mem_closedBall.mp hz
    have nearPoint:dist z x<(R i.val).radius:=by rw [flight];linarith [w.property]
    have live:z∈Metric.ball (R i.val).center (R i.val).radius:=Metric.mem_ball.mpr nearPoint
    exact ⟨live,(R i.val).normal.inside ((R i.val).packet.inDomain ((R i.val).subset live))⟩
  refine ⟨outer,?_⟩
  intro y hy
  have hit:y∈tsupport (materialPhysicalBump e x w):=by
    rw [←support i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact hy
  exact materialPhysicalBump_support_read e x w ((inside i).trans inter_subset_right) hit

/-- A single global phase for a lattice mark, extended from the entire outer
flight ball of its original chart.  The compact Gaussian packet keeps its original
center even when it differs from the center of this chart ball. -/
def ReachedGaussianPartition.chargedFlightPhase
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (i:↥E₀.labels)
    (flight:(R i.val).radius=32*(w:ℝ)) (c:Model) (ξ:StrongDual ℝ Model) : LocalMaterialPhase n M where
  chart:=site.chart (owner i.val)
  smoothChart:=original_mixed_chart_maximal (site:=site) (owner i.val)
  domain:=(site.chart (owner i.val)).target
  openDomain:=(site.chart (owner i.val)).open_target
  inChart:=Subset.rfl
  body:=Metric.closedBall (R i.val).center (8*(w:ℝ))
  compactBody:=isCompact_closedBall _ _
  bodyIn:=(E₀.charged_flight_phase_balls R w bumps i flight).1.trans inter_subset_right
  phase:=GaussianPrimary.phase ξ c
  regular:=(ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- Reuse the original real and imaginary positions, profiles, price, wavelength
and small material body. The new global phase reads the elected frequency across
the outer flight ball, for every observer and every point in that ball. -/
theorem ReachedGaussianPartition.sampled_on_charged_flight
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (i:↥E₀.labels)
    (flight:(R i.val).radius=32*(w:ℝ)) (K:Set Model) (g₁ g₂:M→PacketTarget) (φ:Model→ℝ) (lam₀:ℝ) (N:ℕ)
    (old:SampledGaussianMaterial (site.chart (owner i.val)) K g₁ g₂ φ lam₀ N)
    (supported:(site.chart (owner i.val)).symm '' K⊆tsupport (E₀.amplitude R i)) :
    let e:=site.chart (owner i.val)
    let loc:=E₀.chargedFlightPhase R w bumps i flight old.center old.frequency
    let extn:=extendMaterialPhase loc
    ∃newData:SampledGaussianMaterial e K g₁ g₂ (extn.phase ∘ (e.symm:Model→M)) lam₀ N,
      newData.center=old.center ∧ newData.frequency=old.frequency ∧
      newData.spatial=old.spatial ∧ newData.profile=old.profile ∧
      newData.realShape=old.realShape ∧ newData.imagShape=old.imagShape ∧
      ∀(ob:OpenPartialHomeomorph M Model) (z:Model),z∈ob.target → ob.symm z∈e.source →
        dist (e (ob.symm z)) (R i.val).center≤8*(w:ℝ) →
        extn.phase ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
          fun y=>old.frequency (e (ob.symm y)-old.center) := by
  intro e loc extn
  have inner:=E₀.charged_flight_phase_balls R w bumps i flight
  have inBall:K⊆loc.body:=by
    intro y hy
    have target:y∈e.target:=old.target (old.marked hy)
    have hit:=inner.2 (e.symm y) (supported (Set.mem_image_of_mem _ hy))
    have small:dist y (R i.val).center≤4*(w:ℝ):=by simpa only [e,(site.chart (owner i.val)).right_inv target] using hit.2
    exact Metric.mem_closedBall.mpr (small.trans (by linarith [w.property]))
  let newData:SampledGaussianMaterial e K g₁ g₂ (extn.phase ∘ (e.symm:Model→M)) lam₀ N:=
    { center:=old.center, frequency:=old.frequency, spatial:=old.spatial, width:=old.width
      realShape:=old.realShape, imagShape:=old.imagShape
      native:=old.native∩extn.buffer, normalized:=old.normalized
      openNative:=old.openNative.inter extn.openBuffer, openNormalized:=old.openNormalized
      marked:=fun _ hy=>⟨old.marked hy,extn.bodyIn (inBall hy)⟩
      target:=fun _ hy=>old.target hy.1, maps:=fun _ hy=>old.maps hy.1
      phase:=fun y hy=>extn.agrees hy.2
      realPosition:=fun y hy=>old.realPosition hy.1, imagPosition:=fun y hy=>old.imagPosition hy.1
      profile:=old.profile, realJets:=old.realJets, imagJets:=old.imagJets }
  refine ⟨newData,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro ob z visible src bound
  exact (extn.observed_germ ob visible src (Metric.mem_closedBall.mpr bound)).symm

/-- Both points can lie in the larger palette window, including an endpoint
outside the current physical support. Its coordinate diameter is still at most
twice the original mesh times a dimension constant. -/
theorem original_charged_palette_center_radius (installed:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (origins:L→Model) (b:{v:ℝ//0<v}) (i:L) (m:Fin n→ℤ) {p:Model}
    (hp:p∈nativeGridPaletteWindow installed origins b i m) :
    dist p (nativeGridCenter (origins i) b m)≤(n+1:ℝ)*(b:ℝ) := by
  let e:=installed.chart i
  let c:=nativeGridCenter (origins i) b m
  let v:=nativeChart e c b (e.symm p)
  have q (j:Fin n):|v j|≤1:=(hp.2.2 j).le
  have sq:‖v‖^2≤(n:ℝ):=by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑j:Fin n,‖v j‖^2 ≤ ∑_j:Fin n,(1:ℝ)^2:=by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using q j) _
      _=(n:ℝ):=by simp
  have vBound:‖v‖≤(n+1:ℝ):=by
    by_contra! bad
    have large:=mul_self_lt_mul_self (show 0≤(n+1:ℝ) by positivity) bad
    nlinarith [sq_nonneg (n:ℝ)]
  have iden:p-c=(b:ℝ) • v:=by
    change p-c=(b:ℝ) • ((b:ℝ)⁻¹ • (e (e.symm p)-c))
    rw [e.right_inv hp.1,smul_smul,mul_inv_cancel₀ b.property.ne',one_smul]
  rw [dist_eq_norm,iden,norm_smul,Real.norm_eq_abs,abs_of_pos b.property,mul_comm (n+1:ℝ)]
  exact mul_le_mul_of_nonneg_left vBound b.property.le

theorem original_charged_palette_diameter (installed:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (origins:L→Model) (b:{v:ℝ//0<v}) (i:L) (m:Fin n→ℤ) {y z:Model}
    (hy:y∈nativeGridPaletteWindow installed origins b i m)
    (hz:z∈nativeGridPaletteWindow installed origins b i m) : dist y z≤(2*(n+1:ℝ))*(b:ℝ) := by
  let c:=nativeGridCenter (origins i) b m
  have side (p:Model) (hp:p∈nativeGridPaletteWindow installed origins b i m) :
      dist p c≤(n+1:ℝ)*(b:ℝ):=original_charged_palette_center_radius installed origins b i m hp
  calc
    dist y z ≤ dist y c+dist c z:=dist_triangle _ _ _
    _≤(n+1:ℝ)*(b:ℝ)+(n+1:ℝ)*(b:ℝ):=add_le_add (side y hy) (by simpa only [dist_comm c z] using side z hz)
    _=_:=by ring

/-- At the coarse solving mesh the base-chart collar and the whole flight room can
both be paid before the amplitude is selected.  The extra exponent is exactly
the margin in the fixed flight and is independent of the Gaussian angular law. -/
theorem exists_original_charged_mesh_cap (stage:ℕ) (δ A:ℝ) (positive:0<δ) (one:1≤A) :
    ∃cap>0,cap≤1 ∧ ∀h:ℝ,0<h → h≤cap →
      let b:=Real.sqrt (h^blockExponent stage)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  let e:=blockExponent stage
  let B:ℝ:=2*(n+1)
  have nn:0≤B:=by dsimp only [B];positivity
  have ann:0≤A:=(by norm_num : (0:ℝ)≤1).trans one
  have small:=fixedSourceThreshold_spec nn (half_pos (blockExponent_pos stage)) positive
  have relative:=fixedSourceThreshold_spec (mul_nonneg ann nn)
    (div_pos (blockExponent_pos stage) (by norm_num : (0:ℝ)<640)) zero_lt_one
  let cap:=min 1 (min (fixedSourceThreshold B (e/2) δ) (fixedSourceThreshold (A*B) (e/640) 1))
  refine ⟨cap,lt_min zero_lt_one (lt_min small.1 relative.1),min_le_left _ _,?_⟩
  intro h hp bought b w
  have a:=small.2.2 h 1 hp (bought.trans ((min_le_right _ _).trans (min_le_left _ _))) one_pos le_rfl 1 le_rfl B nn le_rfl
  have t:=relative.2.2 h 1 hp (bought.trans ((min_le_right _ _).trans (min_le_right _ _))) one_pos le_rfl 1 le_rfl (A*B) (mul_nonneg ann nn) le_rfl
  have difference:b=h^(e/2):=by
    rw [show b=Real.sqrt (h^e) from rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1;ring
  have absolute:h^(e/2)*B≤δ:=by simpa only [one_mul,mul_one,pow_one] using a
  have ab:B*b≤δ:=by rw [difference,mul_comm];exact absolute
  have atMost:h^(e/640)*(A*B)≤1:=by simpa only [one_mul,mul_one,pow_one] using t
  refine ⟨ab,?_⟩
  let tail:=h^(e/2-e/640)
  have split:b=h^(e/640)*tail:=by dsimp only [tail];rw [difference,←Real.rpow_add hp];congr 1;ring
  have tailNN:0≤tail:=Real.rpow_nonneg hp.le _
  change A*(B*b)≤4*((1+32:ℝ)*tail/128)
  calc
    A*(B*b)=(h^(e/640)*(A*B))*tail:=by rw [split];ring
    _≤1*tail:=mul_le_mul_of_nonneg_right atMost tailNN
    _≤_:=by linarith

noncomputable def originalChargedClosedBallCap (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) : ℝ :=
  let chart:=original_charged_chart_displacement_near atlas windows
  (exists_original_charged_mesh_cap (n:=n) stage chart.choose chart.choose_spec.2.choose
    chart.choose_spec.1 chart.choose_spec.2.choose_spec.1).choose

theorem originalChargedClosedBallCap_spec (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) :
    let compare:=original_charged_chart_displacement_near atlas windows
    let δ:=compare.choose
    let A:=compare.choose_spec.2.choose
    let cap:=originalChargedClosedBallCap atlas windows stage
    0<cap ∧ cap≤1 ∧ ChargedAtlasComparisonNear atlas windows δ A ∧ ∀h:ℝ,0<h → h≤cap →
      let b:=Real.sqrt (h^blockExponent stage)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  intro compare δ A cap
  have paid:=(exists_original_charged_mesh_cap (n:=n) stage δ A compare.choose_spec.1 compare.choose_spec.2.choose_spec.1).choose_spec
  exact ⟨paid.1,paid.2.1,compare.choose_spec.2.choose_spec.2,paid.2.2⟩

noncomputable def originalChargedMeshCap (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) : ℝ :=
  let chart:=original_charged_chart_displacement atlas windows
  min (originalChargedClosedBallCap atlas windows stage) ((exists_original_charged_mesh_cap (n:=n) stage chart.choose chart.choose_spec.2.choose
    chart.choose_spec.1 chart.choose_spec.2.choose_spec.1).choose)

theorem originalChargedMeshCap_le_closed_ball (atlas:BufferedScalarAtlas L n M)
    (windows:MixedPriceGeometry atlas) (stage:ℕ) :
    originalChargedMeshCap atlas windows stage≤originalChargedClosedBallCap atlas windows stage :=
  min_le_left _ _

theorem originalChargedMeshCap_spec (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) :
    let compare:=original_charged_chart_displacement atlas windows
    let δ:=compare.choose
    let A:=compare.choose_spec.2.choose
    let cap:=originalChargedMeshCap atlas windows stage
    0<cap ∧ cap≤1 ∧ ChargedAtlasComparison atlas windows δ A ∧ ∀h:ℝ,0<h → h≤cap →
      let b:=Real.sqrt (h^blockExponent stage)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  intro compare δ A cap
  have paid:=(exists_original_charged_mesh_cap (n:=n) stage δ A compare.choose_spec.1 compare.choose_spec.2.choose_spec.1).choose_spec
  exact ⟨lt_min (originalChargedClosedBallCap_spec atlas windows stage).1 paid.1,
    (min_le_right _ _).trans paid.2.1,compare.choose_spec.2.choose_spec.2,
    fun h hp bought=>paid.2.2 h hp (bought.trans (min_le_right _ _))⟩

/-- The first mesh uses the coarse receiver's actual radius.  The fine receiver,
the closed observation ball and each determinant-dependent spectral ball fit that same mesh. -/
def OriginalChargedRadialMeshAt (atlas:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry atlas)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (spectral detPrice:{s:ℝ//0<s})
    (height:ℝ) (positive:0<height) : Prop :=
  let cmp:=original_charged_chart_displacement_near atlas geometry
  let mesh:{s:ℝ//0<s}:=⟨Real.sqrt (height^(blockExponent stage)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos positive _)⟩
  let width:=33*height^(blockExponent stage/2-blockExponent stage/640)/128
  (mesh:ℝ)≤1 ∧ (2*(n+1:ℝ))*(mesh:ℝ)≤cmp.choose ∧
    cmp.choose_spec.2.choose*((2*(n+1:ℝ))*(mesh:ℝ))≤4*width ∧
    2*materialGridRadius n mesh≤atlas.radius ∧
    (∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β)→Real.sqrt (height^x)≤mesh) ∧
    ∀Δ:ℝ,height^par.detLoss≤(detPrice:ℝ)*Δ → 0<Δ ∧ materialGridRadius n mesh≤(spectral:ℝ)*Δ

theorem exists_original_charged_radial_mesh_entry (atlas:BufferedScalarAtlas L n M)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (spectral detPrice:{s:ℝ//0<s}) :
    ∃cap>0,cap≤1 ∧ ∀h:ℝ,∀hp:0<h,h≤cap→OriginalChargedRadialMeshAt atlas geometry par spectral detPrice h hp := by
  let e:=blockExponent stage
  let K:=Real.sqrt (n:ℝ)+1
  have nonnegative : 0≤K := add_nonneg (Real.sqrt_nonneg _) zero_le_one
  have margin : 0<e/2-par.detLoss := by
    have bound:par.detLoss≤physicalFeedbackMargin stage/4:=par.determinant_loss
    dsimp only [physicalFeedbackMargin] at bound
    dsimp only [e]
    linarith only [bound,blockExponent_pos stage]
  have collar:=fixedSourceThreshold_spec (mul_nonneg (by norm_num : (0:ℝ)≤2) nonnegative)
    (half_pos (blockExponent_pos stage)) atlas.radius_pos
  have spectralBound:=fixedSourceThreshold_spec (mul_nonneg nonnegative detPrice.property.le) margin spectral.property
  let cap:=min (originalChargedMeshCap atlas geometry stage) (min
    (fixedSourceThreshold (2*K) (e/2) atlas.radius)
    (fixedSourceThreshold (K*(detPrice:ℝ)) (e/2-par.detLoss) (spectral:ℝ)))
  have meshCap:=originalChargedMeshCap_spec atlas geometry stage
  refine ⟨cap,lt_min meshCap.1 (lt_min collar.1 spectralBound.1),(min_le_left _ _).trans meshCap.2.1,?_⟩
  intro h hp paid
  let b:{s:ℝ//0<s}:=⟨Real.sqrt (h^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  have meshPaid : h≤originalChargedMeshCap atlas geometry stage :=paid.trans (min_le_left _ _)
  have small:h≤1:=meshPaid.trans meshCap.2.1
  have full:=originalChargedClosedBallCap_spec atlas geometry stage
  have baseFit:=full.2.2.2 h hp (meshPaid.trans (originalChargedMeshCap_le_closed_ball atlas geometry stage))
  have eqb:(b:ℝ)=h^(e/2):=by
    change Real.sqrt (h^e)=_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1;ring
  have inner:=collar.2.2 h 1 hp
    (paid.trans ((min_le_right _ _).trans (min_le_left _ _))) one_pos le_rfl
    1 le_rfl (2*K) (mul_nonneg (by norm_num) nonnegative) le_rfl
  have ratio:=spectralBound.2.2 h 1 hp
    (paid.trans ((min_le_right _ _).trans (min_le_right _ _))) one_pos le_rfl
    1 le_rfl (K*(detPrice:ℝ)) (mul_nonneg nonnegative detPrice.property.le) le_rfl
  have observation : 2*materialGridRadius n b≤atlas.radius :=by
    change 2*(K*(b:ℝ))≤_
    rw [eqb,←mul_assoc,mul_comm]
    simpa only [one_mul,mul_one,pow_one] using inner
  have bound : h^(e/2-par.detLoss)*(K*(detPrice:ℝ))≤(spectral:ℝ) :=by
    simpa only [one_mul,mul_one,pow_one] using ratio
  have bsmall : (b:ℝ)≤1:=by rw [eqb];exact Real.rpow_le_one hp.le small (half_pos (blockExponent_pos stage)).le
  refine ⟨bsmall,baseFit.1,by simpa only [show (1+32:ℝ)=33 by norm_num] using baseFit.2,observation,?_,?_⟩
  · intro x band
    have below:e≤x:=by rcases band with rfl|rfl <;> dsimp only [e] <;> linarith only [par.beta_pos]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hp small below)
  · intro Δ floor
    have positive:=pos_of_mul_pos_right ((Real.rpow_pos_of_pos hp _).trans_le floor) detPrice.property.le
    refine ⟨positive,le_of_not_gt ?_⟩
    intro larger
    apply (not_le_of_gt (mul_lt_mul_of_pos_right larger detPrice.property))
    calc
      materialGridRadius n b*(detPrice:ℝ) =
          (h^(e/2-par.detLoss)*(K*(detPrice:ℝ)))*h^par.detLoss :=by
        change K*(b:ℝ)*(detPrice:ℝ)=_
        rw [eqb,show h^(e/2)=h^(e/2-par.detLoss)*h^par.detLoss by
          rw [←Real.rpow_add hp];congr 1;ring]
        ring
      _ ≤ (spectral:ℝ)*h^par.detLoss:=mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hp.le _)
      _ ≤ (spectral:ℝ)*((detPrice:ℝ)*Δ):=mul_le_mul_of_nonneg_left floor spectral.property.le
      _ = ((spectral:ℝ)*Δ)*(detPrice:ℝ):=by ring

/-- The common coarse spacing and a single original truncation purchase the three
physical solving-ball stages for their actual selected palettes and spectra. -/
theorem original_coarse_mesh_selected_cells {q₁:ℕ} {BIdx F₁:Type*}
    [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [DecidableEq L]
    (site:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (inverse:Fin 3→MixedInverseRates) (kernel:Fin 3→MaterialGridKernelCosts)
    (raw:NativeGridSeedCosts) (stage grade:ℕ) (par:PhysicalFeedbackParameters n stage)
    (paid:OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩ par
      (commonMaterialSpectralFraction (fun i=>(kernel i).spectralFraction tensor dual basis (inverse i)))
      (commonMaterialDeterminantPrice raw.determinant) site.amplitude site.positive) :
    let b:{s:ℝ//0<s}:=⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (b:ℝ)≤1 ∧
    (∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β)→Real.sqrt (site.amplitude^x)≤b) ∧
    ∀o:L→Model,∃box:Finset (Fin n→ℤ),∃stencil:∀a z,z∈tsupport (site.atlas.part a)→
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z)⊆box,
      ∀i:Fin 3,PhysicalGridSelectedPurchase (q:=q₁) site o b box tensor dual basis (inverse i) (kernel i)
        (quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) i)
        (site.amplitude^par.detLoss) (raw.det i) stencil := by
  classical
  intro b
  obtain ⟨small,_,_,collar,bands,size⟩:=paid
  refine ⟨small,bands,?_⟩
  intro o
  obtain ⟨box,stencil⟩:=exists_gridStencil_truncation site.atlas site.center site.scale o b
  refine ⟨box,stencil,?_⟩
  intro i U V Z primitive primary x Δ palette selected rad floors material
  apply exists_selected_material_grid_geometry site o b box stencil tensor dual basis (inverse i)
    (kernel i) (quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) i)
    U V Z primitive primary x Δ collar _ material
  intro c l
  have positive:0<Δ c l:=pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos site.positive par.detLoss).trans_le (floors c l).2) (raw.det i).2
  have threshold:site.amplitude^par.detLoss≤(commonMaterialDeterminantPrice raw.determinant:ℝ)*Δ c l:=
    (floors c l).2.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice raw.determinant i) positive.le)
  exact ⟨positive,(floors c l).1,((size _ threshold).2).trans (mul_le_mul_of_nonneg_right
    (commonMaterialSpectralFraction_le (fun j=>(kernel j).spectralFraction tensor dual basis (inverse j)) i) positive.le)⟩

/-- A letter meeting the open search cube can be read on the entire physical
solving cell. The covering body used for counting remains the support of its
actual masked Gaussian. Only the phase uses the larger recorded source body. -/
theorem ReachedGaussianPartition.charged_buffered_palette_letter [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
    (room:Fin U.weight.count→↥E₀.labels) (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparison site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ))
    (a:Fin U.weight.count) (hit:∃y∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)
    (z:Model) (cell:z∈physicalGridSourceBody site.atlas site.center site.scale origins b o idx) :
    let obs:=site.chart o
    let material:=src a
    obs.symm z∈material.chart.source ∧ material.chart (obs.symm z)∈material.body ∧
      material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 ((site.chart (geometry a).1) (obs.symm y)-(geometry a).2.1) := by
  intro obs material
  obtain ⟨y,seen,active⟩:=hit
  let i:=room a
  let own:=site.chart (owner i.val)
  obtain ⟨source,full,supported⟩:=layout.2 a
  obtain ⟨ge,matched,cov,frequency,_⟩:=layout.1 a
  have hitAt:obs.symm y∈tsupport (E₀.amplitude R i):=by
    apply supported
    simpa only [FixedGaussianMaterial.chart,matched] using active
  obtain ⟨hw,_,inside,_,_,supports,_⟩:=bumps
  have jetHit:obs.symm y∈tsupport (materialPhysicalBump own (R i.val).center w):=by
    rw [←supports i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i];exact hitAt
  obtain ⟨ownSource,inFour⟩:=materialPhysicalBump_support_read own (R i.val).center w
    ((inside i).trans inter_subset_right) jetHit
  have inRoom:own (obs.symm y)∈(R i.val).active:=(inside i (Metric.mem_closedBall.mpr inFour)).1
  have inOwn:obs.symm y∈site.window (owner i.val):=by
    have core:own.symm (own (obs.symm y))∈site.window (owner i.val):=
      (interior_subset ((R i.val).source (subset_closure inRoom))).2
    rwa [own.left_inv ownSource] at core
  have visible: z∈nativeGridPaletteWindow site origins b o idx:=
    (nativeGridPaletteWindow_spec site origins b o idx).2.2 cell
  have inObserver:obs.symm z∈site.window o:=by
    obtain ⟨x,hx,ex⟩:=cell
    have core:=physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx
    rw [←ex,obs.left_inv (site.atlas.subordinate o core)]
    exact carried o core
  have d:dist z y≤(2*(n+1:ℝ))*(b:ℝ):=original_charged_palette_diameter site origins b o idx visible seen
  have step:(site.scale:ℝ)*dist z y≤δ:=(mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar
  have step₀:(site.scale:ℝ)*dist (obs (obs.symm z)) (obs (obs.symm y))≤δ:=by
    simpa only [obs.right_inv visible.1,obs.right_inv seen.1] using step
  obtain ⟨reach,jump⟩:=compare site.center site.scale o (owner i.val) (obs.symm y) (obs.symm z)
    inOwn inObserver (obs.map_target seen.1) step₀
  have jump₁:dist (own (obs.symm z)) (own (obs.symm y))≤4*(w:ℝ):=by
    have bound:A*dist z y≤4*(w:ℝ):=(mul_le_mul_of_nonneg_left d ((by norm_num : (0:ℝ)≤1).trans hA)).trans mesh
    have hobs : site.atlas.nativeCharts site.center site.scale o = obs := rfl
    exact jump.trans (by rw [hobs,obs.right_inv visible.1,obs.right_inv seen.1]; exact bound)
  have inEight:dist (own (obs.symm z)) (R i.val).center≤E₀.width i.val:=by
    have tri:=dist_triangle (own (obs.symm z)) (own (obs.symm y)) (R i.val).center
    exact (show dist (own (obs.symm z)) (R i.val).center≤8*(w:ℝ) by linarith).trans (wide i)
  have live:obs.symm z∈material.chart.source:=by simpa only [material,FixedGaussianMaterial.chart,source,own] using reach
  have inBody:material.chart (obs.symm z)∈material.body:=by
    rw [show material.body=Metric.closedBall (R i.val).center (E₀.width i.val) from full]
    apply Metric.mem_closedBall.mpr
    simpa only [material,FixedGaussianMaterial.chart,source,own] using inEight
  refine ⟨live,inBody,?_⟩
  have germ:=(material.extension.observed_germ obs visible.1 live inBody).symm
  change material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
    fun y=>material.frequency (material.chart (obs.symm y)-material.center) at germ
  simpa only [material,FixedGaussianMaterial.chart,matched,ge,cov,frequency] using germ

/-- Every letter of a palette word is measured in its own original chart at every
point of this solving cell, including letters whose packet is zero at that point.
The word retains the original wavelength separately at each occurrence. -/
theorem ReachedGaussianPartition.charged_whole_cell_word {F₁:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {q₁:ℕ} [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (waves:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) waves) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparison site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree:ℕ) (m:(ℕ⊕ℕ)→₀ℤ) :
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let O:=nativeGridPaletteWindow site origins b o idx
    let palette:=fourierCellPrimaryPalette installed U cover o O
    m∈integerPrimaryWords palette degree → ∀z∈physicalGridSourceBody site.atlas site.center site.scale origins b o idx,
      let angles:=chargedObservedPhase site.chart geometry other obs
      let ξ:=chargedObservedFrequency site.chart geometry other obs z
      ∀(patch:MaterialWordPatch installed tensor o F₁ q₁) (domain:Set Model) (scale:ℝ),
        let word:=patch.cell m domain
        word.carrier=ᶠ[𝓝 z] materialIntegerPhase m angles waves ∧
        (∀k,iteratedFDeriv ℝ k word.carrier z=iteratedFDeriv ℝ k (materialIntegerPhase m angles waves) z) ∧
        word.xi scale z=∑ l∈m.support,((m l:ℝ)*(scale/waves l)) • ξ l := by
  classical
  intro installed obs O palette admissible z cell angles ξ patch domain scale word
  have visible: z∈nativeGridPaletteWindow site origins b o idx:=
    (nativeGridPaletteWindow_spec site origins b o idx).2.2 cell
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  have paid(l:ℕ⊕ℕ)(hl:l∈m.support):
      installed.phase o l=ᶠ[𝓝 z] angles l ∧ fderiv ℝ (installed.phase o l) z=ξ l:=by
    have listed:= (integerPrimaryWords_support_mass admissible).1 hl
    change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
      ∃y∈O,obs.symm y∈(installed.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
    obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp listed
    rw [alphabet] at eqn
    subst l
    obtain ⟨inSource,_,germ⟩:=E₀.charged_buffered_palette_letter R (chargedPhaseRegister src other)
      waves cover src geometry room layout w bumps wide δ A hA compare carried origins b o idx collar mesh
      a (Finset.mem_filter.mp ha).2 z cell
    let own:=site.chart (geometry a).1
    let g:Model→Model:=(own:M→Model) ∘ (obs.symm:Model→M)
    have good:obs.symm z∈own.source:=by
      simpa only [FixedGaussianMaterial.chart,(layout.1 a).2.1,(layout.1 a).1,own] using inSource
    have opened:=obs.isOpen_inter_preimage_symm own.open_source
    have smooth:ContDiffOn ℝ ∞ g (obs.target∩(obs.symm:Model→M) ⁻¹' own.source):=
      maximalTransition_contDiffOn (original_mixed_chart_maximal (site:=site) _) (original_mixed_chart_maximal (site:=site) _)
    have diff:=(smooth.contDiffAt (opened.mem_nhds ⟨visible.1,good⟩)).differentiableAt (by simp)
    have char:installed.phase o (.inl a.val)=ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 (own (obs.symm y)-(geometry a).2.1):=by
      change chargedPhaseRegister src other (.inl a.val) ∘ (obs.symm:Model→M) =ᶠ[𝓝 z] _
      simpa only [chargedPhaseRegister,dif_pos a.isLt,own] using germ
    refine ⟨?_,?_⟩
    · simpa only [angles,chargedObservedPhase,dif_pos a.isLt,own] using char
    · have grad:=char.fderiv_eq.trans (((geometry a).2.2).hasFDerivAt.comp z (diff.hasFDerivAt.sub_const (geometry a).2.1)).fderiv
      simpa only [ξ,chargedObservedFrequency,dif_pos a.isLt,g,own] using grad
  have raw:=materialIntegerPhase_germ_of_local_phases m (installed.phase o) angles waves (fun l hl=>(paid l hl).1)
  refine ⟨raw,fun k=>(raw.iteratedFDeriv ℝ k).eq_of_nhds,?_⟩
  change (∑ l∈m.support,((m l:ℝ)*(scale/waves l)) • fderiv ℝ (installed.phase o l) z)=_
  apply Finset.sum_congr rfl
  intro l hl
  rw [(paid l hl).2]

end ChargedPhaseObservation
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
