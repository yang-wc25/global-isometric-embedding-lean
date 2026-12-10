import CriticalEmbedding.Coefficients.NativeFundedSeedStarts
import Mathlib.Analysis.InnerProductSpace.Adjoint
import CriticalEmbedding.Coefficients.OriginalInstalledFrameRows
import CriticalEmbedding.Coefficients.OriginalPacketRankStrata
import CriticalEmbedding.Endpoint.NativePaymentValidity
import CriticalEmbedding.Endpoint.CarriedTerminalPacket

/-! # The complete registered frame of the inner-strength packet

The actual height graph uses the inner selector for its donor amplitudes
and the original outer selector for its inverse and optional masks.
The funded graph seed supplies one isometric basis.  Applying the adjoint
of its horizontal ambient map to each named graph column recovers that
very basis smoothly, without changing the preterminal history. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalCompleteNormalPacketCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open Endpoint
open Installation.PolarGap Installation.NativeAccelerationJets GlobalEmbedding.NormalPolar Reference
include seed in
/-- The outer selector enters the solved phase in the original held
reading. Subtracting its own diagonal leaves the same master for any
selector. This permits paying its gain with the independent inner
selector without changing any solved phase. -/
theorem master_difference_selectors {lo hi : ℝ} (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (s : FiniteInstallationFamily.Scale) (x : M) (pulse : M → Icc lo hi) (a : NormalCoefficientParameters n)
    (i : Fin («D».beforePulse+1)) (Q : Old x) :
    let mark : PaidMark n M lo hi := (x,angles₀ s x,pulse x)
    let diff (cut : RetainedSite n («D».beforePulse+1) → M → ℝ) :=
      let L := nativeOriginalHeldOperator «D» raw z m ρ θ d cut δ C code ε mark
      let Φ := fun u => solvedScalarFamily layout₀ cut base₀ ε u i
      L Q i - pulseDiagonal (Fin.last «D».beforePulse) (pulse x).val i *
        originalSquare (I := IM) x (mvfderiv IM Φ x) Q
    diff ds = diff σ := by
  intro mark diff
  have h₁ := original_held_packet_columns «D» raw z seed ds pulse a m ρ θ d δ C code ε s x (pulse x) i Q
  have h₂ := original_held_packet_columns «D» raw z seed σ pulse a m ρ θ d δ C code ε s x (pulse x) i Q
  dsimp only [diff]
  rw [h₁,h₂]
  simp only [add_sub_cancel_left]

include seed in
theorem inner_gain_master {lo hi : ℝ} (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (marked : ∀ site, tsupport (d site) ⊆ interior {x | σ site x=1}) (strength : ℝ)
    (s : FiniteInstallationFamily.Scale) (x : M) (pulse : M → Icc lo hi) (a : NormalCoefficientParameters n)
    (i : Fin («D».beforePulse+1)) (Q : Old x) :
    let mark : PaidMark n M lo hi := (x,angles₀ s x,pulse x)
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let Φ := fun u => solvedScalarFamily layout₀ ds base₀ ε u i
    let h := L Q i - pulseDiagonal (Fin.last «D».beforePulse) (pulse x).val i *
      originalSquare (I := IM) x (mvfderiv IM Φ x) Q
    paidSlotGain «D» σ strength i x * h = h := by
  intro mark L Φ h
  have paid := paidSlotGain_master «D» raw z seed m ρ θ d σ ε δ C code strength
    (fun site y hy => by
      have paidAt : y ∈ {x : M | σ site x = 1} := interior_subset (marked site hy)
      exact physicalDonorWeight_on_mark σ target₀ strength site y paidAt)
    s x pulse a i Q
  have swap := master_difference_selectors «D» raw z seed m ρ θ d ds ε δ C code σ s x pulse a i Q
  change paidSlotGain «D» σ strength i x * h = h
  change h = _ at swap
  rw [swap]
  exact paid

section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (hw : ∀ i x, weight i x ≠ 0 → weak i x ∈ normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (hw₁ : ∀ i x, |weight i x| ≤ 1)
  (hunit : ∀ i x, weight i x ≠ 0 → inner ℝ (weak i x) (weak i x) = 1)

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak hw

/-- The ordinary, pulse and weak slots in the complete output. The
choice of ordering can also be replaced by a prescribed permutation. -/
def completeOutputOrder (m r : ℕ) : Fin ((m+1)+r) ≃ Fin m ⊕ (Unit ⊕ Fin r) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum,Nat.add_assoc])

private theorem recover_packet_horizontal
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (N : Submodule ℝ V) (J : N →ₗᵢ[ℝ] W) (A : V →L[ℝ] W)
    (hA : ∀ u, A u = J (N.orthogonalProjectionOnto u)) (v : N) :
    ContinuousLinearMap.adjoint A (J v) = (v : V) := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,hA,J.inner_map_map]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := N) v u

private def packetAdjoint
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => ContinuousLinearMap.adjoint A
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := by
      intro c A
      change ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A
      rw [map_smulₛₗ] <;> simp }

include hw₁ hunit in
/-- Construct the same complete seed used by the recipe interface,
on an actual chart of the predetermined horizontal reference normal.
The inner-strength graph columns determine its ordinary and pulse
entries. Its remaining slots use C's horizontal graph placement. -/
theorem exists_inner_complete_frame {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Rest))
    (href : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hrefi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (x₀ : M) :
    let patch := {x : M | ‖(Nrm x).starProjection-(Nrm x₀).starProjection‖ < 1}
    IsOpen patch ∧ x₀∈patch ∧
      ∃ basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∃ smoothBasis : M → CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n,
        ContMDiffOn IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n) ∞ smoothBasis patch ∧
        (∀ x∈patch, smoothBasis x = (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      ∃ S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := IM) graph₀ x,
        recipeInitialColumns names graph₀ S (graphCols).weak = graphCols ∧
        ∀ x (j : Rest), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
          (refMap x (basis x ((EuclideanSpace.basisFun Rest ℝ) j))).val := by
  intro patch
  obtain ⟨op,hx,basis,S,same,last,smoothS⟩ :=
    elected_smooth_graph_seed («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
      (ds:=ds) (σ:=σ) (ε:=ε) (strength:=strength) (weight:=weight) (u:=u) (height:=height)
      (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (hw:=hw) (hw₁:=hw₁)
      (hunit:=hunit) names href hrefi x₀
  let old := fun x => normalSpace (I:=IM) f x
  let newN := fun x => normalSpace (I:=IM) u x
  let left := graphLeft (2*n-1) («D».beforePulse+1)
  let polar (x : M) := actualPolarOperator (newN x).starProjection (old x).starProjection
  let A (x : M) : ReferenceAmbient n →L[ℝ] Target := left.toContinuousLinearMap.comp (polar x)
  have hpol : ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n →L[ℝ] ReferenceAmbient n) ∞ polar patch :=
    contMDiffOn_actualPolarOperator IM _ _ patch
      (smooth_immersion_normal_projection (I:=IM) u hu hi).contMDiffOn
      (smooth_immersion_normal_projection (I:=IM) f href hrefi).contMDiffOn (fun x _ => door x)
  have hA : ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n →L[ℝ] Target) ∞ A patch :=
    contMDiffOn_const.clm_comp hpol
  have col (j : Rest) :
      ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n) ∞
        (fun x => (basis x (EuclideanSpace.basisFun Rest ℝ j)).val) patch := by
    let Aj := packetAdjoint (V := ReferenceAmbient n) (W := Target)
    have h := (Aj.contMDiff.comp_contMDiffOn hA).clm_apply (smoothS (names.symm (.inr (.inr j))))
    apply h.congr
    intro x hx'
    let J : old x →ₗᵢ[ℝ] Target := left.comp ((newN x).subtypeₗᵢ.comp
      (actualNormalPolarEquiv (newN x) (old x) (door x)).toLinearIsometry)
    have form (v : ReferenceAmbient n) : A x v = J ((old x).orthogonalProjectionOnto v) := by
      change left (actualPolarOperator (newN x).starProjection (old x).starProjection v) = _
      rw [← actualNormalPolarEquiv_operator (newN x) (old x) (door x)] <;> rfl
    rw [last,graphSplitReader_parts,map_zero,zero_add]
    exact (recover_packet_horizontal (old x) J (A x) form (basis x (EuclideanSpace.basisFun Rest ℝ j))).symm
  let B (x : M) : CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n :=
    (old x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap
  let c : (CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n) ≃L[ℝ]
      (Rest → ReferenceAmbient n) :=
    ((EuclideanSpace.equiv Rest ℝ).arrowCongr
      (ContinuousLinearEquiv.refl ℝ (ReferenceAmbient n))).trans
        (ContinuousLinearEquiv.piRing Rest)
  have hc : ContMDiffOn IM 𝓘(ℝ,Rest → ReferenceAmbient n) ∞ (fun x => c (B x)) patch := by
    apply contMDiffOn_pi_module_iff.mpr
    intro j
    change ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n) ∞
      (fun x => (basis x (EuclideanSpace.single j (1:ℝ))).val) patch
    simpa only [EuclideanSpace.basisFun_apply] using col j
  have hB := c.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn hc
  change ContMDiffOn IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)-n) →L[ℝ] ReferenceAmbient n) ∞
    (fun x => c.symm (c (B x))) patch at hB
  refine ⟨op,hx,basis,B,?_,fun _ _ => rfl,S,same,fun x j => last x j⟩
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hB

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
  let columns := actualGraphColumns recipe f u height h₀ hi door weak hw
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

/-- The output label of a registered ordinary or pulse axis, in a
full output ordering which also enumerates the horizontal complement. -/
def completePaidLabel {q m : ℕ} {R : Type*} (names : Fin q ≃ Fin m ⊕ (Unit ⊕ R)) :
    Option (Fin m) → Fin q
  | some i => names.symm (.inl i)
  | none => recipePulseIndex names

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n))
    (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (same : let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let columns := actualGraphColumns recipe f u height h₀ hi door weak hw
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)),
    let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
      (graphRegisteredResidual recipe f u height h₀ hu hh hi door weak hw x
        (basis x ((EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ) j))).val)

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
local notation "fullFrame" inv:max point:max => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

include same horizontal in
/-- Every column in the transported full seed equals the corresponding
column of the graph's orthogonal terminal splitting. Horizontal
columns follow exactly the same sequence of projection doors. -/
theorem completeSeed_carried_columns (x : M) :
    (∀ h : Option (Fin «D».beforePulse), carried x ((EuclideanSpace.basisFun (Fin q) ℝ) (completePaidLabel names h)) =
      terminalNamedAxis (splitAt x) (terminalOptionSlot h)) ∧
    ∀ j : Rest, carried x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j)))) =
      terminalWeakReader (splitAt x) (basis x ((EuclideanSpace.basisFun Rest ℝ) j)) := by
  have split := realizedTerminalSplit_registeredWeak data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit
    radii slopes rp up gap x
  constructor
  · intro h
    rw [split.2 h]
    cases h with
    | none =>
      have h := recipeCarriedAxes_pulse names graph₀ S (graphCols).weak endState endCarry x
      rw [same] at h
      exact h
    | some j =>
      have h := recipeCarriedAxes_measured names graph₀ S (graphCols).weak endState endCarry j x
      rw [same] at h
      exact h
  · intro j
    rw [split.1]
    exact congrArg ((endState).G x) (horizontal x j)

/-- Compute the realization using any proof that the columns of the
complete seed equal the applied columns. Both sides contain the same
initial seed, pre-pulse state and post-pulse transport. -/
theorem realizedRecipeFrame_withColumns {m k n p q : ℕ} {X R : Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ X]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ R)) (base : Recipe X m k) (χ : Fin m → X → ℝ) (C : ℝ)
    (F : X → CriticalEmbedding.E p)
    (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) F x)
    (weak : Fin k → X → CriticalEmbedding.E p) (cols : InitialColumns X p m k)
    (same : recipeInitialColumns names F S weak=cols)
    (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ) (inv : CriticalEmbedding.E n → X)
    (point : CriticalEmbedding.E n → CriticalEmbedding.E n) :
    let data := strengthRecipe base χ C
    let st := realize (n := n) data cols F r μ rp up
    ∀ (valid : cols.Valid (n := n) data F)
      (gap : ∀ j ≤ m, ProjectionDoor (n := n) (st j).F (st (j+1)).F),
      realizedRecipeFrame names base χ C F S weak r μ rp up inv point
        (by rw [same]; exact valid) (by rw [same]; exact gap) =
      recipeTerminalFrame names data χ inv point
        (fun y => recipeCarriedAxes F S (st (m+1)) (realize_carries data cols F r μ rp up valid gap (m+1))
          (inv (point y))) (fun x => pulseK data cols (st m) (x,(rp:ℝ)⁻¹*data.pulsePhase x)) := by
  subst cols
  intro data st valid gap
  rfl

private theorem fullFrame_paid_coefficients (inv : Model → M) (point : Model → Model) (y : Model)
    (hs : 1 ≤ strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1) (h : Option (Fin «D».beforePulse)) :
    let F := fullFrame inv point
    let i := completePaidLabel names h
    let j := terminalOptionSlot h
    let x := inv (point y)
    F.phase i = (fun u => solvedScalarFamily layout₀ ds base₀ ε u j) ∘ inv ∧
      F.gain strength i y = paidSlotGain «D» σ strength j x ∧
      F.gain strength i y*F.modelWeight strength i y = pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val j := by
  intro F i j x
  cases h with
  | none =>
    have form := recipeTerminalFrame_pulse names data₁ fraction strength inv point
      (fun y => carried (inv (point y))) pulseVector y
    have gain : F.gain strength i y=1 := by
      change F.gain strength (recipePulseIndex names) y = 1
      simp [F,OldFrame.gain,recipeTerminalFrame,recipeKind,recipePulseIndex]
    refine ⟨form.2.1,?_,?_⟩
    · change F.gain strength i y = paidSlotGain «D» σ strength (Fin.last «D».beforePulse) x
      rw [paidSlotGain,if_pos rfl]
      exact gain
    · change F.gain strength (recipePulseIndex names) y*F.modelWeight strength (recipePulseIndex names) y = _
      change F.gain strength (recipePulseIndex names) y = 1 at gain
      rw [gain,form.2.2]
      change 1 * (1 * ‖pulseVector x‖) = pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val (Fin.last «D».beforePulse)
      simp only [one_mul,pulseDiagonal,if_pos rfl]
      <;> rfl
  | some a =>
    have form := recipeTerminalFrame_ordinary names
      (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) fraction strength inv point
      (fun y => carried (inv (point y))) pulseVector a y
    have fresh : a.castSucc ≠ Fin.last «D».beforePulse := Fin.castSucc_ne_last a
    have gain : F.gain strength i y = physicalLeftMultiplier σ target₀ strength a.castSucc x := by
      change (fullFrame inv point).gain strength (names.symm (.inl a)) y = _
      simp [OldFrame.gain,recipeTerminalFrame,recipeKind,physicalLeftMultiplier,x]
    refine ⟨form.2.1,?_,?_⟩
    · simpa only [j,terminalOptionSlot,paidSlotGain,if_neg fresh] using gain
    · have nz := (physicalLeftMultiplier_pos σ rangeσ target₀ (by linarith : 0<strength) a.castSucc x).ne'
      change F.gain strength (names.symm (.inl a)) y*F.modelWeight strength (names.symm (.inl a)) y = _
      change F.gain strength (names.symm (.inl a)) y = physicalLeftMultiplier σ target₀ strength a.castSucc x at gain
      rw [gain,form.2.2]
      change physicalLeftMultiplier σ target₀ strength a.castSucc x * (physicalLeftMultiplier σ target₀ strength a.castSucc x)⁻¹ =
        pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val a.castSucc
      rw [mul_inv_cancel₀ nz,pulseDiagonal,if_neg fresh]

private theorem fullFrame_horizontal_coefficients (inv : Model → M) (point : Model → Model) (y : Model) (j : Rest) :
    let F := fullFrame inv point
    let i := names.symm (.inr (.inr j))
    F.gain strength i y = 1 ∧ F.modelWeight strength i y = 0 := by
  intro F i
  have row := recipeTerminalFrame_spare names data₁ fraction strength inv point
    (fun y => carried (inv (point y))) pulseVector j y
  exact ⟨by simp [OldFrame.gain,F,i,recipeTerminalFrame,recipeKind],row.2⟩

variable (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "debit" => nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord pulseRatio terminalRatio
  (Recipe.amplitude data₁) (Recipe.pulseAmplitude data₁) (fun x =>
    PulseCompanion.energy (2*Real.pi) (fun t => pulseK data₁ graphCols (start graph₀) (x,t)))

private theorem split_weak_read {k N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : WithLp 2 (CriticalEmbedding.E k × W) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (A : CriticalEmbedding.E N) (w v : W) (diag g : Fin k → ℝ)
    (h : A + ∑ i, diag i • terminalNamedAxis L i =
      terminalWeakReader L w + ∑ i, g i • terminalNamedAxis L i) :
    inner ℝ (terminalWeakReader L v) A = inner ℝ v w := by
  classical
  have vanish (s : Fin k → ℝ) :
      inner ℝ (terminalWeakReader L v) (∑ i, s i • terminalNamedAxis L i) = 0 := by
    simp only [inner_sum,real_inner_smul_right,terminalWeak_named,mul_zero,Finset.sum_const_zero]
  have z := congrArg (inner ℝ (terminalWeakReader L v)) h
  simpa only [inner_add_right,vanish,add_zero,(terminalWeakReader L).inner_map_map] using z

include seed same horizontal in
/-- The exact old-frame model and reader on a decomposition in the
actual post-pulse splitting. This identity applies to every choice
of the terminal Fourier columns in the same normal fibre. -/
theorem completeFrame_reader_of_decomposition (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target)
    (acc : Target) (residual : Nrm ((extChartAt IM c).symm (center+(s:ℝ) • y))) :
    let inv := (extChartAt IM c).symm
    let point := fun b : Model => center+(s:ℝ) • b
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let solved (i : Rows) (b : M) := solvedScalarFamily layout₀ ds base₀ ε b i
    let diag (i : Rows) := pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val i *
      originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
    let L := splitAt x
    let F := fullFrame inv point
    let measured := F.model strength point y v w + F.reader strength y acc
    acc + ∑ i,diag i • terminalNamedAxis L i =
      terminalWeakReader L residual + ∑ i,Γ i (tangent v) (tangent w) • terminalNamedAxis L i →
    (∀ h : Option (Fin «D».beforePulse),measured (completePaidLabel names h)=
      Γ (terminalOptionSlot h) (tangent v) (tangent w)) ∧
      ∀ j : Rest,measured (names.symm (.inr (.inr j)))=
        inner ℝ (basis x ((EuclideanSpace.basisFun Rest ℝ) j)) residual := by
  classical
  intro inv point r x hx tangent Q mark Γ solved diag L F measured decomp
  let place := terminalWeakReader L
  let axis (i : Rows) := terminalNamedAxis L i
  let g (i : Rows) := Γ i (tangent v) (tangent w)
  have axes := completeSeed_carried_columns («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ)
    (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight)
    (u := u) (height := height) (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door)
    (weak := weak) (hw := hw) (hw₁ := hw₁) (hunit := hunit) (radii := radii) (slopes := slopes)
    (rp := rp) (up := up) (gap := gap) (names := names) (S := S) (basis := basis) same horizontal x
  have fixed (j : Rows) : paidSlotGain «D» σ strength j x * (g j-diag j) = g j-diag j := by
    have swap := native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark (tangent v) (tangent w) j
    change _ * (Γ j (tangent v) (tangent w) - diag j) = Γ j (tangent v) (tangent w) - diag j
    rw [← swap]
    exact inner_gain_master «D» raw z seed m ρ θ d ds ε δ C code σ marked strength s x pulse₁ 0 j Q
  constructor
  · intro h
    let i := completePaidLabel names h
    let j := terminalOptionSlot h
    have coeff := fullFrame_paid_coefficients («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ)
      (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height)
      (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (hw := hw)
      (hw₁ := hw₁) (hunit := hunit) (radii := radii) (slopes := slopes) (rp := rp) (up := up)
      (gap := gap) (names := names) (S := S) inv point y hs rangeσ h
    have smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (solved j) :=
      (ContinuousLinearMap.proj j : (Rows → ℝ) →L[ℝ] ℝ).contMDiff.comp hsolved
    have deriv (b : Model) : fderiv ℝ (F.phase i) r b = mvfderiv IM (solved j) x (tangent b) := by
      rw [coeff.1]
      exact paid_phase_read c r hy (solved j) smooth b
    have model : (F.model strength point y v w) i = diag j := by
      rw [oldFrame_model_coordinate,coeff.2.2]
      change _ * (fderiv ℝ (F.phase i) r v * fderiv ℝ (F.phase i) r w) = diag j
      rw [deriv,deriv]
      exact (congrArg (_ * ·) (originalSquare_product x (mvfderiv IM (solved j) x) (tangent v) (tangent w))).symm
    have read : (F.reader strength y acc) i = paidSlotGain «D» σ strength j x * inner ℝ (axis j) acc := by
      rw [oldFrame_reader_coordinate,coeff.2.1]
      exact congrArg (fun v : Target => paidSlotGain «D» σ strength j x * inner ℝ v acc) (axes.1 h)
    change (F.model strength point y v w) i + (F.reader strength y acc) i = g j
    rw [model,read]
    exact read_packet_slot (fun j => axis j) acc (place residual) diag g
      (fun j => paidSlotGain «D» σ strength j x) (terminalNamedAxis_inner L)
      (fun j => (real_inner_comm _ _).trans (terminalWeak_named L residual j)) decomp fixed j
  · intro j
    let i := names.symm (.inr (.inr j))
    let ξ := basis x ((EuclideanSpace.basisFun Rest ℝ) j)
    have coeff := fullFrame_horizontal_coefficients («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ)
      (θ := θ) (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight) (u := u)
      (height := height) (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak)
      (hw := hw) (hw₁ := hw₁) (hunit := hunit) (radii := radii) (slopes := slopes) (rp := rp)
      (up := up) (gap := gap) (names := names) (S := S) inv point y j
    change (F.model strength point y v w) i+(F.reader strength y acc) i = inner ℝ ξ residual
    rw [oldFrame_model_coordinate,coeff.2,mul_zero,zero_mul,zero_add,oldFrame_reader_coordinate,coeff.1,one_mul]
    change inner ℝ (carried x ((EuclideanSpace.basisFun (Fin q) ℝ) i)) acc = inner ℝ ξ residual
    rw [axes.2 j]
    exact split_weak_read L acc residual ξ diag g decomp

set_option maxRecDepth 8192 in
include same horizontal in
/-- Pointwise equality of the complete TB07 old-frame tensor with the
original paid rows and all horizontal coordinates of the original
four-harmonic residual. The incoming pulse norm, the post-pulse axes,
the solved outer phases and the inner donor gains are computed from
one realization. -/
theorem completeFrame_model_reader (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (a : NormalCoefficientParameters n) (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun b : Model => center+(s:ℝ) • b
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let P := fun l => (terminalSpray seed inv (pulse₁ ∘ inv) a l r).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x P mark.2.1
    let T := paidNativeFourier «D» raw z seed inv (pulse₁ ∘ inv) a
    let H := chartTerminalDebit debit inv
    let L := fun b : Model => splitAt (inv b)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let measured := F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w)
    (∀ h : Option (Fin «D».beforePulse), measured (completePaidLabel names h) =
      Γ (terminalOptionSlot h) (tangent v) (tangent w)) ∧
      ∀ j : Rest, measured (names.symm (.inr (.inr j))) =
        inner ℝ (basis x ((EuclideanSpace.basisFun Rest ℝ) j)) (R Q) := by
  classical
  intro inv point r x hx tangent Q mark Γ P R T H L packet F measured
  let place (b : Model) := terminalWeakReader (L b)
  let axis (i : Rows) (b : Model) := terminalNamedAxis (L b) i
  let acc := packetAcceleration packet center s y v w
  let solved (i : Rows) (b : M) := solvedScalarFamily layout₀ ds base₀ ε b i
  let diag (i : Rows) := pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val i *
    originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
  let g (i : Rows) := Γ i (tangent v) (tangent w)
  have decomp : acc + ∑ i, diag i • axis i r = place r (R Q) + ∑ i, g i • axis i r := by
    change packetAcceleration (carriedMainPacket T H L id) center s y v w + _ = _
    rw [carriedMainPacket_installedAcceleration]
    exact installedAcceleration_gamma «D» raw z seed sf ds pulse₁ a m ρ θ d δ C code ε
      ord pulseRatio terminalRatio (data₁).amplitude (data₁).pulseAmplitude
      (fun x => PulseCompanion.energy (2 * Real.pi) (fun t => pulseK data₁ graphCols (start graph₀) (x,t)))
      hf c center s y v w hy (pulse₁ x) place axis
  exact completeFrame_reader_of_decomposition («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (hw := hw)
    (hw₁ := hw₁) (hunit := hunit) (radii := radii) (slopes := slopes) (rp := rp) (up := up)
    (gap := gap) (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    hf hsolved hs rangeσ marked c center s y v w hy acc (R Q) decomp

/-- Assemble the original paid operator and all weak tests into the
chosen full ordering. This is a linear map on original stresses. -/
def completePacketOperator {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) : V →ₗ[ℝ] (Fin q → ℝ) :=
  LinearMap.pi fun j => match names j with
    | .inl i => (LinearMap.proj i.castSucc).comp Γ
    | .inr (.inl _) => (LinearMap.proj (Fin.last m)).comp Γ
    | .inr (.inr i) => (innerSL ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i))).toLinearMap.comp R

theorem completePacketOperator_ker {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) :
    (completePacketOperator names b Γ R).ker = Γ.ker ⊓ R.ker := by
  exact packetStratumRows_ker names b Γ R

set_option maxRecDepth 8192 in
include same horizontal in
/-- Contract the actual old-frame model and actual packet acceleration
on an arbitrary original stress. The complete row operator has kernel
equal to the intersection of the held kernel and the residual kernel. -/
theorem completeFrame_original_stress (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (a : NormalCoefficientParameters n) (b : Basis (Fin n) ℝ Model) (c : M) (center : Model)
    (s : FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let P := fun l => (terminalSpray seed inv (pulse₁ ∘ inv) a l r).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x P mark.2.1
    let T := paidNativeFourier «D» raw z seed inv (pulse₁ ∘ inv) a
    let H := chartTerminalDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let full := installedFrameContraction b hx (fun v w =>
      F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w))
    full = completePacketOperator names (basis x) G R ∧ full.ker = G.ker ⊓ R.ker := by
  intro inv point r x hx mark G P R T H L packet F full
  suffices h : full = completePacketOperator names (basis x) G R by
    exact ⟨h,by rw [h,completePacketOperator_ker]⟩
  apply installedFrameContraction_eq
  intro j k i
  have entry := completeFrame_model_reader («D» := «D») (raw := raw) (z := z) (seed := seed) (m := m)
    (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (hw := hw) (hw₁ := hw₁)
    (hunit := hunit) (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    (ord := ord) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio)
    hf hsolved hs rangeσ marked a c center s y (b j) (b k) hy
  have paid (i : Rows) := native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark
    (materialChartBasis b hx j) (materialChartBasis b hx k) i
  obtain ⟨h,rfl⟩ := names.symm.surjective i
  rcases h with h | (⟨⟩ | h)
  · simp only [completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact (entry.1 (some h)).trans (paid h.castSucc).symm
  · simp only [completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact (entry.1 none).trans (paid (Fin.last «D».beforePulse)).symm
  · simp only [completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,innerSL_apply_apply]
    exact entry.2 h

end Complete

section Election

local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- Keep both levels of the same cutoff system and a positive interval
of couplings. The smooth measuring inverse, original pencil geometry
and physical invoice hold at the same positive coupling for every
deformation of the already chosen coefficient ball. -/
theorem completePacket_elected_materials
    (f₀ : «D».Inputs → M → ℝ) (t : Fin (Module.finrank ℝ (Incidence.FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Basis (Fin n) ℝ Model) (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (sw : Fin 2 → M → ℝ) (K O : Site → Set M)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor rad : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t))
      w ρ sf θ sw K O d ds floor)
    (cand : NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds (materialPulseLower 4) (materialPulseUpper 4) C code z m)
    (window : ElectedPaymentWindow «D» seed rad (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) z m
      ρ sf θ d ds b g (materialPulseLower 4) (materialPulseUpper 4) δ C code) :
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let base := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    ∃ σ : Site → M → ℝ, (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ j) ∧ range (σ j)⊆Icc 0 1) ∧
      (∀ j, tsupport (d j)⊆interior {x | σ j x=1} ∧ tsupport (σ j)⊆interior {x | ds j x=1}) ∧
      (∀ l : Finset Site, (⋂ i∈l, tsupport (σ i))=∅ ↔ (⋂ i∈l, tsupport (d i))=∅) ∧
      ∃ ψ : (j : Group) → SmoothPartitionOfUnity (Fin 2) IM M
          (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) j.1),
      ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
        let Φ := solvedScalarFamily (nativeMeasuring «D») ds base ε
        ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Φ ∧
        (∀ x, couplingOperator ((nativeMeasuring «D»).operator ds) (ε,x) (Φ x) = base x) ∧
        NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g
          (materialPulseLower 4) (materialPulseUpper 4) δ C code ε κ ∧
        PaidAngularFrames «D» seed rad raw z m ρ sf θ d ds b (materialPulseLower 4) (materialPulseUpper 4) δ C code ε ∧
        ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) rad,
          InnerTerminalFields «D» z m raw ρ sf θ d ds σ (materialPulseLower 4) (materialPulseUpper 4)
            ε δ C code seed a ∧
          InnerPhysicalPayment «D» z m raw ρ sf θ d ds σ (materialPulseLower 4) (materialPulseUpper 4)
            ε δ C code (fun j c x => ψ j c x) seed a := by
  intro raw base
  obtain ⟨σ,reg,nested,inc,ψ,e,κ,he,hκ,paid⟩ :=
    elected_inner_physical_payment «D» z m f₀ t b g ρ sf θ sw K O d ds w floor
      (materialPulseLower 4) (materialPulseUpper 4) δ C code seed rad sites cand window
  obtain ⟨_,_,_,_,r,_,hr,_,_,_,_,_,solve,_⟩ := window
  refine ⟨σ,reg,nested,inc,ψ,min e r,κ,lt_min he hr,hκ,?_⟩
  intro ε hε Φ
  have pos := hε.1
  have small : |ε|≤r := by rw [abs_of_pos pos]; exact hε.2.trans (min_le_right _ _)
  obtain ⟨hΦ,inverse⟩ := solve ε small
  obtain ⟨geo,frames,all⟩ := paid ε ⟨pos,hε.2.trans (min_le_left _ _)⟩
  exact ⟨hΦ,inverse,geo,frames,all⟩

end Election

#print axioms completeFrame_original_stress
#print axioms exists_inner_complete_frame
#print axioms completePacket_elected_materials

end CriticalEmbedding.Coefficients.NativeStress
