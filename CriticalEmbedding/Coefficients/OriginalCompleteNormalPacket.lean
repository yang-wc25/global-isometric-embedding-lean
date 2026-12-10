import CriticalEmbedding.Coefficients.NativeFundedSeedStarts
import Mathlib.Analysis.InnerProductSpace.Adjoint
import CriticalEmbedding.Coefficients.OriginalInstalledFrameRows
import CriticalEmbedding.Coefficients.OriginalPacketRankStrata

/-! # The complete registered frame of the inner-strength packet

The actual height graph uses the inner selector for its donor amplitudes
and the original outer selector for its inverse and optional masks.
The reference-normal complement is supplied by the registered local
frame, and every vertical and horizontal column follows the same
preterminal history. -/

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

local notation "data₁" => strengthRecipe
  (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
  (fun i => donorFraction σ target₀ (Fin.castSucc i)) strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit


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

include hu hh hw₁ hunit in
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
          graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
            (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
              basis x ((EuclideanSpace.basisFun Rest ℝ) j))) := by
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

end Complete

#print axioms master_difference_selectors
#print axioms inner_gain_master
#print axioms exists_inner_complete_frame
#print axioms completePacketOperator_ker

end CriticalEmbedding.Coefficients.NativeStress
