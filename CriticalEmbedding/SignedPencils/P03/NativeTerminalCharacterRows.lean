import CriticalEmbedding.SignedPencils.P03.NativeMasterRowIdentification
import CriticalEmbedding.Coefficients.NativeOptionalKernelCharts

/-!
# The actual integer characters and masked rows on the native signed pencil

The derivatives of the installed optional scalars are the rows of the
elected integer matrix applied to the genuine basic-register derivatives.
The original C05 floor and the native basic rank bound then give every
terminal spanning and erasure assertion on the same positive interval.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000

section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance ntcr_inst1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance ntcr_inst2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance ntcrTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance ntcrTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance ntcrTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance ntcrDualNorm (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
private local instance ntcrDualSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
private local instance ntcrDualFinDim (x : M) : FiniteDimensional ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (FiniteDimensional ℝ (StrongDual ℝ E))

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance ntcr_inst3 (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance ntcr_inst4 (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance ntcr_inst5 (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance ntcr_inst6 : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance ntcr_inst7 (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance ntcr_inst8 (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)

/-- The physical covector of the installed named optional scalar. -/
def nativeTerminalCharacter (x : M) (j : OldLine n) : StrongDual ℝ (TangentSpace I x) :=
  mvfderiv I (installedOptionalScalar D raw z j) x

/-- The selected basic scalars produce each optional character, in
the same order as the columns of its elected integer matrix. -/
theorem native_optional_scalar_integer (j : OldLine n) :
    installedOptionalScalar D raw z j=fun x => dotProduct (fun i => (z.oldRows j i : ℝ))
      (fun i => raw (nativeBasicLabels D i) x) := by
  funext x
  rw [show installedOptionalScalar D raw z j x=
    dotProduct (fun i => (z.oldRows j i : ℝ)) (masterSlowMap (fundedTorusAxis n) raw x) from
      oldScalar_eq_integer_read (fundedTorusAxis n) z raw j x]
  exact congrArg (dotProduct (fun i => (z.oldRows j i : ℝ)))
    (funext fun i => masterSlowMap_nativeLabel D raw i x)

/-- The full minors remain nonzero over the field of the physical
measurements. The same integer array occurs in every character. -/
theorem native_oldRows_real_full_minor (s : Fin (n/20) ↪ OldLine n) :
    ((z.oldRows.submatrix s id).map (Int.cast : ℤ → ℝ)).det≠0 := by
  change (((z.oldRows.submatrix s id).map (Int.castRingHom ℝ)).det)≠0
  rw [← RingHom.mapMatrix_apply, ← (Int.castRingHom ℝ).map_det]
  change ((z.oldRows.submatrix s id).det : ℝ) ≠ 0
  exact Int.cast_ne_zero.mpr (z.primeTests.fullMinor s)

theorem native_oldLine_card : Fintype.card (OldLine n)=4*n := by
  change Fintype.card (Fin (2*n) ⊕ Fin (2*n))=_
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

/-- Read all terminal derivatives in the range of the elected basic
differential. This identity is valid at a rank-loss point as well. -/
theorem native_terminal_character_register (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (x : M) :
    let idCot := LinearEquiv.refl ℝ (StrongDual ℝ (TangentSpace I x))
    nativeTerminalCharacter D raw z x=
      physicalRegisterLabels (actualBasicRegister raw (nativeBasicLabels D) x idCot) z.oldRows := by
  intro idCot
  funext j
  rw [actualBasicRegister_character raw (nativeBasicLabels D) x
    (fun i => (hraw _).mdifferentiableAt (by simp)) idCot z.oldRows j]
  change mvfderiv I (installedOptionalScalar D raw z j) x=_
  rw [native_optional_scalar_integer D raw z j]
  rfl

/-- Full-register matrix rank is exactly the dimension of the actual
image of all basic covectors. Its columns are coordinate vectors on
the dual of the same physical tangent basis. -/
theorem nativeBasicFirst_full_rank (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    (nativeBasicFirstMatrix D raw x b .full).rank=
      finrank ℝ (actualBasicRegister raw (nativeBasicLabels D) x
        (LinearEquiv.refl ℝ (StrongDual ℝ (TangentSpace I x)))).range := by
  let f (i : Fin (n/20)) := mvfderiv I (raw (nativeBasicLabels D i)) x
  let e := physicalCovectorCoordinates b
  have he : (nativeBasicFirstMatrix D raw x b .full).col=e.toLinearMap ∘ f := by
    funext j i
    have eqn : (fun y : M => masterSlowMap (fundedTorusAxis n) raw y j)=raw (nativeBasicLabels D j) :=
      funext (masterSlowMap_nativeLabel D raw j)
    change (mvfderiv I (fun y : M => masterSlowMap (fundedTorusAxis n) raw y j) x) (b i)=_
    rw [eqn] <;> rfl
  have hR : (actualBasicRegister raw (nativeBasicLabels D) x
      (LinearEquiv.refl ℝ (StrongDual ℝ (TangentSpace I x)))).range=span ℝ (range f) := by
    change (basicRegisterMap f).range=_
    exact basicRegisterMap_range f
  have hrc : range (e.toLinearMap ∘ f) = e.toLinearMap '' range f := Set.range_comp e.toLinearMap f
  rw [Matrix.rank_eq_finrank_span_cols,he]
  erw [hrc,← Submodule.map_span,hR]
  exact e.finrank_map_eq _

/-- The positive window's full-basic rank and the original integer
minors give both dimensions of the terminal image and every p-row
spanning assertion. -/
theorem native_terminal_character_plane (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x))
    (hb : (nativeBasicFirstMatrix D raw x b .full).rank=n/20 ∨
      (nativeBasicFirstMatrix D raw x b .full).rank=n/20-1) :
    let β := nativeTerminalCharacter D raw z x
    let P := span ℝ (range β)
    n/20-1≤finrank ℝ P ∧ finrank ℝ P≤n/20 ∧
      ∀ s : Finset (OldLine n), s.card=n/20 → span ℝ (measuredTerminalLabel β '' (s : Set _))=⊤ := by
  intro β P
  let F := actualBasicRegister raw (nativeBasicLabels D) x (LinearEquiv.refl ℝ (StrongDual ℝ (TangentSpace I x)))
  have he : β=physicalRegisterLabels F z.oldRows := native_terminal_character_register D raw z hraw x
  have hdet := native_oldRows_real_full_minor z
  have hP : P=F.range := by
    change span ℝ (range β)=_
    rw [he]
    apply physicalRegisterLabels_span F z.oldRows hdet
    rw [native_oldLine_card]
    omega
  have hr : finrank ℝ P=(nativeBasicFirstMatrix D raw x b .full).rank := by
    rw [hP]
    exact (nativeBasicFirst_full_rank D raw x b).symm
  refine ⟨by omega,by omega,?_⟩
  intro s hs
  rw [he]
  exact physicalRegisterLabels_span_subtype F z.oldRows hdet s hs

variable (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (b₀ : Basis (Fin n) ℝ E) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {lo hi : ℝ} (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Paid" => PaidMark n M lo hi
local notation "Nfoot" => (Prod.fst : Paid → M)
local notation "Ncore" => (NativeStress.core (I := I) b₀ Nfoot continuous_fst).Fiber
local notation "Lorig" => NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code
local notation "maskAt" x:arg => (fun i => installedOptionalMask D sf ds i x)

/-- Removing undeployed donor switches from the mask only increases
the real nonnegative mask. Thus a zero of the actual mask is already
in the original counted changed set. -/
theorem native_installed_zero_mask_count
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (h : InstalledRewrittenSites (I := I) pos D.name raw v ρ sf θ sw K O d ds η) (x : M) :
    (Finset.univ.filter fun i => installedOptionalMask D sf ds i x=0).card≤retainedOldMaskLoss n := by
  let ren := D.name.trans expandName
  let fallback : OldLine n := .inl ⟨0,by omega⟩
  let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag fallback (ren (upperSiteLabel s))
  let maj (i : OldLine n) := oldOptionalMask (retainedPointStar pos) tag sf ds i x
  apply (Finset.card_le_card (show (Finset.univ.filter fun i => installedOptionalMask D sf ds i x=0) ⊆
    (Finset.univ.filter fun i => maj i≠1) from ?_)).trans (h.layout.changed x)
  intro i hi
  have hi0 := (Finset.mem_filter.mp hi).2
  have hle : maj i ≤ installedOptionalMask D sf ds i x :=
    oldOptionalMask_le_actual (retainedPointStar pos) fallback ren upperSiteLabel sf ds
      h.layout.flag_selector_range h.layout.selector_range i x
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,fun heq => by rw [heq,hi0] at hle; linarith⟩

/-- The masked row of the original tensor equals the measured diagonal
of its physical terminal covector, pointwise for every stress. -/
theorem native_masked_optional_coefficient (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x))
    (j : OldLine n) (Q : Vold x) :
    let F := physicalStressCoordinates b (stressFiberEquiv I M x)
    originalMaskedOptional D raw z sf ds x j Q=
      installedOptionalMask D sf ds j x *
        measuredSquareRow (physicalCovectorBasis b) (nativeTerminalCharacter D raw z x j) (F Q) := by
  intro F
  let ξ := nativeTerminalCharacter D raw z x j
  change installedOptionalMask D sf ds j x*NativeStress.originalSquare (I := I) x ξ Q=
    installedOptionalMask D sf ds j x * measuredSquareRow (physicalCovectorBasis b) ξ (F Q)
  congr 1
  rw [NativeStress.originalSquare_apply]
  erw [measuredSquareRow_apply,pencilStressReading_apply,physicalCovectorBasis_read]
  have h := physical_square_coordinate_row b ξ (F Q)
  have hQ : physicalCoefficientTensor b (F Q)=stressFiberEquiv I M x Q :=
    (physicalCoefficientTensorEquiv b).apply_symm_apply _
  rw [hQ,materialSquareRow_apply] at h
  exact h

/-- The full native character, read in the prescribed tangent basis,
has exactly the optional coefficient row consumed by the signed patch. -/
theorem native_optional_register_score (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x)) (j : OldLine n) (t : PencilStressCoordinates n) :
    let jet := fun i => (raw (nativeBasicLabels D i) x,physicalCovectorCoordinates b
      (mvfderiv I (raw (nativeBasicLabels D i)) x))
    measuredSquareRow (physicalCovectorBasis b) (nativeTerminalCharacter D raw z x j) t=
      dotProduct (optionalCharacterRows z.oldRows id jet j) t := by
  intro jet
  let idCot := LinearEquiv.refl ℝ (StrongDual ℝ (TangentSpace I x))
  have h := actualRegister_measured_square (basic := nativeBasicLabels D) (g := raw) x
    (fun i => (hraw _).mdifferentiableAt (by simp)) idCot z.oldRows (physicalCovectorBasis b) j t
  change measuredSquareRow (physicalCovectorBasis b) (mvfderiv I (installedOptionalScalar D raw z j) x) t=_
  rw [native_optional_scalar_integer D raw z j]
  dsimp only [idCot] at h
  simp only [LinearEquiv.refl_apply] at h
  have hjet : (fun i => (raw (nativeBasicLabels D i) x, (physicalCovectorBasis b).equivFun (mvfderiv I (raw (nativeBasicLabels D i)) x))) = jet :=
    funext fun i => Prod.ext rfl (physicalCovectorBasis_read b _)
  erw [hjet] at h
  exact h


/-- The score-floor conclusion on the actual native fiber. The norm
comes from the prescribed metric. The target table, derivative labels
and pulse remain the recorded ones. -/
def nativeTerminalScoreFloor (ε κ : ℝ) : Prop :=
  letI : RiemannianBundle Ncore := ⟨(NativeStress.continuousMetric metric b₀ Nfoot continuous_fst).toRiemannianMetric⟩
  ∀ (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1)),
    let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b (nativeMeasuredSlotOrder D)
    let F := nativePhysicalStressCoordinates Nfoot b₀ continuous_fst (ε,p) b
    ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 → ∀ t : Ncore (ε,p), B (F t)=0 →
      κ*‖t‖^2≤∑ i∈s, (installedOptionalMask D sf ds i p.1*
        measuredSquareRow (physicalCovectorBasis b) (nativeTerminalCharacter D raw z p.1 i) (F t))^2

theorem nativeTerminalScoreFloor_of_original (ε κ : ℝ)
    (h : OriginalOptionalFloor D raw z sf ds m ρ θ d metric lo hi δ C code ε κ) :
    nativeTerminalScoreFloor D raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ := by
  letI : RiemannianBundle Ncore := ⟨(NativeStress.continuousMetric metric b₀ Nfoot continuous_fst).toRiemannianMetric⟩
  intro p b B F s hs t ht
  let t₀ := NativeStress.fiberEquiv (I := I) b₀ Nfoot continuous_fst (ε,p) t
  let L := Lorig ε p
  let j := physicalStressCoordinates b (stressFiberEquiv I M p.1)
  have ht' : reindexedPhysicalHeld (nativeMeasuredSlotOrder D) L (j.symm (j t₀))=0 := ht
  rw [j.symm_apply_apply] at ht'
  have ht₀ : L t₀=0 := (reindexedPhysicalHeld_eq_zero_iff _ _ _).mp ht'
  have h₀ := h p s hs t₀ ht₀
  calc
    κ*‖t‖^2=κ*stressMetricForm metric p.1 t₀ t₀ := by
      rw [NativeStress.norm_sq_original_metric metric b₀ Nfoot continuous_fst (ε,p) t]
    _ ≤ ∑ i∈s, (originalMaskedOptional D raw z sf ds p.1 i t₀)^2 := h₀
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [native_masked_optional_coefficient D raw z sf ds p.1 b i t₀] <;> rfl

/-- Use the quantitative score as an actual separation assertion on
the dual of the held pencil. All lists are restricted to the same
kernel and the same physical character plane. -/
theorem nativeTerminalScoreFloor_erasure (ε κ : ℝ) (hκ : 0<κ)
    (h : nativeTerminalScoreFloor D raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ)
    (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1)) :
    let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b (nativeMeasuredSlotOrder D)
    let β := nativeTerminalCharacter D raw z p.1
    let P := span ℝ (range β)
    ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 →
      span ℝ (heldCubicSquare (measuredHeldForms (physicalCovectorBasis b) B)
        P (measuredTerminalLabel β) (maskAt p.1) '' (s : Set _))=⊤ := by
  letI : RiemannianBundle Ncore := ⟨(NativeStress.continuousMetric metric b₀ Nfoot continuous_fst).toRiemannianMetric⟩
  intro B β P s hs
  let F := nativePhysicalStressCoordinates Nfoot b₀ continuous_fst (ε,p) b
  letI : FiniteDimensional ℝ (Ncore (ε,p)) := FiniteDimensional.of_injective F.toLinearMap F.injective
  let rows (j : OldLine n) := (measuredSquareRow (physicalCovectorBasis b) (β j)).comp
    F.toContinuousLinearEquiv.toContinuousLinearMap
  exact measuredSquare_span_of_masked_floor F (physicalCovectorBasis b) B P (measuredTerminalLabel β)
    (maskAt p.1) s rows (fun _ _ => rfl) κ hκ (h p b s hs)

/-- The same numerical inequality in the scalar jet readout used in
the registered signed patch. The covector tuple comes directly from
the corresponding installed integer functions. -/
theorem nativeTerminalScoreFloor_integer_jets (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε κ : ℝ) (h : nativeTerminalScoreFloor D raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ) :
    letI : RiemannianBundle Ncore := ⟨(NativeStress.continuousMetric metric b₀ Nfoot continuous_fst).toRiemannianMetric⟩
    ∀ (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1)),
      let jet := fun i => (raw (nativeBasicLabels D i) p.1,physicalCovectorCoordinates b
        (mvfderiv I (raw (nativeBasicLabels D i)) p.1))
      let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b (nativeMeasuredSlotOrder D)
      let F := nativePhysicalStressCoordinates Nfoot b₀ continuous_fst (ε,p) b
      ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 → ∀ t : Ncore (ε,p), B (F t)=0 →
        κ*‖t‖^2≤∑ i∈s, (installedOptionalMask D sf ds i p.1*dotProduct (optionalCharacterRows z.oldRows id jet i) (F t))^2 := by
  letI : RiemannianBundle Ncore := ⟨(NativeStress.continuousMetric metric b₀ Nfoot continuous_fst).toRiemannianMetric⟩
  intro p b jet B F s hs t ht
  calc
    κ*‖t‖^2≤∑ i∈s, (installedOptionalMask D sf ds i p.1*
      measuredSquareRow (physicalCovectorBasis b) (nativeTerminalCharacter D raw z p.1 i) (F t))^2 := h p b s hs t ht
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [native_optional_register_score D raw z hraw p.1 b i (F t)]

/-- The native directions window already contains the exact held
window with the same coupling interval. Forget only the two additional
rank predicates while extracting the original C05 floor. -/
theorem nativeExact_of_basic_window
    (hw : NativeBasicRankWindow D raw z m ρ sf θ d ds b₀ metric lo hi δ C code) :
    NativeExactHeldWindow D raw z m ρ sf θ d ds b₀ metric lo hi δ C code := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcov,hjet,hs,pay⟩ := hw
  exact ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcov,hjet,hs,fun ε hε => (pay ε hε).1.1⟩

/-- The five physical terminal assertions on the chosen plateau, with
the actual native rank predicates retained on that same measured table. -/
def nativeTerminalSignedInputs (ε : ℝ) (p : Paid) (c : D.atlas.centers)
    (hx : p.1∈(extChartAt I (c : M)).source) : Prop :=
  let b := materialChartBasis b₀ hx
  let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b (nativeMeasuredSlotOrder D)
  let β := nativeTerminalCharacter D raw z p.1
  let P := span ℝ (range β)
  let mask := maskAt p.1
  nativeMeasuredPencilBounds D raw z m ρ θ d ds δ C code b₀ ε p c hx (nativeMeasuredSlotOrder D) ∧
    n/20-1≤finrank ℝ P ∧ finrank ℝ P≤n/20 ∧
    (∀ s : Finset (OldLine n), s.card=n/20 → span ℝ (measuredTerminalLabel β '' (s : Set _))=⊤) ∧
    (31*n+9)/10+n/20≤(Finset.univ.filter fun i => mask i≠0).card+1 ∧
    ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 →
      span ℝ (heldCubicSquare (measuredHeldForms (physicalCovectorBasis b) B)
        P (measuredTerminalLabel β) mask '' (s : Set _))=⊤

/-- On the one actual candidate and one common positive interval, the
physical masked floor, true terminal span, surviving label count and
held-square spanning hold simultaneously with the true rank and
one/two bounds. There is no extra choice of a detector, scalar tuple,
integer array or signed pencil. -/
theorem nativeBasicRankWindow_signed_terminal_inputs (hn : 6400*(2048+1)≤n)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (hsites : InstalledRewrittenSites (I := I) pos D.name raw v ρ sf θ sw K O d ds η)
    (hw : NativeBasicRankWindow D raw z m ρ sf θ d ds b₀ metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor D raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∀ p : Paid, ∃ c : D.atlas.centers, D.atlas.bump c p.1=1 ∧ ∃ hx : p.1∈(extChartAt I (c : M)).source,
        nativeTerminalSignedInputs D raw z m ρ sf θ d ds b₀ δ C code ε p c hx := by
  obtain ⟨a,ha,hA⟩ := nativeBasicRankWindow_measured_pencil D raw z m ρ sf θ d ds δ C code b₀ metric hraw
    (nativeMeasuredSlotOrder D) hw
  have hex := nativeExact_of_basic_window D raw z m ρ sf θ d ds b₀ metric δ C code hw
  obtain ⟨r,κ,hr,hκ,hR⟩ := NativeExactHeldWindow.original_optional_floor D raw z sf ds b₀ m ρ θ d metric lo hi δ C code hex
  refine ⟨min a r,κ,lt_min ha hr,hκ,?_⟩
  intro ε hε
  have hεa : ε∈Ioc 0 a := ⟨hε.1,hε.2.trans (min_le_left a r)⟩
  have hεr : |ε|≤r := by rw [abs_of_pos hε.1]; exact hε.2.trans (min_le_right a r)
  have hF := nativeTerminalScoreFloor_of_original D raw z m ρ sf θ d ds b₀ metric δ C code ε κ (hR ε hεr)
  refine ⟨hF,?_⟩
  intro p
  obtain ⟨c,hc,hx,hp⟩ := (hA ε hεa p).1
  refine ⟨c,hc,hx,hp,?_⟩
  let b := materialChartBasis b₀ hx
  have hfull := hp.2.2.2.2.2.1 RetainedBasicRegister.full
  obtain ⟨hl,hu,hspan⟩ := native_terminal_character_plane D raw z hraw p.1 b hfull
  have hcount := measured_active_character_budget (maskAt p.1) (native_oldLine_card (n := n))
    hn (retainedOldMaskLoss_squared pos) (native_installed_zero_mask_count D raw ρ sf θ sw d ds v K O η hsites p.1)
  exact ⟨hl,hu,hspan,hcount.2,nativeTerminalScoreFloor_erasure D raw z m ρ sf θ d ds b₀ metric δ C code ε κ hκ hF p b⟩

/-- In a given elected raw fiber the same detector works for every
positive strength and every allowed numerical neighborhood. Keep its
actual sites when obtaining the zero-mask bound, and keep both the
masked floor and all signed terminal assertions of the resulting
positive window. -/
theorem nativeBasicRankFiber_signed_terminal_inputs
    (hn : 6400*(2048+1)≤n) (Nmin : Fin 2 → ℕ)
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ))
    (h : NativeBasicRankFiber D Nmin f₀ t b₀ metric old bank w region lo hi C) :
    let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) :=
      ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank, ∃ K O d ds η,
      InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
      ∃ code∈region, ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
      IsOpen J → base∈J → ∃ z : NativeInteger n pos Nmin, ∃ m : MasterChoices n,
        ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
        NativeFourierCandidate D 35 f₀ t b₀ metric ρ sf θ sw d ds lo hi C code z m ∧
        NativeBasicRankWindow D raw z m ρ sf θ d ds b₀ metric lo hi δ C code ∧
        ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
          nativeTerminalScoreFloor D raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
          ∀ p : PaidMark n M lo hi, ∃ c : D.atlas.centers, D.atlas.bump c p.1=1 ∧
            ∃ hx : p.1∈(extChartAt I (c : M)).source,
              nativeTerminalSignedInputs D raw z m ρ sf θ d ds b₀ δ C code ε p c hx := by
  intro raw base
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,_,_,_,K,O,d,ds,η,sites,_,code,hreg,_,pay⟩ := h
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,code,hreg,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hmem,cand,window,_⟩ := pay δ hδ J hJ hbase
  have hraw (i : D.Inputs) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) :=
    (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  exact ⟨z,m,hmem,cand,window,nativeBasicRankWindow_signed_terminal_inputs D raw z m ρ sf θ sw d ds b₀ metric
    δ C code hn hraw base K O η sites window⟩

end Actual

end CriticalEmbedding.SignedPencils.P03
