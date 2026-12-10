import CriticalEmbedding.SignedPencils.P03.NativeTerminalCharacterRows
import CriticalEmbedding.SignedPencils.P03.MeasuredSignedInertia

/-!
# The two indices on the original marked held pencil

The paid interval controls the signature of the original prescribed tensor.
The native harmonic reading is the pullback of the original one. Passing
through that equality and the equality of the two held form spaces gives
both signed indices on every residual of each marked measured table.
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

private local instance nsiw_inst1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance nsiw_inst2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance nsiwTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance nsiwTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance nsiwTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance nsiwDualNorm (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
private local instance nsiwDualSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
private local instance nsiwDualFinDim (x : M) : FiniteDimensional ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (FiniteDimensional ℝ (StrongDual ℝ E))

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance nsiw_inst3 (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance nsiw_inst4 (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance nsiw_inst5 (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance nsiw_inst6 : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance nsiw_inst7 (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance nsiw_inst8 (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)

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

open SignedPencilScratch QuadraticMap CriticalEmbedding.NewBatch01

private local instance nsiw_inst9 {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Both signed counts on every nonzero element of the physical held
form space. The definition is independent of any residual measurement. -/
def nativeMeasuredSignedIndices (ε : ℝ) (p : Paid)
    (b : Basis (Fin n) ℝ (TangentSpace I p.1))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1)) : Prop :=
  let W := measuredHeldForms (physicalCovectorBasis b)
    (nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e)
  ∀ w : W, w≠0 →
    n/8≤signedInertiaIndex w.val.toQuadraticMap 1 ∧
    n/8≤signedInertiaIndex w.val.toQuadraticMap (-1)

/-- Compute the two indices in any actual cotangent basis. The
signature hypotheses refer only to original stress tensors annihilated
by the original installed slot operator. -/
theorem nativeMeasuredSignedIndices_of_original (ε : ℝ) (p : Paid)
    (b : Basis (Fin n) ℝ (TangentSpace I p.1))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1))
    (hs : ∀ v : Vold p.1, v≠0 → Lorig ε p v=0 →
      n/8≤sigPos (Stress.referenceNormalSprayStressQuadratic I M p.1 v) ∧
      n/8≤sigNeg (Stress.referenceNormalSprayStressQuadratic I M p.1 v)) :
    nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p b e := by
  have hW : measuredHeldForms (physicalCovectorBasis b)
      (nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e)=
      NativeStress.originalHeldForms p.1 (Lorig ε p) :=
    measuredHeldForms_eq_nativeOriginal p.1 b e (Lorig ε p)
  unfold nativeMeasuredSignedIndices
  dsimp only
  rw [hW]
  intro w hw
  rw [signedInertiaIndex_one_eq_sigPos,signedInertiaIndex_neg_one_eq_sigNeg]
  exact NativeStress.originalHeldForms_inertia p.1 (Lorig ε p) (n/8) hs w hw

/-- For every positive scale in the *same* native interval and every
mark, the native public harmonic is the pullback of the original
harmonic. The prescribed metric in the sign reading is unchanged. -/
theorem nativeBasicRankWindow_original_indices
    (hw : NativeBasicRankWindow D raw z m ρ sf θ d ds b₀ metric lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a, ∀ p : Paid,
      ∀ v : Vold p.1, v≠0 → Lorig ε p v=0 →
        n/8≤sigPos (Stress.referenceNormalSprayStressQuadratic I M p.1 v) ∧
        n/8≤sigNeg (Stress.referenceNormalSprayStressQuadratic I M p.1 v) := by
  let foot : Paid → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b₀ foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b₀ foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b₀ foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let A := CoupledQuint.measuring pos D.name
    (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (y : Paid) := publicAngle axis z.elementary a l i y.2.1
  let pub := publicScalar axis z raw
  let H₀ := originalPublicHarmonic (I := I) foot angles pub
  have hH : NativeStress.pullbackHarmonics b₀ foot continuous_fst H₀ = publicHarmonic (n := n) foot σ angles pub :=
    funext fun w => funext fun a => funext fun l => (publicHarmonic_is_pullback foot angles pub b₀ continuous_fst
      metric w a l).symm
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,_,pay⟩ := hw
  refine ⟨a,ha,?_⟩
  intro ε hε
  have hsign := (pay ε hε).1.1.2.2.1
  apply originalHeld_signature metric b₀ foot continuous_fst A ds d base recv
    (paidPulse (Fin.last D.beforePulse)) δ C (restoredMasterCode z D.name recv (rowCode code)) H₀ ε
  rw [hH]
  exact hsign

/-- All chart bases and all funded vertical orderings have the two
signed indices throughout one uniform positive interval. -/
theorem nativeBasicRankWindow_measured_indices
    (hw : NativeBasicRankWindow D raw z m ρ sf θ d ds b₀ metric lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a, ∀ (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1))
      (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1)),
      nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p b e := by
  obtain ⟨a,ha,hA⟩ := nativeBasicRankWindow_original_indices D raw z m ρ sf θ d ds b₀ metric δ C code hw
  exact ⟨a,ha,fun ε hε p b e => nativeMeasuredSignedIndices_of_original D raw z m ρ θ d ds δ C code
    ε p b e (hA ε hε p)⟩

/-- Restriction to the **actual** kernel of any residual operator
preserves the same quadratic form on covectors. -/
theorem nativeMeasuredSignedIndices_residual {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ε : ℝ) (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1))
    (hi : nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p b e) :
    let W := measuredHeldForms (physicalCovectorBasis b)
      (nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e)
    ∀ R : W →ₗ[ℝ] Y, ∀ τ : R.ker, τ≠0 →
      n/8≤signedInertiaIndex (materialStressQuadratic W R τ) 1 ∧
      n/8≤signedInertiaIndex (materialStressQuadratic W R τ) (-1) := by
  intro W R τ hτ
  exact hi (τ : W) (fun h => hτ (Subtype.ext h))

/-- The terminal character rows, positive metric floor, rank,
dimension and both signed counts all hold together on one interval
for the elected positive-scale table. -/
theorem nativeBasicRankWindow_signed_inputs_and_indices (hn : 6400*(2048+1)≤n)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (hsites : InstalledRewrittenSites (I := I) pos D.name raw v ρ sf θ sw K O d ds η)
    (hw : NativeBasicRankWindow D raw z m ρ sf θ d ds b₀ metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor D raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∀ p : Paid, ∃ c : D.atlas.centers, D.atlas.bump c p.1=1 ∧ ∃ hx : p.1∈(extChartAt I (c : M)).source,
        nativeTerminalSignedInputs D raw z m ρ sf θ d ds b₀ δ C code ε p c hx ∧
        nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p (materialChartBasis b₀ hx)
          (nativeMeasuredSlotOrder D) := by
  obtain ⟨a,κ,ha,hκ,hall⟩ := nativeBasicRankWindow_signed_terminal_inputs D raw z m ρ sf θ sw d ds
    b₀ metric δ C code hn hraw v K O η hsites hw
  obtain ⟨r,hr,hsign⟩ := nativeBasicRankWindow_measured_indices D raw z m ρ sf θ d ds b₀ metric δ C code hw
  refine ⟨min a r,κ,lt_min ha hr,hκ,?_⟩
  intro ε hε
  have he₁ : ε∈Ioc 0 a := ⟨hε.1,hε.2.trans (min_le_left a r)⟩
  have he₂ : ε∈Ioc 0 r := ⟨hε.1,hε.2.trans (min_le_right a r)⟩
  refine ⟨(hall ε he₁).1,?_⟩
  intro p
  obtain ⟨c,hc,hx,hinputs⟩ := (hall ε he₁).2 p
  exact ⟨c,hc,hx,hinputs,hsign ε he₂ p (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder D)⟩

/-- On a fixed native plateau an elected measured patch supplies the
positive and negative groups of every surviving nonzero residual
stress. The bounds on directions, rank, erasures, masks and both
indices are discharged on that plateau. -/
theorem native_signed_patches_both_signs {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (ε : ℝ) (p : Paid) (c : D.atlas.centers) (hx : p.1∈(extChartAt I (c : M)).source)
    (hinputs : nativeTerminalSignedInputs D raw z m ρ sf θ d ds b₀ δ C code ε p c hx)
    (hindices : nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p (materialChartBasis b₀ hx)
      (nativeMeasuredSlotOrder D)) :
    let b := materialChartBasis b₀ hx
    let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b (nativeMeasuredSlotOrder D)
    let W := measuredHeldForms (physicalCovectorBasis b) B
    let β := nativeTerminalCharacter D raw z p.1
    let P := span ℝ (range β)
    let mask := maskAt p.1
    ∀ R : W →ₗ[ℝ] Y,
      measuredSignedPatchConclusion W R β mask n (13603*(Nat.sqrt n+1)) (n/20) ((31*n+9)/10) (n/20) →
      ∃ hR : Function.Surjective R, ∀ τ : R.ker, τ≠0 →
        let bad := materialAngularFailureCone W R ⊤ ∪ materialAngularFailureCone W R P
        Nonempty (MaterialSignedGroupPatch W R hR τ 1 bad β mask 96 (n/(17*96)) (n/9)) ∧
        Nonempty (MaterialSignedGroupPatch W R hR τ (-1) bad β mask 96 (n/(17*96)) (n/9)) := by
  intro b B W β P mask R elected
  obtain ⟨bounds,hlo,hhi,hlabel,hcount,hsquare⟩ := hinputs
  obtain ⟨hone,htwo,hrank⟩ := nativeMeasuredPencilBounds_residual (Y := Y)
    D raw z m ρ θ d ds δ C code b₀ ε p c hx (nativeMeasuredSlotOrder D) bounds
  obtain ⟨hR,hpatch⟩ := elected hlo hhi hlabel hcount (fun s hs _ => hsquare s hs) hone htwo (hrank R)
  refine ⟨hR,?_⟩
  intro τ hτ
  have hsig := nativeMeasuredSignedIndices_residual (Y := Y) D raw z m ρ θ d ds δ C code
    ε p b (nativeMeasuredSlotOrder D) hindices R τ hτ
  have hdim : n/9≤n/8 := by omega
  exact ⟨hpatch τ 1 (hdim.trans hsig.1),hpatch τ (-1) (hdim.trans hsig.2)⟩

/-- The common original fiber and installed data continue to work for
all requested strengths and numerical windows. At each scale both
signed counts refer to the *same* form space as the masked scores. -/
theorem nativeBasicRankFiber_signed_inputs_and_indices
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
              nativeTerminalSignedInputs D raw z m ρ sf θ d ds b₀ δ C code ε p c hx ∧
              nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p (materialChartBasis b₀ hx)
                (nativeMeasuredSlotOrder D) := by
  intro raw base
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,_,_,_,K,O,d,ds,η,sites,_,code,hreg,_,pay⟩ := h
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,code,hreg,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hmem,cand,window,_⟩ := pay δ hδ J hJ hbase
  have hraw (i : D.Inputs) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) :=
    (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  exact ⟨z,m,hmem,cand,window,nativeBasicRankWindow_signed_inputs_and_indices D raw z m ρ sf θ sw d ds b₀ metric
    δ C code hn hraw base K O η sites window⟩

/-- Both open families of definite planes occur at one mark and one
stress. Every positive graph in the first family intersects every
negative graph in the second only at the zero covector. -/
theorem native_residual_definite_graphs {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ε : ℝ) (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1))
    (hindices : nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p b e) :
    let X := StrongDual ℝ (TangentSpace I p.1)
    let W := measuredHeldForms (physicalCovectorBasis b)
      (nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e)
    ∀ (R : W →ₗ[ℝ] Y) (τ : R.ker), τ≠0 →
      let Q := materialStressQuadratic W R τ
      ∀ k≤n/8, ∃ Dp Cp Dn Cn : Submodule ℝ X,
        IsCompl Dp Cp ∧ IsCompl Dn Cn ∧ finrank ℝ Dp=k ∧ finrank ℝ Dn=k ∧
        ∃ (U : Set (Dp →L[ℝ] Cp)) (V : Set (Dn →L[ℝ] Cn)),
          IsOpen U ∧ (0 : Dp →L[ℝ] Cp)∈U ∧ IsOpen V ∧ (0 : Dn →L[ℝ] Cn)∈V ∧
          ∀ L∈U, ∀ T∈V, let P := testPlaneGraph Dp Cp L
            let N := testPlaneGraph Dn Cn T
            finrank ℝ P=k ∧ finrank ℝ N=k ∧ Disjoint P N ∧
              (∀ x∈P, x≠0 → 0<Q x) ∧ (∀ x∈N, x≠0 → Q x<0) := by
  intro X W R τ hτ Q k hk
  have hi := nativeMeasuredSignedIndices_residual (Y := Y) D raw z m ρ θ d ds δ C code
    ε p b e hindices R τ hτ
  obtain ⟨Dp,Cp,hCp,hDp,_,U,hU,hU₀,hLp⟩ :=
    exists_definite_testPlane_graph_neighborhood Q 1 (hk.trans hi.1)
  obtain ⟨Dn,Cn,hCn,hDn,_,V,hV,hV₀,hLn⟩ :=
    exists_definite_testPlane_graph_neighborhood Q (-1) (hk.trans hi.2)
  refine ⟨Dp,Cp,Dn,Cn,hCp,hCn,hDp,hDn,U,V,hU,hU₀,hV,hV₀,?_⟩
  intro L hL T hT P N
  have hpos : ∀ x∈P, x≠0 → 0<Q x := by
    intro x hx hn
    simpa only [one_mul] using (hLp L hL).2 x hx hn
  have hneg : ∀ x∈N, x≠0 → Q x<0 := by
    intro x hx hn
    simpa only [neg_one_mul,neg_pos] using (hLn T hT).2 x hx hn
  refine ⟨(hLp L hL).1,(hLn T hT).1,?_,hpos,hneg⟩
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  by_contra hne
  exact (hpos x hx hne).asymm (hneg x hy hne)

/-- A single raw parameter supplies all the positive-width coefficient
windows. Each window preserves the original sites and the counted
detector code as well as the masked floor and both signatures. -/
theorem elect_native_signed_index_window
    (hn : max nativeBasicRankThreshold (6400*(2048+1))≤n) (hd : finrank ℝ E=n)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo)
    (W₀ : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)))
    (hopen : IsOpen W₀) (hne : W₀.Nonempty) :
    let b := (finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v≠0 → 13≤supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
      ∃ w∈W₀, ∃ t : Fin (finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
        let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
        let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) :=
          ((w,fun _ => 1),initialMasterChoices n)
        NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧ NativeBasicSeed D raw b ∧
        ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0<volume region →
          ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank, ∃ K O d ds η,
          InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
          ∃ code∈region, ∀ δ : ℝ, 0<δ →
            ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
              IsOpen J → base∈J → ∃ z : NativeInteger n pos Nmin, ∃ m : MasterChoices n,
              ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
              NativeFourierCandidate D 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
              NativeBasicRankWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
              ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
                nativeTerminalScoreFloor D raw z m ρ sf θ d ds b g (lo := lo) (hi := hi) δ C code ε κ ∧
                ∀ p : PaidMark n M lo hi, ∃ c : D.atlas.centers, D.atlas.bump c p.1=1 ∧
                  ∃ hx : p.1∈(extChartAt I (c : M)).source,
                    nativeTerminalSignedInputs D raw z m ρ sf θ d ds b δ C code ε p c hx ∧
                    nativeMeasuredSignedIndices D raw z m ρ θ d ds δ C code ε p
                      (materialChartBasis b hx) (nativeMeasuredSlotOrder D) := by
  intro b
  obtain ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw,t,seed,basic,pay⟩ :=
    D.elect_basic_rank_directions ((le_max_left _ _).trans hn) hd g f₀ hf Nmin lo hi hl W₀ hopen hne
  refine ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw,t,?_⟩
  intro raw base
  refine ⟨seed,basic,?_⟩
  intro region hregion
  exact nativeBasicRankFiber_signed_inputs_and_indices D b g C ((le_max_right _ _).trans hn)
    Nmin f₀ hf t old bank w region (pay region hregion)

end Actual

end CriticalEmbedding.SignedPencils.P03
