import CriticalEmbedding.Coefficients.NativeGaussianImageReadings
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows
import CriticalEmbedding.Coefficients.NativeMaterialDirectionRanks
import CriticalEmbedding.Coefficients.NativeStableHeld

/-! Smooth raw dependence of the full physical packet and its polar solution at a fixed material mark. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section Polar

variable {X V W Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A finite-dimensional algebraic bilinear form evaluates smoothly on moving inputs. -/
theorem smooth_bilinear_evaluation (T : X →ₗ[ℝ] V →ₗ[ℝ] W) (u : Z → X) (v : Z → V) (z : Z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun s => T (u s) (v s)) z := by
  let A : X →L[ℝ] V →L[ℝ] W := (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap
  exact (A.contDiff.contDiffAt.comp z hu).clm_apply hv

private theorem smooth_normal_component {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w : H) (F : Z → H) (p : Z) (h : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (fun t => (innerSL ℝ w).toLinearMap (F t)) p :=
  (innerSL ℝ w).contDiff.contDiffAt.comp p h

end Polar

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section Packet
variable {ord : lo≤hi} (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
variable (v : ((M × Icc (0:ℝ) 1) × Torus (n/20))) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f v.1.1)

include spray in
/-- The projected column includes all four energy directions at the original
raw rotation. Expanding `materialSpray` at `spraySlow ord v.1` gives the
same column as the unit-interval formula for the material mark. -/
theorem materialMarkColumn_smooth (l : OldLine n) :
    ContDiff ℝ ∞ (fun p : Parameter => gaussianValueColumn (f := f) ord radius B v p l) := by
  obtain ⟨_,all,_⟩ := spray
  let R (i : Label) (y : UnitSlow) := radius (ℓ i) (y.1,(sprayPulse lo hi ord y.2).val)
  let C₀ (i : Label) (y : UnitSlow) := energyColumnOperator (B (y.1,(sprayPulse lo hi ord y.2).val) (ℓ i))
  let Ω := referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M) R (fun _ _ => (1:ℝ)) C₀
  have sm : ContDiff ℝ ∞ (fun p : Parameter => Ω (materialRawDecode (n := n) p) v.1) :=
    (all.comp ((materialRawDecode (n := n)).contDiff.contMDiff.prodMk contMDiff_const)).contDiff
  exact contDiff_const.clm_comp ((contDiff_apply ℝ _ ((ℓ).symm l)).comp sm)

include spray in
theorem gaussianValuePacket_smooth :
    ContDiff ℝ ∞ (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B v names basis) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  apply smoothAt_of_basis_evaluation
  intro Q
  apply contDiffAt_pi.mpr
  intro j
  let col := gaussianValueColumn (f := f) ord radius B v
  let R (p : Parameter) := originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col p l).toLinearMap) v.2
  change ContDiffAt ℝ ∞ (fun t => packetStratumRows names basis (Hold (sprayMark ord v)).toLinearMap (R t) Q j) p
  obtain ⟨i,rfl⟩ := names.symm.surjective j
  rcases i with i | (i | i)
  · simpa only [packetStratumRows,
      LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,LinearMap.proj_apply] using
        (contDiffAt_const (c := (Hold (sprayMark ord v)).toLinearMap Q i.castSucc) (x := p) (n := ∞) (𝕜 := ℝ))
  · simpa only [packetStratumRows,
      LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,LinearMap.proj_apply] using
        (contDiffAt_const (c := (Hold (sprayMark ord v)).toLinearMap Q (Fin.last «D».beforePulse)) (x := p) (n := ∞) (𝕜 := ℝ))
  · have res : ContDiffAt ℝ ∞ (fun p : Parameter => originalFourierResidual «D» raw z sf ds v.1.1
        (fun l => (col p l).toLinearMap) v.2 Q) p := by
      simp only [originalFourierResidual_apply]
      apply ContDiffAt.sum
      intro l _
      let a := accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (z.oldRows l) v.2))
      let c := installedOptionalMask «D» sf ds l v.1.1 *
        originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 l) Q
      change ContDiffAt ℝ ∞ (fun t => c • col t l a) p
      exact (contDiffAt_const (c := c) (x := p) (n := ∞) (𝕜 := ℝ)).smul
        ((materialMarkColumn_smooth «D» raw z m ρ sf θ d ds ε δ C code radius B spray v l).contDiffAt.clm_apply
          (contDiffAt_const (c := a)))
    simp only [packetStratumRows,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply]
    exact smooth_normal_component (basis ((EuclideanSpace.basisFun (Fin r) ℝ) i))
      (fun t => R t Q) p res

end Packet

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
private local instance rawReadingFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

/-- At a fixed material mark this formula has no dependent source membership.
Its value is the full unique coefficient on the open physical domain. -/
theorem MaterialKernelPatch.gaussianNormalRead_raw_smoothAt
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression q a ha imm)) (gonto : Surjective (Hold (sprayMark ord (μ a))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ a).1.1)
    (u w : Parameter → Cov) (hu : ContDiffAt ℝ ∞ u q) (hw : ContDiffAt ℝ ∞ w q) :
    ∃ e : Parameter → Fin h → ℝ,ContDiffAt ℝ ∞ e q ∧
      ∀ p (hp : (p,a)∈P.rawSource),e p=P.gaussianNormalRead p a hp names basis (u p) (w p) := by
  let v := μ a
  let cot := (P.cotangentReindex (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)).toContinuousLinearEquiv
  let F := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B v names basis
  let L (p : Parameter) := (packetPolarRow v.1.1 (cot (u p)) (cot (w p))).toContinuousLinearMap
  have sL : ContDiffAt ℝ ∞ L q := by
    apply smoothAt_of_basis_evaluation
    intro Q
    exact smooth_bilinear_evaluation (HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M v.1.1) Q)
      (fun p => cot (u p)) (fun p => cot (w p)) q (cot.contDiff.contDiffAt.comp q hu) (cot.contDiff.contDiffAt.comp q hw)
  have sF := (gaussianValuePacket_smooth «D» raw z m ρ sf θ d ds ε δ C code radius B spray v names basis).contDiffAt (x := q)
  have epi := P.gaussianValuePacket_onto b width spray q a ha imm onto gonto names basis
  exact ⟨fun p => NativeNormalCoefficients.coefficients (F p) (L p),
    (NativeNormalCoefficients.coefficients_smoothAt F q sF epi).clm_apply sL,fun p hp => rfl⟩

end MaterialPatchProofs

#print axioms smooth_bilinear_evaluation
#print axioms materialMarkColumn_smooth
#print axioms gaussianValuePacket_smooth
#print axioms MaterialKernelPatch.gaussianNormalRead_raw_smoothAt

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
