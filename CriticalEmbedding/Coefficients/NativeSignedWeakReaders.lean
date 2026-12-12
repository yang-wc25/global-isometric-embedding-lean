import CriticalEmbedding.Coefficients.NativeFastPencilVariation
import CriticalEmbedding.Coefficients.NativeElectedSchurGroups
import CriticalEmbedding.Coefficients.NativeElectedPencilFrame
import CriticalEmbedding.Coefficients.NativeElectedPencilLifts
import CriticalEmbedding.Coefficients.OriginalCompleteNormalPacket

/-! The weak covectors of the elected signed groups, read in the physical
normal fiber of the very same compressed material packet. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

/-- Surjectivity uses only the linear structure of the source.  First
solve the paid coordinates, then correct the weak component in the kernel. -/
private theorem held_packet_onto {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    Surjective (packetStratumRows names b G R) := by
  intro y
  let paid : Fin (m+1) → ℝ := Fin.lastCases (y (names.symm (.inr (.inl ())))) (fun i => y (names.symm (.inl i)))
  let w : CriticalEmbedding.E r := WithLp.toLp 2 (fun j => y (names.symm (.inr (.inr j))))
  obtain ⟨v,hv⟩ := hG paid
  obtain ⟨k,hk⟩ := hR (b w-R v)
  have killed : G k.val = 0 := k.property
  have paidEq : G (v+k.val)=paid := by rw [map_add,killed,add_zero,hv]
  have weakEq : R (v+k.val)=b w := by
    change R k.val = b w-R v at hk
    rw [map_add,hk]
    abel
  refine ⟨v+k.val,?_⟩
  funext i
  obtain ⟨a,rfl⟩ := names.symm.surjective i
  rcases a with a | (⟨⟩ | a)
  · simpa [packetStratumRows,paidEq,paid]
  · simpa [packetStratumRows,paidEq,paid]
  · simp only [packetStratumRows,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,innerSL_apply_apply,weakEq,b.inner_map_map,EuclideanSpace.basisFun_inner]
    <;> rfl

private theorem lift_from_held {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k h r : ℕ}
    (names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (k+1) → ℝ)) (R : V →ₗ[ℝ] W) (gonto : Surjective G)
    (ronto : Surjective (R.domRestrict G.ker)) (L : Module.Dual ℝ V) (weakCov : Module.Dual ℝ W)
    (held : ∀ Q : G.ker,weakCov (R Q.val)=L Q.val) :
    let F := packetStratumRows names basis G R
    ∃! e : Fin h → ℝ,(∀ Q,∑ i,e i*F Q i=L Q) ∧ weakNormalCovector names basis e=weakCov := by
  intro F
  have kill (t : F.ker) : L t.val=0 := by
    have h := t.property
    change t.val∈(packetStratumRows names basis G R).ker at h
    rw [packetStratumRows_ker] at h
    have zero : R t.val=0 := h.2
    rw [←held ⟨t.val,h.1⟩,zero,map_zero]
  obtain ⟨e,rep,unique⟩ := (packetNormalCoefficient_iff F (held_packet_onto names basis G R gonto ronto) L).mpr kill
  exact ⟨e,⟨rep,((weakNormalCovector_unique names basis G R ronto L e rep).2 weakCov held).symm⟩,
    fun e' he' => unique e' he'.1⟩

private theorem independent_dual_readings {V W I : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (r : I → Module.Dual ℝ W) (ind : LinearIndependent ℝ r) :
    LinearIndependent ℝ (fun i => (r i).comp e.toLinearMap) := by
  let A := e.toLinearMap.dualMap
  have inj : Injective A := by
    intro a b h
    apply LinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := e.surjective y
    exact DFunLike.congr_fun h w
  exact ind.map' A (LinearMap.ker_eq_bot.mpr inj)

/-- Equality of two readings can be checked before changing coordinates. -/
private theorem readings_on_chart {X V : Type*} (chart : X → V) (onto : Surjective chart)
    (lhs rhs : V → ℝ) (entry : X → ℝ) (first : ∀ w, lhs (chart w) = entry w)
    (last : ∀ w, entry w = rhs (chart w)) (Q : V) : lhs Q = rhs Q := by
  obtain ⟨w,rfl⟩ := onto Q
  exact (first w).trans (last w)

/-- The compression in the chosen normal coordinates is onto. Transfer this
to the restricted physical residual before solving for all coefficients. -/
private theorem lift_in_coordinates {V W X Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k h r : ℕ}
    (names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (k+1) → ℝ)) (R : V →ₗ[ℝ] W) (gonto : Surjective G)
    (A : G.ker →ₗ[ℝ] W) (eq : R.domRestrict G.ker = A)
    (coord : W → Y) (inj : Injective coord) (chart : X → G.ker)
    (C : X → Y) (onto : Surjective C) (agree : ∀ w, coord (A (chart w)) = C w)
    (L : Module.Dual ℝ V) (weakCov : Module.Dual ℝ W)
    (held : ∀ t : G.ker, weakCov (A t) = L t.val) :
    let F := completePacketOperator names basis G R
    ∃! e : Fin h → ℝ,(∀ t,∑ i,e i*F t i=L t) ∧ weakNormalCovector names basis e=weakCov := by
  have ronto : Surjective (R.domRestrict G.ker) := by
    intro y
    obtain ⟨w,hw⟩ := onto (coord y)
    exact ⟨chart w,(DFunLike.congr_fun eq (chart w)).trans (inj ((agree w).trans hw))⟩
  exact lift_from_held names basis G R gonto ronto L weakCov
    (fun t => (congrArg weakCov (DFunLike.congr_fun eq t)).trans (held t))

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Transport the independent dual readings while retaining each marked
sheet, its bad charts, and its left basis. -/
private theorem signed_groups_in_coordinates {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E V J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [Fintype J]
    (n : ℕ) (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (e : V ≃ₗ[ℝ] E) (β : J → X) (mask : J → ℝ)
    (groups : ∃ onto : Surjective C, ∀ τ : C.ker, τ ≠ 0 → ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      ∃ (A : Submodule ℝ X) (j : Fin (finrank ℝ X)), finrank ℝ A = n/9 ∧
        signedCubicGroups W C onto τ sign (univ ∩ (A : Set X) ∩
          {x | (originalMaterialPivot (X := X) j).read x = 1}) β mask n) :
    ∃ onto : Surjective C, ∀ τ : C.ker, τ ≠ 0 → ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      ∃ (A : Submodule ℝ X) (j : Fin (finrank ℝ X)),
      let S := univ ∩ (A : Set X) ∩ {x | (originalMaterialPivot (X := X) j).read x = 1}
      ∃ (sheet : ExactSignedProjectiveSheet W C τ sign S 96) (I : Type) (_ : Countable I)
        (bad : IntrinsicCubicBadCharts W C β mask sheet.φ sheet.U I)
        (g : Fin (n/(17*96)) → SignedGroupMark W C τ sign (bad.goodPart S) β mask 96),
        finrank ℝ A = n/9 ∧ sheet.d = n/9-1-96*96 ∧
        LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 96 => (g i.1).leftVector i.2) ∧
        LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 2 =>
          ((g i.1).reading onto i.2).comp e.toLinearMap) := by
  obtain ⟨onto,all⟩ := groups
  refine ⟨onto,?_⟩
  intro τ ht sign hsign
  obtain ⟨A,j,dim,sheet,I,count,bad,degree,g,left,right⟩ := all τ ht sign hsign
  exact ⟨A,j,sheet,I,count,bad,g,dim,degree,left,independent_dual_readings e
    (fun i : Fin (n/(17*96)) × Fin 2 => (g i.1).reading onto i.2) right⟩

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

private local instance nativeSignedWeakReadersCompactAngle : CompactSpace Real.Angle := by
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

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s x => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open Endpoint SignedPencils.P04
open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Parameter" => (Fin (finrank ℝ Raw) → ℝ)
local notation "Angles" => Torus (n/20)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Angles)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

variable {lo hi : ℝ} (radius : OldLine n → M×ℝ → ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))

section Registered
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance torusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {«D» raw z m ρ sf θ d ds ε δ C code radius B}
variable {ord : lo≤hi}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
variable (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "Vel" => (Fin (4*n) → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation "ModelKer" => LinearMap.ker (ContinuousLinearMap.toLinearMap (P.compression P.center))
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)


local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj

/-- Express the weak covector elected by the Schur calculation in the
actual reference-normal fiber, using the patch's own normal basis. -/
def MaterialKernelPatch.physicalWeakReading (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (onto : Surjective (C₀ q s hs imm)) (u : Cov) (v : rightAt (Forms s) (C₀ q s hs imm) u) :
    Module.Dual ℝ (Nrm (μ s.1).1.1) :=
  (weakReading (Forms s) (C₀ q s hs imm) onto u v).comp (P.normalCoord s imm).toLinearMap

theorem MaterialKernelPatch.physicalWeakReading_apply (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (onto : Surjective (C₀ q s hs imm)) (u : Cov) (v : rightAt (Forms s) (C₀ q s hs imm) u)
    (Q : (Hold (Kmark s)).ker) :
    P.physicalWeakReading b q s hs imm onto u v (MC radius B (materialRawDecode (n := n) q) (Kmark s) Q)=
      originalPolarRow (μ s.1).1.1 (P.cotangentReindex s hs u) (P.cotangentReindex s hs v.val) Q.val := by
  let read := (P.formEquiv b s hs).symm.trans (P.heldCoord s.1 hs)
  exact readings_on_chart read read.surjective
    (fun t => P.physicalWeakReading b q s hs imm onto u v (MC radius B (materialRawDecode (n := n) q) (Kmark s) t))
    (fun t => originalPolarRow (μ s.1).1.1 (P.cotangentReindex s hs u) (P.cotangentReindex s hs v.val) t.val)
    (fun w => w.val u v.val) (weakReading_apply (Forms s) (C₀ q s hs imm) onto u v)
    (fun w => P.toOriginalForm_apply b s hs w u v.val) Q

/-- A whole family of independent elected right readings remains
independent on the original reference-normal fiber. -/
theorem MaterialKernelPatch.physicalWeakReading_independent (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (onto : Surjective (C₀ q s hs imm)) {ι : Type*} (u : ι → Cov)
    (v : ∀ i,rightAt (Forms s) (C₀ q s hs imm) (u i))
    (ind : LinearIndependent ℝ (fun i => weakReading (Forms s) (C₀ q s hs imm) onto (u i) (v i))) :
    LinearIndependent ℝ (fun i => P.physicalWeakReading b q s hs imm onto (u i) (v i)) := by
  exact independent_dual_readings (P.normalCoord s imm)
    (fun i => weakReading (Forms s) (C₀ q s hs imm) onto (u i) (v i)) ind

/-- For each signed right direction, the weak component of the
unique solution of the complete transpose equation is its elected
physical reading on the entire normal fiber. -/
theorem MaterialKernelPatch.signed_weak_vector (width : lo<hi) (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (onto : Surjective (C₀ q s hs imm)) (gonto : Surjective (Hold (Kmark s)))
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ s.1).1.1)
    (u : Cov) (v : rightAt (Forms s) (C₀ q s hs imm) u) :
    let k := Kmark s
    let col := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray (materialRawDecode (n := n) q)
      (fun _ => physicalPulseCoordinate width k.2.2)
    let R := originalFourierResidual «D» raw z sf ds k.1 (fun l => (col l k.1).toLinearMap) k.2.1
    let F := completePacketOperator names basis (Hold k) R
    let L := originalPolarRow k.1 (P.cotangentReindex s hs u) (P.cotangentReindex s hs v.val)
    ∃! e : Fin h → ℝ,(∀ t,∑ i,e i*F t i=L t) ∧
      weakNormalCovector names basis e=P.physicalWeakReading b q s hs imm onto u v := by
  intro k col R F L
  exact lift_in_coordinates names basis (Hold k) R gonto
    (MC radius B (materialRawDecode (n := n) q) k).toLinearMap
    (electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray
      (materialRawDecode (n := n) q) (fun _ => k.2.2) k.1 k.2.1)
    (P.normalCoord s imm) (P.normalCoord s imm).injective
    ((P.formEquiv b s hs).symm.trans (P.heldCoord s.1 hs)) (C₀ q s hs imm) onto
    (fun _ => rfl) L (P.physicalWeakReading b q s hs imm onto u v)
    (P.physicalWeakReading_apply b q s hs imm onto u v)

theorem MaterialKernelPatch.physical_signed_groups (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (q : Parameter) (s : ChartSpace × Vel) (hq : (q,s.1)∈P.rawSource) (groups : P.signedGroupFiber b imm q s hq) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C' := C₀ q s hs imm
    let W := Forms s
    ∃ onto : Surjective C', ∀ (τ : C'.ker),τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),
      let S := univ∩(A:Set Cov)∩{x | (originalMaterialPivot (X := Cov) j).read x=1}
      ∃ (sheet : ExactSignedProjectiveSheet W C' τ sign S 96) (I : Type) (_ : Countable I)
        (bad : IntrinsicCubicBadCharts W C' (P.cubicBeta s) (P.cubicMask s) sheet.φ sheet.U I)
        (g : Fin (n/(17*96)) → SignedGroupMark W C' τ sign (bad.goodPart S) (P.cubicBeta s) (P.cubicMask s) 96),
        finrank ℝ A=n/9 ∧ sheet.d=n/9-1-96*96 ∧
        LinearIndependent ℝ (fun j : Fin (n/(17*96)) × Fin 96 => (g j.1).leftVector j.2) ∧
        LinearIndependent ℝ (fun j : Fin (n/(17*96)) × Fin 2 =>
          P.physicalWeakReading b q s hs imm onto (g j.1).u ((g j.1).rightPair j.2)) := by
  intro hs C' W
  exact signed_groups_in_coordinates n W C' (P.normalCoord s imm) (P.cubicBeta s) (P.cubicMask s) groups

end Registered
#print axioms MaterialKernelPatch.physicalWeakReading_apply
#print axioms MaterialKernelPatch.physicalWeakReading_independent
#print axioms MaterialKernelPatch.signed_weak_vector
#print axioms MaterialKernelPatch.physical_signed_groups

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
