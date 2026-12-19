import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumWindow
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData
import CriticalEmbedding.Coefficients.NativeGaussianCenterDerivative
import CriticalEmbedding.Coefficients.NativeOrdinaryGaussianReadings
import CriticalEmbedding.Coefficients.NativeGaussianUnitWitness
import CriticalEmbedding.Coefficients.NativeOriginalOrdinaryOpening
import CriticalEmbedding.Coefficients.NativeMovingGaussianMatrices
import CriticalEmbedding.Coefficients.NativePhysicalGaussianPhase
import CriticalEmbedding.Coefficients.NativeOriginalOpenedReserve
import CriticalEmbedding.Coefficients.NativeOrdinaryWeakBasis
import CriticalEmbedding.Coefficients.NativeOrdinaryProgramReserve

/-! Ordinary Gaussian spectra at an elected physical high group. The two
position and velocity matrices are evaluated in the original tangent
basis at this mark. Their ordinary rows are transported along a single
angular chart of the original compression. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter
open scoped Classical ContDiff BigOperators Topology

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option quotPrecheck false

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

-- Reuse the canonical norm and keep the original tensor equivalence opaque.
-- The physical equalities below are supplied by the native reading lemmas.
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.gaussianLeftTensor
  MaterialKernelPatch.gaussianNormalRead MaterialKernelPatch.movingGaussianMatrices
  MaterialKernelPatch.openedReadTables originalOpeningRiesz cubicKernelCoordinatesEquiv
  physicalFastCovector OriginalOpeningReserve openingReadTable
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray materialCubicForm
  MaterialKernelPatch.RawSignedProgram.gaussianMatrices

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

attribute [local irreducible] phaseRowGram physicalReadingForms columnsOfRealImag

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation "Two" => (Fin 2 → ℝ)

private theorem MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_from_germ
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (test : ↥Tang → Prop → Prop) (keep : ∀ᶠ v in 𝓝 (0:Tang),∀ g : Prop,g → test v g)
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinarySpectrumWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  exact L.reserve_to_spectrum w hx j names (normal w.1.2) (basis w.1.2) test
    (L.ordinary_reserve_from_germ w hw hx j hf names normal basis schur test keep good)

theorem MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_of_winning_group
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinarySpectrumAt w hx j names (normal w.1.2) (basis w.1.2) := by
  exact L.ordinary_spectrum_from_germ w hw hx j hf names normal basis schur (fun _ g => g)
    (.of_forall fun _ _ h => h) good

/-- The same physical branch can be opened inside any specified neighborhood
of zero in its true angular slice. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_inside
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (U : Set ↥Tang) (hU : U ∈ 𝓝 (0:Tang))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinarySpectrumWhere w hx j names (normal w.1.2) (basis w.1.2) (fun v g => v∈U ∧ g) := by
  exact L.ordinary_spectrum_from_germ w hw hx j hf names normal basis schur (fun v g => v∈U ∧ g)
    (by filter_upwards [hU] with v hv; exact fun _ hg => ⟨hv,hg⟩) good

theorem MaterialKernelPatch.RawSignedProgram.ordinary_reserve_inside
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (U : Set ↥Tang) (hU : U ∈ 𝓝 (0:Tang))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) (fun v g => v∈U ∧ g) := by
  exact L.ordinary_reserve_from_germ w hw hx j hf names normal basis schur (fun v g => v∈U ∧ g)
    (by filter_upwards [hU] with v hv; exact fun _ hg => ⟨hv,hg⟩) good

/-- At the first choice of ordinary centers the two weak readings of the
winning group separate the complete physical right space all along the
closed spectral interval. The mark, angular slice, and opened tensors
are those of the selected group. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_weak_reserve_inside
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (U : Set ↥Tang) (hU : U ∈ 𝓝 (0:Tang))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) (fun v g =>
      v∈U ∧ g ∧ P.weakRightSeparated b w.1.1 w.1.2 hx imm (L.u j w+(v:Cov))) := by
  classical
  obtain ⟨ψ,r,l,d₂,dir,center,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,rows,buy⟩ :=
    L.ordinary_reserve_inside w hw hx j hf names normal basis schur U hU good
  let ξ := fun v : ℝ×ℝ => L.u j w+(ψ v:Cov)
  have at₀ := rows.2 (0,0) (Metric.mem_ball_self pr)
  have su : ContinuousAt ξ (0,0) :=
    continuousAt_const.add ((Tang).subtypeL.continuous.continuousAt.comp at₀.1.continuousAt)
  have germ := L.opened_weak_basis_germ w hw j ξ r (center 0).1 (center 0).2 su
    (fun i => (at₀.2.1 i).continuousAt)
  obtain ⟨ε',hε',weakOn⟩ := Metric.mem_nhds_iff.mp germ
  let cap := min radius ε'
  have positive : 0<cap := lt_min pr hε'
  obtain ⟨sur,_,_⟩ := (L.physical w hw).choose_spec.2.2.2.2
  refine ⟨ψ,r,l,d₂,dir,center,a₀,c₀,c₁,cap,gain,ind,positive,pg,
    fun t ht => low t (ht.trans (min_le_left _ _)),
    ⟨rows.1,fun y hy => rows.2 y (Metric.ball_subset_ball (min_le_left _ _) hy)⟩,?_⟩
  intro α hα
  let β := min α ε'
  have small := buy β (lt_min hα hε')
  have sameCap : min β radius=min α cap := by simp only [β,cap,min_assoc,min_left_comm,min_comm]
  rw [sameCap] at small
  apply OriginalOpeningReserve.map_in_ball small
  intro y «near» geom
  have inBall := Metric.ball_subset_ball ((min_le_right α cap).trans (min_le_right radius ε')) «near»
  have separated := weakOn inBall
  let cot := Cot w hx
  let K := rightAt (W_at w) (C_at w hx) (ξ y)
  have rank : finrank ℝ K=2 :=
    (K.equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.trans geom.2.2.2.2.1
  have right (i : Fin 2) : r y i∈K := by
    obtain ⟨v,hv,eq⟩ := geom.2.2.2.2.2.1 i
    have he : v = r y i := cot.injective eq
    exact he ▸ hv
  exact ⟨geom.1,geom.2,P.weakRightSeparated_of_basis b w.1.1 w.1.2 hx imm sur
    (ξ y) (r y) rank right separated⟩

end Program
end MaterialPatchProofs

section PhysicalMarks

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {base : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {sign : ℝ}
local notation "At" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "Pick" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "OpAt" P:arg p:arg a:arg ha:arg => (P).cubicCompression b p (Pick P p a)
  ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance ordinaryMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- At a winning original unit mark, retain the physical chart and
stress identification when buying the ordinary spectrum. All Gaussian
rows and their angular continuation use the candidate that reached
this mark. -/
theorem OriginalGaussianUnitAt.ordinary_spectrum (y : At)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm base sign y) :
    ∃ (μ : ChartSpace → UnitMark) (P : OrdinaryPatch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
      let s := Pick P base a
      let cmp := OpAt P base a ha
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane
            (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) piv) (P.cubicBeta s) (P.cubicMask s) n)
          (L : P.RawSignedProgram b base a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
          (w.1.val,w.2)∈L.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧
          L.ordinarySpectrumAt (w.1.val,w.2) w.1.property j Names
            (originalGaussianBasis (n := n) (M := M) (f := f) imm (μ w.1.val.2).1.1) (originalGaussianTangent b (μ w.1.val.2).1.1) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,mem,hit,j,schur,_,rank,ind,_⟩ := success
  let normal := fun (x : ChartSpace) => originalGaussianBasis (n := n) (M := M) (f := f) imm (μ x).1.1
  let coords := fun (x : ChartSpace) => originalGaussianTangent b (μ x).1.1
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,j,mem,hit,
    L.ordinary_spectrum_of_winning_group (w.1.val,w.2) mem w.1.property j hf Names normal coords schur ⟨rank,ind⟩⟩

end PhysicalMarks

#print axioms OriginalOpeningReserve.map_in_ball
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_reserve_inside
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_weak_reserve_inside
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_inside
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_spectrum_of_winning_group
#print axioms OriginalGaussianUnitAt.ordinary_spectrum

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
