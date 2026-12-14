import CriticalEmbedding.Coefficients.NativeOriginalWeakNorm
import CriticalEmbedding.Coefficients.NativeOriginalLeftEnergy
import CriticalEmbedding.Coefficients.NativeMovingSignedFloors
import CriticalEmbedding.Coefficients.NativeGaussianJointPacket

/-! Quantitative frame bounds in the prescribed stress metric and the original reference-normal space. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/- The two witnesses of membership in the same raw source agree by proof
irrelevance. Keep the two right-hand certificates with their reading and
fix the common constant before choosing a point of the compact set. -/
private theorem common_group_lower_bound {Y U V : Type*} [Norm U] [Norm V]
    (K : Set Y) (valid : Y → Prop)
    (bounds : ∀ y, valid y → ℝ → Prop)
    (sur rows : ∀ y, valid y → Prop)
    (energy : ∀ y, valid y → U → ℝ)
    (reading : ∀ y (h : valid y), sur y h → rows y h → V → ℝ)
    (mono : ∀ y (h : valid y) (a b : ℝ), a ≤ b → bounds y h b → bounds y h a)
    (left : ∃ a : ℝ, 0 < a ∧ ∀ y ∈ K, ∃ h : valid y,
      ∀ t : U, ‖t‖ = 1 → a ≤ energy y h t)
    (right : ∃ b : ℝ, 0 < b ∧ ∀ y ∈ K, ∃ h : valid y,
      bounds y h b ∧ ∃ (s : sur y h) (r : rows y h),
        ∀ t : V, ‖t‖ = 1 → b ≤ reading y h s r t) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∃ h : valid y,
      bounds y h c ∧ (∀ t : U, ‖t‖ = 1 → c ≤ energy y h t) ∧
      ∃ (s : sur y h) (r : rows y h), ∀ t : V, ‖t‖ = 1 → c ≤ reading y h s r t := by
  obtain ⟨a, ha, low⟩ := left
  obtain ⟨b, hb, dual⟩ := right
  have le₁ : min a b ≤ a := min_le_left _ _
  have le₂ : min a b ≤ b := min_le_right _ _
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro y hy
  obtain ⟨_, atLeft⟩ := low y hy
  obtain ⟨h, floors, s, r, atRight⟩ := dual y hy
  exact ⟨h, mono y h _ _ le₂ floors, fun t ht => le₁.trans (atLeft t ht),
    s, r, fun t ht => le₂.trans (atRight t ht)⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=basisArg) (P:=patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Pos" => Fin (finrank ℝ P.domain)

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

attribute [local irreducible] MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.nativeStressAtMark MaterialKernelPatch.physicalWeakReading
  MaterialKernelPatch.RawSignedProgram.floorAt

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- The four numerical inequalities and both original geometric norms
hold on the same compact set with a single strictly positive constant. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_group_norms
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : G×Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left i.1 w i.2)))).val
      let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
      L.floorAt w hx κ ∧
        (∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤stressMetricForm g (k₀ w).1 (∑ i,t i • frame i) (∑ i,t i • frame i)) ∧
        ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
          let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
          ∀ t : G×Fin 2 → ℝ,‖t‖=1 → κ≤‖(∑ i,t i • weak i).toContinuousLinearMap‖ := by
  let sur (w : Z) (hx : w.1∈P.rawSource) : Prop := Surjective (C_at w hx)
  let rows (w : Z) (hx : w.1∈P.rawSource) : Prop :=
    ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)
  let energy (w : Z) (hx : w.1∈P.rawSource) (t : G×Fin 96 → ℝ) :=
    let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
    let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
    let frame := fun i : G×Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left i.1 w i.2)))).val
    stressMetricForm g (μ w.1.2).1.1 (∑ i,t i • frame i) (∑ i,t i • frame i)
  let reading (w : Z) (hx : w.1∈P.rawSource) (s : sur w hx) (r : rows w hx) (t : G×Fin 2 → ℝ) :=
    let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
    let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm s (L.u i.1 w) ⟨_,r i.1 i.2⟩
    ‖(∑ i,t i • weak i).toContinuousLinearMap‖
  exact common_group_lower_bound (U := G×Fin 96 → ℝ) (V := G×Fin 2 → ℝ)
    K (fun w => w.1∈P.rawSource) L.floorAt sur rows energy reading
    (fun w hx c k => L.floorAt_mono (w := w) (hx := hx) (κ := k) (η := c))
    (L.compact_original_left_energy (g := g) K compact sub)
    (L.compact_weak_with_floors width spray hf hflag hsite hinner hsol K compact sub)

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_group_norms

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
