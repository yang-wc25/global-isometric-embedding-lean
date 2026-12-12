import CriticalEmbedding.Coefficients.NativeCubicPlaneSlices
import CriticalEmbedding.Coefficients.NativeSignedCubicDescent

/-! # Independent physical groups on the selected signed material plane

The thin-plane exception is fixed before the high node or signed sheet
is chosen. The sheet, the lower-dimensional cubic failure charts, and
the two independent readings of every group use that same plane.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Groups

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance groupHeldAdd : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

/-- The linear readout and the affine offset in the elected record
imply immersion of its actual parametrization. -/
theorem signed_projective_sheet_immersed {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    (Q : ExactSignedProjectiveSheet W C τ sign S r) (analytic : AnalyticOnNhd ℝ Q.φ Q.U) :
    ∀ y∈Q.U,Injective (fderiv ℝ Q.φ y) := by
  intro y hy
  have hψ := (analytic y hy).differentiableAt.hasFDerivAt
  have idEq : (fun z => Q.read (Q.φ z)+Q.offset)=ᶠ[𝓝 y] id := by
    filter_upwards [Q.openU.mem_nhds hy] with z hz
    exact Q.read_eq z hz
  have readDiff := (Q.read.hasFDerivAt.comp y hψ).add_const Q.offset
  have readId : HasFDerivAt id (Q.read.comp (fderiv ℝ Q.φ y)) y :=
    readDiff.congr_of_eventuallyEq idEq.symm
  have chain := readId.unique (hasFDerivAt_id y)
  intro a b he
  have z := congrArg Q.read he
  change (Q.read.comp (fderiv ℝ Q.φ y)) a=(Q.read.comp (fderiv ℝ Q.φ y)) b at z
  rwa [chain] at z

/-- The two costs of the independent left bases and right readings. -/
theorem signed_material_group_fees {n : ℕ} (tail : 1000000000000≤n) :
    96*(n/(17*96))+n<(n/9-1-96*96)+97*n/100 ∧
    2*(n/(17*96))+13603*(Nat.sqrt n+1)<n/9-1-96*96 := by
  have ht : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hs : 1000000*Nat.sqrt n≤n :=
    (Nat.mul_le_mul_right (Nat.sqrt n) ht).trans (by simpa only [pow_two] using Nat.sqrt_le' n)
  omega

def signedCubicGroups (hC : Surjective C) (τ : C.ker) (sign : ℝ) (S : Set X) (β : J → X)
    (mask : J → ℝ) (n : ℕ) : Prop :=
  ∃ (Q : ExactSignedProjectiveSheet W C τ sign S 96) (I : Type u) (_ : Countable I)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U I),
    Q.d=n/9-1-96*96 ∧
    ∃ v : Fin (n/(17*96)) → SignedGroupMark W C τ sign (Z.goodPart S) β mask 96,
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 96 => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 2 => (v z.1).reading hC z.2)

private theorem signed_sheet_charts_at_dim {P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ}
    {τ : C.ker} {sign : ℝ} {S : Set X} {h p : ℕ} {r : ℕ} {L : X →L[ℝ] RealChartSpace p}
    {a : RealChartSpace p} {β : J → X} {mask : J → ℝ}
    (charts : ∀ (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),
      IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
      (∀ y∈U,φ y∈regularCubicDirections W C P pivot r) →
      (∀ y∈U,φ y∈translatedMaterialPlane pivot.read L a) →
        ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I))
    (Q : ExactSignedProjectiveSheet W C τ sign S r) (dim : Q.d=h) (an : AnalyticOnNhd ℝ Q.φ Q.U)
    (regular : ∀ y∈Q.U,Q.φ y∈regularCubicDirections W C P pivot r)
    (plane : ∀ y∈Q.U,Q.φ y∈translatedMaterialPlane pivot.read L a) :
    ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask Q.φ Q.U I) := by
  subst h
  exact charts Q.U Q.φ Q.openU an (signed_projective_sheet_immersed W C Q an) regular plane

/-- On any elected translation, a signed regular high node gives all
of the groups together. No group-specific exceptional set is charged. -/
theorem elect_material_groups_on_plane {n : ℕ} (tail : 1000000000000≤n)
    (hC : Surjective C) (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (β : J → X) (mask : J → ℝ) (L : X →L[ℝ] RealChartSpace (n-n/9))
    (span : Surjective (L.toLinearMap.comp pivot.read.ker.subtype))
    (a : RealChartSpace (n-n/9))
    (charts : ∀ (U : Set (RealChartSpace (n/9-1-96*96))) (φ : RealChartSpace (n/9-1-96*96) → X),
      IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
      (∀ y∈U,φ y∈regularCubicDirections W C P pivot 96) →
      (∀ y∈U,φ y∈translatedMaterialPlane pivot.read L a) →
        ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I))
    (dimX : finrank ℝ X=n) (dimW : finrank ℝ W=2*n-1) (square : finrank ℝ C.ker=n)
    (symm : ∀ Q : W, ∀ v w : X,Q.val v w=Q.val w v)
    (double : ∀ v w : X,LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w)≤13603*(Nat.sqrt n+1))
    (minrank : ∀ Q : C.ker,Q≠0 → 97*n/100≤finrank ℝ (kernelForm W C Q).range)
    (τ : C.ker) (sign : ℝ) (G : Set X) (openG : IsOpen G) (u : X)
    (base : u∈G) (inPlane : u∈translatedMaterialPlane pivot.read L a) (normed : pivot.read u=1)
    (strict : 0<sign*kernelForm W C τ u u) (high : 96≤finrank ℝ (rightAt W C u))
    (onD : Surjective (intrinsicTerminalSchur W (translatedMaterialPlane pivot.read L a) C u))
    (onP : Surjective (intrinsicTerminalSchur W P C u)) :
    signedCubicGroups W C hC τ sign (G∩(translatedMaterialPlane pivot.read L a:Set X)∩{x | pivot.read x=1}) β mask n := by
  let «D» := translatedMaterialPlane pivot.read L a
  let S := G∩(«D»:Set X)∩{x | pivot.read x=1}
  have dim := translatedMaterialPlane_finrank pivot.read L span a
  have dk : finrank ℝ «D»=n/9 := by change finrank ℝ «D»+(n-n/9)=finrank ℝ X at dim; omega
  obtain ⟨Q,dimQ,analytic,_,onReg⟩ := original_plane_signed_projective_sheet W C
    (square.trans dimX.symm) «D» P pivot u inPlane normed τ sign strict high rfl onD onP G openG base
  have hd : Q.d=n/9-1-96*96 := by
    have dimPlane : Q.d+1+96*96=n/9 := dimQ.trans dk
    omega
  have regular (y) (hy : y∈Q.U) : Q.φ y∈regularCubicDirections W C P pivot 96 :=
    ⟨(Q.onSheet y hy).2,Q.rightDimension y hy,onReg y hy⟩
  obtain ⟨I,c,⟨Z⟩⟩ := signed_sheet_charts_at_dim W C charts Q hd analytic regular (fun y hy => (Q.onSheet y hy).1.2)
  letI : Countable I := c
  obtain ⟨hLeft,hRight⟩ := signed_material_group_fees tail
  have stressDim : finrank ℝ W=2*finrank ℝ X-1 := by rw [dimX]; exact dimW
  have step := signedGroupStep_outside_cubic_bad_charts W C hC τ sign S β mask 96 (97*n/100)
    (n/(17*96)) (13603*(Nat.sqrt n+1)) Q Z stressDim (square.trans dimX.symm) symm
    (by decide) minrank double (by simpa only [hd,dimX] using hLeft) (by simpa only [hd] using hRight)
  exact ⟨Q,I,c,Z,hd,exists_independent_signed_groups W C hC τ sign (Z.goodPart S) β mask 96 (n/(17*96)) step⟩

private theorem ae_groups_of_plane_charts {n : ℕ} (tail : 1000000000000≤n)
    (hC : Surjective C) (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (β : J → X) (mask : J → ℝ) (L : X →L[ℝ] RealChartSpace (n-n/9))
    (span : Surjective (L.toLinearMap.comp pivot.read.ker.subtype))
    (thin : ∀ᵐ a : RealChartSpace (n-n/9), ∀ (U : Set (RealChartSpace (n/9-1-96*96))) (φ : RealChartSpace (n/9-1-96*96) → X),
      IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
      (∀ y∈U,φ y∈regularCubicDirections W C P pivot 96) →
      (∀ y∈U,φ y∈translatedMaterialPlane pivot.read L a) →
        ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I))
    (dims : finrank ℝ X=n ∧ finrank ℝ W=2*n-1 ∧ finrank ℝ C.ker=n ∧
      (∀ (Q : W) v w,Q.val v w=Q.val w v) ∧
      (∀ v : X,v≠0 → finrank ℝ (W.subtype.flip v).ker≤n-1+13603*(Nat.sqrt n+1)) ∧
      (∀ v w : X,LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w)≤13603*(Nat.sqrt n+1)) ∧
      ∀ Q : C.ker,Q≠0 → 97*n/100≤finrank ℝ (kernelForm W C Q).range) :
    ∀ᵐ a : RealChartSpace (n-n/9),
      let A := translatedMaterialPlane pivot.read L a
      finrank ℝ A=n/9 ∧ ∀ (τ : C.ker) (sign : ℝ) (G : Set X) (u : X),
      IsOpen G → u∈G → u∈A → pivot.read u=1 → 0<sign*kernelForm W C τ u u →
      96≤finrank ℝ (rightAt W C u) → Surjective (intrinsicTerminalSchur W A C u) →
      Surjective (intrinsicTerminalSchur W P C u) →
      signedCubicGroups W C hC τ sign (G∩(A:Set X)∩{x | pivot.read x=1}) β mask n := by
  obtain ⟨dimX,dimW,square,symm,_,double,minrank⟩ := dims
  filter_upwards [thin] with a charts
  let A := translatedMaterialPlane pivot.read L a
  have dim := translatedMaterialPlane_finrank pivot.read L span a
  refine ⟨by change finrank ℝ A+(n-n/9)=finrank ℝ X at dim; omega,?_⟩
  intro τ sign G u openG base inside hu strict high onA onR
  exact elect_material_groups_on_plane W C tail hC P pivot β mask
    L span a charts dimX dimW square symm double minrank τ sign G openG u base inside hu strict high onA onR

end Groups
open Bundle Manifold Matrix CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open CategoryTheory
open scoped Manifold

local notation "UnitSlow" => M × Icc (0 : ℝ) 1
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section Patch
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

/-- Almost every parameter in this actual plane family works before
the stress, sign, neighborhood or high point is nominated. The output
contains all left vectors and both weak readings of all groups. -/
theorem MaterialKernelPatch.ae_original_signed_groups_from_high_node
    (tail : 1000000000000≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {κ : ℝ} (geom : Runtime κ) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (second : (P.rawRead (q,s.1)).2=s.2) (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (pivot : CubicWitnessPivot Cov ℝ)
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,(q,φ w)∉P.ambientFailures b (fun _ => pivot) univ imm)
    (L : Cov →L[ℝ] RealChartSpace (n-n/9)) (span : Surjective (L.toLinearMap.comp pivot.read.ker.subtype)) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    ∃ hC : Surjective C₀,∀ᵐ a : RealChartSpace (n-n/9),
      let A := translatedMaterialPlane pivot.read L a
      finrank ℝ A=n/9 ∧ ∀ (τ : C₀.ker) (sign : ℝ) (G : Set Cov) (u : Cov),
      IsOpen G → u∈G → u∈A → pivot.read u=1 → 0<sign*kernelForm W C₀ τ u u →
      96≤finrank ℝ (rightAt W C₀ u) → Surjective (intrinsicTerminalSchur W A C₀ u) →
      Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ u) →
      signedCubicGroups W C₀ hC τ sign (G∩(A:Set Cov)∩{x | pivot.read x=1}) (P.cubicBeta s) (P.cubicMask s) n := by
  intro W hs C₀
  have hC : Surjective C₀ := (P.normalCoord s imm).surjective.comp (P.formCompression_onto b
    (materialRawDecode (n := n) q) s hs onto)
  exact ⟨hC, ae_groups_of_plane_charts W C₀ tail hC (RegSpace P s) pivot (P.cubicBeta s)
    (P.cubicMask s) L span
    (P.ae_original_slice_bad_charts b g (Nat.le_trans (by decide : 1000000000≤1000000000000) tail)
      imm geom q s hq second onto pivot fiber L)
    (P.original_direction_geometry b g (Nat.le_trans (by decide : 2≤1000000000000) tail)
      imm geom q s hq onto)⟩

end Patch

#print axioms signed_material_group_fees
#print axioms signed_projective_sheet_immersed
#print axioms elect_material_groups_on_plane
#print axioms MaterialKernelPatch.ae_original_signed_groups_from_high_node

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
