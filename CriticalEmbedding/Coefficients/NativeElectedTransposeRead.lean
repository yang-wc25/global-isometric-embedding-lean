import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import CriticalEmbedding.Coefficients.NativePaidCubicMinors
import CriticalEmbedding.Coefficients.NativeGaussianRawReadings
import CriticalEmbedding.Coefficients.NativeGaussianJointPacket
import CriticalEmbedding.Coefficients.NativeSignedWeakReaders
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import CriticalEmbedding.Coefficients.NativeRotatedResidualDerivative
import CriticalEmbedding.Coefficients.NativeSmoothNormalCoefficients
import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeCubicFrameCover
import CriticalEmbedding.Coefficients.NativeTransportedTranspose
import CriticalEmbedding.Coefficients.NativeNormalCoefficientVariation

/-! Reading the material and angular derivatives with the normal
coefficients recovered from this complete elected packet. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress NativeStress.ElectedRows
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
open scoped AtlasParameterInstances

private theorem transpose_register_speed
    {E V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [ChartedSpace E P]
    [T2Space P] [IsManifold 𝓘(ℝ,E) ∞ P]
    {c x : P} (hx : x ∈ (extChartAt 𝓘(ℝ,E) c).source) (g : P → V)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g) (v : E) :
    fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ,E) c).symm) (extChartAt 𝓘(ℝ,E) c x) v =
      mvfderiv 𝓘(ℝ,E) g x ((chart_tangent_equiv hx).choose.symm v) := by
  let e := extChartAt 𝓘(ℝ,E) c
  let T := (chart_tangent_equiv hx).choose
  have diff : DifferentiableAt ℝ (g ∘ e.symm) (e x) :=
    (((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ,E)) c).mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e x :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hx)
  have repr : (g ∘ e.symm) ∘ e =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (extChartAt_source_mem_nhds' hx) fun y hy => congrArg g (e.left_inv hy)
  have chain : mvfderiv 𝓘(ℝ,E) g x =
      (fderiv ℝ (g ∘ e.symm) (e x)).comp (mvfderiv 𝓘(ℝ,E) e x) := by
    have same : mvfderiv 𝓘(ℝ,E) ((g ∘ e.symm) ∘ e) x = mvfderiv 𝓘(ℝ,E) g x := by
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun (repr.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,V))) w
    rw [←same,mvfderiv_comp x diff.mdifferentiableAt he,mvfderiv_eq_fderiv] <;> rfl
  have tangent : mvfderiv 𝓘(ℝ,E) e x (T.symm v) = v :=
    (DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec.symm (T.symm v)).trans (T.apply_symm_apply v)
  rw [chain,ContinuousLinearMap.comp_apply,tangent]

/-- For arbitrary material coordinates, without a rotation hypothesis,
the complete row map is onto exactly when its paid part and its restriction
to the original paid kernel are both onto. -/
theorem complete_packet_surjective_iff {h m₀ r : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m₀+1) → ℝ)) (R : V →ₗ[ℝ] W) :
    Surjective (completePacketOperator names basis G R) ↔
      Surjective G ∧ Surjective (R.domRestrict G.ker) := by
  constructor
  · intro onto
    have solve (y : Fin (m₀+1) → ℝ) (w : W) : ∃ v, G v = y ∧ R v = w := by
      obtain ⟨v,hv⟩ := onto (completePacketCoordinates names basis (y,w))
      have eq : (G v,R v) = (y,w) :=
        (completePacketCoordinates names basis).injective
          ((completePacketCoordinates_read names basis G R v).trans hv)
      exact ⟨v,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    constructor
    · intro y
      obtain ⟨v,hv,_⟩ := solve y 0
      exact ⟨v,hv⟩
    · intro w
      obtain ⟨v,hv,hw⟩ := solve 0 w
      exact ⟨⟨v,hv⟩,hw⟩
  · rintro ⟨paid,weak⟩
    intro target
    obtain ⟨⟨y,w⟩,ht⟩ := (completePacketCoordinates names basis).surjective target
    obtain ⟨v,hv⟩ := paid y
    obtain ⟨u,hu⟩ := weak (w - R v)
    change R u.val = w - R v at hu
    have eq : (G (u.val + v),R (u.val + v)) = (y,w) := by
      rw [map_add, show G u.val = 0 from u.property, zero_add, hv, map_add, hu, sub_add_cancel]
    refine ⟨u.val + v, ?_⟩
    exact (completePacketCoordinates_read names basis G R (u.val + v)).symm.trans
      ((congrArg (completePacketCoordinates names basis) eq).trans ht)

private theorem transpose_packet_iff {h m r : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) (L : V →ₗ[ℝ] ℝ) (paid : Surjective G) :
    let F := completePacketOperator names basis G R
    let e := NativeNormalCoefficients.coefficients F.toContinuousLinearMap L.toContinuousLinearMap
    (Surjective F ∧ ((∀ T : F.ker,L T.val=0) ↔
      (∀ T,∑ j,e j*F T j=L T) ∧
      (∀ T : G.ker,weakNormalCovector names basis e (R T.val)=L T.val) ∧
      ∀ e' : Fin h → ℝ,(∀ T,∑ j,e' j*F T j=L T) → e'=e)) ↔ Surjective (R.domRestrict G.ker) := by
  intro F e
  constructor
  · intro hsol
    exact ((complete_packet_surjective_iff names basis G R).mp hsol.1).2
  intro ontoR
  have onto : Surjective F := (complete_packet_surjective_iff names basis G R).mpr ⟨paid,ontoR⟩
  refine ⟨onto,?_,?_⟩
  · intro kernel
    obtain ⟨e',rep,one⟩ := (packetNormalCoefficient_iff F onto L).mpr kernel
    have same : e=e' := NativeNormalCoefficients.coefficients_unique F.toContinuousLinearMap onto
      L.toContinuousLinearMap e' rep
    rw [same]
    exact ⟨rep,(weakNormalCovector_unique names basis G R ontoR L e' rep).1,one⟩
  · rintro ⟨rep,-,-⟩ T
    rw [←rep T.val,show F T.val=0 from T.property]
    simp

private theorem read_estimate {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Z →L[ℝ] ℝ) (b : W →L[ℝ] ℝ) (H J : X →L[ℝ] Z) (R T : X →L[ℝ] W)
    (Q : X) (s B₁ B₂ r : ℝ) (hH : ‖s • H-J‖≤s*B₁*r) (hR : ‖s • R-T‖≤s*B₂*r) :
    |s*(a (H Q)+b (R Q))-(a (J Q)+b (T Q))| ≤ s*(‖a‖*B₁+‖b‖*B₂)*r*‖Q‖ := by
  have eval₁ : a ((s • H-J) Q)=s*a (H Q)-a (J Q) := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
  have eval₂ : b ((s • R-T) Q)=s*b (R Q)-b (T Q) := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
  have first := (a.le_opNorm ((s • H-J) Q)).trans (mul_le_mul_of_nonneg_left
    (((s • H-J).le_opNorm Q).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg Q))) (norm_nonneg a))
  have second := (b.le_opNorm ((s • R-T) Q)).trans (mul_le_mul_of_nonneg_left
    (((s • R-T).le_opNorm Q).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg Q))) (norm_nonneg b))
  calc
    _ = |a ((s • H-J) Q)+b ((s • R-T) Q)| := by rw [eval₁,eval₂]; congr 1; ring
    _ ≤ |a ((s • H-J) Q)|+|b ((s • R-T) Q)| := abs_add_le _ _
    _ ≤ _ := (add_le_add first second).trans_eq (by ring)


attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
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
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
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
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw
local notation "Hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε

/-- Chart speeds and intrinsic material speeds agree in the complete
original register. -/
theorem masterSpeed_in_chart (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c x : M) (hx : x∈(extChartAt IM c).source) (v : Model) :
    fderiv ℝ (Φ ∘ (extChartAt IM c).symm) (extChartAt IM c x) v=
      mvfderiv IM Φ x ((chart_tangent_equiv hx).choose.symm v) := by
  exact transpose_register_speed hx Φ (masterSlowMap_smooth axis raw hf) v

section RotationPredicate
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 AngularPolynomial
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
open Module MeasureTheory CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped MeasureTheory
local notation "Marks" => PaidMark n M lo hi

private abbrev transposeMaterialPivot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (i : Fin (finrank ℝ X)) : CubicWitnessPivot X ℝ :=
  { read := (Module.finBasis ℝ X).coord i
    center := Module.finBasis ℝ X i
    normalized := by simp }

local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "MarkModel" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "TransposePatch" e:arg => MaterialKernelPatch «D» raw z m ρ sf θ d ds e δ C code (f := f)
local notation "D₄" => (n-1-96*96)
local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "Pivots" => (Fin 4 → Fin (Module.finrank ℝ Cov))
local notation "allPivots" => (fun (e : Pivots) (j : Fin 4) => transposeMaterialPivot (X := Cov) (e j))

-- Expand the entire OriginalFourRotation predicate here. The transpose
-- calculation consumes only the compression component, and the caller
-- still supplies every pivot, all the marked charts and the same q.
private abbrev TransposeFourRotation (e : ℝ) (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  (∀ v : UnitMark,
    (∀ i,seedColumnEnergy ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 i)=((Rads radius ord) i v.1)^2) ∧
    (∀ i,3≤Module.finrank ℝ ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 i).toLinearMap.range) ∧
    Surjective (SmallEndpoint.weak (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds e δ C f
      (fun i => columnCoordinates ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
    NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B (materialRawDecode (n := n) q) v) ∧
  (∀ k : Marks,(∀ i,3≤Module.finrank ℝ
    (materialSpray (f := f) radius B (materialRawDecode (n := n) q) (k.1,k.2.2) i).toLinearMap.range) ∧
    Surjective (materialCompression «D» raw z m ρ sf θ d ds e δ C code (f := f) radius B (materialRawDecode (n := n) q) k)) ∧
  ∃ centers : Finset ((M×Angles)×M),∃ (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type)
    (charts : ∀ j : ↥centers,L j → (TransposePatch e) ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : Marks,∃ j : ↥centers,∃ x∈U j,∃ l : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(charts j l).rawSource) ∧
    ∀ (T : Set (Fin 4 → RealChartSpace D₄)) (φ : (Fin 4 → RealChartSpace D₄) → Directions)
      (x : Fin 4 → RealChartSpace D₄),IsOpen T → x∈T → ContDiffAt ℝ ∞ φ x →
      Injective (fderiv ℝ φ x) → ∃ w∈T,∀ j l (p : Pivots),
        (q,φ w)∉(charts j l).ambientFailures b (allPivots p) univ imm

end RotationPredicate

variable (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B)
  (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (rot : TransposeFourRotation b «D» raw z m ρ sf θ d ds δ C code ε (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B imm q)

local notation "A" => frameRawDecode (n := n) q
local notation "Col" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray A

/-- Without fixing an elected rotation, full recovery at this mark is
equivalent to surjectivity of the material compression at this mark. -/
theorem physical_transpose_solution_iff (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (p : M → Icc lo₄ hi₄) (x : M) (a : Angles) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x)
    (ξ η : TangentSpace IM x →L[ℝ] ℝ) :
    let t := fun y => physicalPulseCoordinate width (p y)
    let G := Hold (x,a,p x)
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => (Col t l x).toLinearMap) a
    let F := completePacketOperator names basis G R
    let L := packetPolarRow x ξ η
    let e := NativeNormalCoefficients.coefficients F.toContinuousLinearMap L.toContinuousLinearMap
    (Surjective F ∧ ((∀ T : F.ker,L T.val=0) ↔
      (∀ T,∑ j,e j*F T j=L T) ∧
      (∀ T : G.ker,weakNormalCovector names basis e (R T.val)=L T.val) ∧
      ∀ e' : Fin h → ℝ,(∀ T,∑ j,e' j*F T j=L T) → e'=e)) ↔
      Surjective (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
        radius B A (x,a,p x)) := by
  intro t G R F L e
  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 (x,a,p x)).1).1
  have agree : R.domRestrict G.ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B A (x,a,p x)).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray A p x a
  refine (transpose_packet_iff names basis G R L held.1).trans ?_
  rw [agree] <;> rfl

include rot in
/-- For the elected coupling and all physical phases, the canonical
transpose recovery is the unique full physical coefficient vector. Its
weak action on the held kernel is the original polar equation. -/
theorem physical_transpose_solution (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (p : M → Icc lo₄ hi₄) (x : M) (a : Angles) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x)
    (ξ η : TangentSpace IM x →L[ℝ] ℝ) :
    let t := fun y => physicalPulseCoordinate width (p y)
    let G := Hold (x,a,p x)
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => (Col t l x).toLinearMap) a
    let F := completePacketOperator names basis G R
    let L := packetPolarRow x ξ η
    let e := NativeNormalCoefficients.coefficients F.toContinuousLinearMap L.toContinuousLinearMap
    Surjective F ∧ ((∀ T : F.ker,L T.val=0) ↔
      (∀ T,∑ j,e j*F T j=L T) ∧
      (∀ T : G.ker,weakNormalCovector names basis e (R T.val)=L T.val) ∧
      ∀ e' : Fin h → ℝ,(∀ T,∑ j,e' j*F T j=L T) → e'=e) := by
  exact (physical_transpose_solution_iff (b := b) («D» := «D») (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ)
    (C := C) (code := code) (seed := seed) (g := g) (radius := radius) (B := B) (spray := spray)
    (q := q) weight rad geom p x a names basis ξ η).mpr (rot.2.1 (x,a,p x)).2

/-- Both readings act on a fixed reference space at the nominated
point. Projecting the horizontal part there extends the physical
covector without choosing a normal frame at any other point. -/
def physicalPaidReader {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (e : Fin h → ℝ) : EuclideanSpace ℝ (Fin (m₀+1)) →L[ℝ] ℝ :=
  (paidNormalCovector names e).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m₀+1) => ℝ)).toContinuousLinearMap

def physicalWeakReader (x : M) {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) : Amb →L[ℝ] ℝ :=
  (weakNormalCovector names basis e).toContinuousLinearMap.comp (Nrm x).orthogonalProjectionOnto

theorem physicalWeakReader_on_normal (x : M) {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (v : Nrm x) :
    physicalWeakReader (f := f) x names basis e (v:Amb) = weakNormalCovector names basis e v := by
  change weakNormalCovector names basis e ((Nrm x).orthogonalProjectionOnto v)=_
  rw [(Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self v]

section Trace

variable {N : ℕ} (data : Recipe M «D».beforePulse 4) (cols : InitialColumns M N «D».beforePulse 4)
  (initial : M → CriticalEmbedding.E N) (st : State M N) (valid : cols.Valid (n := n) data initial)
  (carry : Carries (n := n) initial st) (rp : Installation.FiniteInstallationFamily.Scale) (c : M)

local notation "pulse" => incomingPulseMark data cols initial st valid carry rp
local notation "time" => (fun x : M => physicalPulseCoordinate width (pulse x))
local notation "chart" => extChartAt IM c
local notation "p₀" => (fun u : Model => (pulse ((chart).symm u)).val)
local notation "φ" => (Φ ∘ (chart).symm)
local notation "H" => nativeIntegerHeldChart (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
local notation "R" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray A time b c

/-- The two slow errors in the complete elected frame, tested by the
same physical normal coefficient e. The price is set before the terminal
width. All normal frames and coordinate vectors occur after the point. -/
theorem physical_transpose_slow_price
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (nativeWindowSolution «D» raw z m ρ θ ds ε))
    (K : Set M) (hK : IsCompact K) (subK : K⊆(chart).source) :
    ∃ B₁ B₂ : ℝ,0<B₁ ∧ 0<B₂ ∧ ∀ x∈K,∀ s : ℝ,0<s →
      ∀ (r h : ℕ) (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
        (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ)
        (Q : StressCoordinateModel n) (v : Model),
      let u := chart x
      let a := centeredMaterialAngle Φ s x
      let J := physicalPaidReader names e
      let T := physicalWeakReader (f := f) x names basis e
      let dG := fderiv ℝ (scaledMaterialTrace H φ p₀ s u a) u v
      let dR := fderiv ℝ (scaledMaterialTrace R φ (fun _ => 0) s u a) u v
      let fastG := fderiv ℝ H (u,a,p₀ u) (0,fderiv ℝ φ u v,0)
      let fastR := fderiv ℝ R (u,a,0) (0,fderiv ℝ φ u v,0)
      |s*(J (dG Q)+T (dR Q))-(J (fastG Q)+T (fastR Q))| ≤
        s*(‖J‖*B₁+‖T‖*B₂)*‖v‖*‖Q‖ := by
  obtain ⟨B₁,p₁,est₁⟩ := incoming_held_slow_bound «D» raw z m ρ θ d ds ε δ C code b c
    data cols initial st valid carry rp hw hp hf hd hs K hK subK
  have ht := normalizedIncoming_smooth «D» data cols initial st valid carry rp hw hp
  obtain ⟨B₂,p₂,est₂⟩ := rotatedResidual_slow_bound «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray
    A time b c hf hflag hsite ht K hK subK
  refine ⟨B₁,B₂,p₁,p₂,?_⟩
  intro x hx s hs' r h names basis e Q v u a J T dG dR fastG fastR
  exact read_estimate J T dG fastG dR fastR Q s B₁ B₂ ‖v‖ (est₁ x hx s hs' v) (est₂ x hx s hs' v)

/-- At every point the fast part in the preceding estimate is the
polarized cubic from the elected weak columns and the complete paid
master packet. The stress chart and both normal reads are those used
in the slow estimate. -/
theorem physical_transpose_fast_value
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (nativeWindowSolution «D» raw z m ρ θ ds ε))
    (x : M) (hx : x∈(chart).source) (s : ℝ) {r h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (Q : StressCoordinateModel n) (v : Model) :
    let u := chart x
    let a := centeredMaterialAngle Φ s x
    let angle := physicalTorusPhase Φ s x
    let «ω» := fderiv ℝ φ u v
    let tangent := (chart_tangent_equiv hx).choose.symm v
    let stress := originalStressFrame (I := IM) b c x hx Q
    let cg := fderiv ℝ H (u,a,p₀ u) (0,«ω»,0)
    let cr := fderiv ℝ R (u,a,0) (0,«ω»,0)
    physicalPaidReader names e (cg Q)+physicalWeakReader (f := f) x names basis e (cr Q) =
      paidNormalCovector names e (fastHeldRows «D» raw z d δ C code x stress angle «ω») +
      ∑ l,installedOptionalMask «D» sf ds l x * originalSquare (I := IM) x (terminalCovector «D» raw z x l) stress *
        terminalCovector «D» raw z x l tangent *
        weakNormalCovector names basis e (fastFourierColumn z (fun j => Col time j x) angle l) := by
  intro u a angle «ω» tangent stress cg cr
  have ht := normalizedIncoming_smooth «D» data cols initial st valid carry rp hw hp
  have lift : (fun j => (a j:Real.Angle))=angle := funext fun j => Real.Angle.coe_toReal _
  have rate : «ω»=mvfderiv IM Φ x tangent := masterSpeed_in_chart «D» raw hf c x hx v
  have pmark : p₀ u=(pulse x).val := congrArg (fun y => (pulse y).val) ((chart).left_inv hx)
  have paid (i : Fin («D».beforePulse+1)) : (cg Q) i=fastHeldRows «D» raw z d δ C code x stress angle «ω» i := by
    change (fderiv ℝ H (u,a,p₀ u) (0,«ω»,0)) Q i=_
    rw [pmark,←lift]
    exact held_chart_angular_read «D» raw z m ρ θ d ds ε δ C code b c hf hd hs (le_of_lt (And.left (And.right (materialPulseInterval 4)))) x hx (pulse x) a «ω» Q i
  have weak := rotatedResidual_angular_read «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray
    A time b c hf hflag hsite ht x hx a tangent Q
  simp only [←rate,lift] at weak
  change paidNormalCovector names e (fun i => cg Q i)+physicalWeakReader (f := f) x names basis e (cr Q)=_
  rw [funext paid]
  congr 1
  change physicalWeakReader (f := f) x names basis e ((fderiv ℝ R (u,a,0) (0,«ω»,0)) Q)=_
  have readNormal (w : Nrm x) :
      physicalWeakReader (f := f) x names basis e ((Nrm x).subtypeL w) =
        weakNormalCovector names basis e w :=
    physicalWeakReader_on_normal (f := f) x names basis e w
  rw [weak,readNormal,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul]

end Trace

#print axioms transpose_register_speed
#print axioms transpose_packet_iff
#print axioms read_estimate

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

/-! The full physical normal covector, extended to the fixed ambient packet by the actual normal projection. Arbitrary normal coordinates cancel before differentiating. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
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
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

/-- Differentiate a bilinear reading on a fixed test vector. Each
evaluation is differentiated in its original normed space. -/
private theorem ambientPolarDerivative {X V W U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (read : X → W →L[ℝ] ℝ) (joint : X → V →L[ℝ] W) (B : U →L[ℝ] U →L[ℝ] ℝ)
    (u v : X → U) (y ξ : X) (Q : V)
    (sr : DifferentiableAt ℝ read y) (sj : DifferentiableAt ℝ joint y)
    (su : DifferentiableAt ℝ u y) (sv : DifferentiableAt ℝ v y)
    (agree : (fun w => read w (joint w Q)) =ᶠ[𝓝 y] (fun w => B (u w) (v w))) :
    (fderiv ℝ read y ξ) (joint y Q) + read y ((fderiv ℝ joint y ξ) Q) =
      B (fderiv ℝ u y ξ) (v y) + B (u y) (fderiv ℝ v y ξ) := by
  have evaluated : HasFDerivAt (fun w => joint w Q) ((fderiv ℝ joint y).flip Q) y := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      sj.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) Q y)
  have left := sr.hasFDerivAt.clm_apply evaluated
  have first : HasFDerivAt (fun w => B (u w)) (B.comp (fderiv ℝ u y)) y :=
    B.hasFDerivAt.comp y su.hasFDerivAt
  have right := first.clm_apply sv.hasFDerivAt
  have point := DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq agree)) ξ
  change read y (fderiv ℝ joint y ξ Q) + fderiv ℝ read y ξ (joint y Q) =
    B (u y) (fderiv ℝ v y ξ) + B (fderiv ℝ u y ξ) (v y) at point
  exact (add_comm _ _).trans (point.trans (add_comm _ _))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
private local instance ambienttestcompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance ambienttestrelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance ambienttestsqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance ambienttestoldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance ambienttestoldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance ambienttestoldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] ambienttestoldNorm ambienttestoldSpace ambienttestoldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance ambienttestsprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)



open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section GaussianPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "Paid" => Fin («D».beforePulse+1) → ℝ
local notation "Obs" => (Paid × Amb)
local notation "MarkAt" p:arg x:arg => (x,Prod.snd (P.rawRead (p,x)))
local notation "AtCompression" p:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b p (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) imm
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

/-- Both components come from the original full transpose solution.
The weak part is extended by the actual orthogonal normal projection. -/
def MaterialKernelPatch.gaussianAmbientReader (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov) : Obs →L[ℝ] ℝ :=
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  (paidNormalCovector names e).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Paid Amb) +
    ((weakNormalCovector names basis e).toContinuousLinearMap.comp
      (Nrm (μ p.2).1.1).orthogonalProjectionOnto).comp (ContinuousLinearMap.snd ℝ Paid Amb)

/-- Normal projection changes neither the paid reading nor the
physical weak reading of this fixed packet covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_projected
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov) (value : Obs) :
    P.gaussianAmbientReader p hp names basis u v
      (value.1,(Nrm (μ p.2).1.1).starProjection value.2)=
      P.gaussianAmbientReader p hp names basis u v value := by
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  let N := Nrm (μ p.2).1.1
  change paidNormalCovector names e value.1+
      weakNormalCovector names basis e (N.orthogonalProjectionOnto (N.orthogonalProjectionOnto value.2 : Amb))=
    paidNormalCovector names e value.1+weakNormalCovector names basis e (N.orthogonalProjectionOnto value.2)
  rw [N.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The extended ambient covector pulls back to the same polar row
on every original stress, including the paid coordinates. -/
theorem MaterialKernelPatch.gaussianAmbientReader_lift
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (Q : Primitives) :
    P.gaussianAmbientReader p hp names basis u v (P.gaussianJointPacket b p Q)=materialPencilRead b Q u v := by
  let mark := μ p.2
  let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  let s := MarkAt p.1 p.2
  let k := sprayMark ord mark
  let cot := P.cotangentReindex s hs
  let col := materialMarkColumn (f := f) ord radius B mark p.1
  let R := originalFourierResidual «D» raw z sf ds mark.1.1 (fun j => (col j).toLinearMap) mark.2
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  obtain ⟨e',⟨rep,_⟩,_⟩ := P.signed_weak_vector b width p.1 s hs imm onto gonto spray names basis u ⟨v,right⟩
  have exactRow (T : Old mark.1.1) :
      ∑ i,e' i*packetStratumRows names basis (Hold k).toLinearMap R T i=
        packetPolarRow mark.1.1 (cot u) (cot v) T := by
    simpa only [R,col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using! rep T
  have same : e=e' := P.gaussianNormalRead_unique b width spray p.1 p.2 hp imm onto gonto names basis u v e' exactRow
  have packet : P.gaussianJointPacket b p Q=(Hold k (co.symm Q),(R (co.symm Q)).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs] <;> rfl
  change paidNormalCovector names e (P.gaussianJointPacket b p Q).1+
    weakNormalCovector names basis e
      ((Nrm mark.1.1).orthogonalProjectionOnto (P.gaussianJointPacket b p Q).2)=_
  rw [packet,same]
  change paidNormalCovector names e' (Hold k (co.symm Q)) +
      weakNormalCovector names basis e'
        ((Nrm mark.1.1).orthogonalProjectionOnto (R (co.symm Q)).val) = _
  rw [(Nrm mark.1.1).orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (completeNormalCoefficient_split names basis (Hold k).toLinearMap R e' (co.symm Q)).symm.trans
    ((exactRow (co.symm Q)).trans (P.gaussianPrimitivePolar b p.2 hs Q u v).symm)


/-- The same coefficient reads the original stress tensor itself.
The paid coordinates and weak normal component come from the full
original packet, before any coordinate basis is used to test it. -/
theorem MaterialKernelPatch.gaussianAmbientReader_original_stress
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (T : Old (μ p.2).1.1) :
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
    let e := (chart_tangent_equiv (P.material_source p.2 hs)).choose
    let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
    let R := originalFourierResidual «D» raw z sf ds (μ p.2).1.1
      (fun j => (col j).toLinearMap) (μ p.2).2
    P.gaussianAmbientReader p hp names basis u v (Hold (sprayMark ord (μ p.2)) T,(R T).val)=
      packetPolarRow (μ p.2).1.1 (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) T := by
  intro hs e col R
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  have packet : P.gaussianJointPacket b p (co T)=
      (Hold (sprayMark ord (μ p.2)) T,(R T).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs]
    change (Hold (sprayMark ord (μ p.2)) (co.symm (co T)),(R (co.symm (co T))).val)=_
    rw [co.symm_apply_apply]
  have read := P.gaussianAmbientReader_lift b width spray p hp imm onto gonto names basis u v right (co T)
  rw [packet,P.gaussianPrimitivePolar b p.2 hs (co T) u v] at read
  simpa only [co,LinearEquiv.symm_apply_apply] using! read

/-- A physical full-transpose coefficient with the canonical normal
extension is unique.  This identifies a later stress construction
directly with the already priced ambient covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_unique_original
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (candidate : Obs →L[ℝ] ℝ)
    (normal : ∀ value : Obs, candidate (value.1,(Nrm (μ p.2).1.1).starProjection value.2)=candidate value)
    (read :
      let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
      let e := (chart_tangent_equiv (P.material_source p.2 hs)).choose
      let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
      let R := originalFourierResidual «D» raw z sf ds (μ p.2).1.1
        (fun j => (col j).toLinearMap) (μ p.2).2
      ∀ T : Old (μ p.2).1.1,
        candidate (Hold (sprayMark ord (μ p.2)) T,(R T).val)=
          packetPolarRow (μ p.2).1.1 (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) T) :
    candidate=P.gaussianAmbientReader p hp names basis u v := by
  apply ContinuousLinearMap.ext
  intro value
  let projected : Obs := (value.1,(Nrm (μ p.2).1.1).starProjection value.2)
  obtain ⟨Q,hQ⟩ := (P.gaussianJointPacket_image b width spray p hp imm onto gonto projected).mpr
    ((Nrm (μ p.2).1.1).orthogonalProjectionOnto value.2).property
  let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  let T := co.symm Q
  let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
  let R := originalFourierResidual «D» raw z sf ds (μ p.2).1.1
    (fun j => (col j).toLinearMap) (μ p.2).2
  have packet : P.gaussianJointPacket b p Q=
      (Hold (sprayMark ord (μ p.2)) T,(R T).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs] <;> rfl
  calc
    candidate value=candidate projected := (normal value).symm
    _=candidate (P.gaussianJointPacket b p Q) := congrArg candidate hQ.symm
    _=P.gaussianAmbientReader p hp names basis u v (P.gaussianJointPacket b p Q) := by
      rw [packet]
      exact (read T).trans
        (P.gaussianAmbientReader_original_stress b width spray p hp imm onto gonto names basis u v right T).symm
    _=P.gaussianAmbientReader p hp names basis u v projected :=
      congrArg (P.gaussianAmbientReader p hp names basis u v) hQ
    _=P.gaussianAmbientReader p hp names basis u v value :=
      P.gaussianAmbientReader_projected p hp names basis u v value

/-- Changing the entire normal coordinate frame and output enumeration
does not change the physical ambient covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_independent
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r h' r' : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1)
    (names' : Fin h' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (basis' : CriticalEmbedding.E r' ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u) :
    P.gaussianAmbientReader p hp names basis u v=P.gaussianAmbientReader p hp names' basis' u v := by
  apply ContinuousLinearMap.ext
  intro value
  let projected : Obs := (value.1,(Nrm (μ p.2).1.1).starProjection value.2)
  have normal : projected.2∈Nrm (μ p.2).1.1 :=
    ((Nrm (μ p.2).1.1).orthogonalProjectionOnto value.2).property
  obtain ⟨Q,hQ⟩ := (P.gaussianJointPacket_image b width spray p hp imm onto gonto projected).mpr normal
  calc
    P.gaussianAmbientReader p hp names basis u v value=
        P.gaussianAmbientReader p hp names basis u v projected :=
      (P.gaussianAmbientReader_projected p hp names basis u v value).symm
    _=P.gaussianAmbientReader p hp names basis u v (P.gaussianJointPacket b p Q) := congrArg _ hQ.symm
    _=materialPencilRead b Q u v := P.gaussianAmbientReader_lift b width spray p hp imm onto gonto names basis u v right Q
    _=P.gaussianAmbientReader p hp names' basis' u v (P.gaussianJointPacket b p Q) :=
      (P.gaussianAmbientReader_lift b width spray p hp imm onto gonto names' basis' u v right Q).symm
    _=P.gaussianAmbientReader p hp names' basis' u v projected := congrArg _ hQ
    _=P.gaussianAmbientReader p hp names' basis' u v value :=
      P.gaussianAmbientReader_projected p hp names' basis' u v value

section SmoothFamily
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The original full-transpose reader along an arbitrary parameter
family. Normal coordinates may be chosen independently at every point. -/
def MaterialKernelPatch.gaussianAmbientFamily
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov) (w : X) : Obs →L[ℝ] ℝ :=
  if hp : «π» w∈P.rawSource then
    P.gaussianAmbientReader («π» w) hp names (basis w) (u w) (v w)
  else 0


/-- The transported reader solves the original full transpose equation
as an equality of continuous linear maps on all primitive stresses. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_lift
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (w : X) (hp : «π» w∈P.rawSource) (onto : Surjective (AtCompression («π» w).1 («π» w).2 hp imm))
    (gonto : Surjective (Hold (sprayMark ord (μ («π» w).2))))
    (right : v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
      (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    (P.gaussianAmbientFamily «π» names basis u v w).comp (P.gaussianJointPacket b («π» w))=
      ((materialPencilRead b).flip (u w)).flip (v w) := by
  apply ContinuousLinearMap.ext
  intro Q
  change P.gaussianAmbientFamily «π» names basis u v w (P.gaussianJointPacket b («π» w) Q)=
    materialPencilRead b Q (u w) (v w)
  simp only [MaterialKernelPatch.gaussianAmbientFamily,dif_pos hp]
  exact P.gaussianAmbientReader_lift b width spray («π» w) hp imm onto gonto names (basis w) (u w) (v w) right Q

/-- Joint smoothness follows from the true joint image and its constant
rank. Only the parameter and the two actual covectors are differentiated;
no regularity of the normal bases is required. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_smoothAt
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (y : X) (hπ : ContDiffAt ℝ ∞ «π» y) (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (physical : ∀ᶠ w in 𝓝 y,∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    ContDiffAt ℝ ∞ (P.gaussianAmbientFamily «π» names basis u v) y := by
  let joint (w : X) := P.gaussianJointPacket b («π» w)
  let polar (w : X) := ((materialPencilRead b).flip (u w)).flip (v w)
  let read (w : X) := P.gaussianAmbientFamily «π» names basis u v w
  obtain ⟨hy,ontoY,_⟩ := physical.self_of_nhds
  have smoothF := P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol
  have base : ContMDiffOn 𝓘(ℝ,ChartSpace) IM ∞ (fun x => (μ x).1.1) P.support :=
    contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn P.mark_smooth)
  have normal : ContDiffOn ℝ ∞ (fun p : Parameter×ChartSpace =>
      (Nrm (μ p.2).1.1).starProjection) P.rawSource :=
    ((smooth_immersion_normal_projection (I := IM) f href imm).comp_contMDiffOn base).contDiffOn.comp
      contDiffOn_snd (fun p hp => P.within_support (materialRawDecode (n := n) p.1,p.2) hp)
  have sj : ContDiffAt ℝ ∞ joint y :=
    (smoothF.contDiffAt (P.raw_submersion.1.mem_nhds hy)).comp y hπ
  have sl : ContDiffAt ℝ ∞ polar y := by
    apply smoothAt_of_basis_evaluation
    intro Q
    have hc : ContDiffAt ℝ ∞ (fun _ : X => materialPencilRead b Q) y := contDiffAt_const
    exact (hc.clm_apply hu).clm_apply hv
  apply smoothAt_of_basis_evaluation
  intro value
  let target (w : X) : Obs := (value.1,(Nrm (μ («π» w).2).1.1).starProjection value.2)
  have st : ContDiffAt ℝ ∞ target y := contDiffAt_const.prodMk
    (((normal.contDiffAt (P.raw_submersion.1.mem_nhds hy)).comp y hπ).clm_apply contDiffAt_const)
  apply smooth_image_polar_reading joint polar target (fun w => read w value) y sj sl st
  · filter_upwards [physical] with w hw
    obtain ⟨hp,ontoW,_⟩ := hw
    have dim (t : X) : finrank ℝ (Nrm (μ («π» t).2).1.1)=finrank ℝ (CriticalEmbedding.E r) :=
      (basis t).toLinearEquiv.finrank_eq.symm
    simp only [joint,P.gaussianJointPacket_rank b width spray («π» w) hp imm ontoW (gonto _),
      P.gaussianJointPacket_rank b width spray («π» y) hy imm ontoY (gonto _),dim,le_refl]
  · filter_upwards [physical] with w hw
    obtain ⟨hp,ontoW,_⟩ := hw
    exact (P.gaussianJointPacket_image b width spray («π» w) hp imm ontoW (gonto _) (target w)).mpr
      ((Nrm (μ («π» w).2).1.1).orthogonalProjectionOnto value.2).property
  · filter_upwards [physical] with w hw
    intro Q eq
    obtain ⟨hp,ontoW,right⟩ := hw
    let reader := P.gaussianAmbientReader («π» w) hp names (basis w) (u w) (v w)
    calc
      read w value=reader value := by
        simp only [read,reader,MaterialKernelPatch.gaussianAmbientFamily,dif_pos hp]
      _=reader (target w) :=
        (P.gaussianAmbientReader_projected («π» w) hp names (basis w) (u w) (v w) value).symm
      _=reader (joint w Q) := congrArg reader eq.symm
      _=polar w Q :=
        P.gaussianAmbientReader_lift b width spray («π» w) hp imm ontoW (gonto _) names (basis w) (u w) (v w) right Q


/-- Differentiate the actual full-transpose identity. The derivative
of the moving joint packet is retained, so this includes the paid,
normal, raw and material changes on the same family. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_derivative
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (y : X) (hπ : ContDiffAt ℝ ∞ «π» y) (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (physical : ∀ᶠ w in 𝓝 y,∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    let read := P.gaussianAmbientFamily «π» names basis u v
    let joint := fun w => P.gaussianJointPacket b («π» w)
    ∀ (ξ : X) (Q : Primitives),
      (fderiv ℝ read y ξ) (joint y Q)+read y ((fderiv ℝ joint y ξ) Q)=
        materialPencilRead b Q (fderiv ℝ u y ξ) (v y)+
          materialPencilRead b Q (u y) (fderiv ℝ v y ξ) := by
  intro read joint ξ Q
  have sr : ContDiffAt ℝ ∞ read y :=
    P.gaussianAmbientFamily_smoothAt b «π» names basis u v href width spray imm
      hf hflag hsite hinner hsol gonto y hπ hu hv physical
  obtain ⟨hy,_,_⟩ := physical.self_of_nhds
  have sj : ContDiffAt ℝ ∞ joint y :=
    ((P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol).contDiffAt
      (P.raw_submersion.1.mem_nhds hy)).comp y hπ
  refine ambientPolarDerivative read joint (materialPencilRead b Q) u v y ξ Q
    (sr.differentiableAt (by simp)) (sj.differentiableAt (by simp))
    (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp)) ?_
  filter_upwards [physical] with w hw
  obtain ⟨hp,onto,right⟩ := hw
  exact DFunLike.congr_fun
    (P.gaussianAmbientFamily_lift b «π» names basis u v width spray imm w hp onto (gonto _) right) Q

/-- The local image argument applies on any open parameter region,
including a Schur chart whose raw and material coordinates both move. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_smoothOn
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (U : Set X) (opened : IsOpen U)
    (hπ : ContDiffOn ℝ ∞ «π» U) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (physical : ∀ w∈U,∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    ContDiffOn ℝ ∞ (P.gaussianAmbientFamily «π» names basis u v) U := by
  intro y hy
  have «near» := opened.mem_nhds hy
  apply ContDiffAt.contDiffWithinAt
  apply P.gaussianAmbientFamily_smoothAt b «π» names basis u v href width spray imm hf hflag hsite hinner hsol gonto
    y (hπ.contDiffAt «near») (hu.contDiffAt «near») (hv.contDiffAt «near»)
  filter_upwards [«near»] with w hw
  exact physical w hw

/-- A finite collection of transported original covector pairs has one
finite-order price on a compact joint raw and material parameter set. -/
theorem MaterialKernelPatch.compact_ambient_family_jets
    {J : Type*} [Fintype J]
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : J → X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (K U : Set X) (compact : IsCompact K) (opened : IsOpen U) (sub : K⊆U)
    (hπ : ContDiffOn ℝ ∞ «π» U) (hu : ∀ i,ContDiffOn ℝ ∞ (u i) U) (hv : ∀ i,ContDiffOn ℝ ∞ (v i) U)
    (physical : ∀ i w,w∈U → ∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v i w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u i w)) :
    ∃ price : ℝ,0<price ∧ ∀ i j,j≤order → ∀ w∈K,
      ‖iteratedFDeriv ℝ j (P.gaussianAmbientFamily «π» names basis (u i) (v i)) w‖≤price :=
  compactChartFiniteOrders order (fun i => P.gaussianAmbientFamily «π» names basis (u i) (v i))
    (fun _ => K) (fun _ => U) (fun _ => compact) (fun _ => opened) (fun _ => sub)
    (fun i => (P.gaussianAmbientFamily_smoothOn b «π» names basis (u i) (v i) href width spray imm
      hf hflag hsite hinner hsol gonto U opened hπ (hu i) (hv i) (physical i)).of_le (by simp))

end SmoothFamily


end GaussianPatchProofs
#print axioms MaterialKernelPatch.gaussianAmbientReader_projected
#print axioms MaterialKernelPatch.gaussianAmbientReader_lift
#print axioms MaterialKernelPatch.gaussianAmbientReader_original_stress
#print axioms MaterialKernelPatch.gaussianAmbientReader_unique_original
#print axioms MaterialKernelPatch.gaussianAmbientReader_independent
#print axioms MaterialKernelPatch.gaussianAmbientFamily_lift
#print axioms MaterialKernelPatch.gaussianAmbientFamily_derivative
#print axioms MaterialKernelPatch.gaussianAmbientFamily_smoothAt
#print axioms MaterialKernelPatch.gaussianAmbientFamily_smoothOn
#print axioms MaterialKernelPatch.compact_ambient_family_jets
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
