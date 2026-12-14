import CriticalEmbedding.Coefficients.NativePolarReaderPrice

/-! Physical polar reader jets on a fixed compact material chart. -/

noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

/-- The labels and orthonormal coordinates in a physical realization may
change at every point of the germ. Only the fixed composite is differentiated.
Its price at order zero also covers a reader realized at a single point. -/
theorem compact_precomposed_reader_jets {I X U V : Type*} [Finite I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : I → X → U →L[ℝ] ℝ) (J : V →L[ℝ] U)
    (O K : Set X) (opened : IsOpen O) (compact : IsCompact K) (sub : K ⊆ O)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (reads : I → X → (V →L[ℝ] ℝ) → Prop)
    (identity : ∀ i w, w ∈ O → ∀ R, reads i w R → R = (A i w).comp J) :
    ∃ price : ℕ → ℝ, Monotone price ∧ (∀ k, 0 < price k) ∧ ∀ i, ∀ w ∈ K,
      (∀ R, reads i w R → R = (A i w).comp J ∧ ‖R‖ ≤ price 0) ∧
      ∀ R : X → V →L[ℝ] ℝ, (∀ᶠ y in 𝓝 w, reads i y (R y)) →
        ContDiffAt ℝ ∞ R w ∧
        ∀ k, ∀ j ≤ k, ‖iteratedFDeriv ℝ j R w‖ ≤ price k := by
  classical
  let fixed (i : I) (w : X) := (A i w).comp J
  have regular (i : I) : ContDiffOn ℝ ∞ (fixed i) O :=
    (smooth i).clm_comp contDiffOn_const
  have buy (k : ℕ) := Continuation.compactChartFiniteOrders k fixed
    (fun _ => K) (fun _ => O) (fun _ => compact) (fun _ => opened) (fun _ => sub)
    (fun i => (regular i).of_le (by simp))
  choose cost pos paid using buy
  let price (k : ℕ) := ∑ j ∈ Finset.range (k+1), cost j
  have le (k : ℕ) : cost k ≤ price k :=
    Finset.single_le_sum (f := cost) (fun j _ => (pos j).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  refine ⟨price, ?_, fun k => (pos k).trans_le (le k), ?_⟩
  · intro k l h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
      (fun j _ _ => (pos j).le)
  intro i w hw
  constructor
  · intro R hR
    have eq := identity i w (sub hw) R hR
    have bound := (paid 0 i 0 le_rfl w hw).trans (le 0)
    rw [norm_iteratedFDeriv_zero] at bound
    refine ⟨eq, ?_⟩
    rw [eq]
    exact bound
  intro R hR
  have sameGerm : R =ᶠ[𝓝 w] fixed i := by
    filter_upwards [opened.mem_nhds (sub hw), hR] with y hy hread
    exact identity i y hy (R y) hread
  refine ⟨((regular i).contDiffAt (opened.mem_nhds (sub hw))).congr_of_eventuallyEq sameGerm, ?_⟩
  intro k j hj
  rw [(sameGerm.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (paid k i j hj w hw).trans (le k)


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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
open CategoryTheory
open scoped Manifold
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section GaussianPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "MarkAt" p:arg x:arg => (x,Prod.snd (P.rawRead (p,x)))
local notation "AtCompression" p:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b p (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) imm
section Program
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  materialPencilRead
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a) ∈ P.rawSource}
  {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
variable {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)}
  {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
variable {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot
    (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
variable (prog : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
variable {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)

local notation "Gamma" => Fin (n/(17*96))
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm)))
local notation "Index" => Gamma×Fin 2
variable {b P}

/-- This predicate is local to one point. The paid labels and orthonormal
frame witnessing the expression can vary with the point and the weak row. -/
def MaterialKernelPatch.RawSignedProgram.physicalPolarRead (i : Index) (w : Z)
    (R : (CriticalEmbedding.E («D».beforePulse+1) × Amb) →L[ℝ] ℝ) : Prop :=
  ∃ (hp : w.1∈P.rawSource) (t k : ℕ)
      (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin k))
      (frame : CriticalEmbedding.E k ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1),
    let e := P.gaussianNormalRead w.1.1 w.1.2 hp later frame (prog.u i.1 w) (prog.right i.1 w i.2)
    ∀ z, R z = paidNormalCovector later e ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ) z.1) +
      weakNormalCovector later frame e ((Nrm (μ w.1.2).1.1).orthogonalProjectionOnto z.2)

/-- All orders on the fixed compact set are purchased before an arbitrary
realization of the reader germ is supplied. In particular its coordinates need
no smoothness. The pointwise conclusion uses the same order-zero price. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_physical_polar_reader_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (K : Set Z) (compact : IsCompact K) (sub : K⊆prog.region) :
    let J := ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).toContinuousLinearMap).prodMap
      (ContinuousLinearMap.id ℝ Amb)
    ∃ price : ℕ → ℝ, Monotone price ∧ (∀ k, 0 < price k) ∧ ∀ i : Index, ∀ w ∈ K,
      (∀ R, prog.physicalPolarRead i w R →
        R = (prog.ambientReaders names basis w i).comp J ∧ ‖R‖ ≤ price 0) ∧
      ∀ R : Z → (CriticalEmbedding.E («D».beforePulse+1) × Amb) →L[ℝ] ℝ,
        (∀ᶠ y in 𝓝 w, prog.physicalPolarRead i y (R y)) →
        ContDiffAt ℝ ∞ R w ∧
        ∀ k, ∀ j ≤ k, ‖iteratedFDeriv ℝ j R w‖ ≤ price k := by
  intro J
  refine compact_precomposed_reader_jets (fun i w => prog.ambientReaders names basis w i)
    J prog.region K prog.opened compact sub
    (prog.ambientReaders_smooth names basis href width spray hf hflag hsite hinner hsol gonto)
    prog.physicalPolarRead ?_
  intro i w hw R hR
  obtain ⟨hp, t, k, later, frame, hread⟩ := hR
  have single := prog.compact_original_polar_reader_price names basis href width spray
    hf hflag hsite hinner hsol gonto {w} isCompact_singleton (singleton_subset_iff.mpr hw)
  have every := single.choose_spec.2 w (mem_singleton w) i
  exact (every.choose_spec later frame R hread).1

end Program
end GaussianPatchProofs

#print axioms compact_precomposed_reader_jets
#print axioms MaterialKernelPatch.RawSignedProgram.physicalPolarRead
#print axioms MaterialKernelPatch.RawSignedProgram.compact_physical_polar_reader_jets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
