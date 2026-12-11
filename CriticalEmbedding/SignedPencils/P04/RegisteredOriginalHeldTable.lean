import CriticalEmbedding.SignedPencils.P04.RegisteredOriginalHeldIdentity

/-! # The entire registered held table in the elected native material basis

The native operator and the carried graph operator are compared on the
ordered products of corresponding material basis vectors. Both coordinate
reconstructions count a mixed entry twice. The resulting equality acts
on all unordered stresses and includes every funded row.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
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
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    IsClosed (symmetricSquareRelations X : Set (X ⊗[ℝ] X)) := Submodule.closed_of_finiteDimensional _
private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    NormedAddCommGroup (SymmetricSquare X) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm
private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Modes" => Fin 2 × Fin (count n)

local notation "Width" => FiniteInstallationFamily.Scale

/-- Testing corresponding material basis products identifies the complete
measured maps, including all mixed primitive coordinates. -/
theorem registered_held_table_of_basis_products
    {S X V : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b' : Basis (Fin n) ℝ X) (j' : V ≃ₗ[ℝ] SymmetricSquare X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (H : V →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (prod : ∀ i k l, B (registeredStressCoordinates b j (j.symm (symmetricSquareProduct (Eu n) (b k) (b l)))) i =
      H (j'.symm (symmetricSquareProduct X (b' k) (b' l))) i) :
    B = physicalMeasuredTable b' j' H := by
  let A := B.comp (registeredStressCoordinates b j).toLinearMap
  have recover : physicalMeasuredTable b j A = B := by
    apply LinearMap.ext
    intro t
    have same : (registeredStressCoordinates b j).symm t = j.symm (physicalCoefficientTensor b t) := rfl
    change B (registeredStressCoordinates b j (j.symm (physicalCoefficientTensor b t))) = B t
    rw [← same,LinearEquiv.apply_symm_apply]
  rw [← recover,physicalMeasuredTable_eq_recorded,physicalMeasuredTable_eq_recorded]
  apply congrArg recordedMaterialTable
  funext i
  ext k l
  exact prod i k l

theorem registered_original_held_table {Nmin : Fin 2 → ℕ} {Reg Res Ord Donor Copy : Type*}
    [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {d k q t v rest : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Eu n) X] [IsManifold 𝓘(ℝ,Eu n) ∞ X]
    («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (mc : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n («D».beforePulse+1) → M → ℝ) {lo hi : ℝ} (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (mark : PaidMark n M lo hi) (material : X → M) (hr : ∀ h, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw h))
    (data : Recipe X «D».beforePulse k) (P u : X → Eu d) (b : X → Eu («D».beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu («D».beforePulse+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → X → Eu d) (hw : ∀ h x, data.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=𝓘(ℝ,Eu n)) P x)
    (wt : ∀ h x, |data.weight h x| ≤ 1) (unit : ∀ h x, data.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin «D».beforePulse → Width) (μ : Fin «D».beforePulse → ℝ) (rp : Width) (up : ℝ) (inv : Eu n → X)
    (T : TerminalFourierData Reg Res Modes (Eu n) (fun x => normalSpace (I:=𝓘(ℝ,Eu n)) P (inv x)))
    (base : FourPartData Ord Res (Fin («D».beforePulse+1)) Modes (RetainedSite n («D».beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin («D».beforePulse+1))
    (χ : Fin «D».beforePulse → X → ℝ) (accel : X → Eu (d+(«D».beforePulse+1))) :
    let torus := fundedTorusAxis n
    let recv := fundedReceiver «D».name
    let det := restoredMasterCode z «D».name recv (rowCode code)
    let layout := CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos torus z mc «D».name ρ θ raw i x
    let pub := publicScalar torus z raw
    let cut := fun h => donor h ∘ material
    (∀ s x, x ∈ tsupport (cut s) → terminalSlotSwitch χ (layout.target s) x = 0) →
    let F := referenceGraph u b δ₀
    let cols := actualGraphColumns data P u b δ₀ hi door wk hw
    let st := realize (n:=n) data cols F r μ rp up
    let four := registeredFundedMasterData base layout.target recv (fun s => cut s ∘ inv) δ C det
    ∀ (doors : ∀ j≤«D».beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F)
      (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x), recipeInitialColumns names F seed cols.weak = cols →
    let valid := actualGraphColumns_valid data P u b δ₀ hu hb hi door wk hw wt unit
    let carr := realize_carries data cols F r μ rp up valid doors («D».beforePulse+1)
    let L := fun x => realizedTerminalSplit data P u b δ₀ hu hb hi door wk hw wt unit r μ rp up doors (inv x)
    ∀ w : Window Reg (InstalledPacket.Label four) Donor Copy n (d+(«D».beforePulse+1)) (d+(«D».beforePulse+1)),
    w.main = carriedMainPacket T four L id →
    let axes := fun y => recipeCarriedAxes F seed (st («D».beforePulse+1)) carr (inv (w.point y))
    let f := recipeTerminalFrame names data χ inv w.point axes accel
    ∀ (rows : OrdinaryFramePosition f → Fin «D».beforePulse) (slots : Fin «D».beforePulse → Fin t)
      (b₀ : Basis (Fin n) ℝ (Eu n)) (H : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin t → Fin v → ℝ)
      (y : Eu n) (modelBasis : Basis (Fin n) ℝ E) (center : «D».atlas.centers)
      (chartMem : mark.1 ∈ (extChartAt I (center : M)).source),
    let nativeBasis := materialChartBasis modelBasis chartMem
    let A := registeredNamedGroupData names order w f rows slots b₀ H first y
    let x := w.point y
    let d₀ := terminalCovectorBasis b₀
    let ξ := fun (i : Fin (verticalSlotCount n)) =>
      let g := registeredFundedPosition names (order i)
      if hk : f.kind g = .ordinary then d₀.equivFun.symm ((H x).mulVec (first (slots (rows ⟨g,hk⟩))))
      else fderiv ℝ (f.phase g) x
    let diag := fun (i : Fin (verticalSlotCount n)) =>
      let g := registeredFundedPosition names (order i)
      if f.kind g=.ordinary then (1:ℝ) else f.gain w.C g y * f.modelWeight w.C g y
    let ξ₀ := fun idx => mvfderiv I (fun m => solvedScalarFamily layout sw old ε m idx) mark.1
    let φ := fun (i : Fin (verticalSlotCount n)) (l : Fin (count n)) (h : Fin 3) =>
      T.read (T.masterRow ((recv (order i),l),h))
    material (inv x) = mark.1 →
    (∀ i, diag i = paidPulse (Fin.last «D».beforePulse) (ε,mark) (order i)) →
    (∀ i k, ξ i (b₀ k) = ξ₀ (order i) (nativeBasis k)) →
    (∀ i l (h : Fin 2), DifferentiableAt ℝ (φ i l h.castSucc) x) →
    (∀ i l (h : Fin 2), ((φ i l h.castSucc x/(w.scale:ℝ) : ℝ) : Real.Angle) =
      publicAngle torus z.elementary (recv (order i)) l h mark.2.1) →
    (∀ i l (h : Fin 2) k, fderiv ℝ (φ i l h.castSucc) x (b₀ k) =
      mvfderiv I (pub (recv (order i)) l h) mark.1 (nativeBasis k)) →
    A.held = nativeMeasuredTable «D» raw z mc ρ θ donor sw δ C code ε mark nativeBasis order := by
  intro torus recv det layout old pub cut off F cols st four doors seed same valid carr L w installed axes f rows slots
    b₀ H first y modelBasis center chartMem nativeBasis A x d₀ ξ diag ξ₀ φ foot hd ho hp ha hf
  apply registered_held_table_of_basis_products (X := E) b₀ j nativeBasis (stressFiberEquiv I M mark.1) A.held
    (reindexedPhysicalHeld order (NativeStress.nativeOriginalHeldOperator «D» raw z mc ρ θ donor sw δ C code ε mark))
  intro i k l
  exact registered_original_held_product j «D» raw z mc ρ θ donor sw δ C code ε mark material hr
    data P u b δ₀ hu hb hi door wk hw wt unit r μ rp up inv T base names order χ accel off
    doors seed same w installed rows slots b₀ H first y (b₀ k) (b₀ l) (nativeBasis k) (nativeBasis l) i
    foot (hd i) (ho i k) (ho i l) (hp i) (ha i) (fun a h => ⟨hf i a h k,hf i a h l⟩)

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_original_held_table
