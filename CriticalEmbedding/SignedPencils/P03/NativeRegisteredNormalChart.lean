import CriticalEmbedding.SignedPencils.P03.NativeRegisteredFrameVelocity

/-! # Measured charts in the original carried normal coordinates -/

noncomputable section

set_option quotPrecheck false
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
open SignedPencilScratch
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable («D» : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin («D».beforePulse+1))

variable (lo hi ε : ℝ)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi


local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Erase" => (31*n+9)/10
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Paid" => PaidMark n M lo hi

variable (sf : OldLine n → M → ℝ) (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))

variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {q m₁ s v d₁ p₁ N L : ℕ}

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F (Eu L) n q m₁ s v d₁ p₁
variable (f : M → Eu N) (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → (Eu 4 →L[ℝ] Eu N))
    (hnA : ∀ y j v, A j y v∈normalSpace (I := I) f y.1)
    (hΩ : ∀ q y j v, referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A q y j v∈normalSpace (I := I) f y.1)

include hr in
/-- The registered physical chart in the identical moving normal frame
as its carried primitive columns. The independent lifted angle and the
unclamped pulse extend through the whole open mark chart. -/
def nativeRegisteredNormalChartOfColumns
    (dimM : finrank ℝ E=n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : Atlas) (i : T.ids) (primal : Basis (Fin n) ℝ (Eu n))
    (term : ∀ a (ha : a∈T.K i), nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha primal)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,(Eu 4 →L[ℝ] Eu N)) ∞ (A i))
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (frame : ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I := I) f x)
    (W : Set M) (hframe : ∀ j, ContMDiffOn I 𝓘(ℝ,Eu N) ∞
      (fun x => (frame x (EuclideanSpace.basisFun (Fin L) ℝ j)).val) W)
    (hchart : T.U i⊆nativeOpenMarkDomain (I := I) (T.center i:M))
    (hfoot : ∀ a∈T.U i, (nativeOpenSlowPoint (I := I) (T.center i:M) a).1∈W)
    (plateau : ∀ a∈T.K i, ∀ j, χ j (nativeFiniteSlowPoint «D» T i a)=1)
    (hrank : ∀ a∈T.K i, ∀ j, let y := nativeFiniteSlowPoint «D» T i a
     
      3≤finrank ℝ (((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap.range))
    (seed : ∀ a∈T.K i, let p := T.decode i a
      let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
      let y := nativeFiniteSlowPoint «D» T i a
      let cols := fun j => ((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap
      Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker))
    (O : Set (ℝ × (RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))) × Marks))) (hO : IsOpen O) (hbase : ∀ a∈T.K i, ((0:ℝ),(0:RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))),a)∈O)
    (data : (ℝ × (RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))) × Marks)) → Data)
    (hcols : ∀ h : Fin ((n+1).choose 2), ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (data w) h) O)
    (hfirst : ∀ w : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))) × Marks, (0,w)∈O → w.2∈T.U i → w.2∈T.smoothDomain i → ∀ h,
      registeredPrimitiveResidual (data (0,w)) h = ∑ j,
        (nativeChartTerminalMask «D» (T.center i:M) sf ds w.2.1 j *
          optionalCharacterRows z.oldRows id (nativeChartBasicJets «D» raw b (T.center i:M) w.2.1) j h) •
        nativeFrameFourierRead z f R χ A hΩ (T.center i:M) frame 0 (0,w) j) :
    RegisteredNativeMeasurementChart Reg Lab Donor Copy S F (Eu L) Marks n q m₁ s v d₁ p₁ (n/20) Erase
      primal (Rows T i) f Prod.fst R χ A hnA hΩ := by
  let U := T.U i
  let Dom := O∩(univ ×ˢ (univ ×ˢ U))
  let slow := nativeOpenSlowPoint (I := I) (n := n) (T.center i:M)
  let coord := fun a : Marks => (frame (slow a).1).symm.toContinuousLinearEquiv
  let vel := nativeFrameFourierRead z f R χ A hΩ (T.center i:M) frame 1
  have hs : ContinuousOn slow (T.K i) :=
    (nativeOpenSlowPoint_smooth (T.center i:M)).continuousOn.mono ((T.K_subset_U i).trans hchart)
  have same (a : Marks) (ha : a∈T.K i) : slow a=nativeFiniteSlowPoint «D» T i a :=
    nativeOpenSlowPoint_on_core «D» T i a ha
  have ho : IsOpen Dom := hO.inter (isOpen_univ.prod (isOpen_univ.prod (T.openU i)))
  have hbase' (a : Marks) (ha : a∈T.K i) : ((0:ℝ),(0:RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))),a)∈Dom :=
    ⟨hbase a ha,mem_univ _,mem_univ _,T.K_subset_U i ha⟩
  have hv : ContDiffOn ℝ ∞ vel Dom :=
    (nativeFrameFourierRead_smooth z f R χ A hΩ (T.center i:M) frame 1 U hchart W hfoot hframe
      hf hinj hR hRs hχ hA).mono inter_subset_right
  refine nativeRegisteredChartOfPhysicalColumns «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr
    f Prod.fst R χ A hnA hΩ dimM sw choices K₀ O₀ dw sites T i primal term slow hs
    (fun a ha j => by rw [same a ha]; exact plateau a ha j)
    (fun a ha j => by
      have hs' := same a ha
      revert hs'; generalize slow a = q; rintro rfl
      exact hrank a ha j)
    tensor coord ?_ Dom ho hbase' data vel hv (fun h => (hcols h).mono inter_subset_left) ?_
  · intro a ha
    have hs' := same a ha
    revert hs'; generalize slow a = q; rintro rfl
    exact seed a ha
  · intro Ω G w hw hw'
    exact ⟨rfl,hfirst w hw.1 hw.2.2.2 hw'⟩

end Actual
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.nativeRegisteredNormalChartOfColumns
