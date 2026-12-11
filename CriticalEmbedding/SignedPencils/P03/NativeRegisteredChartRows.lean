import CriticalEmbedding.SignedPencils.P03.NativeRegisteredAtlasElection
import CriticalEmbedding.SignedPencils.P03.NativeFiniteAngularReadings

/-! # Physical source of the registered finite measurement charts

The integer phases, both Fourier columns, mask and diagonal tensor readings
are taken from the same native material chart. Its original fixed-energy
compression on the manifold stress fiber supplies the coordinate seed.
-/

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

private local instance tangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance tangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance tangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance dualNorm (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
private local instance dualSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
private local instance dualFinDim (x : M) : FiniteDimensional ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (FiniteDimensional ℝ (StrongDual ℝ E))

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

include hr in
/-- Read the native fixed-energy epimorphism at one decoded mark on
all of its original held kernel. The input uses D's actual tensor row,
its actual torus character, and its original Fourier residual. -/
theorem native_original_compression_seed {Y : Type*} {Nrm : Y → Type*}
    [∀y, NormedAddCommGroup (Nrm y)] [∀y, NormedSpace ℝ (Nrm y)]
    (T : Atlas) (i : T.ids) (primal : Basis (Fin n) ℝ (Eu n))
    (slow : Marks → Y) (A : (y : Y) → OldLine n → Eu 4 →ₗ[ℝ] Nrm y)
    (a : Marks) (ha : a∈T.K i) :
    let c := T.center i
    let p := T.decode i a
    let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
    let db := terminalCovectorBasis primal
    let β := fun y : Marks => nativeChartTerminalLabel «D» raw z b (c:M) db y.1
    let mask := fun y : Marks => nativeChartTerminalMask «D» (c:M) sf ds y.1
    Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 (A (slow a)) p.2.1).domRestrict B.ker) →
    Function.Surjective (CriticalEmbedding.Stress.Phase1.compression (V := fun _ : Y => RawStress)
      slow (Rows T i) (fun y j => (mask y j • measuredSquareRow db (β y j)).toLinearMap)
      A (nativeFiniteMarkedAngle z) (fun _ => fourHarmonicAccelerationColumn) a) := by
  intro c p B db β mask hseed target
  obtain ⟨Q,hQ⟩ := hseed target
  let hx := (T.K_point i a ha).1
  let oldBasis := materialChartBasis b hx
  let F := physicalStressCoordinates oldBasis (stressFiberEquiv I M p.1)
  have hK : F Q.val∈(Rows T i a).ker := by
    rw [nativeAtlasHeld_on_core «D» raw z b m ρ θ d ds δ C code lo hi ε T i a ha]
    change reindexedPhysicalHeld (nativeMeasuredSlotOrder «D») B (F.symm (F Q.val))=0
    rw [F.symm_apply_apply]
    exact (reindexedPhysicalHeld_eq_zero_iff _ _ _).mpr Q.property
  let t : (Rows T i a).ker := ⟨F Q.val,hK⟩
  refine ⟨t,?_⟩
  have hβ := nativeChartTerminalLabel_eq_transport «D» raw z b (c:M) hr db p.1 hx
  have hm := nativeChartTerminalMask_at_point «D» (c:M) sf ds p.1 hx
  have hy := (T.K_point i a ha).2.1
  rw [hy] at hβ hm
  have hrow (j : OldLine n) :
      mask a j * measuredSquareRow db (β a j) t.val=originalMaskedOptional «D» raw z sf ds p.1 j Q.val := by
    rw [native_masked_optional_coefficient «D» raw z sf ds p.1 oldBasis j Q.val]
    rw [show mask a j=installedOptionalMask «D» sf ds j p.1 from congrFun hm j]
    congr 1
    change pencilStressReading db (F Q.val) (β a j) (β a j)=_
    rw [show β a j=pencilBasisCoordinates (physicalCovectorBasis oldBasis) db
      (nativeTerminalCharacter «D» raw z p.1 j) from congrFun hβ j]
    exact pencilStressReading_basis_change (physicalCovectorBasis oldBasis) db (F Q.val)
      (nativeTerminalCharacter «D» raw z p.1 j) (nativeTerminalCharacter «D» raw z p.1 j)
  rw [CriticalEmbedding.Stress.Phase1.compression_apply]
  change ∑ j, (mask a j * measuredSquareRow db (β a j) t.val) •
    A (slow a) j (nativeFiniteAccelerationRows z a j 0) = target
  calc
    _ = ∑ j, originalMaskedOptional «D» raw z sf ds p.1 j Q.val • NativeStress.terminalFourierVector z (A (slow a)) p.2.1 j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hrow,native_finite_terminalFourierVector «D» z T i a ha (A (slow a)) j]
    _ = (NativeStress.originalFourierResidual «D» raw z sf ds p.1 (A (slow a)) p.2.1) Q.val := by
      simp only [NativeStress.originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply,
        ContinuousLinearMap.coe_coe]
    _ = _ := hQ

variable {EY HY Y : Type*} {N : ℕ} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    {Reg Lab Donor Copy S F V : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {q m₁ s v d₁ p₁ : ℕ}

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F V n q m₁ s v d₁ p₁
local notation "Domain" => ℝ × (RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))) × Marks)
local notation "Second" => OldLine n → V

variable (f : M → Eu N) («π» : Y → M) (R χ : OldLine n → Y → ℝ) (A : OldLine n → Y → (Eu 4 →L[ℝ] Eu N))
    (hnA : ∀ y i x, A i y x∈normalSpace (I := I) f («π» y))
    (hΩ : ∀ q y i x, referenceNormalSprayGlobalFamily (I := I) f «π» R χ A q y i x∈normalSpace (I := I) f («π» y))

include hr in
/-- Build a registered measurement chart using the original integer
rows and installed selector on its compact native core. Only the actual
spray, its normal coordinates, and its registered physical columns
enter as measurements. -/
def nativeRegisteredChartOfPhysicalColumns (dimM : finrank ℝ E=n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : Atlas) (i : T.ids) (primal : Basis (Fin n) ℝ (Eu n))
    (term : ∀ a (ha : a∈T.K i), nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha primal)
    (slow : Marks → Y) (hslow : ContinuousOn slow (T.K i))
    (plateau : ∀ a∈T.K i, ∀ j, χ j (slow a)=1)
    (hrank : ∀ a∈T.K i, ∀ j, 3≤finrank ℝ (((A j (slow a)).codRestrict
      (normalSpace (I := I) f («π» (slow a))) (hnA (slow a) j)).toLinearMap.range))
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (coord : ∀ a, normalSpace (I := I) f («π» (slow a)) ≃L[ℝ] V)
    (seed : ∀ a∈T.K i, let p := T.decode i a
      let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
      let cols := fun j => ((A j (slow a)).codRestrict (normalSpace (I := I) f («π» (slow a))) (hnA (slow a) j)).toLinearMap
      Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker))
    (O : Set Domain) (hO : IsOpen O) (hbase : ∀ a∈T.K i, ((0:ℝ),(0:RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))),a)∈O)
    (data : Domain → Data) (vel : Domain → Second) (hvel : ContDiffOn ℝ ∞ vel O)
    (hcols : ∀ h : Fin ((n+1).choose 2), ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (data w) h) O)
    (reference : let Ω := referenceNormalSprayGlobalFamily (I := I) f «π» R χ A
      let G := fun z' : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))) × Marks => fun j k => coord z'.2
        ⟨Ω (originalSprayRawDecode (OldLine n) N z'.1) (slow z'.2) j (nativeFiniteAccelerationRows z z'.2 j k),hΩ _ _ _ _⟩
      ∀ z' : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))) × Marks, (0,z')∈O → z'.2∈T.smoothDomain i →
        vel (0,z')=(fun j => G z' j 1) ∧ ∀ h, registeredPrimitiveResidual (data (0,z')) h=
          ∑ j, (nativeChartTerminalMask «D» (T.center i:M) sf ds z'.2.1 j *
            optionalCharacterRows z.oldRows id (nativeChartBasicJets «D» raw b (T.center i:M) z'.2.1) j h) • G z' j 0) :
    RegisteredNativeMeasurementChart Reg Lab Donor Copy S F V Marks n q m₁ s v d₁ p₁ (n/20) Erase
      primal (Rows T i) f «π» R χ A hnA hΩ where
  K := T.K i
  compact := T.compactK i
  slow := slow
  r := nativeFiniteAccelerationRows z
  angle := nativeFiniteMarkedAngle z
  riesz := fun _ => fourHarmonicAccelerationColumn
  value := (native_finite_acceleration_chart «D» z T i).1
  slow_cont := hslow
  reading_cont := (native_finite_acceleration_chart «D» z T i).2.1
  independent := (native_finite_acceleration_chart «D» z T i).2.2.1
  plateau := plateau
  rank := hrank
  tensor := tensor
  coord := coord
  βref := fun a => nativeChartTerminalLabel «D» raw z b (T.center i:M) (terminalCovectorBasis primal) a.1
  maskref := fun a => nativeChartTerminalMask «D» (T.center i:M) sf ds a.1
  fee := by
    intro a ha
    obtain ⟨_,_,_,_,_,_,_,_,fee,_⟩ := term a ha
    exact fee
  erase := by
    intro a ha L hL _
    obtain ⟨_,_,_,_,_,_,_,_,_,erase⟩ := term a ha
    rw [nativeAtlasHeld_on_core «D» raw z b m ρ θ d ds δ C code lo hi ε T i a ha]
    exact erase L hL
  mark_dim := (native_material_mark_dimension (n := n) dimM).le
  seed_onto := fun a ha => native_original_compression_seed «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr
    T i primal slow (fun y j => ((A j y).codRestrict (normalSpace (I := I) f («π» y)) (hnA y j)).toLinearMap)
    a ha (seed a ha)
  O := O ∩ (fun w : Domain => w.2.2) ⁻¹' T.smoothDomain i
  O_open := hO.inter ((T.smoothDomain_open i).preimage (continuous_snd.comp continuous_snd))
  O_base := fun a ha => ⟨hbase a ha,T.K_subset_smoothDomain i ha⟩
  data := data
  vel := vel
  vel_smooth := hvel.mono inter_subset_left
  β := fun _ z' => nativeChartTerminalLabel «D» raw z b (T.center i:M) (terminalCovectorBasis primal) z'.1.1
  mask := fun _ z' => nativeChartTerminalMask «D» (T.center i:M) sf ds z'.1.1
  U := nativeFiniteRowDomain (V := Second) «D» T i
  U_open := nativeFiniteRowDomain_open «D» T i
  image_mem := fun _ hw => ⟨hw.2,mem_univ _⟩
  β_smooth := fun _ j => (nativeChartTerminalLabel_smooth «D» raw z b (T.center i:M) hr
    (terminalCovectorBasis primal) j).comp (contDiff_fst.comp contDiff_fst).contDiffOn (fun _ ht => ht.1.2)
  mask_smooth := fun _ j => nativeMovingTerminalMask_smooth_installed «D» raw (T.center i:M)
    choices ρ sf θ sw K₀ O₀ d ds dw sites (fun v : Marks × Second => v.1.1)
    (nativeFiniteRowDomain «D» T i) (contDiff_fst.comp contDiff_fst).contDiffOn (fun _ hv => hv.1.2) j
  columns_smooth := fun h => (hcols h).mono inter_subset_left
  reference_columns := by
    intro Ω G z' hz
    obtain ⟨hv,hcol⟩ := reference z' hz.1 hz.2
    refine ⟨hv,rfl,rfl,?_⟩
    intro h
    rw [hcol h]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun k : ℝ => k • G z' j 0)
      (nativeMovingTerminalLabel_masked_entry «D» raw z b (T.center i:M) hr sf ds
        (fun a : Marks => a.1) (fun _ => primal) z'.2 hz.2.2 j h).symm

end Actual
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_original_compression_seed
#print axioms CriticalEmbedding.SignedPencils.P03.nativeRegisteredChartOfPhysicalColumns
