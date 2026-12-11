import CriticalEmbedding.SignedPencils.P03.NativeBufferedExactElection

/-!
# The original Fourier compression after the buffered rotation

At a decoded mark the coordinate and physical compressions form a commuting
square. Both vertical arrows are invertible, including on the entire original
held kernel. The signed measurement election supplies the epimorphism in
coordinates once the native label and pencil bounds are applied.
-/

noncomputable section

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
open scoped BigOperators Classical ContDiff Topology TensorProduct InnerProductSpace AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _

open Function

open Filter

section Buffered

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Marks" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" x:arg => normalSpace (I := Iₘ) f x
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance (x : M) : FiniteDimensional ℝ (Old x) :=
  Module.Finite.equiv (stressFiberEquiv Iₘ M x).symm

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory Iₘ M n pos)
    {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Atlas" => NativeCompactMarkAtlas D.atlas n lo hi
local notation "Slab" => (M×Icc lo hi)
local notation "Paid" => PaidMark n M lo hi
local notation "Held" => NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε
local notation "Rows" T:arg i:arg => nativeAtlasHeld D raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Sols" => terminalSolvedScalars D raw z m ρ θ ds ε

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Lift" => (Fin (n/20) → ℝ)
local notation "Frame" => (Fin (2*n-1) → ℝ)
local notation "Holds" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε

local notation "Rad" => nativeRadiusCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code
local notation "ISlow" => Iₘ.prod 𝓘(ℝ,ℝ)
local notation "Col" => FourEnergy →L[ℝ] ReferenceAmbient n
local notation "Slow" => M × ℝ

local notation "Raw" => RealChartSpace (finrank ℝ Par)
local notation "L" => n-1
local notation "Jcost" => 13603*(Nat.sqrt n+1)
local notation "Erase" => (31*n+9)/10
local notation "AmbField" => nativePrescribedAmbient seed
local notation "FrameAt" => ((x : M) → Eu L ≃ₗᵢ[ℝ] Nrm x)

/-- The chart and the physical pencil have the same kernel after changing
both the stress coordinates and the order of the original held readings. -/
def nativeFullHeldCoordinateEquiv (T : Atlas) (i : T.ids) (y : Marks) (hy : y∈T.K i) :
    (Held (T.decode i y)).ker ≃ₗ[ℝ] (Rows T i y).ker :=
  let p := T.decode i y
  let b₀ := materialChartBasis b (T.K_point i y hy).1
  let reindex := reindexedPhysicalKernelEquiv (nativeMeasuredSlotOrder D) (Held p)
  let changeBasis := physicalHeldCoordinateEquiv b₀ (stressFiberEquiv Iₘ M p.1)
    (reindexedPhysicalHeld (nativeMeasuredSlotOrder D) (Held p))
  let eq := nativeAtlasHeld_on_core D raw z b m ρ θ d ds δ C code lo hi ε T i y hy
  (reindex.trans changeBasis).trans (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker eq.symm))

/-- On tensors this equivalence is precisely the physical stress coordinate
map. In particular the last change of the names of the rows fixes the value. -/
theorem nativeFullHeldCoordinateEquiv_val (T : Atlas) (i : T.ids) (y : Marks) (hy : y∈T.K i)
    (w : (Held (T.decode i y)).ker) :
    (nativeFullHeldCoordinateEquiv D raw z m ρ θ d ds b lo hi ε δ C code T i y hy w).val =
      physicalStressCoordinates (materialChartBasis b (T.K_point i y hy).1)
        (stressFiberEquiv Iₘ M (T.decode i y).1) w.val := rfl

local notation "Coord" => nativeFullHeldCoordinateEquiv D raw z m ρ θ d ds b lo hi ε δ C code

/-- A single masked diagonal reading, before summing the Fourier columns.
This identity holds for every member of the original kernel, including at
points where some of the mask entries vanish. -/
theorem native_masked_diagonal_on_original_kernel
    (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j)) (T : Atlas) (i : T.ids)
    (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n))
    (w : (Held (T.decode i y)).ker) (j : OldLine n) :
    let db := terminalCovectorBasis primal
    let β := nativeChartTerminalLabel D raw z b (T.center i:M) db y.1
    let mask := nativeChartTerminalMask D (T.center i:M) sf ds y.1
    mask j * measuredSquareRow db (β j) (Coord T i y hy w).val =
      originalMaskedOptional D raw z sf ds (T.decode i y).1 j w.val := by
  intro db β mask
  let p := T.decode i y
  let hx := (T.K_point i y hy).1
  let b₀ := materialChartBasis b hx
  let F := physicalStressCoordinates b₀ (stressFiberEquiv Iₘ M p.1)
  have hβ := nativeChartTerminalLabel_eq_transport D raw z b (T.center i:M) hr db p.1 hx
  have hmask := nativeChartTerminalMask_at_point D (T.center i:M) sf ds p.1 hx
  have hpoint := (T.K_point i y hy).2.1
  rw [hpoint] at hβ hmask
  rw [native_masked_optional_coefficient D raw z sf ds p.1 b₀ j w.val]
  rw [show mask j=installedOptionalMask D sf ds j p.1 from congrFun hmask j]
  congr 1
  change pencilStressReading db (F w.val) (β j) (β j)=_
  rw [show β j=pencilBasisCoordinates (physicalCovectorBasis b₀) db
    (nativeTerminalCharacter D raw z p.1 j) from congrFun hβ j,pencilStressReading_basis_change] <;> rfl

/-- Evaluate the full commuting square on an original stress. The
codomain coordinates may depend on this point and need only be linear. -/
theorem native_exact_columns_original_square {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j)) (T : Atlas) (i : T.ids)
    (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n))
    (A : OldLine n → FourEnergy →ₗ[ℝ] Y) (e : Y →ₗ[ℝ] Z) (w : (Held (T.decode i y)).ker) :
    let p := T.decode i y
    let db := terminalCovectorBasis primal
    let β := nativeChartTerminalLabel D raw z b (T.center i:M) db y.1
    let mask := nativeChartTerminalMask D (T.center i:M) sf ds y.1
    let G := fun j => e (A j (nativeFiniteAccelerationRows z y j 0))
    exactColumnResidual db β mask G (Coord T i y hy w).val =
      e ((NativeStress.originalFourierResidual D raw z sf ds p.1 A p.2.1) w.val) := by
  intro p db β mask G
  simp only [exactColumnResidual,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,NativeStress.originalFourierResidual,
    LinearMap.sum_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [native_masked_diagonal_on_original_kernel D raw z m ρ sf θ d ds b lo hi ε δ C code hr T i y hy primal w j]
  exact congrArg (fun v => originalMaskedOptional D raw z sf ds p.1 j w.val • e v)
    (native_finite_terminalFourierVector D z T i y hy A j)

/-- Both surjectivity tests concern the entire original held kernel. This
allows passage back to native normal vectors after a signed raw election. -/
theorem native_exact_columns_original_surjective_iff {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j)) (T : Atlas) (i : T.ids)
    (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n))
    (A : OldLine n → FourEnergy →ₗ[ℝ] Y) (e : Y ≃ₗ[ℝ] Z) :
    let p := T.decode i y
    let db := terminalCovectorBasis primal
    let β := nativeChartTerminalLabel D raw z b (T.center i:M) db y.1
    let mask := nativeChartTerminalMask D (T.center i:M) sf ds y.1
    let G := fun j => e (A j (nativeFiniteAccelerationRows z y j 0))
    Surjective ((exactColumnResidual db β mask G).toLinearMap.domRestrict (Rows T i y).ker) ↔
      Surjective ((NativeStress.originalFourierResidual D raw z sf ds p.1 A p.2.1).domRestrict (Held p).ker) := by
  intro p db β mask G
  let J := Coord T i y hy
  let S := (exactColumnResidual db β mask G).toLinearMap.domRestrict (Rows T i y).ker
  let P := (NativeStress.originalFourierResidual D raw z sf ds p.1 A p.2.1).domRestrict (Held p).ker
  have hcomm (w : (Held p).ker) : S (J w)=e (P w) :=
    native_exact_columns_original_square D raw z m ρ sf θ d ds b lo hi ε δ C code hr T i y hy primal A e.toLinearMap w
  constructor
  · intro hs v
    obtain ⟨u,hu⟩ := hs (e v)
    let w := J.symm u
    refine ⟨w,e.injective (?_ : e (P w)=e v)⟩
    calc
      e (P w) = S (J w) := (hcomm w).symm
      _ = S u := congrArg S (J.apply_symm_apply u)
      _ = e v := hu
  · intro hp u
    obtain ⟨w,hw⟩ := hp (e.symm u)
    refine ⟨J w,?_⟩
    change S (J w)=u
    rw [hcomm,hw,e.apply_symm_apply]

/-- Obtain surjectivity from the full measured conclusion. All eight
antecedents are paid by the native terminal data in the actual tangent
basis and the finite atlas labels. -/
theorem native_exact_columns_onto_of_measured_patch {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (T : Atlas) (i : T.ids) (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n))
    (term : nativeFiniteTerminalInputsAt D raw z m ρ sf θ d ds b δ C code ε T i y hy primal)
    (G : OldLine n → Z) :
    let db := terminalCovectorBasis primal
    let β := nativeChartTerminalLabel D raw z b (T.center i:M) db y.1
    let mask := nativeChartTerminalMask D (T.center i:M) sf ds y.1
    let B := Rows T i y
    let P := (exactColumnResidual db β mask G).toLinearMap
    measuredSignedPatchConclusion (measuredHeldForms db B) (measuredHeldResidual db B (P.domRestrict B.ker))
      β mask n Jcost (n/20) Erase (n/20) → Surjective (P.domRestrict B.ker) := by
  intro db β mask B P
  let p := T.decode i y
  let b₀ := materialChartBasis b (T.K_point i y hy).1
  let B₀ := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b₀ (nativeMeasuredSlotOrder D)
  have eqB : B=B₀ := nativeAtlasHeld_on_core D raw z b m ρ θ d ds δ C code lo hi ε T i y hy
  rw [eqB]
  intro hm
  obtain ⟨_,_,_,hNative,_,hl,hu,hlabels,hcount,hspan⟩ := term
  obtain ⟨_,_,_,h₁,h₂,_,h₃⟩ := hNative.1
  let op := measuredHeldResidual db B₀ (P.domRestrict B₀.ker)
  obtain ⟨ha,hb,hc⟩ := measured_residual_bounds_change_basis (physicalCovectorBasis b₀) db B₀ op
    Jcost (97*n/100) h₁ h₂ (fun w hw => (h₃ w hw).1)
  obtain ⟨onto,_⟩ := hm hl hu hlabels hcount (fun s hs _ => hspan s hs) ha hb hc
  intro v
  obtain ⟨w,hw⟩ := onto v
  obtain ⟨u,rfl⟩ := (measuredHeldEquiv db B₀).surjective w
  exact ⟨u,by simpa only [measuredHeldResidual_apply] using hw⟩

/-- The actual sphere-rotated label coefficient valued in its normal
fiber, with the two raw parameters kept separate. -/
def nativeRotatedBufferedColumn (R χ : OldLine n → Slow → ℝ) (a q : Par) (y : Slow) (j : OldLine n) :
    FourEnergy →ₗ[ℝ] Nrm y.1 :=
  ((referenceNormalSprayGlobalFamily (I := Iₘ) f Prod.fst R χ (AmbField R a) q y j).codRestrict
    (Nrm y.1) (nativeBufferedSprayNormal seed R χ a q y j)).toLinearMap

local notation "Column" => nativeRotatedBufferedColumn seed
local notation "Decode" => originalSprayRawDecode (OldLine n) (2*n-1)
local notation "Read" => nativeBufferedExactRead seed z

/-- The first Fourier coordinate sent to the signed election is the
first Fourier coordinate of this very rotated normal field. -/
theorem native_buffered_coordinate_read_eq (R χ : OldLine n → Slow → ℝ) (a : Par) (q : Raw)
    (c : M) (frame : FrameAt) (y : Marks) (j : OldLine n) :
    let s := nativeOpenSlowPoint (I := Iₘ) c y
    Read R χ a c frame q y j=(frame s.1).symm (Column R χ a (Decode q) s j (nativeFiniteAccelerationRows z y j 0)) :=
  rfl

variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}

local notation "Accepted" eps:arg T:arg i:arg => nativeExactRegisteredAt (Reg := Reg) (Lab := Lab)
  (Donor := Donor) (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁)
  (v₁ := v₁) (d₁ := d₁) (p₁ := p₁) D raw z b m ρ θ d ds δ C code lo hi eps sf T i

/-- The selected buffered field compresses onto the whole original
normal fiber at the actual mark, with the original material variables
and angular characters in the operator. -/
theorem native_selected_buffered_original_epimorphism (R χ : OldLine n → Slow → ℝ) (a : Par) (q : Raw)
    (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j)) (T : Atlas) (i : T.ids)
    (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)) (frame : FrameAt)
    (term : nativeFiniteTerminalInputsAt D raw z m ρ sf θ d ds b δ C code ε T i y hy primal)
    (selected : Accepted ε T i primal (Read R χ a (T.center i:M) frame q y) y) :
    let p := T.decode i y
    let B := Held p
    let s := ((p.1,p.2.2.val) : Slow)
    Surjective ((NativeStress.originalFourierResidual D raw z sf ds p.1
      (Column R χ a (Decode q) s) p.2.1).domRestrict B.ker) := by
  intro p B s
  let s₀ := nativeOpenSlowPoint (I := Iₘ) (T.center i:M) y
  let G := Read R χ a (T.center i:M) frame q y
  have hs : s₀=s := nativeOpenSlowPoint_on_core D T i y hy
  have model := native_exact_columns_onto_of_measured_patch D raw z m ρ sf θ d ds b lo hi ε δ C code
    T i y hy primal term G selected.1
  have original := (native_exact_columns_original_surjective_iff D raw z m ρ sf θ d ds b lo hi ε δ C code hr
    T i y hy primal (Column R χ a (Decode q) s₀) (frame s₀.1).symm.toLinearEquiv).mp model
  exact hs ▸ original

/-- Three statements about the actual rotated field: exact energy on the
slow space, rank at each label over this mark, and the submersion on the
original two readings, differentiated with respect to the raw coefficients. -/
def nativeBufferedRotationAt (R χ : OldLine n → Slow → ℝ) (a : Par) (q : Raw)
    (s : Slow) (y : Marks) : Prop :=
  let A := Column R χ a
  let ω := Decode q
  let G := fun k : Par => fun j h => A k s j (nativeFiniteAccelerationRows z y j h)
  (∀ x j,CriticalEmbedding.Stress.Phase1.energySq (A ω) x j=R j x^2) ∧
    (∀ j,CriticalEmbedding.Stress.Phase1.rankAtLeastThree (A ω) s j) ∧
    HasFDerivAt G (fderiv ℝ G ω) ω ∧ Surjective (fderiv ℝ G ω)

/-- The compact rank-and-submersion ball, transported through the
actual raw basis chart. It contains the entire closed coordinate ball. -/
theorem native_buffered_rotation_geometry_ball (R χ : OldLine n → Slow → ℝ) (a : Par)
    (T : Atlas) (i : T.ids) (K : Set Marks) (hKT : K⊆T.K i)
    (pay : nativePrescribedSphereOnCore seed D raw z m ρ sf θ d ds lo hi ε δ C code R χ T i K a) :
    ∃ r>0, ∀ q∈Metric.closedBall (0 : Raw) r, ∀ y∈K,
      nativeBufferedRotationAt seed z R χ a q (nativeFiniteSlowPoint D T i y) y := by
  obtain ⟨_,_,hΩ,_,_,energy,r,hr,regular⟩ := pay
  let e := Decode
  have zeroBall : e ⁻¹' Metric.ball (0 : Par) r ∈ 𝓝 (0 : Raw) :=
    e.continuous.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero] using Metric.ball_mem_nhds (0 : Par) hr)
  obtain ⟨δ',hδ',inside⟩ := Metric.mem_nhds_iff.mp zeroBall
  refine ⟨δ'/2,half_pos hδ',?_⟩
  intro q hq y hy
  have hq' : e q∈Metric.ball (0 : Par) r := inside
    (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt (half_lt_self hδ')))
  have reg := regular (e q) hq' y hy
  rw [←nativeOpenSlowPoint_on_core D T i y (hKT hy)]
  exact ⟨energy (e q),reg.1,reg.2⟩

/-- The finite list of compact marks and buffered fields admits one radius
for all their deterministic physical conditions. The proof intersects the
neighborhoods before applying the signed election. -/
theorem native_buffered_rotation_geometry_atlas (R χ : OldLine n → Slow → ℝ)
    (t : Finset Slab) (U : t → Set Slab) (a : t → Par) (T : Atlas)
    (pay : ∀ i j,nativePrescribedSphereOnCore seed D raw z m ρ sf θ d ds lo hi ε δ C code
      R χ T i (nativeBufferedMarkCore T i (U j)) (a j)) :
    ∃ r>0, ∀ q∈Metric.closedBall (0 : Raw) r, ∀ i j y, y∈nativeBufferedMarkCore T i (U j) →
      nativeBufferedRotationAt seed z R χ (a j) q (nativeFiniteSlowPoint D T i y) y := by
  classical
  let good := fun (i : T.ids) (j : t) (q : Raw) => ∀ y∈nativeBufferedMarkCore T i (U j),
    nativeBufferedRotationAt seed z R χ (a j) q (nativeFiniteSlowPoint D T i y) y
  have localGood (i : T.ids) (j : t) : ∀ᶠ q in 𝓝 (0 : Raw),good i j q := by
    obtain ⟨r,hr,h⟩ := native_buffered_rotation_geometry_ball seed D raw z m ρ sf θ d ds
      lo hi ε δ C code R χ (a j) T i (nativeBufferedMarkCore T i (U j)) inter_subset_left (pay i j)
    filter_upwards [Metric.ball_mem_nhds (0 : Raw) hr] with q hq
    exact h q (Metric.ball_subset_closedBall hq)
  have common : ∀ᶠ q in 𝓝 (0 : Raw),∀ i j,good i j q :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (localGood i)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp common
  refine ⟨r/2,half_pos hr,?_⟩
  intro q hq
  exact hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt (half_lt_self hr)))

local notation "RawGood" eps:arg => nativeBufferedRegisteredAtRaw (Reg := Reg) (Lab := Lab)
  (Donor := Donor) (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁)
  (v₁ := v₁) (d₁ := d₁) (p₁ := p₁) seed D raw z m ρ sf θ d ds b lo hi eps δ C code

/-- Physical data at all the original marked points of the atlas, after a
single rotation of the family of buffered fields. Each residual retains
the array that was originally elected on its own buffer. -/
def nativeBufferedPhysicalAtRaw (R χ : OldLine n → Slow → ℝ) (t : Finset Slab)
    (U : t → Set Slab) (a : t → Par) (T : Atlas) (q : Raw) : Prop :=
  ∀ i j y, y∈nativeBufferedMarkCore T i (U j) →
    let p := T.decode i y
    let s := nativeFiniteSlowPoint D T i y
    nativeBufferedRotationAt seed z R χ (a j) q s y ∧
      Surjective ((NativeStress.originalFourierResidual D raw z sf ds p.1
        (Column R χ (a j) (Decode q) s) p.2.1).domRestrict (Held p).ker)

local notation "Phys" => nativeBufferedPhysicalAtRaw seed D raw z m ρ sf θ d ds lo hi ε δ C code

/-- On a single ball the selected exact registered measurements and all
the original restricted epimorphisms hold at once. Only the signed part
uses an almost-everywhere set. -/
theorem ae_native_buffered_physical_after_exact
    (R χ : OldLine n → Slow → ℝ) (t : Finset Slab) (U : t → Set Slab) (a : t → Par) (T : Atlas)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → FrameAt)
    (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j))
    (pay : ∀ i j,nativePrescribedSphereOnCore seed D raw z m ρ sf θ d ds lo hi ε δ C code
      R χ T i (nativeBufferedMarkCore T i (U j)) (a j))
    (term : ∀ i y (hy : y∈T.K i),nativeFiniteTerminalInputsAt D raw z m ρ sf θ d ds b δ C code ε T i y hy (primal i))
    (r : ℝ) (hr' : 0<r)
    (he : ∀ᵐ q : Raw, q∈Metric.closedBall 0 r → RawGood ε R χ t U a T primal frame q) :
    ∃ δ'>0, δ'≤r ∧ ∀ᵐ q : Raw,q∈Metric.closedBall 0 δ' →
      RawGood ε R χ t U a T primal frame q ∧ Phys R χ t U a T q := by
  obtain ⟨s,hs,hgeom⟩ := native_buffered_rotation_geometry_atlas seed D raw z m ρ sf θ d ds
    lo hi ε δ C code R χ t U a T pay
  refine ⟨min r s,lt_min hr' hs,min_le_left _ _,?_⟩
  filter_upwards [he] with q heq
  intro hq
  have good := heq (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hq).trans (min_le_left _ _)))
  have hphys := hgeom q (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hq).trans (min_le_right _ _)))
  refine ⟨good,?_⟩
  intro i j y hy
  refine ⟨hphys i j y hy,?_⟩
  exact native_selected_buffered_original_epimorphism seed D raw z m ρ sf θ d ds b lo hi ε δ C code R χ
    (a j) q hr T i y hy.1 (primal i) (frame i) (term i y hy.1) (good.1 i j y hy)

/-- Choose one rotation inside any positive-measure portion of the common
ball, preserving every previously almost-sure condition on this raw value. -/
theorem native_buffered_physical_election (R χ : OldLine n → Slow → ℝ)
    (t : Finset Slab) (U : t → Set Slab) (a : t → Par) (T : Atlas)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → FrameAt)
    (r : ℝ) (he : ∀ᵐ q : Raw, q∈Metric.closedBall 0 r →
      RawGood ε R χ t U a T primal frame q ∧ Phys R χ t U a T q)
    (P : Set Raw) (hP : 0<volume P) (hsub : P⊆Metric.closedBall 0 r)
    (prior : Par → Prop) (hprior : ∀ᵐ q : Raw,prior (Decode q)) :
    ∃ q∈P,prior (Decode q) ∧ RawGood ε R χ t U a T primal frame q ∧ Phys R χ t U a T q := by
  obtain ⟨q,hq,hprior',hgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hP.ne'
    (ae_restrict_of_ae (hprior.and he))
  exact ⟨q,hq,hprior',hgood (hsub hq)⟩

/-- Physical epimorphisms and signed groups hold for one arbitrarily small
rotation, imposing any earlier almost-sure condition on its decoded value.
This uses the signed election itself as well as the deterministic small ball. -/
theorem ae_native_buffered_physical_atlas (R χ : OldLine n → Slow → ℝ) (t : Finset Slab) (U : t → Set Slab) (a : t → Par)
    (cov : (univ : Set Slab)⊆⋃ j,U j) (T : Atlas)
    (pay : ∀ i j,nativePrescribedSphereOnCore seed D raw z m ρ sf θ d ds lo hi ε δ C code R χ T i
      (nativeBufferedMarkCore T i (U j)) (a j))
    (H : NativeHeldNormalAtlas (V := Eu L) D raw z b m ρ θ d ds δ C code lo hi ε f T)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n))
    (term : ∀ i y (hy : y∈T.K i),nativeFiniteTerminalInputsAt D raw z m ρ sf θ d ds b δ C code ε T i y hy (primal i))
    (frame : T.ids → FrameAt) (hsFrame : ∀ i k,ContMDiffOn Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ k)).val) (nativePhysicalFrameWindow (I := Iₘ) f (H.anchor i)))
    (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ j,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw j)) (hR : ∀ j y,0<R j y)
    (hRs : ∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R j)) (hχs : ∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (χ j))
    (plateau : ∀ x (s : Icc lo hi) k,χ k (x,s.val)=1)
    (hn : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n (D.beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := Iₘ) pos D.name raw choices ρ sf θ sw K₀ O₀ d ds dw) :
    ∃ r>0, (∀ᵐ q : Raw,q∈Metric.closedBall 0 r →
      RawGood ε R χ t U a T primal frame q ∧ Phys R χ t U a T q) ∧
      ∀ (u : ℝ), 0<u → ∀ (prior : Par → Prop), (∀ᵐ q : Raw,prior (Decode q)) →
        ∃ q∈Metric.ball (0 : Raw) (min u r), prior (Decode q) ∧
          RawGood ε R χ t U a T primal frame q ∧ Phys R χ t U a T q := by
  obtain ⟨δ',hδ',hsel⟩ := ae_native_buffered_exact_atlas
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (S := S) (F := F)
    (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C code R χ t U a cov T pay H primal term frame hsFrame
    hf hiRef hr hR hRs hχs plateau hn sw choices K₀ O₀ dw sites
  obtain ⟨r,hr',_,hall⟩ := ae_native_buffered_physical_after_exact seed D raw z m ρ sf θ d ds b
    lo hi ε δ C code R χ t U a T primal frame hr pay term δ' hδ' hsel
  refine ⟨r,hr',hall,?_⟩
  intro u hu prior priorAE
  obtain ⟨q,hq,hprior,good⟩ := choose_registered_raw_from_full_measure Decode
    (fun q => RawGood ε R χ t U a T primal frame q ∧ Phys R χ t U a T q)
    hr' hall u hu prior priorAE
  exact ⟨q,hq,hprior,good⟩

/-- Restrict the simultaneous election to the physical torus phase, retaining
the actual scale, original held kernel, first Fourier reading, and the
two-reading derivative on precisely the selected buffer. -/
theorem native_physical_buffered_material_phase (R χ : OldLine n → Slow → ℝ)
    (t : Finset Slab) (U : t → Set Slab) (a : t → Par) (T : Atlas)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → FrameAt) (q : Raw)
    (he : RawGood ε R χ t U a T primal frame q) (phys : Phys R χ t U a T q)
    (x : M) (scale : ℝ) (pulse : Icc lo hi) :
    let phase := physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) scale x
    let p : Paid := (x,phase,pulse)
    ∃ (i : T.ids) (j : t) (y : Marks), y∈nativeBufferedMarkCore T i (U j) ∧ T.decode i y=p ∧
      (∀ k,nativeFiniteMarkedAngle z y k=((installedOptionalScalar D raw z k x/scale : ℝ) : Real.Angle)) ∧
      Accepted ε T i (primal i) (Read R χ (a j) (T.center i:M) (frame i) q y) y ∧
      nativeBufferedRotationAt seed z R χ (a j) q (x,pulse.val) y ∧
      Surjective ((NativeStress.originalFourierResidual D raw z sf ds x
        (Column R χ (a j) (Decode q) (x,pulse.val)) phase).domRestrict (Held p).ker) := by
  intro phase p
  obtain ⟨i,j,y,hy,hp,angles,hreg⟩ := native_buffered_exact_material_phase seed D raw z m ρ sf θ d ds
    b lo hi ε δ C code R χ t U a T primal frame q he x scale pulse
  refine ⟨i,j,y,hy,hp,angles,hreg,?_⟩
  have hg := phys i j y hy
  change nativeBufferedRotationAt seed z R χ (a j) q (nativeFiniteSlowPoint D T i y) y ∧
    Surjective ((NativeStress.originalFourierResidual D raw z sf ds (T.decode i y).1
      (Column R χ (a j) (Decode q) (nativeFiniteSlowPoint D T i y)) (T.decode i y).2.1).domRestrict
        (Held (T.decode i y)).ker) at hg
  simpa only [nativeFiniteSlowPoint,hp] using hg

end Buffered
end CriticalEmbedding.SignedPencils.P03
