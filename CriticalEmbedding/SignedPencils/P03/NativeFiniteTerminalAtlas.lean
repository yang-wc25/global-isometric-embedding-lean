import CriticalEmbedding.SignedPencils.P03.NativeCompactMarkAtlas
import CriticalEmbedding.SignedPencils.P03.NativeRegisteredSignedWindow
import CriticalEmbedding.SignedPencils.P03.NativeRegisteredEnergyCharts

/-!
# The actual terminal data on one compact native atlas

Every finite core uses its own original plateau, while the donor masks,
integer labels, stress floor and the signed counts keep the same raw
field, positive coupling and paid mark. The compact atlas is a parameter
of the transport. Thus the exact measured kernel frame and the terminal
coordinate rows can be selected on precisely the same cores.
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
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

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

variable (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (b₀ : Basis (Fin n) ℝ E) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {lo hi : ℝ} (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Paid" => PaidMark n M lo hi
local notation "Nfoot" => (Prod.fst : Paid → M)
local notation "Ncore" => (NativeStress.core (I := I) b₀ Nfoot continuous_fst).Fiber

open SignedPencilScratch QuadraticMap CriticalEmbedding.NewBatch01

private local instance {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Mark" => HeldChartMark E (n/20)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi

/-- At an actual core point this is the original paid measured pencil
and its chart formula, including all primitive integer entries. -/
def nativeFiniteTerminalInputsAt (ε : ℝ) (T : Atlas) (i : T.ids) (y : Mark)
    (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)) : Prop :=
  let c := T.center i
  let p := T.decode i y
  let hx := (T.K_point i y hy).1
  let b := materialChartBasis b₀ hx
  let db := terminalCovectorBasis primal
  let B := nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε p b (nativeMeasuredSlotOrder «D»)
  let β := nativeChartTerminalLabel «D» raw z b₀ (c : M) db y.1
  let mask := nativeChartTerminalMask «D» (c : M) sf ds y.1
  let P := span ℝ (range β)
  β=nativeRegisteredTerminalLabel «D» raw z b₀ p c hx primal ∧
  mask=(fun j => installedOptionalMask «D» sf ds j p.1) ∧
  (∀ j h, originalMaskedSquareEntry db β mask j h=mask j *
    optionalCharacterRows z.oldRows id (nativeChartBasicJets «D» raw b₀ (c : M) y.1) j h) ∧
  nativeTerminalSignedInputs «D» raw z m ρ sf θ d ds b₀ δ C code ε p c hx ∧
  nativeMeasuredSignedIndices «D» raw z m ρ θ d ds δ C code ε p b (nativeMeasuredSlotOrder «D») ∧
  n/20-1≤finrank ℝ P ∧ finrank ℝ P≤n/20 ∧
  (∀ L : Finset (OldLine n), L.card=n/20 → span ℝ (measuredTerminalLabel β '' (L : Set _))=⊤) ∧
  (31*n+9)/10+n/20≤(Finset.univ.filter fun j => mask j≠0).card+1 ∧
  ∀ L : Finset (OldLine n), L.card=(31*n+9)/10 →
    span ℝ (heldCubicSquare (measuredHeldForms db B) P (measuredTerminalLabel β) mask '' (L : Set _))=⊤

set_option maxHeartbeats 800000 in
/-- The Euclidean coordinate of the chosen compact representative
reconstructs its original covector and donor coefficient, on the very
same local kernel as the signed-index bound. -/
theorem native_finite_terminal_inputs_at (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (ε : ℝ) (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n))
    (hall : ∀ (p : Paid) (c : «D».atlas.centers), «D».atlas.bump c p.1=1 →
      ∀ hx : p.1∈(extChartAt I (c : M)).source,
        nativeTerminalSignedInputs «D» raw z m ρ sf θ d ds b₀ δ C code ε p c hx ∧
        nativeMeasuredSignedIndices «D» raw z m ρ θ d ds δ C code ε p (materialChartBasis b₀ hx) (nativeMeasuredSlotOrder «D»)) :
    nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b₀ δ C code ε T i y hy primal := by
  let p := T.decode i y
  let c := T.center i
  let db := terminalCovectorBasis primal
  have hx := (T.K_point i y hy).1
  have hxy : extChartAt I (c : M) p.1=y.1 := (T.K_point i y hy).2.1
  have hp : «D».atlas.bump c p.1=1 := (T.K_point i y hy).2.2.eq_of_nhds
  obtain ⟨hinputs,hsig⟩ := hall p c hp hx
  have hβ := nativeChartTerminalLabel_eq_transport «D» raw z b₀ (c : M) hr db p.1 hx
  have hmask := nativeChartTerminalMask_at_point «D» (c : M) sf ds p.1 hx
  rw [hxy] at hβ hmask
  have er := native_chart_registered_terminal_inputs «D» raw z b₀ m ρ sf θ d ds δ C code
    hr ε p c hx db hinputs
  dsimp only at er
  rw [hxy] at er
  refine ⟨hβ,hmask,?_,hinputs,hsig,er⟩
  intro j h
  have he := nativeChartTerminalLabel_masked_entry «D» raw z b₀ (c : M) hr db sf ds p.1 hx j h
  rw [hxy] at he
  rw [show nativeChartTerminalMask «D» (c : M) sf ds y.1 j=installedOptionalMask «D» sf ds j p.1 from congrFun hmask j]
  exact he

/-- Uniform scale and floor for all pre-existing finite atlases at
once. In particular an atlas already chosen for the original held
kernel or registered energy need not be replaced. -/
theorem native_every_finite_terminal_atlas (hn : 6400*(2048+1)≤n)
    (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (hs : InstalledRewrittenSites (I := I) pos «D».name raw v ρ sf θ sw K O d ds η)
    (hw : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b₀ metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∀ (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)),
        nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b₀ δ C code ε T i y hy primal := by
  obtain ⟨a,κ,ha,hκ,pay⟩ := nativeBasicRankWindow_signed_every_plateau «D» raw z m ρ sf θ sw d ds
    b₀ metric δ C code hn hr v K O η hs hw
  refine ⟨a,κ,ha,hκ,?_⟩
  intro ε hε
  exact ⟨(pay ε hε).1,fun T i y hy primal => native_finite_terminal_inputs_at «D» raw z m ρ sf θ d ds
    b₀ δ C code hr ε T i y hy primal (pay ε hε).2⟩

section Readings

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Read jointly in the slow mark and additional measured variables,
on an open neighborhood of precisely this compact core. -/
def nativeFiniteRowDomain (T : Atlas) (i : T.ids) : Set (Mark × V) :=
  T.smoothDomain i ×ˢ univ

theorem nativeFiniteRowDomain_open (T : Atlas) (i : T.ids) :
    IsOpen (nativeFiniteRowDomain (V := V) «D» T i) := (T.smoothDomain_open i).prod isOpen_univ

theorem nativeFiniteRowDomain_core (T : Atlas) (i : T.ids) (s : Mark × V) (hy : s.1∈T.K i) :
    s∈nativeFiniteRowDomain (V := V) «D» T i := ⟨T.K_subset_smoothDomain i hy,mem_univ _⟩

/-- Smooth readers, reconstructed integer derivatives and donor masks
on each open neighborhood of an original core. Smoothness is needed
only on that neighborhood, including when the primal frame moves with
the second readings. -/
theorem native_finite_chart_smooth_rows (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (hsite : InstalledRewrittenSites (I := I) pos «D».name raw v ρ sf θ sw K O d ds η)
    (T : Atlas) (primal : T.ids → Mark × V → Basis (Fin n) ℝ (Eu n))
    (hp : ∀ i k, ContDiffOn ℝ ∞ (fun w => primal i w k) (nativeFiniteRowDomain «D» T i)) :
    ∀ i : T.ids, let c := T.center i
      let U := nativeFiniteRowDomain (V := V) «D» T i
      let foot := (fun w : Mark × V => w.1.1)
      ContDiffOn ℝ ∞ (fun w => (terminalCovectorBasis (primal i w)).equivFun.toContinuousLinearEquiv.toContinuousLinearMap) U ∧
      (∀ j, ContDiffOn ℝ ∞ (fun w => nativeMovingTerminalLabel «D» raw z b₀ (c : M) foot (primal i) w j) U) ∧
      ∀ j, ContDiffOn ℝ ∞ (fun w => nativeChartTerminalMask «D» (c : M) sf ds (foot w) j) U := by
  intro i c U foot
  have hfoot : ContDiffOn ℝ ∞ foot U := (contDiff_fst.comp contDiff_fst).contDiffOn
  have hmaps : MapsTo foot U (extChartAt I (c : M)).target := fun _ hw => hw.1.2
  exact ⟨nativeRegisteredRead_smooth (primal i) U (hp i),
    nativeMovingTerminalLabel_smooth «D» raw z b₀ (c : M) hr foot (primal i) U
      (nativeFiniteRowDomain_open «D» T i) hfoot hmaps (hp i),
    nativeMovingTerminalMask_smooth_installed «D» raw (c : M) v ρ sf θ sw K O d ds η hsite foot U hfoot hmaps⟩

/-- All three registered functions have their exact values on the
physical core, for each choice of the second reading. In particular the
same marked point furnishes both the source score and its primitive
column at every coefficient. -/
theorem native_finite_chart_readings_at (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) (v : V)
    (primal : Mark × V → Basis (Fin n) ℝ (Eu n)) :
    let c := T.center i
    let s := (y,v)
    let p := T.decode i y
    let hx := (T.K_point i y hy).1
    let db := terminalCovectorBasis (primal s)
    let foot := fun a : Mark × V => a.1.1
    let β := nativeMovingTerminalLabel «D» raw z b₀ (c : M) foot primal s
    let mask := nativeChartTerminalMask «D» (c : M) sf ds y.1
    β=nativeRegisteredTerminalLabel «D» raw z b₀ p c hx (primal s) ∧
    mask=(fun j => installedOptionalMask «D» sf ds j p.1) ∧
    (∀ j, db.equivFun (β j)=nativeChartTerminalCoordinates «D» raw z b₀ (c : M) y.1 j) ∧
    ∀ j h, originalMaskedSquareEntry db β mask j h =
      installedOptionalMask «D» sf ds j p.1 *
        optionalCharacterRows z.oldRows id (nativeChartBasicJets «D» raw b₀ (c : M) y.1) j h := by
  intro c s p hx db foot β mask
  have hxy := (T.K_point i y hy).2.1
  have hβ := nativeChartTerminalLabel_eq_transport «D» raw z b₀ (c : M) hr db p.1 hx
  have hm := nativeChartTerminalMask_at_point «D» (c : M) sf ds p.1 hx
  rw [hxy] at hβ hm
  refine ⟨hβ,hm,fun j => nativeChartTerminalLabel_coordinates «D» raw z b₀ (c : M) db y.1 j,?_⟩
  intro j h
  have hrow := nativeChartTerminalLabel_masked_entry «D» raw z b₀ (c : M) hr db sf ds p.1 hx j h
  rwa [hxy] at hrow

/-- The reference labels of a mark-fixed primal frame are the same
for every value of the second reading. Each resulting vector-valued
primitive sum is the actual labelled integer coefficient sum on
this core, with the same (possibly vanishing) masks. -/
theorem native_finite_reference_primitive_sum
    (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) (v : V)
    (primal : Mark → Basis (Fin n) ℝ (Eu n)) (first : OldLine n → V)
    (h : Fin ((n+1).choose 2)) :
    let c := T.center i
    let p := T.decode i y
    let hx := (T.K_point i y hy).1
    let foot := (fun s : Mark × V => s.1.1)
    let P := (fun s : Mark × V => primal s.1)
    let β := nativeMovingTerminalLabel «D» raw z b₀ (c : M) foot P (y,v)
    let mask := nativeChartTerminalMask «D» (c : M) sf ds y.1
    let db := terminalCovectorBasis (primal y)
    β=nativeRegisteredTerminalLabel «D» raw z b₀ p c hx (primal y) ∧
    mask=(fun j => installedOptionalMask «D» sf ds j p.1) ∧
    (∀ v' : V, nativeMovingTerminalLabel «D» raw z b₀ (c : M) foot P (y,v')=β) ∧
    (∑ j, originalMaskedSquareEntry db β mask j h • first j)=
      ∑ j, (installedOptionalMask «D» sf ds j p.1 *
        optionalCharacterRows z.oldRows id (nativeChartBasicJets «D» raw b₀ (c : M) y.1) j h) • first j := by
  intro c p hx foot P β mask db
  have he := native_finite_chart_readings_at «D» raw z sf ds b₀ hr T i y hy v P
  refine ⟨he.1,he.2.1,fun _ => rfl,?_⟩
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun a : ℝ => a • first j) (he.2.2.2 j h)


end Readings

/-- The coefficient table used in the terminal tests on a compact
representative. Its tangent basis is fixed by that original atlas
center and the original paid mark. -/
def nativeAtlasMeasuredTable (ε : ℝ) (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) :
    PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ) :=
  nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε (T.decode i y)
    (materialChartBasis b₀ (T.K_point i y hy).1) (nativeMeasuredSlotOrder «D»)

/-- The exact frame produced in the lifted chart, evaluated at one of
its original compact representatives. Here the tangent trivialization
basis and the derivative-defined material basis give literally the same
measured table. -/
theorem native_finite_frame_on_core (ε : ℝ) (T : Atlas)
    (J : T.ids → Mark → Eu (2*n-1) →L[ℝ] PencilStressCoordinates n)
    (hJ : ∀ (i : T.ids) (x : M) (hx : x∈(extChartAt I (T.center i : M)).source)
      (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      let y : Mark := (extChartAt I (T.center i : M) x,v,s.val)
      let p : Paid := (x,(fun k => (v k : Real.Angle)),s)
      let t := nativeHeldTangentChart (T.center i : M) x hx
      let B := nativeMeasuredTable «D» raw z m ρ θ d ds δ C code ε p
        (b₀.map t.symm.toLinearEquiv) (nativeMeasuredSlotOrder «D»)
      y∈T.U i → (J i y).range=B.ker ∧ Function.Injective (J i y) ∧ Function.Surjective B) :
    ∀ (i : T.ids) (y : Mark) (hy : y∈T.K i),
      let B := nativeAtlasMeasuredTable «D» raw z m ρ θ d ds b₀ δ C code ε T i y hy
      (J i y).range=B.ker ∧ Function.Injective (J i y) ∧ Function.Surjective B := by
  intro i y hy B
  let c := T.center i
  let p := T.decode i y
  have hx : p.1∈(extChartAt I (c : M)).source := (T.K_point i y hy).1
  have he : (extChartAt I (c : M) p.1,y.2.1,p.2.2.val)=y :=
    Prod.ext (T.K_point i y hy).2.1 (Prod.ext rfl (T.decode_values i y hy).2.2)
  have hp : (p.1,(fun j => (y.2.1 j : Real.Angle)),p.2.2)=p :=
    Prod.ext rfl (Prod.ext (T.decode_values i y hy).2.1.symm rfl)
  have h := hJ i p.1 hx y.2.1 p.2.2
  dsimp only at h
  rw [he,hp,← materialChartBasis_eq_nativeHeld b₀ (c : M) p.1 hx] at h
  exact h (T.K_subset_U i hy)

/-- On one interval select the finite frame atlas once. Every compact
core comes with the exact measured frame, all positive and negative
index bounds, the integer rows, dimensions and masks. The same metric
floor applies simultaneously to all the cores and all their overlaps. -/
theorem native_window_finite_frames_and_terminal_inputs (hn : 6400*(2048+1)≤n)
    (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (hsite : InstalledRewrittenSites (I := I) pos «D».name raw v ρ sf θ sw K O d ds η)
    (hw : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b₀ metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε∈Ioc 0 a,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (T : Atlas) (J : T.ids → Mark → Eu (2*n-1) →L[ℝ] PencilStressCoordinates n),
      (∀ i, ContDiffOn ℝ ∞ (J i) (T.U i)) ∧
      (∀ (i : T.ids) (y : Mark) (hy : y∈T.K i),
        let B := nativeAtlasMeasuredTable «D» raw z m ρ θ d ds b₀ δ C code ε T i y hy
        (J i y).range=B.ker ∧ Function.Injective (J i y) ∧ Function.Surjective B) ∧
      ∀ (i : T.ids) (y : Mark) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)),
        nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b₀ δ C code ε T i y hy primal := by
  obtain ⟨r,κ,hr₀,hκ,hterm⟩ := native_every_finite_terminal_atlas «D» raw z m ρ sf θ sw d ds
    b₀ metric δ C code hn hr v K O η hsite hw
  have hex := nativeExact_of_basic_window «D» raw z m ρ sf θ d ds b₀ metric δ C code hw
  obtain ⟨a,ha,hframe⟩ := native_window_finite_measured_held_atlas «D» raw z b₀ m ρ sf θ d ds δ C code
    metric lo hi hr hsite.layout.donor_smooth hex
  refine ⟨min r a,κ,lt_min hr₀ ha,hκ,?_⟩
  intro ε hε
  have hεr : ε∈Ioc 0 r := ⟨hε.1,hε.2.trans (min_le_left r a)⟩
  have hεa : ε∈Ioc 0 a := ⟨hε.1,hε.2.trans (min_le_right r a)⟩
  obtain ⟨T,J,hJs,hJ⟩ := hframe ε hεa
  exact ⟨(hterm ε hεr).1,T,J,hJs,
    native_finite_frame_on_core «D» raw z m ρ θ d ds b₀ δ C code ε T J hJ,(hterm ε hεr).2 T⟩

/-- The old positive metric floor is also a floor on the chart
covectors actually passed to the registered primitive column formula.
Each summand is evaluated on the same stress coefficient vector. -/
theorem native_finite_terminal_score_floor (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (ε κ : ℝ) (hf : nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b₀ metric (lo := lo) (hi := hi) δ C code ε κ)
    (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)) :
    letI : RiemannianBundle Ncore := ⟨(NativeStress.continuousMetric metric b₀ Nfoot continuous_fst).toRiemannianMetric⟩
    let c := T.center i
    let p := T.decode i y
    let b := materialChartBasis b₀ (T.K_point i y hy).1
    let db := terminalCovectorBasis primal
    let F := nativePhysicalStressCoordinates Nfoot b₀ continuous_fst (ε,p) b
    let β := nativeChartTerminalLabel «D» raw z b₀ (c : M) db y.1
    let mask := nativeChartTerminalMask «D» (c : M) sf ds y.1
    let B := nativeAtlasMeasuredTable «D» raw z m ρ θ d ds b₀ δ C code ε T i y hy
    ∀ (L : Finset (OldLine n)), L.card=(31*n+9)/10 → ∀ Q : Ncore (ε,p), B (F Q)=0 →
      κ*‖Q‖^2≤∑ j∈L,(mask j * measuredSquareRow db (β j) (F Q))^2 := by
  letI : RiemannianBundle Ncore := ⟨(NativeStress.continuousMetric metric b₀ Nfoot continuous_fst).toRiemannianMetric⟩
  intro c p b db F β mask B L hL Q hQ
  have hx := (T.K_point i y hy).1
  have hxy : extChartAt I (c : M) p.1=y.1 := (T.K_point i y hy).2.1
  have hβ := nativeChartTerminalLabel_eq_transport «D» raw z b₀ (c : M) hr db p.1 hx
  have hmask := nativeChartTerminalMask_at_point «D» (c : M) sf ds p.1 hx
  rw [hxy] at hβ hmask
  have he (j : OldLine n) : mask j * measuredSquareRow db (β j) (F Q) =
      installedOptionalMask «D» sf ds j p.1 *
        measuredSquareRow (physicalCovectorBasis b) (nativeTerminalCharacter «D» raw z p.1 j) (F Q) := by
    rw [show mask j=installedOptionalMask «D» sf ds j p.1 from congrFun hmask j]
    congr 1
    change pencilStressReading db (F Q) (β j) (β j)=_
    rw [show β j=pencilBasisCoordinates (physicalCovectorBasis b) db (nativeTerminalCharacter «D» raw z p.1 j)
          from congrFun hβ j]
    exact pencilStressReading_basis_change (physicalCovectorBasis b) db (F Q)
      (nativeTerminalCharacter «D» raw z p.1 j) (nativeTerminalCharacter «D» raw z p.1 j)
  calc
    κ*‖Q‖^2 ≤ ∑ j∈L,(installedOptionalMask «D» sf ds j p.1 *
        measuredSquareRow (physicalCovectorBasis b) (nativeTerminalCharacter «D» raw z p.1 j) (F Q))^2 :=
      hf p b L hL Q hQ
    _ = ∑ j∈L,(mask j * measuredSquareRow db (β j) (F Q))^2 :=
      Finset.sum_congr rfl fun j _ => congrArg (fun a : ℝ => a^2) (he j).symm

/-- The original dimension and coverage required by a finite material
election are paid directly by the same atlas that carries the rows. -/
theorem native_finite_terminal_original_cover (T : Atlas) (hd : finrank ℝ E=n) :
    finrank ℝ Mark=n+1+n/20 ∧
      (∀ i : T.ids, IsCompact (T.K i) ∧ IsOpen (T.smoothDomain i) ∧ T.K i⊆T.smoothDomain i) ∧
      ∀ p : Paid, ∃ (i : T.ids) (y : Mark), y∈T.K i ∧ T.decode i y=p ∧
        ((fun j => (y.2.1 j : Real.Angle))=p.2.1) ∧ y.2.2=p.2.2.val := by
  refine ⟨native_material_mark_dimension hd,fun i => ⟨T.compactK i,T.smoothDomain_open i,T.K_subset_smoothDomain i⟩,?_⟩
  intro p
  obtain ⟨i,y,hy,rfl⟩ := T.cover p
  have hread := T.decode_values i y hy
  exact ⟨i,y,hy,rfl,hread.2.1.symm,hread.2.2.symm⟩

/-- Any representative of a physical mark can be used for the
original optional mask, also on the overlap of two chosen cores. -/
theorem native_core_mask_overlap (T : Atlas) (i j : T.ids) (u v : Mark)
    (hu : u∈T.K i) (hv : v∈T.K j) (hp : T.decode i u=T.decode j v) :
    nativeChartTerminalMask «D» (T.center i : M) sf ds u.1=
      nativeChartTerminalMask «D» (T.center j : M) sf ds v.1 := by
  have hi := nativeChartTerminalMask_at_point «D» (T.center i : M) sf ds (T.decode i u).1 (T.K_point i u hu).1
  have hj := nativeChartTerminalMask_at_point «D» (T.center j : M) sf ds (T.decode j v).1 (T.K_point j v hv).1
  rw [(T.K_point i u hu).2.1,hp] at hi
  rw [(T.K_point j v hv).2.1] at hj
  exact hi.trans hj.symm

end Actual

end CriticalEmbedding.SignedPencils.P03
