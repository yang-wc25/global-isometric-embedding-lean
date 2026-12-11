import CriticalEmbedding.SignedPencils.P03.NativeTerminalCharacterRows
import CriticalEmbedding.SignedPencils.P03.MeasuredPencilCoordinateChange

/-!
# The actual moving terminal derivatives on a native material chart

The Euclidean covector is recovered by reading the derivative of the
installed integer character in the material tangent basis. The chart
mask uses the same switches as the original held-square floor. Both
functions are smooth in the material coordinates, including at a loss
of one basic covector, and pull back to marks with second readings.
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
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

open SignedPencilScratch

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Actual

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance nmtrTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance nmtrTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance nmtrTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance nmtrDualNorm (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
private local instance nmtrDualSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
private local instance nmtrDualFinDim (x : M) : FiniteDimensional ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (FiniteDimensional ℝ (StrongDual ℝ E))

private local instance nmtrAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance nmtrPlane (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance nmtrFlag (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)

variable (b : Basis (Fin n) ℝ E) (c : M)

/-- Derivative coordinates of the original optional scalar in the
actual material chart. This definition needs no choice of a frame for
the terminal subspace. -/
def nativeChartTerminalCoordinates (y : E) (j : OldLine n) : Fin n → ℝ :=
  fun i => fderiv ℝ (installedOptionalScalar D raw z j ∘ (extChartAt I c).symm) y (b i)

/-- The components of the material covector are precisely the chart
derivative used to reconstruct the registered covector. -/
theorem nativeChartTerminalCoordinates_at_point (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (hx : x∈(extChartAt I c).source) (j : OldLine n) :
    nativeChartTerminalCoordinates D raw z b c (extChartAt I c x) j =
      (physicalCovectorBasis (materialChartBasis b hx)).equivFun (nativeTerminalCharacter D raw z x j) := by
  erw [physicalCovectorBasis_read]
  funext i
  exact (materialChartBasis_first b hx (installedOptionalScalar D raw z j)
    (installedOptionalScalar_smooth D raw z hr j) i).symm

/-- Smooth on the whole chart target, including the locus where the
rank of the basic differential drops. -/
theorem nativeChartTerminalCoordinates_smooth (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (j : OldLine n) :
    ContDiffOn ℝ ∞ (fun y => nativeChartTerminalCoordinates D raw z b c y j) (extChartAt I c).target := by
  let e := extChartAt I c
  let f := installedOptionalScalar D raw z j
  have hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f := installedOptionalScalar_smooth D raw z hr j
  have hc : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (f ∘ e.symm) y) e.target :=
    hc.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) c) (by simp)
  apply contDiffOn_pi.mpr
  intro i
  exact hd.clm_apply contDiffOn_const

/-- The real array read by the fixed integer character matrix. -/
def nativeChartBasicJets (y : E) (k : Fin (n/20)) : ℝ × (Fin n → ℝ) :=
  let f := raw (nativeBasicLabels D k)
  (f ((extChartAt I c).symm y),fun i => fderiv ℝ (f ∘ (extChartAt I c).symm) y (b i))

theorem nativeChartBasicJets_at_point (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (hx : x∈(extChartAt I c).source) :
    nativeChartBasicJets D raw b c (extChartAt I c x)=fun i =>
      (raw (nativeBasicLabels D i) x,physicalCovectorCoordinates (materialChartBasis b hx)
        (mvfderiv I (raw (nativeBasicLabels D i)) x)) := by
  funext i
  apply Prod.ext
  · change raw _ ((extChartAt I c).symm (extChartAt I c x))=_
    rw [(extChartAt I c).left_inv hx]
  · funext k
    exact (materialChartBasis_first b hx _ (hr _) k).symm

theorem nativeChartBasicJets_smooth (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) :
    ContDiffOn ℝ ∞ (nativeChartBasicJets D raw b c) (extChartAt I c).target := by
  apply contDiffOn_pi.mpr
  intro i
  let e := extChartAt I c
  let f := raw (nativeBasicLabels D i)
  have h : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    ((hr (nativeBasicLabels D i)).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (f ∘ e.symm) y) e.target :=
    h.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) c) (by simp)
  exact h.prodMk (contDiffOn_pi.mpr fun k => hd.clm_apply contDiffOn_const)

/-- Read the installed mask at the very same material point as the
derivative. This keeps labels whose mask vanishes in the index set. -/
def nativeChartTerminalMask (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (y : E) (j : OldLine n) : ℝ :=
  installedOptionalMask D sf ds j ((extChartAt I c).symm y)

theorem nativeChartTerminalMask_at_point (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (x : M) (hx : x∈(extChartAt I c).source) :
    nativeChartTerminalMask D c sf ds (extChartAt I c x)=fun j => installedOptionalMask D sf ds j x := by
  funext j
  unfold nativeChartTerminalMask
  rw [(extChartAt I c).left_inv hx]

theorem nativeChartTerminalMask_smooth (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf i))
    (hs : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds i)) (j : OldLine n) :
    ContDiffOn ℝ ∞ (fun y => nativeChartTerminalMask D c sf ds y j) (extChartAt I c).target :=
  ((installedOptionalMask_smooth D sf ds hf hs j).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Reconstruct the covector in any specified registered basis. -/
def nativeChartTerminalLabel (db : Basis (Fin n) ℝ X) (y : E) (j : OldLine n) : X :=
  db.equivFun.symm (nativeChartTerminalCoordinates D raw z b c y j)

@[simp] theorem nativeChartTerminalLabel_coordinates (db : Basis (Fin n) ℝ X) (y : E) (j : OldLine n) :
    db.equivFun (nativeChartTerminalLabel D raw z b c db y j)=nativeChartTerminalCoordinates D raw z b c y j :=
  db.equivFun.apply_symm_apply _

theorem nativeChartTerminalLabel_smooth (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (db : Basis (Fin n) ℝ X) (j : OldLine n) :
    ContDiffOn ℝ ∞ (fun y => nativeChartTerminalLabel D raw z b c db y j) (extChartAt I c).target :=
  db.equivFun.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (nativeChartTerminalCoordinates_smooth D raw z b c hr j)

/-- This identifies, as an entire labelled family, the smooth chart
covectors with the transport used by the installed group theorem. -/
theorem nativeChartTerminalLabel_eq_transport (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (db : Basis (Fin n) ℝ X) (x : M) (hx : x∈(extChartAt I c).source) :
    nativeChartTerminalLabel D raw z b c db (extChartAt I c x)=
      fun j => pencilBasisCoordinates (physicalCovectorBasis (materialChartBasis b hx)) db
        (nativeTerminalCharacter D raw z x j) := by
  funext j
  apply db.equivFun.injective
  erw [nativeChartTerminalLabel_coordinates,pencilBasisCoordinates_read,
    nativeChartTerminalCoordinates_at_point D raw z b c hr x hx j]

/-- Evaluation in the registered basis reproduces every original integer
score, for all stress coefficients and all labels. -/
theorem nativeChartTerminalLabel_square (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (db : Basis (Fin n) ℝ X) (x : M) (hx : x∈(extChartAt I c).source) (j : OldLine n)
    (v : PencilStressCoordinates n) :
    measuredSquareRow db (nativeChartTerminalLabel D raw z b c db (extChartAt I c x) j) v=
      dotProduct (optionalCharacterRows z.oldRows id (nativeChartBasicJets D raw b c (extChartAt I c x)) j) v := by
  rw [nativeChartTerminalLabel_eq_transport D raw z b c hr db x hx,
    nativeChartBasicJets_at_point D raw b c hr x hx]
  change pencilStressReading db v _ _=_
  erw [pencilStressReading_basis_change]
  exact native_optional_register_score D raw z hr x (materialChartBasis b hx) j v

/-- Every primitive squared entry equals the score of the installed
integer row, with its original donor mask. We write out the masked entry
so the identity is available before any spray or scale is selected. -/
theorem nativeChartTerminalLabel_masked_entry (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (db : Basis (Fin n) ℝ X) (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (x : M) (hx : x∈(extChartAt I c).source)
    (j : OldLine n) (h : Fin ((n+1).choose 2)) :
    nativeChartTerminalMask D c sf ds (extChartAt I c x) j *
      measuredSquareRow db (nativeChartTerminalLabel D raw z b c db (extChartAt I c x) j)
        (Pi.single h 1) =
      installedOptionalMask D sf ds j x *
        optionalCharacterRows z.oldRows id (nativeChartBasicJets D raw b c (extChartAt I c x)) j h := by
  rw [nativeChartTerminalMask_at_point D c sf ds x hx,
    nativeChartTerminalLabel_square D raw z b c hr db x hx]
  simp [dotProduct,Pi.single_apply]

section MovingCoordinates

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Reading a covector on a list of primal vectors is linear in the
entire list. The coefficient space is fixed even when the list moves. -/
def nativePrimalFrameEvaluation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) :
    (Fin n → V) →L[ℝ] (StrongDual ℝ V →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (v i)
    map_add' := by
      intro v w
      ext u i
      exact u.map_add (v i) (w i)
    map_smul' := by
      intro a v
      ext u i
      exact u.map_smul a (v i) }

/-- The actual registered reading map is smooth as soon as the primal
vectors are smooth. Its inverse exists because the vectors are a basis. -/
theorem nativeRegisteredRead_smooth (primal : S → Basis (Fin n) ℝ (Eu n)) (U : Set S)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun s => primal s i) U) :
    ContDiffOn ℝ ∞ (fun s => (terminalCovectorBasis (primal s)).equivFun.toContinuousLinearEquiv.toContinuousLinearMap) U := by
  have he : ContDiff ℝ ∞ (nativePrimalFrameEvaluation (V := Eu n) n) := by
    apply ContinuousLinearMap.contDiff
  have hp : ContDiffOn ℝ ∞ (fun s i => primal s i) U := contDiffOn_pi.mpr hs
  have h := he.comp_contDiffOn hp
  apply h.congr
  intro y _
  ext u i
  exact terminalCovectorBasis_apply (primal y) u i

/-- Actual inversion of the moving registered reader reconstructs the
physical covector without asking for a smooth family of inverse frames. -/
theorem nativeRegisteredRead_inverse_smooth (primal : S → Basis (Fin n) ℝ (Eu n)) (U : Set S)
    (hU : IsOpen U) (hs : ∀ i, ContDiffOn ℝ ∞ (fun s => primal s i) U) :
    ContDiffOn ℝ ∞ (fun s => (terminalCovectorBasis (primal s)).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap) U := by
  let T (y : S) := (terminalCovectorBasis (primal y)).equivFun.toContinuousLinearEquiv
  have hT := nativeRegisteredRead_smooth primal U hs
  have hinv : ContDiffOn ℝ ∞ (fun y => (T y).toContinuousLinearMap.inverse) U := by
    intro y hy
    have h : (T y).toContinuousLinearMap.IsInvertible := ⟨T y,rfl⟩
    exact (h.contDiffAt_map_inverse.comp y ((hT y hy).contDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  apply hinv.congr
  intro y _
  rw [ContinuousLinearMap.inverse_equiv] <;> rfl

/-- Physical Euclidean labels on the joint chart of a slow material
coordinate and its measured second readings. The target primal basis is
allowed to vary on that joint chart. -/
def nativeMovingTerminalLabel (foot : S → E) (primal : S → Basis (Fin n) ℝ (Eu n))
    (s : S) (j : OldLine n) : StrongDual ℝ (Eu n) :=
  nativeChartTerminalLabel D raw z b c (terminalCovectorBasis (primal s)) (foot s) j

theorem nativeMovingTerminalLabel_smooth (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (foot : S → E) (primal : S → Basis (Fin n) ℝ (Eu n)) (U : Set S) (hU : IsOpen U)
    (ht : ContDiffOn ℝ ∞ foot U) (hc : MapsTo foot U (extChartAt I c).target)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun s => primal s i) U) (j : OldLine n) :
    ContDiffOn ℝ ∞ (fun s => nativeMovingTerminalLabel D raw z b c foot primal s j) U :=
  (nativeRegisteredRead_inverse_smooth primal U hU hs).clm_apply
    ((nativeChartTerminalCoordinates_smooth D raw z b c hr j).comp ht hc)

/-- Identity with the actual cotangent derivative for every joint mark.
The point used for the derivative is recovered from the same slow
coordinate used by the mask. -/
theorem nativeMovingTerminalLabel_at_mark (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (foot : S → E) (primal : S → Basis (Fin n) ℝ (Eu n)) (s : S)
    (hs : foot s∈(extChartAt I c).target) :
    let x := (extChartAt I c).symm (foot s)
    let hx := (extChartAt I c).map_target hs
    nativeMovingTerminalLabel D raw z b c foot primal s = fun j =>
      pencilBasisCoordinates (physicalCovectorBasis (materialChartBasis b hx))
        (terminalCovectorBasis (primal s)) (nativeTerminalCharacter D raw z x j) := by
  intro x hx
  have he : extChartAt I c x=foot s := (extChartAt I c).right_inv hs
  have h := nativeChartTerminalLabel_eq_transport D raw z b c hr (terminalCovectorBasis (primal s)) x hx
  rw [he] at h
  exact h

/-- Numerically the registered primitive readings do not change when
the primal basis depends on the second reading. The integer score on the
right only uses the true first jet at the material foot. -/
theorem nativeMovingTerminalLabel_masked_entry (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (foot : S → E) (primal : S → Basis (Fin n) ℝ (Eu n)) (s : S)
    (hs : foot s∈(extChartAt I c).target) (j : OldLine n) (h : Fin ((n+1).choose 2)) :
    nativeChartTerminalMask D c sf ds (foot s) j *
      measuredSquareRow (terminalCovectorBasis (primal s))
        (nativeMovingTerminalLabel D raw z b c foot primal s j) (Pi.single h 1) =
      nativeChartTerminalMask D c sf ds (foot s) j *
        optionalCharacterRows z.oldRows id (nativeChartBasicJets D raw b c (foot s)) j h := by
  let e := extChartAt I c
  let x := e.symm (foot s)
  have hx : x∈e.source := e.map_target hs
  have hfoot : e x=foot s := e.right_inv hs
  have he := nativeChartTerminalLabel_masked_entry D raw z b c hr (terminalCovectorBasis (primal s)) sf ds
    x hx j h
  change nativeChartTerminalMask D c sf ds (e x) j *
      measuredSquareRow (terminalCovectorBasis (primal s))
        (nativeChartTerminalLabel D raw z b c (terminalCovectorBasis (primal s)) (e x) j)
        (Pi.single h 1) = installedOptionalMask D sf ds j x *
        optionalCharacterRows z.oldRows id (nativeChartBasicJets D raw b c (e x)) j h at he
  rw [hfoot] at he
  exact he

/-- Smoothness of the original optional masks after adding all moving
mark coordinates. The selector regularity comes from the actual installed
flag and site data. -/
theorem nativeMovingTerminalMask_smooth_installed
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n (D.beforePulse+1) → Set M)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (η : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos D.name raw v ρ sf θ sw K O d ds η)
    (foot : S → E) (U : Set S) (ht : ContDiffOn ℝ ∞ foot U)
    (hc : MapsTo foot U (extChartAt I c).target) (j : OldLine n) :
    ContDiffOn ℝ ∞ (fun y => nativeChartTerminalMask D c sf ds (foot y) j) U :=
  (nativeChartTerminalMask_smooth D c sf ds sites.layout.flag_selector_smooth sites.layout.selector_smooth j).comp ht hc

end MovingCoordinates

section NativeMark

local notation "MarkChart" => (E × ((Fin (n/20) → ℝ) × ℝ))
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The open material chart used for the native angle lift and pulse,
with all second readings remaining free. -/
def nativeTerminalMarkDomain (c : M) : Set (MarkChart × V) :=
  {s | s.1.1∈(extChartAt I c).target}

theorem nativeTerminalMarkDomain_open (c : M) : IsOpen (nativeTerminalMarkDomain (I := I) (n := n) (V := V) c) :=
  (isOpen_extChartAt_target (I := I) c).preimage (continuous_fst.comp continuous_fst)

/-- For any smooth registered primal basis on the joint mark domain,
the true read operator, all labelled derivatives and all installed masks
satisfy the three smoothness requirements on the same open set. -/
theorem native_terminal_mark_data_smooth (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n (D.beforePulse+1) → Set M)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (η : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos D.name raw v ρ sf θ sw K O d ds η)
    (primal : MarkChart × V → Basis (Fin n) ℝ (Eu n))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun s => primal s i) (nativeTerminalMarkDomain (I := I) (n := n) (V := V) c)) :
    let U := nativeTerminalMarkDomain (I := I) (n := n) (V := V) c
    let foot := (fun s : MarkChart × V => s.1.1)
    ContDiffOn ℝ ∞ (fun s => (terminalCovectorBasis (primal s)).equivFun.toContinuousLinearEquiv.toContinuousLinearMap) U ∧
    (∀ i, ContDiffOn ℝ ∞ (fun s => nativeMovingTerminalLabel D raw z b c foot primal s i) U) ∧
    ∀ i, ContDiffOn ℝ ∞ (fun s => nativeChartTerminalMask D c sf ds (foot s) i) U := by
  intro U foot
  have ht : ContDiffOn ℝ ∞ foot U := (contDiff_fst.comp contDiff_fst).contDiffOn
  have hc : MapsTo foot U (extChartAt I c).target := fun _ h => h
  exact ⟨nativeRegisteredRead_smooth primal U hs,
    nativeMovingTerminalLabel_smooth D raw z b c hr foot primal U (nativeTerminalMarkDomain_open (I := I) (n := n) (V := V) c) ht hc hs,
    nativeMovingTerminalMask_smooth_installed D raw c v ρ sf θ sw K O d ds η sites foot U ht hc⟩

/-- With a chart-fixed primal frame, scale, lifted angle, pulse and all
second readings leave these rows equal to their reference readings.
Their values at the reference mark are the physical covector pullback
and the original donor mask. -/
theorem native_fixed_terminal_reference (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (primal : Basis (Fin n) ℝ (Eu n)) (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (x : M)
    (hx : x∈(extChartAt I c).source) (angle : Fin (n/20) → ℝ) (pulse : ℝ) (second : V) :
    let mark : MarkChart := (extChartAt I c x,angle,pulse)
    let foot := (fun s : MarkChart × V => s.1.1)
    let P := fun _ : MarkChart × V => primal
    nativeMovingTerminalLabel D raw z b c foot P (mark,second)=
      (fun i => pencilBasisCoordinates (physicalCovectorBasis (materialChartBasis b hx))
        (terminalCovectorBasis primal) (nativeTerminalCharacter D raw z x i)) ∧
    nativeChartTerminalMask D c sf ds (foot (mark,second))=(fun i => installedOptionalMask D sf ds i x) := by
  intro mark foot P
  exact ⟨nativeChartTerminalLabel_eq_transport D raw z b c hr (terminalCovectorBasis primal) x hx,
    nativeChartTerminalMask_at_point D c sf ds x hx⟩

end NativeMark

section Paid

variable (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {lo hi : ℝ} (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Paid" => PaidMark n M lo hi

/-- Evaluate the original five terminal assertions on the smooth
Euclidean rows actually defined on this chart. -/
theorem native_chart_registered_terminal_inputs
    (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ) (p : Paid)
    (k : D.atlas.centers) (hx : p.1∈(extChartAt I (k : M)).source)
    (db : Basis (Fin n) ℝ X)
    (ht : nativeTerminalSignedInputs D raw z m ρ sf θ d ds b δ C code ε p k hx) :
    let y := extChartAt I (k : M) p.1
    let β := nativeChartTerminalLabel D raw z b (k : M) db y
    let mask := nativeChartTerminalMask D (k : M) sf ds y
    let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p (materialChartBasis b hx) (nativeMeasuredSlotOrder D)
    let P := span ℝ (range β)
    n/20-1≤finrank ℝ P ∧ finrank ℝ P≤n/20 ∧
      (∀ L : Finset (OldLine n), L.card=n/20 → span ℝ (measuredTerminalLabel β '' (L : Set _))=⊤) ∧
      (31*n+9)/10+n/20≤(Finset.univ.filter fun i => mask i≠0).card+1 ∧
      ∀ L : Finset (OldLine n), L.card=(31*n+9)/10 →
        span ℝ (heldCubicSquare (measuredHeldForms db B) P (measuredTerminalLabel β) mask '' (L : Set _))=⊤ := by
  dsimp only
  rw [nativeChartTerminalLabel_eq_transport D raw z b (k : M) hr db p.1 hx,
    nativeChartTerminalMask_at_point D (k : M) sf ds p.1 hx]
  let old := physicalCovectorBasis (materialChartBasis b hx)
  let full := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p (materialChartBasis b hx) (nativeMeasuredSlotOrder D)
  let β := nativeTerminalCharacter D raw z p.1
  let mask := fun i => installedOptionalMask D sf ds i p.1
  obtain ⟨_,hl,hu,hs,hcard,her⟩ := ht
  obtain ⟨hl',hu',hs',hc',_⟩ := measured_signed_label_inputs_change_basis old db full β mask
    (n/20) ((31*n+9)/10) (n/20) hl hu hs hcard (fun s h _ => her s h)
  exact ⟨hl',hu',hs',hc',fun s h => measured_square_span_basis_change old db full β mask s (her s h)⟩

end «Paid»

end Actual

end CriticalEmbedding.SignedPencils.P03
