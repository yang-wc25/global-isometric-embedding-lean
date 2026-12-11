import CriticalEmbedding.SignedPencils.P03.NativeFiniteTerminalAtlas
import CriticalEmbedding.Coefficients.OriginalPrimitiveColumns
import CriticalEmbedding.Coefficients.FixedSlowCompression
import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy

/-!
# The two acceleration readings on a native compact mark atlas

The first reading is the installed Fourier column in energy coordinates.
The second is its velocity in the lifted character angle. Along a tangent
vector of the whole marked torus its scalar multiplier is the rate of the
same integer row. The compact chart coordinate and the physical marked
angle agree at the cut as well as in the interiors of the angle intervals.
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

open CriticalEmbedding.Stress SignedPencilScratch

private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _

section Angular

variable {n : ℕ} {pos : 0<n} {Nmin : Fin 2 → ℕ} {E : Type*}
    (z : NativeInteger n pos Nmin)

local notation "Ang" => (Fin (n/20) → Real.Angle)
local notation "Lift" => (Fin (n/20) → ℝ)
local notation "Mark" => HeldChartMark E (n/20)

/-- Quotient angles of the actual Euclidean lift, before applying any character. -/
def nativeFiniteTorusAngles (y : Mark) : Ang := fun j => (y.2.1 j : Real.Angle)

/-- Apply the integer row elected in the native coefficient window. -/
def nativeFiniteMarkedAngle (y : Mark) (j : OldLine n) : Real.Angle :=
  markedIntegerAngle (z.oldRows j) (nativeFiniteTorusAngles y)

/-- Both columns use the acceleration weights paid by the Fourier energy. -/
def nativeFiniteAccelerationRows (y : Mark) (j : OldLine n) : Fin 2 → FourEnergy :=
  ![fourHarmonicAccelerationColumn (nativeFiniteMarkedAngle z y j),
    fourHarmonicAccelerationVelocity (nativeFiniteMarkedAngle z y j)]

theorem nativeFiniteMarkedAngle_real (y : Mark) (j : OldLine n) :
    nativeFiniteMarkedAngle z y j=(markedIntegerRate (z.oldRows j) y.2.1 : Real.Angle) := by
  simpa [nativeFiniteMarkedAngle,nativeFiniteTorusAngles,markedIntegerAngle] using
    markedIntegerAngle_line (z.oldRows j) 0 y.2.1 1

theorem nativeFiniteAccelerationRows_independent (y : Mark) (j : OldLine n) :
    LinearIndependent ℝ (nativeFiniteAccelerationRows z y j) :=
  fourHarmonicAcceleration_readings.2.2.2.1 _

/-- Two torus marks distinguish a paid set of rows even when their
representatives belong to different compact coordinate pieces. -/
theorem nativeFiniteAccelerationRows_two_angles {E' : Type*}
    (y : Mark) (v : HeldChartMark E' (n/20))
    (hne : nativeFiniteTorusAngles y ≠ nativeFiniteTorusAngles v) :
    ∃ L : Finset (OldLine n), L.card=7*n/5 ∧ ∀ j∈L,
      nativeFiniteMarkedAngle z y j ≠ nativeFiniteMarkedAngle z v j ∧
      LinearIndependent ℝ ![nativeFiniteAccelerationRows z y j 0,nativeFiniteAccelerationRows z v j 0] := by
  exact distinguishing_four_columns z.oldRows z.primeTests (fun _ => accelerationEnergyCoordinates)
    (nativeFiniteTorusAngles y) (nativeFiniteTorusAngles v) hne

/-- For a lifted path it is the full integer rate, including its sign,
which multiplies the second column. This includes the vanishing-rate case. -/
theorem nativeFiniteAccelerationRows_deriv (y : Mark) (j : OldLine n) («ω» : Lift) :
    HasDerivAt (fun t : ℝ => fourHarmonicAccelerationColumn
      (markedIntegerAngle (z.oldRows j) (fun k =>
        nativeFiniteTorusAngles y k + ((t * «ω» k : ℝ) : Real.Angle))))
      (markedIntegerRate (z.oldRows j) «ω» • nativeFiniteAccelerationRows z y j 1) 0 :=
  character_fourHarmonic_hasDerivAt accelerationEnergyCoordinates (z.oldRows j)
    (nativeFiniteTorusAngles y) «ω»

/-- Every nonzero torus direction has the promised many actual moving
readings. Independence ensures that a nonzero rate really moves its column. -/
theorem nativeFiniteAccelerationRows_varying (y : Mark) («ω» : Lift) (hω : «ω»≠0) :
    ∃ L : Finset (OldLine n), L.card=(31*n+9)/10 ∧ ∀ j∈L,
      markedIntegerRate (z.oldRows j) «ω» • nativeFiniteAccelerationRows z y j 1 ≠ 0 ∧
      HasDerivAt (fun t : ℝ => fourHarmonicAccelerationColumn (markedIntegerAngle (z.oldRows j)
        (fun k => nativeFiniteTorusAngles y k + ((t * «ω» k : ℝ) : Real.Angle))))
        (markedIntegerRate (z.oldRows j) «ω» • nativeFiniteAccelerationRows z y j 1) 0 := by
  obtain ⟨L,hL,hcard⟩ := Finset.exists_subset_card_eq (varying_torus_count z.oldRows z.primeTests «ω» hω)
  refine ⟨L,hcard,?_⟩
  intro j hj
  have hr : markedIntegerRate (z.oldRows j) «ω» ≠ 0 := (Finset.mem_filter.mp (hL hj)).2
  exact ⟨smul_ne_zero hr ((nativeFiniteAccelerationRows_independent z y j).ne_zero 1),
    nativeFiniteAccelerationRows_deriv z y j «ω»⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nativeFiniteMarkedAngle_continuous (j : OldLine n) :
    Continuous (fun y : Mark => nativeFiniteMarkedAngle z y j) := by
  have hs : ContDiff ℝ ∞ (fun v : Lift => markedIntegerRate (z.oldRows j) v) :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_apply ℝ _ k)
  simp_rw [nativeFiniteMarkedAngle_real]
  exact Real.Angle.continuous_coe.comp (hs.continuous.comp (continuous_fst.comp continuous_snd))

/-- Smoothness of the second reading on the real lift. It uses the
same doubled frequency as the installed first reading. -/
private theorem native_velocity_real_smooth :
    ContDiff ℝ ∞ (fun t : ℝ => fourHarmonicAccelerationVelocity (t : Real.Angle)) := by
  let v := fun t : ℝ => ![-Real.sin t,Real.cos t,-(2*Real.sin (2*t)),2*Real.cos (2*t)]
  have hv : ContDiff ℝ ∞ v := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [v] <;> fun_prop
  have ht (s : ℝ) : (2 : ℕ) • (s : Real.Angle)=((2*s : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_nsmul,two_nsmul,two_mul]
  have hraw : ContDiff ℝ ∞ (fun t : ℝ => fourHarmonicVelocity (t : Real.Angle)) := by
    have heq : (fun t : ℝ => fourHarmonicVelocity (t : Real.Angle)) =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm ∘ v := by
      funext t; ext i; fin_cases i <;> simp [fourHarmonicVelocity, ht, Real.Angle.cos_coe, Real.Angle.sin_coe, v]
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp hv
  exact accelerationEnergyCoordinates.toContinuousLinearEquiv.contDiff.comp hraw

theorem nativeFiniteAccelerationRows_smooth (j : OldLine n) (k : Fin 2) :
    ContDiff ℝ ∞ (fun y : Mark => nativeFiniteAccelerationRows z y j k) := by
  have hs : ContDiff ℝ ∞ (fun v : Lift => markedIntegerRate (z.oldRows j) v) :=
    ContDiff.sum fun a _ => contDiff_const.mul (contDiff_apply ℝ _ a)
  have hproj : ContDiff ℝ ∞ (fun y : Mark => y.2.1) := contDiff_fst.comp contDiff_snd
  fin_cases k
  · exact (integerEnergyValue_lift_smooth z.oldRows j).comp hproj
  · change ContDiff ℝ ∞ (fun y : Mark => fourHarmonicAccelerationVelocity (nativeFiniteMarkedAngle z y j))
    simp_rw [nativeFiniteMarkedAngle_real]
    exact native_velocity_real_smooth.comp (hs.comp hproj)

/-- Smoothly varying actual coefficient columns can be evaluated on both
angular readings in the same measured chart and in additional variables. -/
theorem nativeFiniteAccelerationRows_apply_smooth {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Mark × V)) (C : Mark × V → OldLine n → FourEnergy →L[ℝ] F)
    (hC : ∀ j, ContDiffOn ℝ ∞ (fun a => C a j) U) (j : OldLine n) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun a => C a j (nativeFiniteAccelerationRows z a.1 j k)) U :=
  (hC j).clm_apply (((nativeFiniteAccelerationRows_smooth z j k).comp contDiff_fst).contDiffOn)

end Angular

section NativeChart

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

variable («D» : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    {lo hi : ℝ}

local notation "Mark" => HeldChartMark E (n/20)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
local notation "Paid" => PaidMark n M lo hi
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

/-- These are the exact four angular fields of a registered chart.
The source could already carry a held frame or a terminal coefficient atlas. -/
theorem native_finite_acceleration_chart (T : Atlas) (i : T.ids) :
    (∀ y∈T.K i, ∀ j, nativeFiniteAccelerationRows z y j 0=
      fourHarmonicAccelerationColumn (nativeFiniteMarkedAngle z y j)) ∧
    (∀ j k, ContinuousOn (fun y => nativeFiniteAccelerationRows z y j k) (T.K i)) ∧
    (∀ y∈T.K i, ∀ j, LinearIndependent ℝ (nativeFiniteAccelerationRows z y j)) ∧
    (∀ j, ContinuousOn (fun y => nativeFiniteMarkedAngle z y j) (T.K i)) ∧
    ∀ y∈T.K i, ∀ j, nativeFiniteMarkedAngle z y j=
      markedIntegerAngle (z.oldRows j) (T.decode i y).2.1 := by
  refine ⟨fun _ _ _ => rfl, fun j k => (nativeFiniteAccelerationRows_smooth z j k).continuous.continuousOn,
    fun y _ j => nativeFiniteAccelerationRows_independent z y j,
    fun j => (nativeFiniteMarkedAngle_continuous z j).continuousOn,?_⟩
  intro y hy j
  exact congrArg (markedIntegerAngle (z.oldRows j)) (T.decode_values i y hy).2.1.symm

/-- The first row in the measured chart equals D's actual Fourier
column for every coefficient family in its original finite energy space. -/
theorem native_finite_terminalFourierVector {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (j : OldLine n) :
    C j (nativeFiniteAccelerationRows z y j 0)=
      NativeStress.terminalFourierVector z C (T.decode i y).2.1 j := by
  change C j (fourHarmonicAccelerationColumn (nativeFiniteMarkedAngle z y j))=_
  rw [(native_finite_acceleration_chart «D» z T i).2.2.2.2 y hy j] <;> rfl

/-- Equality of both readings on overlaps follows from the paid torus
mark, including pairs of representatives at opposite angle endpoints. -/
theorem native_finite_acceleration_overlap (T : Atlas) (i i' : T.ids)
    (y v : Mark) (hy : y∈T.K i) (hv : v∈T.K i') (hp : T.decode i y=T.decode i' v) :
    ∀ j, nativeFiniteMarkedAngle z y j=nativeFiniteMarkedAngle z v j ∧
      nativeFiniteAccelerationRows z y j=nativeFiniteAccelerationRows z v j := by
  intro j
  have he : nativeFiniteMarkedAngle z y j=nativeFiniteMarkedAngle z v j := by
    rw [(native_finite_acceleration_chart «D» z T i).2.2.2.2 y hy j,
      (native_finite_acceleration_chart «D» z T i').2.2.2.2 v hv j,hp]
  exact ⟨he,by unfold nativeFiniteAccelerationRows; rw [he]⟩

/-- For a material mark the phase in a core is the installed optional
scalar divided by its actual phase scale. -/
theorem native_finite_acceleration_material_angle (raw : «D».Inputs → M → ℝ)
    (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) (s : ℝ)
    (hp : (T.decode i y).2.1=physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s (T.decode i y).1)
    (j : OldLine n) :
    nativeFiniteMarkedAngle z y j=((installedOptionalScalar «D» raw z j (T.decode i y).1 / s : ℝ) : Real.Angle) := by
  rw [(native_finite_acceleration_chart «D» z T i).2.2.2.2 y hy j,hp]
  exact oldAngle_on_material (fundedTorusAxis n) z raw j s _

/-- Every material mark, at the original pulse and phase scale,
has a representative carrying all its actual scalar phases at once. -/
theorem native_finite_acceleration_material_cover (raw : «D».Inputs → M → ℝ) (T : Atlas)
    (x : M) (s : ℝ) (pulse : Icc lo hi) :
    ∃ (i : T.ids) (y : Mark), y∈T.K i ∧
      T.decode i y=(x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x,pulse) ∧
      ∀ j, nativeFiniteMarkedAngle z y j=((installedOptionalScalar «D» raw z j x / s : ℝ) : Real.Angle) := by
  let p : Paid := (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x,pulse)
  obtain ⟨i,y,hy,hp⟩ := T.cover p
  refine ⟨i,y,hy,hp,?_⟩
  intro j
  have phase : (T.decode i y).2.1=physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s
      (T.decode i y).1 := by rw [hp]
  have ha := native_finite_acceleration_material_angle «D» z raw T i y hy s phase j
  simpa only [hp,p] using ha

/-- Forget the torus mark when evaluating an actual coefficient field
which depends only on material position and the paid pulse. -/
def nativeFiniteSlowPoint (T : Atlas) (i : T.ids) (y : Mark) : M × ℝ :=
  ((T.decode i y).1,((T.decode i y).2.2 : ℝ))

theorem nativeFiniteSlowPoint_continuousOn (T : Atlas) (i : T.ids) :
    ContinuousOn (nativeFiniteSlowPoint «D» T i) (T.K i) := by
  have h := T.decode_continuousOn i
  exact h.fst.prodMk (continuous_subtype_val.comp_continuousOn h.snd.snd)

theorem nativeFiniteSlowPoint_on_core (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i) :
    nativeFiniteSlowPoint «D» T i y=((extChartAt I (T.center i : M)).symm y.1,y.2.2) :=
  Prod.ext (T.decode_values i y hy).1 (T.decode_values i y hy).2.2

/-- Projecting the same finite compact atlas to slow inputs covers
precisely the paid material-pulse slab, including both pulse endpoints. -/
theorem nativeFiniteSlowPoint_cover (T : Atlas) :
    (⋃ i : T.ids, nativeFiniteSlowPoint «D» T i '' T.K i) =
      (univ : Set M) ×ˢ Icc lo hi := by
  ext w
  constructor
  · intro hw
    rcases mem_iUnion.mp hw with ⟨i,y,hy,rfl⟩
    exact ⟨mem_univ _,(T.decode i y).2.2.property⟩
  · intro hw
    let p : Paid := (w.1,0,⟨w.2,hw.2⟩)
    obtain ⟨i,y,hy,hp⟩ := T.cover p
    apply mem_iUnion.mpr
    refine ⟨i,y,hy,?_⟩
    change ((T.decode i y).1,((T.decode i y).2.2 : ℝ))=w
    rw [hp] <;> rfl

/-- All original masks and diagonal contractions can be tested on an
arbitrary genuine stress. Each diagonal uses the dual of the original
material chart basis, even when the registered reading basis differs. -/
theorem native_finite_original_square_read (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (b : Basis (Fin n) ℝ E) (hr : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw l))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (db : Basis (Fin n) ℝ X) (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i)
    (j : OldLine n) (q : PencilStressCoordinates n) :
    let c := T.center i
    let p := T.decode i y
    let hx := (T.K_point i y hy).1
    let β := nativeChartTerminalLabel «D» raw z b (c : M) db y.1
    let mask := nativeChartTerminalMask «D» (c : M) sf ds y.1
    mask j * measuredSquareRow db (β j) q=
      installedOptionalMask «D» sf ds j p.1 * NativeStress.originalSquare (I := I) p.1
        (NativeStress.terminalCovector «D» raw z p.1 j) ((NativeStress.originalStressCoordinates b hx).symm q) := by
  intro c p hx β mask
  have hxy : extChartAt I (c : M) p.1=y.1 := (T.K_point i y hy).2.1
  have hm := nativeChartTerminalMask_at_point «D» (c : M) sf ds p.1 hx
  rw [hxy] at hm
  have hc := nativeChartTerminalCoordinates_at_point «D» raw z b (c : M) hr p.1 hx j
  erw [physicalCovectorBasis_read (X := E)] at hc
  rw [hxy] at hc
  let η := NativeStress.terminalCovector «D» raw z p.1 j
  have hd : db.equivFun (β j)=(NativeStress.materialCoframe b hx).equivFun η := by
    rw [show db.equivFun (β j)=nativeChartTerminalCoordinates «D» raw z b (c : M) y.1 j from
      nativeChartTerminalLabel_coordinates «D» raw z b (c : M) db y.1 j,hc]
    funext k
    exact (NativeStress.materialCoframe_repr b hx η k).symm
  change nativeChartTerminalMask «D» (c : M) sf ds y.1 j * measuredSquareRow db (β j) q=_
  rw [hm,NativeStress.originalStressCoordinates_square,materialSquareRow_apply,
    measuredSquareRow_apply,pencilStressReading_apply,hd]

/-- The finite chart expression gives the complete original linear
Fourier residual. Every term uses the actual installed mask, its
original stress diagonal, and the first of the same two angular rows. -/
theorem native_finite_original_fourier_residual (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (b : Basis (Fin n) ℝ E) (hr : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw l))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (db : Basis (Fin n) ℝ X) (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (q : PencilStressCoordinates n) :
    let c := T.center i
    let p := T.decode i y
    let hx := (T.K_point i y hy).1
    let β := nativeChartTerminalLabel «D» raw z b (c : M) db y.1
    let mask := nativeChartTerminalMask «D» (c : M) sf ds y.1
    (∑ j, (mask j * measuredSquareRow db (β j) q) • C j (nativeFiniteAccelerationRows z y j 0))=
      NativeStress.originalFourierResidual «D» raw z sf ds p.1 C p.2.1
        ((NativeStress.originalStressCoordinates b hx).symm q) := by
  intro c p hx β mask
  rw [NativeStress.originalFourierResidual_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hs := native_finite_original_square_read «D» z raw sf ds b hr db T i y hy j q
  have hv := native_finite_terminalFourierVector «D» z T i y hy C j
  exact congrArg₂ (fun (t : ℝ) (v : Y) => t • v) hs hv

/-- On a primitive symmetric tensor this is exactly the original
residual matrix column. No division by its mask or by its score occurs. -/
theorem native_finite_original_residual_primitive (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (b : Basis (Fin n) ℝ E) (hr : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw l))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (db : Basis (Fin n) ℝ X) (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (h : Fin ((n+1).choose 2)) :
    let c := T.center i
    let p := T.decode i y
    let hx := (T.K_point i y hy).1
    let β := nativeChartTerminalLabel «D» raw z b (c : M) db y.1
    let mask := nativeChartTerminalMask «D» (c : M) sf ds y.1
    (∑ j, originalMaskedSquareEntry db β mask j h • C j (nativeFiniteAccelerationRows z y j 0))=
      NativeStress.residualPrimitiveColumn «D» raw z sf ds b hx C p.2.1 h := by
  intro c p hx β mask
  exact (native_finite_original_fourier_residual «D» z raw sf ds b hr db T i y hy C (Pi.single h 1)).trans
    (NativeStress.originalPrimitive_residual «D» raw z sf ds b hx C p.2.1 h)

/-- Reading after any actual angular displacement uses the derivative
of the original coefficient vector. This records the physical velocity
along the torus even where that particular character has zero rate. -/
theorem native_finite_terminalFourierVector_deriv {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : Atlas) (i : T.ids)
    (y : Mark) (hy : y∈T.K i) (C : OldLine n → FourEnergy →L[ℝ] Y)
    (j : OldLine n) («ω» : Fin (n/20) → ℝ) :
    let p := T.decode i y
    HasDerivAt (fun t : ℝ => NativeStress.terminalFourierVector z (fun l => (C l).toLinearMap)
      (fun k => p.2.1 k + ((t * «ω» k : ℝ) : Real.Angle)) j)
      (markedIntegerRate (z.oldRows j) «ω» • C j (nativeFiniteAccelerationRows z y j 1)) 0 := by
  intro p
  have ha : p.2.1=nativeFiniteTorusAngles y := (T.decode_values i y hy).2.1
  rw [ha]
  have h := (C j).hasFDerivAt.comp_hasDerivAt 0 (nativeFiniteAccelerationRows_deriv z y j «ω»)
  change HasDerivAt (fun t : ℝ => C j (fourHarmonicAccelerationColumn
    (markedIntegerAngle (z.oldRows j) (fun k => nativeFiniteTorusAngles y k + ((t * «ω» k : ℝ) : Real.Angle))))) _ 0
  simpa only [Function.comp_def,map_smul] using h

/-- The actual harmonic cosine and sine coefficients form precisely
the trigonometric acceleration read on this atlas. Both the lifted
unit-angle derivative and the true character-rate derivative use
the second of its very same pair of columns. -/
theorem native_finite_original_trigWave {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : Atlas) (i : T.ids) (y : Mark) (hy : y∈T.K i)
    (C : OldLine n → FourEnergy →L[ℝ] Y) (j : OldLine n) :
    let B := C j
    let cosCols := fun k : Fin 2 => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (EuclideanSpace.single (![0,2] k) 1)
    let sinCols := fun k : Fin 2 => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (EuclideanSpace.single (![1,3] k) 1)
    let wave := fun t : ℝ => Installation.trigWave Finset.univ TerminalFourierData.harmonicOrder
      cosCols sinCols (fun k : ℤ => (k : ℝ)*t)
    let α := nativeFiniteMarkedAngle z y j
    let p := T.decode i y
    wave α.toReal=B (nativeFiniteAccelerationRows z y j 0) ∧
      HasDerivAt wave (B (nativeFiniteAccelerationRows z y j 1)) α.toReal ∧
      ∀ «ω» : Fin (n/20) → ℝ, HasDerivAt (fun s : ℝ => wave
        (markedIntegerAngle (z.oldRows j) (fun k => p.2.1 k + ((s*«ω» k : ℝ) : Real.Angle))).toReal)
        (markedIntegerRate (z.oldRows j) «ω» • B (nativeFiniteAccelerationRows z y j 1)) 0 := by
  intro B cosCols sinCols wave α p
  obtain ⟨hv,hd,hline⟩ := trigWave_decoded_fourHarmonicAcceleration B
  have he : α=markedIntegerAngle (z.oldRows j) p.2.1 :=
    (native_finite_acceleration_chart «D» z T i).2.2.2.2 y hy j
  have h₀ : wave α.toReal=B (fourHarmonicAccelerationColumn α) := by
    simpa only [Real.Angle.coe_toReal] using hv α.toReal
  have h₁ : HasDerivAt wave (B (fourHarmonicAccelerationVelocity α)) α.toReal := by
    simpa only [Real.Angle.coe_toReal] using hd α.toReal
  refine ⟨h₀,h₁,?_⟩
  intro «ω»
  change HasDerivAt _ (markedIntegerRate (z.oldRows j) «ω» • B (fourHarmonicAccelerationVelocity α)) 0
  rw [he]
  exact hline (z.oldRows j) p.2.1 «ω»

end NativeChart

end CriticalEmbedding.SignedPencils.P03
