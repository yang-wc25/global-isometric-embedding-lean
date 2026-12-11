import CriticalEmbedding.SignedPencils.P03.NativePrescribedEnergyBuffers
import CriticalEmbedding.SignedPencils.P03.NativeFiniteNormalReadings
import CriticalEmbedding.Stress.ReferenceNormalSprayRankNeighborhood
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local realization of a prescribed-energy buffer by the original sphere spray

Positive radii defined smoothly near a compact slow set admit positive smooth
representatives on the full real pulse line. The originals are recovered on a
neighborhood of the compact set. Positive dilation respects the radial removal
and normalization in the actual reference-normal spray. Each buffered parameter
therefore supplies its own smooth reference family on the original slow manifold.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open Function

open Filter

section PositiveExtension

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "ISlow" => 𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)

/-- Extend the prescribed positive radius functions without changing
their germs anywhere on the compact slow set. A common smooth cutoff
is chosen where all the original functions are defined and positive. -/
theorem native_extend_positive_slow_radii {«ι» : Type*} [Fintype «ι»]
    (K O : Set (M × ℝ)) (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O)
    (R : «ι» → M × ℝ → ℝ) (hs : ∀ i,ContMDiffOn ISlow 𝓘(ℝ,ℝ) ∞ (R i) O)
    (hp : ∀ y∈K, ∀ i,0<R i y) :
    ∃ R' : «ι» → M × ℝ → ℝ, (∀ i,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R' i)) ∧
      (∀ i y, 0<R' i y) ∧ (∀ᶠ y in 𝓝ˢ K, ∀ i,R' i y=R i y) := by
  classical
  let G := {y : M × ℝ | y∈O ∧ ∀ i,0<R i y}
  have cover : K⊆interior G := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have all : ∀ᶠ y in 𝓝 x, ∀ i,0<R i y := eventually_all.mpr fun i =>
      ((hs i).continuousOn.continuousAt (hO.mem_nhds (hKO hx))).preimage_mem_nhds (Ioi_mem_nhds (hp x hx i))
    filter_upwards [hO.mem_nhds (hKO hx),all] with y hy hpos
    exact ⟨hy,hpos⟩
  obtain ⟨V,hV,hKV,hcl,_⟩ := exists_open_between_and_isCompact_closure hK isOpen_interior cover
  obtain ⟨b,hbone,hbzero,hbr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior ISlow (n := ⊤)
    hK.isClosed (hV.interior_eq.symm ▸ hKV)
  have supp : tsupport (b : M × ℝ → ℝ)⊆G := by
    have ho : support (b : M × ℝ → ℝ)⊆V := by
      intro x hx
      by_contra h
      exact hx (hbzero x h)
    exact (closure_mono ho).trans (hcl.trans interior_subset)
  let R' (i : «ι») (y : M × ℝ) := 1+b y*(R i y-1)
  refine ⟨R',?_,?_,?_⟩
  · intro i y
    by_cases hy : y∈O
    · exact contMDiffAt_const.add ((b.contMDiff y).mul
        (((hs i y hy).contMDiffAt (hO.mem_nhds hy)).sub contMDiffAt_const))
    · have out : y∉tsupport (b : M × ℝ → ℝ) := fun h => hy (supp h).1
      apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with t ht
      simp only [R',ht,Pi.zero_apply,zero_mul,add_zero]
  · intro i y
    by_cases hb : b y=0
    · simp [R',hb]
    · have hy : y∈G := supp (subset_tsupport (b : M × ℝ → ℝ) hb)
      have hbpos : 0 < b y := lt_of_le_of_ne (hbr y).1 (Ne.symm hb)
      have hmul := mul_pos hbpos (hy.2 i)
      have hle := (hbr y).2
      dsimp only [R']
      nlinarith
  · filter_upwards [hbone] with y hy
    intro i
    simp only [R',hy,one_mul]
    ring

/-- Radius data smooth on a neighborhood of the paid material-pulse slab
can be used by a sphere spray with slow variable in the full real line. -/
theorem native_extend_slab_radii {«ι» : Type*} [Fintype «ι»] (lo hi : ℝ)
    (O : Set (M × ℝ)) (hO : IsOpen O) (sub : Set.univ ×ˢ Icc lo hi ⊆ O)
    (R : «ι» → M × ℝ → ℝ) (hR : ∀ i,ContMDiffOn ISlow 𝓘(ℝ,ℝ) ∞ (R i) O)
    (hp : ∀ x s, s∈Icc lo hi → ∀ i,0<R i (x,s)) :
    ∃ R' : «ι» → M × ℝ → ℝ, (∀ i,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R' i)) ∧
      (∀ i y,0<R' i y) ∧ (∀ x s, s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s), ∀ i,R' i y=R i y) := by
  let K := (Set.univ : Set M) ×ˢ Icc lo hi
  obtain ⟨R',hs,hp',eq⟩ := native_extend_positive_slow_radii K O (isCompact_univ.prod isCompact_Icc)
    hO sub R hR (fun y hy => hp y.1 y.2 hy.2)
  exact ⟨R',hs,hp',fun x s hs => mem_nhdsSet_iff_forall.mp eq (x,s) ⟨mem_univ _,hs⟩⟩

end PositiveExtension

section Dilation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem native_radial_dilation (d : ℝ) (A H : FourEnergy →ₗ[ℝ] F) :
    coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (d • A) (d • H)=
      d^2 * coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H := by
  change (∑ i : Fin 4, inner ℝ (d • A (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (d • H (EuclideanSpace.basisFun (Fin 4) ℝ i))) =
    d^2 * ∑ i : Fin 4, inner ℝ (A (EuclideanSpace.basisFun (Fin 4) ℝ i)) (H (EuclideanSpace.basisFun (Fin 4) ℝ i))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

private theorem native_dilated_radius_factor (d R q t : ℝ) (hd : 0<d) :
    energyRadiusFactor (d*R) (d^2*q) t=energyRadiusFactor R q t := by
  unfold energyRadiusFactor
  rw [show (d*R)^2+t^2*(d^2*q)=d^2*(R^2+t^2*q) by ring,
    Real.sqrt_mul (sq_nonneg d),Real.sqrt_sq hd.le]
  exact mul_div_mul_left _ _ hd.ne'

/-- Dilation of a coefficient and its tangent carries the entire normalized
path to the sphere with the dilated radius, for every real path time. -/
theorem native_coefficientSpherePath_dilation (d R : ℝ) (hd : 0<d)
    (A H : FourEnergy →ₗ[ℝ] F) (t : ℝ) :
    coefficientSpherePath (d*R) (d • A) (d • H) t=d • coefficientSpherePath R A H t := by
  let q := columnEnergy (fun i : Fin 4 => H (EuclideanSpace.single i 1))
  have energy : columnEnergy (fun i : Fin 4 => (d • H) (EuclideanSpace.single i 1))=d^2*q :=
    columnEnergy_smul d _
  unfold coefficientSpherePath
  rw [energy,native_dilated_radius_factor d R q t hd]
  rw [smul_comm t d H,← smul_add,smul_comm]

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}


theorem native_reference_tangent_dilation (f : M → EuclideanSpace ℝ (Fin N)) («π» : Y → M)
    (R χ : Y → ℝ) (A : Y → (FourEnergy →L[ℝ] EuclideanSpace ℝ (Fin N))) (q : (FourEnergy →L[ℝ] EuclideanSpace ℝ (Fin N))) (y : Y) (hp : 0<R y) :
    referenceNormalSphereTangent (I := I) f «π» R χ (fun p => R p • A p) (R y • q) y =
      R y • referenceNormalSphereTangent (I := I) f «π» (fun _ => 1) χ A q y := by
  let B := (referenceNormalFourColumns (I := I) f («π» y) q).toLinearMap
  let A₀ := (A y).toLinearMap
  have hq : (referenceNormalFourColumns (I := I) f («π» y) (R y • q)).toLinearMap=R y • B := by
    rw [map_smul]
    exact ContinuousLinearMap.toLinearMap_smul _ _
  unfold referenceNormalSphereTangent supportedCoefficientTangent
  dsimp only
  rw [hq,ContinuousLinearMap.toLinearMap_smul,native_radial_dilation]
  change χ y • (R y • B - ((R y)^2 * coefficientRadial _ A₀ B / (R y)^2) • (R y • A₀)) =
    R y • (χ y • (B-(coefficientRadial _ A₀ B / (1:ℝ)^2) • A₀))
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne'),one_pow,div_one,
    smul_comm (coefficientRadial _ A₀ B) (R y) A₀,← smul_sub,smul_comm]

/-- A single-mark identity. If the radius varies between marks,
the unit-sphere raw argument on the right varies with that mark. -/
theorem native_reference_sphere_dilation (f : M → EuclideanSpace ℝ (Fin N)) («π» : Y → M)
    (R χ : Y → ℝ) (A : Y → (FourEnergy →L[ℝ] EuclideanSpace ℝ (Fin N))) (q : (FourEnergy →L[ℝ] EuclideanSpace ℝ (Fin N))) (t : ℝ) (y : Y) (hp : 0<R y) :
    referenceNormalSphereSpray (I := I) f «π» R χ (fun p => R p • A p) q t y =
      R y • referenceNormalSphereSpray (I := I) f «π» (fun _ => 1) χ A ((R y)⁻¹ • q) t y := by
  let b := (R y)⁻¹ • q
  have hq : R y • b=q := by simp only [b,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have tangent := native_reference_tangent_dilation (I := I) f «π» R χ A b y hp
  rw [hq] at tangent
  unfold referenceNormalSphereSpray
  rw [tangent,ContinuousLinearMap.toLinearMap_smul]
  simpa only [mul_one,b] using native_coefficientSpherePath_dilation (R y) 1 hp (A y).toLinearMap
    (referenceNormalSphereTangent (I := I) f «π» (fun _ => 1) χ A b y) t

end Dilation

section Native

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Marks" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" x:arg => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
local notation "Slab" => (M×Icc lo hi)
local notation "Paid" => PaidMark n M lo hi
local notation "Held" => NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Sols" => terminalSolvedScalars «D» raw z m ρ θ ds ε

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Lift" => (Fin (n/20) → ℝ)
local notation "Frame" => (Fin (2*n-1) → ℝ)
local notation "Holds" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

local notation "Rad" => nativeRadiusCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code
local notation "ISlow" => 𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)
local notation "Slow" => M × ℝ

/-- On the full real slow line use the same previously selected normal
array, evaluated at the actual material point, with the actual label radius. -/
def nativePrescribedAmbient (R : OldLine n → Slow → ℝ) (a : Par) (j : OldLine n) (y : Slow) : (FourEnergy →L[ℝ] ReferenceAmbient n) :=
  R j y • seed.deformed a j y.1

local notation "AmbField" => nativePrescribedAmbient seed

theorem nativePrescribedAmbient_normal (R : OldLine n → Slow → ℝ) (a : Par) (y : Slow)
    (j : OldLine n) (v : FourEnergy) : AmbField R a j y v∈Nrm y.1 :=
  (Nrm y.1).smul_mem _ (seed.deformed_normal a j y.1 v)

theorem nativePrescribedAmbient_restrict (R : OldLine n → Slow → ℝ) (a : Par) (y : Slow) (j : OldLine n) :
    ((AmbField R a j y).codRestrict (Nrm y.1) (nativePrescribedAmbient_normal seed R a y j)).toLinearMap=
      nativeRadiusColumn seed (fun i => R i y) y.1 a j := by
  ext u
  rfl

theorem nativePrescribedAmbient_energy (R : OldLine n → Slow → ℝ) (a : Par) (y : Slow) (j : OldLine n) :
    (∑ k : Fin 4, ‖AmbField R a j y (EuclideanSpace.single k 1)‖^2)=R j y ^2 :=
  nativeRadiusColumn_energy seed (fun i => R i y) y.1 a j

theorem nativePrescribedAmbient_smooth
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (R : OldLine n → Slow → ℝ) (hR : ∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R j)) (a : Par) (j : OldLine n) :
    ContMDiff ISlow 𝓘(ℝ,(FourEnergy →L[ℝ] ReferenceAmbient n)) ∞ (AmbField R a j) :=
  native_radius_ambient_field seed hf hiRef R hR a j

theorem nativePrescribedAmbient_zero_cutoff (R χ : OldLine n → Slow → ℝ) (a q : Par) (y : Slow)
    (j : OldLine n) (hR : 0<R j y) (hχ : χ j y=0) :
    referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst R χ (AmbField R a) q y j=AmbField R a j y := by
  apply ContinuousLinearMap.ext
  intro u
  change (referenceNormalSphereSpray (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst (R j) (χ j) (AmbField R a j)
    (q j) 1 y).toContinuousLinearMap u=_
  rw [referenceNormalSphereSpray_at_zero_cutoff (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst (R j) (χ j) (AmbField R a j)
    (q j) 1 y hR hχ]
  exact congrFun (LinearMap.coe_toContinuousLinearMap' _) u

/-- The exact chart with a globally fixed raw array can be expressed in
unit-radius coordinates at a specified mark, using that mark's radii. -/
theorem nativePrescribedAmbient_spray_dilation (R χ : OldLine n → Slow → ℝ) (a q : Par) (y : Slow)
    (j : OldLine n) (hR : 0<R j y) (u : FourEnergy) :
    referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst R χ (AmbField R a) q y j u =
      R j y • referenceNormalSphereSpray (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst (fun _ => 1) (χ j)
        (fun v : Slow => seed.deformed a j v.1) ((R j y)⁻¹ • q j) 1 y u := by
  have h := native_reference_sphere_dilation (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst (R j) (χ j)
    (fun v : Slow => seed.deformed a j v.1) (q j) 1 y hR
  change (referenceNormalSphereSpray (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst (R j) (χ j) (AmbField R a j) (q j) 1 y).toContinuousLinearMap u=_
  rw [LinearMap.coe_toContinuousLinearMap']
  exact congrArg (fun L : FourEnergy →ₗ[ℝ] ReferenceAmbient n => L u) h

def nativeSlabRadii (R : OldLine n → Slow → ℝ) (y : Slab) (j : OldLine n) : ℝ := R j (y.1,y.2.val)

local notation "SlabR" => nativeSlabRadii lo hi

/-- All entries refer to this one seed on the indicated compact set in a
single native mark chart. The raw variable of the sphere spray is
independent of the original array which selected that seed. -/
def nativePrescribedSphereOnCore (R χ : OldLine n → Slow → ℝ)
    (T : Atlas) (i : T.ids) (K : Set Marks) (a : Par) : Prop :=
  let A := AmbField R a
  let F := referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst R χ A
  let slow := nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (T.center i:M)
  let hA := nativePrescribedAmbient_normal seed R a
  (∀ v∈K, let p := T.decode i v
    let B := Held p
    let coeff := fun j => ((A j (slow v)).codRestrict (Nrm (slow v).1) (hA (slow v) j)).toLinearMap
    Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 coeff p.2.1).domRestrict B.ker)) ∧
  (∀ v∈K, ∀ j, 3≤finrank ℝ (((A j (slow v)).codRestrict (Nrm (slow v).1) (hA (slow v) j)).toLinearMap.range)) ∧
  ∃ hΩ : ∀ q y j u,F q y j u∈Nrm y.1,
    let B := fun q y j => ((F q y j).codRestrict (Nrm y.1) (hΩ q y j)).toLinearMap
    ContMDiff (𝓘(ℝ,Par).prod ISlow) 𝓘(ℝ,Par) ∞ (fun p : Par × Slow => F p.1 p.2) ∧
    (∀ y j,F 0 y j=A j y) ∧ (∀ q y j, CriticalEmbedding.Stress.Phase1.energySq (B q) y j=R j y^2) ∧
    ∃ δ > (0 : ℝ), ∀ q∈Metric.ball (0 : Par) δ, ∀ v∈K,
      (∀ j, CriticalEmbedding.Stress.Phase1.rankAtLeastThree (B q) (slow v) j) ∧
      let G : Par → OldLine n → Fin 2 → Nrm (slow v).1 := fun b' j k =>
        B b' (slow v) j (nativeFiniteAccelerationRows z v j k)
      HasFDerivAt G (fderiv ℝ G q) q ∧ Surjective (fderiv ℝ G q)

/-- Transfer an already elected buffer to the unrestricted smooth slow
model. The family uses the same physical material and the original pulse
on every representative of the compact core. -/
theorem native_prescribed_sphere_on_buffer
    (R χ : OldLine n → Slow → ℝ) (hR : ∀ i y, 0<R i y)
    (hRs : ∀ i,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R i)) (hχs : ∀ i,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (χ i))
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (T : Atlas) (i : T.ids) (U : Set Slab) (a : Par)
    (plateau : ∀ v∈nativeBufferedMarkCore T i U, ∀ j,χ j (nativeFiniteSlowPoint «D» T i v)=1)
    (good : ∀ y∈closure U,
      (∀ angles : Angles, Surjective (Rad (SlabR R y) a (y.1,angles,y.2))) ∧
      ∀ j, ‖fourEnergyColumns (nativeRadiusColumn seed (SlabR R y) y.1 a j)‖=SlabR R y j ∧
        3≤finrank ℝ (nativeRadiusColumn seed (SlabR R y) y.1 a j).range) :
    nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R χ T i
      (nativeBufferedMarkCore T i U) a := by
  let K := nativeBufferedMarkCore T i U
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (nativeBufferedMarkCore_compact T i U)
  let s := nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (T.center i : M)
  let p (v : K) := T.decode i v.val
  let slow (v : K) := s v.val
  let r (v : K) := nativeFiniteAccelerationRows z v.val
  have foot (v : K) : slow v=nativeFiniteSlowPoint «D» T i v.val :=
    nativeOpenSlowPoint_on_core «D» T i v.val v.property.1
  have hslow : Continuous slow := by
    have eq : slow = fun v : K => nativeFiniteSlowPoint «D» T i v.val := funext foot
    rw [eq]
    exact ((nativeFiniteSlowPoint_continuousOn «D» T i).mono inter_subset_left).restrict
  have hc (j k) : Continuous (fun v : K => r v j k) :=
    ((nativeFiniteAccelerationRows_smooth z j k).continuous.comp continuous_subtype_val)
  have hvalid (v : K) := good (nativeSlabPoint T i v.val) v.property.2
  have sw (v : K) (j : OldLine n) : R j (slow v)=SlabR R (nativeSlabPoint T i v.val) j := by
    rw [foot]; rfl
  have rank (v : K) (j : OldLine n) :
      3≤finrank ℝ (((AmbField R a j (slow v)).codRestrict (Nrm (slow v).1)
        (nativePrescribedAmbient_normal seed R a (slow v) j)).toLinearMap.range) := by
    rw [nativePrescribedAmbient_restrict]
    have eq : (fun j => R j (slow v))=SlabR R (nativeSlabPoint T i v.val) := funext (sw v)
    rw [eq]
    exact ((hvalid v).2 j).2
  obtain ⟨hΩ,hs,hzero,henergy,rad,hrad,works⟩ :=
    referenceNormalSprayGlobalFamily_exists_admissible_ball (I := 𝓘(ℝ,CriticalEmbedding.E n)) (IY := ISlow) f Prod.fst R χ
      (AmbField R a) hf hiRef contMDiff_fst hR hRs hχs (nativePrescribedAmbient_smooth seed hf hiRef R hRs a)
      (nativePrescribedAmbient_normal seed R a) (nativePrescribedAmbient_energy seed R a)
      slow r hslow hc (fun v j => nativeFiniteAccelerationRows_independent z v.val j)
      (fun v j => (congrArg (χ j) (foot v)).trans (plateau v.val v.property j)) rank
  refine ⟨?_,fun v hv => rank ⟨v,hv⟩,hΩ,hs,hzero,henergy,rad,hrad,?_⟩
  · intro v hv
    let u : K := ⟨v,hv⟩
    have eq : (fun j => R j (slow u))=SlabR R (nativeSlabPoint T i v) := funext (sw u)
    have cols : (fun j => ((AmbField R a j (s v)).codRestrict (Nrm (s v).1)
          (nativePrescribedAmbient_normal seed R a (s v) j)).toLinearMap) =
        nativeRadiusColumn seed (SlabR R (nativeSlabPoint T i v)) (T.decode i v).1 a := by
      funext j
      rw [nativePrescribedAmbient_restrict]
      exact congrArg (fun w => nativeRadiusColumn seed w (T.decode i v).1 a j) eq
    change Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds (T.decode i v).1 _
      (T.decode i v).2.1).domRestrict (Held (T.decode i v)).ker)
    rw [cols]
    exact (hvalid u).1 (p u).2.1
  · intro q hq v hv
    let u : K := ⟨v,hv⟩
    exact ⟨(works q hq).1 (slow u) ⟨u,rfl⟩,(works q hq).2 u⟩

/-- A compact buffer election produces all of the local original sphere
sprays on any previously selected mark atlas. Different buffers retain
their own base array; every chart over a given buffer uses the same one. -/
theorem native_sphere_families_from_prescribed_buffers
    (R χ : OldLine n → Slow → ℝ) (hR : ∀ i y, 0<R i y)
    (hRs : ∀ i,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R i)) (hχs : ∀ i,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (χ i))
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (bound : ℝ) (hb : nativePrescribedBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code (SlabR R) bound)
    (plateau : ∀ x s, s∈Icc lo hi → ∀ j,χ j (x,s)=1) :
    ∃ (t : Finset Slab) (U : t → Set Slab) (a : t → Par), (univ : Set Slab)⊆⋃ j,U j ∧
      (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound) ∧
      ∀ (T : Atlas) (i : T.ids), (⋃ j,nativeBufferedMarkCore T i (U j))=T.K i ∧
        ∀ j, IsCompact (nativeBufferedMarkCore T i (U j)) ∧
          nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R χ T i
            (nativeBufferedMarkCore T i (U j)) (a j) := by
  obtain ⟨t,U,a,cov,good⟩ := hb
  refine ⟨t,U,a,cov,fun j => ⟨(good j).1,(good j).2.1,(good j).2.2.1⟩,?_⟩
  intro T i
  refine ⟨(nativeBufferedMarkCore_cover T i U (fun j => (good j).1) cov).2.2,?_⟩
  intro j
  exact ⟨nativeBufferedMarkCore_compact T i (U j),native_prescribed_sphere_on_buffer seed «D» raw z m
    ρ sf θ d ds lo hi ε δ C code R χ hR hRs hχs hf hiRef T i (U j) (a j)
    (fun v _ k => plateau (T.decode i v).1 (T.decode i v).2.2.val (T.decode i v).2.2.property k)
    (good j).2.2.2⟩

/-- The positive native window and true immersion yield the original
sphere families even when the radii were supplied only on a smooth
neighborhood of the paid slab. Near every paid point the extended
positive radii agree with the supplied germs. -/
theorem native_basic_window_sphere_families
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hr : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)) (hsf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (ds i)) (hd : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (d i))
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ e > (0 : ℝ), ∀ ε∈Ioc 0 e,
      ∀ (O : Set Slow) (R : OldLine n → Slow → ℝ), IsOpen O → Set.univ ×ˢ Icc lo hi ⊆ O →
        (∀ j,ContMDiffOn ISlow 𝓘(ℝ,ℝ) ∞ (R j) O) → (∀ x s, s∈Icc lo hi → ∀ j, 0<R j (x,s)) →
        ∃ R' : OldLine n → Slow → ℝ, (∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R' j)) ∧
          (∀ j y,0<R' j y) ∧ (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s), ∀ j,R' j y=R j y) ∧
          ∀ bound>0, ∃ (t : Finset Slab) (U : t → Set Slab) (a : t → Par),
            (univ : Set Slab)⊆⋃ j,U j ∧ (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound) ∧
            ∀ (T : Atlas) (i : T.ids), (⋃ j,nativeBufferedMarkCore T i (U j))=T.K i ∧
              ∀ j,IsCompact (nativeBufferedMarkCore T i (U j)) ∧
                nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R' (fun _ _ => 1)
                  T i (nativeBufferedMarkCore T i (U j)) (a j) := by
  obtain ⟨seed,e,he,buf⟩ := native_basic_window_prescribed_buffers «D» raw z m ρ sf θ d ds b g lo hi
    δ C code hf hiRef hn hr hsf hds hd paid
  refine ⟨seed,e,he,?_⟩
  intro ε hε O R hO sub smooth positive
  obtain ⟨R',hRs,hRp,eq⟩ := native_extend_slab_radii lo hi O hO sub R smooth positive
  refine ⟨R',hRs,hRp,eq,?_⟩
  intro bound hbound
  have liftC : Continuous (fun y : Slab => (y.1,(y.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have continuous (j) : Continuous (fun y : Slab => SlabR R' y j) := (hRs j).continuous.comp liftC
  have core := buf ε hε (SlabR R') continuous (fun y j => hRp j _) bound hbound
  exact native_sphere_families_from_prescribed_buffers seed «D» raw z m ρ sf θ d ds lo hi ε δ C code
    R' (fun _ _ => 1) hRp hRs (fun _ => contMDiff_const) hf hiRef bound core (fun _ _ _ _ => rfl)

/-- Extend the prescribed radius germs and elect sphere sprays at the coupling of the
smooth material fiber. Every elected parameter lies in that fiber's original normal
ball, so its terminal fields hold on the same buffer used by the mark atlas. -/
theorem native_sphere_families_of_prescribed_radii_smooth_at
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hraw : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ord : lo≤hi)
    (r κ : ℝ) (hr : 0<r)
    (solve : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (fields : ∀ a∈Metric.closedBall (0 : Par) r,
      TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed a ε)
    (O : Set Slow) (R : OldLine n → Slow → ℝ) (hO : IsOpen O) (sub : Set.univ ×ˢ Icc lo hi ⊆ O)
    (smooth : ∀ j,ContMDiffOn ISlow 𝓘(ℝ,ℝ) ∞ (R j) O)
    (positive : ∀ x s, s∈Icc lo hi → ∀ j,0<R j (x,s)) :
    ∃ R' : OldLine n → Slow → ℝ, (∀ j,ContMDiff ISlow 𝓘(ℝ,ℝ) ∞ (R' j)) ∧
      (∀ j y,0<R' j y) ∧ (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s), ∀ j,R' j y=R j y) ∧
      ∀ bound>0, ∃ (t : Finset Slab) (U : t → Set Slab) (a : t → Par),
        (univ : Set Slab)⊆⋃ j,U j ∧
        (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound ∧
          a j∈Metric.closedBall (0 : Par) r ∧
          TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed (a j) ε) ∧
        ∀ (T : Atlas) (i : T.ids), (⋃ j,nativeBufferedMarkCore T i (U j))=T.K i ∧
          ∀ j, IsCompact (nativeBufferedMarkCore T i (U j)) ∧
            nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R' (fun _ _ => 1)
              T i (nativeBufferedMarkCore T i (U j)) (a j) := by
  obtain ⟨R',hRs,hRp,germs⟩ := native_extend_slab_radii lo hi O hO sub R smooth positive
  refine ⟨R',hRs,hRp,germs,?_⟩
  intro bound hb
  have liftC : Continuous (fun y : Slab => (y.1,(y.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hc (j) : Continuous (fun y : Slab => SlabR R' y j) := (hRs j).continuous.comp liftC
  have core := native_prescribed_buffers_of_smooth_at seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code
    (SlabR R') hf hiRef hn hraw ord r κ hr solve frames fields hc (fun y j => hRp j _) bound hb
  obtain ⟨t,U,a,cover,buffers,charts⟩ := native_sphere_families_from_prescribed_buffers
    seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R' (fun _ _ => 1) hRp hRs (fun _ => contMDiff_const)
    hf hiRef (min r bound) core (fun _ _ _ _ => rfl)
  refine ⟨t,U,a,cover,?_,charts⟩
  intro j
  obtain ⟨hU,hcl,small⟩ := buffers j
  have hball : a j∈Metric.closedBall (0 : Par) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact small.le.trans (min_le_left _ _)
  exact ⟨hU,hcl,small.trans_le (min_le_right _ _),hball,fields (a j) hball⟩

end Native

end CriticalEmbedding.SignedPencils.P03
