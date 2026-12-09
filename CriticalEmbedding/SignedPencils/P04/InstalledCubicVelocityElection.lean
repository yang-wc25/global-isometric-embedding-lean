import CriticalEmbedding.SignedPencils.P03.InstalledGroupFrames
import CriticalEmbedding.SignedPencils.P04.ActualCubicShapeDerivative

/-! # Elect the actual residual velocities on the installed marked groups

The residual inclusion is the inverse of the installed row coordinates
applied to the second summand. A dual Riesz basis turns the original left
stress vectors into the coordinate functionals used by the phase tables.
The fixed-value sphere election therefore applies to the true leading
shape derivative at every selected group, for one common parameter.
-/
noncomputable section
open Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

variable {n : ℕ} {X S F Y I κ ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
  {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
  {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)
  [Fintype ι] [DecidableEq ι]

local notation "Cov" => StrongDual ℝ X
local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (R.domRestrict B.ker)

/-- Inclusion of the actual residual normal, without choosing a new lift. -/
def installedResidualInclusion : Y →L[ℝ] F :=
  a.target.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Fin (verticalSlotCount n) → ℝ) Y)

theorem installed_metric_weak_reading (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (hC : Function.Surjective C) (hrows : a.heldTensorEntries)
    (u : Cov) (w : rightAt W₀ C₀ u) :
    ((metricRowCoefficient metric C (mixedStressCovector j u w)).comp (installedResidualInclusion a)).toLinearMap =
      weakReading W₀ C₀ (a.group_surjective hC) u w := by
  let ell := metricRowCoefficient metric C (mixedStressCovector j u w)
  have hw : (w : Cov) ∈ (mixedStressPencil j C u).ker := (a.groupRight u).symm ▸ w.property
  have he : ell.comp C = mixedStressCovector j u w :=
    metricRowCoefficient_comp metric hm C hC _ ((mem_mixedStressPencil_ker_iff j C u w).mp hw)
  ext y
  obtain ⟨t,rfl⟩ := a.group_surjective hC y
  have hi : installedResidualInclusion a (C₀ t) = C (a.groupHeldSource t) := by
    apply a.target.injective
    rw [a.groupHeldSource_target]
    exact a.target.apply_symm_apply _
  calc
    ell (installedResidualInclusion a (C₀ t)) = mixedStressCovector j u w (a.groupHeldSource t) := by
      rw [hi]; exact DFunLike.congr_fun he _
    _ = ⟪a.groupNormal hC u w,C (a.groupHeldSource t)⟫_ℝ := (a.groupNormal_spec hC u w _).symm
    _ = (t : LinearMap.BilinForm ℝ Cov) u w := a.groupNormal_on_held hC hrows u w t
    _ = weakReading W₀ C₀ (a.group_surjective hC) u w (C₀ t) := (weakReading_apply _ _ _ _ _ _).symm

/-- For the spectral input one needs a coordinate *functional* whose
Riesz vector is the selected left stress. This is the reciprocal basis. -/
def reciprocalStressBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype κ] [DecidableEq κ] (L : Basis κ ℝ H) : Basis κ ℝ H :=
  L.dualBasis.map (readingRiesz (E := H))

theorem reciprocalStressBasis_row {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype κ] [DecidableEq κ] (K : Submodule ℝ H) (L : Basis κ ℝ K) (k : κ) :
    (InnerProductSpace.toDual ℝ H).symm
      (((reciprocalStressBasis L).coord k).toContinuousLinearMap.comp K.orthogonalProjectionOnto) = (L k : H) := by
  apply (InnerProductSpace.toDual ℝ H).injective
  rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]
  ext x
  change (reciprocalStressBasis L).repr (K.orthogonalProjectionOnto x) k = ⟪(L k : H),x⟫_ℝ
  rw [← K.inner_orthogonalProjectionOnto_eq_of_mem_left]
  let v := K.orthogonalProjectionOnto x
  change L.dualBasis.repr (readingRiesz.symm v) k = ⟪L k,v⟫_ℝ
  rw [L.dualBasis_repr,← readingRiesz_inner,LinearEquiv.apply_symm_apply]
  exact real_inner_comm _ _

variable {hC : Function.Surjective C} {stress : C.ker} {sign : ℝ} {sheet : Set (StrongDual ℝ X)}
  {β : I → StrongDual ℝ X} {mask : I → ℝ}

def installedCubicLeftBasis (f : InstalledGroupFrames a hC stress sign sheet β mask) (g : Fin (installedGroupCount n)) :
    Basis (Fin 96) ℝ (mixedStressRieszPencil j C (f.mark g).u).rangeᗮ :=
  (f.mark g).leftBasis.map (a.groupLeft (f.mark g).u).symm

def installedCubicTarget (f : InstalledGroupFrames a hC stress sign sheet β mask) (g : Fin (installedGroupCount n)) :
    Basis (Fin 96) ℝ (mixedStressRieszPencil j C (f.mark g).u).rangeᗮ :=
  reciprocalStressBasis (installedCubicLeftBasis a f g)

def installedCubicRows (f : InstalledGroupFrames a hC stress sign sheet β mask) (g : Fin (installedGroupCount n)) :
    Fin 96 → StrongDual ℝ C.ker := fun k => ((installedCubicTarget a f g).coord k).toContinuousLinearMap.comp
    (mixedStressRieszPencil j C (f.mark g).u).rangeᗮ.orthogonalProjectionOnto

theorem installedCubicRows_stress (f : InstalledGroupFrames a hC stress sign sheet β mask)
    (g : Fin (installedGroupCount n)) (k : Fin 96) :
    (InnerProductSpace.toDual ℝ C.ker).symm (CriticalEmbedding.SignedPencils.P04.installedCubicRows a f g k) =
      a.groupKernel.symm ((f.mark g).leftVector k) := by
  rw [show (InnerProductSpace.toDual ℝ C.ker).symm (installedCubicRows a f g k) =
    (installedCubicLeftBasis a f g k : C.ker) from reciprocalStressBasis_row _ _ _]
  apply a.groupKernel.injective
  rw [a.groupKernel.apply_symm_apply,← a.groupLeft_val (f.mark g).u (installedCubicLeftBasis a f g k)]
  exact congrArg Subtype.val ((a.groupLeft (f.mark g).u).apply_symm_apply ((f.mark g).leftBasis k))

def installedCubicRight (f : InstalledGroupFrames a hC stress sign sheet β mask) (g : Fin (installedGroupCount n)) :
    Fin 2 → rightAt W₀ C₀ (f.mark g).u := reframe (f.mark g).rightPair (f.frame g)

def installedMaterialCubicMinors (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ X)
    (f : InstalledGroupFrames a hC stress sign sheet β mask) (dC : X →L[ℝ] S →L[ℝ] F) (g : Fin (installedGroupCount n)) : Prop :=
  let tab := fun ν => materialShapeTables j metric C dC e (f.mark g).u (installedCubicRight a f g ν) (installedCubicRows a f g)
  HasPhysicalCubicMinors (columnsOfRealImag (tab 0).1 (tab 1).1) (columnsOfRealImag (tab 0).2 (tab 1).2)

theorem isOpen_installed_material_cubic_minors (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ X)
    (f : InstalledGroupFrames a hC stress sign sheet β mask) (g : Fin (installedGroupCount n)) :
    IsOpen {dC | CriticalEmbedding.SignedPencils.P04.installedMaterialCubicMinors a metric e f dC g} := by
  let D := X →L[ℝ] S →L[ℝ] F
  let tab := fun (dC : D) ν => materialShapeTables j metric C dC e (f.mark g).u
    (installedCubicRight a f g ν) (installedCubicRows a f g)
  have hc (ν : Fin 2) : Continuous (fun dC : D => (tab dC ν).2) := by
    apply continuous_matrix
    intro i k
    let q := ((InnerProductSpace.toDual ℝ C.ker).symm (installedCubicRows a f g k) : S)
    let ell := metricRowCoefficient metric C (mixedStressCovector j (f.mark g).u (installedCubicRight a f g ν))
    change Continuous (fun dC : D => ell (dC (e i) q))
    exact ell.continuous.comp ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
  let X₀ := columnsOfRealImag (tab 0 0).1 (tab 0 1).1
  have hpair : Continuous (fun dC : D => (X₀,columnsOfRealImag (tab dC 0).2 (tab dC 1).2)) :=
    continuous_const.prodMk (continuous_columns_real_imag _ _ (hc 0) (hc 1))
  exact isOpen_physical_cubic_minors.preimage hpair


/-- Original energy-sphere observations for the installed full normal rows. -/
def installedCubicObservation [Fintype I]
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ X) (f : InstalledGroupFrames a hC stress sign sheet β mask)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Y)
    (T : I → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : I → Real.Angle)
    (radius : I → ℝ) (dHeld : (I → Y) → X →L[ℝ] S →L[ℝ] F) :
    CubicSphereParameters A → (I → Y) ×
      (Fin (installedGroupCount n) × Fin 2 → Fin 2 → Matrix (Fin 96) (Fin 96) ℝ) :=
  let x := fun i => T i (fourHarmonicColumn (θ i))
  let dx := fun i => T i (fourHarmonicVelocity (θ i))
  let G := Fin (installedGroupCount n)
  let u := fun g : G => (f.mark g).u
  let right := installedCubicRight a f
  let r := fun (g : G) (ν : Fin 2) => (right g ν : Cov)
  let row := installedCubicRows a f
  let Q := fun g k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (row g k) : S)
  let inj := installedResidualInclusion a
  let Λ := fun i : G × Fin 2 => ((metricRowCoefficient metric C (mixedStressCovector j (u i.1) (r i.1 i.2))).comp inj).toLinearMap
  let held := fun (g : G) (v : rightAt W₀ C₀ (u g)) (z : I → Y) =>
    (materialShapeTables j metric C (dHeld z) e (u g) v (row g)).2
  let obs := physicalCubicObservation (materialCovectorBasis e) Q r β mask Λ A radius x dx
    (fun z i => held i.1 (right i.1 i.2) z)
  obs

/-- The actual installed row observations have a surjective joint
differential onto every value and every group's four real tables. -/
theorem installedCubicObservation_submersive [Fintype I]
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (e : Basis ι ℝ X) (hrows : a.heldTensorEntries) (f : InstalledGroupFrames a hC stress sign sheet β mask)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Y) (hrank : ∀ i, 3 ≤ finrank ℝ (A i).range)
    (T : I → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : I → Real.Angle)
    (radius : I → ℝ) (hR : ∀ i, 0 < radius i) (henergy : ∀ i, ‖fourEnergyColumns (A i)‖ = radius i)
    (dHeld : (I → Y) → X →L[ℝ] S →L[ℝ] F) (hHeld : ContDiff ℝ ∞ dHeld) :
    let obs := CriticalEmbedding.SignedPencils.P04.installedCubicObservation a metric e f A T θ radius dHeld
    ContDiff ℝ ∞ obs ∧ Function.Surjective (fderiv ℝ obs 0) := by
  classical
  dsimp only
  let x := fun i => T i (fourHarmonicColumn (θ i))
  let dx := fun i => T i (fourHarmonicVelocity (θ i))
  let G := Fin (installedGroupCount n)
  let u := fun g : G => (f.mark g).u
  let right := installedCubicRight a f
  let r := fun (g : G) (ν : Fin 2) => (right g ν : Cov)
  let row := installedCubicRows a f
  let Q := fun g k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (row g k) : S)
  let inj := installedResidualInclusion a
  let Λ := fun i : G × Fin 2 => ((metricRowCoefficient metric C (mixedStressCovector j (u i.1) (r i.1 i.2))).comp inj).toLinearMap
  let held := fun (g : G) (v : rightAt W₀ C₀ (u g)) (z : I → Y) =>
    (materialShapeTables j metric C (dHeld z) e (u g) v (row g)).2
  let obs := physicalCubicObservation (materialCovectorBasis e) Q r β mask Λ A radius x dx
    (fun z i => held i.1 (right i.1 i.2) z)
  have hQ (g : G) (k : Fin 96) : Q g k = physicalStressBilinear j C (a.groupKernel.symm ((f.mark g).leftVector k)) := by
    change materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (installedCubicRows a f g k) : S) = _
    rw [installedCubicRows_stress]
    ext α γ
    rfl
  have hcol (g : G) : span ℝ (range (fun i => mask i • markedCubicColumn (Q g) (r g) (β i))) = ⊤ := by
    rw [show Q g = fun k => physicalStressBilinear j C (a.groupKernel.symm ((f.mark g).leftVector k)) from funext (hQ g)]
    exact f.cubic g
  have hh (g : G) (v : rightAt W₀ C₀ (u g)) : ContDiff ℝ ∞ (held g v) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    let q := ((InnerProductSpace.toDual ℝ C.ker).symm (row g k) : S)
    let ell := metricRowCoefficient metric C (mixedStressCovector j (u g) v)
    change ContDiff ℝ ∞ (fun z => ell (dHeld z (e i) q))
    exact ell.contDiff.comp ((hHeld.clm_apply contDiff_const).clm_apply contDiff_const)
  have heq : Λ = fun i : G × Fin 2 => weakReading W₀ C₀ (a.group_surjective hC) (u i.1) (right i.1 i.2) :=
    funext (fun i => installed_metric_weak_reading a metric hm hC hrows (u i.1) (right i.1 i.2))
  have hobs : ContDiff ℝ ∞ obs ∧ Function.Surjective (fderiv ℝ obs 0) := by
    obtain ⟨hs,hd,_⟩ := fixed_frame_physical_table_submersion (materialCovectorBasis e) W₀ C₀
      (a.group_surjective hC) u right Q β mask f.weak_independent hcol A hrank T θ radius hR henergy held hh
    unfold obs
    rw [heq]
    exact ⟨hs,hd⟩
  exact hobs

/-- For the fixed installed material mark and all its elected groups, one
parameter on the original energy spheres fixes every zeroth order reading.
One operator norm radius around its leading jet preserves both physical
minors for every group simultaneously. -/
theorem elect_installed_cubic_velocities [Fintype I]
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (e : Basis ι ℝ X) (hrows : a.heldTensorEntries) (f : InstalledGroupFrames a hC stress sign sheet β mask)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Y) (hrank : ∀ i, 3 ≤ finrank ℝ (A i).range)
    (T : I → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : I → Real.Angle)
    (radius : I → ℝ) (hR : ∀ i, 0 < radius i) (henergy : ∀ i, ‖fourEnergyColumns (A i)‖ = radius i)
    (dHeld : (I → Y) → X →L[ℝ] S →L[ℝ] F) (hHeld : ContDiff ℝ ∞ dHeld)
    {U : Set (CubicSphereParameters A)} (hU : U ∈ 𝓝 0) :
    let x := fun i => T i (fourHarmonicColumn (θ i))
    let dx := fun i => T i (fourHarmonicVelocity (θ i))
    let value := fun (p : CubicSphereParameters A) i => fourSlotReading (x i) (cubicSphereFamily A radius p i)
    let velocity := fun (p : CubicSphereParameters A) i => fourSlotReading (dx i) (cubicSphereFamily A radius p i)
    let lead := fun p => dHeld (value p) + residualShapeDerivative j β mask (installedResidualInclusion a) (velocity p)
    ∃ p ∈ U, value p = value 0 ∧ (∀ i, ‖cubicSphereFamily A radius p i‖ = radius i) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ dC : X →L[ℝ] S →L[ℝ] F, ‖dC - lead p‖ < η →
        ∀ g, CriticalEmbedding.SignedPencils.P04.installedMaterialCubicMinors a metric e f dC g := by
  classical
  intro x dx value velocity lead
  let G := Fin (installedGroupCount n)
  let u := fun g : G => (f.mark g).u
  let right := installedCubicRight a f
  let r := fun (g : G) (ν : Fin 2) => (right g ν : Cov)
  let row := installedCubicRows a f
  let Q := fun g k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (row g k) : S)
  let inj := installedResidualInclusion a
  let Λ := fun i : G × Fin 2 => ((metricRowCoefficient metric C (mixedStressCovector j (u i.1) (r i.1 i.2))).comp inj).toLinearMap
  let held := fun (g : G) (v : rightAt W₀ C₀ (u g)) (z : I → Y) =>
    (materialShapeTables j metric C (dHeld z) e (u g) v (row g)).2
  let obs := physicalCubicObservation (materialCovectorBasis e) Q r β mask Λ A radius x dx
    (fun z i => held i.1 (right i.1 i.2) z)
  have hobs : ContDiff ℝ ∞ obs ∧ Function.Surjective (fderiv ℝ obs 0) :=
    installedCubicObservation_submersive a metric hm e hrows f A hrank T θ radius hR henergy dHeld hHeld
  obtain ⟨p,hp,hval,hmin⟩ := exists_simultaneous_physical_tables_at_fixed_values obs hobs.1.contDiffAt hobs.2 hU
  have hlead (g : G) : installedMaterialCubicMinors a metric e f (lead p) g := by
    have law := sphere_contractions_eq_leading_material_readings j metric C e u r row β mask inj dHeld A radius x dx p g
    let tab := fun ν => materialShapeTables j metric C (lead p) e (u g) (r g ν) (row g)
    let X₀ := columnsOfRealImag (tab 0).1 (tab 1).1
    let F₀ := columnsOfRealImag (tab 0).2 (tab 1).2
    change contractionReadings (fun ν μ => (obs p).2 (g,μ) ν) =
      (phaseCompatibilityMatrix X₀ F₀, phaseRowGram X₀ F₀) at law
    have hw := hmin g
    dsimp only at hw
    rw [law] at hw
    exact hw
  have hn : ∀ᶠ dC in 𝓝 (lead p), ∀ g : G, installedMaterialCubicMinors a metric e f dC g :=
    eventually_all.2 (fun g => (isOpen_installed_material_cubic_minors a metric e f g).mem_nhds (hlead g))
  let good : Set (X →L[ℝ] S →L[ℝ] F) := {dC | ∀ g : G, installedMaterialCubicMinors a metric e f dC g}
  have ball : ∃ η > 0, Metric.ball (lead p) η ⊆ good := by
    apply (Metric.mem_nhds_iff (x := lead p) (s := good)).mp
    with_unfolding_all exact hn
  obtain ⟨η,hη,hr⟩ := ball
  refine ⟨p,hp,hval,fun i => (hemispherePoint_mem (hR i) (henergy i) (p i).property).1,η,hη,?_⟩
  intro dC hclose
  apply @hr dC
  with_unfolding_all
    change dist dC (lead p) < η
    calc
      dist dC (lead p) = ‖dC - lead p‖ :=
        @dist_eq_norm (X →L[ℝ] S →L[ℝ] F) ContinuousLinearMap.toSeminormedAddCommGroup dC (lead p)
      _ < η := hclose

/-- The two elected physical determinants give exactly the symmetric rank
and three covectors required by the high-node material phase producer. -/
theorem installedMaterialCubicMinors.rank_and_readings (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ X) (f : InstalledGroupFrames a hC stress sign sheet β mask)
    (dC : X →L[ℝ] S →L[ℝ] F) (g : Fin (installedGroupCount n))
    (h : CriticalEmbedding.SignedPencils.P04.installedMaterialCubicMinors a metric e f dC g) :
    let tab := fun ν => materialShapeTables j metric C dC e (f.mark g).u
      (CriticalEmbedding.SignedPencils.P04.installedCubicRight a f g ν)
      (CriticalEmbedding.SignedPencils.P04.installedCubicRows a f g)
    let X₀ := columnsOfRealImag (tab 0).1 (tab 1).1
    let F₀ := columnsOfRealImag (tab 0).2 (tab 1).2
    9 ≤ ((phaseRowGram X₀ F₀).map Complex.re).rank ∧
      ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X₀ F₀ i v) :=
  HasPhysicalCubicMinors.election_inputs h

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.installed_metric_weak_reading
#print axioms CriticalEmbedding.SignedPencils.P04.installedCubicObservation_submersive
#print axioms CriticalEmbedding.SignedPencils.P04.elect_installed_cubic_velocities
#print axioms CriticalEmbedding.SignedPencils.P04.installedMaterialCubicMinors.rank_and_readings
