import CriticalEmbedding.SignedPencils.P03.MaterialInstalledGroupPatch
import CriticalEmbedding.SignedPencils.P03.OriginalMeasuredSignedGroups
import CriticalEmbedding.SignedPencils.P04.RegisteredMaterialStack

/-!
# Signed group election on a registered physical stack

Both blocks are projections of the same registered primitive columns. The
supported compression is the residual block in a frame of the entire held
kernel. Conjugating back by that frame recovers the actual residual on
all held stresses. The patch and every physical group are then installed
on the full registered shape at the same raw parameter and material mark.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule MeasureTheory SignedPencilScratch GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Convergence
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff MeasureTheory Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n q m s v d p : ℕ} {S F Y Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- The inputs of the physical column formula at one material mark. -/
structure RegisteredMaterialGroupData (Reg Lab Donor Copy F Y : Type*) (n q m s v d p : ℕ)
    [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  window : Window Reg Lab Donor Copy n d p
  old : OldFrame n p q
  rows : OrdinaryFramePosition old → Fin m
  slots : Fin m → Fin s
  primal : Basis (Fin n) ℝ (Eu n)
  coefficients : Eu n → Matrix (Fin n) (Fin v) ℝ
  first : Fin s → Fin v → ℝ
  point : Eu n
  output : Eu q →L[ℝ] F
  split : F ≃ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y)

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Cov" => StrongDual ℝ (Eu n)

namespace RegisteredMaterialGroupData

variable (A : RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p)

def stack : PencilStressCoordinates n →ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y) :=
  A.split.toLinearMap.comp (registeredMaterialStack A.output
    (registeredMaterialColumn A.window A.old A.rows A.slots A.primal A.coefficients A.first A.point))

def held : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ) :=
  let s : PencilStressCoordinates n →ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y) := A.stack
  (LinearMap.fst ℝ (Fin (verticalSlotCount n) → ℝ) Y).comp s

def residual : PencilStressCoordinates n →ₗ[ℝ] Y :=
  let s : PencilStressCoordinates n →ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y) := A.stack
  (LinearMap.snd ℝ (Fin (verticalSlotCount n) → ℝ) Y).comp s

def full (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) : S →L[ℝ] F :=
  A.output.comp (registeredReferenceShape j A.window A.old A.rows A.slots A.primal A.coefficients A.first A.point)

/-- The comparison on every surviving tensor follows from the registered
polarized tensor identity on the original physical basis. -/
theorem installed (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ a : InstalledPencilRows j (A.full j) (terminalCovectorBasis A.primal) A.held A.residual,
      a.source=registeredStressCoordinates A.primal j ∧ a.target=A.split ∧ a.heldTensorEntries :=
  exists_registered_material_stack j A.window A.old A.rows A.slots A.primal A.coefficients A.first
    A.point A.output A.split

end RegisteredMaterialGroupData

section Compression

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Compress precisely the registered residual, without an independent
choice of residual variation on the supported frame. -/
def registeredResidualCompression (A : Data) (J : Z →L[ℝ] PencilStressCoordinates n) : Z →L[ℝ] Y :=
  A.residual.toContinuousLinearMap.comp J

theorem registeredResidualCompression_on_held (A : Data) (J : Z →L[ℝ] PencilStressCoordinates n)
    (hJ : J.range=A.held.ker) (hi : Function.Injective J) :
    (registeredResidualCompression A J).toLinearMap.comp
        (measuredStressCoefficientFrame A.held J hJ hi).symm.toLinearMap =
      A.residual.domRestrict A.held.ker := by
  let e := measuredStressCoefficientFrame A.held J hJ hi
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  change A.residual (J (e.symm (e z)))=A.residual (e z : PencilStressCoordinates n)
  rw [e.symm_apply_apply] <;> rfl

private theorem registered_stress_cardinality (n : ℕ) :
    (n+1).choose 2 = verticalSlotCount n+(n+(n-1)) := by
  rw [← fundedSlots_eq_vertical]
  cases n with
  | zero => simp
  | succ n =>
    have h₁ : (n+1).choose 2=n+n.choose 2 := by rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right]
    have h₂ : (n+1+1).choose 2=(n+1)+(n+1).choose 2 := by
      rw [Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right]
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
    omega

/-- A complete injective supported frame of the prescribed dimension
forces the original registered held block to be onto. -/
theorem registered_held_onto (A : Data) (J : Z →L[ℝ] PencilStressCoordinates n)
    (hJ : J.range=A.held.ker) (hi : Function.Injective J) (hZ : finrank ℝ Z=n+(n-1)) :
    Function.Surjective A.held := by
  have hk := (measuredStressCoefficientFrame A.held J hJ hi).finrank_eq
  have hd := A.held.finrank_range_add_finrank_ker
  have hs := registered_stress_cardinality n
  have hcod : finrank ℝ (Fin (verticalSlotCount n) → ℝ)=verticalSlotCount n := Module.finrank_fin_fun ℝ
  change finrank ℝ A.held.range+finrank ℝ A.held.ker=finrank ℝ (Fin ((n+1).choose 2) → ℝ) at hd
  rw [Module.finrank_fin_fun] at hd
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

end Compression

variable {I : Type*} [Fintype I]

/-- The pointwise conclusion records exactly the remaining measured label
and stress conditions. The installation, surjectivity of the full shape,
both physical ranks and the common projective image are produced. -/
def RegisteredMaterialGroupConclusion (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (β : I → Cov) (mask : I → ℝ) (J b e l : ℕ) : Prop :=
  let basis := terminalCovectorBasis A.primal
  let W := measuredHeldForms basis A.held
  let residualMap := measuredHeldResidual basis A.held (A.residual.domRestrict A.held.ker)
  let V := span ℝ (range β)
  n/20-1≤finrank ℝ V → finrank ℝ V≤l →
  (∀ L : Finset I, L.card=b → span ℝ (measuredTerminalLabel β '' (L : Set I))=⊤) →
  e+b≤(Finset.univ.filter (fun i => mask i≠0)).card+1 →
  (∀ L : Finset I, L.card=e → (∀ i∈L, mask i≠0) →
    span ℝ (heldCubicSquare W V (measuredTerminalLabel β) mask '' (L : Set I))=⊤) →
  (∀ x : Cov, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+J) →
  (∀ x y : Cov, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J) →
  (∀ τ : residualMap.ker, τ≠0 → 97*n/100≤finrank ℝ (kernelForm W residualMap τ).range) →
  ∃ a : InstalledPencilRows j (A.full j) basis A.held A.residual,
    a.source=registeredStressCoordinates A.primal j ∧ a.target=A.split ∧ a.heldTensorEntries ∧
    ∃ hC : Function.Surjective (A.full j), ∀ (τ : (A.full j).ker) (sign : ℝ),
      n/9≤signedInertiaIndex ((physicalStressBilinear j (A.full j) τ).toQuadraticMap) sign →
      ∃ (plane : Submodule ℝ Cov) (ell : StrongDual ℝ Cov) (pole : Cov)
        (patch : InstalledGroupChart j (A.full j) τ sign plane ell pole)
        (groups : InstalledGroupFrames a hC τ sign patch.carrier β mask),
        finrank ℝ plane=n/9 ∧ AnalyticOnNhd ℝ patch.φ patch.U ∧ ∀ g, (groups.mark g).u∈patch.carrier

set_option maxHeartbeats 800000 in
/-- Transport the entire elected sheet while the three linear maps are
still arbitrary. This avoids unfolding the material column formula while
changing the carrier of a dependent family of installed frames. -/
private theorem registered_frames_on_elected_sheet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {basis : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y}
    (a : InstalledPencilRows j C basis B R) (hC : Function.Surjective C) (hrows : a.heldTensorEntries)
    {τ : C.ker} {sign : ℝ} {bad : Set (StrongDual ℝ X)}
    {β : I → StrongDual ℝ X} {mask : I → ℝ}
    (H : MaterialSignedGroupPatch (measuredHeldForms basis B)
      (measuredHeldResidual basis B (R.domRestrict B.ker)) (a.group_surjective hC)
      (a.groupKernel τ) sign bad β mask 96 (installedGroupCount n) (n/9)) :
    ∃ (plane : Submodule ℝ (StrongDual ℝ X)) (ell : StrongDual ℝ (StrongDual ℝ X)) (pole : StrongDual ℝ X)
      (patch : InstalledGroupChart j C τ sign plane ell pole)
      (groups : InstalledGroupFrames a hC τ sign patch.carrier β mask),
      finrank ℝ plane=n/9 ∧ AnalyticOnNhd ℝ patch.φ patch.U ∧ ∀ g, (groups.mark g).u∈patch.carrier := by
  classical
  obtain ⟨y,hy,patch,f,hon,heq,han,hmarks⟩ := material_installed_group_patch a hC hrows H
  have groups : Nonempty (InstalledGroupFrames a hC τ sign patch.carrier β mask) := by
    rw [heq]
    exact ⟨f⟩
  obtain ⟨g⟩ := groups
  exact ⟨H.plane,H.chart.ell.toContinuousLinearMap,H.chart.φ y,patch,g,H.planeDimension,han,
    fun i => (g.mark i).onSheet⟩
set_option maxHeartbeats 800000 in
/-- Install the original measured signed-patch election on the full
registered table. There is no separate full-rank or tensor-entry test. -/
theorem registered_groups_of_measured_patch (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (β : I → Cov) (mask : I → ℝ) (J b e l : ℕ) (hB : Function.Surjective A.held)
    (h : measuredSignedPatchConclusion (measuredHeldForms (terminalCovectorBasis A.primal) A.held)
      (measuredHeldResidual (terminalCovectorBasis A.primal) A.held (A.residual.domRestrict A.held.ker))
      β mask n J b e l) : RegisteredMaterialGroupConclusion A j β mask J b e l := by
  classical
  let basis := terminalCovectorBasis A.primal
  let W := measuredHeldForms basis A.held
  let residualMap := measuredHeldResidual basis A.held (A.residual.domRestrict A.held.ker)
  intro hlow hu hgen hcard herase hone htwo hrank
  obtain ⟨hD,hm⟩ := h hlow hu hgen hcard herase hone htwo hrank
  obtain ⟨a,hsource,htarget,hrows⟩ := A.installed j
  have hR : Function.Surjective (A.residual.domRestrict A.held.ker) := by
    intro t
    obtain ⟨v,hv⟩ := hD t
    obtain ⟨z,rfl⟩ := (measuredHeldEquiv (terminalCovectorBasis A.primal) A.held).surjective v
    rw [measuredHeldResidual_apply] at hv
    exact ⟨z,hv⟩
  let hC := a.surjective_iff.mpr ⟨hB,hR⟩
  refine ⟨a,hsource,htarget,hrows,hC,?_⟩
  intro τ sign hinertia
  have hactual : n/9≤signedInertiaIndex (materialStressQuadratic W residualMap (a.groupKernel τ)) sign := by
    rw [materialStressQuadratic,a.groupForm]
    exact hinertia
  obtain ⟨H⟩ := hm (a.groupKernel τ) sign hactual
  exact registered_frames_on_elected_sheet a hC hrows (τ := τ) (sign := sign)
    (β := β) (mask := mask) H

section Election

variable {Z V M : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

/-- The common-raw election specialized to the registered two-block table.
All rank-chart derivatives here concern the residual computed from that
physical stack, with its actual second readings. At each admitted mark
only the original frame tests remain, and the stress and sign are chosen
after the common parameter. -/
theorem ae_registered_material_group_patches {raw J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n)
    (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (anchor : Z →L[ℝ] Y) (hanchor : Function.Surjective anchor)
    (A : RealChartSpace raw × M → Data)
    (frame : M × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : M × V → Cov →L[ℝ] (Fin n → ℝ))
    (β : M × V → I → Cov) (mask : M × V → I → ℝ) (second : RealChartSpace raw × M → V)
    (hZ : finrank ℝ Z=n+(n-1)) (hY : finrank ℝ Y=n-1) (hmarks : finrank ℝ M≤n+1+n/20)
    (O : Set (M × V)) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O) (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace raw × M)) (hΩ : IsOpen Ω) (hl : l≤n/20) :
    let C := fun z : RealChartSpace raw × M => registeredResidualCompression (A z) (frame (z.2,second z))
    (∀ z∈Ω, (supportedKernelRightBlock (supportedRankKernelChartOperator anchor hanchor (C z))).IsInvertible) →
    ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor hanchor (C z),second z)) Ω →
    (∀ z∈Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor hanchor (C (q,z.2)),second (q,z.2))) z.1)) →
    ∀ᵐ q₀ : RealChartSpace raw, ∀ m₀ : M, (q₀,m₀)∈Ω →
      let z := (q₀,m₀)
      let s₀ := (m₀,second z)
      s₀∈O → read s₀=(terminalCovectorBasis (A z).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      (frame s₀).range=(A z).held.ker → Function.Injective (frame s₀) →
      RegisteredMaterialGroupConclusion (A z) j (β s₀) (mask s₀) J b e l := by
  classical
  intro C hpivot hΨ hraw
  have hX : finrank ℝ Cov=n := installed_cotangent_finrank
    (terminalCovectorBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
  have hall := ae_original_measured_signed_group_patches (b := b) (e := e) c hc hn hJ anchor
    hanchor frame read β mask hX hZ hY hmarks O hO hf hr hβ hmask Ω hΩ C second hpivot hΨ hraw hl
  filter_upwards [hall] with q₀ hq
  intro m₀ hm
  dsimp only
  intro hs hread hframe hinj
  let z := (q₀,m₀)
  let s₀ := (m₀,second z)
  let row := A z
  let basis := terminalCovectorBasis row.primal
  have h := hq m₀ hm hs basis row.held hread hframe hinj
  have heq := registeredResidualCompression_on_held row (frame s₀) hframe hinj
  change measuredSignedPatchConclusion (measuredHeldForms basis row.held)
    (measuredHeldResidual basis row.held ((registeredResidualCompression row (frame s₀)).toLinearMap.comp
      (measuredStressCoefficientFrame row.held (frame s₀) hframe hinj).symm.toLinearMap))
    (β s₀) (mask s₀) n J b e l at h
  rw [heq] at h
  exact registered_groups_of_measured_patch row j (β s₀) (mask s₀) J b e l
    (registered_held_onto row (frame s₀) hframe hinj hZ) h

end Election

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.registeredResidualCompression_on_held
#print axioms CriticalEmbedding.SignedPencils.P03.registered_held_onto
#print axioms CriticalEmbedding.SignedPencils.P03.ae_registered_material_group_patches
