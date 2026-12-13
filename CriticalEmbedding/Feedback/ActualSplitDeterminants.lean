import CriticalEmbedding.Feedback.ActualSplitPhases

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredActualSplitDeterminantsRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section RegisteredRephaseDeterminant

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch01
open GlobalEmbedding.Upgrade GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 450000

variable {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ}
local notation "RephaseRow" => (Letter →₀ ℤ)

/-- The same chart columns are read on the chosen basis before and
after the phase change. -/
def registeredRephaseMatrix (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (inc : F →L[ℝ] S) (ξ : StrongDual ℝ X) : Matrix J J ℝ :=
  fun i l => coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S) (dual l) (inc (basis i))

theorem registered_rephase_matrix_det (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (inc : F →L[ℝ] S) (t : ℝ) (ξ : StrongDual ℝ X) :
    (registeredRephaseMatrix j dual basis inc (t • ξ)).det =
      t^(Fintype.card J) * (registeredRephaseMatrix j dual basis inc ξ).det := by
  have same : registeredRephaseMatrix j dual basis inc (t • ξ) =
      t • registeredRephaseMatrix j dual basis inc ξ := by
    ext i l
    change coordinatePencilOperator j (t • ξ) (ContinuousLinearMap.id ℝ S)
      (dual l) (inc (basis i)) =
      t * coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S) (dual l) (inc (basis i))
    rw [coordinatePencilOperator_apply,coordinatePencilOperator_apply,
      mixedStressCovector_apply,mixedStressCovector_apply] <;> rfl
  simp only [same,Matrix.det_smul,smul_eq_mul]

#print axioms registered_rephase_matrix_det

/-- At an ordinary anchor the original direction has a two-dimensional
right kernel. Every multiple, including both doubles and both signed
pair frequencies obtained by radial splitting, has zero determinant. -/
theorem registered_ordinary_radial_singular (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (ξ : StrongDual ℝ X) (ordinary : Module.finrank ℝ (mixedStressPencil j B ξ).ker = 2)
    (t : ℝ) :
    (materialGridCenterMatrix j dual basis B frame (t • ξ)).det = 0 := by
  have zero : (materialGridCenterMatrix j dual basis B frame ξ).det = 0 := by
    by_contra nonzero
    rw [materialGridCenterMatrix_eq_intrinsic] at nonzero
    have inv := integerFeedback_bijective_of_reading dual basis frame.symm.toContinuousLinearEquiv
      (normedMixedStressPencil j B ξ) nonzero
    have inj : Function.Injective (mixedStressPencil j B ξ) := by
      intro v w same
      apply inv.1
      ext a
      exact DFunLike.congr_fun same a
    have bot : (mixedStressPencil j B ξ).ker = ⊥ := LinearMap.ker_eq_bot.mpr inj
    rw [bot] at ordinary
    simpa using ordinary
  let inc := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have same (v : StrongDual ℝ X) : materialGridCenterMatrix j dual basis B frame v =
      registeredRephaseMatrix j dual basis inc v := by
    ext i l
    rfl
  rw [same] at zero
  rw [same,registered_rephase_matrix_det,zero,mul_zero]

#print axioms registered_ordinary_radial_singular

/-- The measured source's factor-two spectral premise is inconsistent
with a nominal direction on the ordinary ray of its own anchor. -/
theorem registered_ordinary_source_not_radial
    {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {book : MaterialGridKernelCosts} {N : ℕ}
    {o : L} {m : RephaseRow} {z : X} {r x Δ : ℝ}
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m z r x Δ)
    (positive : 0 < Δ) (ξ : StrongDual ℝ X)
    (ordinary : Module.finrank ℝ (mixedStressPencil j
      (physicalMaterialShapeRow j T.slope (T.G ∘ ((T.chart o).symm : X → M))
        source.frame source.strength z) ξ).ker = 2) (t : ℝ) :
    source.nominal ≠ t • ξ := by
  intro eq
  have tested := source.spectrum
  rw [eq,registered_ordinary_radial_singular j dual basis _ source.referenceBasis ξ ordinary t,
    abs_zero] at tested
  exact (not_le.mpr (mul_pos (by norm_num : (0:ℝ) < 2) positive)) tested

#print axioms registered_ordinary_source_not_radial

/-- Recover the full pre-buffer minor on the actual physical mask.
The source alone only tests the nominal center. The radius estimate
supplies the field of kernel frames on the mask. -/
theorem registered_carrier_measured_minor [DecidableEq L] (T : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (rates : MixedInverseRates) (book : MaterialGridKernelCosts)
    (N : ℕ) (m : RephaseRow) (x Δ : ℝ) (positive : 0 < Δ) (small : Δ ≤ 1)
    (mass : (∑ l ∈ m.support, |(m l:ℝ)|) ≤ 4)
    (size : materialGridRadius n b ≤ (book.spectralFraction j dual basis rates:ℝ)*Δ)
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m
      (nativeGridCenter (origins o) b idx) (materialGridRadius n b) x Δ) :
    ∃ P : MaterialWordPatch T j o F q,
      P.Measured dual basis (MaterialGridKernelCosts.rates basis rates) N m ∧
      P.exponent = x ∧ P.determinant = Δ ∧
      P.samples = physicalGridSourceBody T.atlas T.center T.scale origins b o idx ∧
      P.frame = source.frame ∧ P.strength = source.strength ∧
      P.kernel.inclusion (nativeGridCenter (origins o) b idx) =
        (physicalMaterialShapeRow j T.slope (T.G ∘ ((T.chart o).symm : X → M))
          source.frame source.strength (nativeGridCenter (origins o) b idx)).ker.subtypeL.comp
            source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      ∀ y ∈ P.samples, Δ ≤ (P.cell m P.domain).kernelDet j dual basis (T.amplitude^x) y := by
  obtain ⟨chart,_,columns,measured⟩ := materialGridCarrier_measured T origins b o idx j dual basis
    rates book N m x Δ positive small mass size source
  let P := materialKernelPatch T j o (nativeGridCenter (origins o) b idx) x Δ source.domain
    (physicalGridSourceBody T.atlas T.center T.scale origins b o idx) source.frame source.strength chart
  refine ⟨P,measured,rfl,rfl,rfl,rfl,rfl,columns,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,det,_⟩ := measured
  exact det

#print axioms registered_carrier_measured_minor

/-- Rephase only the material register. This copies the actual kernel
chart and mask, without manufacturing a new measurement or source. -/
def registeredRephasePatch {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L}
    (P : MaterialWordPatch T j o F q) (φ : Letter → M → ℝ) (ω : Letter → ℝ) (Δ : ℝ) :
    MaterialWordPatch (T.withMaterialPhases φ ω) j o F q :=
  ⟨P.exponent,Δ,P.domain,P.samples,P.body,P.frame,P.strength,P.center,P.kernel⟩

/-- This equality applies to a new difference direction as well as to
a radial rescaling. The old word can have several distinct letters. -/
theorem registered_rephase_kernelDet {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L}
    (P : MaterialWordPatch T j o F q) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (φ : Letter → M → ℝ) (ω : Letter → ℝ)
    (Δ : ℝ) (old fresh : RephaseRow) (w t : ℝ) (y : X) :
    let newT := T.withMaterialPhases φ ω
    forcingWordFrequency fresh (newT.phase o) (newT.wavelength o) w y =
        t • forcingWordFrequency old (T.phase o) (T.wavelength o) w y →
    ((registeredRephasePatch P φ ω Δ).cell fresh P.domain).kernelDet j dual basis w y =
      |t|^(Fintype.card J) * (P.cell old P.domain).kernelDet j dual basis w y := by
  intro newT eq
  let ξ := forcingWordFrequency old (T.phase o) (T.wavelength o) w y
  let η := forcingWordFrequency fresh (newT.phase o) (newT.wavelength o) w y
  change η = t • ξ at eq
  change |(registeredRephaseMatrix j dual basis (P.kernel.inclusion y) η).det| =
    |t|^(Fintype.card J) * |(registeredRephaseMatrix j dual basis (P.kernel.inclusion y) ξ).det|
  rw [eq,registered_rephase_matrix_det,abs_mul,abs_pow]

#print axioms registered_rephase_kernelDet

def registeredRadialPhases (base : Letter → M → ℝ) (k a b : Letter) (s : ℝ) : Letter → M → ℝ :=
  fun l => if l = a then (1+s) • base k else if l = b then (1-s) • base k else base l

def registeredRadialWaves (wave : Letter → ℝ) (k a b : Letter) : Letter → ℝ :=
  fun l => if l = a ∨ l = b then wave k else wave l

/-- All four signed frequencies on the same underlying physical cell.
The old normalization w is left arbitrary, so both physical bands work. -/
theorem registered_radial_pair_frequencies (T : Site)
    (base : Letter → M → ℝ) (wave : Letter → ℝ) (k a b : Letter) (apart : a ≠ b)
    (s w : ℝ) (o : L) (y : X) :
    let old := T.withMaterialPhases base wave
    let live := T.withMaterialPhases (registeredRadialPhases base k a b s) (registeredRadialWaves wave k a b)
    let unit := fun l : Letter => Finsupp.single l (1:ℤ)
    let ξ := forcingWordFrequency (unit k) (old.phase o) (old.wavelength o) w y
    let read := fun m => forcingWordFrequency m (live.phase o) (live.wavelength o) w y
    read (unit a - unit b) = (2*s) • ξ ∧
      read (unit a + unit b) = (2:ℝ) • ξ ∧
      read (unit a + unit a) = (2*(1+s)) • ξ ∧
      read (unit b + unit b) = (2*(1-s)) • ξ := by
  intro old live unit ξ read
  let sum : RephaseRow →+ StrongDual ℝ X :=
    { toFun := fun m => m.sum fun l t =>
        ((t:ℝ)*(w / live.wavelength o l)) • fderiv ℝ (live.phase o l) y
      map_zero' := by simp
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [add_mul,add_smul]) }
  have single (l : Letter) : sum (unit l) =
      (w / live.wavelength o l) • fderiv ℝ (live.phase o l) y := by simp [sum,unit]
  have start : ξ = (w / wave k) • fderiv ℝ (old.phase o k) y := by
    change (∑ l ∈ (Finsupp.single k (1:ℤ)).support,
      (((Finsupp.single k (1:ℤ)) l:ℝ)*(w / wave l)) • fderiv ℝ (old.phase o l) y) = _
    simp
  have scale (t : ℝ) : (w / wave k) • fderiv ℝ (t • old.phase o k) y = t • ξ := by
    rw [start,fderiv_const_smul_field,Pi.smul_apply,smul_comm]
  have ha : live.phase o a = (1+s) • old.phase o k := by
    funext z
    simp [live,old,MixedPhysicalSite.withMaterialPhases,registeredRadialPhases]
  have hb : live.phase o b = (1-s) • old.phase o k := by
    funext z
    simp [live,old,MixedPhysicalSite.withMaterialPhases,registeredRadialPhases,apart.symm]
  have wa : live.wavelength o a = wave k := by
    simp [live,MixedPhysicalSite.withMaterialPhases,registeredRadialWaves]
  have wb : live.wavelength o b = wave k := by
    simp [live,MixedPhysicalSite.withMaterialPhases,registeredRadialWaves]
  have left : sum (unit a) = (1+s) • ξ := by rw [single,ha,wa,scale]
  have right : sum (unit b) = (1-s) • ξ := by rw [single,hb,wb,scale]
  have toSum (m : RephaseRow) : read m = sum m := rfl
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [toSum,map_sub,map_add,left,right] <;> module

#print axioms registered_radial_pair_frequencies

/-- Apply the four exact frequencies to the very same patch, before
shrinking the domain or taking half the determinant for the inverse. -/
theorem registered_radial_pair_det (T : Site) (base : Letter → M → ℝ) (wave : Letter → ℝ)
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L}
    (P : MaterialWordPatch (T.withMaterialPhases base wave) j o F q)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (k a b : Letter) (apart : a ≠ b) (s w Δ : ℝ) (y : X) :
    let φ := registeredRadialPhases base k a b s
    let ω := registeredRadialWaves wave k a b
    let unit := fun l : Letter => Finsupp.single l (1:ℤ)
    let old := (P.cell (unit k) P.domain).kernelDet j dual basis w y
    let read := fun m => ((registeredRephasePatch P φ ω Δ).cell m P.domain).kernelDet j dual basis w y
    read (unit a - unit b) = |2*s|^(Fintype.card J)*old ∧
      read (unit a + unit b) = |(2:ℝ)|^(Fintype.card J)*old ∧
      read (unit a + unit a) = |2*(1+s)|^(Fintype.card J)*old ∧
      read (unit b + unit b) = |2*(1-s)|^(Fintype.card J)*old := by
  intro φ ω unit old read
  obtain ⟨minus,plus,high,low⟩ := registered_radial_pair_frequencies T base wave k a b apart s w o y
  exact ⟨registered_rephase_kernelDet P dual basis φ ω Δ (unit k) _ w (2*s) y minus,
    registered_rephase_kernelDet P dual basis φ ω Δ (unit k) _ w 2 y plus,
    registered_rephase_kernelDet P dual basis φ ω Δ (unit k) _ w (2*(1+s)) y high,
    registered_rephase_kernelDet P dual basis φ ω Δ (unit k) _ w (2*(1-s)) y low⟩

#print axioms registered_radial_pair_det

/-- The exact requested floor, in the units of the stage's determinant
price. For 0 ≤ s ≤ 1/2 it is the difference which costs the most. -/
theorem registered_radial_pair_floor (T : Site) (base : Letter → M → ℝ) (wave : Letter → ℝ)
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L} {r : ℕ}
    (P : MaterialWordPatch (T.withMaterialPhases base wave) j o F q)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (k a b : Letter) (apart : a ≠ b) (s : ℝ) (hs : 0 ≤ s) (small : s ≤ 1/2)
    (par : PhysicalFeedbackParameters n r) (prices : NativeGridSeedCosts) (i : Fin 3)
    {rates : MixedInverseRates} {N : ℕ}
    (paid : P.Measured dual basis rates N (Finsupp.single k (1:ℤ))) :
    let Δ := (2*s)^(Fintype.card J) * P.determinant
    let φ := registeredRadialPhases base k a b s
    let ω := registeredRadialWaves wave k a b
    let Q := registeredRephasePatch P φ ω Δ
    let unit := fun l : Letter => Finsupp.single l (1:ℤ)
    T.amplitude^par.detLoss / (prices.det i:ℝ) ≤ Δ →
    T.amplitude^par.detLoss ≤ (prices.det i:ℝ)*Q.determinant ∧
      0 < Q.determinant ∧ Q.determinant ≤ 1 ∧
      ∀ y ∈ Q.samples,
        let read := fun m => (Q.cell m Q.domain).kernelDet j dual basis (T.amplitude^Q.exponent) y
        Δ ≤ read (unit a - unit b) ∧ Δ ≤ read (unit a + unit b) ∧
          Δ ≤ read (unit a + unit a) ∧ Δ ≤ read (unit b + unit b) := by
  intro Δ φ ω Q unit floor
  have cost : 0 < (prices.det i:ℝ) := (prices.determinant i).property
  have debit : T.amplitude^par.detLoss ≤ (prices.det i:ℝ)*Δ :=
    ((div_le_iff₀ cost).mp floor).trans_eq (mul_comm _ _)
  have pos : 0 < Δ := (div_pos (Real.rpow_pos_of_pos T.positive _) cost).trans_le floor
  obtain ⟨_,_,_,_,oldPos,oldSmall,_,_,_,_,_,_,_,det,_⟩ := paid
  have two : 0 ≤ 2*s := by linarith only [hs]
  have cap : Δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ two (by linarith only [small]) (n:=Fintype.card J))
      oldPos.le).trans (by rw [one_mul]; exact oldSmall)
  refine ⟨debit,pos,cap,?_⟩
  intro y hy read
  let w := T.amplitude^P.exponent
  let old := (P.cell (unit k) P.domain).kernelDet j dual basis w y
  have good : P.determinant ≤ old := det y hy
  have keep (t : ℝ) (bound : 2*s ≤ t) : Δ ≤ |t|^(Fintype.card J)*old :=
    mul_le_mul (pow_le_pow_left₀ two (bound.trans (le_abs_self t)) _) good oldPos.le
      (pow_nonneg (abs_nonneg t) _)
  obtain ⟨minus,plus,high,low⟩ := registered_radial_pair_det T base wave P dual basis k a b apart s w Δ y
  exact ⟨(keep (2*s) le_rfl).trans_eq minus.symm,
    (keep 2 (by linarith only [small])).trans_eq plus.symm,
    (keep (2*(1+s)) (by linarith)).trans_eq high.symm,
    (keep (2*(1-s)) (by linarith only [small])).trans_eq low.symm⟩

#print axioms registered_radial_pair_floor

/-- Phase stability in a neighborhood of zero does not suffice for
a positive physical minor. This holds even with the true old minor in
place of the lower receipt, for any fixed state of positive dimension. -/
theorem registered_radial_small_fails [Nonempty J]
    {r : ℕ} (par : PhysicalFeedbackParameters n r) (prices : NativeGridSeedCosts) (i : Fin 3)
    {h₀ : ℝ} (positive : 0 < h₀) (old : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, |2*s|^(Fintype.card J)*old < h₀^par.detLoss/(prices.det i:ℝ) := by
  have cost : 0 < (prices.det i:ℝ) := (prices.determinant i).property
  have cont : Continuous (fun s : ℝ => |2*s|^(Fintype.card J)*old) := by fun_prop
  apply cont.continuousAt.tendsto.eventually_lt_const
  simp only [mul_zero,abs_zero,zero_pow (Fintype.card_pos.ne' : Fintype.card J ≠ 0),zero_mul]
  exact div_pos (Real.rpow_pos_of_pos positive _) cost

#print axioms registered_radial_small_fails

/-- The dimension assumption of the preceding obstruction holds
at every actual ordinary mark provided by the recursion material. -/
theorem registered_ordinary_material_radial
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : M → PacketTarget} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {N : NormalMeanChart S q f e σ} {z : X} {c : KernelAtlasChart N.row (N.row z).ker z}
    (raw : OrdinaryRecursionMaterial N c Z) (p : Z) (hp : p ∈ raw.domain)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (frame : (N.row (raw.center p)).ker ≃ₗᵢ[ℝ] F) (t : ℝ) :
    (materialGridCenterMatrix N.stress dual basis (N.row (raw.center p)) frame
      (t • raw.frequency p)).det = 0 :=
  registered_ordinary_radial_singular N.stress dual basis _ frame _ (raw.ordinary p hp) t

#print axioms registered_ordinary_material_radial

/-- A direction built from a previously measured mixed word. Its
differential uses the same wavelength factors as the old inverse. -/
def registeredWordDirection (base : Letter → M → ℝ) (wave : Letter → ℝ)
    (m : RephaseRow) (w : ℝ) : M → ℝ :=
  fun p => ∑ l ∈ m.support, ((m l:ℝ)*(w / wave l)) • base l p

theorem registered_direction_of_measured_word (T : Site)
    (base : Letter → M → ℝ) (wave : Letter → ℝ)
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L}
    {P : MaterialWordPatch (T.withMaterialPhases base wave) j o F q}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {N : ℕ} {m : RephaseRow}
    (paid : P.Measured dual basis rates N m) (w : ℝ) (y : X) (hy : y ∈ P.samples) :
    let old := T.withMaterialPhases base wave
    fderiv ℝ (registeredWordDirection base wave m w ∘ ((T.chart o).symm : X → M)) y =
      forcingWordFrequency m (old.phase o) (old.wavelength o) w y := by
  intro old
  obtain ⟨op,inside,_,_,_,_,_,_,phase,_⟩ := paid
  have diff (l : Letter) (hl : l ∈ m.support) : DifferentiableAt ℝ (old.phase o l) y :=
    ((phase l hl).contDiffAt (op.mem_nhds (inside hy))).differentiableAt (by simp)
  let r := fun l => (m l:ℝ)*(w / wave l)
  change fderiv ℝ (fun z => ∑ l ∈ m.support, r l • old.phase o l z) y =
    ∑ l ∈ m.support, r l • fderiv ℝ (old.phase o l) y
  exact (HasFDerivAt.fun_sum (u:=m.support)
    (fun l hl => (diff l hl).hasFDerivAt.const_smul (r l))).fderiv

#print axioms registered_direction_of_measured_word

/-- This transfers only the actual determinant and price inequalities.
The shifted phase and shape jets are separate obligations of Measured. -/
theorem registered_direction_transfer_det
    {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L} {r : ℕ}
    {P : MaterialWordPatch T j o F q}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {N : ℕ} {old : RephaseRow}
    (paid : P.Measured dual basis rates N old)
    (par : PhysicalFeedbackParameters n r) (prices : NativeGridSeedCosts) (i : Fin 3)
    (φ : Letter → M → ℝ) (ω : Letter → ℝ) (fresh : RephaseRow) (t : ℝ) :
    let w := T.amplitude^P.exponent
    let newT := T.withMaterialPhases φ ω
    let Δ := |t|^(Fintype.card J)*P.determinant
    let Q := registeredRephasePatch P φ ω Δ
    (T.amplitude^par.detLoss ≤ (prices.det i:ℝ)*Q.determinant ↔
      T.amplitude^par.detLoss/(prices.det i:ℝ) ≤ Δ) ∧
    ∀ y ∈ Q.samples, forcingWordFrequency fresh (newT.phase o) (newT.wavelength o) w y =
        t • forcingWordFrequency old (T.phase o) (T.wavelength o) w y →
      Q.determinant ≤ (Q.cell fresh Q.domain).kernelDet j dual basis w y := by
  intro w newT Δ Q
  have cost : 0 < (prices.det i:ℝ) := (prices.determinant i).property
  refine ⟨?_,?_⟩
  · change (_ ≤ (prices.det i:ℝ)*Δ) ↔ _
    rw [div_le_iff₀ cost,mul_comm Δ]
  intro y hy eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,det,_⟩ := paid
  exact (mul_le_mul_of_nonneg_left (det y hy) (pow_nonneg (abs_nonneg t) (Fintype.card J))).trans_eq
    (registered_rephase_kernelDet P dual basis φ ω Δ old fresh w t y eq).symm

#print axioms registered_direction_transfer_det

end RegisteredRephaseDeterminant

section RegisteredAffineRay
open CriticalEmbedding.NewBatch07.Sublevel
open MeasureTheory Set
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

/-- The actual leading coefficient on a fixed kernel is the determinant
of the perturbing matrix. The original matrix may be singular. -/
theorem registered_affine_det_polynomial (A B : Matrix J J ℝ) (hB : B.det ≠ 0) :
    ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = Fintype.card J ∧
      ∀ t : ℝ, (A + t • B).det = B.det * p.eval t := by
  have unit : IsUnit B := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hB)
  obtain ⟨U,rfl⟩ := unit
  let K := -((↑(U⁻¹) : Matrix J J ℝ)*A)
  refine ⟨K.charpoly,K.charpoly_monic,by simp,fun t => ?_⟩
  have scalar : Matrix.scalar J t = t • (1 : Matrix J J ℝ) := by
    ext i l
    by_cases h : i = l <;> simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,h]
  have factor : (U : Matrix J J ℝ) * (Matrix.scalar J t - K) =
      A + t • (U : Matrix J J ℝ) := by
    simp only [K,scalar,sub_neg_eq_add,mul_add,mul_smul_comm,mul_one,← mul_assoc,
      Units.mul_inv,one_mul] <;> exact add_comm _ _
  rw [← factor,Matrix.det_mul,Matrix.eval_charpoly]

#print axioms registered_affine_det_polynomial

/-- For a family of m matrices on a radius R, reserve less than
R / (2*(m+1)) of bad length per member. -/
def registeredRayShare (d m : ℕ) (R : ℝ) : ℝ :=
  (R / (2*((m:ℝ)+1)))^d / (2*coefficientLengthConstant d R)

theorem registered_ray_share_pos (d m : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < registeredRayShare d m R :=
  div_pos (pow_pos (div_pos hR (by positivity)) _)
    (mul_pos (by norm_num) (coefficientLengthConstant_pos d hR.le))

/-- One offset works for every matrix in the family, and it stays inside
a prescribed small open interval. The bound uses only the dimension,
the family size, the interval radius and the individual leading minors. -/
theorem registered_affine_det_family (A B : I → Matrix J J ℝ) (regular : ∀ i, (B i).det ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ t : ℝ, R/2 < t ∧ t < R ∧ ∀ i,
      registeredRayShare (Fintype.card J) (Fintype.card I) R * |(B i).det| <
        |(A i + t • B i).det| := by
  classical
  let d := Fintype.card J
  let m := Fintype.card I
  let length := R / (2*((m:ℝ)+1))
  let C := coefficientLengthConstant d R
  let s := registeredRayShare d m R
  have hp : 0 < length := div_pos hR (by positivity)
  have cp : 0 < C := coefficientLengthConstant_pos d hR.le
  have sp : 0 < s := registered_ray_share_pos d m hR
  let bad := fun i : I => {t : ℝ | t ∈ Ioo (R/2) R ∧ |(A i+t • B i).det| ≤ s * |(B i).det|}
  have short (i : I) : volume (bad i) ≤ ENNReal.ofReal length := by
    obtain ⟨p,monic,degree,read⟩ := registered_affine_det_polynomial (A i) (B i) (regular i)
    have deg : p.natDegree = d := degree
    have top : p.coeff d = 1 := by rw [← deg]; exact monic.coeff_natDegree
    by_contra! long
    have bound : length^d * |p.coeff d| ≤ C*s := by
      apply length_pow_mul_abs_poly_coeff_le p deg.le hR.le hp sp.le long.le
      intro t ht
      refine ⟨(abs_of_pos ((half_pos hR).trans ht.1.1)).le.trans ht.1.2.le,?_⟩
      have value := ht.2
      rw [read,abs_mul,mul_comm s] at value
      exact le_of_mul_le_mul_left value (abs_pos.mpr (regular i))
    rw [top,abs_one,mul_one] at bound
    have half : C*s = length^d/2 := by
      change C*(length^d/(2*C)) = _
      field_simp
    rw [half] at bound
    linarith only [bound,pow_pos hp d]
  have room : (m:ℝ)*length < R - R/2 := by
    dsimp only [length]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2*((m:ℝ)+1))).mpr
    linarith only [hR]
  have small : volume (⋃ i, bad i) < volume (Ioo (R/2) R) := by
    calc
      _ ≤ ∑ i, volume (bad i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : I, ENNReal.ofReal length := Finset.sum_le_sum (fun i _ => short i)
      _ = ENNReal.ofReal ((m:ℝ)*length) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : I) _ => hp.le)]
        simp [m]
      _ < _ := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hR])).mpr room
  have missed : ¬ Ioo (R/2) R ⊆ ⋃ i, bad i := fun all => (not_le.mpr small) (measure_mono all)
  obtain ⟨t,ht,good⟩ := Set.not_subset.mp missed
  refine ⟨t,ht.1,ht.2,?_⟩
  intro i
  exact lt_of_not_ge fun weak => good (Set.mem_iUnion.mpr ⟨i,ht,weak⟩)

#print axioms registered_affine_det_family

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem registered_rephase_matrix_affine (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (inc : F →L[ℝ] S) (ξ η : StrongDual ℝ X) (t : ℝ) :
    registeredRephaseMatrix j dual basis inc (ξ + t • η) =
      registeredRephaseMatrix j dual basis inc ξ + t • registeredRephaseMatrix j dual basis inc η := by
  ext i l
  change coordinatePencilOperator j (ξ + t • η) (ContinuousLinearMap.id ℝ S)
      (dual l) (inc (basis i)) =
    coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S) (dual l) (inc (basis i)) +
      t * coordinatePencilOperator j η (ContinuousLinearMap.id ℝ S) (dual l) (inc (basis i))
  simp only [coordinatePencilOperator_apply,mixedStressCovector_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- One unperturbed slot and one slot displaced by t times a regular
mixed direction. A common t works for the difference, sum, and moving
double at every member of the finite family. The unchanged double stays
on the original ray. The family may include different kernel frames. -/
theorem registered_asymmetric_finite_det (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (inc : I → F →L[ℝ] S) (ξ η : I → StrongDual ℝ X) {R : ℝ} (hR : 0 < R) :
    let read := fun i => registeredRephaseMatrix j dual basis (inc i)
    let d := Fintype.card J
    let s := registeredRayShare d (Fintype.card (I × Bool)) R
    (∀ i, (read i (η i)).det ≠ 0) →
    ∃ t : ℝ, R/2 < t ∧ t < R ∧ ∀ i,
      let g := |(read i (η i)).det|
      (R/2)^d*g ≤ |(read i (t • η i)).det| ∧
        s*g < |(read i ((2:ℝ) • ξ i + t • η i)).det| ∧
        (2:ℝ)^d*(s*g) < |(read i ((2:ℝ) • (ξ i + t • η i))).det| := by
  intro read d s regular
  let offset := fun i (b : Bool) => if b then (2:ℝ) • ξ i else ξ i
  let A := fun x : I × Bool => read x.1 (offset x.1 x.2)
  let B := fun x : I × Bool => read x.1 (η x.1)
  obtain ⟨t,left,right,all⟩ := registered_affine_det_family A B (fun x => regular x.1) hR
  refine ⟨t,left,right,?_⟩
  intro i g
  have affine (b : Bool) : s*g < |(read i (offset i b + t • η i)).det| := by
    dsimp only [read]
    rw [registered_rephase_matrix_affine]
    exact all (i,b)
  have scaled (a : ℝ) (ha : 0 ≤ a) (v : StrongDual ℝ X) :
      |(read i (a • v)).det| = a^d * |(read i v).det| := by
    dsimp only [read,d]
    rw [registered_rephase_matrix_det,abs_mul,abs_pow,abs_of_nonneg ha]
  refine ⟨?_,affine true,?_⟩
  · rw [scaled t ((half_pos hR).trans left).le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hR).le left.le d) (abs_nonneg _)
  · rw [scaled 2 (by norm_num)]
    exact mul_lt_mul_of_pos_left (affine false) (by positivity)

#print axioms registered_rephase_matrix_affine
#print axioms registered_asymmetric_finite_det

end RegisteredAffineRay

section RegisteredRawRay
open CriticalEmbedding.Convergence
set_option maxHeartbeats 44000000
set_option backward.isDefEq.respectTransparency false

/-- At finitely many points of already purchased mixed words, take the
perturbation from the actual normalized frequency of each such word.
The inputs are the buffered word and price projections kept by the
material election. No independent choice of a regular matrix is needed. -/
theorem registered_asymmetric_raw_det
    {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q r : ℕ}
    (T : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (rates : MixedInverseRates) (N : ℕ)
    (par : PhysicalFeedbackParameters n r) (prices : NativeGridSeedCosts) (grade : Fin 3)
    (D : I → MixedIntegerWord Letter L S F n q) (origin : I → L) (point : I → X)
    (paid : ∀ i, rates.words j dual basis
      ({(D i).blank with seed := 1} : MixedIntegerWord Letter L S F n q)
      (T.chart (origin i)) T.G T.slope T.amplitude N)
    (floor : ∀ i, T.amplitude^par.detLoss ≤ (prices.det grade:ℝ)*(D i).determinant)
    (seen : ∀ i, point i ∈ (D i).domain) (ξ : I → StrongDual ℝ X) {R : ℝ} (hR : 0 < R) :
    let inc := fun i => (D i).kernel.inclusion (point i)
    let η := fun i => (D i).xi (T.amplitude^(D i).exponent) (point i)
    let minor := fun i v => |(registeredRephaseMatrix j dual basis (inc i) v).det|
    let d := Fintype.card J
    let s := registeredRayShare d (Fintype.card (I × Bool)) R
    ∃ t : ℝ, R/2 < t ∧ t < R ∧ ∀ i,
      (R/2)^d*(D i).determinant ≤ minor i (t • η i) ∧
      s*(D i).determinant < minor i ((2:ℝ) • ξ i + t • η i) ∧
      (2:ℝ)^d*(s*(D i).determinant) < minor i ((2:ℝ) • (ξ i + t • η i)) := by
  intro inc η minor d s
  have bound (i : I) : (D i).determinant ≤ minor i (η i) := (paid i).det (point i) (seen i)
  have regular (i : I) : (registeredRephaseMatrix j dual basis (inc i) (η i)).det ≠ 0 := by
    have pos : 0 < (D i).determinant := pos_of_mul_pos_right
      ((Real.rpow_pos_of_pos T.positive _).trans_le (floor i)) (prices.det grade).property
    exact abs_pos.mp (pos.trans_le (bound i))
  obtain ⟨t,left,right,good⟩ := registered_asymmetric_finite_det j dual basis inc ξ η hR regular
  have sp : 0 < s := registered_ray_share_pos d _ hR
  refine ⟨t,left,right,?_⟩
  intro i
  have low := mul_le_mul_of_nonneg_left (bound i) sp.le
  exact ⟨(mul_le_mul_of_nonneg_left (bound i) (pow_nonneg (half_pos hR).le d)).trans (good i).1,
    low.trans_lt (good i).2.1,
    (mul_le_mul_of_nonneg_left low (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) d)).trans_lt (good i).2.2⟩

#print axioms registered_asymmetric_raw_det

end RegisteredRawRay

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
