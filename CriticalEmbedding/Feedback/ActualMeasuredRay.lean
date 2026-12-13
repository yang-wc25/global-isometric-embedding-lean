import CriticalEmbedding.Feedback.ActualSplitDeterminants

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
@[reducible] private local instance (priority := 2500) registeredActualMeasuredRayRiemannianENorm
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

section RegisteredMeasuredRay

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch01
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 22000

variable {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {o : L}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {N : ℕ}
local notation "RayRow" => (Letter →₀ ℤ)

/-- Move just the first copy along the physical phase of a measured
mixed word. Both copies have the wavelength of the chosen old slot. -/
def registeredRayPhase (base : Letter → M → ℝ) (wave : Letter → ℝ)
    (m : RayRow) (k a b : Letter) (t : ℝ) : Letter → M → ℝ :=
  fun l => if l = a then base k + t • registeredWordDirection base wave m (wave k)
    else if l = b then base k else base l

def registeredRayWord (a b : Letter) (r : Fin 3) : RayRow :=
  let A := Finsupp.single a (1:ℤ)
  let B := Finsupp.single b (1:ℤ)
  ![A-B,A+B,A+A] r

def registeredRayVector (ξ η : StrongDual ℝ X) (t : ℝ) (r : Fin 3) : StrongDual ℝ X :=
  ![t • η,(2:ℝ) • ξ + t • η,(2:ℝ) • (ξ + t • η)] r

theorem registered_ray_word_letters (a b : Letter) (r : Fin 3) {l : Letter}
    (hl : l ∈ (registeredRayWord a b r).support) : l = a ∨ l = b := by
  by_contra miss
  have ha : a ≠ l := fun eq => miss (Or.inl eq.symm)
  have hb : b ≠ l := fun eq => miss (Or.inr eq.symm)
  have ne := Finsupp.mem_support_iff.mp hl
  fin_cases r <;> simp [registeredRayWord,Finsupp.single_apply,ha,hb,ha.symm,hb.symm] at ne

#print axioms registered_ray_word_letters

variable (site : Site) (base : Letter → M → ℝ) (wave : Letter → ℝ)
    {P : MaterialWordPatch (site.withMaterialPhases base wave) j o F q}
    {m : RayRow}

/-- In common w units the derivative of the inserted mixed phase is
the old measured frequency. The low-copy phase is unchanged. -/
theorem registered_measured_ray_frequencies
    (paid : P.Measured dual basis rates N m) (k a b : Letter) (hk : k ∈ m.support)
    (apart : a ≠ b) (t : ℝ) (y : X) (hy : y ∈ P.samples) :
    let old := site.withMaterialPhases base wave
    let live := site.withMaterialPhases (registeredRayPhase base wave m k a b t)
      (registeredRadialWaves wave k a b)
    let w := site.amplitude^P.exponent
    let ξ := (w / wave k) • fderiv ℝ (old.phase o k) y
    let η := forcingWordFrequency m (old.phase o) (old.wavelength o) w y
    ∀ r : Fin 3, forcingWordFrequency (registeredRayWord a b r)
      (live.phase o) (live.wavelength o) w y = registeredRayVector ξ η t r := by
  intro old live w ξ η
  let direction := registeredWordDirection base wave m (wave k) ∘ ((site.chart o).symm : X → M)
  have derivative : fderiv ℝ direction y =
      forcingWordFrequency m (old.phase o) (old.wavelength o) (wave k) y :=
    registered_direction_of_measured_word site base wave paid (wave k) y hy
  obtain ⟨op,inside,_,_,_,_,_,_,phase,_,fast,_⟩ := paid
  have wavePos : 0 < wave k := (Real.rpow_pos_of_pos site.positive P.exponent).trans_le (fast k hk)
  have normalized : (w / wave k) • fderiv ℝ direction y = η := by
    rw [derivative]
    exact (materialSignedReading_change_units m wavePos.ne' w (old.wavelength o)
      (fun l => fderiv ℝ (old.phase o l) y)).symm
  have dirSmooth : ContDiffOn ℝ ∞ direction P.domain := by
    change ContDiffOn ℝ ∞ (fun z => ∑ l ∈ m.support,
      ((m l:ℝ)*(wave k / wave l)) • old.phase o l z) P.domain
    apply ContDiffOn.sum
    exact fun l hl => (phase l hl).const_smul _
  have df := (dirSmooth.contDiffAt (op.mem_nhds (inside hy))).differentiableAt (by simp)
  have db := ((phase k hk).contDiffAt (op.mem_nhds (inside hy))).differentiableAt (by simp)
  have left : live.phase o a = old.phase o k + t • direction := by
    funext z
    simp [live,old,MixedPhysicalSite.withMaterialPhases,registeredRayPhase,direction]
  have right : live.phase o b = old.phase o k := by
    funext z
    simp [live,old,MixedPhysicalSite.withMaterialPhases,registeredRayPhase,apart.symm]
  have wa : live.wavelength o a = wave k := by
    simp [live,MixedPhysicalSite.withMaterialPhases,registeredRadialWaves]
  have wb : live.wavelength o b = wave k := by
    simp [live,MixedPhysicalSite.withMaterialPhases,registeredRadialWaves]
  let read : RayRow →+ StrongDual ℝ X :=
    { toFun := fun u => u.sum fun l v =>
        ((v:ℝ)*(w / live.wavelength o l)) • fderiv ℝ (live.phase o l) y
      map_zero' := by simp
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [add_mul,add_smul]) }
  have single (l : Letter) : read (Finsupp.single l 1) =
      (w / live.wavelength o l) • fderiv ℝ (live.phase o l) y := by simp [read]
  have derivativeA : fderiv ℝ (old.phase o k + t • direction) y =
      fderiv ℝ (old.phase o k) y + t • fderiv ℝ direction y :=
    (db.hasFDerivAt.add (df.hasFDerivAt.const_smul t)).fderiv
  have start : read (Finsupp.single a 1) = ξ + t • η := by
    rw [single,left,wa,derivativeA,smul_add,smul_comm (w / wave k) t,normalized]
  have fixed : read (Finsupp.single b 1) = ξ := by rw [single,right,wb]
  intro r
  change read (registeredRayWord a b r) = _
  fin_cases r
  · change read (Finsupp.single a 1 - Finsupp.single b 1) = t • η
    rw [map_sub,start,fixed]; module
  · change read (Finsupp.single a 1 + Finsupp.single b 1) = (2:ℝ) • ξ + t • η
    rw [map_add,start,fixed]; module
  · change read (Finsupp.single a 1 + Finsupp.single a 1) = (2:ℝ) • (ξ + t • η)
    rw [map_add,start]; module

#print axioms registered_measured_ray_frequencies

/-- A strictly positive common fraction which leaves an open margin
for all three minors. -/
def registeredRayFraction (d m : ℕ) (R : ℝ) : ℝ :=
  min 1 (min ((R/2)^d/2) (registeredRayShare d m R))

theorem registered_ray_fraction (d m : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < registeredRayFraction d m R ∧ registeredRayFraction d m R ≤ 1 ∧
      registeredRayFraction d m R < (R/2)^d ∧
      registeredRayFraction d m R ≤ registeredRayShare d m R := by
  have pos := pow_pos (half_pos hR) d
  exact ⟨lt_min zero_lt_one (lt_min (half_pos pos) (registered_ray_share_pos d m hR)),
    min_le_left _ _,((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self pos),
    (min_le_right _ _).trans (min_le_right _ _)⟩

#print axioms registered_ray_fraction

/-- One number t for all specified samples of the same measured cell.
The actual signed words use its original frame, strength and kernel
inclusion, with the original phase of the second copy. -/
theorem registered_measured_ray_det {I : Type*} [Fintype I]
    (paid : P.Measured dual basis rates N m) (k a b : Letter) (hk : k ∈ m.support)
    (apart : a ≠ b) (point : I → X) (seen : ∀ i, point i ∈ P.samples) {R : ℝ} (hR : 0 < R) :
    let frac := registeredRayFraction (Fintype.card J) (Fintype.card (I × Bool)) R
    let Δ := frac*P.determinant
    let w := site.amplitude^P.exponent
    ∃ t : ℝ, R/2 < t ∧ t < R ∧
      let Q := registeredRephasePatch P (registeredRayPhase base wave m k a b t)
        (registeredRadialWaves wave k a b) Δ
      ∀ i r, Δ < (Q.cell (registeredRayWord a b r) Q.domain).kernelDet j dual basis w (point i) := by
  intro frac Δ w
  let old := site.withMaterialPhases base wave
  let ξ := fun i => (w / wave k) • fderiv ℝ (old.phase o k) (point i)
  let η := fun i => forcingWordFrequency m (old.phase o) (old.wavelength o) w (point i)
  let inc := fun i => P.kernel.inclusion (point i)
  let read := fun i => registeredRephaseMatrix j dual basis (inc i)
  let d := Fintype.card J
  let size := Fintype.card (I × Bool)
  let share := registeredRayShare d size R
  have lower (i : I) : P.determinant ≤ |(read i (η i)).det| := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,det,_⟩ := paid
    exact det (point i) (seen i)
  have pos : 0 < P.determinant := paid.2.2.2.2.1
  have regular (i : I) := abs_pos.mp (pos.trans_le (lower i))
  obtain ⟨t,left,right,good⟩ := registered_asymmetric_finite_det j dual basis inc ξ η hR regular
  refine ⟨t,left,right,?_⟩
  intro Q i r
  let live := site.withMaterialPhases (registeredRayPhase base wave m k a b t)
    (registeredRadialWaves wave k a b)
  let g := |(read i (η i)).det|
  have h : forcingWordFrequency (registeredRayWord a b r) (live.phase o) (live.wavelength o) w
      (point i) = registeredRayVector (ξ i) (η i) t r :=
    registered_measured_ray_frequencies site base wave paid k a b hk apart t (point i) (seen i) r
  change Δ < |(read i (forcingWordFrequency (registeredRayWord a b r)
    (live.phase o) (live.wavelength o) w (point i))).det|
  rw [h]
  have parts := registered_ray_fraction d size hR
  have first : Δ < (R/2)^d*g :=
    (mul_lt_mul_of_pos_right parts.2.2.1 pos).trans_le
      (mul_le_mul_of_nonneg_left (lower i) (pow_nonneg (half_pos hR).le d))
  have sp : 0 < share := registered_ray_share_pos d size hR
  have other : Δ ≤ share*g := mul_le_mul parts.2.2.2 (lower i) pos.le sp.le
  fin_cases r
  · exact first.trans_le (good i).1
  · exact other.trans_lt (good i).2.1
  · have more : share*g ≤ (2:ℝ)^d*(share*g) :=
      le_mul_of_one_le_left (mul_nonneg sp.le (abs_nonneg _)) (one_le_pow₀ (by norm_num))
    exact (other.trans more).trans_lt (good i).2.2

#print axioms registered_measured_ray_det

/-- A common price for the old phase plus a signed combination of
other phases, with the actual ratios of their wavelengths. -/
def registeredRayGain (wave : Letter → ℝ) (m : RayRow) (k : Letter) (R : ℝ) : ℝ :=
  1 + R * (∑ l ∈ m.support, |(m l:ℝ)*(wave k / wave l)|)

private theorem registered_ray_linear_jet (f : Letter → X → ℝ) (c : Letter → ℝ)
    (u : Finset Letter) (k : Letter) (hk : k ∈ u) (p : ℕ) (x : X) (α A t R : ℝ)
    (positive : 0 ≤ α) (nonneg : 0 ≤ A) (small : |t| ≤ R)
    (smooth : ∀ l ∈ u, ContDiffAt ℝ p (f l) x)
    (price : ∀ l ∈ u, α * ‖iteratedFDeriv ℝ p (f l) x‖ ≤ A) :
    let D := fun z => ∑ l ∈ u, c l • f l z
    α * ‖iteratedFDeriv ℝ p (f k + t • D) x‖ ≤ (1 + R * (∑ l ∈ u, |c l|))*A := by
  intro D
  let H := fun l => c l • f l
  have each (l : Letter) (hl : l ∈ u) : ContDiffAt ℝ p (H l) x := (smooth l hl).const_smul _
  have regular : ContDiffAt ℝ p D x := by
    change ContDiffAt ℝ p (fun z => ∑ l ∈ u, H l z) x
    apply ContDiffAt.sum
    exact each
  have paid : α * ‖iteratedFDeriv ℝ p D x‖ ≤ (∑ l ∈ u, |c l|)*A := by
    change α * ‖iteratedFDeriv ℝ p (fun z => ∑ l ∈ u, H l z) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply each,Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) positive).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    dsimp only [H]
    rw [iteratedFDeriv_const_smul_apply' (smooth l hl),norm_smul,Real.norm_eq_abs,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (price l hl) (abs_nonneg _)
  rw [iteratedFDeriv_add_apply (smooth k hk) (regular.const_smul t),
    iteratedFDeriv_const_smul_apply' regular]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) positive).trans ?_
  rw [norm_smul,Real.norm_eq_abs,mul_add,add_mul,one_mul,mul_left_comm α |t|,mul_assoc R]
  exact add_le_add (price k hk) (mul_le_mul small paid
    (mul_nonneg positive (norm_nonneg _)) ((abs_nonneg t).trans small))

theorem registered_measured_ray_phase
    (paid : P.Measured dual basis rates N m) (k a b : Letter) (hk : k ∈ m.support)
    (t R : ℝ) (small : |t| ≤ R) (r : Fin 3) :
    let live := site.withMaterialPhases (registeredRayPhase base wave m k a b t)
      (registeredRadialWaves wave k a b)
    let w := site.amplitude^P.exponent
    let gain := registeredRayGain wave m k R
    ∀ l ∈ (registeredRayWord a b r).support,
      ContDiffOn ℝ ∞ (live.phase o l) P.domain ∧ w ≤ live.wavelength o l ∧
      (∀ x ∈ P.samples, ‖fderiv ℝ (live.phase o l) x‖ ≤ gain*(rates.phase:ℝ)) ∧
      (∀ p, 1 ≤ p → p ≤ N → ∀ x ∈ P.samples,
        (Real.sqrt w)^p * ‖iteratedFDeriv ℝ (p+1) (live.phase o l) x‖ ≤
          gain*((rates.phaseJet:ℝ)*P.determinant)) ∧
      (∀ x ∈ P.samples, ∀ H : ℝ≥0, (∀ d ∈ m.support,
          ‖iteratedFDeriv ℝ 2 ((site.withMaterialPhases base wave).phase o d) x‖ ≤ H) →
          ‖iteratedFDeriv ℝ 2 (live.phase o l) x‖ ≤ gain*(H:ℝ)) := by
  intro live w gain l hl
  let old := site.withMaterialPhases base wave
  let c := fun l => (m l:ℝ)*(wave k / wave l)
  let D := fun z => ∑ p ∈ m.support, c p • old.phase o p z
  let s := if l = a then t else 0
  have letters := registered_ray_word_letters a b r hl
  have tilt : |s| ≤ R := by
    dsimp only [s]
    split
    · exact small
    · rw [abs_zero]
      exact (abs_nonneg t).trans small
  have wavelength : live.wavelength o l = wave k := by
    change registeredRadialWaves wave k a b l = _
    exact if_pos letters
  have identity : live.phase o l = old.phase o k + s • D := by
    by_cases first : l = a
    · subst l
      funext z
      simp [live,old,MixedPhysicalSite.withMaterialPhases,registeredRayPhase,s,D,c,registeredWordDirection]
    · have second := letters.resolve_left first
      subst l
      funext z
      simp [live,old,MixedPhysicalSite.withMaterialPhases,registeredRayPhase,s,first]
  obtain ⟨op,inside,_,_,pos,_,_,_,phase,first,fast,jets,_⟩ := paid
  have regular : ContDiffOn ℝ ∞ D P.domain := by
    apply ContDiffOn.sum
    exact fun p hp => (phase p hp).const_smul _
  have smooth (p : ℕ) (x : X) (hx : x ∈ P.samples) (l' : Letter) (hl' : l' ∈ m.support) :
      ContDiffAt ℝ p (old.phase o l') x :=
    ((phase l' hl').contDiffAt (op.mem_nhds (inside hx))).of_le (by simp)
  rw [identity,wavelength]
  refine ⟨(phase k hk).add (regular.const_smul _),fast k hk,?_,?_,?_⟩
  · intro x hx
    have bound := registered_ray_linear_jet (old.phase o) c m.support k hk 1 x 1
      (rates.phase:ℝ) s R zero_le_one rates.phase.property tilt (smooth 1 x hx)
      (fun l' hl' => by simpa only [one_mul,norm_iteratedFDeriv_one] using first x hx l' hl')
    simpa only [one_mul,norm_iteratedFDeriv_one] using bound
  · intro p one depth x hx
    exact registered_ray_linear_jet (old.phase o) c m.support k hk (p+1) x ((Real.sqrt w)^p)
      ((rates.phaseJet:ℝ)*P.determinant) s R (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg rates.phaseJet.property pos.le) tilt (smooth (p+1) x hx) (jets p one depth x hx)
  · intro x hx H bound
    simpa only [one_mul] using
      registered_ray_linear_jet (old.phase o) c m.support k hk 2 x 1 (H:ℝ) s R zero_le_one
        H.2 tilt (smooth 2 x hx) (fun l' hl' => by simpa only [one_mul] using bound l' hl')

#print axioms registered_measured_ray_phase

/-- Prices required to keep the same frame and comparison. The phase
jets see the linear combination as well as the new determinant floor.
Only the inverse floor affects the normalized shape jets. -/
def registeredRayRates (rates : MixedInverseRates) (gain frac : ℝ) : MixedInverseRates :=
  { rates with
    phase := gain.toNNReal * rates.phase
    phaseJet := (gain.toNNReal * rates.phaseJet) / frac.toNNReal
    shapeJet := rates.shapeJet / frac.toNNReal }

def registeredRayOn {U : Site} (Q : MaterialWordPatch U j o F q) (K : Set X) :
    MaterialWordPatch U j o F q :=
  {Q with samples := K, body := K}

/-- Restrict the unchanged chart to a compact subset of the original
samples. Only the new minor is still needed on this set. -/
theorem registered_measured_ray_restrict
    (paid : P.Measured dual basis rates N m) (k a b : Letter) (hk : k ∈ m.support)
    (t R : ℝ) (small : |t| ≤ R) {frac : ℝ} (positive : 0 < frac) (unit : frac ≤ 1)
    (K : Set X) (compact : IsCompact K) (within : K ⊆ P.samples) (r : Fin 3) :
    let gain := registeredRayGain wave m k R
    let Δ := frac*P.determinant
    let Q := registeredRephasePatch P (registeredRayPhase base wave m k a b t)
      (registeredRadialWaves wave k a b) Δ
    let word := registeredRayWord a b r
    (∀ y ∈ K, Δ ≤ (Q.cell word Q.domain).kernelDet j dual basis (site.amplitude^P.exponent) y) →
    (registeredRayOn Q K).Measured dual basis (registeredRayRates rates gain frac) N word := by
  intro gain Δ Q word det
  have phase := registered_measured_ray_phase site base wave paid k a b hk t R small r
  obtain ⟨op,inside,_,_,pos,low,chart,kernel,_,_,_,_,geo,_,cols⟩ := paid
  have hr : 0 ≤ R := (abs_nonneg t).trans small
  have nn : 0 ≤ gain := by
    dsimp only [gain,registeredRayGain]
    positivity
  let cost := registeredRayRates rates gain frac
  have first : (cost.phase:ℝ) = gain*(rates.phase:ℝ) := by
    simp only [cost,registeredRayRates,NNReal.coe_mul,Real.coe_toNNReal _ nn]
  have high : (cost.phaseJet:ℝ)*Δ = gain*((rates.phaseJet:ℝ)*P.determinant) := by
    simp only [cost,registeredRayRates,Δ,NNReal.coe_div,NNReal.coe_mul,Real.coe_toNNReal _ nn,
      Real.coe_toNNReal _ positive.le]
    field_simp <;> ring
  have shape : (2*(cost.shapeJet:ℝ))*(Δ/2) = (2*(rates.shapeJet:ℝ))*(P.determinant/2) := by
    simp only [cost,registeredRayRates,Δ,NNReal.coe_div,Real.coe_toNNReal _ positive.le]
    field_simp <;> ring
  have cap : Δ ≤ 1 := (mul_le_of_le_one_left pos.le unit).trans low
  refine ⟨op,within.trans inside,compact,Subset.rfl,mul_pos positive pos,cap,within.trans chart,
    within.trans kernel,fun l hl => (phase l hl).1,?_,fun l hl => (phase l hl).2.1,?_,?_,det,
    fun y hy => cols y (within hy)⟩
  · intro y hy l hl
    exact ((phase l hl).2.2.1 y (within hy)).trans_eq first.symm
  · intro p one depth y hy l hl
    exact ((phase l hl).2.2.2.1 p one depth y (within hy)).trans_eq high.symm
  · exact {geo with
      gram := fun y hy => geo.gram y (within hy)
      position := fun p hp y hy => geo.position p hp y (within hy)
      rows := fun p one depth y hy => (geo.rows p one depth y (within hy)).trans_eq shape.symm
      inverse := fun y hy => geo.inverse y (within hy)
      frameJets := fun p hp y hy => geo.frameJets p hp y (within hy) }

#print axioms registered_measured_ray_restrict

/-- The same offset gives actual Measured receipts on a positive
closed radius about each chosen sample, intersected with the old
samples. If the old mask fits this radius, it is retained verbatim. -/
theorem registered_measured_ray_windows {I : Type*} [Fintype I]
    (paid : P.Measured dual basis rates N m) (k a b : Letter) (hk : k ∈ m.support)
    (apart : a ≠ b) (point : I → X) (seen : ∀ i, point i ∈ P.samples) {R : ℝ} (hR : 0 < R) :
    let frac := registeredRayFraction (Fintype.card J) (Fintype.card (I × Bool)) R
    let gain := registeredRayGain wave m k R
    let Δ := frac*P.determinant
    ∃ t : ℝ, R/2 < t ∧ t < R ∧
      let Q := registeredRephasePatch P (registeredRayPhase base wave m k a b t)
        (registeredRadialWaves wave k a b) Δ
      ∀ i, ∃ radius : ℝ, 0 < radius ∧ ∀ K : Set X, IsCompact K →
        K ⊆ P.samples → K ⊆ Metric.closedBall (point i) radius →
        ∀ r, (registeredRayOn Q K).Measured dual basis
          (registeredRayRates rates gain frac) N (registeredRayWord a b r) := by
  intro frac gain Δ
  obtain ⟨t,left,right,good⟩ :=
    registered_measured_ray_det site base wave paid k a b hk apart point seen hR
  have small : |t| ≤ R := (abs_of_pos ((half_pos hR).trans left)).le.trans right.le
  have budget := registered_ray_fraction (Fintype.card J) (Fintype.card (I × Bool)) hR
  refine ⟨t,left,right,?_⟩
  intro Q i
  let w := site.amplitude^P.exponent
  let D := fun r => Q.cell (registeredRayWord a b r) Q.domain
  let O := P.domain ∩ P.kernel.domain
  have op : IsOpen O := paid.1.inter P.kernel.isOpen_domain
  have hit : point i ∈ O := ⟨paid.2.1 (seen i),paid.2.2.2.2.2.2.2.1 (seen i)⟩
  have nearby : ∀ᶠ y in 𝓝 (point i), ∀ r, Δ < (D r).kernelDet j dual basis w y := by
    apply eventually_all.mpr
    intro r
    have reg : ContinuousOn ((D r).kernelDet j dual basis w) O :=
      (D r).continuousOn_kernelDet j dual basis w op (fun _ h => h.2) (fun l hl =>
        ((registered_measured_ray_phase site base wave paid k a b hk t R small r l hl).1).mono
          (fun _ h => h.1))
    exact (reg.continuousAt (op.mem_nhds hit)).tendsto.eventually_const_lt (good i r)
  obtain ⟨ρ,hρ,stay⟩ := Metric.mem_nhds_iff.mp nearby
  refine ⟨ρ/2,half_pos hρ,?_⟩
  intro K compact within close r
  apply registered_measured_ray_restrict site base wave paid k a b hk t R small budget.1
    budget.2.1 K compact within r
  intro y hy
  exact (stay (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp (close hy)).trans_lt (half_lt_self hρ))) r).le

#print axioms registered_measured_ray_windows

/-- Extra prices for a whole ball, as opposed to germs at finitely
many samples. Its shape slope is exactly that of the old chart. -/
def registeredRayBook (C : MaterialGridKernelCosts) (rates : MixedInverseRates) (gain : ℝ) :
    MaterialGridKernelCosts :=
  { C with
    angles := 4*(gain.toNNReal*rates.phase)+1
    hessian := gain.toNNReal*C.hessian }

/-- The anchor and drift used on both sides of the phase change. -/
def RegisteredRayAnchor {U : Site} (Q : MaterialWordPatch U j o F q)
    (rates : MixedInverseRates) (C : MaterialGridKernelCosts) (r : ℝ) : Prop :=
  let B := physicalMaterialShapeRow j U.slope (U.G ∘ ((U.chart o).symm : X → M)) Q.frame Q.strength
  let γ := MaterialGridKernelCosts.joint rates
  let ε := materialKernelDriftFactor j*((C.rowSlope:ℝ)+1)*r
  Metric.ball Q.center r ⊆ Q.kernel.domain ∧
    (∀ s : S, (γ:ℝ)*‖s‖ ≤ ‖Q.kernel.coordinates s‖+‖B Q.center s‖) ∧
    ∀ y ∈ Metric.ball Q.center r, ‖B y-B Q.center‖ ≤ ε

/-- Apply the existing material radius theorem to this very chart.
The nominal angle is arbitrary here. For the new words we use the
true center angle so the center error is exactly zero. -/
theorem registered_ray_ball_minor {U : Site} (Q : MaterialWordPatch U j o F q)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (rates : MixedInverseRates) (C : MaterialGridKernelCosts) (r : ℝ) (hr : 0 < r)
    (anchor : RegisteredRayAnchor Q rates C r) (word : RayRow)
    (mass : (∑ l ∈ word.support, |(word l:ℝ)|) ≤ 4)
    (fast : ∀ l ∈ word.support, U.amplitude^Q.exponent ≤ U.wavelength o l)
    (smooth : ∀ l ∈ word.support, ContDiffOn ℝ ∞ (U.phase o l) (Metric.ball Q.center r))
    (hess : ∀ y ∈ Metric.ball Q.center r, ∀ l ∈ word.support,
      ‖iteratedFDeriv ℝ 2 (U.phase o l) y‖ ≤ C.hessian)
    (pos : 0 < Q.determinant) (unit : Q.determinant ≤ 1)
    (scale : r ≤ (C.spectralFraction j dual basis rates:ℝ)*Q.determinant)
    (ξ : StrongDual ℝ X) (angle : ‖Complex.ofRealCLM.comp ξ‖+1 ≤ C.angles)
    (near : dist (materialGridCenterCarrier U o word Q.exponent Q.center)
        (Complex.ofRealCLM.comp ξ) ≤ (C.spectralFraction j dual basis rates:ℝ)*Q.determinant)
    (spectrum : 2*Q.determinant ≤
      |(registeredRephaseMatrix j dual basis (Q.kernel.inclusion Q.center) ξ).det|) :
    let D := Q.cell word Q.domain
    let V := kernelColumnPrice basis (MaterialGridKernelCosts.joint rates)
    (∀ y ∈ Metric.ball Q.center r, ∀ l, ‖Q.kernel.inclusion y (basis l)‖ ≤ (V:ℝ)) ∧
    ∀ y ∈ Metric.ball Q.center r,
      Q.determinant ≤ D.kernelDet j dual basis (U.amplitude^Q.exponent) y := by
  intro D V
  let γ := MaterialGridKernelCosts.joint rates
  let ε := materialKernelDriftFactor j*((C.rowSlope:ℝ)+1)*r
  let err := dist (materialGridCenterCarrier U o word Q.exponent Q.center) (Complex.ofRealCLM.comp ξ)
  have fit := C.spectralFraction_spec j dual basis rates pos unit hr.le scale near
  have he : 0 ≤ ε :=
    mul_nonneg (mul_nonneg (materialKernelDriftFactor_pos j).le (by positivity)) hr.le
  have price := materialKernelChart_minor D j dual basis γ C.angles Q.center r ε
    ((C.hessian:ℝ)+1) Q.determinant (U.amplitude^Q.exponent) he fit.1 (by positivity)
    pos (Real.rpow_pos_of_pos U.positive _) anchor.1 (fun _ => anchor.2.1) anchor.2.2
    fast mass smooth (fun y hy l hl => (hess y hy l hl).trans (le_add_of_nonneg_right zero_le_one))
    ξ err
  have cap : max 0 (err+4*((C.hessian:ℝ)+1)*r) ≤ 1 := max_le zero_le_one fit.2.1
  apply price ((add_le_add le_rfl cap).trans angle) le_rfl
  have reserve := add_le_add (le_refl Q.determinant) fit.2.2
  apply le_trans _ spectrum
  simpa only [← add_assoc,← two_mul,MaterialGridKernelCosts.joint,MaterialGridKernelCosts.angleRate]
    using reserve

#print axioms registered_ray_ball_minor

/-- A measured patch with the center in its samples. The grid body
itself need not contain the center. The purchase below uses just the
old spectral fraction, the source record and the observation collar. -/
theorem registered_ray_anchor_samples {U : Site}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (rates : MixedInverseRates) (C : MaterialGridKernelCosts)
    (N : ℕ) (o : L) (m : RayRow) (z : X) (r x Δ : ℝ)
    (hr : 0 < r) (pos : 0 < Δ) (unit : Δ ≤ 1)
    (mass : (∑ l ∈ m.support, |(m l:ℝ)|) ≤ 4)
    (size : r ≤ (C.spectralFraction j dual basis rates:ℝ)*Δ)
    (observed : Metric.ball z r ⊆ (U.chart o).target)
    (source : MaterialGridCarrierSource (q:=q) U j dual basis rates C N o m z r x Δ) :
    ∃ Q : MaterialWordPatch U j o F q,
      Q.Measured dual basis (MaterialGridKernelCosts.rates basis rates) N m ∧
      Q.samples = Metric.ball z r ∧ Q.center = z ∧ Q.exponent = x ∧ Q.determinant = Δ ∧
      Q.frame = source.frame ∧ Q.strength = source.strength ∧
      Q.kernel.inclusion z =
        (physicalMaterialShapeRow j U.slope (U.G ∘ ((U.chart o).symm : X → M))
          source.frame source.strength z).ker.subtypeL.comp
          source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      RegisteredRayAnchor Q rates C r := by
  let γ := MaterialGridKernelCosts.joint rates
  let ε := materialKernelDriftFactor j*((C.rowSlope:ℝ)+1)*r
  let full : ℝ≥0 := C.rowSlope+1
  have fit := C.spectralFraction_spec j dual basis rates pos unit hr.le size source.centerCost
  have he : 0 ≤ ε :=
    mul_nonneg (mul_nonneg (materialKernelDriftFactor_pos j).le (by positivity)) hr.le
  have hm : 0 < max 1 (rates.rightInverse:ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  have contract : (rates.rightInverse:ℝ)*ε < 1 := by
    have half : max 1 (rates.rightInverse:ℝ)*((γ:ℝ)/2) = 1/2 := by
      change max 1 (rates.rightInverse:ℝ)*((1/max 1 (rates.rightInverse:ℝ))/2) = 1/2
      field_simp [hm.ne']
    have bound : (rates.rightInverse:ℝ)*ε ≤ max 1 (rates.rightInverse:ℝ)*((γ:ℝ)/2) :=
      mul_le_mul (le_max_right _ _) fit.1 he hm.le
    linarith only [bound,half]
  have into : Metric.ball z r ⊆ source.domain := Metric.ball_subset_closedBall.trans source.readingDomain
  obtain ⟨c,eq,_,inc,anch,grow⟩ := source.material.exists_normalized_anchor rates.rightInverse z
    (Metric.mem_closedBall_self hr.le) r hr into full
    (fun y hy => (source.rowSlope y (Metric.ball_subset_closedBall hy)).trans
      (show (C.rowSlope:ℝ) ≤ (full:ℝ) by simp only [full,NNReal.coe_add,NNReal.coe_one]; linarith))
    (by simpa only [full,NNReal.coe_add,NNReal.coe_one] using contract) source.referenceBasis
  let Q : MaterialWordPatch U j o F q :=
    ⟨x,Δ,source.domain,Metric.ball z r,∅,source.frame,source.strength,z,c⟩
  have anchor : RegisteredRayAnchor Q rates C r := by
    refine ⟨eq.ge,anch,?_⟩
    intro y hy
    simpa only [full,NNReal.coe_add,NNReal.coe_one] using grow y hy
  have spectrum : 2*Q.determinant ≤
      |(registeredRephaseMatrix j dual basis (Q.kernel.inclusion Q.center) source.nominal).det| := by
    change 2*Δ ≤ |(registeredRephaseMatrix j dual basis (c.inclusion z) source.nominal).det|
    rw [inc]
    exact source.spectrum
  have minor := registered_ray_ball_minor Q dual basis rates C r hr anchor m mass source.fastest
    (fun l hl => (source.phaseSmooth l hl).mono into)
    (fun y hy => source.hessian y (Metric.ball_subset_closedBall hy))
    pos unit size source.nominal source.angleBound source.centerCost spectrum
  refine ⟨Q,?_,rfl,rfl,rfl,rfl,rfl,rfl,inc,anchor⟩
  refine ⟨source.openDomain,into,isCompact_empty,empty_subset _,pos,unit,observed,anchor.1,
    source.phaseSmooth,fun y hy => source.phaseFirst y (Metric.ball_subset_closedBall hy),
    source.fastest,fun p one depth y hy => source.phaseJets p one depth y
      (Metric.ball_subset_closedBall hy),?_,minor.2,minor.1⟩
  exact {source.material with
    gram := fun y hy => source.material.gram y (Metric.ball_subset_closedBall hy)
    position := fun p hp y hy => source.material.position p hp y (Metric.ball_subset_closedBall hy)
    rows := fun p one depth y hy =>
      source.material.rows p one depth y (Metric.ball_subset_closedBall hy)
    inverse := fun y hy => source.material.inverse y (Metric.ball_subset_closedBall hy)
    frameJets := fun p hp y hy =>
      source.material.frameJets p hp y (Metric.ball_subset_closedBall hy) }

#print axioms registered_ray_anchor_samples

theorem registered_ray_mass (a b : Letter) (apart : a ≠ b) (u : Fin 3) :
    let word := registeredRayWord a b u
    (∑ l ∈ word.support, |(word l:ℝ)|) ≤ 4 := by
  intro word
  have sub : word.support ⊆ ({a,b} : Finset Letter) := by
    intro l hl
    simpa only [Finset.mem_insert,Finset.mem_singleton] using registered_ray_word_letters a b u hl
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [Finset.sum_pair apart]
  dsimp only [word]
  fin_cases u <;> norm_num [registeredRayWord,Finsupp.single_apply,apart,apart.symm]

#print axioms registered_ray_mass

/-- The fastest original slot gives a phase price independent of
all wavelengths. This matters because the spectral fraction was
chosen before the actual grid. -/
theorem registered_ray_fastest_gain (wave : Letter → ℝ) (m : RayRow) (k : Letter)
    (positive : 0 < wave k) (first : ∀ l ∈ m.support, wave k ≤ wave l)
    (mass : (∑ l ∈ m.support, |(m l:ℝ)|) ≤ 4) {R : ℝ} (hR : 0 ≤ R) :
    registeredRayGain wave m k R ≤ 1+4*R := by
  have bound : (∑ l ∈ m.support, |(m l:ℝ)*(wave k / wave l)|) ≤ 4 := by
    refine le_trans ?_ mass
    apply Finset.sum_le_sum
    intro l hl
    have hlp := positive.trans_le (first l hl)
    rw [abs_mul,abs_of_pos (div_pos positive hlp)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hlp).mpr (first l hl))
  rw [mul_comm 4 R]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound hR)

#print axioms registered_ray_fastest_gain

theorem registered_ray_rates_mono (rates : MixedInverseRates) (frac : ℝ)
    {g G : ℝ} (hn : 0 ≤ g) (cover : g ≤ G) :
    (registeredRayRates rates g frac).PaidBy (registeredRayRates rates G frac) := by
  have ge : g.toNNReal ≤ G.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hn,Real.coe_toNNReal _ (hn.trans cover)]
    exact cover
  refine ⟨mul_le_mul_of_nonneg_right ge bot_le,?_,le_rfl,le_rfl,le_rfl,le_rfl,
    le_rfl,le_rfl,le_rfl⟩
  change (g.toNNReal * rates.phaseJet) / frac.toNNReal ≤
    (G.toNNReal * rates.phaseJet) / frac.toNNReal
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ge bot_le) bot_le

#print axioms registered_ray_rates_mono

/-- The two available spectral fractions can be purchased together
before choosing the mesh, including the exact new determinant price. -/
def registeredRaySpectral (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (raw : MixedInverseRates) (C : MaterialGridKernelCosts) (G : ℝ) (f : Pos) : Pos :=
  let T := registeredRayBook C raw G
  ⟨min (C.spectralFraction j dual basis raw:ℝ)
    ((T.spectralFraction j dual basis raw:ℝ)*(f:ℝ)),
    lt_min (C.spectralFraction j dual basis raw).2
      (mul_pos (T.spectralFraction j dual basis raw).2 f.2)⟩

theorem registered_ray_spectral_spec (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (raw : MixedInverseRates) (C : MaterialGridKernelCosts) (G : ℝ) (f : Pos)
    {r δ h : ℝ} (D : Pos) (pos : 0 < δ)
    (mesh : r ≤ (registeredRaySpectral j dual basis raw C G f:ℝ)*δ)
    (old : h ≤ (D:ℝ)*δ) :
    let T := registeredRayBook C raw G
    r ≤ (C.spectralFraction j dual basis raw:ℝ)*δ ∧
      r ≤ (T.spectralFraction j dual basis raw:ℝ)*((f:ℝ)*δ) ∧
      h ≤ ((D:ℝ)/(f:ℝ))*((f:ℝ)*δ) := by
  intro T
  have small : (registeredRaySpectral j dual basis raw C G f:ℝ) ≤
      (T.spectralFraction j dual basis raw:ℝ)*(f:ℝ) := min_le_right _ _
  refine ⟨mesh.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le),
    (mesh.trans (mul_le_mul_of_nonneg_right small pos.le)).trans_eq (mul_assoc _ _ _),?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ f.2.ne']
  exact old

#print axioms registered_ray_spectral_spec

/-- Retain the entire original mask with an explicit radius budget.
Only the three rephased words occur. Their radius is bought at the
same chart anchor and with the actual changed Hessian and angle fees. -/
theorem registered_measured_ray_ball (raw : MixedInverseRates) (C : MaterialGridKernelCosts)
    (paid : P.Measured dual basis (MaterialGridKernelCosts.rates basis raw) N m)
    (k a b : Letter) (hk : k ∈ m.support) (apart : a ≠ b)
    {r : ℝ} (hr : 0 < r) (samples : P.samples = Metric.ball P.center r)
    (anchor : RegisteredRayAnchor P raw C r)
    (hess : ∀ y ∈ P.samples, ∀ l ∈ m.support,
      ‖iteratedFDeriv ℝ 2 ((site.withMaterialPhases base wave).phase o l) y‖ ≤ C.hessian)
    {R : ℝ} (hR : 0 < R)
    (G : ℝ) (cover : registeredRayGain wave m k R ≤ G) :
    let frac := registeredRayFraction (Fintype.card J) (Fintype.card (Unit × Bool)) R / 2
    let gain := G
    let fees := registeredRayBook C raw gain
    let Δ := frac*P.determinant
    r ≤ (fees.spectralFraction j dual basis raw:ℝ)*Δ →
    ∃ t : ℝ, R/2 < t ∧ t < R ∧
      let Q := registeredRephasePatch P (registeredRayPhase base wave m k a b t)
        (registeredRadialWaves wave k a b) Δ
      ∀ K : Set X, IsCompact K → K ⊆ P.samples → ∀ u,
        (registeredRayOn Q K).Measured dual basis
          (registeredRayRates (MaterialGridKernelCosts.rates basis raw) gain frac) N
            (registeredRayWord a b u) := by
  intro frac gain fees Δ size
  have center : P.center ∈ P.samples := by rw [samples]; exact Metric.mem_ball_self hr
  obtain ⟨t,left,right,good⟩ :=
    registered_measured_ray_det site base wave paid k a b hk apart (fun _ : Unit => P.center)
      (fun _ => center) hR
  have small : |t| ≤ R := (abs_of_pos ((half_pos hR).trans left)).le.trans right.le
  have budget := registered_ray_fraction (Fintype.card J) (Fintype.card (Unit × Bool)) hR
  have fp : 0 < frac := half_pos budget.1
  have fu : frac ≤ 1 := (half_le_self budget.1.le).trans budget.2.1
  have gn : 0 ≤ registeredRayGain wave m k R := by
    unfold registeredRayGain
    positivity
  have gp : 0 ≤ gain := gn.trans cover
  have inside : P.samples ⊆ P.domain := paid.2.1
  have incl : Metric.ball P.center r ⊆ P.samples := samples.ge
  have hp : 0 < P.determinant := paid.2.2.2.2.1
  have hu : P.determinant ≤ 1 := paid.2.2.2.2.2.1
  have dp : 0 < Δ := mul_pos fp hp
  have du : Δ ≤ 1 := (mul_le_of_le_one_left hp.le fu).trans hu
  let live := site.withMaterialPhases (registeredRayPhase base wave m k a b t)
    (registeredRadialWaves wave k a b)
  let w := site.amplitude^P.exponent
  refine ⟨t,left,right,?_⟩
  intro Q K compact within u
  refine MaterialWordPatch.Measured.enlarge ?_
    (registered_ray_rates_mono (MaterialGridKernelCosts.rates basis raw) frac gn cover)
  apply registered_measured_ray_restrict site base wave paid k a b hk t R small fp fu
    K compact within u
  let word := registeredRayWord a b u
  let phase := registered_measured_ray_phase site base wave paid k a b hk t R small u
  let ξ := forcingWordFrequency word (live.phase o) (live.wavelength o) w P.center
  have mass := registered_ray_mass a b apart u
  have fast : ∀ l ∈ word.support, w ≤ live.wavelength o l := fun l hl => (phase l hl).2.1
  have smooth : ∀ l ∈ word.support, ContDiffOn ℝ ∞ (live.phase o l) (Metric.ball P.center r) :=
    fun l hl => ((phase l hl).1).mono (incl.trans inside)
  have second : ∀ y ∈ Metric.ball P.center r, ∀ l ∈ word.support,
      ‖iteratedFDeriv ℝ 2 (live.phase o l) y‖ ≤ fees.hessian := by
    intro y hy l hl
    simpa only [fees,registeredRayBook,NNReal.coe_mul,Real.coe_toNNReal _ gp] using
      ((phase l hl).2.2.2.2 y (incl hy) C.hessian (hess y (incl hy))).trans
        (mul_le_mul_of_nonneg_right cover C.hessian.2)
  have cap : ‖Complex.ofRealCLM.comp ξ‖+1 ≤ fees.angles := by
    have real : ‖ξ‖ ≤ 4*(gain*(raw.phase:ℝ)) :=
      materialSignedReading_norm word w (Real.rpow_pos_of_pos site.positive _)
        (live.wavelength o) (fun l => fderiv ℝ (live.phase o l) P.center)
        (mul_nonneg gp raw.phase.2) (fun l hl =>
          ((phase l hl).2.2.1 _ center).trans (mul_le_mul_of_nonneg_right cover raw.phase.2))
        fast mass
    have cx : ‖Complex.ofRealCLM.comp ξ‖ ≤ ‖ξ‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro y
      simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real,
        Real.norm_eq_abs] using ξ.le_opNorm y
    change _ ≤ ((4*(gain.toNNReal*raw.phase)+1:ℝ≥0):ℝ)
    push_cast
    rw [Real.coe_toNNReal _ gp]
    exact add_le_add (cx.trans real) (le_refl _)
  have exactCenter : materialGridCenterCarrier live o word P.exponent P.center =
      Complex.ofRealCLM.comp ξ :=
    materialGridCenterCarrier_eq live o word P.exponent P.center fast
      (fun l hl => ((smooth l hl).contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr))).of_le (by simp))
  have near : dist (materialGridCenterCarrier live o word P.exponent P.center)
        (Complex.ofRealCLM.comp ξ) ≤ (fees.spectralFraction j dual basis raw:ℝ)*Δ := by
    rw [exactCenter,dist_self]
    exact hr.le.trans size
  have spectrum : 2*Δ ≤ |(registeredRephaseMatrix j dual basis (Q.kernel.inclusion P.center) ξ).det| := by
    have unwrap : 2*Δ = registeredRayFraction (Fintype.card J) (Fintype.card (Unit × Bool)) R *
        P.determinant := by dsimp only [Δ,frac]; ring
    rw [unwrap]
    exact (good () u).le
  have bounds := registered_ray_ball_minor Q dual basis raw fees r hr anchor word mass fast
    smooth second dp du size ξ cap near spectrum
  exact fun y hy => bounds.2 y (samples.le (within hy))

#print axioms registered_measured_ray_ball

/-- On an active original grid mask, the old and new radius tests
give a common patch for the three new labels. Frame, strength, center
columns and the actual compact support are unchanged. -/
theorem registered_ray_grid_measured [DecidableEq L]
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (raw : MixedInverseRates) (C : MaterialGridKernelCosts)
    (N : ℕ) (m : RayRow) (x δ : ℝ) (pos : 0 < δ) (unit : δ ≤ 1)
    (mass : (∑ l ∈ m.support, |(m l:ℝ)|) ≤ 4)
    (active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (fit : 2*materialGridRadius n b ≤ site.atlas.radius)
    (oldSize : materialGridRadius n b ≤ (C.spectralFraction j dual basis raw:ℝ)*δ)
    (source : MaterialGridCarrierSource (q:=q) (site.withMaterialPhases base wave)
      j dual basis raw C N o m (nativeGridCenter (origins o) b idx) (materialGridRadius n b) x δ)
    (k a d : Letter) (hk : k ∈ m.support) (apart : a ≠ d) {R : ℝ} (hR : 0 < R)
    (G : ℝ) (cover : registeredRayGain wave m k R ≤ G) :
    let frac := registeredRayFraction (Fintype.card J) (Fintype.card (Unit × Bool)) R / 2
    let gain := G
    let fees := registeredRayBook C raw gain
    let Δ := frac*δ
    let z := nativeGridCenter (origins o) b idx
    let K := physicalGridSourceBody site.atlas site.center site.scale origins b o idx
    materialGridRadius n b ≤ (fees.spectralFraction j dual basis raw:ℝ)*Δ →
    ∃ t : ℝ, R/2 < t ∧ t < R ∧
      let live := site.withMaterialPhases (registeredRayPhase base wave m k a d t)
        (registeredRadialWaves wave k a d)
      ∃ Q : MaterialWordPatch live j o F q,
        Q.samples = K ∧ Q.body = K ∧ Q.center = z ∧ Q.exponent = x ∧ Q.determinant = Δ ∧
        Q.frame = source.frame ∧ Q.strength = source.strength ∧
        Q.kernel.inclusion z =
          (physicalMaterialShapeRow j site.slope (site.G ∘ ((site.chart o).symm : X → M))
            source.frame source.strength z).ker.subtypeL.comp
            source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
        ∀ u, Q.Measured dual basis
          (registeredRayRates (MaterialGridKernelCosts.rates basis raw) gain frac) N
            (registeredRayWord a d u) := by
  intro frac gain fees Δ z K size
  let r := materialGridRadius n b
  have hr := materialGridRadius_pos n b
  have near : Metric.closedBall z r ⊆ site.obs o :=
    physicalGrid_closedBall_observed site origins b o idx active fit
  have chart : site.obs o ⊆ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  obtain ⟨P,paid,seen,center,exponent,det,frame,strength,inc,anch⟩ :=
    registered_ray_anchor_samples (U:=site.withMaterialPhases base wave) j dual basis raw C N o m z r x δ hr pos unit mass oldSize
      (Metric.ball_subset_closedBall.trans (near.trans chart)) source
  have hs : P.samples = Metric.ball P.center r := by rw [center,seen]
  have hess : ∀ y ∈ P.samples, ∀ l ∈ m.support,
      ‖iteratedFDeriv ℝ 2 ((site.withMaterialPhases base wave).phase o l) y‖ ≤ C.hessian :=
    fun y hy => source.hessian y (Metric.ball_subset_closedBall (seen.le hy))
  have newSize : r ≤ (fees.spectralFraction j dual basis raw:ℝ)*(frac*P.determinant) := by
    rw [det]
    exact size
  obtain ⟨t,left,right,all⟩ := registered_measured_ray_ball site base wave raw C paid
    k a d hk apart hr hs anch hess hR G cover newSize
  let Q := registeredRephasePatch P (registeredRayPhase base wave m k a d t)
    (registeredRadialWaves wave k a d) (frac*P.determinant)
  have compact := (physicalGridSourceBody_spec site.atlas site.center site.scale
    origins b o idx site.smallScale).1
  have within : K ⊆ P.samples := (physicalGridSourceBody_ball site origins b o idx).trans seen.ge
  refine ⟨t,left,right,?_⟩
  intro live
  exact ⟨registeredRayOn Q K,rfl,rfl,center,exponent,congrArg (frac * ·) det,frame,strength,
    inc,all K compact within⟩

#print axioms registered_ray_grid_measured

end RegisteredMeasuredRay

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
