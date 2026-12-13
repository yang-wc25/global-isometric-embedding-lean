import CriticalEmbedding.Feedback.ActualClockPrices
import CriticalEmbedding.Feedback.ActualTiltLabels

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
@[reducible] private local instance (priority := 2500) registeredActualSplitDifferenceRiemannianENorm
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

section RegisteredDifferenceUnderPhase

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

/-- The sign of the second real slot is fixed by the demodulation convention. -/
def registeredPairRotation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : ℂ) (x : Y × Y) : Y × Y :=
  (p.re • x.1 + p.im • x.2, p.re • x.2 - p.im • x.1)

theorem registered_pair_rotation (W : Weight) (T A : Site)
    (o : L) (e : OpenPartialHomeomorph M X) (z u : X) (k : Fin W.weight.count) :
    ∃ p : ℂ, ‖p‖ = 1 ∧
      materialIntegerPhase (W.label k) (T.phase o) (T.wavelength o) z * p =
        materialIntegerPhase (W.label k) (A.phase o) (A.wavelength o) z ∧
      W.observedSlot (T.phase o) (T.wavelength o) e z u k =
        registeredPairRotation p (W.observedSlot (A.phase o) (A.wavelength o) e z u k) := by
  let R := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
  let D := WeightCarrierTable.integer W.weight W.label (A.phase o) (A.wavelength o)
  let p := (R.phase k z)⁻¹ * D.phase k z
  have unit : ‖p‖ = 1 := by
    dsimp only [p]
    rw [norm_mul,norm_inv,R.unit,D.unit,inv_one,mul_one]
  let f := weightFourierVelocity W.weight D.phase e (some k) z u
  let g := weightFourierVelocity W.weight R.phase e (some k) z u
  have atCoord (l) : g l = p * f l := (registered_rephase_velocity W D R e (some k) z u l).2.1
  refine ⟨p,unit,?_,?_⟩
  · change R.phase k z * ((R.phase k z)⁻¹ * D.phase k z) = D.phase k z
    rw [← mul_assoc,mul_inv_cancel₀ (show R.phase k z ≠ 0 from R.slot_ne_zero (some k) z),one_mul]
  change realVelocityCoefficients R e z u (some k) =
    registeredPairRotation p (realVelocityCoefficients D e z u (some k))
  apply Prod.ext
  · ext l
    change (g l).re = p.re * (f l).re + p.im * (-(f l).im)
    rw [atCoord,Complex.mul_re]
    ring
  ext l
  change -(g l).im = p.re * (-(f l).im) - p.im * (f l).re
  rw [atCoord,Complex.mul_im]
  ring

#print axioms registered_pair_rotation

/-- The relative phase rotates the complex folded coefficient with no
loss. Its energy uses both old velocity components. -/
theorem registered_rotated_difference {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (p q : ℂ) (a b : ℝ) (x : Y × Y) :
    let l := registeredPairRotation p (a • x)
    let r := registeredPairRotation q (b • x)
    let c := ((-(a*b) * (‖x.1‖^2+‖x.2‖^2) : ℝ) : ℂ) * (p * star q)
    -(registeredDifferenceCos l r + registeredDifferenceCos r l) = c.re ∧
    registeredDifferenceSin l r - registeredDifferenceSin r l = c.im := by
  intro l r c
  constructor <;>
    simp only [l,r,c,registeredPairRotation,registeredDifferenceCos,registeredDifferenceSin,
      Prod.smul_fst,Prod.smul_snd,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im] <;>
    rw [real_inner_comm x.1 x.2] <;> ring

#print axioms registered_rotated_difference

theorem registered_difference_resonance (U : Weight)
    (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (i : Fin U.weight.count) (T B : Site) (o : L) (z u : X) :
    let W := registeredTiltWeight U a b
    let k := fun t => registeredTiltSlot U a b t i
    let x := U.observedSlot (B.phase o) (B.wavelength o) (T.chart o) z u i
    let m := W.label (k 0) - W.label (k 1)
    ‖foldedIntegerSource (T.forcing W W W 0 o u u z) m‖ =
      |a*b| * (‖x.1‖^2+‖x.2‖^2) ∧
    materialIntegerPhase m (T.phase o) (T.wavelength o) z *
      foldedIntegerSource (T.forcing W W W 0 o u u z) m =
      ((-(a*b) * (‖x.1‖^2+‖x.2‖^2) : ℝ) : ℂ) := by
  intro W k x m
  let l : Letter := Sum.inl i.val
  let A := T.withMaterialPhases (fun _ _ => B.phase o l z) (fun _ => B.wavelength o l)
  let row := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z u
  have turn (t : Fin 2) : ∃ p : ℂ, ‖p‖ = 1 ∧
      materialIntegerPhase (W.label (k t)) (T.phase o) (T.wavelength o) z * p =
        materialIntegerPhase (W.label (k t)) (A.phase o) (A.wavelength o) z ∧
      row (k t) = registeredPairRotation p ((if t = 0 then a else b) • x) := by
    obtain ⟨p,hp,eqp,rotate⟩ := registered_pair_rotation W T A o (T.chart o) z u (k t)
    exact ⟨p,hp,eqp,rotate.trans (congrArg (registeredPairRotation p)
      (registered_tilt_slot_velocity U named smooth a b t i A B o (T.chart o) z u rfl rfl))⟩
  obtain ⟨p,hp,read₀,left⟩ := turn 0
  obtain ⟨q,hq,read₁,right⟩ := turn 1
  rw [if_pos rfl] at left
  rw [if_neg (by decide : (1:Fin 2) ≠ 0)] at right
  let E := ‖x.1‖^2+‖x.2‖^2
  have pos : 0 ≤ E := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have eq : foldedIntegerSource (T.forcing W W W 0 o u u z) m =
      ((-(a*b)*E : ℝ) : ℂ) * (p * star q) := by
    obtain ⟨re,im⟩ := registered_difference_source T W W W rfl (k 0) (k 1)
      (registered_tilt_slot_ne U a b i) o z u u
    obtain ⟨c,s⟩ := registered_rotated_difference p q a b x
    apply Complex.ext
    · refine re.trans ?_
      change -(registeredDifferenceCos (row (k 0)) (row (k 1)) +
        registeredDifferenceCos (row (k 1)) (row (k 0))) = _
      rw [left,right]
      exact c
    refine im.trans ?_
    change registeredDifferenceSin (row (k 0)) (row (k 1)) -
      registeredDifferenceSin (row (k 1)) (row (k 0)) = _
    rw [left,right]
    exact s
  constructor
  · rw [eq,norm_mul,norm_mul,Complex.star_def,Complex.norm_conj,hp,hq,one_mul,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg pos]
  let h := fun t => materialIntegerPhase (W.label (k t)) (T.phase o) (T.wavelength o) z
  let g := fun t => materialIntegerPhase (W.label (k t)) (A.phase o) (A.wavelength o) z
  have same (t) : g t = Complex.exp (Complex.I * ((B.phase o l z / B.wavelength o l : ℝ) : ℂ)) := by
    change materialIntegerPhase (Finsupp.single (Sum.inl (k t).val : Letter) 1)
      (A.phase o) (A.wavelength o) z = _
    have support : (Finsupp.single (Sum.inl (k t).val : Letter) (1:ℤ)).support =
        {Sum.inl (k t).val} := by simp
    simp only [materialIntegerPhase,Finsupp.prod,support,Finset.prod_singleton,Finsupp.single_eq_same,zpow_one] <;> rfl
  have recover : h 0 * p = h 1 * q := calc
    h 0 * p = g 0 := read₀
    _ = g 1 := (same 0).trans (same 1).symm
    _ = h 1 * q := read₁.symm
  have real : materialIntegerPhase m (T.phase o) (T.wavelength o) z * (p * star q) = 1 := by
    have unit := materialIntegerPhase_unit (W.label (k 1)) (T.phase o) (T.wavelength o) z
    change ‖h 1‖ = 1 at unit
    unfold m
    rw [materialIntegerPhase_sub,Complex.star_def]
    change ((starRingEnd ℂ) (h 1) * h 0) * (p * (starRingEnd ℂ) q) = 1
    calc
      _ = (starRingEnd ℂ) (h 1 * q) * (h 0 * p) := by rw [map_mul]; ring
      _ = 1 := by rw [recover]; simp [Complex.conj_mul',norm_mul,hq,unit]
  rw [eq,mul_left_comm,real,mul_one]

#print axioms registered_difference_resonance


theorem registered_difference_modulus (U : Weight)
    (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (i : Fin U.weight.count) (T B : Site) (o : L) (z u : X) :
    let W := registeredTiltWeight U a b
    let k := fun t => registeredTiltSlot U a b t i
    let x := U.observedSlot (B.phase o) (B.wavelength o) (T.chart o) z u i
    let m := W.label (k 0) - W.label (k 1)
    ‖foldedIntegerSource (T.forcing W W W 0 o u u z) m‖ =
      |a*b| * (‖x.1‖^2+‖x.2‖^2) := by
  exact (registered_difference_resonance U named smooth a b i T B o z u).1

#print axioms registered_difference_modulus

/-- A row named by a real pair. Its reverse names the same folded row. -/
def registeredTiltRow (U : Weight) (a b : ℝ) (i : Fin U.weight.count) : Letter →₀ ℤ :=
  let W := registeredTiltWeight U a b
  W.label (registeredTiltSlot U a b 0 i) - W.label (registeredTiltSlot U a b 1 i)

theorem registered_tilt_row_coordinate (U : Weight) (a b : ℝ) (i j : Fin U.weight.count) :
    registeredTiltRow U a b j (Sum.inl (registeredTiltSlot U a b 0 i).val) =
      if i = j then 1 else 0 := by
  let k := registeredTiltSlot U a b
  have key (t : Fin 2) (l : Fin U.weight.count) :
      registeredTiltKey U a b (k t l) = l := registered_tilt_slot_key U a b t l
  have same : (k 0 j).val = (k 0 i).val ↔ i = j := by
    constructor
    · intro h
      exact (key 0 i).symm.trans ((congrArg (registeredTiltKey U a b)
        (Fin.ext h).symm).trans (key 0 j))
    rintro rfl
    rfl
  have ne : (k 1 j).val ≠ (k 0 i).val := by
    intro h
    have hit : k 0 i = k 1 j := (Fin.ext h).symm
    have eq : i = j := (key 0 i).symm.trans ((congrArg (registeredTiltKey U a b) hit).trans (key 1 j))
    subst j
    exact registered_tilt_slot_ne U a b i hit
  change (Finsupp.single (Sum.inl (k 0 j).val : Letter) (1:ℤ) -
    Finsupp.single (Sum.inl (k 1 j).val) 1) (Sum.inl (k 0 i).val) = _
  simp [Finsupp.single_apply,same,ne]

theorem registered_tilt_row_injective (U : Weight) (a b : ℝ) (i j : Fin U.weight.count)
    (l : Letter →₀ ℤ)
    (hi : registeredTiltRow U a b i = l ∨ registeredTiltRow U a b i = -l)
    (hj : registeredTiltRow U a b j = l ∨ registeredTiltRow U a b j = -l) :
    i = j := by
  by_contra ne
  let k : Letter := Sum.inl (registeredTiltSlot U a b 0 i).val
  have x : registeredTiltRow U a b i k = 1 :=
    (registered_tilt_row_coordinate U a b i i).trans (if_pos rfl)
  have y : registeredTiltRow U a b j k = 0 :=
    (registered_tilt_row_coordinate U a b i j).trans (if_neg ne)
  have z : l k = 0 := by
    rcases hj with e | e
    · rwa [e] at y
    rwa [e,Finsupp.neg_apply,neg_eq_zero] at y
  rcases hi with e | e <;> simp [e,z] at x

#print axioms registered_tilt_row_injective

theorem registered_tilt_slot_total (U : Weight) (zero : U.weight.mean = 0)
    (named : U.label = sampledPrimaryLabel) (B : Site) (o : L)
    (e : OpenPartialHomeomorph M X) (z u : X) :
    let x := U.observedSlot (B.phase o) (B.wavelength o) e z u
    U.observedGram U (B.phase o) (B.wavelength o) e z u u =
      ∑ i, (1/2:ℝ)*(‖(x i).1‖^2+‖(x i).2‖^2) := by
  intro x
  let A := WeightCarrierTable.integer U.weight U.label (B.phase o) (B.wavelength o)
  have null : chartTensorField e (inducedMetric (I:=IM) U.weight.mean) z u u = 0 := by
    rw [zero]
    let v := inverseChartTangent e z u
    have vanish : actualVelocity (I:=IM) (0 : M → PacketTarget) (e.symm z) v = 0 := by
      change (mfderiv IM 𝓘(ℝ,PacketTarget) (fun _ : M => (0 : PacketTarget)) (e.symm z)) v = 0
      simp
    change inner ℝ (actualVelocity (I:=IM) (0 : M → PacketTarget) (e.symm z) v)
      (actualVelocity (I:=IM) (0 : M → PacketTarget) (e.symm z) v) = 0
    rw [vanish,inner_zero_right]
  rw [registered_observed_real_fields U named,null,zero_add]
  simp only [registeredRealFieldGram,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [registered_clock_real_gram A e z i]
  let p := fullIntegerVelocityOperators A e z (some i)
  have hp : (p.1 u,p.2 u) = x i := fullIntegerVelocityOperators_apply A e z u (some i)
  change (1/2:ℝ) * (inner ℝ (p.1 u) (p.1 u) + inner ℝ (p.2 u) (p.2 u)) = _
  rw [← hp,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

#print axioms registered_tilt_slot_total

/-- No choice of the new phases decreases the total modulus of the
pair differences. This is a sum over slots before choosing orientation. -/
theorem registered_tilt_difference_total (U : Weight) (zero : U.weight.mean = 0)
    (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (unit : a^2+b^2 = 1) (small : |a+b| ≤ 1)
    (T B : Site) (o : L) (z u : X) :
    let W := registeredTiltWeight U a b
    let f := T.forcing W W W 0 o u u z
    (∑ i, ‖foldedIntegerSource f (registeredTiltRow U a b i)‖) =
      (1 - (a+b)^2) * U.observedGram U (B.phase o) (B.wavelength o) (T.chart o) z u u := by
  intro W f
  have neg : a*b ≤ 0 := by
    have bound := (sq_le_sq₀ (abs_nonneg (a+b)) zero_le_one).mpr small
    rw [sq_abs] at bound
    nlinarith only [unit,bound]
  rw [registered_tilt_slot_total U zero named B o,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine (registered_difference_modulus U named smooth a b i T B o z u).trans ?_
  rw [abs_of_nonpos neg,show 1-(a+b)^2 = -2*(a*b) by nlinarith only [unit]]
  ring

#print axioms registered_tilt_difference_total

theorem registered_tilt_slot_selected (U : Weight)
    (named : U.label = sampledPrimaryLabel)
    (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (T : Site) (o : L) (z u : X) (O Q : Set X) (hz : z ∈ O) (seen : z ∈ Q)
    (cover : MixedPrimaryCover T (registeredTiltWeight U a b))
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i)) :
    let W := registeredTiltWeight U a b
    let f := T.forcing W W W 0 o
    let m := registeredTiltRow U a b
    let P := fourierCellPrimaryPalette T W cover o Q
    ∀ i, foldedIntegerSource (f u u z) (m i) ≠ 0 →
      ∃! l, l ∈ selectedReturnWordSet P 2 O f ∧ (m i = l ∨ m i = -l) := by
  intro W f m P i nz
  let k := fun t => registeredTiltSlot U a b t i
  let x := U.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z u i
  have heat : 0 < ‖x.1‖^2 + ‖x.2‖^2 := by
    have bound : 0 < |a*b| * (‖x.1‖^2 + ‖x.2‖^2) :=
      (norm_pos_iff.mpr nz).trans_eq (registered_difference_modulus U named smooth a b i T T o z u)
    exact pos_of_mul_pos_right bound (abs_nonneg _)
  have used := registered_tilt_cell_palette U a b unit low i T T o z u cover Q seen heat
  have ne := registered_tilt_slot_ne U a b i
  apply (registered_difference_selected_iff T W W W rfl (k 0) (k 1) ne o P O).mpr
  refine ⟨used 0,used 1,z,hz,u,u,?_⟩
  obtain ⟨re,im⟩ := registered_difference_source T W W W rfl (k 0) (k 1) ne o z u u
  by_contra h
  apply nz
  apply Complex.ext
  · exact re.trans (neg_eq_zero.mpr (not_not.mp fun bad => h (Or.inl bad)))
  exact im.trans (not_not.mp fun bad => h (Or.inr bad))

#print axioms registered_tilt_slot_selected

/-- Charge each active orientation at most once. The bound is on the
actual folded forcing in the actual palette, for arbitrary new phases. -/
theorem registered_tilt_selected_total (U : Weight) (zero : U.weight.mean = 0)
    (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (T B : Site) (o : L) (z u : X) (O Q : Set X) (hz : z ∈ O) (seen : z ∈ Q)
    (cover : MixedPrimaryCover T (registeredTiltWeight U a b)) :
    let W := registeredTiltWeight U a b
    let f := T.forcing W W W 0 o
    let P := fourierCellPrimaryPalette T W cover o Q
    let D := selectedReturnWordSet P 2 O f
    (1-(a+b)^2) * U.observedGram U (B.phase o) (B.wavelength o) (T.chart o) z u u ≤
      ∑ l ∈ D, ‖foldedIntegerSource (f u u z) l‖ := by
  classical
  intro W f P D
  let m := registeredTiltRow U a b
  let g := foldedIntegerSource (f u u z)
  let keep := fun i l => m i = l ∨ m i = -l
  let price := fun i l => if keep i l then ‖g l‖ else 0
  have nn (i l) : 0 ≤ price i l := by
    dsimp only [price]
    split
    · exact norm_nonneg _
    exact le_rfl
  have charge (i) : ‖g (m i)‖ ≤ ∑ l ∈ D, price i l := by
    by_cases null : g (m i) = 0
    · rw [null,norm_zero]
      exact Finset.sum_nonneg (fun l _ => nn i l)
    obtain ⟨l,⟨active,sign⟩,_⟩ := registered_tilt_slot_selected U named a b unit low
      T o z u O Q hz seen cover smooth i null
    refine le_trans ?_ (Finset.single_le_sum (f:=price i) (fun l _ => nn i l)
      (show l ∈ D from active))
    rw [show price i l = ‖g l‖ from if_pos sign]
    change m i = l ∨ m i = -l at sign
    rcases sign with e | e
    · rw [e]
    rw [e]
    dsimp only [g]
    rw [foldedIntegerSource_neg,Complex.norm_conj]
  have unique (l) : (∑ i, price i l) ≤ ‖g l‖ := by
    by_cases h : ∃ i, keep i l
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i]
      · exact le_of_eq (if_pos hi)
      · intro j _ ne
        exact if_neg (fun hj => ne (registered_tilt_row_injective U a b j i l hj hi))
      simp
    rw [Finset.sum_eq_zero (fun i _ => show price i l = 0 from if_neg (fun hi => h ⟨i,hi⟩))]
    exact norm_nonneg _
  refine (registered_tilt_difference_total U zero named smooth a b unit low.le T B o z u).symm.le.trans ?_
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charge i)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun l _ => unique l)

#print axioms registered_tilt_selected_total

end RegisteredDifferenceUnderPhase

section RegisteredResonantTotal

set_option maxHeartbeats 48000000

/-- Removing the actual demodulation from each difference gives the
same signed sum for every phase assignment, even when all new
frequencies are nonzero. -/
theorem registered_tilt_realized_total (U : Weight) (zero : U.weight.mean = 0)
    (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (unit : a^2+b^2 = 1)
    (T B : Site) (o : L) (z u : X) :
    let W := registeredTiltWeight U a b
    let f := T.forcing W W W 0 o u u z
    let m := registeredTiltRow U a b
    (∑ i, (materialIntegerPhase (m i) (T.phase o) (T.wavelength o) z *
        foldedIntegerSource f (m i)).re) =
      (1-(a+b)^2) * U.observedGram U (B.phase o) (B.wavelength o) (T.chart o) z u u := by
  intro W f m
  rw [registered_tilt_slot_total U zero named B o,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine (congrArg Complex.re (registered_difference_resonance U named smooth a b i T B o z u).2).trans ?_
  rw [Complex.ofReal_re,show 1-(a+b)^2 = -2*(a*b) by nlinarith only [unit]]
  ring

#print axioms registered_tilt_realized_total

/-- The amount of the original Gram forced back into the actual word
list by any affordable two-copy replacement. -/
theorem registered_tilt_forced_debit (U : Weight) (zero : U.weight.mean = 0)
    (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (unit : a^2+b^2 = 1)
    (T B : Site) (m : ℕ) (o : L) (z u : X) (O Q : Set X) (hz : z ∈ O) (seen : z ∈ Q)
    (cover : MixedPrimaryCover T (registeredTiltWeight U a b)) :
    let W := registeredTiltWeight U a b
    let f := T.forcing W W W 0 o
    let P := fourierCellPrimaryPalette T W cover o Q
    let D := selectedReturnWordSet P 2 O f
    let r := registeredTiltLimit T U m
    let G := U.observedGram U (B.phase o) (B.wavelength o) (T.chart o) z u u
    (∃ A : PrimaryFeedbackComponents T m 1 1, A.selected = W) →
    (1-r^2) * G ≤ ∑ l ∈ D, ‖foldedIntegerSource (f u u z) l‖ := by
  intro W f P D r G paid
  by_cases free : r = 1
  · rw [free,one_pow,sub_self,zero_mul]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have rp := registered_tilt_limit T U m
  have less : r < 1 := lt_of_le_of_ne rp.2.1 free
  have empty : W.weight.mean = 0 := by
    change (0 : M → PacketTarget) + 0 = 0
    exact zero_add _
  have price := (registered_tilt_tests T W m (1*T.amplitude^(13/8:ℝ))
    (mul_nonneg zero_le_one (Real.rpow_nonneg T.positive.le _))).mpr
    ((registered_primary_selected_iff T W empty m 1 1).mp paid).2
  rw [registered_tilt_scale T U W m (a+b) (registered_tilt_field U zero a b),one_mul] at price
  have large : |a+b| < 1 := by
    by_contra! bad
    have nn : 0 ≤ registeredTiltCharge T U m := ((registered_tilt_charge T U m _).mp le_rfl).1
    have fit : (1:ℝ) ≤ r := (rp.2.2 1).mpr
      ⟨le_rfl,(mul_le_mul_of_nonneg_right bad nn).trans price⟩
    exact (not_le.mpr less) fit
  have ceiling : |a+b| ≤ r := (rp.2.2 _).mpr ⟨large.le,price⟩
  have sq : (a+b)^2 ≤ r^2 := by
    rw [← sq_abs (a+b)]
    exact pow_le_pow_left₀ (abs_nonneg _) ceiling 2
  have gp : 0 ≤ G := by
    unfold G
    rw [registered_tilt_slot_total U zero named B o]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left sq 1) gp).trans
    (registered_tilt_selected_total U zero named smooth a b unit large T B o z u O Q hz seen cover)

#print axioms registered_tilt_forced_debit

end RegisteredResonantTotal

section RegisteredStrainDecision

set_option maxHeartbeats 42000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def RegisteredStrainDecision (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (U : Weight) : Prop :=
  let r := registeredTiltLimit site U grade
  let strain := linearStrain (I:=IM) site.σ site.reference U.weight.field
  (∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ) (V Z : Weight),
    Nonempty (MaterialGridMeanData (q:=q) j dual basis site φ ω stage grade rates
      (registeredFirstMeanShare cost 2) U V Z (0:Fin 2).castSucc) ∧
    Nonempty (MaterialGridMeanData (q:=q) j dual basis site φ ω stage grade rates
      cost U V Z (0:Fin 2).castSucc)) ∧
  ((r = 1 ∧ ∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ),
    let T := site.withMaterialPhases φ ω
    ∃ P : PrimaryFeedbackComponents T grade 1 1, P.selected = U ∧
      ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable T P.selected o).phase) ∨
   (r < 1 ∧
    (∃ o k, k ≤ grade ∧ ∃ z ∈ site.obs o,
      site.amplitude^(13/8:ℝ) <
        site.δ^k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart o) strain) z‖) ∧
    (∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ),
      ¬ ∃ P : PrimaryFeedbackComponents (site.withMaterialPhases φ ω) grade 1 1, P.selected = U) ∧
    ∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ) (a b : ℝ), a^2+b^2 = 1 →
      let T := site.withMaterialPhases φ ω
      let W := registeredTiltWeight U a b
      ∀ (cover : MixedPrimaryCover T W) (o : L) (z u : X) (O Q : Set X), z ∈ O → z ∈ Q →
        let f := T.forcing W W W 0 o
        let P := fourierCellPrimaryPalette T W cover o Q
        let D := selectedReturnWordSet P 2 O f
        (∃ A : PrimaryFeedbackComponents T grade 1 1, A.selected = W) →
        (1-r^2) * U.observedGram U (site.phase o) (site.wavelength o) (site.chart o) z u u ≤
          ∑ l ∈ D, ‖foldedIntegerSource (f u u z) l‖))

/-- Return the original table with its own integer carrier if possible.
Otherwise a specific order, chart and point exceed the original fee.
Even a change of the phase array cannot repair this table's strain. -/
theorem registered_strain_decision (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (U : Weight)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (budget : 3 ≤ (cost.meanError 0:ℝ))
    (move : ∀ o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site U grade o z a) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ))
    (tight : ∀ (φ : Letter → M → ℝ) (ω : Letter → ℝ),
      Nonempty (MaterialGridMeanData (q:=q) j dual basis site φ ω stage grade rates
        (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc)) :
    RegisteredStrainDecision (q:=q) j dual basis site stage grade rates cost U := by
  classical
  unfold RegisteredStrainDecision
  intro r strain
  constructor
  · intro φ ω V Z
    obtain ⟨old⟩ := tight φ ω
    have kept : Nonempty (MaterialGridMeanData (q:=q) j dual basis site φ ω stage grade rates
        (registeredFirstMeanShare cost 2) U V Z (0:Fin 2).castSucc) := by
      refine ⟨⟨old.count,old.summands,old.value,old.error,old.movement,?_,
        old.paidPosition,old.paidError,old.jets⟩⟩
      intro o z hz k hk u v
      exact old.remaining o z hz k hk u v
    exact ⟨kept,registered_first_mean_forget_share (q:=q) (raw:=cost) (portion:=2)
      (by norm_num <;> exact (by norm_num : (2:ℝ) ≤ 3).trans budget) kept⟩
  let C := site.amplitude^(13/8:ℝ)
  have cp : 0 < C := Real.rpow_pos_of_pos site.positive _
  have limit := registered_tilt_limit site U grade
  have fits : registeredTiltCharge site U grade ≤ C ↔ 1 ≤ r := by
    rw [limit.2.2 1,one_mul]
    exact (and_iff_right le_rfl).symm
  have exactCost := registered_tilt_tests site U grade (1*C) (mul_nonneg zero_le_one cp.le)
  by_cases ok : registeredTiltCharge site U grade ≤ C
  · refine Or.inl ⟨le_antisymm limit.2.1 (fits.mp ok),?_⟩
    intro φ ω T
    refine registered_primary_with_carrier_of_aggregate_strain T U zero grade 1 1
      (fun _ => 1*C) ?_ ?_ (fun _ _ => le_rfl)
    · intro k hk o z hz u v
      have jet := exactCost.mp (by rw [one_mul]; exact ok) o z hz u v
      exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
        fun j hj => jet.budget.2.2 j (hj.trans hk)⟩
    intro o z hz
    have root : Real.sqrt (1/2:ℝ) ≤ 1 :=
      (Real.sqrt_le_sqrt (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq Real.sqrt_one
    exact (move o z hz).trans (mul_le_mul_of_nonneg_right
      (show Real.sqrt (1/2:ℝ)/2 ≤ 1 by linarith only [root]) (Real.rpow_nonneg site.positive.le _))
  refine Or.inr ⟨lt_of_not_ge (fun h => ok (fits.mpr h)),?_,?_,?_⟩
  · by_contra miss
    apply ok
    refine (registered_tilt_charge site U grade C).mpr ⟨cp.le,?_⟩
    intro o
    have paid := ((registered_tilt_charge site U grade _).mp le_rfl).2 o
    refine ⟨paid.smooth,paid.budget.1,cp.le,?_⟩
    intro k hk z hz
    exact le_of_not_gt (fun bad => miss ⟨o,k,hk,z,hz,bad⟩)
  · intro φ ω yes
    have paid := exactCost.mpr
      ((registered_primary_selected_iff (site.withMaterialPhases φ ω) U zero grade 1 1).mp yes).2
    rw [one_mul] at paid
    exact ok paid
  intro φ ω a b unit T W cover o z u O Q hz seen f P D
  exact registered_tilt_forced_debit U zero named smooth a b unit T site grade o z u O Q hz seen cover

#print axioms registered_strain_decision

end RegisteredStrainDecision

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
