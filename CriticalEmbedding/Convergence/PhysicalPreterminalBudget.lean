import CriticalEmbedding.Convergence.PhysicalBackwardTerminalEntry
import CriticalEmbedding.Installation.FiniteStageMetricBudget
import CriticalEmbedding.Installation.PulseStageMetricBudget

/-!
# The preterminal history in the installed metric budget

The terminal response fixes an allowance for the old shape error and the
last width ratio. The finite history then selects its preterminal ratios.
At the same ratios, the scalar recursion controls the last old error and
the actual coordinate tensor recursion pays the earlier metric rows.
The row denominator counts the terminal operation as well.

The actual pulse estimator supplies the local metric source on pulse
windows. Selecting geometric windows, ordinary sources, and propagating
the old polar shape remain requirements on the installation.
-/

noncomputable section
open Filter Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Convergence
open Smoothing Installation Installation.NativeAccelerationJets
open Installation.DonorGramJets (nativeScale)
open Installation.FiniteStageMetricBudget
open Installation.PulseStageMetricBudget Installation.NativeCircleJets Installation.PulsePrimitive Installation.PulseCompanion
open CriticalEmbedding.NewBatch09

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) preterminalFormSeminorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n m : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Width" => {r : ℝ // 0 < r}
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- From a common history allowance, reserve enough for the last shape
error and the extra terminal stage in the metric denominator. -/
def preterminalAllowance (η cutoff : ℝ) : ℝ := min (η/2) cutoff

def preterminalInitialCutoff (m : ℕ) (K η cutoff : ℝ) : ℝ :=
  preterminalAllowance η cutoff / (((m:ℝ)+1)*(max 1 K)^m*(1+2*(m:ℝ)))

private theorem last_error_at_ratios {t : Fin m → ℝ} {τ K δ A : ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hA : A ≤ 1)
    (ht : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2)
    (slope e : ℕ → ℝ) (same : ∀ i : Fin m, slope i.val = A*prefixRatio t i)
    (initial : e 0 ≤ δ*(totalRatio τ t)^2)
    (recur : ∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i.val)) :
    e m ≤ (max 1 K)^m*(1+2*(m:ℝ))*δ := by
  classical
  let G : ℝ := max 1 K
  have hG : 1 ≤ G := le_max_left _ _
  have hKG : K ≤ G := le_max_right _ _
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have product (B : Finset (Fin m)) : 0 ≤ ∏ i ∈ B, t i :=
    Finset.prod_nonneg (fun i _ ↦ (ht i).1.le)
  have unit (B : Finset (Fin m)) : ∏ i ∈ B, t i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ (ht i).1.le) (fun i _ ↦ (ht i).2.1)
  have total₀ : 0 ≤ totalRatio τ t := mul_nonneg hτ (product _)
  have total₁ : totalRatio τ t ≤ 1 := (mul_le_of_le_one_right hτ (unit _)).trans hτ₁
  have start : e 0 ≤ δ := initial.trans (mul_le_of_le_one_right hδ (pow_le_one₀ total₀ total₁))
  have small (i : Fin m) : t i ≤ δ := by
    have lo : 0 ≤ tailRatio τ t i := mul_nonneg hτ (product _)
    have hi : tailRatio τ t i ≤ 1 := (mul_le_of_le_one_right hτ (unit _)).trans hτ₁
    exact (ht i).2.2.trans (mul_le_of_le_one_right hδ (pow_le_one₀ lo hi))
  have slopeSmall (i : Fin m) : slope i.val ≤ δ := by
    have sub : {i} ⊆ Finset.univ.filter (fun j : Fin m ↦ j ≤ i) := by simp
    have ant := Finset.prod_anti_set_of_le_one₀ (fun j ↦ (ht j).1.le) (fun j ↦ (ht j).2.1) sub
    have fact : prefixRatio t i ≤ t i := by simpa [prefixRatio] using ant
    rw [same i]
    exact (mul_le_of_le_one_left (product _) hA).trans (fact.trans (small i))
  have bound (k : ℕ) : k ≤ m → e k ≤ G^k*(1+2*(k:ℝ))*δ := by
    induction k with
    | zero => intro _; simpa using start
    | succ k ih =>
      intro hk
      let i : Fin m := ⟨k,by omega⟩
      have prev := ih (by omega)
      have pv : 0 ≤ G^k*(1+2*(k:ℝ))*δ := by positivity
      have boost : 2*δ ≤ G^k*(2*δ) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG)
      calc
        e (k+1) ≤ K*(e k+t i+slope k) := recur i
        _ ≤ K*(G^k*(1+2*(k:ℝ))*δ+2*δ) :=
          mul_le_mul_of_nonneg_left (by linarith only [prev,small i,slopeSmall i]) hK
        _ ≤ G*(G^k*(1+2*(k:ℝ))*δ+2*δ) :=
          mul_le_mul_of_nonneg_right hKG (by positivity)
        _ ≤ G*(G^k*(1+2*(k:ℝ))*δ+G^k*(2*δ)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl boost) hG₀
        _ = _ := by push_cast; rw [pow_succ]; ring
  exact bound m le_rfl

private theorem final_error_paid {η cutoff K : ℝ} (hη : 0 < η) (hc : 0 < cutoff)
    (m : ℕ) :
    (max 1 K)^m*(1+2*(m:ℝ))*preterminalInitialCutoff m K η cutoff ≤ cutoff := by
  let q := (max 1 K)^m*(1+2*(m:ℝ))
  have hg : 0 < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq : 0 < q := by dsimp [q]; positivity
  have fee : 0 ≤ preterminalAllowance η cutoff := (lt_min (by positivity) hc).le
  have same : q*preterminalInitialCutoff m K η cutoff = preterminalAllowance η cutoff / ((m:ℝ)+1) := by
    unfold preterminalInitialCutoff
    rw [show ((m:ℝ)+1)*(max 1 K)^m*(1+2*(m:ℝ)) = ((m:ℝ)+1)*q by dsimp [q]; ring]
    field_simp [hq.ne',show (m:ℝ)+1 ≠ 0 by positivity] <;> ring
  change q*preterminalInitialCutoff m K η cutoff ≤ cutoff
  rw [same]
  exact (div_le_self fee (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans (min_le_right _ _)

/-- A TB07 price per preterminal operation with the smaller allowance
fits the original stage tolerance for the whole history of length m+1. -/
private theorem share_with_terminal (m : ℕ) {η cutoff : ℝ} (hη : 0 ≤ η) :
    preterminalAllowance η cutoff/((m:ℝ)+1) ≤ η/(((m+1:ℕ):ℝ)+1) := by
  apply (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ (m:ℝ)+1)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith only [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) hη]

section Finite
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold IM ∞ M]
local notation "Debit" => Phase1.CovariantTwoTensorField n M

/-- Open neighborhoods, observations, and the pullback of each prior window
to the point being tested. The terminal observer and the old observations
can vary with the material chart and the tested point. -/
structure PreterminalMetricObservation (m : ℕ) (width : Fin m → Width) (s : Width)
    (c z : X) where
  center : Fin m → X
  oldOpen oldObserved : Fin m → Set X
  buffer observed : Set X
  openBuffer : IsOpen buffer
  observedIn : observed ⊆ buffer
  sample : z ∈ observed
  pullOpen : ∀ i, MapsTo (terminalObservation (center i) (width i) c s) buffer (oldOpen i)
  pullObserved : ∀ i, MapsTo (terminalObservation (center i) (width i) c s) observed (oldObserved i)

/-- The predecessor H6 sources are priced on their own physical windows.
The receiving chart, terminal-width jets and the last value of the old
error are all evaluated after the single actual installation is supplied. -/
def PreterminalMetricSource (J : ℕ) (K : ℝ) (t : Fin m → ℝ) (width : Fin m → Width)
    (F : ℕ → M → Y) (H : ℕ → Debit) (slope e : ℕ → ℝ) (chart : OpenPartialHomeomorph M X)
    {s : Width} {c z : X} (obs : PreterminalMetricObservation m width s c z) (i : Fin m) : Prop :=
  JetBudget J nativeScale (obs.oldOpen i) (obs.oldObserved i)
    (nativeInstallationStage F H slope i.val chart (obs.center i) (width i))
    (K*(e i.val+t i+slope i.val))

/-- Select the preterminal ratios at the earlier shape and metric allowances.
For every later amplitude and starting radius the same ratios control the
last old shape error and the genuine stage tensors. The metric tolerance
counts the last operation, whose own row is handled by the terminal packet. -/
theorem exists_preterminal_rows_and_old_error (J m : ℕ) (K η cutoff τ : ℝ)
    (hK : 0 ≤ K) (hη : 0 < η) (hc : 0 < cutoff) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let δ := preterminalInitialCutoff m K η cutoff
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧
      0 < totalRatio τ t ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ r₀ : Width,
      ∃ (width : Fin m → Width) (s : Width),
        (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧
        (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧
        let μ := a*totalRatio τ t
        0 < μ ∧ μ = (a/(r₀ : ℝ))*(s : ℝ) ∧
        (∀ i, (s : ℝ)/(width i : ℝ) = tailRatio τ t i ∧ (s : ℝ) ≤ width i) ∧
        ∀ (F : ℕ → M → Y) (H : ℕ → Debit) (slope e : ℕ → ℝ),
        (∀ i : Fin m, slope i.val = a*prefixRatio t i) →
        0 ≤ e 0 → e 0 ≤ δ*(totalRatio τ t)^2 →
        (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i.val)) →
        e m ≤ cutoff ∧
        ∀ (chart : OpenPartialHomeomorph M X) (c z : X) (obs : PreterminalMetricObservation m width s c z),
        (∀ i, PreterminalMetricSource J K t width F H slope e chart obs i) →
        (∀ i : Fin m, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i.val chart c s) z‖ ≤
          initialStageTolerance μ slope (m+1) η i.val) ∧
        JetBudget J nativeScale obs.buffer obs.observed
          (fun y ↦ ∑ i : Fin m, (slope i.val/μ)^2 • nativeInstallationStage F H slope i.val chart c s y)
          (preterminalAllowance η cutoff) := by
  intro δ
  have pos : 0 < preterminalAllowance η cutoff := lt_min (by positivity) hc
  have hmax : 0 < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have δpos : 0 < δ := by dsimp only [δ,preterminalInitialCutoff]; positivity
  obtain ⟨t,ht,htot,chooseWidth⟩ := exists_finite_stage_metric_budget (n := n) (M := M)
    J m K (preterminalAllowance η cutoff) τ hK pos hτ hτ₁
  refine ⟨t,ht,htot,?_⟩
  intro a ha ha₁ r₀
  obtain ⟨width,s,hwidth,hs,hμ,scale,relative,use⟩ := chooseWidth a ha ha₁ r₀
  refine ⟨width,s,hwidth,hs,hμ,scale,relative,?_⟩
  intro F H slope e same he initial recur
  refine ⟨(last_error_at_ratios hK δpos.le hτ.le hτ₁ ha₁ ht slope e same initial recur).trans
    (final_error_paid hη hc m),?_⟩
  intro chart c z obs source
  obtain ⟨rows,sum⟩ := use F H slope e same he initial recur chart obs.center c obs.oldOpen obs.oldObserved
    obs.buffer obs.observed obs.openBuffer obs.observedIn obs.pullOpen obs.pullObserved source
  refine ⟨?_,sum⟩
  intro i k hk
  have priced := (rows i).2.2 k hk z obs.sample
  simp only [nativeScale,one_pow,one_mul] at priced
  exact priced.trans (mul_le_mul_of_nonneg_left (share_with_terminal m hη.le) (sq_nonneg _))

end Finite

section Pulse
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold IM ∞ M]
local notation "Debit" => Phase1.CovariantTwoTensorField n M

/-- The held pulse class before the choice of the backward ratios. The
phase lives on the original open material region. -/
structure PreterminalPulseMaterial (n : ℕ) where
  modes : ℕ
  phase : E n → ℝ
  compact domain : Set (E n)
  isCompact : IsCompact compact
  isOpen : IsOpen domain
  included : compact ⊆ domain
  smooth : ContDiffOn ℝ ∞ phase domain
  upper lower rawPrice errorPrice : ℝ
  lower_pos : 0 < lower
  raw_nn : 0 ≤ rawPrice
  error_nn : 0 ≤ errorPrice

/-- A pulse realization on one old-width chart, with the genuine
acceleration, the angle mean and both consecutive maps. The polar shape
error is read from the old map; the new metric increment has no input
bound here. -/
structure PreterminalPulseWindow (D : PreterminalPulseMaterial n) (J : ℕ)
    (maps : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ)
    (chart : OpenPartialHomeomorph M X) (center : X) (width : Width) (ratio error : ℝ) (O S : Set X) where
  old pole : X → Y
  weight : Fin D.modes → X → ℝ
  column : Fin D.modes → X → Y
  amplitude : X → ℝ
  model : X → X →L[ℝ] X →L[ℝ] Y
  previous : Width
  frequency : ℝ
  openBuffer : IsOpen O
  observed : S ⊆ O
  mapsOpen : MapsTo (fun y : X ↦ center+(width:ℝ) • y) O D.domain
  mapsCompact : MapsTo (fun y : X ↦ center+(width:ℝ) • y) S D.compact
  smaller : (width : ℝ) ≤ previous
  unit : (previous : ℝ) ≤ 1
  ratio_eq : (width : ℝ)/(previous : ℝ) = ratio
  frequency_pos : 0 < frequency
  slope_eq : slope i = frequency*(width : ℝ)
  slope_unit : slope i ≤ 1
  error_nn : 0 ≤ error
  smoothOld : ContDiffOn ℝ ∞ old D.domain
  smoothRaw : ContDiffOn ℝ ∞ (fun x ↦ ((pole x,(fun l ↦ weight l x),
    (fun l ↦ weight l x • column l x),amplitude x) : PulseProfileBudget.Raw Y D.modes)) D.domain
  elliptic : ∀ x ∈ D.domain, fderiv ℝ old x ∈ FirstJetClass.firstJets D.upper D.lower
  oldJets : WeightedJetBound (J+1) previous ((fun y : X ↦ center+(width:ℝ) • y) '' S)
    (fderiv ℝ old) D.rawPrice
  rawJets : WeightedJetBound (J+1) previous ((fun y : X ↦ center+(width:ℝ) • y) '' S)
    (fun x ↦ ((pole x,(fun l ↦ weight l x),(fun l ↦ weight l x • column l x),amplitude x) :
      PulseProfileBudget.Raw Y D.modes)) D.rawPrice
  shape : JetBudget J previous D.domain ((fun y : X ↦ center+(width:ℝ) • y) '' S)
    (oldError old frequency model) (D.errorPrice*error)
  partition : ∀ y ∈ O, ∑ l, weight l (center+(width:ℝ) • y) = 1
  normal : ∀ y ∈ O, let x := center+(width:ℝ) • y
    pole x ∈ PolarGap.firstJetNormal (fderiv ℝ old x) ∧
    ∀ l, weight l x ≠ 0 → column l x ∈ PolarGap.firstJetNormal (fderiv ℝ old x)
  annihilates : ∀ y ∈ O, ∀ z w : X, let x := center+(width:ℝ) • y
    inner ℝ (model x z w) (pole x) = 0 ∧ ∀ l, weight l x ≠ 0 → inner ℝ (model x z w) (column l x) = 0
  maximal : chart ∈ IsManifold.maximalAtlas IM ∞ M
  smoothIn : ContMDiff IM IY ∞ (maps i)
  smoothOut : ContMDiff IM IY ∞ (maps (i+1))
  material : Set X
  openMaterial : IsOpen material
  inChart : material ⊆ chart.target
  intoMaterial : MapsTo (fun y : X ↦ center+(width:ℝ) • y) O material
  previousMap : EqOn (maps i ∘ (chart.symm : X → M)) old material
  nextMap : EqOn (maps (i+1) ∘ (chart.symm : X → M))
    (PulsePhysicalStage.physicalMap old (2*Real.pi) (pulseAcceleration pole weight column)
      amplitude D.phase width (slope i)) material
  debit_eq : ∀ y ∈ O, ∀ z w : X, let x := center+(width:ℝ) • y
    chartTensorField chart (fun p ↦ (H i p).toLinearMap₁₂) x z w =
      (slope i)^2 * (PulseStageMetricBudget.debit (pulseAcceleration pole weight column) amplitude D.phase x z w)

/-- A single constant prices every realization from the held pulse class,
even though its maps, source center, two widths and old shape vary. -/
theorem PreterminalPulseMaterial.exists_metric_source (D : PreterminalPulseMaterial n) (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (t : Fin m → ℝ) (width : Fin m → Width)
      (F : ℕ → M → Y) (H : ℕ → Debit) (slope e : ℕ → ℝ) (chart : OpenPartialHomeomorph M X)
      (s : Width) (c z : X) (obs : PreterminalMetricObservation m width s c z) (i : Fin m),
      PreterminalPulseWindow D J F H slope i.val chart (obs.center i) (width i)
        (t i) (e i.val) (obs.oldOpen i) (obs.oldObserved i) →
      PreterminalMetricSource J K t width F H slope e chart obs i := by
  obtain ⟨K,hK,price⟩ := exists_actual_pulse_stage_metric_budget J D.modes D.phase D.compact D.domain
    D.isCompact D.isOpen D.included D.smooth D.upper D.lower D.rawPrice D.errorPrice D.lower_pos D.raw_nn D.error_nn
  refine ⟨K,hK,?_⟩
  intro m t width F H slope e chart s c z obs i w
  have pulse := price w.old w.pole w.weight w.column w.amplitude w.model (obs.center i) (width i)
    w.previous w.frequency (slope i.val) (e i.val) (obs.oldOpen i) (obs.oldObserved i)
    w.openBuffer w.observed w.mapsOpen w.mapsCompact w.smaller w.unit w.frequency_pos w.slope_eq w.slope_unit
    w.error_nn w.smoothOld w.smoothRaw w.elliptic w.oldJets w.rawJets w.shape w.partition w.normal w.annihilates
    M F H slope i.val chart w.maximal rfl w.smoothIn w.smoothOut w.material w.openMaterial w.inChart
    w.intoMaterial w.previousMap w.nextMap w.debit_eq
  simpa only [PreterminalMetricSource,nativeInstallationStage,w.ratio_eq] using pulse.1

/-- One common H6 coefficient for arbitrary selections from a finite pulse
family and the other stage operations with their prescribed old-width
geometric prices. No terminal map has been selected when the common
coefficient is constructed. -/
theorem exists_mixed_preterminal_price {L : Type*} [Fintype L] (D : L → PreterminalPulseMaterial n)
    (J : ℕ) (other : ℝ) (other_nn : 0 ≤ other) :
    ∃ K : ℝ, 0 ≤ K ∧ other ≤ K ∧
      ∀ (m : ℕ) (t : Fin m → ℝ) (width : Fin m → Width) (F : ℕ → M → Y) (H : ℕ → Debit)
        (slope e : ℕ → ℝ) (chart : OpenPartialHomeomorph M X) (s : Width)
        (c z : X) (obs : PreterminalMetricObservation m width s c z) (i : Fin m),
        0 ≤ e i.val+t i+slope i.val →
        ((∃ l, Nonempty (PreterminalPulseWindow (D l) J F H slope i.val chart (obs.center i) (width i)
          (t i) (e i.val) (obs.oldOpen i) (obs.oldObserved i))) ∨
          PreterminalMetricSource J other t width F H slope e chart obs i) →
        PreterminalMetricSource J K t width F H slope e chart obs i := by
  classical
  choose pulse pos use using fun l ↦ (D l).exists_metric_source (M := M) J
  let K := other + ∑ l, pulse l
  have nn : 0 ≤ ∑ l, pulse l := Finset.sum_nonneg (fun l _ ↦ (pos l).le)
  have spare : other ≤ K := le_add_of_nonneg_right nn
  refine ⟨K,other_nn.trans spare,spare,?_⟩
  intro m t width F H slope e chart s c z obs i forcing source
  rcases source with ⟨l,⟨w⟩⟩ | ordinary
  · have row := use l m t width F H slope e chart s c z obs i w
    have ceiling : pulse l ≤ K :=
      (Finset.single_le_sum (fun l _ ↦ (pos l).le) (Finset.mem_univ l)).trans (le_add_of_nonneg_left other_nn)
    exact JetBudget.le row (mul_le_mul_of_nonneg_right ceiling forcing)
  · exact JetBudget.le ordinary (mul_le_mul_of_nonneg_right spare forcing)

end Pulse

section Last
open TerminalMetricBudget TerminalMetricBudget.InstalledPacket
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold IM ∞ M]
variable {Ord Res Ax Mode Site Reg Donor Copy L : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype L]
variable {W : X → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
local notation "Debit" => Phase1.CovariantTwoTensorField n M

/-- The old error on the final packet is the recursion value on its
actual incoming shape. The last ratio is the elected terminal ratio.
There are no size hypotheses on either recorded field. -/
def LastInstallationPacket (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (T l) (data l))
    (hist : L → HistoryPrices) (J m : ℕ) (C a error τ : ℝ)
    (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ) (chart : OpenPartialHomeomorph M X)
    (c : X) (s : Width) (z : X) : Prop :=
  ∃ (l : L) (w : Window Reg (Label (data l)) Donor Copy n (criticalDim n) (criticalDim n)),
    Nonempty (FourPartEntryWindow (S l) J C (hist l) w a) ∧ w.eOld = error ∧ w.t = τ ∧
    TerminalStageReading w (terminalDebit (T l) (data l) a) F H slope m chart ∧
    (s : ℝ) ≤ w.scale ∧ terminalObservation w.center w.scale c s z ∈ w.observations

/-- Identify the scalar recursion value with a bound on the actual old
normal Hessian error on the receiving chart. Its two geometric readings
pay the old rows of the final packet. Numerical fields from the original
window can be rebooked without altering the wave or the adjacent maps. -/
theorem lastInstallationPacket_of_polar_readings
    (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (T l) (data l))
    (hist : L → HistoryPrices) (l : L) (J m q shapeOrder : ℕ) (grade : J ≤ shapeOrder+1)
    (C a error τ : ℝ) (he : 0 ≤ error) (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ)
    (chart : OpenPartialHomeomorph M X) (c z : X) (s : Width)
    (w : Window Reg (Label (data l)) Donor Copy n (criticalDim n) (criticalDim n))
    (loc : HistoryPrices) (geo : FourPartEntryWindow (S l) J C loc w a)
    (p : TerminalShapeBudget.ShapePrices) (frame : TerminalShapeBudget.OldFrame n (criticalDim n) q)
    (raw : TerminalShapeBudget.ShapeInputs shapeOrder (S l).compact (S l).openSet (S l).initial p w frame)
    (width : (w.scale : ℝ) = τ*(raw.previousWidth : ℝ))
    (held : (hist l).Covers (terminalWindowWithOldBounds w p.firsts error))
    (read : TerminalStageReading w (terminalDebit (T l) (data l) a) F H slope m chart)
    (smaller : (s : ℝ) ≤ w.scale) (seen : terminalObservation w.center w.scale c s z ∈ w.observations)
    (model : X → X →L[ℝ] X →L[ℝ] Y) (frequency : ℝ) (d : X) (r : Width) (O B : Set X)
    (prior : JetBudget J nativeScale O B (fun y ↦
      oldError (F m ∘ (chart.symm : X → M)) frequency model (d+(r : ℝ) • y)) error)
    (readers : PreviousShapeReaders w J (fun y ↦
      oldError (F m ∘ (chart.symm : X → M)) frequency model (d+(r : ℝ) • y)) d r O B) :
    LastInstallationPacket (Donor := Donor) (Copy := Copy) T data S hist J m C a error τ F H slope chart c s z := by
  let w' := terminalWindowWithOldBounds w p.firsts error
  have actual : FourPartEntryWindow (S l) J C (hist l) w' a :=
    geo.withOldBounds _ error he (terminalOldJet_of_shape raw grade) (readers.oldRows geo.valid prior) held
  have hratio : w.t = τ := by
    rw [raw.ratio]
    exact (div_eq_iff raw.previousWidth.property.ne').mpr width
  exact ⟨l,w',⟨actual⟩,rfl,hratio,read.withOldBounds _ error,smaller,seen⟩

/-- Because the actual last slope is the reference slope, the leading
terminal share is independent of all the ratios chosen later. The entire
history is measured with m+1 operations in its accounting denominator. -/
theorem exists_last_installation_response (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (T l) (data l))
    (J m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : L → HistoryPrices, ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ 1 ∧
      ∀ (a error τ μ : ℝ), error ≤ cutoff → τ ≤ cutoff → 0 < μ → μ ≤ cutoff →
      ∀ (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ), slope m = μ →
      ∀ (chart : OpenPartialHomeomorph M X) (c : X) (s : Width) (z : X),
        LastInstallationPacket (Donor := Donor) (Copy := Copy) T data S hist J m C a error τ F H slope chart c s z →
        ∀ k ≤ J, ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope m chart c s) z‖ ≤
          initialStageTolerance μ slope (m+1) η m := by
  classical
  let share : L → ℝ := fun _ ↦ η/(((m+1 : ℕ):ℝ)+1)
  have hs : ∀ l, 0 < share l := fun _ ↦ div_pos hη (by positivity)
  choose leading pos prices using fun l ↦ (S l).prices (Donor := Donor) (Copy := Copy) J
  obtain ⟨C,hC,held⟩ := exists_common_terminal_strength leading share (fun l ↦ (pos l).le) hs
  refine ⟨C,hC,?_⟩
  intro hist
  choose response rpos estimate using fun l ↦ prices l C hC (hist l)
  obtain ⟨cut,positive,unit,pay⟩ := exists_common_terminal_cutoff response share rpos hs
  refine ⟨cut,positive,unit,?_⟩
  intro a error τ μ he ht hμ cap F H slope same chart c s z packet k hk
  obtain ⟨l,w,⟨geo⟩,oldEq,ratioEq,read,size,sample⟩ := packet
  have μEq : w.μ = μ := read.strength.symm.trans same
  have rest := pay l w.eOld w.t w.μ (oldEq.trans_le he) (ratioEq.trans_le ht) (μEq.trans_le cap)
  have bound : leading l/C^2+response l*(w.eOld+w.t+w.μ) ≤ share l := by linarith only [held l,rest]
  obtain ⟨jet,reading⟩ := estimate l w a geo
  have row := read.jet reading geo.valid.openDomain geo.valid.observed (JetBudget.le jet bound) c s z sample k hk
  have rel : (s:ℝ)/(w.scale:ℝ) ≤ 1 := (div_le_iff₀ w.scale.property).mpr (by simpa using size)
  have unitWeight : ((s:ℝ)/(w.scale:ℝ))^k ≤ 1 := pow_le_one₀ (div_nonneg s.property.le w.scale.property.le) rel
  have paid := row.trans (mul_le_of_le_one_left (hs l).le unitWeight)
  simpa only [initialStageTolerance,same,div_self hμ.ne',one_pow,one_mul,share] using paid

/-- Choose the terminal strength, held geometry and its response first,
then the old H6 ratios, then the amplitude and the actual widths. The
last packet consumes the same scalar recursion and the same physical
maps as the earlier stage tensors. This admits an empty preterminal
history. The resulting metric rows feed PhysicalSpraySource.install_at_scale. -/
theorem exists_complete_installation_metric_rows (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (T l) (data l))
    (J m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : L → HistoryPrices, ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ 1 ∧
      ∀ K : ℝ, 0 ≤ K → ∀ τ : ℝ, 0 < τ → τ ≤ cutoff →
      let δ := preterminalInitialCutoff m K η cutoff
      ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ δ*(tailRatio τ t i)^2) ∧ 0 < totalRatio τ t ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ r₀ : Width, ∃ (width : Fin m → Width) (s : Width),
          (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧
          let μ := a*totalRatio τ t
          μ = (a/(r₀ : ℝ))*(s : ℝ) ∧ (∀ i, (s : ℝ)/(width i : ℝ) = tailRatio τ t i ∧ (s : ℝ) ≤ width i) ∧
          ∀ (F : ℕ → M → Y) (H : ℕ → Debit) (slope e : ℕ → ℝ),
          (∀ i : Fin m, slope i.val = a*prefixRatio t i) → slope m = μ →
          0 ≤ e 0 → e 0 ≤ δ*(totalRatio τ t)^2 →
          (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i.val)) →
          ∀ (chart : OpenPartialHomeomorph M X) (c z : X)
            (obs : PreterminalMetricObservation m width s c z),
          (∀ i, PreterminalMetricSource J K t width F H slope e chart obs i) →
          LastInstallationPacket (Donor := Donor) (Copy := Copy) T data S hist J m C a (e m) τ F H slope chart c s z →
          ∀ i < m+1, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i chart c s) z‖ ≤
            initialStageTolerance μ slope (m+1) η i := by
  obtain ⟨C,hC,response⟩ := exists_last_installation_response (Donor := Donor) (Copy := Copy) (M := M) T data S J m hη
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨cut,pos,unit,terminal⟩ := response hist
  refine ⟨cut,pos,unit,?_⟩
  intro K K_nn τ hτ cap δ
  obtain ⟨t,ht,tot,plan⟩ := exists_preterminal_rows_and_old_error (n := n) (M := M) J m K η cut τ
    K_nn hη pos hτ (cap.trans unit)
  refine ⟨t,ht,tot,?_⟩
  intro a ha ha₁ r₀
  obtain ⟨width,s,oldWidth,newWidth,μpos,scale,relative,applyRows⟩ := plan a ha ha₁ r₀
  refine ⟨width,s,oldWidth,newWidth,scale,relative,?_⟩
  intro F H slope e compatible last base init recursion chart c z obs sources packet i hi k hk
  obtain ⟨old,prior⟩ := applyRows F H slope e compatible base init recursion
  by_cases pre : i < m
  · exact (prior chart c z obs sources).1 ⟨i,pre⟩ k hk
  · have eq : i = m := by omega
    subst i
    have totalLe : totalRatio τ t ≤ τ :=
      mul_le_of_le_one_right hτ.le (Finset.prod_le_one₀ (fun j _ ↦ (ht j).1.le) (fun j _ ↦ (ht j).2.1))
    have μcap : a*totalRatio τ t ≤ cut :=
      (mul_le_of_le_one_left tot.le ha₁).trans (totalLe.trans cap)
    exact terminal a (e m) τ _ old cap μpos μcap F H slope last chart c s z packet k hk

end Last

#print axioms exists_preterminal_rows_and_old_error
#print axioms PreterminalPulseMaterial.exists_metric_source
#print axioms exists_mixed_preterminal_price
#print axioms lastInstallationPacket_of_polar_readings
#print axioms exists_last_installation_response
#print axioms exists_complete_installation_metric_rows

end CriticalEmbedding.Convergence
end
