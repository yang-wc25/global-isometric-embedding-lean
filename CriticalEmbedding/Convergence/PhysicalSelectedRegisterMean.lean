import CriticalEmbedding.Convergence.PhysicalMeasuredRoomGlue
import CriticalEmbedding.Convergence.PhysicalSelectedSiteSlot
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryFamilies
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain

/-! The native sampled register's zero coefficient on each physical
observer, with the same finite sum on which the receiver was paid. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory FreshRadialWindow
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Pos" => {d : ℝ // 0 < d}
local notation "Demand" => TensorSection (I := 𝓘(ℝ,X)) (M := M)

section Register
set_option Elab.async false
set_option maxRecDepth 4000
variable {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))

variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (Z : ∀ i : I₁, Fin (points i) → angle i → FixedGaussianMaterial (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))
    (jac α : ∀ i, Fin (points i) → ℝ) (intensity : ∀ i, Fin (points i) → angle i → ℝ)

variable (d : ℝ)
local notation "U₀" => selectedSiteRegister atoms Z jac α intensity d

private local instance registerFinMetric (q : ℕ) : MetricSpace (Fin q) :=
  (MetricSpace.induced (fun i : Fin q => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

private theorem unit_index {q : ℕ} (V : GlobalSamplingPrimary (Fin q) n M) :
    (fixedLabelCells q).positions (primaryAtomicLaw (fun _ : Fin q => (1:ℝ))) id V = V := by
  have unit : (fixedLabelCells q).weight (primaryAtomicLaw (fun _ : Fin q => (1:ℝ))) =
      (fun _ => 1) :=
    funext fun j => primaryAtomicLaw_cell_weight (fun _ : Fin q => (1:ℝ)) (fun _ => zero_le_one) j
  cases V with
  | mk re im sre sim =>
    simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,GlobalSamplingPrimary.reweight,
      unit,Function.comp_apply,id_eq,Real.sqrt_one,one_smul] <;> rfl

/-- Coincident spatial centers and repeated angular atoms stay distinct.
The unit index is only an identity on already-weighted *positions*. -/
theorem selected_register_zero (phase : Key → X → ℝ) (clock : Key → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let K := (U₀).carriers phase clock
    let V := fun i p => (atoms i p).positions (selectedSitePrimary Z jac α intensity i p)
    formalTrigMean (physicalGramCoefficients K K e y u v) =
      ∑ i, ∑ p, ∑ a, (V i p).chartMean e a y u v := by
  intro K V
  let J := selectedSiteLayout atoms
  let N := Fintype.card J
  let σ : Fin N ≃ J := (Fintype.equivFin J).symm
  let flat : GlobalSamplingPrimary (Fin N) n M :=
    ⟨fun j => (V (σ j).1.1 (σ j).1.2).realPosition (σ j).2.2,
     fun j => (V (σ j).1.1 (σ j).1.2).imagPosition (σ j).2.2,
     fun j => (V (σ j).1.1 (σ j).1.2).realSmooth (σ j).2.2,
     fun j => (V (σ j).1.1 (σ j).1.2).imagSmooth (σ j).2.2⟩
  let cells := fixedLabelCells N
  let law := primaryAtomicLaw (fun _ : Fin N => (1:ℝ))
  have identity : cells.positions law id flat = flat := unit_index flat
  let mean := fun R : GlobalSamplingPrimary (Fin N) n M =>
    let W : QuarticWeight n M :=
      ⟨N,0,R.realPosition,R.imagPosition,contMDiff_const,R.realSmooth,fun _ => d^2⟩
    let C := LiftedWeightCarriers.integer W sampledPrimaryLabel phase clock
    formalTrigMean (physicalGramCoefficients C C e y u v)
  let diag := fun R : GlobalSamplingPrimary (Fin N) n M =>
    ∑ j, R.chartMean e j y u v
  have checked := sampled_registered_zero_coefficient cells law id flat
    (fun _ => d^2) phase clock e y u v
  have result : mean flat = diag flat :=
    (congrArg mean identity.symm).trans (checked.trans (congrArg diag identity))
  let read := fun j : J => (V j.1.1 j.1.2).chartMean e j.2.2 y u v
  calc
    _ = ∑ a : Fin N, read (σ a) := result
    _ = ∑ j : J, read j := σ.sum_comp read
    _ = _ := by
      change (∑ j : (Σ p : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms p.1 p.2).count),
        read j) = _
      rw [Fintype.sum_sigma]
      simp_rw [Fintype.sum_prod_type,Fin.sum_univ_one]
      rw [Fintype.sum_sigma]
#print axioms selected_register_zero

/-- The secondary register is a relabeling of this very weight.  The
phase and wavelength must both be conjugated by the same permutation. -/
private theorem same_carrier_reindex {W : QuarticWeight n M}
    {A B : WeightCarrierTable W}
    (left : LiftedWeightCarriers A (Key →₀ ℤ))
    (right : LiftedWeightCarriers B (Key →₀ ℤ))
    (same : B = A) (ρ : (Key →₀ ℤ) →+ (Key →₀ ℤ)) (inj : Injective ρ)
    (labels : ∀ i, right.label i = ρ (left.label i))
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    formalTrigMean (physicalGramCoefficients right right e y u v) =
    formalTrigMean (physicalGramCoefficients left left e y u v) := by
  subst B
  exact registered_self_gram_mean left right ρ inj labels e y u v

private theorem same_velocities {W : QuarticWeight n M} (A B : WeightCarrierTable W)
    (same : ∀ i x, A.phase i x = B.phase i x) : A = B := by
  cases A with
  | mk a ha =>
    cases B with
    | mk b hb =>
      have eq : a = b := funext (fun i => funext (same i))
      subst b
      rfl

theorem selected_secondary_zero (φ : Key → X → ℝ) (wave : Key → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let W : Weight := ⟨(U₀).weight,fun i => Finsupp.single (.inr i.val) 1⟩
    let D₀ := W.carriers φ wave
    let V := fun i p => (atoms i p).positions (selectedSitePrimary Z jac α intensity i p)
    formalTrigMean (physicalGramCoefficients D₀ D₀ e y u v) =
      ∑ i, ∑ p, ∑ a, (V i p).chartMean e a y u v := by
  intro W D₀ V
  let swap : Key ↪ Key := (Equiv.sumComm ℕ ℕ).toEmbedding
  let ρ : (Key →₀ ℤ) →+ (Key →₀ ℤ) := Finsupp.embDomain.addMonoidHom swap
  have inj : Injective ρ := Finsupp.embDomain_injective swap
  have relabel (i : Fin (U₀).weight.count) :
      W.label i = (sampledPrimaryLabel i).embDomain swap := by
    change Finsupp.single (.inr i.val : Key) (1:ℤ) = _
    simp [sampledPrimaryLabel,swap]
  have table : WeightCarrierTable.integer W.weight W.label φ wave =
      WeightCarrierTable.integer (U₀).weight sampledPrimaryLabel (φ ∘ Sum.swap) (wave ∘ Sum.swap) := by
    apply same_velocities
    intro i x
    change materialIntegerPhase (W.label i) φ wave x =
      materialIntegerPhase (sampledPrimaryLabel i) (φ ∘ Sum.swap) (wave ∘ Sum.swap) x
    rw [relabel]
    unfold materialIntegerPhase
    rw [Finsupp.prod_embDomain] <;> rfl
  let primary := (U₀).carriers (φ ∘ Sum.swap) (wave ∘ Sum.swap)
  exact (same_carrier_reindex primary D₀ table ρ inj relabel e y u v).trans
    (selected_register_zero atoms Z jac α intensity d (φ ∘ Sum.swap) (wave ∘ Sum.swap) e y u v)
#print axioms selected_secondary_zero

variable [CompactSpace M] [DecidableEq L]
variable (phase : Key → M → ℝ) (clock : Key → ℝ)

theorem selected_register_mean (o : L) (y u v : X) :
    let site := base.withMaterialPhases phase clock
    let e := site.chart o
    let V := fun i p => (atoms i p).positions (selectedSitePrimary Z jac α intensity i p)
    (mixedChartLift site U₀ U₀ U₀ (0 : Fin 2).castSucc).formalMean o e u v y =
      quarticPacketComponent e u v site.demand.val y -
        ∑ i, ∑ p, ∑ a, (V i p).chartMean e a y u v := by
  intro site e V
  exact congrArg (fun q : ℝ => quarticPacketComponent e u v site.demand.val y-q)
    (selected_register_zero atoms Z jac α intensity d (site.phase o) (site.wavelength o) e y u v)
#print axioms selected_register_mean

/-- Pay the signed defect, not the whole tensor, before the observation
sum. No inverse of the gain or of the center mask occurs. -/
theorem measured_register_residual (H : I₁ → Demand) (gain : ℝ) (o : L)
    {m : ℕ} {w : Pos} {x : X} (u v : X) {A : ℝ} :
    let site := base.withMaterialPhases phase clock
    let e := site.chart o
    let V := fun i p => (atoms i p).positions (selectedSitePrimary Z jac α intensity i p)
    let target := fun y => quarticPacketComponent e u v site.demand.val y -
      ∑ i, chartTensorField e (H i) y u v
    x ∈ e.target →
    ForcingJet m w e.target {x}
      (fun y => ∑ i, measuredCompactError (V i) (H i) gain e y u v) A →
    ForcingJet m w e.target {x} (fun y => gain*
      ((mixedChartLift site U₀ U₀ U₀ (0 : Fin 2).castSucc).formalMean o e u v y - target y)) A := by
  intro site e V target hx paid
  have sub := singleton_subset_iff.mpr hx
  refine ForcingJet.congr e.open_target sub (ForcingJet.neg e.open_target sub paid) ?_
  intro y _
  have mean := selected_register_mean atoms Z jac α intensity d phase clock o y u v
  change (mixedChartLift site U₀ U₀ U₀ (0 : Fin 2).castSucc).formalMean o e u v y =
    quarticPacketComponent e u v site.demand.val y -
      ∑ i, ∑ p, ∑ a, (V i p).chartMean e a y u v at mean
  dsimp only [Pi.neg_apply]
  rw [mean]
  simp only [target,Pi.neg_apply,measuredCompactError,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,← Finset.mul_sum,Finset.sum_sub_distrib]
  ring
#print axioms measured_register_residual

/-- Uniform positivity and width comparison on the actual fourth
clock.  This estimate is independent of the center gate, even at zero. -/
theorem selected_gain_width {a e σ : ℝ} (ap : 0 < a) (small : a ≤ 1)
    (he : 0 ≤ e) (hs : 0 ≤ σ) :
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e+2*σ))
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    1 ≤ gain ∧ 0 ≤ d^2 ∧ d^2 ≤ w := by
  intro w d gain
  have pw : 0 < a^e := Real.rpow_pos_of_pos ap _
  have sw : a^e ≤ 1 := Real.rpow_le_one ap.le small he
  have neg {x t : ℝ} (p : 0 < x) (s : x ≤ 1) (non : t ≤ 0) : 1 ≤ x^t := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge p s non
  have sq : d^2 = a^(e+2*σ) := Real.sq_sqrt (Real.rpow_nonneg ap.le _)
  refine ⟨one_le_mul_of_one_le_of_one_le (neg pw sw (by norm_num))
    (neg ap small (neg_nonpos.mpr (by positivity))),sq_nonneg _,?_⟩
  have unit : w ≤ 1 := (Real.sqrt_le_sqrt sw).trans_eq Real.sqrt_one
  rw [sq]
  apply (Real.rpow_le_rpow_of_exponent_ge ap small
    (show e ≤ e+2*σ from le_add_of_nonneg_right (by positivity))).trans
  exact (Real.sq_sqrt pw.le).symm.le.trans
    (by rw [pow_two]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) unit)
#print axioms selected_gain_width

/-- Restrict the actual normalized error to the smaller observation
width.  Only the global gain (which is at least one) is inverted. -/
private theorem positive_gain_jet {m : ℕ} {w : Pos} {Ω : Set X}
    {z : X} {price gain δ : ℝ} {g : X → ℝ} (op : IsOpen Ω) (hz : z ∈ Ω)
    (paid : ForcingJet m w Ω {z} (fun y => gain * g y) price)
    (one : 1 ≤ gain) (dn : 0 ≤ δ) (scale : δ ≤ w) (k : ℕ) (hk : k ≤ m) :
    Nonempty (QuarticComponentJet g z k δ price) := by
  have gp := zero_lt_one.trans_le one
  have sj := ForcingJet.scale op (singleton_subset_iff.mpr hz) gain⁻¹ paid
  have eq : gain⁻¹ • (fun y => gain * g y) = g := by
    funext y
    change gain⁻¹ * (gain * g y) = g y
    rw [← mul_assoc,inv_mul_cancel₀ gp.ne',one_mul]
  rw [eq] at sj
  have bound : |gain⁻¹| * price ≤ price := by
    rw [abs_of_pos (inv_pos.mpr gp)]
    exact mul_le_of_le_one_left paid.budget.2.1 (inv_le_one_of_one_le₀ one)
  have smooth : ContDiffOn ℝ k g Ω := sj.smooth.of_le (by simp)
  refine ⟨⟨Ω,op,hz,smooth z hz,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op hz]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dn scale k) (norm_nonneg _)).trans
    ((sj.budget.2.2 k hk z (mem_singleton z)).trans bound)

/-- This is the *first* of the two error jets of the fourth normal
consumer.  It does not pay the residual after the independent strain,
and its one-eighth weight is not the primary nine-eighths requirement. -/
theorem selected_secondary_component (H : I₁ → Demand) (gain : ℝ) (o : L)
    {m : ℕ} {w : Pos} {x : X} (u v : X) {A δ : ℝ} :
    let site := base.withMaterialPhases phase clock
    let e := site.chart o
    let physical := fun y => ∑ i, chartTensorField e (H i) y u v
    let V := fun i p => selectedSitePrimary Z jac α intensity i p
    let sample := fun y => ∑ i, ∑ p, (atoms i p).diagonal (V i p) e y u v
    let W : Weight := ⟨(U₀).weight,fun i => Finsupp.single (.inr i.val) 1⟩
    x ∈ e.target →
    ForcingJet m w e.target {x} (fun y => gain *
      ((mixedChartLift site U₀ U₀ U₀ (0 : Fin 2).castSucc).formalMean o e u v y -
        (quarticPacketComponent e u v site.demand.val y - physical y))) A →
    1 ≤ gain → 0 ≤ δ → δ ≤ w →
    (∀ (φ : Key → X → ℝ) (wave : Key → ℝ) (y : X),
      let C := W.carriers φ wave
      formalTrigMean (physicalGramCoefficients C C e y u v) = sample y) ∧
    ∀ k ≤ m, Nonempty (QuarticComponentJet (fun y => physical y - sample y) x k δ A) := by
  intro site e physical V sample W hx paid one dn scale
  have formula (y : X) : sample y =
      ∑ i, ∑ p, ∑ j, ((atoms i p).positions (V i p)).chartMean e j y u v := by
    simp only [sample,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]
  constructor
  · intro φ wave y C
    rw [formula]
    exact selected_secondary_zero atoms Z jac α intensity d φ wave e y u v
  · intro k hk
    apply positive_gain_jet (w:=w) (gain:=gain) e.open_target hx _ one dn scale k hk
    refine ForcingJet.congr e.open_target (singleton_subset_iff.mpr hx) paid ?_
    intro y _
    have read := selected_register_mean atoms Z jac α intensity d phase clock o y u v
    change (mixedChartLift site U₀ U₀ U₀ (0 : Fin 2).castSucc).formalMean o e u v y =
      quarticPacketComponent e u v site.demand.val y -
        ∑ i, ∑ p, ∑ j, ((atoms i p).positions (V i p)).chartMean e j y u v at read
    dsimp only
    rw [read,formula]
    ring
#print axioms selected_secondary_component

/-- Pay the actual scalar*normalized-bill variant without treating
the gain twice: the centers and the two phases are unchanged. -/
theorem selected_secondary_powered (H : I₁ → Demand) (gain : ℝ) (o : L)
    {m : ℕ} {w : Pos} {x : X} (u v : X) {A δ : ℝ}
    (hj : ∀ i p, 0 ≤ jac i p) (hi : ∀ i p θ, 0 ≤ intensity i p θ) :
    let site := base.withMaterialPhases phase clock
    let e := site.chart o
    let physical := fun y => ∑ i, chartTensorField e (H i) y u v
    let bill := fun i p θ => gain * intensity i p θ
    let prim := fun i p => selectedSitePrimary Z jac α bill i p
    let sample := fun y => ∑ i, ∑ p, (atoms i p).diagonal (prim i p) e y u v
    let packed := selectedSiteRegister atoms Z jac α bill d
    let W : Weight := ⟨packed.weight,fun i => Finsupp.single (.inr i.val) 1⟩
    x ∈ e.target →
    ForcingJet m w e.target {x} (fun y => gain *
      ((mixedChartLift site U₀ U₀ U₀ (0 : Fin 2).castSucc).formalMean o e u v y -
        (quarticPacketComponent e u v site.demand.val y - physical y))) A →
    0 ≤ gain → 0 ≤ δ → δ ≤ w →
    (∀ (φ : Key → X → ℝ) (wave : Key → ℝ) (y : X),
      let C := W.carriers φ wave
      formalTrigMean (physicalGramCoefficients C C e y u v) = sample y) ∧
    ∀ k ≤ m, Nonempty (QuarticComponentJet
      (fun y => gain * physical y - sample y) x k δ A) := by
  intro site e physical bill prim sample packed W hx paid gp dn scale
  let V := fun i p => (atoms i p).positions (selectedSitePrimary Z jac α intensity i p)
  have pair (i : I₁) (p : Fin (points i)) (a : Fin (atoms i p).count) (y : X) :
      ((atoms i p).positions (prim i p)).chartMean e a y =
        gain • (V i p).chartMean e a y := by
    let Q := atoms i p
    have left : ((atoms i p).positions (prim i p)).chartMean e a y =
        (Q.weight a * (jac i p * ((α i p)^2 * bill i p (Q.point a)))) •
          (FixedGaussianMaterial.family (Z i p)).chartMean e (Q.point a) y :=
      freshRadialPhysical_chart (Z i p) (α i p) (bill i p) Q.point Q.weight (hj i p)
        (fun θ => mul_nonneg gp (hi i p θ)) (fun k => (Q.positive k).le) e a y
    have right : (V i p).chartMean e a y =
        (Q.weight a * (jac i p * ((α i p)^2 * intensity i p (Q.point a)))) •
          (FixedGaussianMaterial.family (Z i p)).chartMean e (Q.point a) y :=
      freshRadialPhysical_chart (Z i p) (α i p) (intensity i p) Q.point Q.weight (hj i p)
        (hi i p) (fun k => (Q.positive k).le) e a y
    rw [left,right,smul_smul]
    congr 1
    dsimp only [bill]
    ring
  constructor
  · intro φ wave y C
    simp only [sample,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]
    exact selected_secondary_zero atoms Z jac α bill d φ wave e y u v
  · intro k hk
    have same (y : X) : sample y =
        gain * (∑ i, ∑ p, ∑ a, (V i p).chartMean e a y u v) := by
      simp only [sample,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply,
        pair,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    have jet : ForcingJet m w e.target {x} (fun y => gain * physical y - sample y) A := by
      refine ForcingJet.congr e.open_target (singleton_subset_iff.mpr hx) paid ?_
      intro y _
      have read := selected_register_mean atoms Z jac α intensity d phase clock o y u v
      change (mixedChartLift site U₀ U₀ U₀ (0 : Fin 2).castSucc).formalMean o e u v y =
        quarticPacketComponent e u v site.demand.val y -
          ∑ i, ∑ p, ∑ a, (V i p).chartMean e a y u v at read
      dsimp only
      rw [same,read]
      ring
    have smooth : ContDiffOn ℝ k (fun y => gain * physical y - sample y) e.target :=
      jet.smooth.of_le (by simp)
    refine ⟨⟨e.target,e.open_target,hx,smooth x hx,?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k e.open_target hx]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dn scale k) (norm_nonneg _)).trans
      (jet.budget.2.2 k hk x (mem_singleton x))
#print axioms selected_secondary_powered

end Register

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M] [DecidableEq L]

/-- A true register with the closed-mask guard on *positions* but the
original squared mask on the uncut finite sum.  Only the difference
from the physical demand correction is transported between charts. -/
theorem selected_register_observer (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (base : MixedPhysicalSite Key L n M), base.atlas = A →
    ∀ (j : L) (w : Pos), (w:ℝ) ≤ 1 →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X) (cap : ℕ)
      (mask : I → M → ℝ) (O : I → Set X) (gain tailFee lowFee : ℝ),
    let f := base.chart j
    let e := fun i => base.chart (owner i)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (mask i)
    (∀ p : M, (Finset.univ.filter (fun i : I =>
      p ∈ tsupport (materialPhysicalBump (e i) (center i) w))).card ≤ cap) →
    (∀ i, K i = tsupport (materialPhysicalBump (e i) (center i) w)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    0 ≤ tailFee → 0 ≤ lowFee →
    ∀ {angle : I → Type*} [∀ i, MeasurableSpace (angle i)] {law : ∀ i, Measure (angle i)}
      {count : I → ℕ} (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
      (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial base)
      (z₀ : ∀ i, Fin (count i) → X) (r d jac : ℝ)
      (intensity : ∀ i, Fin (count i) → angle i → ℝ)
      (H : I → Demand)
      (raw : ∀ i t, Fin (atoms i t).count → Fin n → Fin n → X → ℝ)
      (other : Key → M → ℝ) (later : Key → ℝ),
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (z₀ i t) r
    let mass := fun i t k => (atoms i t).weight k *
      (jac * ((part i (z₀ i t))^2 * intensity i t ((atoms i t).point k)))
    let V := fun i t => (atoms i t).positions
      (selectedSitePrimary Z (fun _ _ => jac) α intensity i t)
    let U := selectedSiteRegister atoms Z (fun _ _ => jac) α intensity d
    let site := base.withMaterialPhases (selectedSitePhases atoms Z α other)
      (selectedSiteWaves atoms d later)
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) r) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a l,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (b a) (b l)-mass i t k*raw i t k a l y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*((∑ t, ∑ k, mass i t k*raw i t k a l y)-
        chartTensorField (e i) (H i) y (b a) (b l))) lowFee) →
    ∀ z ∈ base.obs j, ∀ u v : X,
      ForcingJet m w f.target {z} (fun y => gain*
        ((mixedChartLift site U U U (0 : Fin 2).castSucc).formalMean j f u v y -
        (quarticPacketComponent f u v site.demand.val y - ∑ i, chartTensorField f (H i) y u v)))
        ((cap:ℝ)*(C*(tailFee+lowFee)*(‖u‖*‖v‖))) := by
  obtain ⟨C,hC,solve⟩ := measured_room_rates A body closed inside m
  refine ⟨C,hC,?_⟩
  intro base eqA
  subst A
  intro j w hw I _ owner center cap mask O gain tailFee lowFee f e b K overlap same bodyK op hp lp
    angle _ law count atoms Z z₀ r d jac intensity H raw other later part α mass V U site
    names safe off charge z hz u v
  have active : ∀ i, K i ⊆ (e i).source := fun i => (bodyK i).trans (inside (owner i))
  have sparsity (p : M) : (Finset.univ.filter (fun i : I => p ∈ K i)).card ≤ cap := by
    refine (Finset.card_le_card ?_).trans (overlap p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(same i) ▸ (Finset.mem_filter.mp hi).2⟩
  have hits : z ∈ f.target := nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff j) _ _ hz
  refine measured_register_residual atoms Z (fun _ _ => jac) α intensity d
    (selectedSitePhases atoms Z α other) (selectedSiteWaves atoms d later) H gain j u v hits ?_
  refine solve base.center base.scale base.smallScale j w hw owner cap K O gain tailFee lowFee
    sparsity (fun i => isClosed_tsupport (mask i)) bodyK op hp lp V H mass raw ?_ off charge z hz u v
  intro i t k
  exact selected_material_support (e i) (mask i) (active i) (Z i t) (z₀ i t) r
    (names i t) (safe i t) jac (intensity i t) (atoms i t).point (atoms i t).weight k
#print axioms selected_register_observer

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
