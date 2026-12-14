import CriticalEmbedding.Feedback.HistoryGroundJet
import CriticalEmbedding.Feedback.HistoryNativeBounds
import CriticalEmbedding.Feedback.PhysicalSelectedPrice

/-! A prior price for the actual triangular system of a single local
Haar table. Every use of a term of strictly positive order decreases
the remaining derivative depth by exactly the width and offset orders.
No spatial partition, extra observation map or additional draw enters
this recursion. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev historyFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev historyFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] historyFormNorm historyFormSeminorm

private abbrev historyFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] historyFormSpace

private abbrev historyStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] historyStressReaderNorm

namespace SpatialGaussianFamily

/-- Count the true Haar and spatial integrations separately, then sum
over the bounded number of labels and all complementary derivatives. -/
def flightMomentPrice (n count q : ℕ) (rate mass B : ℝ) : ℝ :=
  ((count:ℝ)*((q+1:ℕ):ℝ)) *
    ((1*(B*mass)*Real.exp (1+1/(2*(rate/2)))) * normalEnvelopeMass n ((rate/2)/2))

/-- Purely numerical recursion. The source charge takes as inputs
the remaining derivative order and the already known target price. -/
def localFlightPrice (n count depth : ℕ) (initial rate mass : ℝ)
    (source : ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  Nat.strongRecOn k (fun j prior =>
    match j with
    | 0 => initial
    | d+1 => ∑ b : Fin (d+1),
        let p := (d+1)-(b.val+1)
        flightMomentPrice n count (b.val+1) rate mass
          (source (depth-p) (prior p (by unfold p; omega))))

theorem local_flight_price_zero (n count depth : ℕ) (initial rate mass : ℝ)
    (source : ℕ → ℝ → ℝ) :
    localFlightPrice n count depth initial rate mass source 0 = initial := by
  rw [localFlightPrice,Nat.strongRecOn_eq] <;> rfl

theorem local_flight_price_succ (n count depth : ℕ) (initial rate mass : ℝ)
    (source : ℕ → ℝ → ℝ) (d : ℕ) :
    let price := localFlightPrice n count depth initial rate mass source
    price (d+1) = ∑ b : Fin (d+1),
      let p := (d+1)-(b.val+1)
      flightMomentPrice n count (b.val+1) rate mass (source (depth-p) (price p)) := by
  intro price
  rw [show price (d+1) = localFlightPrice n count depth initial rate mass source (d+1) from rfl,
    localFlightPrice,Nat.strongRecOn_eq] <;> rfl

#print axioms local_flight_price_zero
#print axioms local_flight_price_succ

variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

variable (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
local notation "Cov" => StrongDual ℝ S
local notation "Z" => P × (ℝ × X)
local notation "O" => «D».domain

def flightMomentField (t : MeanIntensityField A) (q : ℕ) (x : X) : Cov :=
  ∑ a, ∑ j : Fin (q+1), ∫ y, G.nativeReading pol a t j.val (q-j.val) y x

/-- Contraction by the actual moment operator at every point in the
room. The nonuniform smooth-extension fee is discarded. -/
theorem flight_moment_jet (t : MeanIntensityField A) (E₀ : ∀ a, G.Coefficients a t)
    (v : Pos) (ℓ q N count : ℕ) (size : Fintype.card I ≤ count)
    {rate mass B : ℝ} (hc : 0 < rate) (hb : 0 ≤ B)
    (law : G.law₀.real univ ≤ mass)
    (transport : ∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (paid : ∀ a, ∀ θ : Kθ, ∀ z ∈ O, ∀ y : X, ∀ k ≤ N+q,
      ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k (E₀ a).historyTensor ((θ.val,(0,z)),y)‖ ≤
        B*Real.exp (-(rate/2)*‖y‖^2)) :
    ForcingJet N v O O ((v:ℝ)^(ℓ+q) • G.flightMomentField pol t q)
      (flightMomentPrice n count q rate mass B) := by
  let term := fun p : I × Fin (q+1) => G.nativeReading pol p.1 t p.2.val (q-p.2.val)
  let atom := fun p : I × Fin (q+1) => fun x : X => (v:ℝ)^(ℓ+q) • ∫ y, term p y x
  let B₀ := 1*(B*mass)*Real.exp (1+1/(2*(rate/2)))
  let fee := B₀*normalEnvelopeMass n ((rate/2)/2)
  have hm : 0 ≤ mass := measureReal_nonneg.trans law
  have non : 0 ≤ B₀ := by unfold B₀; positivity
  have nn : 0 ≤ fee := mul_nonneg non (normalEnvelopeMass_nonneg ..)
  have atomPaid (p : I × Fin (q+1)) : ForcingJet N v O O (atom p) fee := by
    have hT : ‖(G.transport p.1).toContinuousLinearMap‖ ≤ 1 := by
      rw [transport]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Cov)
    have rows (m : ℕ) : Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ O volume (term p)) := by
      obtain ⟨_,_,buy⟩ := G.exists_nativeReading_rows pol p.1 t (E₀ p.1)
        p.2.val (q-p.2.val) m
      obtain ⟨R,_⟩ := buy ⟨1,one_pos⟩ le_rfl
      exact ⟨R⟩
    apply normal_integrated_jet «D».openDomain rows N v (pow_pos v.property (ℓ+q)) non
      (half_pos (half_pos hc))
    have read := G.native_history_price pol p.1 t (E₀ p.1) v ℓ p.2.val (q-p.2.val) N
      hb (half_pos hc) hT law (fun θ z hz y k hk => paid p.1 θ z hz y k (by omega))
    rw [show ℓ+p.2.val+(q-p.2.val) = ℓ+q by have h := p.2.isLt; omega] at read
    exact read
  have total := ForcingJet.sum «D».openDomain Subset.rfl Finset.univ atom
    (fun _ => fee) (fun p _ => atomPaid p)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul] at total
  have bound : (Fintype.card I:ℝ)*((q+1:ℕ):ℝ)*fee ≤ flightMomentPrice n count q rate mass B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast size)
      (Nat.cast_nonneg _)) nn
  refine ForcingJet.congr «D».openDomain Subset.rfl (total.increase bound) ?_
  intro x _
  simp only [Pi.smul_apply,flightMomentField,Finset.smul_sum,Fintype.sum_prod_type,atom,term]

#print axioms flight_moment_jet

/-- Restricting the purchase to fewer derivatives never changes the
centre scale or the numerical price. -/
private theorem reduce_flight_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p m : ℕ} {v : Pos} {W : Set X} {f : X → Y} {R : ℝ}
    (h : ForcingJet m v W W f R) (le : p ≤ m) : ForcingJet p v W W f R :=
  ⟨h.smooth,h.smooth.of_le (by simp),h.budget.2.1,fun k hk => h.budget.2.2 k (hk.trans le)⟩

def historySourceRate (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (rate joint : ℝ) (hc : 0 < rate)
    (C R mass : ℝ) (j : ℕ) (B : ℝ) : ℝ :=
  flightSourcePrice tensor rate
    (max (max 1 (mass*(|C| * R+(2:ℝ)^j*R*B))) joint) hc j

theorem history_source_rate_nonneg (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (rate joint : ℝ) (hc : 0 < rate) (C R mass : ℝ) (j : ℕ) (B : ℝ) :
    0 ≤ historySourceRate tensor rate joint hc C R mass j B :=
  flight_source_price_nonneg _ _ _ hc _ (zero_le_one.trans
    ((le_max_left _ _).trans (le_max_left _ _)))

#print axioms history_source_rate_nonneg

variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

/-- The inductive step uses only strictly earlier target prices.
Positive width and spatial order q spend q of the previous derivative
budget. The statement is for a representative on the full material
space, with the estimate only on the open physical room. -/
private theorem triangular_flight_price (depth count : ℕ)
    (v : Pos) (size : Fintype.card I ≤ count) (rate mass initial : ℝ) (hc : 0 < rate)
    (law : G.law₀.real univ ≤ mass)
    (transport : ∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (target : ForcingJet depth v O O (chartTensorField (site.chart i) T.val) initial)
    (H : ℕ → X → Cov) (same : ∀ j (z : O), H j z.val = (history j).1 z)
    (E₀ : ∀ j a, G.Coefficients a (history j).2)
    (source : ℕ → ℝ → ℝ) (nn : ∀ j B, 0 ≤ source j B)
    (propagate : ∀ p ≤ depth, ∀ B, ForcingJet (depth-p) v O O ((v:ℝ)^p • H p) B →
      ∀ a, ∀ θ : Kθ, ∀ x ∈ O, ∀ y : X, ∀ k ≤ depth-p,
        ((v:ℝ)^p*(v:ℝ)^k)*‖iteratedFDeriv ℝ k (E₀ p a).historyTensor ((θ.val,(0,x)),y)‖ ≤
          source (depth-p) B*Real.exp (-(rate/2)*‖y‖^2)) :
    let price := localFlightPrice n count depth (‖integerFeedbackStressRead «D».stress‖*initial)
      rate mass source
    ∀ j ≤ depth, ForcingJet (depth-j) v O O ((v:ℝ)^j • H j) (price j) := by
  intro price j
  induction j using Nat.strong_induction_on with
  | h j previous =>
    intro fit
    cases j with
    | zero =>
      dsimp only [price]
      rw [local_flight_price_zero,Nat.sub_zero,pow_zero,one_smul]
      have seed := ForcingJet.linear «D».openDomain Subset.rfl
        (integerFeedbackStressRead «D».stress) target
      refine ForcingJet.congr «D».openDomain Subset.rfl seed ?_
      intro x hx
      rw [← «D».readGlobalMeanTensor_eq_fixedStressRead]
      exact (same 0 ⟨x,hx⟩).trans (congrFun (constructedMeanGrade_initial A
        (fun z => «D».readGlobalMeanTensor T z.val) C (G.table pol).operator).1 ⟨x,hx⟩)
    | succ j =>
      let prev := fun b : Fin (j+1) => (j+1)-(b.val+1)
      let term := fun b : Fin (j+1) =>
        (v:ℝ)^(j+1) • G.flightMomentField pol (history (prev b)).2 (b.val+1)
      let fee := fun b : Fin (j+1) => flightMomentPrice n count (b.val+1) rate mass
        (source (depth-prev b) (price (prev b)))
      have earlier (b : Fin (j+1)) : prev b < j+1 := by unfold prev; omega
      have stage (b : Fin (j+1)) : ForcingJet (depth-(j+1)) v O O (term b) (fee b) := by
        have hp := (earlier b).le.trans fit
        have eq : prev b+(b.val+1) = j+1 := by unfold prev; omega
        have use := propagate (prev b) hp _ (previous _ (earlier b) hp)
        have read := G.flight_moment_jet pol _ (E₀ (prev b)) v (prev b) (b.val+1)
          (depth-(j+1)) count size hc (nn (depth-prev b) (price (prev b))) law transport
          (fun a θ x hx y k hk => use a θ x hx y k (by omega))
        rw [eq] at read
        exact read
      have total := ForcingJet.sum «D».openDomain Subset.rfl Finset.univ term fee (fun b _ => stage b)
      have update : price (j+1) = ∑ b, fee b :=
        local_flight_price_succ n count depth _ rate mass source j
      rw [update]
      refine ForcingJet.congr «D».openDomain Subset.rfl
        (ForcingJet.neg «D».openDomain Subset.rfl total) ?_
      intro x hx
      let z : O := ⟨x,hx⟩
      change (v:ℝ)^(j+1) • H (j+1) z.val = -(∑ b, term b z.val)
      rw [same,constructedMeanGrade_higher,smul_neg,Finset.smul_sum]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro b _
      rw [G.flight_operator_integral pol _ _ (E₀ (prev b))] <;> rfl

/-- Prices of the normalized local history and of all original
native readings at once. Use the purchased angular germ, selected
template and incoming tensor on their own room. No bound for a
higher target, a history tensor, or a native moment is an input.

The first argument of the numerical price function is the fixed
stress tensor, independent of the realization of the room. -/
theorem paid_local_flight
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : «D».stress = tensor)
    (degree N count : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1) (size : Fintype.card I ≤ count)
    (rate joint R mass initial : ℝ) (hc : 0 < rate)
    (compact : IsCompact (closure O)) (collar : closure O ⊆ (site.chart i).target)
    (regular : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target)
    (target : ForcingJet (N+degree) v O O (chartTensorField (site.chart i) T.val) initial)
    (unit : ∀ a, G.Coefficients a unitIntensity)
    (thick : ∀ a, closure O ⊆ interior (unit a).compactCenters)
    (density : I → ℝ) (fixed : ∀ a, (unit a).density = fun _ => density a)
    (cost : ∀ a, |density a| ≤ mass) (law : G.law₀.real univ ≤ mass)
    (transport : ∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (offset : ∀ a, ForcingJet (N+degree) v O O (geo a).offset R)
    (response : ∀ a, ForcingJet (N+degree) v O O (geo a).response R)
    (l : ∀ a, Fin (G.menu a).size) (single : ∀ a, (G.menu a).size = 1)
    (cut : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : ∀ a, (G.menu a).coordinate = (groundParameterMenu n rate joint hc).coordinate)
    (grade : ∀ a, (G.menu a).grade = fun _ => 0)
    (powers : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (germ : ∀ a, ∀ θ : Kθ, ∀ x ∈ O, ∀ᶠ p in 𝓝 (θ.val,((0:ℝ),x)),
      ((unit a).raw p).width = p.2.1 ∧ ((unit a).raw p).weight = 1)
    (shape : ∀ a, WeightedJetBound (N+degree) v {p : Z | p.1 ∈ Kθ ∧ p.2.2 ∈ O}
      (flightRawShape (l a) (unit a).raw) joint)
    (floor : ∀ a, ∀ θ : Kθ, ∀ x ∈ O, ∀ y : X,
      rate*‖y‖^2 ≤ ((unit a).raw (θ.val,(0,x))).damping y y) :
    let depth := N+degree
    let source := historySourceRate tensor rate joint hc C R mass
    let price := localFlightPrice n count depth (‖integerFeedbackStressRead tensor‖*initial)
      rate mass source
    let B := fun p => source (depth-p) (price p)
    ∃ H : ℕ → X → Cov, ∃ reg : ∀ j, ContDiff ℝ ∞ (H j),
    ∃ same : ∀ j (z : O), H j z.val = (history j).1 z,
      let E₀ := fun j => G.flightGradeCoefficients pol T C unit geo j (H j) (reg j) (same j)
      (∀ j ≤ depth, ForcingJet (depth-j) v O O ((v:ℝ)^j • H j) (price j)) ∧
      (∀ j ≤ degree, ForcingJet N v O O ((v:ℝ)^j • H j) (price j)) ∧
      (∀ p ≤ depth, ∀ a, ∀ θ : Kθ, ∀ x ∈ O, ∀ y : X, ∀ b ≤ depth-p,
        ((v:ℝ)^p*(v:ℝ)^b)*‖iteratedFDeriv ℝ b (E₀ p a).historyTensor ((θ.val,(0,x)),y)‖ ≤
          B p*Real.exp (-(rate/2)*‖y‖^2)) ∧
      (∀ j ≤ degree, G.NativeHistoryBound pol T C j N v
        (triangularHistoryPrice degree B (rate/2) 1 mass) ((rate/2)/2)) := by
  classical
  subst tensor
  intro depth source price B
  choose H reg same using G.flight_grade_extension pol T C unit geo compact thick collar regular
  let E₀ := fun j => G.flightGradeCoefficients pol T C unit geo j (H j) (reg j) (same j)
  have nn : ∀ j F₀, 0 ≤ source j F₀ :=
    history_source_rate_nonneg «D».stress rate joint hc C R mass
  have propagate (p : ℕ) (_hp : p ≤ depth) (fee : ℝ)
      (forcing : ForcingJet (depth-p) v O O ((v:ℝ)^p • H p) fee)
      (a : I) :
      ∀ θ : Kθ, ∀ x ∈ O, ∀ y : X, ∀ b ≤ depth-p,
        ((v:ℝ)^p*(v:ℝ)^b)*‖iteratedFDeriv ℝ b (E₀ p a).historyTensor ((θ.val,(0,x)),y)‖ ≤
          source (depth-p) fee*Real.exp (-(rate/2)*‖y‖^2) := by
    let m := depth-p
    have left := reduce_flight_jet (offset a) (Nat.sub_le depth p)
    have right := reduce_flight_jet (response a) (Nat.sub_le depth p)
    have label := (geo a).price_selected_jet p C (H p) left right forcing
    have actual := ForcingJet.scale «D».openDomain Subset.rfl (density a) label
    have valued := actual.increase (mul_le_mul_of_nonneg_right (cost a) label.budget.2.1)
    let f := density a • ((v:ℝ)^p • (geo a).extendedSelected p C (H p))
    have sf : ContDiff ℝ ∞ f :=
      (((geo a).extendedSelected_smooth p C (H p) (reg p)).const_smul ((v:ℝ)^p)).const_smul (density a)
    have tie (u : Z) : (v:ℝ)^p*(E₀ p a).density u = f u.2.2 := by
      change (v:ℝ)^p*((geo a).extendedSelected p C (H p) u.2.2 * (unit a).density u) =
        density a*((v:ℝ)^p*(geo a).extendedSelected p C (H p) u.2.2)
      rw [fixed]
      ring
    have reduced : WeightedJetBound m v {u : Z | u.1 ∈ Kθ ∧ u.2.2 ∈ O}
        (flightRawShape (l a) (unit a).raw) joint :=
      ⟨(shape a).1, fun b hb => (shape a).2 b (hb.trans (Nat.sub_le depth p))⟩
    exact (E₀ p a).ground_source_price (l a) (single a) (transport a)
      rate (mass*(|C| * R+(2:ℝ)^m*R*fee)) joint hc (cut a) (coords a) (grade a) (powers a)
      v small m p f sf tie ⟨valued.budget.2.1,valued.budget.2.2⟩ 0 (by simp) (germ a) reduced (floor a)
  have bought := G.triangular_flight_price pol T C depth count v size rate mass initial hc
    law transport target H same E₀ source nn propagate
  have fits (j : ℕ) (hj : j ≤ degree) : j ≤ depth := by unfold depth; omega
  have tower (p : ℕ) (hp : p ≤ depth) := propagate p hp _ (bought p hp)
  refine ⟨H,reg,same,bought,fun j hj => reduce_flight_jet (bought j (fits j hj))
    (by unfold depth; omega),tower,?_⟩
  have linear (a : I) : ‖(G.transport a).toContinuousLinearMap‖ ≤ 1 := by
    rw [transport]
    exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Cov)
  apply G.native_history_bound pol T C degree N v (fun p => E₀ (degree-p.val))
    (B:=B) (fun _ _ => nn _ _) (half_pos hc) linear law
  intro p a θ x hx y b hb
  exact tower _ (fits _ (Nat.sub_le degree p.val)) a θ x hx y b (by unfold depth; omega)

#print axioms paid_local_flight

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
