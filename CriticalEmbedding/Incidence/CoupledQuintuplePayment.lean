import CriticalEmbedding.Incidence.MeasuringCoupling
import CriticalEmbedding.Incidence.AlgebraLemmas
import CriticalEmbedding.Coefficients.RewrittenMaterialFrame
import CriticalEmbedding.Coefficients.Continuation.ManifoldSmallCoupling

/-! Fourth differences of the five actual measured rows on a funded
site. The rows are recovered from the physical naming equivalence and
the public primary is read on the original pair of register axes. -/

noncomputable section

namespace CriticalEmbedding.Incidence.CoupledQuint

open Matrix Set Function Manifold Filter Coefficients Coefficients.Continuation
  OldRows OldClassification MasterGroup FundedBaseline FundedInventory FundedGraph PhysicalRegister
open Coefficients.FlagStarRows (oldIncidence)
open scoped Classical BigOperators Topology ContDiff AtlasParameterInstances

section Slots

variable {G Q T V : Type*} [Fintype G] [Fintype Q] [Fintype T]

/-- Coefficient of the constant or the linear private reading in one
five-slot group. The same public pair is shared by its duplicate copy. -/
def privateCoefficient (q : Q) (k : Fin 2) : Vertices G Q T → ℝ
  | .inl (.inl (j,h)) => if q = j ∧ k = h then 1 else 0
  | _ => 0

def publicCoefficient (p : G × Fin 3) : Vertices G Q T → ℝ
  | .inr (g,k) => inGroup p g k
  | _ => 0

theorem paid_quint_coefficients (layout : Layout G Q T) (q : Q) (t : Fin 5) (j : Vertices G Q T) :
    paidFirst layout (.inl (q,t)) j = privateCoefficient q 0 j +
      (t.val : ℝ) * privateCoefficient q 1 j + (t.val : ℝ)^3 * publicCoefficient (layout.quint q) j := by
  rcases j with (⟨s,k⟩ | h) | ⟨g,k⟩
  · fin_cases k <;> by_cases hs : q=s <;> simp [paidFirst,quintSlot,privateCoefficient,publicCoefficient,hs]
  · simp [paidFirst,quintSlot,privateCoefficient,publicCoefficient]
  · simp [paidFirst,quintSlot,privateCoefficient,publicCoefficient]

/-- Actual material coordinates in a physical bank, before measuring
coupling. Both private coordinates and the sum primary are reconstructed
from the scalar functions in that bank. -/
theorem paid_quint_potential (layout : Layout G Q T) (q : Q) (t : Fin 5)
    (fields : Vertices G Q T → V → ℝ) :
    linearMaterialPotential (paidFirst layout (.inl (q,t))) fields =
      linearMaterialPotential (privateCoefficient q 0) fields +
      (t.val : ℝ) • linearMaterialPotential (privateCoefficient q 1) fields +
      (t.val : ℝ)^3 • linearMaterialPotential (publicCoefficient (layout.quint q)) fields := by
  funext x
  simp only [linearMaterialPotential,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    paid_quint_coefficients,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The coefficient of a labeled slot in the normalized fourth
difference. The two repeated negative weights belong to distinct slots. -/
def weight (t : Fin 5) : ℝ := (![1,-4,6,-4,1] t : ℝ) / 24

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

def tangent (β U : X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (β.smulRight U + U.smulRight β)

def square (v : X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ := v.smulRight v

def primitive (D v β : X →ₗ[ℝ] ℝ) (ε : ℝ) : X →ₗ[ℝ] ℝ :=
  (2 : ℝ) • D + (20*ε) • v + (65 : ℝ) • β

/-- Applying the material tensor to any two vectors gives its fourth
forward difference at the same five labeled measured rows. -/
theorem actual_fourth_difference (B D v β : X →ₗ[ℝ] ℝ) (ε : ℝ) (row : Fin 5 → X →ₗ[ℝ] ℝ)
    (hr : ∀ t, row t = B + (t.val : ℝ) • D + ((t.val : ℝ)^2*ε) • v + (t.val : ℝ)^3 • β) :
    (∑ t, weight t • square (row t)) = ε^2 • square v + tangent β (primitive D v β ε) := by
  ext x y
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,hr,square,LinearMap.smulRight_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,primitive,tangent,weight]
  norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Fin.succ_zero_eq_one,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul] <;> ring

/-- The solved receiver, including its pulse multiplier, is now a
linear combination of the true held squares and one tangent term.
The single division by ε² is common to all five delivered weights. -/
theorem receiver_return (B D v β : X →ₗ[ℝ] ℝ) (ε pulse : ℝ) (hε : ε ≠ 0)
    (row : Fin 5 → X →ₗ[ℝ] ℝ)
    (hr : ∀ t, row t = B + (t.val : ℝ) • D + ((t.val : ℝ)^2*ε) • v + (t.val : ℝ)^3 • β) :
    pulse • square v =
      (∑ t, (pulse/ε^2 * weight t) • square (row t)) -
        (pulse/ε^2) • tangent β (primitive D v β ε) := by
  ext x y
  have read := congrArg (fun F : X →ₗ[ℝ] X →ₗ[ℝ] ℝ => F x y) (actual_fourth_difference B D v β ε row hr)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul] at read
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  have scaled : (∑ t, (pulse/ε^2 * weight t) * square (row t) x y)=
      (pulse/ε^2) * ∑ t, weight t * square (row t) x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => mul_assoc _ _ _)
  rw [scaled,read,mul_add,←mul_assoc,div_mul_cancel₀ pulse (pow_ne_zero 2 hε)]
  ring

end Slots

section Physical

variable {E H M Site I₀ : Type*} [Fintype Site] [Fintype I₀] {n q : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

/-- The measuring matrix is indexed by all original q held names. A
row in a paid quintuple is assigned to its true bank, site color and
slot number independently of the receiving name or choice of copy. -/
def measuring (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (target : Site → Fin q) (color : Site → Fin (colors n)) :
    MeasuringLayout Site (Fin 2 × Fin (colors n)) (Fin q) where
  target := target
  color := fun s => (fundedReceiver name (target s),color s)
  slot := fun i => match name i with
    | .inr (a,.inl (j,t)) => some ((a,j.1.2),t)
    | _ => none

def paidRow (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀) (a : Fin 2) (j : Quints n) (t : Fin 5) : Fin q :=
  name.symm (.inr (a,.inl (j,t)))

theorem paidRow_slot (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (target : Site → Fin q) (color : Site → Fin (colors n)) (a : Fin 2) (j : Quints n) (t : Fin 5) :
    (measuring pos name target color).slot (paidRow pos name a j t) = some ((a,j.1.2),t) := by
  simp [measuring,paidRow]

/-- Every site, including a site targeting the opposite paid bank,
feeds its receiver into exactly the five slots of the matching
color, primary and copy. -/
theorem on_site_slots (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (target : Site → Fin q) (color : Site → Fin (colors n)) (s : Site)
    (primary : Primary (count n)) (copy : Fin 2) (t : Fin 5) :
    let A := measuring pos name target color
    let a := fundedReceiver name (target s)
    let j : Quints n := ((primary,color s),copy)
    A.slot (paidRow pos name a j t) = some (A.color s,t) :=
  paidRow_slot pos name target color _ _ _

/-- A uniform expression for each base, slope and public first of the
same quintuple. These covectors use the original material scalar
register; the measuring inverse acts only on the held-name array. -/
def bankPotential (G : PhysicalVertices n I₀ → M → ℝ) (a : Fin 2) (w : Bank n → ℝ) : M → ℝ :=
  linearMaterialPotential w (fun j => G (.inr (a,j)))

theorem baseline_first (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (G : PhysicalVertices n I₀ → M → ℝ)
    (ρ : OldLine n → M → ℝ) (oldSupply : Edge (oldIncidence pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bankSupply : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hG : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hbank : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bankSupply a j)) (hnn : ∀ a x, 0 ≤ θ a x)
    (a : Fin 2) (j : Quints n) (x : M) (hx : θ a x = 0) (t : Fin 5) :
    let b (y : M) (i : Fin q) := FlagStarRows.scalar layout c G ρ oldSupply θ bankSupply (name i) y
    let d (w : Bank n → ℝ) := mvfderiv I (bankPotential G a w) x
    mvfderiv I (fun y => b y (paidRow pos name a j t)) x =
      d (privateCoefficient j 0) + (t.val : ℝ) • d (privateCoefficient j 1) +
      (t.val : ℝ)^3 • d (publicCoefficient ((layout a).quint j)) := by
  intro b d
  let paid := fundedPaidPotential layout G a (.inl (j,t))
  have hp : ContMDiff I 𝓘(ℝ,ℝ) ∞ paid := linearMaterialPotential_smooth _ _ (fun k => hG (.inr (a,k)))
  have hname : (fun y => b y (paidRow pos name a j t)) = paid + θ a * bankSupply a (.inl (j,t)) := by
    simp only [b,paidRow,Equiv.apply_symm_apply]
    rfl
  rw [hname,(cutoff_rewrite_first_jet_at_zero (hp.mdifferentiableAt (by simp))
    ((hθ a).mdifferentiableAt (by simp)) ((hbank a _).mdifferentiableAt (by simp)) (hnn a) hx).2]
  have decomp := paid_quint_potential (layout a) j t (fun k => G (.inr (a,k)))
  let P (w : Bank n → ℝ) := bankPotential G a w
  have smooth (w : Bank n → ℝ) : MDifferentiableAt I 𝓘(ℝ,ℝ) (P w) x :=
    (linearMaterialPotential_smooth w _ (fun k => hG (.inr (a,k)))).mdifferentiableAt (by simp)
  let B := P (privateCoefficient j 0)
  let D := P (privateCoefficient j 1)
  let β := P (publicCoefficient ((layout a).quint j))
  have hpaid : paid = B + (t.val : ℝ) • D + (t.val : ℝ)^3 • β := decomp
  rw [hpaid]
  have hd := smooth (privateCoefficient j 1)
  have hβ := smooth (publicCoefficient ((layout a).quint j))
  have hconst (k : ℝ) (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
      mvfderiv I (k • f) x = k • mvfderiv I f x := by
    change mvfderiv I ((fun _ => k) * f) x = _
    rw [mvfderiv_mul mdifferentiableAt_const hf,mvfderiv_const]
    simp
  have hsm (h : ℝ) (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
      MDifferentiableAt I 𝓘(ℝ,ℝ) (h • f) x := mdifferentiableAt_const.mul hf
  rw [mvfderiv_add ((smooth _).add (hsm _ _ hd)) (hsm _ _ hβ),
    mvfderiv_add (smooth _) (hsm _ _ hd),hconst _ _ hd,hconst _ _ hβ]

/-- In each actual row of the full baseline, the smooth old and bank
fallback terms are already present before measuring coupling. -/
def baseFields (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (G : PhysicalVertices n I₀ → M → ℝ)
    (ρ : OldLine n → M → ℝ) (oldSupply : Edge (oldIncidence pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bankSupply : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (x : M) (i : Fin q) : ℝ := FlagStarRows.scalar layout c G ρ oldSupply θ bankSupply (name i) x

theorem baseFields_smooth (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (G : PhysicalVertices n I₀ → M → ℝ)
    (ρ : OldLine n → M → ℝ) (oldSupply : Edge (oldIncidence pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bankSupply : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hG : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j)) (hρ : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j))
    (hS : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (oldSupply j)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hbank : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bankSupply a j)) :
    ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ (baseFields pos name layout c G ρ oldSupply θ bankSupply) := by
  apply contMDiff_pi_module_iff.mpr
  intro i
  change ContMDiff I 𝓘(ℝ,ℝ) ∞ (FlagStarRows.scalar layout c G ρ oldSupply θ bankSupply (name i))
  cases hh : name i with
  | inl oldName =>
    rcases oldName with point | (e | j)
    · exact hG _
    · have hbase := rewrittenFundedScalar_smooth layout c G θ bankSupply hG hθ hbank (.inl (.inr (.inl e)))
      exact hbase.add ((hρ _).mul (hS e))
    · exact hG _
  | inr pair =>
    exact rewrittenFundedScalar_smooth layout c G θ bankSupply hG hθ hbank (.inr pair)

/-- The payment data are calculated from the solved `Φ` and from the
registered material potentials. The two matrices are intrinsic symmetric
forms on the same material tangent space, independently of coordinates. -/
def Returns (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (G : PhysicalVertices n I₀ → M → ℝ) (θ : Fin 2 → M → ℝ)
    (target : Site → Fin q) (color : Site → Fin (colors n)) (χ : Site → M → ℝ)
    (ε : ℝ) (Φ : M → Fin q → ℝ) : Prop :=
  ∀ (s : Site) (x : M), x ∈ tsupport (χ s) →
    let a := fundedReceiver name (target s)
    θ a x = 0 → ∀ (p : Primary (count n)) (copy : Fin 2) (pulse : ℝ),
    let j : Quints n := ((p,color s),copy)
    let row := paidRow pos name a j
    let v := intrinsicScalarFirst (I := I) (fun y => Φ y (target s)) x
    let D := intrinsicScalarFirst (I := I) (bankPotential G a (privateCoefficient j 1)) x
    let β := intrinsicScalarFirst (I := I) (bankPotential G a (publicCoefficient ((layout a).quint j))) x
    pulse • intrinsicScalarSquare (I := I) (fun y => Φ y (target s)) x =
      (∑ t, (pulse/ε^2 * weight t) • intrinsicScalarSquare (I := I) (fun y => Φ y (row t)) x) -
      (pulse/ε^2) • tangent β (primitive D v β ε)

/-- On one whole closed coupling interval, the positive slices satisfy
the measuring equation globally and every funded return indexed by the
actual physical names. The receiving field can itself be a coupled row. -/
theorem actual_paid_interval [CompactSpace M] (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (G : PhysicalVertices n I₀ → M → ℝ)
    (ρ : OldLine n → M → ℝ) (oldSupply : Edge (oldIncidence pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bankSupply : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hG : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j)) (hρ : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j))
    (hS : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (oldSupply j)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hbank : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bankSupply a j)) (hnn : ∀ a x, 0 ≤ θ a x)
    (target : Site → Fin q) (color : Site → Fin (colors n)) (η χ : Site → M → ℝ)
    (hη : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (η s))
    (hone : ∀ s, ∀ᶠ y in 𝓝ˢ (tsupport (χ s)), η s y = 1)
    (hdis : ∀ s u, s ≠ u → color s = color u → Disjoint (tsupport (η s)) (tsupport (η u))) :
    let A := measuring pos name target color
    let b := baseFields pos name layout c G ρ oldSupply θ bankSupply
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioc 0 δ, let Φ := fun x => couplingInverse (A.operator η) (ε,x) (b x)
      ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ Φ ∧
      (∀ x, couplingOperator (A.operator η) (ε,x) (Φ x) = b x) ∧
      Returns (I := I) pos name layout G θ target color χ ε Φ := by
  intro A b
  have hb := baseFields_smooth pos name layout c G ρ oldSupply θ bankSupply hG hρ hS hθ hbank
  obtain ⟨δ,hδ,hsol⟩ := A.exists_solved_material η b hη hb
  refine ⟨δ,hδ,?_⟩
  intro ε hε Φ
  have hm : ε ∈ Icc (-δ) δ := ⟨(neg_nonpos.mpr hδ.le).trans hε.1.le,hε.2⟩
  obtain ⟨hΦ,hsolve⟩ := hsol ε hm
  refine ⟨hΦ,hsolve,?_⟩
  intro s x hx a hxa p copy pulse j row v D β
  let B := mvfderiv I (bankPotential G a (privateCoefficient j 0)) x
  let D₀ := mvfderiv I (bankPotential G a (privateCoefficient j 1)) x
  let β₀ := mvfderiv I (bankPotential G a (publicCoefficient ((layout a).quint j))) x
  let v₀ := mvfderiv I (fun y => Φ y (target s)) x
  let r (t : Fin 5) := mvfderiv I (fun y => Φ y (row t)) x
  have hrows (t : Fin 5) : r t = B + (t.val : ℝ) • D₀ + ((t.val : ℝ)^2*ε) • v₀ + (t.val : ℝ)^3 • β₀ := by
    apply A.measured_first_on_site η (χ s) (fun s u hsu h => hdis s u hsu (congrArg Prod.snd h))
      s (row t) t (on_site_slots pos name target color s p copy t) (hone s) hx b Φ ε
      (Eventually.of_forall hsolve) _ _ B D₀ β₀
    · exact ((contDiff_apply ℝ (fun _ : Fin q => ℝ) (row t)).comp_contMDiff hb).mdifferentiableAt (by simp)
    · exact ((contDiff_apply ℝ (fun _ : Fin q => ℝ) (target s)).comp_contMDiff hΦ).mdifferentiableAt (by simp)
    · exact baseline_first pos name layout c G ρ oldSupply θ bankSupply hG hθ hbank hnn a j x hxa t
  apply receiver_return B.toLinearMap D v β ε pulse (ne_of_gt hε.1) (fun t => (r t).toLinearMap)
  intro t
  exact congrArg ContinuousLinearMap.toLinearMap (hrows t)

/-- A fixed open neighborhood of the purchased zero-coupling instance
selects a common strictly positive coupling below any additional upper
bound. Every return in the conclusion uses its same finite inverse. -/
theorem positive_in_window {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (openWindow : Set (ℝ × Z)) (hopen : IsOpen openWindow)
    (hzero : ∀ z, (0,z) ∈ openWindow) (δ upper : ℝ) (hδ : 0 < δ) (hu : 0 < upper) :
    ∃ ε ∈ Ioc 0 δ, ε < upper ∧ ∀ z, (ε,z) ∈ openWindow := by
  obtain ⟨a,ha,h⟩ := finiteWindowNeighborhood (fun _ : Unit => id) (fun _ => openWindow)
    (fun _ => continuous_id) (fun _ => hopen) 0 (fun _ => hzero)
  let ε := min a (min δ upper) / 2
  have hmin := lt_min ha (lt_min hδ hu)
  have hε : 0 < ε := half_pos hmin
  have hlt : ε < min a (min δ upper) := half_lt_self hmin
  have hle := hlt.le.trans (min_le_right a (min δ upper))
  refine ⟨ε,⟨hε,hle.trans (min_le_left _ _)⟩,lt_of_lt_of_le hlt
    ((min_le_right _ _).trans (min_le_right _ _)),?_⟩
  have he : ε ∈ Metric.closedBall (0 : ℝ) a := by
    rw [Real.closedBall_zero_eq_Icc]
    exact ⟨(neg_nonpos.mpr ha.le).trans hε.le,hlt.le.trans (min_le_left _ _)⟩
  exact fun z => h ε he () z

/-- One positive coupling keeps the purchased compact windows and any
fixed finite jet grade, while providing the intrinsic payment on every
eligible copy. All three conclusions refer to one actual inverse field. -/
theorem exists_paid_in_window [CompactSpace M] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (G : PhysicalVertices n I₀ → M → ℝ)
    (ρ : OldLine n → M → ℝ) (oldSupply : Edge (oldIncidence pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bankSupply : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hG : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j)) (hρ : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j))
    (hS : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (oldSupply j)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hbank : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bankSupply a j)) (hnn : ∀ a x, 0 ≤ θ a x)
    (target : Site → Fin q) (color : Site → Fin (colors n)) (η χ : Site → M → ℝ)
    (hη : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (η s)) (hone : ∀ s, ∀ᶠ y in 𝓝ˢ (tsupport (χ s)), η s y = 1)
    (hdis : ∀ s u, s ≠ u → color s = color u → Disjoint (tsupport (η s)) (tsupport (η u)))
    (window : Set (ℝ × Z)) (ho : IsOpen window) (hzero : ∀ z, (0,z) ∈ window)
    (r : ℕ) (tol upper : ℝ) (ht : 0 < tol) (hu : 0 < upper) :
    let A := measuring pos name target color
    let b := baseFields pos name layout c G ρ oldSupply θ bankSupply
    ∃ ε ∈ Ioo 0 upper, (∀ z, (ε,z) ∈ window) ∧
      let Φ := fun x => couplingInverse (A.operator η) (ε,x) (b x)
      ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ Φ ∧ (∀ x, couplingOperator (A.operator η) (ε,x) (Φ x) = b x) ∧
      Returns (I := I) pos name layout G θ target color χ ε Φ ∧
      ∃ (centers : Finset M) (buffers : centers → Set M) (C : ℝ), 0 < C ∧
        (∀ z, IsCompact (buffers z) ∧ buffers z ⊆ (extChartAt I (z : M)).source) ∧
        (∀ x : M, ∃ z, x ∈ interior (buffers z)) ∧ ∀ z j, j ≤ r → ∀ x ∈ buffers z,
          let e := extChartAt I (z : M)
          ‖iteratedFDeriv ℝ j (Φ ∘ e.symm) (e x)‖ ≤ C ∧
          ‖iteratedFDeriv ℝ j (Φ ∘ e.symm) (e x) - iteratedFDeriv ℝ j (b ∘ e.symm) (e x)‖ < tol := by
  intro A b
  have hbase := baseFields_smooth pos name layout c G ρ oldSupply θ bankSupply hG hρ hS hθ hbank
  obtain ⟨δ,hδ,hpaid⟩ := actual_paid_interval pos name layout c G ρ oldSupply θ bankSupply
    hG hρ hS hθ hbank hnn target color η χ hη hone hdis
  have hoperator : ContMDiff I 𝓘(ℝ,(Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) ∞ (A.operator η) :=
    contMDiff_finsetSum fun s _ => (hη s).smul contMDiff_const
  obtain ⟨cs,K,d,C,hd,hC,hK,hKsrc,hcover,_,hjets⟩ := globalMeasuredFiniteJetAvailability (I := I)
    r (A.operator η) b (hoperator.of_le (by simp)) (hbase.of_le (by simp)) tol ht
  obtain ⟨ε,hε,huε,hw⟩ := positive_in_window window ho hzero (min d δ) upper (lt_min hd hδ) hu
  have hball : ε ∈ Metric.closedBall (0 : ℝ) d := by
    rw [Real.closedBall_zero_eq_Icc]
    exact ⟨(neg_nonpos.mpr hd.le).trans hε.1.le,hε.2.trans (min_le_left _ _)⟩
  obtain ⟨hΦ,heq,hret⟩ := hpaid ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  exact ⟨ε,⟨hε.1,huε⟩,hw,hΦ,heq,hret,cs,K,C,hC,fun z => ⟨hK z,hKsrc z⟩,hcover,hjets ε hball⟩

end Physical

#print axioms actual_paid_interval
#print axioms exists_paid_in_window

end CriticalEmbedding.Incidence.CoupledQuint
