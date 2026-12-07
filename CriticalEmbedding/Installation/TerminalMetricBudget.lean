import CriticalEmbedding.Installation.ActualMetricHistory
import CriticalEmbedding.Installation.SlowRadius
import CriticalEmbedding.Installation.TangentPrimitive
import CriticalEmbedding.Installation.FourPartMeanInitialGraph
import CriticalEmbedding.Installation.StrongCoefficientBudget
import CriticalEmbedding.Incidence.AlgebraLemmas
import CriticalEmbedding.Incidence.MeasuringCoupling
import CriticalEmbedding.Coefficients.Continuation.SiteAmplitudeCoupling
import CriticalEmbedding.NewBatch09.Normal.FrameNormalStrain
import CriticalEmbedding.ThirdBatch07.MaskedTerminalQuadratic
import CriticalEmbedding.ThirdBatch07.MaskedTangentStrain
import CriticalEmbedding.ThirdBatch07.StrongDonorGram
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The metric error of the terminal displacement

The finite inventory consists of signed occurrences. A measuring copy contributes
five names and an ordinary copy contributes three. Each copy has a single
partition weight shared by its names and its tangential covector.
-/

noncomputable section
open Filter Set Manifold Bundle GlobalEmbedding.Paper
open scoped BigOperators Topology ContDiff InnerProductSpace NNReal
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.NewBatch09

namespace CriticalEmbedding.Installation.TerminalMetricBudget

variable {n d N : ℕ} {ι κ γ δ : Type*}

local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "Cov" => D →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup Cov := inferInstance
private local instance dualSpace : NormedSpace ℝ Cov := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

def sym (u v : Cov) : Form :=
  (2 : ℝ)⁻¹ • (u.smulRight v + v.smulRight u)

private theorem sym_apply (u v : Cov) (a b : D) :
    sym u v a b = (u a * v b + v a * u b) / 2 := by
  simp [sym, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] <;> ring

private theorem sym_self_apply (u : Cov) (v w : D) :
    sym u u v w = u v * u w := by rw [sym_apply]; ring

/-- `unused` is allowed only when the actual signed amplitude of the copy vanishes.
The two shifts belong to this copy, while the two signed orders belong to the
incoming character. Paying names can repeat. -/
inductive Funding (κ : Type*) where
  | unused
  | diagonal (order : ℝ)
  | ordinary (a b c d : ℝ) (name : Fin 3 → κ)
  | measuring (ε : ℝ) (name : Fin 5 → κ)

namespace Funding

def count : Funding κ → ℕ
  | .unused | .diagonal _ => 0
  | .ordinary .. => 3
  | .measuring .. => 5

def name : (r : Funding κ) → Fin r.count → κ
  | .unused, i => Fin.elim0 i
  | .diagonal _, i => Fin.elim0 i
  | .ordinary _ _ _ _ f, i => f i
  | .measuring _ f, i => f i

def weight : (r : Funding κ) → Fin r.count → ℝ
  | .unused, i => Fin.elim0 i
  | .diagonal _, i => Fin.elim0 i
  | .ordinary a b c d _, i =>
    ![c*d, -(a*d)/(a*c+b*d), -(b*c)/(a*c+b*d)] i
  | .measuring ε _, i => (![1,-4,6,-4,1] i : ℝ)/(24*ε^2)

/-- This is a covector before either metric slot is chosen. -/
def remainder (r : Funding κ) (u v k e h : Cov) : Cov :=
  match r with
  | .unused => 0
  | .diagonal a => a⁻¹ • u
  | .ordinary a b c d _ => (a*c+b*d)⁻¹ • (d • u + c • v - (2*c*d) • e)
  | .measuring ε _ => -(ε^2)⁻¹ • ((2:ℝ) • h + (20*ε) • u + (65:ℝ) • k)

private def measured (B h u k : Cov) (ε : ℝ) (i : Fin 5) : Cov :=
  B + (i.val:ℝ) • h + ((i.val:ℝ)^2*ε) • u + (i.val:ℝ)^3 • k

/-- The input equalities concern the individual measured squares and the
oriented material character. There is no paid tensor among these fields. -/
def Firsts (r : Funding κ) (read : κ → Cov) (u v k e B h : Cov) : Prop :=
  match r with
  | .unused => False
  | .diagonal a => a ≠ 0 ∧ v = u ∧ k = a • u
  | .ordinary a b c d f =>
    a*c+b*d ≠ 0 ∧ k = a • u + b • v ∧
    ∀ i : Fin 3, ∀ z w : D, read (f i) z * read (f i) w =
      (![e, u-c • e, v-d • e] i) z * (![e, u-c • e, v-d • e] i) w
  | .measuring ε f =>
    ε ≠ 0 ∧ v = u ∧ ∀ i : Fin 5, ∀ z w : D,
      read (f i) z * read (f i) w = measured B h u k ε i z * measured B h u k ε i w

private theorem pay (r : Funding κ) (read : κ → Cov) (u v k e B h : Cov)
    (hr : r.Firsts read u v k e B h) (z w : D) :
    sym u v z w =
      (∑ i : Fin r.count, r.weight i * (read (r.name i) z * read (r.name i) w)) +
        sym k (r.remainder u v k e h) z w := by
  classical
  cases r with
  | unused => exact hr.elim
  | diagonal a =>
    obtain ⟨ha, hv, hk⟩ := hr
    subst v
    subst k
    change _ = (∑ i : Fin 0, (diagonal a : Funding κ).weight i *
      (read ((diagonal a : Funding κ).name i) z * read ((diagonal a : Funding κ).name i) w)) + _
    simp [remainder, sym_apply, ha, smul_eq_mul] <;> field_simp <;> ring
  | ordinary a b c d f =>
    obtain ⟨hΔ, rfl, hm⟩ := hr
    have hp := congrArg (fun m : Matrix D D ℝ => m z w)
      (Incidence.Funded.triple_payment D (fun x => u x) (fun x => v x)
        (fun x => e x) a b c d)
    change (a*c+b*d) * ((u z*v w+v z*u w)/2-c*d*(e z*e w)) +
      a*d*((u z-c*e z)*(u w-c*e w)) + b*c*((v z-d*e z)*(v w-d*e w)) =
      ((a*u z+b*v z)*(d*u w+c*v w-2*c*d*e w) +
       (d*u z+c*v z-2*c*d*e z)*(a*u w+b*v w))/2 at hp
    change _ = (∑ i : Fin 3, (![c*d, -(a*d)/(a*c+b*d), -(b*c)/(a*c+b*d)] i : ℝ) *
      (read (f i) z * read (f i) w)) + _
    rw [Fin.sum_univ_three]
    simp only [hm]
    norm_num [remainder, sym_apply, smul_eq_mul]
    field_simp [hΔ] at hp ⊢
    first | linear_combination hp | ring
  | measuring ε f =>
    obtain ⟨hε, hv, hm⟩ := hr
    subst v
    have hp := congrArg (fun m : Matrix D D ℝ => m z w)
      (Incidence.Funded.quintuple_payment D (fun x => B x) (fun x => h x)
        (fun x => u x) (fun x => k x) ε)
    change Incidence.Funded.fourthDifference
      (fun t => Incidence.Funded.quintupleFirst (fun x => B x) (fun x => h x)
        (fun x => u x) (fun x => k x) ε t z *
       Incidence.Funded.quintupleFirst (fun x => B x) (fun x => h x)
        (fun x => u x) (fun x => k x) ε t w) =
      ε^2*(u z*u w) + (k z*(2*h w+20*ε*u w+65*k w) +
        (2*h z+20*ε*u z+65*k z)*k w)/2 at hp
    change _ = (∑ i : Fin 5, ((![1,-4,6,-4,1] i : ℝ)/(24*ε^2)) *
      (read (f i) z * read (f i) w)) + _
    rw [Fin.sum_univ_five]
    simp only [hm]
    norm_num [weight, remainder, sym_apply, measured, Incidence.Funded.fourthDifference,
      Incidence.Funded.quintupleFirst, smul_eq_mul] at hp ⊢
    field_simp [hε] at hp ⊢
    first | linear_combination hp | ring

/-- The five squared firsts come from the actual mutually coupled table on
the same selector plateau. The receiving covector is read from that table. -/
private theorem firsts_of_measured_solution
    {Site Color : Type*} [Fintype Site] [Fintype κ]
    (layout : Incidence.MeasuringLayout Site Color κ)
    (selector : Site → D → ℝ) (mask : D → ℝ)
    (hdis : ∀ s t, s ≠ t → layout.color s = layout.color t →
      Disjoint (tsupport (selector s)) (tsupport (selector t)))
    (site : Site) (rows : Fin 5 → κ)
    (hrows : ∀ t, layout.slot (rows t) = some (layout.color site, t))
    (hone : ∀ᶠ y in 𝓝ˢ (tsupport mask), selector site y = 1)
    (x : D) (hx : x ∈ tsupport mask)
    (baseline solved : D → κ → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    (hsolve : ∀ᶠ y in 𝓝 x,
      Coefficients.Continuation.couplingOperator (layout.operator selector) (ε, y)
        (solved y) = baseline y)
    (hbaseline : ∀ t, DifferentiableAt ℝ (fun y => baseline y (rows t)) x)
    (hreceiver : DifferentiableAt ℝ (fun y => solved y (layout.target site)) x)
    (B step β : Cov)
    (htemplate : ∀ t : Fin 5,
      fderiv ℝ (fun y => baseline y (rows t)) x =
        B + (t.val : ℝ) • step + (t.val : ℝ)^3 • β) :
    (Funding.measuring ε rows).Firsts
      (fun j => fderiv ℝ (fun y => solved y j) x)
      (fderiv ℝ (fun y => solved y (layout.target site)) x)
      (fderiv ℝ (fun y => solved y (layout.target site)) x)
      β 0 B step := by
  refine ⟨hε, rfl, ?_⟩
  intro t z w
  have hb : MDifferentiableAt 𝓘(ℝ, D) 𝓘(ℝ, ℝ)
      (fun y => baseline y (rows t)) x :=
    mdifferentiableAt_iff_differentiableAt.mpr (hbaseline t)
  have hv : MDifferentiableAt 𝓘(ℝ, D) 𝓘(ℝ, ℝ)
      (fun y => solved y (layout.target site)) x :=
    mdifferentiableAt_iff_differentiableAt.mpr hreceiver
  let ofTan := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  have hbase : mvfderiv 𝓘(ℝ, D) (fun y => baseline y (rows t)) x =
      B.comp ofTan + (t.val : ℝ) • step.comp ofTan + (t.val : ℝ)^3 • β.comp ofTan := by
    rw [mvfderiv_eq_fderiv, htemplate t]
    ext u
    rfl
  have pulled := layout.measured_first_on_site (I := 𝓘(ℝ, D)) selector mask hdis site (rows t) t
    (hrows t) hone hx baseline solved ε hsolve hb hv (B.comp ofTan) (step.comp ofTan)
    (β.comp ofTan) hbase
  have hslot : fderiv ℝ (fun y => solved y (rows t)) x =
      measured B step (fderiv ℝ (fun y => solved y (layout.target site)) x) β ε t := by
    ext u
    have val := DFunLike.congr_fun pulled ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    simpa [mvfderiv_eq_fderiv, ofTan, measured] using val
  exact congrArg (fun l : D →L[ℝ] ℝ => l z * l w) hslot


end Funding

/-- One incidence certificate for a whole set of signed occurrences. The kinds,
copy sets and names are independent of the material point. -/
structure CopyPlan (Ev κ G : Type*) (n : ℕ) where
  scheme : Ev → G → Funding κ
  partition : Ev → G → E n → ℝ
  shiftFirst : Ev → G → E n → StrongDual ℝ (E n)
  baseFirst : Ev → G → E n → StrongDual ℝ (E n)
  stepFirst : Ev → G → E n → StrongDual ℝ (E n)

namespace CopyPlan

variable {Ev G : Type*} [Fintype Ev] [Fintype G] [Fintype κ]
variable (p : CopyPlan Ev κ G n)

abbrev Entry := Σ o : Ev, Σ g : G, Fin (p.scheme o g).count

def payName (e : p.Entry) : κ := (p.scheme e.1 e.2.1).name e.2.2

def slowCharge (a : Ev → D → ℝ) (e : p.Entry) (x : D) : ℝ :=
  (p.partition e.1 e.2.1 x * a e.1 x) * (p.scheme e.1 e.2.1).weight e.2.2

def tangentCovector (a : Ev → D → ℝ) (u v k : Ev → D → Cov) (o : Ev) (x : D) : Cov :=
  ∑ g : G, (p.partition o g x * a o x) • (p.scheme o g).remainder
    (u o x) (v o x) (k o x) (p.shiftFirst o g x) (p.stepFirst o g x)

/-- The signed scalar on each actual named column, after its oscillation has
been restored. Its smooth slow amplitudes are the individual `slowCharge`s. -/
def donor (a carrier : Ev → D → ℝ) (point : D → D) (j : κ) (y : D) : ℝ :=
  Incidence.siteAmplitude p.payName
    (fun e z => p.slowCharge a e (point z) * carrier e.1 z) j y

private theorem charge_sum (a carrier : Ev → D → ℝ) (point : D → D)
    (read : κ → D → Cov) (y v w : D) :
    (∑ j : κ, p.donor a carrier point j y * (read j (point y) v * read j (point y) w)) =
    ∑ o : Ev, ∑ g : G, ∑ i : Fin (p.scheme o g).count,
      ((p.partition o g (point y)*a o (point y)) * (p.scheme o g).weight i *
        carrier o y) *
        (read ((p.scheme o g).name i) (point y) v * read ((p.scheme o g).name i) (point y) w) := by
  classical
  have h := Coefficients.Continuation.sum_siteAmplitude_mul p.payName
    (fun e z => p.slowCharge a e (point z) * carrier e.1 z)
    (fun j => read j (point y) v * read j (point y) w) y
  simpa only [donor, Fintype.sum_sigma, payName, slowCharge] using h

private theorem settle (a carrier : Ev → D → ℝ) (point : D → D)
    (u v k : Ev → D → Cov) (read : κ → D → Cov) (y z w : D)
    (hn : ∀ o, a o (point y) ≠ 0 → ∑ g : G, p.partition o g (point y) = 1)
    (hf : ∀ o g, p.partition o g (point y) * a o (point y) ≠ 0 →
      (p.scheme o g).Firsts (fun j => read j (point y)) (u o (point y)) (v o (point y))
        (k o (point y)) (p.shiftFirst o g (point y)) (p.baseFirst o g (point y))
        (p.stepFirst o g (point y))) :
    (∑ o : Ev, a o (point y) * carrier o y * sym (u o (point y)) (v o (point y)) z w) =
      (∑ j : κ, p.donor a carrier point j y * (read j (point y) z * read j (point y) w)) +
      ∑ o : Ev, carrier o y *
        sym (k o (point y)) (p.tangentCovector a u v k o (point y)) z w := by
  classical
  rw [p.charge_sum a carrier point read y z w, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  let x := point y
  let l := fun g : G => p.partition o g x*a o x
  let η := fun g : G => (p.scheme o g).remainder (u o x) (v o x) (k o x)
    (p.shiftFirst o g x) (p.stepFirst o g x)
  have hl : ∑ g : G, l g = a o x := by
    dsimp only [l]
    by_cases ha : a o x = 0
    · simp [ha]
    · rw [← Finset.sum_mul, hn o ha, one_mul]
  have hcov : sym (k o x) (p.tangentCovector a u v k o x) z w =
      ∑ g : G, l g * sym (k o x) (η g) z w := by
    simp [sym_apply, tangentCovector, l, η, ContinuousLinearMap.sum_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro g _
    ring
  change a o x * carrier o y * sym (u o x) (v o x) z w = _ +
    carrier o y * sym (k o x) (p.tangentCovector a u v k o x) z w
  rw [hcov, Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← hl, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hzero : l g = 0
  · change l g * _ * _ = (∑ i : Fin (p.scheme o g).count, (l g * _ * _) * _) + _ * (l g * _)
    simp [hzero]
  · have h := (p.scheme o g).pay (fun j => read j x) (u o x) (v o x) (k o x)
        (p.shiftFirst o g x) (p.baseFirst o g x) (p.stepFirst o g x) (hf o g hzero) z w
    rw [h, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      dsimp only [l, x]
      ring
    · dsimp only [l, η, x]
      ring

end CopyPlan

/-- Chart representatives of the same masked four-mode position. The signed
integer rows are read from one additive material field. -/
structure MainPacket (Reg ι : Type*) (n d N : ℕ) where
  slow : E n → (Reg → ℤ) →+ ℝ
  row : ι → Reg → ℤ
  mask : ι → E n → ℝ
  transport : ι → E n → E d →L[ℝ] E N
  accel : ι → E n → (Fin 2 → E d) × (Fin 2 → E d)

abbrev Scale := {r : ℝ // 0 < r}
private def materialPoint (c : D) (s : Scale) (y : D) := c + (s:ℝ) • y

namespace MainPacket
variable {Reg : Type*} [Fintype ι] (p : MainPacket Reg ι n d N)

def phase (i : ι) (x : D) := p.slow x (p.row i)

def position (c : D) (s : Scale) (y : D) : V :=
  let x := materialPoint c s y
  ∑ i : ι, p.mask i x • p.transport i x
    (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (p.accel i x).1 (p.accel i x).2 (nativePhase (p.phase i) c s y))

private theorem position_fun (c : D) (s : Scale) :
    p.position c s = fun y => ∑ i : ι, p.mask i (c + (s:ℝ) • y) •
      p.transport i (c + (s:ℝ) • y) (harmonicPrimitive Finset.univ
        (fun k : Fin 2 => (k.val : ℤ) + 1)
        (p.accel i (c + (s:ℝ) • y)).1 (p.accel i (c + (s:ℝ) • y)).2
        (nativePhase (p.phase i) c s y)) := rfl

def fast (c : D) (s : Scale) (y : D) : D →L[ℝ] V :=
  let x := materialPoint c s y
  ∑ i : ι, (fderiv ℝ (p.phase i) x).smulRight
    (p.mask i x • p.transport i x (harmonicPrimitiveVelocity Finset.univ
      TerminalFourierData.harmonicOrder (p.accel i x).1 (p.accel i x).2 (nativePhase (p.phase i) c s y)))

private def basisVec (k : Fin d) : E d := EuclideanSpace.basisFun (Fin d) ℝ k

def column (i : ι × Fin d) (x : D) : V := p.transport i.1 x (basisVec i.2)

def coefficient (i : ι × Fin d) (c : D) (s : Scale) (y : D) : ℝ :=
  let x := materialPoint c s y
  p.mask i.1 x * inner ℝ (basisVec i.2)
    (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (p.accel i.1 x).1 (p.accel i.1 x).2 (nativePhase (p.phase i.1) c s y))

end MainPacket

private def scaledReading {Reg : Type*} (s : Scale) (h : (Reg → ℤ) →+ ℝ) : (Reg → ℤ) →+ ℝ where
  toFun k := (s:ℝ)⁻¹ * h k
  map_zero' := by simp
  map_add' i j := by simp [mul_add]

private def pairRow {Reg : Type*} (r s : Reg → ℤ) (i : Fin 4) : Reg → ℤ :=
  ![r-s, r+s, r-s, r+s] i

private def quadWeight (X Y Z W : V) (i : Fin 4) : ℝ :=
  ![(inner ℝ X Z + inner ℝ Y W)/2, (inner ℝ X Z - inner ℝ Y W)/2,
    (inner ℝ Y Z - inner ℝ X W)/2, (inner ℝ Y Z + inner ℝ X W)/2] i

private def wave (sine : Bool) (t : ℝ) : ℝ := if sine then Real.sin t else Real.cos t

private def isSine (i : Fin 4) : Bool := decide (2 ≤ i.val)

private theorem two_velocities {Reg : Type*} (θ : (Reg → ℤ) →+ ℝ) (r s : Reg → ℤ)
    (X Y Z W : V) :
    inner ℝ (Real.cos (θ r) • X + Real.sin (θ r) • Y)
      (Real.cos (θ s) • Z + Real.sin (θ s) • W) =
      ∑ i : Fin 4, quadWeight X Y Z W i * wave (isSine i) (θ (pairRow r s i)) := by
  rw [Fin.sum_univ_four]
  norm_num [quadWeight, pairRow, wave, isSine, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, Real.sin_add, Real.sin_sub,
    Real.cos_add, Real.cos_sub]
  <;> ring

namespace MainPacket
variable {Reg : Type*} [Fintype ι] (p : MainPacket Reg ι n d N)

abbrev Atom (ι : Type*) := ι × Fin 2
abbrev PairEvent (ι : Type*) := (Atom ι × Atom ι) × Fin 4
abbrev ReceiverEvent (ι : Type*) (_d : ℕ) := (ι × Fin 2) × Bool
abbrev Event (ι : Type*) (d : ℕ) := PairEvent ι ⊕ ReceiverEvent ι d

def atomRow (i : Atom ι) := TerminalFourierData.harmonicOrder i.2 • p.row i.1

def atomCos (i : Atom ι) (x : D) : V :=
  p.mask i.1 x • p.transport i.1 x
    (-((TerminalFourierData.harmonicOrder i.2:ℝ)⁻¹) • (p.accel i.1 x).2 i.2)

def atomSin (i : Atom ι) (x : D) : V :=
  p.mask i.1 x • p.transport i.1 x
    (((TerminalFourierData.harmonicOrder i.2:ℝ)⁻¹) • (p.accel i.1 x).1 i.2)

def atomFirst (i : Atom ι) (x : D) : Cov := fderiv ℝ (p.phase i.1) x

def eventRow : Event ι d → Reg → ℤ
  | .inl e => pairRow (p.atomRow e.1.1) (p.atomRow e.1.2) e.2
  | .inr e => p.atomRow e.1

def eventSine : Event ι d → Bool
  | .inl e => isSine e.2
  | .inr e => e.2

def eventPhase (e : Event ι d) (x : D) : ℝ := p.slow x (p.eventRow e)

def carrier (e : Event ι d) (c : D) (s : Scale) (y : D) : ℝ :=
  wave (eventSine e) (nativePhase (p.eventPhase e) c s y)

def quadCoeff (e : PairEvent ι) (x : D) : ℝ :=
  quadWeight (p.atomCos e.1.1 x) (p.atomSin e.1.1 x)
    (p.atomCos e.1.2 x) (p.atomSin e.1.2 x) e.2

/-- A receiver belongs to one coordinate of one genuine transported primitive.
The master cosine and the zero weak row are specializations of this formula. -/
def receiverPart (ρ : ι × Fin d → D → ℝ) (e : ReceiverEvent ι d) (k : Fin d) (x : D) : ℝ :=
  let i := e.1.1
  let h := e.1.2
  let slot := if e.2 then (p.accel i x).2 h else (p.accel i x).1 h
  2*p.mask i x * ((TerminalFourierData.harmonicOrder h:ℝ)⁻¹)^2 *
    inner ℝ (basisVec k) slot * ρ (i,k) x

/-- Contract with the actual receiving row before allocating its common copies. -/
def receiverCoeff (ρ : ι × Fin d → D → ℝ) (e : ReceiverEvent ι d) (x : D) : ℝ :=
  ∑ k : Fin d, p.receiverPart ρ e k x

open Classical in
def amplitude (ρ : ι × Fin d → D → ℝ) : Event ι d → D → ℝ
  | .inl e, x => if p.eventRow (.inl e) = 0 then 0 else p.quadCoeff e x
  | .inr e, x => p.receiverCoeff ρ e x

def firstLeft (v : ι → D → Cov) : Event ι d → D → Cov
  | .inl e => p.atomFirst e.1.1
  | .inr e => v e.1.1

def firstRight (v : ι → D → Cov) : Event ι d → D → Cov
  | .inl e => p.atomFirst e.1.2
  | .inr e => v e.1.1

open Classical in
def mean (x : D) : Form :=
  ∑ e : PairEvent ι, (if p.eventRow (.inl e) = 0 ∧ isSine e.2 = false then
    p.quadCoeff e x else 0) • sym (p.atomFirst e.1.1 x) (p.atomFirst e.1.2 x)

private theorem fast_apply (c : D) (s : Scale) (y z : D) :
    p.fast c s y z = ∑ i : Atom ι, (p.atomFirst i (materialPoint c s y) z) •
      (let θ := scaledReading s (p.slow (materialPoint c s y))
       Real.cos (θ (p.atomRow i)) • p.atomCos i (materialPoint c s y) +
         Real.sin (θ (p.atomRow i)) • p.atomSin i (materialPoint c s y)) := by
  classical
  have hz (i : ι) (h : Fin 2) :
      scaledReading s (p.slow (materialPoint c s y)) (p.atomRow (i,h)) =
        (TerminalFourierData.harmonicOrder h : ℝ) * nativePhase (p.phase i) c s y := by
    change (s:ℝ)⁻¹ * (p.slow (materialPoint c s y))
      (TerminalFourierData.harmonicOrder h • p.row i) = _
    rw [map_zsmul]
    simp only [zsmul_eq_mul, nativePhase, phase, materialPoint, smul_eq_mul]
    ring
  simp only [fast, Fintype.sum_prod_type, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, harmonicPrimitiveVelocity, trigWave,
    map_sum, map_add, map_smul, Finset.smul_sum, atomFirst, atomCos, atomSin]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro h _
  simp [hz, smul_add, smul_smul]
  <;> module

private theorem gram_all (c : D) (s : Scale) (y z w : D) :
    nativeChartGramForm (p.fast c s y) z w =
      ∑ e : PairEvent ι, p.quadCoeff e (materialPoint c s y) * p.carrier (.inl e) c s y *
        sym (p.atomFirst e.1.1 (materialPoint c s y)) (p.atomFirst e.1.2 (materialPoint c s y)) z w := by
  classical
  let x := materialPoint c s y
  let θ := scaledReading s (p.slow x)
  let A := fun i : Atom ι => p.atomFirst i x
  have halfGram (v₁ v₂ : D) : inner ℝ (p.fast c s y v₁) (p.fast c s y v₂) =
      ∑ e : PairEvent ι, p.quadCoeff e x * p.carrier (.inl e) c s y * (A e.1.1 v₁ * A e.1.2 v₂) := by
    rw [p.fast_apply, p.fast_apply]
    rw [Fintype.sum_prod_type (fun e : PairEvent ι =>
      p.quadCoeff e x * p.carrier (.inl e) c s y * (A e.1.1 v₁ * A e.1.2 v₂))]
    rw [Fintype.sum_prod_type (fun ij : Atom ι × Atom ι =>
      ∑ tag : Fin 4, p.quadCoeff (ij,tag) x * p.carrier (.inl (ij,tag)) c s y *
        (A ij.1 v₁ * A ij.2 v₂))]
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [two_velocities θ (p.atomRow i) (p.atomRow j), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tag _
    change _ = quadWeight _ _ _ _ tag * wave _ (θ (pairRow _ _ tag)) * _
    dsimp only [A, x, eventSine]
    ring
  change inner ℝ (p.fast c s y z) (p.fast c s y w) = _
  calc
    _ = (inner ℝ (p.fast c s y z) (p.fast c s y w) +
        inner ℝ (p.fast c s y w) (p.fast c s y z)) / 2 := by
          rw [real_inner_comm (p.fast c s y w)]; ring
    _ = _ := by
      rw [halfGram, halfGram, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [A, x]
      rw [sym_apply]
      ring

private theorem fluctuations (c : D) (s : Scale) (y z w : D) (ρ : ι × Fin d → D → ℝ) :
    nativeChartGramForm (p.fast c s y) z w - p.mean (materialPoint c s y) z w =
      ∑ e : PairEvent ι, p.amplitude ρ (.inl e) (materialPoint c s y) * p.carrier (.inl e) c s y *
        sym (p.atomFirst e.1.1 (materialPoint c s y)) (p.atomFirst e.1.2 (materialPoint c s y)) z w := by
  classical
  rw [p.gram_all]
  simp only [mean, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hz : p.eventRow (.inl e) = 0
  · cases hs : isSine e.2 <;> simp [amplitude, carrier, eventPhase, eventSine, nativePhase, hz, hs, wave]
  · simp [amplitude, hz]

end MainPacket




namespace MainPacket

variable {Reg G : Type*} [Fintype ι] [Fintype G] [Fintype κ]
variable (p : MainPacket Reg ι n d N)

private theorem recSum (f : ReceiverEvent ι d → ℝ) :
    ∑ e : ReceiverEvent ι d, f e =
      ∑ i : ι, ∑ h : Fin 2, (f ((i,h),true) + f ((i,h),false)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, add_comm]

private theorem receiver_model (ρ : ι × Fin d → D → ℝ) (v : ι → D → Cov)
    (c : D) (s : Scale) (y z w : D) :
    (-2:ℝ) * (∑ i : ι × Fin d, p.coefficient i c s y *
      (ρ i (materialPoint c s y) * sym (v i.1 (materialPoint c s y)) (v i.1 (materialPoint c s y)) z w)) =
    ∑ e : ReceiverEvent ι d, p.receiverCoeff ρ e (materialPoint c s y) * p.carrier (.inr e) c s y *
      sym (v e.1.1 (materialPoint c s y)) (v e.1.1 (materialPoint c s y)) z w := by
  classical
  let x := materialPoint c s y
  let test := fun i : ι => sym (v i x) (v i x) z w
  let part (i : ι) (k : Fin d) (h : Fin 2) (b : Bool) :=
    p.receiverPart ρ ((i,h),b) k x * p.carrier (.inr ((i,h),b)) c s y * test i
  have hz (i : ι) (h : Fin 2) (b : Bool) :
      nativePhase (p.eventPhase (.inr ((i,h),b))) c s y =
        (TerminalFourierData.harmonicOrder h : ℝ) * nativePhase (p.phase i) c s y := by
    change (s:ℝ)⁻¹ * (p.slow (materialPoint c s y))
      (TerminalFourierData.harmonicOrder h • p.row i) = _
    rw [map_zsmul]
    simp only [zsmul_eq_mul, nativePhase, phase, materialPoint, smul_eq_mul]
    ring
  have coord (i : ι) (k : Fin d) : (-2:ℝ)* (p.coefficient (i,k) c s y*(ρ (i,k) x*test i)) =
      ∑ h : Fin 2, (part i k h true + part i k h false) := by
    simp only [coefficient, harmonicPrimitive, trigWave, inner_sum, inner_add_right,
      real_inner_smul_right, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    simp only [part, carrier, hz]
    simp [receiverPart, eventSine, wave, eventPhase, eventRow, atomRow,
      nativePhase, materialPoint, phase, x, zsmul_eq_mul, mul_div_assoc]
    <;> ring
  rw [recSum, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  trans ∑ k : Fin d, ∑ h : Fin 2, (part i k h true + part i k h false)
  · exact Finset.sum_congr rfl (fun k _ => coord i k)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp only [receiverCoeff, Finset.sum_mul, ← Finset.sum_add_distrib] <;> rfl

private theorem position_rows (c : D) (s : Scale) :
    p.position c s = packetPosition Finset.univ (fun i => p.coefficient i c s)
      (fun i y => p.column i (materialPoint c s y)) := by
  classical
  funext y
  simp only [position, packetPosition, rowPosition, Fintype.sum_prod_type, coefficient, column]
  apply Finset.sum_congr rfl
  intro i _
  let x := materialPoint c s y
  let a := harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
    (p.accel i x).1 (p.accel i x).2 (nativePhase (p.phase i) c s y)
  have expand : ∑ k : Fin d, inner ℝ (basisVec k) a • basisVec k = a := by
    simpa only [basisVec, OrthonormalBasis.repr_apply_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr a
  calc
    p.mask i x • p.transport i x a = p.mask i x • p.transport i x
        (∑ k : Fin d, inner ℝ (basisVec k) a • basisVec k) := by rw [expand]
    _ = _ := by simp only [map_sum, map_smul, Finset.smul_sum, smul_smul] <;> rfl

def angularFirst (e : Event ι d) (x : D) : Cov := fderiv ℝ (p.eventPhase e) x

def paidCovector (plan : CopyPlan (Event ι d) κ G n) (ρ : ι × Fin d → D → ℝ)
    (v : ι → D → Cov) (e : Event ι d) (x : D) : Cov :=
  plan.tangentCovector (p.amplitude ρ) (p.firstLeft v) (p.firstRight v) p.angularFirst e x

/-- The two signs here are the signs of the acceleration slots, before
integrating twice. A cosine invoice uses the sine acceleration slot. -/
def tangent (plan : CopyPlan (Event ι d) κ G n) (ρ : ι × Fin d → D → ℝ)
    (v : ι → D → Cov) (lift : D → D →L[ℝ] V) :
    MainPacket Reg (Event ι d) n n N where
  slow := p.slow
  row := p.eventRow
  mask := fun _ _ => 1
  transport := fun _ => lift
  accel := fun e x =>
    let ξ := (InnerProductSpace.toDual ℝ D).symm (p.paidCovector plan ρ v e x)
    if eventSine e then (![-(2:ℝ)⁻¹ • ξ, 0], ![0,0])
    else (![0,0], ![(2:ℝ)⁻¹ • ξ,0])

private theorem signed_velocity (tag : Bool) (ξ : D) (θ : ℝ) :
    let slots : (Fin 2 → D) × (Fin 2 → D) :=
      if tag then (![-(2:ℝ)⁻¹ • ξ, 0], ![0,0]) else (![0,0], ![(2:ℝ)⁻¹ • ξ,0])
    harmonicPrimitiveVelocity Finset.univ TerminalFourierData.harmonicOrder slots.1 slots.2 θ =
      (-(2:ℝ)⁻¹ * wave tag θ) • ξ := by
  cases tag <;> norm_num [wave,harmonicPrimitiveVelocity,trigWave,Fin.sum_univ_two,
    TerminalFourierData.harmonicOrder,smul_smul] <;> module

private theorem tangent_fast (plan : CopyPlan (Event ι d) κ G n)
    (ρ : ι × Fin d → D → ℝ) (v : ι → D → Cov) (lift : D → D →L[ℝ] V)
    (c : D) (s : Scale) (y z : D) :
    (p.tangent plan ρ v lift).fast c s y z =
      ∑ e : Event ι d, (-(2:ℝ)⁻¹ * p.angularFirst e (materialPoint c s y) z * p.carrier e c s y) •
        lift (materialPoint c s y) ((InnerProductSpace.toDual ℝ D).symm
          (p.paidCovector plan ρ v e (materialPoint c s y))) := by
  classical
  simp only [fast, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro e _
  let x := materialPoint c s y
  let ξ := (InnerProductSpace.toDual ℝ D).symm (p.paidCovector plan ρ v e x)
  let θ := nativePhase (p.eventPhase e) c s y
  let tag := eventSine e
  let slots : (Fin 2 → D) × (Fin 2 → D) :=
    if tag then (![-(2:ℝ)⁻¹ • ξ, 0], ![0,0]) else (![0,0], ![(2:ℝ)⁻¹ • ξ,0])
  change p.angularFirst e x z • ((1:ℝ) • lift x
    (harmonicPrimitiveVelocity Finset.univ TerminalFourierData.harmonicOrder slots.1 slots.2 θ)) =
      (-(2:ℝ)⁻¹ * p.angularFirst e x z * wave tag θ) • lift x ξ
  have velocity : harmonicPrimitiveVelocity Finset.univ TerminalFourierData.harmonicOrder
      slots.1 slots.2 θ = (-(2:ℝ)⁻¹ * wave tag θ) • ξ := signed_velocity tag ξ θ
  rw [one_smul,velocity,map_smul,smul_smul]
  congr 1
  ring

private theorem tangent_mixed (plan : CopyPlan (Event ι d) κ G n)
    (ρ : ι × Fin d → D → ℝ) (v : ι → D → Cov) (P : D → V)
    (lift : D → D →L[ℝ] V) (c : D) (s : Scale) (y z w : D)
    (hinj : Function.Injective (fderiv ℝ P y))
    (hlift : ∀ ξ : Cov, lift (materialPoint c s y) ((InnerProductSpace.toDual ℝ D).symm ξ) =
      dualTangentLift (fderiv ℝ P y) ξ) :
    (orderedGram (fderiv ℝ P y) ((p.tangent plan ρ v lift).fast c s y) +
      orderedGram ((p.tangent plan ρ v lift).fast c s y) (fderiv ℝ P y)) z w =
    -(∑ e : Event ι d, p.carrier e c s y * sym (p.angularFirst e (materialPoint c s y))
      (p.paidCovector plan ρ v e (materialPoint c s y)) z w) := by
  classical
  let x := materialPoint c s y
  have pair (ξ : Cov) (u : D) : inner ℝ (fderiv ℝ P y u)
      (lift x ((InnerProductSpace.toDual ℝ D).symm ξ)) = ξ u := by
    rw [hlift]
    exact TangentPrimitive.coefficient_pair P (fun _ => ξ) y u hinj
  change inner ℝ (fderiv ℝ P y z) ((p.tangent plan ρ v lift).fast c s y w) +
    inner ℝ ((p.tangent plan ρ v lift).fast c s y z) (fderiv ℝ P y w) = _
  rw [real_inner_comm ((fderiv ℝ P y) w) ((p.tangent plan ρ v lift).fast c s y z),
    p.tangent_fast, p.tangent_fast]
  simp only [inner_sum, real_inner_smul_right, pair, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [sym_apply]
  simp only [x] at pair
  simp only [pair] <;> ring

def donors (plan : CopyPlan (Event ι d) κ G n) (ρ : ι × Fin d → D → ℝ)
    (c : D) (s : Scale) : κ → D → ℝ :=
  plan.donor (p.amplitude ρ) (fun e => p.carrier e c s) (materialPoint c s)

def normalPosition (plan : CopyPlan (Event ι d) κ G n) (ρ : ι × Fin d → D → ℝ)
    (U : κ → D → V) (c : D) (s : Scale) (C : ℝ) : D → V :=
  p.position c s + (2*C)⁻¹ • packetPosition Finset.univ (p.donors plan ρ c s) U

def update (plan : CopyPlan (Event ι d) κ G n) (ρ : ι × Fin d → D → ℝ)
    (v : ι → D → Cov) (U : κ → D → V) (lift : D → D →L[ℝ] V)
    (c : D) (s : Scale) (μ C : ℝ) : D → V :=
  μ • p.position c s + (μ/(2*C)) • packetPosition Finset.univ (p.donors plan ρ c s) U +
    μ^2 • (p.tangent plan ρ v lift).position c s

/-- All rapid parts have now been constructed. Evaluate the two test vectors
only after forming the actual sums of columns and dual tangent coefficients. -/
private theorem model_cancels (plan : CopyPlan (Event ι d) κ G n) (ρ : ι × Fin d → D → ℝ)
    (v : ι → D → Cov) (read : κ → D → Cov) (P : D → V)
    (lift : D → D →L[ℝ] V) (c : D) (s : Scale) (y z w : D)
    (hp : ∀ o, p.amplitude ρ o (materialPoint c s y) ≠ 0 →
      ∑ g : G, plan.partition o g (materialPoint c s y) = 1)
    (hf : ∀ o g, let x := materialPoint c s y
      plan.partition o g x * p.amplitude ρ o x ≠ 0 →
      (plan.scheme o g).Firsts (fun j => read j x) (p.firstLeft v o x) (p.firstRight v o x)
        (p.angularFirst o x) (plan.shiftFirst o g x) (plan.baseFirst o g x) (plan.stepFirst o g x))
    (hinj : Function.Injective (fderiv ℝ P y))
    (hlift : ∀ ξ : Cov, lift (materialPoint c s y) ((InnerProductSpace.toDual ℝ D).symm ξ) =
      dualTangentLift (fderiv ℝ P y) ξ) :
    let x := materialPoint c s y
    let b := p.donors plan ρ c s
    let df := (p.tangent plan ρ v lift).fast c s y
    nativeChartGramForm (p.fast c s y) z w - p.mean x z w -
      2*(∑ i : ι × Fin d, p.coefficient i c s y*(ρ i x*sym (v i.1 x) (v i.1 x) z w)) -
      (∑ j : κ, b j y*(read j x z * read j x w)) +
      (orderedGram (fderiv ℝ P y) df + orderedGram df (fderiv ℝ P y)) z w = 0 := by
  classical
  intro x b df
  have hs := plan.settle (p.amplitude ρ) (fun e => p.carrier e c s) (materialPoint c s)
    (p.firstLeft v) (p.firstRight v) p.angularFirst read y z w hp hf
  rw [Fintype.sum_sum_type] at hs
  have hg := p.fluctuations c s y z w ρ
  have hr := p.receiver_model ρ v c s y z w
  have ht := p.tangent_mixed plan ρ v P lift c s y z w hinj hlift
  change _ - _ - 2 * _ - _ + _ = 0
  dsimp only [firstLeft, firstRight] at hs
  dsimp only [amplitude] at hg hs
  change _ - p.mean x z w = _ at hg
  dsimp only [x, b, df, donors, paidCovector] at *
  linarith only [hs, hg, hr, ht]

end MainPacket

open CriticalEmbedding.Installation.DonorGramJets (nativeScale)

private theorem packet_analytic_budgets
    {Reg : Type*} [Fintype ι] [Fintype γ]
    (J : ℕ) (φ : ι → D → ℝ) (ψ : γ → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω) :
    ∃ Λ ≥ (1 : ℝ), ∃ Hτ > (0 : ℝ), ∃ Hpos > (0 : ℝ),
    ∀ (main : MainPacket Reg ι n d N) (tang : MainPacket Reg γ n n N),
      main.phase = φ → tang.phase = ψ →
    ∀ (M P R : ι → ℝ) (Mτ Pτ Rτ : γ → ℝ) (c : D) (s : Scale)
      (rm rT ru : ι → Scale) (rmτ rTτ ruτ : γ → Scale) (t : ℝ)
      (O S : Set D) (old : D → V) (A μ C : ℝ)
      (L : Finset κ) (b : κ → D → ℝ) (U : κ → D → V) (B Q : κ → ℝ),
      (s : ℝ) ≤ 1 → 0 ≤ t → t ≤ 1 → 0 < μ → μ ≤ 1 → 1 ≤ C →
      (∀ i, (s:ℝ)/(rm i:ℝ) ≤ t ∧ (s:ℝ)/(rT i:ℝ) ≤ t ∧ (s:ℝ)/(ru i:ℝ) ≤ t) →
      (∀ o, (s:ℝ)/(rmτ o:ℝ) ≤ t ∧ (s:ℝ)/(rTτ o:ℝ) ≤ t ∧ (s:ℝ)/(ruτ o:ℝ) ≤ t) →
      IsOpen O → S ⊆ O → MapsTo (materialPoint c s) O Ω → MapsTo (materialPoint c s) S K →
      DifferentiableOn ℝ old O → JetBudget J nativeScale O S (fderiv ℝ old) A →
      (∀ i, JetBudget (J+1) (rm i) Ω (materialPoint c s '' S) (main.mask i) (M i)) →
      (∀ i, JetBudget (J+1) (rT i) Ω (materialPoint c s '' S) (main.transport i) (P i)) →
      (∀ i, JetBudget (J+1) (ru i) Ω (materialPoint c s '' S) (main.accel i) (R i)) →
      (∀ o, JetBudget (J+1) (rmτ o) Ω (materialPoint c s '' S) (tang.mask o) (Mτ o)) →
      (∀ o, JetBudget (J+1) (rTτ o) Ω (materialPoint c s '' S) (tang.transport o) (Pτ o)) →
      (∀ o, JetBudget (J+1) (ruτ o) Ω (materialPoint c s '' S) (tang.accel o) (Rτ o)) →
      (∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j)) →
      (∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (U j) O) →
      (∀ j ∈ L, ∀ y ∈ S, ‖U j y‖ ≤ 1) → (∀ j ∈ L, 0 ≤ Q j) →
      (∀ j ∈ L, positiveJets J S (U j) (t * Q j)) →
      (∀ y ∈ O, ∀ i, ∀ j ∈ L, y ∈ tsupport (main.mask i ∘ materialPoint c s) →
        y ∈ tsupport (b j) → ∀ z : E d, inner ℝ (main.transport i (materialPoint c s y) z) (U j y) = 0) →
      let Y := tang.position c s
      let Z := μ • main.position c s + (μ/(2*C)) • packetPosition L b U + μ^2 • Y
      let G := fun (f : D → V) (y : D) => nativeChartGramForm (fderiv ℝ f y)
      let oldMixed := fun y : D =>
        ((ContinuousLinearMap.toSesqForm (fderiv ℝ Z y)).comp (fderiv ℝ old y) : Form) +
        ((ContinuousLinearMap.toSesqForm (fderiv ℝ old y)).comp (fderiv ℝ Z y) : Form)
      let mixed := fun (y : D) (D' : D →L[ℝ] V) =>
        NewBatch09.orderedGram (fderiv ℝ old y) D' + NewBatch09.orderedGram D' (fderiv ℝ old y)
      let H := (2:ℝ)^J
      let H₁ := (2:ℝ)^(J+1)
      let W := ∑ i, M i * P i * R i
      let Wτ := ∑ o, Mτ o * Pτ o * Rτ o
      let Am := (d:ℝ) * Λ * W
      let B₀ := ∑ j ∈ L, B j
      let B₁ := ∑ j ∈ L, B j * Q j
      let Dp := B₀ + B₁
      let Lt := Hpos * Wτ
      JetBudget J nativeScale O S
        (fun y => (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y) - nativeChartGramForm (main.fast c s y))
        (H^3*B₀^2/C ^ 2 + t*H^3*(3*Am*Dp + 2*B₀*B₁ + B₁^2) +
          μ*H*(2*(H₁*(Am+Dp/2))*Lt + Lt^2) + Λ * t*W^2) ∧
      JetBudget J nativeScale O S
        (fun y => (μ^2)⁻¹ • mixed y (fderiv ℝ ((μ^2) • Y) y) - mixed y (tang.fast c s y))
        (Hτ*A*t*Wτ) ∧ DifferentiableOn ℝ Y O := by
  classical
  obtain ⟨Λ, hΛ, quadratic⟩ :=
    ThirdBatch07.MaskedTerminalQuadratic.exists_masked_terminal_quadratic_fast_gram_budget
      (d := d) (N := N) (κ := κ) J Finset.univ φ K Ω hK hΩ hKΩ (fun i _ => hφ i)
  obtain ⟨Hτ, hHτ, tangentStrain⟩ := ThirdBatch07.masked_tangent_strain_consumer
    (d := n) (N := N) J Finset.univ ψ K Ω hK hΩ hKΩ (fun o _ => hψ o)
  have single (o : γ) :=
    ThirdBatch07.MaskedFourModeFinitePosition.exists_masked_fourModePrimitive_finite_position_budget
      (d := n) (N := N) J (ψ o) K Ω hK hΩ hKΩ (hψ o)
  choose p hp rowPositionBound using single
  let Hpos := 1 + ∑ o, p o
  have hHpos : 0 < Hpos := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun o _ => (hp o).le)
  have leHpos (o : γ) : p o ≤ Hpos :=
    (Finset.single_le_sum (fun a _ => (hp a).le) (Finset.mem_univ o)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨Λ, hΛ, Hτ, hHτ, Hpos, hHpos, ?_⟩
  intro main tang mainPhase tangPhase M P R Mτ Pτ Rτ c s rm rT ru rmτ rTτ ruτ t O S
    old A μ C L b U B Q hs ht ht₁ hμ hμ₁ hC ratios ratiosτ hO hSO hmap hobs hold hOld
    hm hT hu hmτ hTτ huτ hb hU bU hQ dU horth
  subst φ
  subst ψ
  have order_eq : TerminalFourierData.harmonicOrder = (fun i : Fin 2 => (i.val : ℤ) + 1) := rfl
  let posRow (o : γ) (y : D) := tang.mask o (materialPoint c s y) • tang.transport o (materialPoint c s y)
    (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (tang.accel o (materialPoint c s y)).1 (tang.accel o (materialPoint c s y)).2
      (nativePhase (tang.phase o) c s y))
  let weight (o : γ) := Mτ o * Pτ o * Rτ o
  have width (r : Scale) (hr : (s:ℝ)/(r:ℝ) ≤ t) : (s:ℝ) ≤ (r:ℝ) := by
    simpa only [one_mul] using (div_le_iff₀ r.property).mp (hr.trans ht₁)
  have rows (o : γ) : JetBudget (J+1) nativeScale O S (posRow o) (Hpos * weight o) := by
    have h := rowPositionBound o (Mτ o) (Pτ o) (Rτ o) c s (rmτ o) (rTτ o) (ruτ o)
      hs (width _ (ratiosτ o).1) (width _ (ratiosτ o).2.1) (width _ (ratiosτ o).2.2)
      O S (tang.mask o) (tang.transport o) (tang.accel o) hO hSO hmap hobs
      (hmτ o) (hTτ o) (huτ o) 0
    have h' : JetBudget (J+1) nativeScale O S (posRow o) (p o * Mτ o * Pτ o * Rτ o) := by
      dsimp only [posRow]
      simpa only [materialPoint, order_eq, zero_add] using h
    apply JetBudget.le h'
    calc
      p o * Mτ o * Pτ o * Rτ o ≤ Hpos * Mτ o * Pτ o * Rτ o :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (leHpos o) (hmτ o).2.1) (hTτ o).2.1) (huτ o).2.1
      _ = Hpos * weight o := by dsimp only [weight]; ring
  have hY : JetBudget (J+1) nativeScale O S (tang.position c s) (Hpos * ∑ o, weight o) := by
    rw [Finset.mul_sum]
    change JetBudget (J+1) nativeScale O S (fun y => ∑ o, posRow o y) _
    refine ⟨ContDiffOn.sum (fun o _ => (rows o).1), Finset.sum_nonneg (fun o _ => (rows o).2.1), ?_⟩
    intro k hk y hy
    have hk' : (k : ℕ∞ω) ≤ (J+1 : ℕ) := by exact_mod_cast hk
    rw [iteratedFDeriv_fun_sum_apply (fun o _ =>
      ((rows o).1.contDiffAt (hO.mem_nhds (hSO hy))).of_le hk')]
    simp only [one_pow, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => by
      simpa only [nativeScale, one_pow, one_mul] using (rows o).2.2 k hk y hy)
  have q9 := quadratic M P R c s rm rT ru t hs ht ht₁ (fun i _ => ratios i) O S
    main.mask main.transport main.accel (fun _ => 0) L b U B Q old (tang.position c s) μ C
    (Hpos * ∑ o, weight o) hO hSO hmap hobs (fun i _ => hm i) (fun i _ => hT i)
    (fun i _ => hu i) hμ hμ₁ hC hold hY hb hU bU hQ dU (fun y hy i _ j hj => horth y hy i j hj)
  have q10 := tangentStrain A μ Mτ Pτ Rτ c s rmτ rTτ ruτ t hμ hs ht ht₁
    (fun o _ => ratiosτ o) O S tang.mask tang.transport tang.accel (fun _ => 0) old
    hO hSO hold hOld hmap hobs (fun o _ => hmτ o) (fun o _ => hTτ o) (fun o _ => huτ o)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [MainPacket.fast, materialPoint, weight] at q9 ⊢
    simpa only [MainPacket.position_fun, order_eq, zero_add] using q9
  · dsimp only [MainPacket.fast, materialPoint] at q10 ⊢
    simpa only [MainPacket.position_fun, order_eq, zero_add] using q10
  · exact hY.1.differentiableOn (by simp)

section OldNormalRows

private local instance normalRowMapNorm : NormedAddCommGroup (D →L[ℝ] V) := inferInstance
private local instance normalRowMapSpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance normalRowHessNorm : NormedAddCommGroup (D →L[ℝ] D →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance normalRowHessSpace : NormedSpace ℝ (D →L[ℝ] D →L[ℝ] V) := inferInstance

/-- Sum the Leibniz budgets for the actual weighted tensor discrepancies. -/
private theorem paid_normal_products {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (I : Finset ι) (a : ι → D → ℝ) (err : ι → D → Form) (A e : ι → ℝ) (eOld : ℝ)
    (ha : ∀ i ∈ I, JetBudget J nativeScale O S (a i) (A i))
    (he : ∀ i ∈ I, JetBudget J nativeScale O S (err i) (eOld * e i)) :
    JetBudget J nativeScale O S (fun y => ∑ i ∈ I, a i y • err i y)
      (((2 : ℝ)^J * eOld) * ∑ i ∈ I, A i * e i) := by
  let field := fun i (y : D) => a i y • err i y
  let price := fun i => ((2 : ℝ)^J * eOld) * (A i * e i)
  have each (i) (hi : i ∈ I) : JetBudget J nativeScale O S (field i) (price i) := by
    apply JetBudget.le (JetBudget.smul hO hSO (ha i hi) (he i hi))
    dsimp only [price]
    exact le_of_eq (by ring)
  rw [Finset.mul_sum]
  refine ⟨ContDiffOn.sum (fun i hi => (each i hi).1),
    Finset.sum_nonneg (fun i hi => (each i hi).2.1), ?_⟩
  intro j hj y hy
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  change (nativeScale : ℝ)^j * ‖iteratedFDeriv ℝ j (fun z => ∑ i ∈ I, field i z) y‖ ≤
    ∑ i ∈ I, price i
  rw [iteratedFDeriv_fun_sum_apply
    (fun i hi => ((each i hi).1.contDiffAt (hO.mem_nhds (hSO hy))).of_le hj')]
  simp only [one_pow, one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    by simpa only [one_pow, one_mul] using (each i hi).2.2 j hj y hy)

/-- Pay the two ordered old strains using the true projected Hessian. Normality
is needed only for the combined normal displacement. -/
private theorem old_normal_row_budget
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (I : Finset ι) (L : Finset κ) (P : D → V) (μ C eOld : ℝ) (hC : 0 < C)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (Vd : κ → D → V)
    (model : ι → D → Form) (rankForm : κ → D → Form) (wgt : κ → D → ℝ)
    (A e : ι → ℝ) (B f : κ → ℝ)
    (hP : ContDiffOn ℝ 2 P O)
    (ha : ∀ i ∈ I, JetBudget J nativeScale O S (a i) (A i))
    (hb : ∀ j ∈ L, JetBudget J nativeScale O S (b j) (B j))
    (hm : ∀ i ∈ I, JetBudget J nativeScale O S
      (fun y => normalizedNormalShapeRow μ P (U i) y - model i y) (eOld * e i))
    (hd : ∀ j ∈ L, JetBudget J nativeScale O S
      (fun y => normalizedNormalShapeRow μ P (Vd j) y - wgt j y • rankForm j y) (eOld * f j))
    (hplateau : ∀ j ∈ L, ∀ y ∈ O, b j y * (C - wgt j y) = 0) :
    let M := packetPosition I a U + (1 / (2*C)) • packetPosition L b Vd
    DifferentiableOn ℝ M O →
    (∀ y ∈ O, M y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) →
    JetBudget J nativeScale O S
      (fun y => μ⁻¹ • normalMixedTensor P M y +
        (2 : ℝ) • (∑ i ∈ I, a i y • model i y) + ∑ j ∈ L, b j y • rankForm j y)
      (((2 : ℝ)^J * eOld) * (2 * (∑ i ∈ I, A i * e i) + C⁻¹ * ∑ j ∈ L, B j * f j)) := by
  classical
  intro M hM hn
  let errM := fun i y => normalizedNormalShapeRow μ P (U i) y - model i y
  let errD := fun j y => normalizedNormalShapeRow μ P (Vd j) y - wgt j y • rankForm j y
  let EM (y : D) := ∑ i ∈ I, a i y • errM i y
  let ED (y : D) := ∑ j ∈ L, b j y • errD j y
  have m := paid_normal_products hO hSO I a errM A e eOld ha hm
  have d := paid_normal_products hO hSO L b errD B f eOld hb hd
  have paid : JetBudget J nativeScale O S ((-2 : ℝ) • EM + (-C⁻¹) • ED)
      (((2 : ℝ)^J * eOld) * (2 * (∑ i ∈ I, A i * e i) + C⁻¹ * ∑ j ∈ L, B j * f j)) := by
    apply JetBudget.le (JetBudget.add hO hSO
      (JetBudget.const_smul hO hSO (-2 : ℝ) m) (JetBudget.const_smul hO hSO (-C⁻¹) d))
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_neg, abs_of_pos (inv_pos.mpr hC)]
    exact le_of_eq (by ring)
  let target (y : D) := μ⁻¹ • normalMixedTensor P M y +
    (2 : ℝ) • (∑ i ∈ I, a i y • model i y) + ∑ j ∈ L, b j y • rankForm j y
  have eq : Set.EqOn target ((-2 : ℝ) • EM + (-C⁻¹) • ED) O := by
    intro y hy
    let H : V →L[ℝ] Form := μ⁻¹ •
      ((normalHessianPair : V →L[ℝ] (D →L[ℝ] D →L[ℝ] V) →L[ℝ] Form).flip
        (nativeSecondFormArray P y))
    have old : μ⁻¹ • normalMixedTensor P M y = (-2 : ℝ) • H (M y) := by
      rw [normalMixedTensor_eqOn_projectedHessian P M hO hP hM hn hy]
      exact smul_comm μ⁻¹ (-2 : ℝ) _
    have expand : H (M y) = (∑ i ∈ I, a i y • normalizedNormalShapeRow μ P (U i) y) +
        (1 / (2*C)) • (∑ j ∈ L, b j y • normalizedNormalShapeRow μ P (Vd j) y) := by
      change H ((∑ i ∈ I, a i y • U i y) + (1 / (2*C)) • (∑ j ∈ L, b j y • Vd j y)) =
        (∑ i ∈ I, a i y • H (U i y)) + (1 / (2*C)) • (∑ j ∈ L, b j y • H (Vd j y))
      simp only [map_add, map_sum, map_smul]
    have plateau : (∑ j ∈ L, b j y • (wgt j y • rankForm j y)) =
        C • (∑ j ∈ L, b j y • rankForm j y) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hw := hplateau j hj y hy
      rw [mul_sub, sub_eq_zero] at hw
      rw [smul_smul, smul_smul, ← hw, mul_comm (b j y) C]
    have strongFactor : (-2 : ℝ) * (1 / (2*C)) = -C⁻¹ := by
      field_simp [hC.ne'] <;> ring
    have invFactor : (-C⁻¹) * C = (-1 : ℝ) := by
      rw [neg_mul, inv_mul_cancel₀ hC.ne']
    dsimp only [target, EM, ED, errM, errD, Pi.add_apply, Pi.smul_apply]
    rw [old, expand, smul_add, smul_smul, strongFactor]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [plateau]
    simp only [smul_smul, invFactor, neg_one_smul]
    module
  refine ⟨paid.1.congr (fun _ hy => eq hy), paid.2.1, ?_⟩
  intro j hj y hy
  change (nativeScale : ℝ)^j * ‖iteratedFDeriv ℝ j target y‖ ≤ _
  rw [((eq.eventuallyEq_of_mem (hO.mem_nhds (hSO hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj y hy

end OldNormalRows



private theorem buy_occurrences {Ev : Type*} [Fintype Ev]
    (J : ℕ) (ψ : Ev → D → ℝ) (V₀ : Ev → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω) (hV : ∀ o, 0 ≤ V₀ o) :
    ∃ price : Ev → ℝ, (∀ o, 0 < price o) ∧
      ∀ (o : Ev) (q : D → ℝ) (sinTag : Bool) (Q : ℝ) (r : Scale) (c : D) (s : Scale)
        (O S : Set D), 0 ≤ Q → (s:ℝ) ≤ 1 → (s:ℝ)/(r:ℝ) ≤ (1+Q)⁻¹ →
        IsOpen O → S ⊆ O → MapsTo (materialPoint c s) O Ω → MapsTo (materialPoint c s) S K →
        ContDiffOn ℝ (J+1 : ℕ) q Ω → (∀ x ∈ materialPoint c s '' S, |q x| ≤ V₀ o) →
        (∀ k : ℕ, 1 ≤ k → k ≤ J+1 → ∀ x ∈ materialPoint c s '' S,
          (r:ℝ)^k*‖iteratedFDeriv ℝ k q x‖ ≤ Q) →
        JetBudget (J+1) nativeScale O S
          (fun y => q (materialPoint c s y) * wave sinTag (nativePhase (ψ o) c s y)) (price o) := by
  classical
  have singleton (o : Ev) := ThirdBatch07.strong_coefficient_budget_consumer J ({()} : Finset Unit)
    (fun _ => ψ o) K Ω hK hΩ hKΩ (fun _ _ => hψ o) (fun _ => V₀ o) (fun _ _ => hV o)
  choose p hp receipt using singleton
  refine ⟨p, hp, ?_⟩
  intro o q tag Q r c s O S hQ hs hr hO hSO hmap hobs hq hval hj
  obtain ⟨δ, _, hδ, _, use⟩ := receipt o (fun _ => Q) (fun _ _ => hQ)
  have hδ' : δ = (1+Q)⁻¹ := by simpa using hδ
  let angle : ℝ := if tag then -(Real.pi/2) else 0
  have row := use c s (fun _ => r) hs (fun _ _ => by simpa only [hδ'] using hr) O S (fun _ => q)
    (fun _ => angle) hO hSO hmap hobs (fun _ _ => hq) (fun _ _ => hval) (fun _ _ => hj)
  cases tag <;> simpa [angle, wave, materialPoint, add_comm (-(Real.pi/2)),
    ← sub_eq_add_neg, Real.cos_sub_pi_div_two] using row

namespace CopyPlan
variable {Ev G : Type*} [Fintype Ev] [Fintype G] [Fintype κ] (p : CopyPlan Ev κ G n)

open Classical in
def donorPrice (price : Ev → ℝ) (j : κ) : ℝ :=
  ∑ e : p.Entry, if p.payName e = j then price e.1 else 0

private theorem budget_donor {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (a carrier : Ev → D → ℝ) (point : D → D) (price : Ev → ℝ) (j : κ)
    (rows : ∀ e : p.Entry, JetBudget (J+1) nativeScale O S
      (fun y => p.slowCharge a e (point y)*carrier e.1 y) (price e.1)) :
    JetBudget (J+1) nativeScale O S (p.donor a carrier point j) (p.donorPrice price j) := by
  classical
  let wave' (e : p.Entry) (y : D) := if p.payName e = j then
    p.slowCharge a e (point y)*carrier e.1 y else 0
  let paid (e : p.Entry) := if p.payName e = j then price e.1 else 0
  have each (e : p.Entry) : JetBudget (J+1) nativeScale O S (wave' e) (paid e) := by
    by_cases h : p.payName e = j
    · simpa only [wave', paid, if_pos h] using rows e
    · simp only [wave', paid, if_neg h]
      exact ⟨contDiffOn_const, le_rfl, fun k _ y _ => by simp⟩
  change JetBudget (J+1) nativeScale O S (fun y => ∑ e : p.Entry, wave' e y)
    (∑ e : p.Entry, paid e)
  refine ⟨ContDiffOn.sum (fun e _ => (each e).1),
    Finset.sum_nonneg (fun e _ => (each e).2.1), ?_⟩
  intro k hk y hy
  have hk' : (k : ℕ∞ω) ≤ (J+1 : ℕ) := by exact_mod_cast hk
  rw [iteratedFDeriv_fun_sum_apply (fun e _ =>
    ((each e).1.contDiffAt (hO.mem_nhds (hSO hy))).of_le hk')]
  simp only [nativeScale, one_pow, one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => by
    simpa only [nativeScale, one_pow, one_mul] using (each e).2.2 k hk y hy)

private theorem total_price (price : Ev → ℝ) :
    ∑ j : κ, p.donorPrice price j = ∑ e : p.Entry, price e.1 := by
  classical
  simp only [donorPrice]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem total_price_le (price : Ev → ℝ) (hprice : ∀ o, 0 ≤ price o) :
    ∑ j : κ, p.donorPrice price j ≤ ∑ o : Ev, ∑ _g : G, (5:ℝ)*price o := by
  classical
  rw [p.total_price]
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro o _
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro g _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (p.scheme o g).count ≤ 5 := by cases p.scheme o g <;> simp [Funding.count]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hprice o)
end CopyPlan

/-- Both ordered background pairings split on the actual open chart before
the projected Hessian is used on the normal summand. -/
private theorem divided_old_mixed_split {O : Set D} (hO : IsOpen O)
    (P Z M Y : D → V) (μ : ℝ) (hμ : μ ≠ 0)
    (hZ : Set.EqOn Z (μ • M + μ^2 • Y) O)
    (hM : DifferentiableOn ℝ M O) (hY : DifferentiableOn ℝ Y O) :
    Set.EqOn (fun x => (μ^2)⁻¹ • normalMixedTensor P Z x)
      (fun x => μ⁻¹ • normalMixedTensor P M x + normalMixedTensor P Y x) O := by
  intro x hx
  have hm := (hM x hx).differentiableAt (hO.mem_nhds hx)
  have hy := (hY x hx).differentiableAt (hO.mem_nhds hx)
  have dz : fderiv ℝ Z x = μ • fderiv ℝ M x + μ^2 • fderiv ℝ Y x := by
    rw [(hZ.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq,
      fderiv_add (hm.const_smul μ) (hy.const_smul (μ^2)),
      fderiv_const_smul hm μ, fderiv_const_smul hy (μ^2)]
  ext v w
  change (μ^2)⁻¹ * (inner ℝ (fderiv ℝ P x v) (fderiv ℝ Z x w) +
      inner ℝ (fderiv ℝ Z x v) (fderiv ℝ P x w)) =
    μ⁻¹ * (inner ℝ (fderiv ℝ P x v) (fderiv ℝ M x w) +
      inner ℝ (fderiv ℝ M x v) (fderiv ℝ P x w)) +
    (inner ℝ (fderiv ℝ P x v) (fderiv ℝ Y x w) +
      inner ℝ (fderiv ℝ Y x v) (fderiv ℝ P x w))
  rw [dz]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left]
  field_simp [hμ] <;> ring


/-- Raw physical prices for one four-mode family, at three possibly different
old widths. All three fields are read at the same affine material point. -/
structure PacketPrices (ι : Type*) where
  mask : ι → ℝ
  transport : ι → ℝ
  accel : ι → ℝ
  rMask : ι → Scale
  rTransport : ι → Scale
  rAccel : ι → Scale

namespace PacketPrices
variable {Reg : Type*} [Fintype ι]

def total (p : PacketPrices ι) : ℝ := ∑ i, p.mask i * p.transport i * p.accel i

structure Valid (pr : PacketPrices ι) (p : MainPacket Reg ι n d N)
    (J : ℕ) (Ω S : Set D) (c : D) (s : Scale) (t : ℝ) : Prop where
  widths : ∀ i, (s:ℝ)/(pr.rMask i:ℝ) ≤ t ∧ (s:ℝ)/(pr.rTransport i:ℝ) ≤ t ∧
    (s:ℝ)/(pr.rAccel i:ℝ) ≤ t
  masks : ∀ i, JetBudget (J+1) (pr.rMask i) Ω (materialPoint c s '' S) (p.mask i) (pr.mask i)
  transports : ∀ i, JetBudget (J+1) (pr.rTransport i) Ω (materialPoint c s '' S)
    (p.transport i) (pr.transport i)
  accelerations : ∀ i, JetBudget (J+1) (pr.rAccel i) Ω (materialPoint c s '' S) (p.accel i) (pr.accel i)
end PacketPrices

/-- Late material data. The normal columns, unnormalized old shape models and
dual lift are actual fields; the strong coefficients and tangent position
are computed from the plan, never supplied here. -/
structure Window (Reg ι κ G : Type*) (n d N : ℕ) where
  main : MainPacket Reg ι n d N
  plan : CopyPlan (MainPacket.Event ι d) κ G n
  receiverSize : ι × Fin d → E n → ℝ
  receiverFirst : ι → E n → StrongDual ℝ (E n)
  donorPhase : κ → E n → ℝ
  donorColumn : κ → E n → E N
  donorStrength : κ → E n → ℝ
  lift : E n → E n →L[ℝ] E N
  old : E n → E N
  center : E n
  scale : Scale
  domain : Set (E n)
  observations : Set (E n)
  μ : ℝ
  C : ℝ
  t : ℝ
  eOld : ℝ
  oldPrice : ℝ
  mainPrices : PacketPrices ι
  tangentPrices : PacketPrices (MainPacket.Event ι d)
  columnPrice : κ → ℝ
  donorError : κ → ℝ
  coeffPrice : ι × Fin d → ℝ
  mainError : ι × Fin d → ℝ
  amplitudePrice : plan.Entry → ℝ
  amplitudeWidth : plan.Entry → Scale

namespace Window
variable {Reg G : Type*} [Fintype ι] [Fintype κ] [Fintype G]
variable (w : Window Reg ι κ G n d N)

abbrev point := materialPoint w.center w.scale

def donorFirst (j : κ) := fderiv ℝ (w.donorPhase j)

abbrev tangent := w.main.tangent w.plan w.receiverSize w.receiverFirst w.lift
abbrev b := w.main.donors w.plan w.receiverSize w.center w.scale
abbrev Z := w.main.update w.plan w.receiverSize w.receiverFirst w.donorColumn w.lift
  w.center w.scale w.μ w.C
abbrev normal := w.main.normalPosition w.plan w.receiverSize w.donorColumn w.center w.scale w.C

def model (i : ι × Fin d) (y : D) : Form :=
  w.receiverSize i (w.point y) • sym (w.receiverFirst i.1 (w.point y)) (w.receiverFirst i.1 (w.point y))

def rank (j : κ) (y : D) : Form :=
  sym (w.donorFirst j (w.point y)) (w.donorFirst j (w.point y))

def residual (y : D) : Form :=
  (w.μ^2)⁻¹ • (nativeChartGramForm (fderiv ℝ (w.old+w.Z) y) -
    nativeChartGramForm (fderiv ℝ w.old y)) - w.main.mean (w.point y)

/-- The supplied estimates refer only to the physical inputs and the individual
old row discrepancies. The row model retains its actual old strength off the
active support. -/
structure Valid (J : ℕ) (K Ω : Set D) (initial : MainPacket.Event ι d → ℝ) : Prop where
  openDomain : IsOpen w.domain
  observed : w.observations ⊆ w.domain
  material : MapsTo w.point w.domain Ω
  compactMaterial : MapsTo w.point w.observations K
  scale_le : (w.scale:ℝ) ≤ 1
  μ_pos : 0 < w.μ
  μ_le : w.μ ≤ 1
  C_ge : 1 ≤ w.C
  t_nonneg : 0 ≤ w.t
  t_le : w.t ≤ 1
  oldError_nonneg : 0 ≤ w.eOld
  regularOld : ContDiffOn ℝ 2 w.old w.domain
  oldJets : JetBudget J nativeScale w.domain w.observations (fderiv ℝ w.old) w.oldPrice
  regularMain : w.mainPrices.Valid w.main J Ω w.observations w.center w.scale w.t
  regularTangent : w.tangentPrices.Valid w.tangent J Ω w.observations w.center w.scale w.t
  regularDonor : ∀ j, ContDiffOn ℝ (J+1 : ℕ) (w.donorColumn j) w.domain
  donorUnit : ∀ j y, y ∈ w.observations → ‖w.donorColumn j y‖ ≤ 1
  nonnegColumn : ∀ j, 0 ≤ w.columnPrice j
  slowColumn : ∀ j, positiveJets J w.observations (w.donorColumn j) (w.t*w.columnPrice j)
  perpendicular : ∀ y ∈ w.domain, ∀ i j, y ∈ tsupport (w.main.mask i ∘ w.point) →
    y ∈ tsupport (w.b j) → ∀ z, inner ℝ (w.main.transport i (w.point y) z) (w.donorColumn j y) = 0
  split : ∀ o y, y ∈ w.domain → w.main.amplitude w.receiverSize o (w.point y) ≠ 0 →
    ∑ g, w.plan.partition o g (w.point y) = 1
  measured : ∀ o g y, y ∈ w.domain →
    w.plan.partition o g (w.point y) * w.main.amplitude w.receiverSize o (w.point y) ≠ 0 →
    (w.plan.scheme o g).Firsts (fun j => w.donorFirst j (w.point y))
      (w.main.firstLeft w.receiverFirst o (w.point y)) (w.main.firstRight w.receiverFirst o (w.point y))
      (w.main.angularFirst o (w.point y)) (w.plan.shiftFirst o g (w.point y))
      (w.plan.baseFirst o g (w.point y)) (w.plan.stepFirst o g (w.point y))
  actualLift : ∀ y ∈ w.domain, ∀ ξ : Cov,
    w.lift (w.point y) ((InnerProductSpace.toDual ℝ D).symm ξ) = dualTangentLift (fderiv ℝ w.old y) ξ
  injectiveOld : ∀ y ∈ w.domain, Function.Injective (fderiv ℝ w.old y)
  differentiableNormal : DifferentiableOn ℝ w.normal w.domain
  normality : ∀ y ∈ w.domain, w.normal y ∈ (LinearMap.range (fderiv ℝ w.old y).toLinearMap)ᗮ
  supportPlateau : ∀ j y, y ∈ w.domain → w.b j y*(w.C-w.donorStrength j y) = 0
  regularAmplitude : ∀ e, ContDiffOn ℝ (J+1 : ℕ)
    (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) Ω
  boundedAmplitude : ∀ e x, x ∈ w.point '' w.observations →
    |w.plan.slowCharge (w.main.amplitude w.receiverSize) e x| ≤ initial e.1
  positiveAmplitudePrice : ∀ e, 0 ≤ w.amplitudePrice e
  slowAmplitude : ∀ e k, 1 ≤ k → k ≤ J+1 → ∀ x ∈ w.point '' w.observations,
    (w.amplitudeWidth e:ℝ)^k * ‖iteratedFDeriv ℝ k (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) x‖
      ≤ w.amplitudePrice e
  amplitudeRatio : ∀ e, (w.scale:ℝ)/(w.amplitudeWidth e:ℝ) ≤ (1+w.amplitudePrice e)⁻¹
  coefficients : ∀ i, JetBudget J nativeScale w.domain w.observations
    (w.main.coefficient i w.center w.scale) (w.coeffPrice i)
  mainRows : ∀ i, JetBudget J nativeScale w.domain w.observations
    (fun y => normalizedNormalShapeRow w.μ w.old (fun z => w.main.column i (w.point z)) y -
      w.model i y) (w.eOld * w.mainError i)
  donorRows : ∀ j, JetBudget J nativeScale w.domain w.observations
    (fun y => normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y -
      w.donorStrength j y • w.rank j y) (w.eOld * w.donorError j)

def gramPrice (J : ℕ) (Λ Hτ Hpos : ℝ) (B : κ → ℝ) : ℝ :=
  let H := (2:ℝ)^J
  let W := w.mainPrices.total
  let Wτ := w.tangentPrices.total
  let Am := (d:ℝ)*Λ * W
  let B₀ := ∑ j, B j
  let B₁ := ∑ j, B j*w.columnPrice j
  let Dp := B₀+B₁
  let Lt := Hpos*Wτ
  (H^3*B₀^2/w.C ^ 2 + w.t*H^3*(3*Am*Dp + 2*B₀*B₁+B₁^2) +
    w.μ*H*(2*((2:ℝ)^(J+1)*(Am+Dp/2))*Lt+Lt^2) + Λ * w.t*W^2) +
    Hτ*w.oldPrice*w.t*Wτ +
    (H*w.eOld)*(2*(∑ i, w.coeffPrice i*w.mainError i)+w.C⁻¹*(∑ j, B j*w.donorError j))
end Window

namespace MainPacket

private theorem mean_eq_formalTrigMean {Reg : Type*} [Fintype ι]
    (p : MainPacket Reg ι n d N) (x v w : D) :
    p.mean x v w = formalTrigMean
      (trigGramCoefficients (Finset.univ : Finset (Atom ι)) p.atomRow
        (fun a => (p.atomFirst a x v) • p.atomCos a x)
        (fun a => (p.atomFirst a x v) • p.atomSin a x)
        (fun a => (p.atomFirst a x w) • p.atomCos a x)
        (fun a => (p.atomFirst a x w) • p.atomSin a x)) := by
  classical
  let first (a : Atom ι) := p.atomFirst a x
  let cost (a b : Atom ι) : ℝ :=
    (if p.atomRow a = p.atomRow b then
      (inner ℝ (p.atomCos a x) (p.atomCos b x) + inner ℝ (p.atomSin a x) (p.atomSin b x))/2 else 0) +
    (if p.atomRow a + p.atomRow b = 0 then
      (inner ℝ (p.atomCos a x) (p.atomCos b x) - inner ℝ (p.atomSin a x) (p.atomSin b x))/2 else 0)
  let tagCost (a b : Atom ι) (k : Fin 4) : ℝ :=
    if p.eventRow (.inl ((a,b),k)) = 0 ∧ isSine k = false then
      p.quadCoeff ((a,b),k) x else 0
  have sumTags (a b : Atom ι) : (∑ k : Fin 4, tagCost a b k) = cost a b := by
    rw [Fin.sum_univ_four]
    norm_num [tagCost, eventRow, pairRow, isSine, quadCoeff, quadWeight, cost, sub_eq_zero]
  have costSymm (a b : Atom ι) : cost a b = cost b a := by
    dsimp only [cost]
    rw [show (p.atomRow a = p.atomRow b) ↔ p.atomRow b = p.atomRow a from eq_comm, add_comm (p.atomRow a) (p.atomRow b),
      real_inner_comm (p.atomCos a x) (p.atomCos b x), real_inner_comm (p.atomSin a x) (p.atomSin b x)]
  have readMean : p.mean x v w =
      ∑ a : Atom ι, ∑ b : Atom ι, cost a b * sym (first a) (first b) v w := by
    calc
      p.mean x v w = ∑ e : PairEvent ι, tagCost e.1.1 e.1.2 e.2 *
          sym (first e.1.1) (first e.1.2) v w := by
        simp only [mean, ContinuousLinearMap.sum_apply, smul_apply, smul_eq_mul, tagCost, first]
      _ = ∑ ab : Atom ι × Atom ι, ∑ k : Fin 4,
          tagCost ab.1 ab.2 k * sym (first ab.1) (first ab.2) v w := Fintype.sum_prod_type _
      _ = ∑ ab : Atom ι × Atom ι, cost ab.1 ab.2 * sym (first ab.1) (first ab.2) v w := by
        apply Finset.sum_congr rfl
        intro ab _
        rw [← Finset.sum_mul, sumTags]
      _ = _ := Fintype.sum_prod_type _
  have transpose :
      (∑ a : Atom ι, ∑ b : Atom ι, cost a b * (first b v * first a w)) =
      ∑ a : Atom ι, ∑ b : Atom ι, cost a b * (first a v * first b w) := by
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [costSymm b a]
  have twice :
      (∑ a : Atom ι, ∑ b : Atom ι, cost a b * sym (first a) (first b) v w) +
      (∑ a : Atom ι, ∑ b : Atom ι, cost a b * sym (first a) (first b) v w) =
      (∑ a : Atom ι, ∑ b : Atom ι, cost a b * (first a v * first b w)) +
      (∑ a : Atom ι, ∑ b : Atom ι, cost a b * (first b v * first a w)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [sym_apply]
    ring
  rw [transpose] at twice
  rw [readMean]
  calc
    _ = ∑ a : Atom ι, ∑ b : Atom ι, cost a b * (first a v * first b w) := by linarith only [twice]
    _ = _ := by
      rw [formalTrigMean_gram]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [cost, first]
      simp only [real_inner_smul_left, real_inner_smul_right]
      split_ifs <;> ring

end MainPacket

/-- A common ambient isometry on the weak block and orthogonal held axes kill
the four actual mixed pairings across blocks. Characters can still coincide. -/
private theorem gram_polynomial_by_orthogonal_blocks
    {Label Block Row W : Type*} [Fintype Block] [DecidableEq Block]
    [AddCommGroup Row] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : Finset Label) (tag : Label → Block) (k : Label → Row)
    (A B C D' : Label → W)
    (horth : ∀ i ∈ S, ∀ j ∈ S, tag i ≠ tag j →
      inner ℝ (A i) (C j) = 0 ∧ inner ℝ (B i) (D' j) = 0 ∧
      inner ℝ (B i) (C j) = 0 ∧ inner ℝ (A i) (D' j) = 0) :
    let block := fun g => trigGramCoefficients (S.filter (fun i => tag i = g)) k A B C D'
    trigGramCoefficients S k A B C D' = (∑ g, block g) ∧
      formalTrigMean (trigGramCoefficients S k A B C D') = ∑ g, formalTrigMean (block g) := by
  classical
  intro block
  let term (i j : Label) : (Row →₀ ℝ) × (Row →₀ ℝ) :=
    (Finsupp.single (k i - k j) ((inner ℝ (A i) (C j) + inner ℝ (B i) (D' j)) / 2) +
       Finsupp.single (k i + k j) ((inner ℝ (A i) (C j) - inner ℝ (B i) (D' j)) / 2),
     Finsupp.single (k i - k j) ((inner ℝ (B i) (C j) - inner ℝ (A i) (D' j)) / 2) +
       Finsupp.single (k i + k j) ((inner ℝ (B i) (C j) + inner ℝ (A i) (D' j)) / 2))
  have zeroTerm (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : tag i ≠ tag j) :
      term i j = 0 := by
    obtain ⟨hAC, hBD, hBC, hAD⟩ := horth i hi j hj hne
    simp [term, hAC, hBD, hBC, hAD]
  have split : trigGramCoefficients S k A B C D' = ∑ g, block g := by
    change (∑ i ∈ S, ∑ j ∈ S, term i j) =
      ∑ g : Block, ∑ i ∈ S.filter (fun i => tag i = g),
        ∑ j ∈ S.filter (fun j => tag j = g), term i j
    calc
      _ = ∑ g : Block, ∑ i ∈ S.filter (fun i => tag i = g), ∑ j ∈ S, term i j :=
        (Finset.sum_fiberwise S tag (fun i => ∑ j ∈ S, term i j)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hjout
        apply zeroTerm i hi'.1 j hj
        intro h
        exact hjout (Finset.mem_filter.mpr ⟨hj, h.symm.trans hi'.2⟩)
  refine ⟨split, ?_⟩
  rw [split]
  simp only [formalTrigMean, Prod.fst_sum, Finsupp.finsetSum_apply]

/-- Sites on the same material row add their vector coefficients before
forming the Gram. Both site indices range independently in every ordered pair. -/
private theorem gram_polynomial_group_sites
    {I Row W : Type*} {Site : I → Type*} [AddCommGroup Row]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : Finset I) (sites : ∀ i, Finset (Site i)) (k : I → Row)
    (A B C D' : ∀ i, Site i → W) :
    let refined := trigGramCoefficients (S.sigma sites) (fun p => k p.1)
      (fun p => A p.1 p.2) (fun p => B p.1 p.2) (fun p => C p.1 p.2) (fun p => D' p.1 p.2)
    let grouped := trigGramCoefficients S k
      (fun i => ∑ s ∈ sites i, A i s) (fun i => ∑ s ∈ sites i, B i s)
      (fun i => ∑ s ∈ sites i, C i s) (fun i => ∑ s ∈ sites i, D' i s)
    refined = grouped ∧ formalTrigMean refined = formalTrigMean grouped := by
  classical
  intro refined grouped
  let term (i j : I) (a b c d : W) : (Row →₀ ℝ) × (Row →₀ ℝ) :=
    (Finsupp.single (k i - k j) ((inner ℝ a c + inner ℝ b d) / 2) +
       Finsupp.single (k i + k j) ((inner ℝ a c - inner ℝ b d) / 2),
     Finsupp.single (k i - k j) ((inner ℝ b c - inner ℝ a d) / 2) +
       Finsupp.single (k i + k j) ((inner ℝ b c + inner ℝ a d) / 2))
  have pairSites (i j : I) :
      (∑ s ∈ sites i, ∑ t ∈ sites j, term i j (A i s) (B i s) (C j t) (D' j t)) =
      term i j (∑ s ∈ sites i, A i s) (∑ s ∈ sites i, B i s)
        (∑ t ∈ sites j, C j t) (∑ t ∈ sites j, D' j t) := by
    apply Prod.ext <;> apply Finsupp.ext <;> intro r <;>
      simp only [term, Prod.fst_sum, Prod.snd_sum, Finsupp.finsetSum_apply,
        Finsupp.add_apply, Finsupp.single_apply, sum_inner] <;>
      simp only [inner_sum] <;>
      by_cases hm : k i - k j = r <;> by_cases hp : k i + k j = r <;>
      simp [hm, hp, div_eq_mul_inv, add_mul, sub_mul,
        Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have same : refined = grouped := by
    change (∑ p ∈ S.sigma sites, ∑ q ∈ S.sigma sites,
      term p.1 q.1 (A p.1 p.2) (B p.1 p.2) (C q.1 q.2) (D' q.1 q.2)) =
      ∑ i ∈ S, ∑ j ∈ S, term i j (∑ s ∈ sites i, A i s) (∑ s ∈ sites i, B i s)
        (∑ t ∈ sites j, C j t) (∑ t ∈ sites j, D' j t)
    simp only [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm (s := sites i) (t := S)]
    exact Finset.sum_congr rfl (fun j _ => pairSites i j)
  exact ⟨same, congrArg formalTrigMean same⟩

namespace InstalledPacket

variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg]
variable {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

abbrev MasterEntry (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) :=
  Σ i : ↥data.axes, ↥(data.sites i.1) × ↥data.modes × Fin 3

abbrev Label (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) :=
  ↥data.residual ⊕ MasterEntry data

private def weakProjection (Q : (x : D) → W x →ₗᵢ[ℝ] V) (x : D) : V →L[ℝ] V :=
  (Q x).toContinuousLinearMap.comp (Q x).toContinuousLinearMap.adjoint

private theorem weakProjection_apply (Q : (x : D) → W x →ₗᵢ[ℝ] V)
    (x : D) (u : W x) : weakProjection Q x (Q x u) = Q x u := by
  have h := congrArg (fun L : W x →L[ℝ] W x => L u) (Q x).adjoint_comp_self
  change (Q x).toContinuousLinearMap.adjoint (Q x u) = u at h
  change Q x ((Q x).toContinuousLinearMap.adjoint (Q x u)) = Q x u
  exact congrArg (Q x) h

private def axisProjection (U : V) : V →L[ℝ] V := (innerSL ℝ U).smulRight U

private theorem axisProjection_apply (U : V) (hU : ‖U‖ = 1) :
    axisProjection U U = U := by
  change inner ℝ U U • U = U
  rw [real_inner_self_eq_norm_sq, hU]
  norm_num

/-- Each master site is retained as a separate physical primitive. The
common residual inclusion is used before every weak coefficient is read. -/
def packet (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) :
    MainPacket Reg (Label data) n N N where
  slow x := T.physicalReading 1 x
  row
    | .inl j => T.residualRow j
    | .inr m => T.masterRow (m.2.2.1, m.2.2.2)
  mask
    | .inl j => data.residualMask j
    | .inr m => data.cutoff m.2.1
  transport
    | .inl _ => weakProjection Q
    | .inr m => fun x => axisProjection (axis m.1 x)
  accel
    | .inl j => fun x =>
        ((fun h => Q x (T.cosAccel j x h)), (fun h => Q x (T.sinAccel j x h)))
    | .inr m => fun x =>
        ((fun h => if h = 0 then
            -(data.masterAmplitude * data.code m.1 m.2.2.1) • axis m.1 x else 0),
          fun _ => 0)

private theorem phase_residual (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (j : ↥data.residual) :
    (packet T data Q axis).phase (.inl j) = T.read (T.residualRow j) := by
  funext x
  change T.read (T.residualRow j.1) x / (1:ℝ) = T.read (T.residualRow j.1) x
  exact div_one _

private theorem phase_master (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (m : MasterEntry data) :
    (packet T data Q axis).phase (.inr m) = T.read (T.masterRow (m.2.2.1, m.2.2.2)) := by
  funext x
  change T.read (T.masterRow (m.2.2.1.1,m.2.2.2)) x / (1:ℝ) = _
  exact div_one _

private theorem primitive_map {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (L : X →L[ℝ] Y)
    (C B : Fin 2 → X) (t : ℝ) :
    harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (fun h => L (C h)) (fun h => L (B h)) t =
      L (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder C B t) := by
  simp only [harmonicPrimitive, trigWave, map_sum, map_add, map_smul]

private theorem primitiveVelocity_map {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (L : X →L[ℝ] Y)
    (C B : Fin 2 → X) (t : ℝ) :
    harmonicPrimitiveVelocity Finset.univ TerminalFourierData.harmonicOrder
      (fun h => L (C h)) (fun h => L (B h)) t =
      L (harmonicPrimitiveVelocity Finset.univ TerminalFourierData.harmonicOrder C B t) := by
  simp only [harmonicPrimitiveVelocity, trigWave, map_sum, map_add, map_smul]

private theorem master_primitive (a : ℝ) (U : V) (t : ℝ) :
    harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (fun h : Fin 2 => if h = 0 then -a • U else 0) (fun _ => 0) t =
      Real.cos t • (a • U) := by
  norm_num [harmonicPrimitive, trigWave, Fin.sum_univ_two,
    TerminalFourierData.harmonicOrder, smul_smul]

private theorem master_velocity (a : ℝ) (U : V) (t : ℝ) :
    harmonicPrimitiveVelocity Finset.univ TerminalFourierData.harmonicOrder
      (fun h : Fin 2 => if h = 0 then -a • U else 0) (fun _ => 0) t =
      (-Real.sin t) • (a • U) := by
  norm_num [harmonicPrimitiveVelocity, trigWave, Fin.sum_univ_two,
    TerminalFourierData.harmonicOrder, smul_smul]

/-- The assembled main position consists of the actual weak four-mode
primitives and the actual one-mode master cosines, retaining every site. -/
theorem position_eq (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V)
    (c : D) (s : Scale) (y : D)
    (haxis : ∀ i ∈ data.axes, ‖axis i (materialPoint c s y)‖ = 1) :
    let x := materialPoint c s y
    (packet T data Q axis).position c s y =
      (∑ j : ↥data.residual, data.residualMask j x • Q x
        (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
          (T.cosAccel j x) (T.sinAccel j x) (T.read (T.residualRow j) x / s))) +
      ∑ m : MasterEntry data, data.cutoff m.2.1 x •
        (Real.cos (T.read (T.masterRow (m.2.2.1, m.2.2.2)) x / s) •
          ((data.masterAmplitude * data.code m.1 m.2.2.1) • axis m.1 x)) := by
  intro x
  have nativeAt (f : D → ℝ) : nativePhase f c s y = f x / (s : ℝ) := by
    change (s : ℝ)⁻¹ * f x = f x / (s : ℝ)
    rw [div_eq_mul_inv, mul_comm]
  rw [MainPacket.position, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [phase_residual, nativeAt]
    change data.residualMask j x • weakProjection Q x
      (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        (fun h => Q x (T.cosAccel j x h)) (fun h => Q x (T.sinAccel j x h))
        (T.read (T.residualRow j) x / s)) = _
    have mapped := primitive_map (Q x).toContinuousLinearMap
      (T.cosAccel j x) (T.sinAccel j x) (T.read (T.residualRow j) x / s)
    exact congrArg (fun z : V => data.residualMask j x • z)
      ((congrArg (fun z : V => weakProjection Q x z) mapped).trans (weakProjection_apply Q x _))
  · apply Finset.sum_congr rfl
    intro m _
    rw [phase_master, nativeAt]
    change data.cutoff m.2.1 x • axisProjection (axis m.1 x)
      (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        (fun h : Fin 2 => if h = 0 then
          -(data.masterAmplitude * data.code m.1 m.2.2.1) • axis m.1 x else 0)
        (fun _ => 0) (T.read (T.masterRow (m.2.2.1, m.2.2.2)) x / s)) = _
    rw [master_primitive, map_smul, map_smul, axisProjection_apply _ (haxis _ m.1.property)]

/-- The entire image of each transport lies in its true weak or master
subspace, so R9's orthogonality input follows on the same active supports. -/
private theorem transport_orthogonal (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V)
    (x : D) (donor : V) (i : Label data)
    (hactive : match i with
      | .inl _ => ∀ u : W x, inner ℝ (Q x u) donor = 0
      | .inr m => inner ℝ (axis m.1 x) donor = 0)
    (z : V) :
    inner ℝ ((packet T data Q axis).transport i x z) donor = 0 := by
  cases i with
  | inl j => exact hactive ((Q x).toContinuousLinearMap.adjoint z)
  | inr m =>
    change inner ℝ (inner ℝ (axis m.1 x) z • axis m.1 x) donor = 0
    rw [real_inner_smul_left, hactive, mul_zero]

end InstalledPacket

/- Insert in namespace TerminalMetricBudget.InstalledPacket, after axisProjection.
   Its value at a basis vector e k is definitionally (inner ℝ U (e k)) • U. -/

private theorem receiver_axis_slots (U slot : V) (ρ : ℝ) :
    let e := EuclideanSpace.basisFun (Fin N) ℝ
    (∑ k : Fin N, inner ℝ (e k) slot * (inner ℝ U (e k) * ρ)) =
      ρ * inner ℝ U slot := by
  intro e
  calc
    _ = ∑ k : Fin N, ρ * (inner ℝ U (e k) * inner ℝ (e k) slot) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ρ * inner ℝ U slot := by
      rw [← Finset.mul_sum, e.sum_inner_mul_inner U slot]

private theorem receiver_master_slots (U : V) (hU : ‖U‖ = 1) (a ρ : ℝ) :
    let e := EuclideanSpace.basisFun (Fin N) ℝ
    (∑ k : Fin N, inner ℝ (e k) ((-a) • U) * (inner ℝ U (e k) * ρ)) =
      (-a) * ρ := by
  calc
    _ = ρ * inner ℝ U ((-a) • U) := receiver_axis_slots U ((-a) • U) ρ
    _ = (-a) * ρ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hU]
      ring


namespace InstalledPacket
variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg] {W : EuclideanSpace ℝ (Fin n) → Type*}
variable [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- On a held master axis the old normalized shape row is linear in the
coordinate of the axis. Weak residual normals have zero leading shape. -/
def receivingScale (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (axis : Ax → D → V) (ρ : Ax → D → ℝ) : Label data × Fin N → D → ℝ
  | (.inl _, _), _ => 0
  | (.inr m, k), x => inner ℝ (axis m.1 x) (EuclideanSpace.basisFun (Fin N) ℝ k) * ρ m.1 x

def receivingFirst (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (v : Ax → D → Cov) : Label data → D → Cov
  | .inl _, _ => 0
  | .inr m, x => v m.1 x

/-- Each physical site has one receiving coefficient before choosing copies.
The nonzero slot is the first cosine mode of the same master primitive. -/
private theorem physical_receiver_charge (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (ρ : Ax → D → ℝ)
    (m : MasterEntry data) (h : Fin 2) (sine : Bool) (x : D) (hu : ‖axis m.1 x‖ = 1) :
    (packet T data Q axis).receiverCoeff (receivingScale data axis ρ) ((.inr m,h),sine) x =
      if h = 0 ∧ sine = false then
        -2*data.masterAmplitude*data.code m.1 m.2.2.1*data.cutoff m.2.1 x*ρ m.1 x else 0 := by
  classical
  cases sine
  · by_cases hz : h = 0
    · subst h
      let a := data.masterAmplitude*data.code m.1 m.2.2.1
      have parseval := receiver_master_slots (axis m.1 x) hu a (ρ m.1 x)
      calc
        _ = (2*data.cutoff m.2.1 x) * ∑ k : Fin N,
          inner ℝ (EuclideanSpace.basisFun (Fin N) ℝ k) ((-a) • axis m.1 x) *
            (inner ℝ (axis m.1 x) (EuclideanSpace.basisFun (Fin N) ℝ k)*ρ m.1 x) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              norm_num [MainPacket.receiverPart, packet, receivingScale, MainPacket.basisVec,
                TerminalFourierData.harmonicOrder, a] <;> ring
        _ = _ := by rw [parseval]; simp [a] <;> ring
    · simp [MainPacket.receiverCoeff, MainPacket.receiverPart, packet, hz]
  · simp [MainPacket.receiverCoeff, MainPacket.receiverPart, packet]

private theorem weak_receiver_charge (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (ρ : Ax → D → ℝ)
    (j : ↥data.residual) (h : Fin 2) (sine : Bool) (x : D) :
    (packet T data Q axis).receiverCoeff (receivingScale data axis ρ) ((.inl j,h),sine) x = 0 := by
  simp [MainPacket.receiverCoeff, MainPacket.receiverPart, receivingScale]
end InstalledPacket

namespace InstalledPacket

variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg]
variable {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private def atomC (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x z : D)
    (a : MainPacket.Atom (Label data)) : V :=
  (A * data.terminalRatio) • ((packet T data Q axis).atomFirst a x z •
    (packet T data Q axis).atomCos a x)

private def atomS (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x z : D)
    (a : MainPacket.Atom (Label data)) : V :=
  (A * data.terminalRatio) • ((packet T data Q axis).atomFirst a x z •
    (packet T data Q axis).atomSin a x)

end InstalledPacket

namespace InstalledPacket

variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg]
variable {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private def blockOf (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) :
    Label data → Unit ⊕ ↥data.axes
  | .inl _ => .inl ()
  | .inr m => .inr m.1

open Classical in
private def blockAtoms (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (g : Unit ⊕ ↥data.axes) : Finset (MainPacket.Atom (Label data)) :=
  Finset.univ.filter (fun a => blockOf data a.1 = g)

private def blockGram (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x v w : D)
    (g : Unit ⊕ ↥data.axes) :=
  trigGramCoefficients (blockAtoms data g) (packet T data Q axis).atomRow
    (atomC T data Q axis A x v) (atomS T data Q axis A x v)
    (atomC T data Q axis A x w) (atomS T data Q axis A x w)

private theorem scaled_formal_mean {Idx Row Y : Type*} [AddCommGroup Row]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Finset Idx) (k : Idx → Row) (a b c d : Idx → Y) (μ : ℝ) :
    μ^2 * formalTrigMean (trigGramCoefficients S k a b c d) =
      formalTrigMean (trigGramCoefficients S k (fun i => μ • a i) (fun i => μ • b i)
        (fun i => μ • c i) (fun i => μ • d i)) := by
  classical
  simp only [formalTrigMean_gram, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

private theorem crossing_transports (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (x : D)
    (haxes : Orthonormal ℝ (fun i : ↥data.axes => axis i x))
    (hweak : ∀ i : ↥data.axes, ∀ u : W x, inner ℝ (Q x u) (axis i x) = 0)
    (i j : Label data) (hij : blockOf data i ≠ blockOf data j) (z w : V) :
    inner ℝ ((packet T data Q axis).transport i x z)
      ((packet T data Q axis).transport j x w) = 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (hij rfl).elim
    | inr j =>
      change inner ℝ (Q x ((Q x).toContinuousLinearMap.adjoint z))
        (inner ℝ (axis j.1 x) w • axis j.1 x) = 0
      rw [real_inner_smul_right, hweak, mul_zero]
  | inr i =>
    cases j with
    | inl j =>
      change inner ℝ (inner ℝ (axis i.1 x) z • axis i.1 x)
          (Q x ((Q x).toContinuousLinearMap.adjoint w)) = 0
      have hz : inner ℝ (axis i.1 x) (Q x ((Q x).toContinuousLinearMap.adjoint w)) = 0 :=
        (real_inner_comm _ _).trans (hweak i.1 _)
      rw [real_inner_smul_left, hz, mul_zero]
    | inr j =>
      have hne : i.1 ≠ j.1 := fun h => hij (congrArg Sum.inr h)
      change inner ℝ (inner ℝ (axis i.1 x) z • axis i.1 x)
          (inner ℝ (axis j.1 x) w • axis j.1 x) = 0
      rw [real_inner_smul_left, real_inner_smul_right, haxes.inner_eq_zero hne, mul_zero, mul_zero]

private theorem packet_mean_blocks (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x v w : D)
    (haxes : Orthonormal ℝ (fun i : ↥data.axes => axis i x))
    (hweak : ∀ i : ↥data.axes, ∀ u : W x, inner ℝ (Q x u) (axis i x) = 0) :
    (A*data.terminalRatio)^2 * (packet T data Q axis).mean x v w =
      ∑ g : Unit ⊕ ↥data.axes, formalTrigMean (blockGram T data Q axis A x v w g) := by
  classical
  let p := packet T data Q axis
  rw [MainPacket.mean_eq_formalTrigMean, scaled_formal_mean]
  apply (gram_polynomial_by_orthogonal_blocks (Finset.univ : Finset (MainPacket.Atom (Label data)))
    (fun a => blockOf data a.1) p.atomRow (atomC T data Q axis A x v) (atomS T data Q axis A x v)
    (atomC T data Q axis A x w) (atomS T data Q axis A x w) ?_).2
  intro i _ j _ hne
  have h := crossing_transports T data Q axis x haxes hweak i.1 j.1 hne
  simp only [atomC, atomS, MainPacket.atomCos, MainPacket.atomSin, real_inner_smul_left,
    real_inner_smul_right, h, mul_zero, and_self]

private def weakEmbed (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) :
    (↥data.residual × Fin 2) ↪ MainPacket.Atom (Label data) where
  toFun a := (.inl a.1, a.2)
  inj' := by rintro ⟨i,h⟩ ⟨j,t⟩ hEq; cases hEq; rfl

private theorem weak_block_index (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) :
    blockAtoms data (.inl ()) = Finset.univ.map (weakEmbed data) := by
  classical
  ext a
  constructor
  · intro ha
    rcases a with ⟨i,h⟩
    have htag := (Finset.mem_filter.mp ha).2
    cases i with
    | inl i => exact Finset.mem_map.mpr ⟨(i,h), Finset.mem_univ _, rfl⟩
    | inr m => exact False.elim (by cases htag)
  · intro ha
    rcases Finset.mem_map.mp ha with ⟨⟨i,h⟩,_,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

private abbrev physicalSlot (x z : D) : TangentSpace 𝓘(ℝ,D) x :=
  (NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm z

private theorem sum_subtype_product {R Y : Type*} [AddCommMonoid Y]
    (s : Finset R) (m : ℕ) (f : R × Fin m → Y) :
    (∑ a : ↥s × Fin m, f (a.1.1,a.2)) = ∑ a ∈ s ×ˢ (Finset.univ : Finset (Fin m)), f a := by
  classical
  rw [Fintype.sum_prod_type,Finset.sum_product]
  exact Finset.sum_coe_sort s (fun i : R => ∑ j : Fin m, f (i,j))

private theorem residual_slots (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x z : D)
    (j : ↥data.residual) (h : Fin 2) :
    atomC T data Q axis A x z (.inl j,h) = Q x (T.residualCos (n:=n) data A x (physicalSlot x z) (j.1,h)) ∧
    atomS T data Q axis A x z (.inl j,h) = Q x (T.residualSin (n:=n) data A x (physicalSlot x z) (j.1,h)) := by
  have first : (packet T data Q axis).atomFirst (.inl j,h) x =
      fderiv ℝ (T.read (T.residualRow j)) x := by
    change fderiv ℝ ((packet T data Q axis).phase (.inl j)) x = _
    rw [phase_residual]
  let k : ℝ := (TerminalFourierData.harmonicOrder h : ℝ)⁻¹
  let ξ : ℝ := fderiv ℝ (T.read (T.residualRow j.1)) x z
  have coeff : T.residualFactor (n:=n) data A j.1 x (physicalSlot x z) =
      A*data.terminalRatio*data.residualMask j.1 x*ξ := by
    unfold TerminalFourierData.residualFactor
    rw [mvfderiv_eq_fderiv]
    change _ * fderiv ℝ (T.read (T.residualRow j.1)) x
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm z)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have move (p : ℝ) (v : W x) :
      (A*data.terminalRatio) • (ξ • (data.residualMask j.1 x •
        weakProjection Q x (p • Q x v))) =
      Q x ((T.residualFactor (n:=n) data A j.1 x (physicalSlot x z)) • (p • v)) := by
    simp only [map_smul, weakProjection_apply, coeff, smul_smul]
    congr 1
    ring
  constructor
  · dsimp only [atomC]
    rw [first]
    exact move (-k) (T.sinAccel j.1 x h)
  · dsimp only [atomS]
    rw [first]
    exact move k (T.cosAccel j.1 x h)

private theorem weak_mean (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x v w : D) :
    formalTrigMean (blockGram T data Q axis A x v w (.inl ())) =
      formalTrigMean (T.residualGram (n:=n) data A x (physicalSlot x v) (physicalSlot x w)) := by
  apply congrArg formalTrigMean
  rw [← T.residualGram_isometric_transport (n:=n) data A x (physicalSlot x v) (physicalSlot x w) (Q x)]
  unfold blockGram
  rw [weak_block_index]
  have hc (z : D) (j : ↥data.residual) (h : Fin 2) := (residual_slots T data Q axis A x z j h).1
  have hs (z : D) (j : ↥data.residual) (h : Fin 2) := (residual_slots T data Q axis A x z j h).2
  have hr (j : ↥data.residual) (h : Fin 2) :
      (packet T data Q axis).atomRow (.inl j,h) = T.harmonicRow (j,h) := rfl
  simp only [trigGramCoefficients, Finset.sum_map]
  rw [← sum_subtype_product data.residual 2]
  apply Finset.sum_congr rfl
  rintro ⟨i,h⟩ _
  rw [← sum_subtype_product data.residual 2]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ _
  have emb (j : ↥data.residual) (h : Fin 2) :
      weakEmbed data (j,h) = (Sum.inl j,h) := rfl
  simp only [emb, hc, hs, hr]

end InstalledPacket

namespace InstalledPacket

variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg]
variable {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Sites on one actual master axis are summed before the Gram is formed. -/
private theorem master_sites_sine (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V)
    (A : ℝ) (x z : D) (i : ↥data.axes) (l : ↥data.modes × Fin 3)
    (hU : ‖axis i x‖ = 1) :
    (∑ σ : ↥(data.sites i.1), atomS T data Q axis A x z
      (Sum.inr ⟨i, σ, l.1, l.2⟩, (0 : Fin 2))) =
      (T.masterSine (n:=n) data A i.1 x (physicalSlot x z) (l.1.1, l.2) : ℝ) • axis i x := by
  classical
  let β := fderiv ℝ (T.read (T.masterRow (l.1, l.2))) x z
  have reading : mvfderiv 𝓘(ℝ, D) ((T.install data).masterPhase l.1 l.2) x (physicalSlot x z) = β := by
    rw [T.masterPhase_eq_integerRead, mvfderiv_eq_fderiv]
    change fderiv ℝ _ x ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x)
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm z)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have each (σ : ↥(data.sites i.1)) :
      atomS T data Q axis A x z (Sum.inr ⟨i, σ, l.1, l.2⟩, (0 : Fin 2)) =
        data.cutoff σ x •
          (-((A*data.terminalRatio*data.masterAmplitude) * data.code i l.1 * β) • axis i x) := by
    dsimp only [atomS, MainPacket.atomFirst, MainPacket.atomSin]
    rw [phase_master]
    change (A*data.terminalRatio) • (β • (data.cutoff σ x •
      axisProjection (axis i x)
        (((TerminalFourierData.harmonicOrder (0 : Fin 2) : ℝ)⁻¹) •
          (-(data.masterAmplitude * data.code i l.1) • axis i x)))) = _
    norm_num only [TerminalFourierData.harmonicOrder, Fin.val_zero, Int.cast_zero,
      Int.cast_one, zero_add, inv_one, one_smul]
    rw [map_smul, axisProjection_apply _ hU]
    simp only [smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun σ _ => each σ)]
  simp only [smul_smul]
  have sites := Finset.sum_coe_sort (data.sites i.1) (fun σ : Site => data.cutoff σ x)
  rw [← Finset.sum_smul, ← Finset.sum_mul, sites]
  rw [TerminalFourierData.masterSine, reading]
  change ((∑ σ ∈ data.sites i.1, data.cutoff σ x) *
      -((A*data.terminalRatio*data.masterAmplitude)*data.code i l.1*β)) • axis i x =
    (-((A*data.terminalRatio*data.masterAmplitude)*
      (∑ σ ∈ data.sites i.1, data.cutoff σ x)*data.code i l.1*β)) • axis i x
  congr 1
  ring

/-- A unit master axis identifies its entire two-slot vector Gram with the
original scalar master Gram, including coincident and opposite rows. -/
private theorem master_axis_gram_mean (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (A : ℝ) (x v w : D) (i : ↥data.axes) (axis : V) (hU : ‖axis‖ = 1) :
    formalTrigMean (trigGramCoefficients
      (Finset.univ : Finset (↥data.modes × Fin 3))
      (fun l => T.masterRow (l.1, l.2))
      (fun _ => (0 : V)) (fun l => (T.masterSine (n:=n) data A i.1 x (physicalSlot x v) (l.1.1, l.2) : ℝ) • axis)
      (fun _ => (0 : V)) (fun l => (T.masterSine (n:=n) data A i.1 x (physicalSlot x w) (l.1.1, l.2) : ℝ) • axis)) =
      formalTrigMean (T.masterGram (n:=n) data A i.1 x (physicalSlot x v) (physicalSlot x w)) := by
  classical
  simp only [TerminalFourierData.masterGram, formalTrigMean_gram]
  rw [← sum_subtype_product data.modes 3]
  apply Finset.sum_congr rfl
  rintro ⟨l,h⟩ _
  rw [← sum_subtype_product data.modes 3]
  apply Finset.sum_congr rfl
  rintro ⟨l',h'⟩ _
  simp only [inner_zero_left, inner_zero_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hU, one_pow, mul_one, Real.inner_apply,
    zero_add, zero_sub, mul_zero, mul_comm, one_mul]

end InstalledPacket

namespace InstalledPacket

variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg]
variable {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem gram_prune_zero_rows {Idx Row Y : Type*} [AddCommGroup Row]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S U : Finset Idx) (hUS : U ⊆ S) (k : Idx → Row) (a b c d : Idx → Y)
    (hzero : ∀ i ∈ S, i ∉ U → a i = 0 ∧ b i = 0 ∧ c i = 0 ∧ d i = 0) :
    trigGramCoefficients S k a b c d = trigGramCoefficients U k a b c d := by
  classical
  symm
  unfold trigGramCoefficients
  apply Finset.sum_subset_zero_on_sdiff hUS
  · intro i hi
    obtain ⟨hiS, hiU⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ha, hb, _, _⟩ := hzero i hiS hiU
    apply Finset.sum_eq_zero
    intro j _
    simp [ha, hb]
  · intro i _
    apply Finset.sum_subset hUS
    intro j hj hout
    obtain ⟨_, _, hc, hd⟩ := hzero j hj hout
    simp [hc, hd]

private abbrev ModeIndex (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) :=
  ↥data.modes × Fin 3

private def axisEmbed (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) (i : ↥data.axes) :
    (Σ _ : ModeIndex data, ↥(data.sites i.1)) ↪ MainPacket.Atom (Label data) where
  toFun q := (.inr ⟨i, q.2, q.1.1, q.1.2⟩, 0)
  inj' := by rintro ⟨⟨l,t⟩,s⟩ ⟨⟨l',t'⟩,s'⟩ he; cases he; rfl

private theorem axis_block_index (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (i : ↥data.axes) :
    ((blockAtoms data (.inr i)).filter (fun a => a.2 = 0)) =
      ((Finset.univ : Finset (ModeIndex data)).sigma
        (fun _ => (Finset.univ : Finset ↥(data.sites i.1)))).map (axisEmbed data i) := by
  classical
  ext a
  constructor
  · intro ha
    rcases a with ⟨j,t⟩
    obtain ⟨hblock, hzero⟩ := Finset.mem_filter.mp ha
    have htag := (Finset.mem_filter.mp hblock).2
    change t = 0 at hzero
    subst t
    cases j with
    | inl r => exact False.elim (by cases htag)
    | inr m =>
      rcases m with ⟨j,s,l,b⟩
      have hji : j = i := Sum.inr.inj htag
      subst j
      exact Finset.mem_map.mpr ⟨⟨(l,b),s⟩, by simp, rfl⟩
  · intro ha
    rcases Finset.mem_map.mp ha with ⟨⟨⟨l,t⟩,s⟩,_,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private theorem master_cos_zero (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x z : D)
    (m : MasterEntry data) (t : Fin 2) :
    atomC T data Q axis A x z (.inr m,t) = 0 := by
  simp only [atomC, MainPacket.atomCos, packet, smul_zero, map_zero]

private theorem master_sin_high_zero (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x z : D)
    (m : MasterEntry data) (t : Fin 2) (ht : t ≠ 0) :
    atomS T data Q axis A x z (.inr m,t) = 0 := by
  simp only [atomS, MainPacket.atomSin, packet, if_neg ht, smul_zero, map_zero]

private theorem axis_mean (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x v w : D)
    (i : ↥data.axes) (hi : ‖axis i x‖ = 1) :
    formalTrigMean (blockGram T data Q axis A x v w (.inr i)) =
      formalTrigMean (T.masterGram (n:=n) data A i.1 x v w) := by
  classical
  let s := blockAtoms data (.inr i)
  let s₀ := s.filter (fun a => a.2 = 0)
  let modes : Finset (ModeIndex data) := Finset.univ
  let sites := fun _ : ModeIndex data => (Finset.univ : Finset ↥(data.sites i.1))
  let row (l : ModeIndex data) := T.masterRow (l.1.1,l.2)
  let c (z : D) (l : ModeIndex data) (t : ↥(data.sites i.1)) :=
    atomC T data Q axis A x z (axisEmbed data i ⟨l,t⟩)
  let b (z : D) (l : ModeIndex data) (t : ↥(data.sites i.1)) :=
    atomS T data Q axis A x z (axisEmbed data i ⟨l,t⟩)
  let p := packet T data Q axis
  have remove := gram_prune_zero_rows s s₀ (Finset.filter_subset _ _) p.atomRow
    (atomC T data Q axis A x v) (atomS T data Q axis A x v)
    (atomC T data Q axis A x w) (atomS T data Q axis A x w) (by
      rintro ⟨j,t⟩ hin hout
      have htag := (Finset.mem_filter.mp hin).2
      have ht : t ≠ 0 := fun h => hout (Finset.mem_filter.mpr ⟨hin,h⟩)
      cases j with
      | inl r => exact False.elim (by cases htag)
      | inr m => exact ⟨master_cos_zero T data Q axis A x v m t,
          master_sin_high_zero T data Q axis A x v m t ht,
          master_cos_zero T data Q axis A x w m t, master_sin_high_zero T data Q axis A x w m t ht⟩)
  have hindex : s₀ = (modes.sigma sites).map (axisEmbed data i) := axis_block_index data i
  have hr (q : Σ _ : ModeIndex data, ↥(data.sites i.1)) :
      p.atomRow (axisEmbed data i q) = row q.1 := by
    change TerminalFourierData.harmonicOrder (0 : Fin 2) • T.masterRow (q.1.1.1,q.1.2) = _
    norm_num [TerminalFourierData.harmonicOrder, row]
  calc
    _ = formalTrigMean (trigGramCoefficients (modes.sigma sites) (fun q => row q.1)
          (fun q => c v q.1 q.2) (fun q => b v q.1 q.2)
          (fun q => c w q.1 q.2) (fun q => b w q.1 q.2)) := by
      apply congrArg formalTrigMean
      change trigGramCoefficients s p.atomRow _ _ _ _ = _
      rw [remove, hindex]
      simp only [trigGramCoefficients, Finset.sum_map, hr, c, b]
    _ = formalTrigMean (trigGramCoefficients modes row
          (fun l => ∑ t ∈ sites l, c v l t) (fun l => ∑ t ∈ sites l, b v l t)
          (fun l => ∑ t ∈ sites l, c w l t) (fun l => ∑ t ∈ sites l, b w l t)) :=
      (gram_polynomial_group_sites modes sites row (c v) (b v) (c w) (b w)).2
    _ = _ := by
      have hc (z : D) (l : ModeIndex data) : (∑ t ∈ sites l, c z l t) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        exact master_cos_zero T data Q axis A x z ⟨i,t,l.1,l.2⟩ 0
      have hs (z : D) (l : ModeIndex data) : (∑ t ∈ sites l, b z l t) =
          (T.masterSine (n:=n) data A i.1 x z (l.1.1,l.2) : ℝ) • axis i x :=
        master_sites_sine T data Q axis A x z i l hi
      simp only [hc,hs]
      exact master_axis_gram_mean T data A x v w i (axis i x) hi

end InstalledPacket

namespace InstalledPacket

variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg]
variable {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The unseparated physical mean of the very table installed in the main packet.
The ordinary and pulse terms are retained at their original amplitudes. -/
private theorem meanValue_eq_packet (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (Q : (x : D) → W x →ₗᵢ[ℝ] V) (axis : Ax → D → V) (A : ℝ) (x v w : D)
    (haxes : Orthonormal ℝ (fun i : ↥data.axes => axis i x))
    (hweak : ∀ i : ↥data.axes, ∀ u : W x, inner ℝ (Q x u) (axis i x) = 0) :
    T.meanValue data A x v w =
      A^2 * ((∑ i ∈ data.ordinary, (data.ordinaryRatio i)^2 * (data.ordinaryWeight i x)^2 *
        (mvfderiv 𝓘(ℝ,E n) (data.ordinaryPhase i) x v *
          mvfderiv 𝓘(ℝ,E n) (data.ordinaryPhase i) x w)) +
        data.pulseRatio^2 * (data.pulseAmplitude x)^2 * data.pulseEnergy x *
        (mvfderiv 𝓘(ℝ,E n) data.pulsePhase x v * mvfderiv 𝓘(ℝ,E n) data.pulsePhase x w)) +
      (A*data.terminalRatio)^2 * (packet T data Q axis).mean x v w := by
  classical
  have h := packet_mean_blocks T data Q axis A x v w haxes hweak
  have axes :
      (∑ i : ↥data.axes, formalTrigMean (blockGram T data Q axis A x v w (.inr i))) =
      ∑ i ∈ data.axes, formalTrigMean (T.masterGram data A i x v w) := by
    calc
      _ = ∑ i : ↥data.axes, formalTrigMean (T.masterGram data A i x v w) :=
        Finset.sum_congr rfl (fun i _ => axis_mean T data Q axis A x v w i (haxes.norm_eq_one i))
      _ = _ := Finset.sum_coe_sort data.axes (fun i : Ax =>
        formalTrigMean (T.masterGram (n:=n) data A i x (physicalSlot x v) (physicalSlot x w)))
  rw [Fintype.sum_sum_type, axes] at h
  have weak :
      (∑ g : Unit, formalTrigMean (blockGram T data Q axis A x v w (.inl g))) =
      formalTrigMean (T.residualGram (n:=n) data A x (physicalSlot x v) (physicalSlot x w)) := by
    simpa only [Fintype.sum_unique] using weak_mean T data Q axis A x v w
  rw [weak] at h
  unfold TerminalFourierData.meanValue
  rw [h, add_assoc]
  rfl

end InstalledPacket

/-- Both slots of the terminal metric error use the inverse derivative of the same chart.
The constant removed by centering the new position disappears upon differentiation. -/
private theorem metric_residual_eq_stageError
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (F : ℕ → M → E (criticalDim n)) (H : ℕ → Phase1.CovariantTwoTensorField n M)
    (slope : ℕ → ℝ) (i : ℕ) (μ : ℝ) (hμ : 0 < μ) (hslope : slope i = μ)
    (hOld : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F i))
    (hNew : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F (i+1)))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (O : Set (E n)) (hO : IsOpen O)
    (hchart : Set.MapsTo (fun y : E n => c + (s : ℝ) • y) O e.target)
    (P Z : E n → E (criticalDim n)) (offset : E (criticalDim n))
    (Mean : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (hP : Set.EqOn (nativePosition (F i ∘ (e.symm : E n → M)) c s) P O)
    (hPZ : Set.EqOn (nativePosition (F (i+1) ∘ (e.symm : E n → M)) c s)
      (fun y => (P+Z) y - offset) O) :
    let point := fun y : E n => c + (s : ℝ) • y
    let De := fun y : E n =>
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) (point y)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (point y)).symm.toContinuousLinearMap
    (∀ y ∈ O, ∀ v w : E n,
      H i (e.symm (point y)) (De y v) (De y w) = μ^2 * Mean y v w) →
    ∀ v w : E n, Set.EqOn
      (fun y => (((μ^2)⁻¹ • (nativeChartGramForm (fderiv ℝ (P+Z) y) -
        nativeChartGramForm (fderiv ℝ P y))) - Mean y) v w)
      (fun y => ActualMetricHistory.stageError F H slope i
        (e.symm (point y)) (De y v) (De y w)) O := by
  intro point De hdebit v w y hy
  have oldD : fderiv ℝ (nativePosition (F i ∘ (e.symm : E n → M)) c s) y =
      fderiv ℝ P y :=
    (hP.eventuallyEq_of_mem (hO.mem_nhds hy)).fderiv_eq
  have newD : fderiv ℝ (nativePosition (F (i+1) ∘ (e.symm : E n → M)) c s) y =
      fderiv ℝ (P+Z) y := by
    calc
      _ = fderiv ℝ (fun z => (P+Z) z - offset) y :=
        (hPZ.eventuallyEq_of_mem (hO.mem_nhds hy)).fderiv_eq
      _ = _ := by rw [fderiv_sub_const]
  have oldGram : inner ℝ (fderiv ℝ P y v) (fderiv ℝ P y w) =
      inducedMetric (I := 𝓘(ℝ, E n)) (F i) (e.symm (point y)) (De y v) (De y w) := by
    simpa only [oldD] using native_inducedMetric_apply (F i) hOld e he c s y (hchart hy) v w
  have newGram : inner ℝ (fderiv ℝ (P+Z) y v) (fderiv ℝ (P+Z) y w) =
      inducedMetric (I := 𝓘(ℝ, E n)) (F (i+1)) (e.symm (point y)) (De y v) (De y w) := by
    simpa only [newD] using native_inducedMetric_apply (F (i+1)) hNew e he c s y (hchart hy) v w
  change (μ^2)⁻¹ * (inner ℝ (fderiv ℝ (P+Z) y v) (fderiv ℝ (P+Z) y w) -
      inner ℝ (fderiv ℝ P y v) (fderiv ℝ P y w)) - Mean y v w =
    ((slope i)^2)⁻¹ *
      (inducedMetric (I := 𝓘(ℝ, E n)) (F (i+1)) (e.symm (point y)) (De y v) (De y w) -
       inducedMetric (I := 𝓘(ℝ, E n)) (F i) (e.symm (point y)) (De y v) (De y w) -
       H i (e.symm (point y)) (De y v) (De y w))
  rw [newGram, oldGram, hslope, hdebit y hy v w]
  symm
  rw [mul_sub, ← mul_assoc (μ^2)⁻¹ (μ^2) (Mean y v w),
    inv_mul_cancel₀ (pow_ne_zero 2 hμ.ne'), one_mul]



namespace Window
variable {Reg G : Type*} [Fintype ι] [Fintype κ] [Fintype G]

/-- Read the actual history in the native chart; the ordinate removed by
recentering the new stage may be any fixed vector. -/
def ReadsDebit (w : Window Reg ι κ G n d (criticalDim n)) (debit : D → D → D → ℝ) : Prop :=
  ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (F : ℕ → M → E (criticalDim n)) (H : ℕ → Phase1.CovariantTwoTensorField n M)
    (slope : ℕ → ℝ) (i : ℕ), slope i = w.μ →
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F i) →
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F (i+1)) →
    ∀ (e : OpenPartialHomeomorph M (E n)), e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M →
    MapsTo w.point w.domain e.target →
    Set.EqOn (nativePosition (F i ∘ (e.symm : E n → M)) w.center w.scale) w.old w.domain →
    ∀ offset, Set.EqOn (nativePosition (F (i+1) ∘ (e.symm : E n → M)) w.center w.scale)
      (fun y => (w.old+w.Z) y - offset) w.domain →
    let De := fun y : E n =>
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) (w.point y)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (w.point y)).symm.toContinuousLinearMap
    (∀ y ∈ w.domain, ∀ v z, H i (e.symm (w.point y)) (De y v) (De y z) =
      debit (w.point y) v z) →
    ∀ v z, Set.EqOn (fun y => w.residual y v z)
      (fun y => ActualMetricHistory.stageError F H slope i (e.symm (w.point y)) (De y v) (De y z)) w.domain

abbrev ReadsStage.{uM} (w : Window Reg ι κ G n d (criticalDim n)) : Prop :=
  ReadsDebit.{_,_,_,_,uM} w (fun x v z => w.μ^2 * w.main.mean x v z)

private theorem read_history (w : Window Reg ι κ G n d (criticalDim n))
    (hO : IsOpen w.domain) (hμ : 0 < w.μ) : w.ReadsStage := by
  intro M _ _ _ F H slope i hs ho hn e he hm hold off hnew De hd v z
  exact metric_residual_eq_stageError F H slope i w.μ hμ hs ho hn e he w.center w.scale
    w.domain hO hm w.old w.Z off (w.main.mean ∘ w.point) hold hnew hd v z

end Window


/-- A class of earlier histories, priced after the held strength and before
the final radius. Maxima here are only taken over the finite installed table. -/
structure HistoryPrices where
  main : ℝ≥0
  tangent : ℝ≥0
  oldFirst : ℝ≥0
  columnPositive : ℝ≥0
  mainError : ℝ≥0
  donorError : ℝ≥0

namespace HistoryPrices
variable {Reg G : Type*} [Fintype ι] [Fintype κ] [Fintype G]

def Covers (h : HistoryPrices) (w : Window Reg ι κ G n d N) : Prop :=
  w.mainPrices.total ≤ h.main ∧ w.tangentPrices.total ≤ h.tangent ∧
  w.oldPrice ≤ h.oldFirst ∧ (∀ j, w.columnPrice j ≤ h.columnPositive) ∧
  (∑ i, w.coeffPrice i*w.mainError i) ≤ h.mainError ∧ ∀ j, w.donorError j ≤ h.donorError

def constant (h : HistoryPrices) (J d : ℕ) (Λ Hτ Hpos cap C : ℝ) : ℝ :=
  let H := (2:ℝ)^J
  let Am := (d:ℝ)*Λ * h.main
  let B₁ := cap*h.columnPositive
  let Dp := cap+B₁
  let Lt := Hpos*h.tangent
  1 + (H^3*(3*Am*Dp + 2*cap*B₁ + B₁^2) + Λ * (h.main:ℝ)^2 + Hτ*h.oldFirst*h.tangent) +
    H*(2*((2:ℝ)^(J+1)*(Am+Dp/2))*Lt + Lt^2) +
    H*(2*h.mainError + C⁻¹*cap*h.donorError)

private theorem dominates (h : HistoryPrices) (J : ℕ) (Λ Hτ Hpos cap : ℝ)
    (w : Window Reg ι κ G n d N) (B : κ → ℝ) (cover : h.Covers w)
    (hΛ : 0 ≤ Λ) (hτ : 0 ≤ Hτ) (hp : 0 ≤ Hpos) (hcap : 0 ≤ cap)
    (hB : ∀ j, 0 ≤ B j) (hb : ∑ j, B j ≤ cap) (hQ : ∀ j, 0 ≤ w.columnPrice j)
    (hM : 0 ≤ w.mainPrices.total) (hT : 0 ≤ w.tangentPrices.total)
    (hA : 0 ≤ w.oldPrice) (ht : 0 ≤ w.t) (hμ : 0 ≤ w.μ) (hC : 0 < w.C)
    (he : 0 ≤ w.eOld) :
    w.gramPrice J Λ Hτ Hpos B ≤ (2:ℝ)^(3*J)*cap^2/w.C ^ 2 +
      h.constant J d Λ Hτ Hpos cap w.C*(w.eOld+w.t+w.μ) := by
  classical
  obtain ⟨hm,hy,ha,hq,hem,hef⟩ := cover
  have b₀ : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB j
  have b₁ : 0 ≤ ∑ j, B j*w.columnPrice j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (hQ j)
  have bound (v : κ → ℝ) (k : ℝ≥0) (hvk : ∀ j, v j ≤ k) :
      (∑ j, B j*v j) ≤ cap*k := calc
    _ ≤ ∑ j, B j*(k:ℝ) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvk j) (hB j)
    _ = (∑ j, B j)*(k:ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ cap*(k:ℝ) := mul_le_mul_of_nonneg_right hb k.property
  have hB₁ := bound w.columnPrice h.columnPositive hq
  have hEf := bound w.donorError h.donorError hef
  let H := (2:ℝ)^J
  let A := (d:ℝ)*Λ * (h.main:ℝ)
  let Dp := cap+cap*h.columnPositive
  let L := Hpos*(h.tangent:ℝ)
  let τ := H^3*(3*A*Dp+2*cap*(cap*h.columnPositive)+(cap*h.columnPositive)^2) +
    Λ * (h.main:ℝ)^2+Hτ*(h.oldFirst:ℝ)*h.tangent
  let υ := H*(2*((2:ℝ)^(J+1)*(A+Dp/2))*L+L^2)
  let ε := H*(2*(h.mainError:ℝ)+w.C⁻¹*cap*h.donorError)
  have ht' : 0 ≤ τ := by dsimp [τ,H,A,Dp]; positivity
  have hυ : 0 ≤ υ := by dsimp [υ,H,A,Dp,L]; positivity
  have hε : 0 ≤ ε := by dsimp [ε,H]; positivity
  have hH : H^3 = (2:ℝ)^(3*J) := by dsimp [H]; rw [← pow_mul, Nat.mul_comm]
  have gross : w.gramPrice J Λ Hτ Hpos B ≤
      H^3*cap^2/w.C ^ 2 + w.t*τ + w.μ*υ + w.eOld*ε := by
    dsimp only [Window.gramPrice]
    let b := ∑ j, B j
    let b' := ∑ j, B j*w.columnPrice j
    let a := (d:ℝ)*Λ * w.mainPrices.total
    let l := Hpos*w.tangentPrices.total
    have hbase : H^3*b^2/w.C ^ 2 ≤ H^3*cap^2/w.C ^ 2 := by dsimp [b,H]; gcongr
    have hta : H^3*(3*a*(b+b')+2*b*b'+b'^2)+Λ * w.mainPrices.total^2+
        Hτ*w.oldPrice*w.tangentPrices.total ≤ τ := by
      dsimp [τ,H,A,Dp,b,b',a]; gcongr
    have hmu : H*(2*((2:ℝ)^(J+1)*(a+(b+b')/2))*l+l^2) ≤ υ := by
      dsimp [υ,H,A,Dp,L,b,b',a,l]; gcongr
    have herr : H*(2*(∑ i,w.coeffPrice i*w.mainError i)+w.C⁻¹*(∑ j,B j*w.donorError j)) ≤ ε := by
      dsimp [ε,H]; rw [mul_assoc w.C⁻¹ cap]; gcongr
    have hsum := add_le_add (add_le_add (add_le_add hbase (mul_le_mul_of_nonneg_left hta ht))
      (mul_le_mul_of_nonneg_left hmu hμ)) (mul_le_mul_of_nonneg_left herr he)
    dsimp only [b,b',a,l,H] at hsum
    convert hsum using 1 <;> ring
  refine gross.trans ?_
  rw [hH]
  change _ ≤ _ + (1+τ+υ+ε)*(w.eOld+w.t+w.μ)
  nlinarith [mul_nonneg he ht', mul_nonneg he hυ, mul_nonneg ht hυ, mul_nonneg ht hε,
    mul_nonneg hμ ht', mul_nonneg hμ hε]
end HistoryPrices

private theorem budget_congr {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {J : ℕ} {O S : Set D} {f g : D → T} {A : ℝ} (hO : IsOpen O) (hSO : S ⊆ O)
    (hf : JetBudget J nativeScale O S f A) (heq : Set.EqOn g f O) :
    JetBudget J nativeScale O S g A := by
  refine ⟨hf.1.congr (fun x hx => heq hx), hf.2.1, ?_⟩
  intro j hj x hx
  rw [((heq.eventuallyEq_of_mem (hO.mem_nhds (hSO hx))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 j hj x hx

/-- The constant prices for one occurrence are chosen from the fixed phase
and value ceiling before the copies, shifts, old widths, strengths and final
radius are given. The sum of the routed prices counts each actual payer entry
once. The full estimated tensor is the actual divided stage error. -/
theorem exists_terminal_metric_budget
    {Reg G : Type*} [Fintype ι] [Fintype κ] [Fintype G]
    (J : ℕ) (φ : ι → D → ℝ) (ψ : MainPacket.Event ι d → D → ℝ) (initial : MainPacket.Event ι d → ℝ)
    (K Ω : Set D) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω)
    (hinitial : ∀ o, 0 ≤ initial o) :
    ∃ Λ ≥ (1:ℝ), ∃ Hτ > (0:ℝ), ∃ Hpos > (0:ℝ),
    ∃ price : MainPacket.Event ι d → ℝ, (∀ o, 0 < price o) ∧
    ∀ (w : Window Reg ι κ G n d (criticalDim n)), w.main.phase = φ → w.main.eventPhase = ψ →
      w.Valid J K Ω initial →
      let B := w.plan.donorPrice price
      let Ecost := w.gramPrice J Λ Hτ Hpos B
      JetBudget J nativeScale w.domain w.observations w.residual Ecost ∧
      JetBudget J nativeScale w.domain w.observations
        (fun y => nativeChartGramForm (fderiv ℝ (w.old+w.Z) y) - nativeChartGramForm (fderiv ℝ w.old y) -
          w.μ^2 • w.main.mean (w.point y)) (w.μ^2*Ecost) ∧
      (∑ j : κ, B j = ∑ e : w.plan.Entry, price e.1) ∧
      (∑ j : κ, B j ≤ ∑ o : MainPacket.Event ι d, ∑ _g : G, (5:ℝ)*price o) ∧
      (∀ history : HistoryPrices, history.Covers w →
        let cap := ∑ o : MainPacket.Event ι d, ∑ _g : G, (5:ℝ)*price o
        JetBudget J nativeScale w.domain w.observations w.residual
          ((2:ℝ)^(3*J)*cap^2/w.C ^ 2 +
            history.constant J d Λ Hτ Hpos cap w.C*(w.eOld+w.t+w.μ))) ∧ w.ReadsStage := by
  classical
  obtain ⟨Λ,hΛ,Hτ,hτ,Hpos,hpos,analytic⟩ := packet_analytic_budgets
    (Reg := Reg) (κ := κ) (d := d) (N := criticalDim n) J φ ψ K Ω hK hΩ hKΩ hφ hψ
  obtain ⟨price,hprice,occ⟩ := buy_occurrences J ψ initial K Ω hK hΩ hKΩ hψ hinitial
  refine ⟨Λ,hΛ,Hτ,hτ,Hpos,hpos,price,hprice,?_⟩
  intro w hmain hevent h B Ecost
  let a := w.main.amplitude w.receiverSize
  let r := w.mainPrices
  let l := w.tangentPrices
  let O := w.domain
  let S := w.observations
  let b := w.b
  let Nrm := w.normal
  let Y := w.tangent.position w.center w.scale
  let P := w.old
  let Z := w.Z
  let mixed := fun y (L : D →L[ℝ] E (criticalDim n)) =>
    orderedGram (fderiv ℝ P y) L + orderedGram L (fderiv ℝ P y)
  let g := fun (Y' : D → E (criticalDim n)) y => nativeChartGramForm (fderiv ℝ Y' y)
  have donor (j : κ) : JetBudget (J+1) nativeScale O S (b j) (B j) := by
    apply w.plan.budget_donor h.openDomain h.observed a (fun e => w.main.carrier e w.center w.scale)
      w.point price j
    intro e
    have hrow := occ e.1 (w.plan.slowCharge a e) (MainPacket.eventSine e.1)
      (w.amplitudePrice e) (w.amplitudeWidth e) w.center w.scale O S
      (h.positiveAmplitudePrice e) h.scale_le (h.amplitudeRatio e) h.openDomain h.observed
      h.material h.compactMaterial (h.regularAmplitude e) (h.boundedAmplitude e) (h.slowAmplitude e)
    simpa only [← hevent, MainPacket.carrier] using hrow
  have tphase : w.tangent.phase = ψ := hevent
  obtain ⟨quad,strain,hY⟩ := analytic w.main w.tangent hmain tphase r.mask r.transport r.accel
    l.mask l.transport l.accel w.center w.scale r.rMask r.rTransport r.rAccel
    l.rMask l.rTransport l.rAccel w.t O S P w.oldPrice w.μ w.C Finset.univ b w.donorColumn B w.columnPrice
    h.scale_le h.t_nonneg h.t_le h.μ_pos h.μ_le h.C_ge h.regularMain.widths h.regularTangent.widths
    h.openDomain h.observed h.material h.compactMaterial (h.regularOld.differentiableOn (by norm_num))
    h.oldJets h.regularMain.masks h.regularMain.transports h.regularMain.accelerations
    h.regularTangent.masks h.regularTangent.transports h.regularTangent.accelerations
    (fun j _ => donor j) (fun j _ => h.regularDonor j) (fun j _ => h.donorUnit j)
    (fun j _ => h.nonnegColumn j) (fun j _ => h.slowColumn j)
    (fun y hy i j _ => h.perpendicular y hy i j)
  let Arow (i : ι × Fin d) := w.main.coefficient i w.center w.scale
  let Urow (i : ι × Fin d) := w.main.column i ∘ w.point
  have mPos : packetPosition Finset.univ Arow Urow +
      (1/(2*w.C)) • packetPosition Finset.univ b w.donorColumn = Nrm := by
    have mainRows : packetPosition Finset.univ Arow Urow =
        w.main.position w.center w.scale := by
      simpa only [Arow, Urow, Window.point, Function.comp_def] using
        (w.main.position_rows w.center w.scale).symm
    rw [mainRows]
    simp only [Nrm, Window.normal, MainPacket.normalPosition, b, Window.b, one_div]
  have normal := old_normal_row_budget J O S h.openDomain h.observed Finset.univ Finset.univ P
    w.μ w.C w.eOld (lt_of_lt_of_le zero_lt_one h.C_ge) Arow Urow b w.donorColumn
    w.model w.rank w.donorStrength w.coeffPrice w.mainError B w.donorError h.regularOld
    (fun i _ => h.coefficients i) (fun j _ => ⟨(donor j).1.of_le (by exact_mod_cast Nat.le_succ J),
      (donor j).2.1, fun k hk => (donor j).2.2 k (hk.trans (Nat.le_succ J))⟩)
    (fun i _ => h.mainRows i) (fun j _ => h.donorRows j) (fun j _ => h.supportPlateau j)
    (by rw [mPos]; exact h.differentiableNormal) (by rw [mPos]; exact h.normality)
  rw [mPos] at normal
  have zsplit : Set.EqOn Z (w.μ • Nrm + w.μ^2 • Y) O := by
    intro y _
    dsimp only [Z, Nrm, Y, Window.Z, Window.normal, MainPacket.update,
      MainPacket.normalPosition, Window.tangent, Pi.add_apply, Pi.smul_apply]
    rw [smul_add, smul_smul, div_eq_mul_inv]
  have divided := divided_old_mixed_split h.openDomain P Z Nrm Y w.μ h.μ_pos.ne'
    zsplit h.differentiableNormal hY
  have full : JetBudget J nativeScale O S w.residual Ecost := by
    apply budget_congr h.openDomain h.observed
      (JetBudget.add h.openDomain h.observed (JetBudget.add h.openDomain h.observed quad strain) normal)
    intro y hy
    ext z v
    have hs := congrArg (fun T : Form => T z v) (divided hy)
    have hf := w.main.model_cancels w.plan w.receiverSize w.receiverFirst w.donorFirst P w.lift
      w.center w.scale y z v (fun o => h.split o y hy) (fun o k => h.measured o k y hy)
      (h.injectiveOld y hy) (h.actualLift y hy)
    have ht : (w.μ^2)⁻¹ * mixed y (fderiv ℝ (w.μ^2 • Y) y) z v =
        normalMixedTensor P Y y z v := by
      rw [fderiv_const_smul_field]
      change (w.μ^2)⁻¹ * (inner ℝ (fderiv ℝ P y z) (w.μ^2 • fderiv ℝ Y y v) +
        inner ℝ (w.μ^2 • fderiv ℝ Y y z) (fderiv ℝ P y v)) = _
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 h.μ_pos.ne'), one_mul]
      rfl
    change (w.μ^2)⁻¹ * normalMixedTensor P Z y z v =
      w.μ⁻¹ * normalMixedTensor P Nrm y z v + normalMixedTensor P Y y z v at hs
    let fastM := w.main.fast w.center w.scale y
    let fastT := w.tangent.fast w.center w.scale y
    let mainModel := ∑ i, Arow i y * (w.model i y z v)
    let donorModel := ∑ j, b j y * (w.rank j y z v)
    have hm : nativeChartGramForm fastM z v - w.main.mean (w.point y) z v -
        2*mainModel - donorModel + mixed y fastT z v = 0 := by
      simpa only [mainModel, donorModel, Arow, b, Window.b, Window.model, Window.rank,
        ContinuousLinearMap.smul_apply, smul_eq_mul, sym_self_apply]
        using hf
    change (w.μ^2)⁻¹ * (g (P+Z) y z v - g P y z v) - w.main.mean (w.point y) z v =
      ((w.μ^2)⁻¹ * (g (P+Z) y z v - g P y z v - normalMixedTensor P Z y z v) -
        nativeChartGramForm fastM z v) +
      ((w.μ^2)⁻¹ * mixed y (fderiv ℝ (w.μ^2 • Y) y) z v - mixed y fastT z v) +
      (w.μ⁻¹ * normalMixedTensor P Nrm y z v + (2:ℝ)*
        (∑ i, Arow i y • w.model i y) z v + (∑ j, b j y • w.rank j y) z v)
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change _ = _ + _ + (w.μ⁻¹ * normalMixedTensor P Nrm y z v + 2*mainModel + donorModel)
    rw [ht]
    linear_combination hs + hm
  have capBound := w.plan.total_price_le price (fun o => (hprice o).le)
  refine ⟨full, ?_, w.plan.total_price price, capBound, ?_, w.read_history h.openDomain h.μ_pos⟩
  · have scaled := JetBudget.const_smul h.openDomain h.observed (w.μ^2) full
    rw [abs_of_nonneg (sq_nonneg w.μ)] at scaled
    apply budget_congr h.openDomain h.observed scaled
    intro y _
    dsimp only [Pi.smul_apply, Window.residual]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 h.μ_pos.ne'), one_smul]
  · intro history cover cap
    have hm : 0 ≤ w.mainPrices.total := Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (h.regularMain.masks i).2.1 (h.regularMain.transports i).2.1)
        (h.regularMain.accelerations i).2.1)
    have hwt : 0 ≤ w.tangentPrices.total := Finset.sum_nonneg (fun o _ =>
      mul_nonneg (mul_nonneg (h.regularTangent.masks o).2.1 (h.regularTangent.transports o).2.1)
        (h.regularTangent.accelerations o).2.1)
    apply JetBudget.le full
    exact history.dominates J Λ Hτ Hpos cap w B cover (zero_le_one.trans hΛ) hτ.le hpos.le
      ((Finset.sum_nonneg (fun j _ => (donor j).2.1)).trans capBound)
      (fun j => (donor j).2.1) capBound h.nonnegColumn hm hwt h.oldJets.2.1 h.t_nonneg h.μ_pos.le
      (lt_of_lt_of_le zero_lt_one h.C_ge) h.oldError_nonneg



namespace InstalledPacket

variable {Ord Res Ax Mode Site Reg G : Type*} [Fintype Reg]
variable {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

def baseRow (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) : Label data → Reg → ℤ
  | .inl j => T.residualRow j
  | .inr m => T.masterRow (m.2.2.1, m.2.2.2)

def materialPhase (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) (i : Label data) (x : D) : ℝ :=
  T.physicalReading 1 x (baseRow T data i)

def materialEventPhase (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (e : MainPacket.Event (Label data) (criticalDim n)) (x : D) : ℝ :=
  let atom := fun i : MainPacket.Atom (Label data) => TerminalFourierData.harmonicOrder i.2 • baseRow T data i.1
  T.physicalReading 1 x (match e with
    | .inl q => pairRow (atom q.1.1) (atom q.1.2) q.2
    | .inr q => atom q.1)

private def background (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) (A : ℝ) (x z v : D) : ℝ :=
  A^2 * ((∑ i ∈ data.ordinary, (data.ordinaryRatio i)^2 * (data.ordinaryWeight i x)^2 *
    (mvfderiv 𝓘(ℝ,E n) (data.ordinaryPhase i) x z * mvfderiv 𝓘(ℝ,E n) (data.ordinaryPhase i) x v)) +
    data.pulseRatio^2 * (data.pulseAmplitude x)^2 * data.pulseEnergy x *
      (mvfderiv 𝓘(ℝ,E n) data.pulsePhase x z * mvfderiv 𝓘(ℝ,E n) data.pulsePhase x v))

/-- Actual terminal debit, measured in both chart slots. Only the terminal
part of the initial four-part debit is charged to this stage. -/
def terminalDebit (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) (A : ℝ) (x z v : D) : ℝ :=
  T.meanValue data A x z v - background data A x z v

/-- Prices for the fixed Fourier inventory and phases are chosen once.
The background ordinary and pulse weights and all three ratios may then
vary within the same covered history class. The two ordered slots and the
installed debit are evaluated at those actual later values. -/
theorem exists_four_part_terminal_metric_budget_uniform_ratios [Fintype κ] [Fintype G]
    (J : ℕ) (T : TerminalFourierData Reg Res Mode D W)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site D) (hsep : T.RowSeparation base)
    (initial : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ o, ContDiffOn ℝ ∞ (materialEventPhase T base o) Ω) (hV : ∀ o, 0 ≤ initial o) :
    ∃ K₀ > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ history : HistoryPrices, ∃ K_C > (0:ℝ),
    ∀ (weight : Ord → D → ℝ) (pulseAmp pulseE : D → ℝ)
      (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
    let data : SlowDebit.FourPartData Ord Res Ax Mode Site D :=
      { base with
        ordinaryWeight := weight
        pulseAmplitude := pulseAmp
        pulseEnergy := pulseE
        ordinaryRatio := rOrd
        pulseRatio := rPulse
        terminalRatio := rTerm }
    ∀ (w : Window Reg (Label data) κ G n (criticalDim n) (criticalDim n)) (A : ℝ)
      (a b : Res → (x : D) → Fin 2 → W x) (Q : (x : D) → W x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → D → E (criticalDim n)) (ρ : Ax → D → ℝ) (receivingPhase : Ax → D → ℝ),
    let Tact : TerminalFourierData Reg Res Mode D W := {T with cosAccel := a, sinAccel := b}
    T.PreservesEnergy a b → w.main = packet Tact data Q axis →
    w.receiverSize = receivingScale data axis ρ →
    w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (receivingPhase i)) →
    w.C = C → w.μ = A*data.terminalRatio →
    (∀ x ∈ w.point '' w.domain, Orthonormal ℝ (fun i : ↥data.axes => axis i x)) →
    (∀ x ∈ w.point '' w.domain, ∀ i : ↥data.axes, ∀ u : W x, inner ℝ (Q x u) (axis i x) = 0) →
    w.Valid J K Ω initial → history.Covers w →
    let cost := K₀/C ^ 2 + K_C*(w.eOld+w.t+w.μ)
    JetBudget J nativeScale w.domain w.observations w.residual cost ∧
    JetBudget J nativeScale w.domain w.observations
      (fun y => nativeChartGramForm (fderiv ℝ (w.old+w.Z) y) - nativeChartGramForm (fderiv ℝ w.old y) -
        w.μ^2 • w.main.mean (w.point y)) (w.μ^2*cost) ∧
    (∀ y ∈ w.domain, ∀ z v : D,
      w.μ^2*w.main.mean (w.point y) z v = terminalDebit Tact data A (w.point y) z v ∧
      terminalDebit Tact data A (w.point y) z v = terminalDebit T data A (w.point y) z v) ∧
    (∀ y ∈ w.domain, ∀ m : MasterEntry data, ∀ h : Fin 2, ∀ sine : Bool,
      w.main.receiverCoeff w.receiverSize ((.inr m,h),sine) (w.point y) =
        if h = 0 ∧ sine = false then -2*data.masterAmplitude*data.code m.1 m.2.2.1*
          data.cutoff m.2.1 (w.point y)*ρ m.1 (w.point y) else 0) ∧
    w.ReadsDebit (terminalDebit T data A) := by
  classical
  obtain ⟨Λ,hΛ,Hτ,hτ,Hpos,hpos,price,hprice,estimate⟩ := exists_terminal_metric_budget
    (Reg := Reg) (κ := κ) (G := G) J (materialPhase T base) (materialEventPhase T base)
    initial K Ω hK hΩ hKΩ hφ hψ hV
  let cap := ∑ o : MainPacket.Event (Label base) (criticalDim n), ∑ _g : G, (5:ℝ)*price o
  have hcap : 0 ≤ cap := Finset.sum_nonneg fun o _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (hprice o).le
  let lead := (2:ℝ)^(3*J)*cap^2
  have hlead : 0 ≤ lead := by dsimp [lead]; positivity
  refine ⟨1+lead, by linarith, ?_⟩
  intro C hC history
  let KC := history.constant J (criticalDim n) Λ Hτ Hpos cap C
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hΛ' : 0 ≤ Λ := zero_le_one.trans hΛ
  have hkc : 0 < KC := by dsimp [KC, HistoryPrices.constant]; positivity
  refine ⟨KC,hkc,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w A a b Q axis ρ receivingPhase Tact energy actual size recv str amplitude axes weak valid prices cost
  have sep : T.RowSeparation data :=
    ⟨hsep.master, hsep.masterOpp, hsep.residual, hsep.residualOpp⟩
  have ph : w.main.phase = materialPhase T data := by
    rw [actual]; funext i x; cases i <;> rfl
  have pp : w.main.eventPhase = materialEventPhase T data := by
    rw [actual]
    funext o x
    cases o <;> rfl
  have sameRows : baseRow T data = baseRow T base := by
    funext i
    cases i <;> rfl
  have phBase : w.main.phase = materialPhase T base := by
    rw [ph]
    funext i x
    simp only [materialPhase, sameRows]
  have ppBase : w.main.eventPhase = materialEventPhase T base := by
    rw [pp]
    funext o x
    cases o <;> simp only [materialEventPhase, sameRows]
  obtain ⟨_,_,_,_,bounds,stage⟩ := estimate w phBase ppBase valid
  have hsmall := bounds history prices
  have hcost : lead / C ^ 2 + KC*(w.eOld+w.t+w.μ) ≤ cost := by
    dsimp only [cost]
    gcongr
    linarith
  have result : JetBudget J nativeScale w.domain w.observations w.residual cost := by
    apply JetBudget.le hsmall
    simpa only [str, cap, lead, KC] using hcost
  have meanAt (y : D) (hy : y ∈ w.domain) (z v : D) :
      w.μ^2*w.main.mean (w.point y) z v = terminalDebit Tact data A (w.point y) z v ∧
      terminalDebit Tact data A (w.point y) z v = terminalDebit T data A (w.point y) z v := by
    have hxy : w.point y ∈ w.point '' w.domain := ⟨y,hy,rfl⟩
    have h := meanValue_eq_packet Tact data Q axis A (w.point y) z v (axes _ hxy) (weak _ hxy)
    constructor
    · rw [actual, amplitude, terminalDebit]
      change _ = Tact.meanValue data A (w.point y) z v - background data A (w.point y) z v
      rw [h]
      dsimp only [background]
      ring
    · unfold terminalDebit
      rw [show Tact.meanValue data A (w.point y) z v = T.meanValue data A (w.point y) z v from
        T.meanValue_eq_of_preserved_energy data sep a b energy A (w.point y) z v]
  refine ⟨result,?_,meanAt,?_,?_⟩
  · have scaled := JetBudget.const_smul valid.openDomain valid.observed (w.μ^2) result
    rw [abs_of_nonneg (sq_nonneg w.μ)] at scaled
    apply budget_congr valid.openDomain valid.observed scaled
    intro y _
    simp only [Pi.smul_apply, Window.residual]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 valid.μ_pos.ne'), one_smul]
  · intro y hy m h sine
    rw [actual, size]
    exact physical_receiver_charge Tact data Q axis ρ m h sine (w.point y)
      ((axes _ ⟨y,hy,rfl⟩).norm_eq_one m.1)
  · intro M _ _ _ F H slope i hs ho hn e he hcmap hold offset hnew De hsDebit z v
    apply stage M F H slope i hs ho hn e he hcmap hold offset hnew _ z v
    intro y hy z v
    exact (hsDebit y hy z v).trans ((meanAt y hy z v).1.trans (meanAt y hy z v).2).symm

/-- The physical four-part instance of the metric estimate. The leading
constant is chosen before the held strength. The second constant is chosen
from the old history class before the terminal center, radius and amplitude.
The updated acceleration slots determine every occurrence and keep only their
weighted energy from the original selection. -/
theorem exists_four_part_terminal_metric_budget [Fintype κ] [Fintype G]
    (J : ℕ) (T : TerminalFourierData Reg Res Mode D W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D) (hsep : T.RowSeparation data)
    (initial : MainPacket.Event (Label data) (criticalDim n) → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) Ω)
    (hψ : ∀ o, ContDiffOn ℝ ∞ (materialEventPhase T data o) Ω) (hV : ∀ o, 0 ≤ initial o) :
    ∃ K₀ > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ history : HistoryPrices, ∃ K_C > (0:ℝ),
    ∀ (w : Window Reg (Label data) κ G n (criticalDim n) (criticalDim n)) (A : ℝ)
      (a b : Res → (x : D) → Fin 2 → W x) (Q : (x : D) → W x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → D → E (criticalDim n)) (ρ : Ax → D → ℝ) (receivingPhase : Ax → D → ℝ),
    let Tact : TerminalFourierData Reg Res Mode D W := {T with cosAccel := a, sinAccel := b}
    T.PreservesEnergy a b → w.main = packet Tact data Q axis →
    w.receiverSize = receivingScale data axis ρ →
    w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (receivingPhase i)) →
    w.C = C → w.μ = A*data.terminalRatio →
    (∀ x ∈ w.point '' w.domain, Orthonormal ℝ (fun i : ↥data.axes => axis i x)) →
    (∀ x ∈ w.point '' w.domain, ∀ i : ↥data.axes, ∀ u : W x, inner ℝ (Q x u) (axis i x) = 0) →
    w.Valid J K Ω initial → history.Covers w →
    let cost := K₀/C ^ 2 + K_C*(w.eOld+w.t+w.μ)
    JetBudget J nativeScale w.domain w.observations w.residual cost ∧
    JetBudget J nativeScale w.domain w.observations
      (fun y => nativeChartGramForm (fderiv ℝ (w.old+w.Z) y) - nativeChartGramForm (fderiv ℝ w.old y) -
        w.μ^2 • w.main.mean (w.point y)) (w.μ^2*cost) ∧
    (∀ y ∈ w.domain, ∀ z v : D,
      w.μ^2*w.main.mean (w.point y) z v = terminalDebit Tact data A (w.point y) z v ∧
      terminalDebit Tact data A (w.point y) z v = terminalDebit T data A (w.point y) z v) ∧
    (∀ y ∈ w.domain, ∀ m : MasterEntry data, ∀ h : Fin 2, ∀ sine : Bool,
      w.main.receiverCoeff w.receiverSize ((.inr m,h),sine) (w.point y) =
        if h = 0 ∧ sine = false then -2*data.masterAmplitude*data.code m.1 m.2.2.1*
          data.cutoff m.2.1 (w.point y)*ρ m.1 (w.point y) else 0) ∧
    w.ReadsDebit (terminalDebit T data A) := by
  obtain ⟨K₀,hK₀,family⟩ := exists_four_part_terminal_metric_budget_uniform_ratios
    (κ:=κ) (G:=G) J T data hsep initial K Ω hK hΩ hKΩ hφ hψ hV
  refine ⟨K₀,hK₀,?_⟩
  intro C hC history
  obtain ⟨K_C,hK_C,all⟩ := family C hC history
  refine ⟨K_C,hK_C,?_⟩
  exact all data.ordinaryWeight data.pulseAmplitude data.pulseEnergy
    data.ordinaryRatio data.pulseRatio data.terminalRatio

end InstalledPacket


end CriticalEmbedding.Installation.TerminalMetricBudget

noncomputable section
open Set
open scoped ContDiff
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets

namespace CriticalEmbedding.Installation.TerminalMetricBudget.Window

variable {n d N : ℕ} {Reg ι κ G : Type*}
  [Fintype ι] [Fintype κ] [Fintype G]

local notation "D" => EuclideanSpace ℝ (Fin n)

private theorem restrictJetBudget {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {J Jmax : ℕ} {r : Scale} {O S S' : Set D} {f : D → Z} {price : ℝ}
    (h : JetBudget Jmax r O S f price) (hJ : J ≤ Jmax) (hS : S' ⊆ S) :
    JetBudget J r O S' f price :=
  ⟨h.1.of_le (by exact_mod_cast hJ), h.2.1,
    fun j hj x hx => h.2.2 j (hj.trans hJ) x (hS hx)⟩

private theorem restrictPacketPrices {Index Tag : Type*} [Fintype Index]
    {p : MainPacket Tag Index n d N} {prices : PacketPrices Index}
    {J Jmax : ℕ} {Ω S S' : Set D} {center : D} {s : Scale} {t : ℝ}
    (h : prices.Valid p Jmax Ω S center s t) (hJ : J ≤ Jmax) (hS : S' ⊆ S) :
    prices.Valid p J Ω S' center s t where
  widths := h.widths
  masks := fun i => restrictJetBudget (h.masks i) (Nat.add_le_add_right hJ 1) (Set.image_mono hS)
  transports := fun i => restrictJetBudget (h.transports i) (Nat.add_le_add_right hJ 1) (Set.image_mono hS)
  accelerations := fun i => restrictJetBudget (h.accelerations i) (Nat.add_le_add_right hJ 1) (Set.image_mono hS)

/-- A budget bought on the whole domain also supplies every smaller observation
window and lower derivative order. All physical maps, signed occurrences,
widths and prices are those of the original window. -/
theorem Valid.restrict {w : Window Reg ι κ G n d N} {J Jmax : ℕ}
    {K Ω S : Set D} {initial : MainPacket.Event ι d → ℝ}
    (h : w.Valid Jmax K Ω initial) (hJ : J ≤ Jmax) (hS : S ⊆ w.observations) :
    ({w with observations := S} : Window Reg ι κ G n d N).Valid J K Ω initial := by
  have next : J+1 ≤ Jmax+1 := Nat.add_le_add_right hJ 1
  have image : w.point '' S ⊆ w.point '' w.observations := Set.image_mono hS
  exact {
    openDomain := h.openDomain
    observed := hS.trans h.observed
    material := h.material
    compactMaterial := fun _ hx => h.compactMaterial (hS hx)
    scale_le := h.scale_le
    μ_pos := h.μ_pos
    μ_le := h.μ_le
    C_ge := h.C_ge
    t_nonneg := h.t_nonneg
    t_le := h.t_le
    oldError_nonneg := h.oldError_nonneg
    regularOld := h.regularOld
    oldJets := restrictJetBudget h.oldJets hJ hS
    regularMain := restrictPacketPrices h.regularMain hJ hS
    regularTangent := restrictPacketPrices h.regularTangent hJ hS
    regularDonor := fun j => (h.regularDonor j).of_le (by exact_mod_cast next)
    donorUnit := fun j y hy => h.donorUnit j y (hS hy)
    nonnegColumn := h.nonnegColumn
    slowColumn := fun j => ⟨(h.slowColumn j).1,
      fun i hi y hy => (h.slowColumn j).2 i (hi.trans hJ) y (hS hy)⟩
    perpendicular := h.perpendicular
    split := h.split
    measured := h.measured
    actualLift := h.actualLift
    injectiveOld := h.injectiveOld
    differentiableNormal := h.differentiableNormal
    normality := h.normality
    supportPlateau := h.supportPlateau
    regularAmplitude := fun e => (h.regularAmplitude e).of_le (by exact_mod_cast next)
    boundedAmplitude := fun e x hx => h.boundedAmplitude e x (image hx)
    positiveAmplitudePrice := h.positiveAmplitudePrice
    slowAmplitude := fun e i hi hij x hx => h.slowAmplitude e i hi (hij.trans next) x (image hx)
    amplitudeRatio := h.amplitudeRatio
    coefficients := fun i => restrictJetBudget (h.coefficients i) hJ hS
    mainRows := fun i => restrictJetBudget (h.mainRows i) hJ hS
    donorRows := fun j => restrictJetBudget (h.donorRows j) hJ hS }

end CriticalEmbedding.Installation.TerminalMetricBudget.Window
end

noncomputable section

open Set GlobalEmbedding.Paper
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Installation.TerminalMetricBudget.MainPacket

/-- Move the whole masked transport inside the primitive before differentiating.
Only the four transported slots and their common angle require smoothness. -/
private theorem contDiffOn_position_of_masked_slots {Reg ι : Type*} {n d N : ℕ} [Fintype ι]
    (p : MainPacket Reg ι n d N) (c : E n) (s : Scale) (O : Set (E n))
    (phase : ∀ i, ContDiffOn ℝ ∞ (nativePhase (p.phase i) c s) O)
    (cosine : ∀ i (h : Fin 2), ContDiffOn ℝ ∞ (fun y =>
      p.mask i (materialPoint c s y) • p.transport i (materialPoint c s y)
        ((p.accel i (materialPoint c s y)).1 h)) O)
    (sine : ∀ i (h : Fin 2), ContDiffOn ℝ ∞ (fun y =>
      p.mask i (materialPoint c s y) • p.transport i (materialPoint c s y)
        ((p.accel i (materialPoint c s y)).2 h)) O) :
    ContDiffOn ℝ ∞ (p.position c s) O := by
  classical
  let row (i : ι) (y : E n) :=
    let x := materialPoint c s y
    harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (fun h => p.mask i x • p.transport i x ((p.accel i x).1 h))
      (fun h => p.mask i x • p.transport i x ((p.accel i x).2 h))
      (nativePhase (p.phase i) c s y)
  have regular (i : ι) : ContDiffOn ℝ ∞ (row i) O := by
    unfold row harmonicPrimitive trigWave
    apply ContDiffOn.sum
    intro h _
    let k : ℝ := (TerminalFourierData.harmonicOrder h : ℝ)
    have angle : ContDiffOn ℝ ∞ (fun y => k * nativePhase (p.phase i) c s y) O :=
      (contDiffOn_const (c := k)).mul (phase i)
    exact (angle.cos.smul ((cosine i h).const_smul (-(k⁻¹ ^ 2)))).add
      (angle.sin.smul ((sine i h).const_smul (-(k⁻¹ ^ 2))))
  have read : p.position c s = fun y => ∑ i : ι, row i y := by
    funext y
    unfold MainPacket.position
    apply Finset.sum_congr rfl
    intro i _
    let x := materialPoint c s y
    let L : E d →L[ℝ] E N := p.mask i x • p.transport i x
    exact (InstalledPacket.primitive_map L (p.accel i x).1 (p.accel i x).2
      (nativePhase (p.phase i) c s y)).symm
  rw [read]
  exact ContDiffOn.sum (fun i _ => regular i)

end CriticalEmbedding.Installation.TerminalMetricBudget.MainPacket
end

noncomputable section
namespace CriticalEmbedding.Installation.TerminalMetricBudget.Window

open GlobalEmbedding.Paper
open CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped BigOperators ContDiff

/-- Smoothness of the actual window displacement from its masked acceleration
slots, signed donor entries, and lifted tangent covectors. -/
theorem contDiffOn_displacement_of_paid_materials
    {Reg ι κ G : Type*} {n d N : ℕ} [Fintype ι] [Fintype κ] [Fintype G]
    (w : Window Reg ι κ G n d N)
    (phase : ∀ i, ContDiffOn ℝ ∞ (nativePhase (w.main.phase i) w.center w.scale) w.domain)
    (event : ∀ o, ContDiffOn ℝ ∞ (nativePhase (w.main.eventPhase o) w.center w.scale) w.domain)
    (cosine : ∀ i (h : Fin 2), ContDiffOn ℝ ∞ (fun y =>
      w.main.mask i (w.point y) • w.main.transport i (w.point y)
        ((w.main.accel i (w.point y)).1 h)) w.domain)
    (sine : ∀ i (h : Fin 2), ContDiffOn ℝ ∞ (fun y =>
      w.main.mask i (w.point y) • w.main.transport i (w.point y)
        ((w.main.accel i (w.point y)).2 h)) w.domain)
    (donor : ∀ e : w.plan.Entry, ContDiffOn ℝ ∞ (fun y =>
      w.plan.slowCharge (w.main.amplitude w.receiverSize) e (w.point y) •
        w.donorColumn (w.plan.payName e) y) w.domain)
    (tangent : ∀ o, ContDiffOn ℝ ∞ (fun y =>
      w.lift (w.point y) ((InnerProductSpace.toDual ℝ (E n)).symm
        (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o (w.point y)))) w.domain) :
    ContDiffOn ℝ ∞ w.Z w.domain ∧ ContDiffOn ℝ ∞ (w.μ⁻¹ • w.Z) w.domain := by
  classical
  have main := MainPacket.contDiffOn_position_of_masked_slots w.main w.center w.scale
    w.domain phase cosine sine
  have carrier (o : MainPacket.Event ι d) :
      ContDiffOn ℝ ∞ (w.main.carrier o w.center w.scale) w.domain := by
    change ContDiffOn ℝ ∞ (fun y => if MainPacket.eventSine o then
      Real.sin (nativePhase (w.main.eventPhase o) w.center w.scale y) else
      Real.cos (nativePhase (w.main.eventPhase o) w.center w.scale y)) w.domain
    by_cases tag : MainPacket.eventSine o = true
    · simpa only [if_pos tag] using (event o).sin
    · simpa only [if_neg tag] using (event o).cos
  have regroup : packetPosition Finset.univ w.b w.donorColumn = fun y =>
      ∑ e : w.plan.Entry, w.main.carrier e.1 w.center w.scale y •
        (w.plan.slowCharge (w.main.amplitude w.receiverSize) e (w.point y) •
          w.donorColumn (w.plan.payName e) y) := by
    funext y
    simp only [packetPosition, rowPosition, Window.b, MainPacket.donors, CopyPlan.donor,
      Incidence.siteAmplitude, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single_of_mem (w.plan.payName e) (Finset.mem_univ _)]
    · simp only [if_pos rfl, smul_smul, mul_comm]
    · intro j _ hne
      rw [if_neg (Ne.symm hne), zero_smul]
  have strong : ContDiffOn ℝ ∞ (packetPosition Finset.univ w.b w.donorColumn) w.domain := by
    rw [regroup]
    exact ContDiffOn.sum (fun e _ => (carrier e.1).smul (donor e))
  have slots (o : MainPacket.Event ι d) (h : Fin 2) :
      ContDiffOn ℝ ∞ (fun y => w.tangent.mask o (w.point y) • w.tangent.transport o (w.point y)
        ((w.tangent.accel o (w.point y)).1 h)) w.domain ∧
      ContDiffOn ℝ ∞ (fun y => w.tangent.mask o (w.point y) • w.tangent.transport o (w.point y)
        ((w.tangent.accel o (w.point y)).2 h)) w.domain := by
    have plus := (tangent o).const_smul ((2 : ℝ)⁻¹)
    have minus := (tangent o).const_smul (-(2 : ℝ)⁻¹)
    have zero : ContDiffOn ℝ ∞ (fun _ : E n => (0 : E N)) w.domain := contDiffOn_const
    cases tag : MainPacket.eventSine o <;> fin_cases h <;> constructor <;>
      first
      | simpa [Window.tangent, MainPacket.tangent, tag, map_smul] using zero
      | simpa [Window.tangent, MainPacket.tangent, tag, map_smul] using plus
      | simpa [Window.tangent, MainPacket.tangent, tag, map_smul] using minus
  have tang := MainPacket.contDiffOn_position_of_masked_slots w.tangent w.center w.scale
    w.domain event (fun o h => (slots o h).1) (fun o h => (slots o h).2)
  have smooth : ContDiffOn ℝ ∞ w.Z w.domain := by
    exact ((main.const_smul w.μ).add (strong.const_smul (w.μ / (2 * w.C)))).add
      (tang.const_smul (w.μ ^ 2))
  exact ⟨smooth, smooth.const_smul w.μ⁻¹⟩

end CriticalEmbedding.Installation.TerminalMetricBudget.Window
end
