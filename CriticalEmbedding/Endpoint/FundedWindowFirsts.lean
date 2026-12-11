import CriticalEmbedding.Endpoint.CarriedTerminalPacket
import CriticalEmbedding.Coefficients.InstalledPhaseBudgets
import CriticalEmbedding.Coefficients.CoupledFundedInertia
import CriticalEmbedding.Incidence.CoupledQuintuplePayment

/-!
# The actual funded donor phases in the terminal window

The material inventory orders every ordinary and the final pulse. A retained
site already names a physical position in that order. The reserved pulse is
an unrelated isolate, so every point, flag, triple and quintuple payer can
be read on the earlier ordinary part. The same positive measuring inverse
produces all of their physical scalar phases.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Bundle Set Function Filter Manifold Matrix GlobalEmbedding.Paper
open Coefficients Coefficients.Continuation Coefficients.FlagStarRows Coefficients.DenseRewrittenFunding
open Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.DetectorElection Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.SharpBaseline
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.PhysicalRegister
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open Installation.TerminalShapeBudget Installation.FiniteInstallationFamily Installation.ElectedHarmonics
open Convergence Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
attribute [local instance] Coefficients.FlagStarRows.rewrittenPlaneFintype
  Coefficients.FlagStarRows.rewrittenFlagFintype

private def earlierSlot {m : ℕ} (i : Fin (m+1)) (h : i≠Fin.last m) : Fin m :=
  ⟨i.val,by
    have ne : i.val≠m := fun eq => h (Fin.ext eq)
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) ne⟩

private theorem earlierSlot_cast {m : ℕ} (i : Fin (m+1)) (h : i≠Fin.last m) :
    (earlierSlot i h).castSucc = i := Fin.ext rfl

section Named

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)

/-- The actual target may be the pulse, unlike the true payer names. -/
def retainedTerminalTarget (s : RetainedSite n («D».beforePulse+1)) : Fin («D».beforePulse+1) :=
  upperSiteLabel s

/-- Select the physical paying position by its material name. The single
excluded name is exactly the pulse chosen by this very inventory. -/
def fundedEarlierSlot (j : FullPositions n pos (Fin «D».ordinaryCount))
    (apart : j ≠ ordinaryName («D».reserve ⟨0,by positivity⟩)) : Fin «D».beforePulse :=
  earlierSlot («D».name.symm j) (fun h => apart ((«D».name.apply_symm_apply j).symm.trans
    ((congrArg «D».name h).trans «D».pulse_is_ordinary)))

theorem fundedEarlierSlot_cast (j : FullPositions n pos (Fin «D».ordinaryCount))
    (apart : j ≠ ordinaryName («D».reserve ⟨0,by positivity⟩)) :
    (fundedEarlierSlot «D» j apart).castSucc = «D».name.symm j := earlierSlot_cast _ _

def bankPayer (a : Fin 2) (j : PaidName (Quints n) (Triples n)) : Fin «D».beforePulse :=
  fundedEarlierSlot «D» (.inr (a,j)) (by intro h; cases h)

def pointPayer (p : RetainedPlanePoint n) : Fin «D».beforePulse :=
  fundedEarlierSlot «D» (.inl (.inl p)) (by intro h; cases h)

def flagPayer (f : Edge (oldIncidence pos)) : Fin «D».beforePulse :=
  fundedEarlierSlot «D» (.inl (.inr (.inl f))) (by intro h; cases h)

@[simp] theorem bankPayer_cast (a : Fin 2) (j : PaidName (Quints n) (Triples n)) :
    (bankPayer «D» a j).castSucc = «D».name.symm (.inr (a,j)) := fundedEarlierSlot_cast _ _ _

@[simp] theorem pointPayer_cast (p : RetainedPlanePoint n) :
    (pointPayer «D» p).castSucc = «D».name.symm (.inl (.inl p)) := fundedEarlierSlot_cast _ _ _

@[simp] theorem flagPayer_cast (f : Edge (oldIncidence pos)) :
    (flagPayer «D» f).castSucc = «D».name.symm (.inl (.inr (.inl f))) := fundedEarlierSlot_cast _ _ _

theorem bankPayer_injective : Injective (fun j : Fin 2 × PaidName (Quints n) (Triples n) => bankPayer «D» j.1 j.2) := by
  intro j k h
  have same := congrArg (fun i : Fin «D».beforePulse => «D».name i.castSucc) h
  simpa only [bankPayer_cast,«D».name.apply_symm_apply,Sum.inr.injEq,Prod.mk.eta] using same

def receiverQuintGroup (s : RetainedSite n («D».beforePulse+1)) (p : Primary (count n)) (c : Fin 2) : Quints n :=
  ((p,paidSiteColor s),c)

def receiverFiveNames (s : RetainedSite n («D».beforePulse+1)) (p : Primary (count n)) (c : Fin 2) :
    Fin 5 → Fin «D».beforePulse :=
  fun t => bankPayer «D» (fundedReceiver «D».name (retainedTerminalTarget «D» s)) (.inl (receiverQuintGroup «D» s p c,t))

theorem receiverFiveNames_cast (s : RetainedSite n («D».beforePulse+1)) (p : Primary (count n)) (c : Fin 2) (t : Fin 5) :
    (receiverFiveNames «D» s p c t).castSucc = CoupledQuint.paidRow pos «D».name
      (fundedReceiver «D».name (retainedTerminalTarget «D» s)) (receiverQuintGroup «D» s p c) t :=
  bankPayer_cast _ _ _

def pairThreeNames (a : Fin 2) (j : Triples n) : Fin 3 → Fin «D».beforePulse :=
  fun k => bankPayer «D» a (.inr (j,k))

theorem receiverFiveNames_separate (s : RetainedSite n («D».beforePulse+1)) (p : Primary (count n)) :
    Injective (fun t : Fin 2 × Fin 5 => receiverFiveNames «D» s p t.1 t.2) := by
  intro t u eqn
  let a := fundedReceiver «D».name (retainedTerminalTarget «D» s)
  let j (k : Fin 2 × Fin 5) : Fin 2 × PaidName (Quints n) (Triples n) :=
    (a,.inl (receiverQuintGroup «D» s p k.1,k.2))
  have h : j t = j u := (bankPayer_injective «D») eqn
  have paid := congrArg Prod.snd h
  change (Sum.inl (((p,paidSiteColor s),t.1),t.2) : PaidName (Quints n) (Triples n)) = .inl (((p,paidSiteColor s),u.1),u.2) at paid
  exact Prod.ext (congrArg (fun j : Quints n × Fin 5 => j.1.2) (Sum.inl.inj paid))
    (congrArg (fun j : Quints n × Fin 5 => j.2) (Sum.inl.inj paid))

theorem pairThreeNames_separate (a : Fin 2) :
    Injective (fun t : Triples n × Fin 3 => pairThreeNames «D» a t.1 t.2) := by
  intro t u eqn
  let j (k : Triples n × Fin 3) : Fin 2 × PaidName (Quints n) (Triples n) := (a,.inr k)
  have h : j t = j u := (bankPayer_injective «D») eqn
  exact Sum.inr.inj (congrArg Prod.snd h)

theorem retained_site_of_fromCode {O Res X : Type*}
    (four : SlowDebit.FourPartData O Res (Fin («D».beforePulse+1)) (PublicMode n) (RetainedSite n («D».beforePulse+1)) X)
    (cut : RetainedSite n («D».beforePulse+1) → X → ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Fin («D».beforePulse+1) → Fin (colors n) → ℝ)
    (i : Fin («D».beforePulse+1)) (s : RetainedSite n («D».beforePulse+1)) :
    s ∈ (SiteCodeMenu.fromCode four (retainedTerminalTarget «D») cut (fundedReceiver «D».name) C V).sites i ↔
      retainedTerminalTarget «D» s=i := by
  simp [SiteCodeMenu.fromCode,SiteCodeMenu.bind]

/-- Fill the previous ordinary stages and the pulse with the actual
individual components of one fixed solved scalar family. This operation
preserves all amplitudes, pulse weights and stage parameters. -/
def paidPhaseRecipe {k : ℕ} (old : Recipe M «D».beforePulse k) (Φ : M → Fin («D».beforePulse+1) → ℝ) :
    Recipe M «D».beforePulse k :=
  {old with phase := fun i x => Φ x i.castSucc, pulsePhase := fun x => Φ x (Fin.last «D».beforePulse)}

theorem paidPhaseRecipe_read {k : ℕ} (old : Recipe M «D».beforePulse k) (Φ : M → Fin («D».beforePulse+1) → ℝ)
    (inv : Eu n → M) (i : Fin («D».beforePulse+1)) :
    terminalHistoryPhase (paidPhaseRecipe «D» old Φ) inv i = fun x => Φ (inv x) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [terminalHistoryPhase,paidPhaseRecipe,Function.comp_def]

end Named

/-- The five measured firsts, in the order used by the measuring branch of
`Funding.Firsts` in TerminalMetricBudget. -/
private abbrev fundedFiveCovector {n : ℕ} (B h u k : Eu n →L[ℝ] ℝ) (ε : ℝ)
    (i : Fin 5) : Eu n →L[ℝ] ℝ :=
  B + (i.val:ℝ) • h + ((i.val:ℝ)^2*ε) • u + (i.val:ℝ)^3 • k

section Pullback

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- Read all the material firsts through the same inverse chart. -/
private theorem chartFirst (f : M → ℝ) (e : OpenPartialHomeomorph M (Eu n))
    (chart : e∈IsManifold.maximalAtlas IM ∞ M) (x : Eu n) (inside : x∈e.target)
    (smooth : MDifferentiableAt IM 𝓘(ℝ,ℝ) f (e.symm x)) :
    fderiv ℝ (f ∘ (e.symm : Eu n → M)) x =
      (mvfderiv IM f (e.symm x)).comp (inverseChartTangent e x) := by
  ext v
  have d := mvfderiv_comp_apply x smooth
    ((contMDiffAt_symm_of_mem_maximalAtlas chart inside).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at d
  exact d

/-- Transport the actual vector identity for all five material firsts
to the physical window. Testing two arbitrary vectors gives the square
used by TB07, keeping the signed material first before squaring. -/
private theorem pullFive (e : OpenPartialHomeomorph M (Eu n)) (chart : e∈IsManifold.maximalAtlas IM ∞ M)
    (x : Eu n) (inside : x∈e.target)
    («D» B recv β : M → ℝ) (row : Fin 5 → M → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    (hD : MDifferentiableAt IM 𝓘(ℝ,ℝ) «D» (e.symm x)) (hB : MDifferentiableAt IM 𝓘(ℝ,ℝ) B (e.symm x))
    (hr : MDifferentiableAt IM 𝓘(ℝ,ℝ) recv (e.symm x)) (hb : MDifferentiableAt IM 𝓘(ℝ,ℝ) β (e.symm x))
    (hrow : ∀ t, MDifferentiableAt IM 𝓘(ℝ,ℝ) (row t) (e.symm x))
    (eqn : ∀ t : Fin 5, mvfderiv IM (row t) (e.symm x) =
      mvfderiv IM B (e.symm x) + (t.val:ℝ) • mvfderiv IM «D» (e.symm x) +
      ((t.val:ℝ)^2*ε) • mvfderiv IM recv (e.symm x) + (t.val:ℝ)^3 • mvfderiv IM β (e.symm x)) :
    let read (f : M → ℝ) := fderiv ℝ (f ∘ (e.symm : Eu n → M)) x
    ∀ t, read (row t) = fundedFiveCovector (read B) (read «D») (read recv) (read β) ε t := by
  intro read t
  ext v
  have first := congrArg (fun f : TangentSpace IM (e.symm x) →L[ℝ] ℝ => f (inverseChartTangent e x v)) (eqn t)
  simpa only [read,fundedFiveCovector,chartFirst _ e chart x inside (hrow t),chartFirst _ e chart x inside hD,
    chartFirst _ e chart x inside hB,chartFirst _ e chart x inside hr,chartFirst _ e chart x inside hb,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] using first

end Pullback

section Material

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)

/-- The measuring layout is fixed throughout the signed coupling interval. -/
abbrev nativeMeasuring :=
  CoupledQuint.measuring (q := «D».beforePulse+1) (Site := RetainedSite n («D».beforePulse+1))
    pos «D».name (retainedTerminalTarget «D») (paidSiteColor (n := n) (q := «D».beforePulse+1))

/-- The baseline and the solved array in this theorem also occur in the
paid material window. The four differentials on the right are evaluated
before one tests their products. No recovery from a summed fourth
difference or signed Gram is involved. -/
theorem actualFive_firsts (choices : MasterChoices n) (shift : Edge (oldIncidence pos) → ℝ)
    (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (ρ : OldLine n → M → ℝ)
    (oldExtra : Edge (oldIncidence pos) → M → ℝ) (θ : Fin 2 → M → ℝ)
    (extra : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (gReg : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G j)) (rhoReg : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ρ j))
    (oldReg : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (oldExtra j)) (thReg : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ a))
    (thNonneg : ∀ a x, 0≤θ a x) (extraReg : ∀ a j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (extra a j))
    (η cut : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε : ℝ) (positive : 0<ε)
    (separate : ∀ s u, s≠u → paidSiteColor s = paidSiteColor u → Disjoint (tsupport (η s)) (tsupport (η u)))
    (plateau : ∀ s, ∀ᶠ y in 𝓝ˢ (tsupport (cut s)), η s y=1)
    (Φ : M → Fin («D».beforePulse+1) → ℝ) (reg : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Φ)
    (solve : ∀ x, couplingOperator ((nativeMeasuring «D»).operator η) (ε,x) (Φ x) =
      CoupledQuint.baseFields pos «D».name (layout choices) shift G ρ oldExtra θ extra x)
    (s : RetainedSite n («D».beforePulse+1)) (p : Primary (count n)) (copy : Fin 2)
    (e : OpenPartialHomeomorph M (Eu n)) (chart : e∈IsManifold.maximalAtlas IM ∞ M)
    (x : Eu n) (inside : x∈e.target) (supported : e.symm x ∈ tsupport (cut s))
    (enabled : θ (fundedReceiver «D».name (retainedTerminalTarget «D» s)) (e.symm x)=0) :
    let a := fundedReceiver «D».name (retainedTerminalTarget «D» s)
    let j := receiverQuintGroup «D» s p copy
    let b := CoupledQuint.bankPotential G a
    let read (f : M → ℝ) := fderiv ℝ (f ∘ (e.symm : Eu n → M)) x
    let receiving := read (fun y => Φ y (retainedTerminalTarget «D» s))
    let B := read (b (CoupledQuint.privateCoefficient j 0))
    let H := read (b (CoupledQuint.privateCoefficient j 1))
    let β := read (b (CoupledQuint.publicCoefficient ((layout choices a).quint j)))
    let paid := receiverFiveNames «D» s p copy
    (∀ t, read (fun y => Φ y (paid t).castSucc) = fundedFiveCovector B H receiving β ε t) ∧
    (Funding.measuring ε paid).Firsts (fun i : Fin «D».beforePulse => read (fun y => Φ y i.castSucc)) receiving receiving β 0 B H := by
  intro a j b read receiving B H β paid
  let A := nativeMeasuring «D»
  let base := CoupledQuint.baseFields pos «D».name (layout choices) shift G ρ oldExtra θ extra
  let r := CoupledQuint.paidRow pos «D».name a j
  let loc := e.symm x
  have hbase := CoupledQuint.baseFields_smooth pos «D».name (layout choices) shift G ρ oldExtra θ extra
    gReg rhoReg oldReg thReg extraReg
  have smooth (w : Bank n → ℝ) : MDifferentiableAt IM 𝓘(ℝ,ℝ) (b w) loc :=
    (linearMaterialPotential_smooth w _ (fun k => gReg (.inr (a,k)))).mdifferentiableAt (by simp)
  have sq (i : Fin («D».beforePulse+1)) : MDifferentiableAt IM 𝓘(ℝ,ℝ) (fun y => Φ y i) loc :=
    ((contDiff_apply ℝ (fun _ : Fin («D».beforePulse+1) => ℝ) i).comp_contMDiff reg).mdifferentiableAt (by simp)
  have mat (t : Fin 5) :
      mvfderiv IM (fun y => Φ y (r t)) loc =
        mvfderiv IM (b (CoupledQuint.privateCoefficient j 0)) loc +
        (t.val:ℝ) • mvfderiv IM (b (CoupledQuint.privateCoefficient j 1)) loc +
        ((t.val:ℝ)^2*ε) • mvfderiv IM (fun y => Φ y (retainedTerminalTarget «D» s)) loc +
        (t.val:ℝ)^3 • mvfderiv IM (b (CoupledQuint.publicCoefficient ((layout choices a).quint j))) loc := by
    apply A.measured_first_on_site η (cut s) (fun s u ne same => separate s u ne (congrArg Prod.snd same))
      s (r t) t (CoupledQuint.on_site_slots pos «D».name _ _ s p copy t) (plateau s) supported
      base Φ ε (Eventually.of_forall solve) _ _ _ _ _
    · exact CoupledQuint.baseline_first pos «D».name (layout choices) shift G ρ oldExtra θ extra gReg thReg extraReg
        thNonneg a j loc enabled t
    · exact ((contDiff_apply ℝ (fun _ : Fin («D».beforePulse+1) => ℝ) (r t)).comp_contMDiff hbase).mdifferentiableAt (by simp)
    · exact sq _
  have rows := pullFive e chart x inside (b (CoupledQuint.privateCoefficient j 1)) (b (CoupledQuint.privateCoefficient j 0))
    (fun y => Φ y (retainedTerminalTarget «D» s)) (b (CoupledQuint.publicCoefficient ((layout choices a).quint j)))
    (fun t y => Φ y (r t)) ε positive.ne' (smooth _) (smooth _) (sq _) (smooth _) (fun _ => sq _) mat
  have named (t : Fin 5) : read (fun y => Φ y (paid t).castSucc) = fundedFiveCovector B H receiving β ε t := by
    rw [show (paid t).castSucc = r t from receiverFiveNames_cast «D» s p copy t]
    exact rows t
  refine ⟨named,positive.ne',rfl,?_⟩
  intro t v w
  exact congrArg (fun L : Eu n →L[ℝ] ℝ => L v * L w) (named t)

/-- The unsigned integer master, all changed old supplies, all changed
bank supplies, and the solved scalar on the positive interval come from
one raw family. Shipping the weighted return alone would lose the five
individual equalities. -/
theorem nativePaid_scalar_interval [CompactSpace M] {Nmin : Fin 2 → ℕ}
    (z : NativeInteger n pos Nmin) (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (cut η : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (b : Module.Basis (Fin n) ℝ (Eu n)) (g : ContMDiffRiemannianMetric IM ∞ (Eu n) (TangentSpace IM : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (det : Fin («D».beforePulse+1) → Fin (colors n) → ℝ)
    (window : NativePaidWindow (fundedTorusAxis n) z choices raw «D».name ρ sf θ cut η b g
      (Fin.last «D».beforePulse) lo hi δ C det) :
    let A := nativeMeasuring «D»
    let base (x : M) (i : Fin («D».beforePulse+1)) := restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x
    ∃ a > (0:ℝ), ∀ ε ∈ Ioc 0 a,
      let Φ := solvedScalarFamily A η base ε
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Φ ∧
      (∀ x, couplingOperator (A.operator η) (ε,x) (Φ x)=base x) ∧
      CoupledQuint.Returns (I:=IM) pos «D».name (layout choices)
        (characterPhysicalFields (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))) θ
        (retainedTerminalTarget «D») (paidSiteColor (n:=n)) cut ε Φ := by
  intro A base
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,all,returns⟩ := window
  refine ⟨a,ha,?_⟩
  intro ε hε Φ
  have keep := all ε (by simpa only [abs_of_pos hε.1] using hε.2)
  exact ⟨keep.1,keep.2.1,returns ε hε⟩

end Material

section Pairs

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)

private theorem nativeSmooth (f : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f)
    (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {x : Eu n} (inside : x∈e.target) :
    DifferentiableAt ℝ (f ∘ (e.symm : Eu n → M)) x :=
  mdifferentiableAt_iff_differentiableAt.mp ((reg.mdifferentiableAt (by simp)).comp x
    ((contMDiffAt_symm_of_mem_maximalAtlas chart inside).mdifferentiableAt (by simp)))

private theorem shiftedPotential {J X : Type*} [Fintype J] (u e : J → ℝ) (c : ℝ) (G : J → X → ℝ) :
    linearMaterialPotential (fun j => u j-c*e j) G =
      linearMaterialPotential u G - c • linearMaterialPotential e G := by
  funext x
  change (∑ j, (u j-c*e j)*G j x) = (∑ j, u j*G j x) - c*(∑ j, e j*G j x)
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

/-- The three positive-coupling rows have no assigned measuring slots.
The sector cutoff may vary nearby. Its nonnegativity and vanishing at
the point kill its value and its first derivative there. -/
theorem actualThree_firsts (choices : MasterChoices n) (good : DirectedMasterFunding.Good choices)
    (shift : Edge (oldIncidence pos) → ℝ) (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ)
    (ρ : OldLine n → M → ℝ) (oldExtra : Edge (oldIncidence pos) → M → ℝ) (θ : Fin 2 → M → ℝ)
    (extra : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (gReg : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G j)) (thReg : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ a))
    (thNonneg : ∀ a x, 0≤θ a x) (extraReg : ∀ a j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (extra a j))
    (η : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε : ℝ)
    (Φ : M → Fin («D».beforePulse+1) → ℝ) (reg : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Φ)
    (solve : ∀ x, couplingOperator ((nativeMeasuring «D»).operator η) (ε,x) (Φ x) =
      CoupledQuint.baseFields pos «D».name (layout choices) shift G ρ oldExtra θ extra x)
    (a : Fin 2) (j : Triples n) (left right : OldHarmonic)
    (e : OpenPartialHomeomorph M (Eu n)) (chart : e∈IsManifold.maximalAtlas IM ∞ M)
    (x : Eu n) (inside : x∈e.target) (enabled : θ a (e.symm x)=0) :
    let b := CoupledQuint.bankPotential G a
    let read (f : M → ℝ) := fderiv ℝ (f ∘ (e.symm : Eu n → M)) x
    let u := read (b (publicFirst ((layout choices a).left j)))
    let v := read (b (publicFirst ((layout choices a).right j)))
    let E := read (b (DirectedMasterFunding.donor j))
    let c := choices.val.1 a j
    let d := choices.val.2 a j
    let names := pairThreeNames «D» a j
    (∀ t : Fin 3, read (fun y => Φ y (names t).castSucc) = ![E,u-c • E,v-d • E] t) ∧
      (Funding.ordinary (left.val:ℝ) (right.val:ℝ) c d names).Firsts
        (fun i : Fin «D».beforePulse => read (fun y => Φ y i.castSucc)) u v ((left.val:ℝ) • u + (right.val:ℝ) • v) E 0 0 := by
  intro b read u v E c d names
  let A := nativeMeasuring «D»
  let base := CoupledQuint.baseFields pos «D».name (layout choices) shift G ρ oldExtra θ extra
  let fields t := paidFirst (layout choices a) (.inr (j,t))
  have breg (r : Bank n → ℝ) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (b r) :=
    linearMaterialPotential_smooth r _ (fun k => gReg (.inr (a,k)))
  have rread (t : Fin 3) : read (fun y => Φ y (names t).castSucc) = read (b (fields t)) := by
    let ix := (names t).castSucc
    have rawname : «D».name ix = .inr (a,.inr (j,t)) := by
      change «D».name (bankPayer «D» a (.inr (j,t))).castSucc = _
      rw [bankPayer_cast,«D».name.apply_symm_apply]
    have unset : A.slot ix = none := by simp [A,nativeMeasuring,CoupledQuint.measuring,rawname]
    have scalar : (fun y => Φ y ix) = b (fields t) + θ a * extra a (.inr (j,t)) := by
      funext y
      rw [A.solved_unassigned_row η (base y) (Φ y) ε y (solve y) ix unset]
      change FlagStarRows.scalar (layout choices) shift G ρ oldExtra θ extra («D».name ix) y = _
      rw [rawname]
      rfl
    have sreg := (contDiff_apply ℝ (fun _ : Fin («D».beforePulse+1) => ℝ) ix).comp_contMDiff reg
    change fderiv ℝ ((fun y => Φ y ix) ∘ (e.symm : Eu n → M)) x = _
    rw [chartFirst (fun y : M => Φ y ix) e chart x inside (sreg.mdifferentiableAt (by simp)),
      show read (b (fields t)) = _ from chartFirst (b (fields t)) e chart x inside ((breg (fields t)).mdifferentiableAt (by simp)),scalar]
    rw [(cutoff_rewrite_first_jet_at_zero ((breg (fields t)).mdifferentiableAt (by simp))
      ((thReg a).mdifferentiableAt (by simp)) ((extraReg a (.inr (j,t))).mdifferentiableAt (by simp))
      (thNonneg a) enabled).2]
  have shifted (r s : Bank n → ℝ) (k : ℝ) : read (b (fun i => r i-k*s i)) = read (b r)-k • read (b s) := by
    have idn : b (fun i => r i-k*s i) = b r-k • b s := shiftedPotential r s k _
    rw [idn]
    exact ((nativeSmooth _ (breg r) e chart inside).hasFDerivAt.sub
      ((nativeSmooth _ (breg s) e chart inside).hasFDerivAt.const_smul k)).fderiv
  have slots (t : Fin 3) : read (fun y => Φ y (names t).castSucc) = ![E,u-c • E,v-d • E] t := by
    rw [rread]
    fin_cases t
    · change read (b (paidFirst (layout choices a) (.inr (j,0)))) = E
      rw [triple_zero]
    · change read (b (paidFirst (layout choices a) (.inr (j,1)))) = u-c • E
      rw [triple_left]
      exact shifted _ _ _
    · change read (b (paidFirst (layout choices a) (.inr (j,2)))) = v-d • E
      rw [triple_right]
      exact shifted _ _ _
  refine ⟨slots,good a j left right,rfl,?_⟩
  intro t z w
  exact congrArg (fun L : Eu n →L[ℝ] ℝ => L z * L w) (slots t)

end Pairs

section Elected

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)

private theorem selector_disjoint {J : Type*} [Fintype J] (K : J → Set M) (f : J → M → ℝ)
    (inc : ∀ t : Finset J, (⋂ j ∈ t, tsupport (f j))=∅ ↔ (⋂ j ∈ t, K j)=∅)
    (s t : J) (off : Disjoint (K s) (K t)) : Disjoint (tsupport (f s)) (tsupport (f t)) := by
  classical
  have empty : (⋂ j ∈ ({s,t} : Finset J), K j)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp off (mem_iInter₂.mp hx s (by simp)) (mem_iInter₂.mp hx t (by simp))
  apply Set.disjoint_left.mpr
  intro x hs ht
  apply eq_empty_iff_forall_notMem.mp ((inc {s,t}).mpr empty) x
  refine mem_iInter₂.mpr fun j hj => ?_
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact hs
  · simpa only [Finset.mem_singleton.mp hj] using ht

/-- A common interval on the actual D20 candidate. All receiver and
triple firsts below are derivatives of the same globally solved scalar
list. The pressure thresholds come from its previously elected window.
Each site uses its own original selector, funded primary and copy. -/
theorem elected_funded_firsts {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (Cdrop : ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Eu n)) (g : ContMDiffRiemannianMetric IM ∞ (Eu n) (TangentSpace IM : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (cut η : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor lo hi δ : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) w ρ sf θ sw K O cut η floor)
    (tubes : NestedBankTubes (intrinsicBankLoss (I:=IM) pos (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)))
      (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (cand : NativeFourierCandidate «D» Cdrop f₀ t b g ρ sf θ sw cut η lo hi C code z choices) :
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let base (x : M) (i : Fin («D».beforePulse+1)) := restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x
    ∃ a > (0:ℝ), ∀ ε ∈ Ioc 0 a,
      let Φ := solvedScalarFamily (nativeMeasuring «D») η base ε
      (∀ s p copy (e : OpenPartialHomeomorph M (Eu n)), e∈IsManifold.maximalAtlas IM ∞ M →
        ∀ x ∈ e.target, e.symm x ∈ tsupport (cut s) →
        let bank := fundedReceiver «D».name (retainedTerminalTarget «D» s)
        let j := receiverQuintGroup «D» s p copy
        let bp := CoupledQuint.bankPotential G bank
        let read (f : M → ℝ) := fderiv ℝ (f ∘ (e.symm : Eu n → M)) x
        let v := read (fun y => Φ y (retainedTerminalTarget «D» s))
        (Funding.measuring ε (receiverFiveNames «D» s p copy)).Firsts
          (fun i : Fin «D».beforePulse => read (fun y => Φ y i.castSucc)) v v
          (read (bp (CoupledQuint.publicCoefficient ((layout choices bank).quint j)))) 0
          (read (bp (CoupledQuint.privateCoefficient j 0))) (read (bp (CoupledQuint.privateCoefficient j 1)))) ∧
      ∀ bank j (h k : OldHarmonic) (e : OpenPartialHomeomorph M (Eu n)), e∈IsManifold.maximalAtlas IM ∞ M →
        ∀ x ∈ e.target, θ bank (e.symm x)=0 →
        let read (f : M → ℝ) := fderiv ℝ (f ∘ (e.symm : Eu n → M)) x
        let bp := CoupledQuint.bankPotential G bank
        let u := read (bp (publicFirst ((layout choices bank).left j)))
        let v := read (bp (publicFirst ((layout choices bank).right j)))
        (Funding.ordinary (h.val:ℝ) (k.val:ℝ) (choices.val.1 bank j) (choices.val.2 bank j)
          (pairThreeNames «D» bank j)).Firsts (fun i : Fin «D».beforePulse => read (fun y => Φ y i.castSucc)) u v
          ((h.val:ℝ) • u + (k.val:ℝ) • v) (read (bp (DirectedMasterFunding.donor j))) 0 0 := by
  intro raw G base
  have hrs (j : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (hf j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  have hG (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => hrs (.inl j))
  let oldEx (j : Edge (oldIncidence pos)) (x : M) := oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * raw (.inr (.inl j)) x
  let newEx (a : Fin 2) (j : PaidName (Quints n) (Triples n)) (x : M) := (z.masterScale a:ℝ) * raw (.inr (.inr (a,j))) x
  have oldSm (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (oldEx j) := contMDiff_const.mul (hrs _)
  have newSm (a j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (newEx a j) := contMDiff_const.mul (hrs _)
  have plate (s : RetainedSite n («D».beforePulse+1)) : ∀ᶠ y in 𝓝ˢ (tsupport (cut s)), η s y=1 :=
    mem_nhdsSet_iff_forall.mpr fun x hx => mem_interior_iff_mem_nhds.mp (sites.layout.selector_plateau s hx)
  have sep (s v : RetainedSite n («D».beforePulse+1)) (ne : s≠v) (eqc : paidSiteColor s=paidSiteColor v) :
      Disjoint (tsupport (η s)) (tsupport (η v)) :=
    selector_disjoint K η sites.layout.selector_incidence s v (sites.separate s v ne (paidSiteColor_injective_on_colors s v eqc))
  have zero := installed_receiver_zero pos «D».name raw w ρ sf θ sw K O cut η floor sites tubes
  obtain ⟨installed,_,_,_,paid,_⟩ := cand
  obtain ⟨a,ha,atCoupling⟩ := nativePaid_scalar_interval «D» z choices raw ρ sf θ cut η b g lo hi δ C _ (paid δ)
  refine ⟨a,ha,?_⟩
  intro ε he Φ
  obtain ⟨reg,solve,_⟩ := atCoupling ε he
  constructor
  · intro s p copy e chart x inside active
    exact (actualFive_firsts «D» choices z.actualShift G ρ oldEx θ newEx hG sites.layout.flag_smooth oldSm
      (fun a => (hθ a).1) (fun a x => ((hθ a).2 (mem_range_self x)).1) newSm η cut ε he.1
      sep plate Φ reg solve s p copy e chart x inside active (zero s (e.symm x) active)).2
  · intro bank j h k e chart x inside enabled
    exact (actualThree_firsts «D» choices installed.direction z.actualShift G ρ oldEx θ newEx hG
      (fun a => (hθ a).1) (fun a x => ((hθ a).2 (mem_range_self x)).1) newSm η ε Φ reg solve
      bank j h k e chart x inside enabled).2

end Elected

section Fourier

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)

/-- Place the same original material scalars under the elected integer
rows. Replacing the slow coordinates is essential for identifying a
differential; row separation alone is independent of these scalars.
All angular acceleration coefficients retain the supplied values. -/
def registeredTerminalFourier {W : Eu n → Type*} {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W :=
  withElectedRows {T with slow := fun x => masterSlowMap (fundedTorusAxis n) raw (inv x)}
    Sigma.fst (@firstPublic n) (@secondPublic n) Installation.MasterSeparationWindow.register z.oldRows z.elementary

private theorem extendRead {P J : Type*} [Fintype P] [Fintype J]
    (e : J ↪ P) (v : J → ℤ) (w : P → ℝ) :
    dotProduct (fun i => ((extendRegister e v i : ℤ) : ℝ)) w = ∑ j, (v j:ℝ)*w (e j) := by
  classical
  unfold dotProduct
  let S := Finset.univ.image e
  calc
    _ = ∑ i∈S, ((extendRegister e v i : ℤ) : ℝ)*w i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ out
      have absent : ¬∃ j, e j=i := by
        rintro ⟨j,rfl⟩
        exact out (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp [extendRegister,Function.partialInv,absent]
    _ = _ := by
      dsimp only [S]
      rw [Finset.sum_image (fun i _ j _ h => e.injective h)]
      simp only [extendRegister_apply]

private theorem bankPrimary_at {I₀ : Type*} (G : PhysicalVertices n I₀ → M → ℝ)
    (a : Fin 2) (p : Fin (count n) × Fin 3) (x : M) :
    CoupledQuint.bankPotential G a (CoupledQuint.publicCoefficient p) x =
      ![G (.inr (a,.inr (p.1,0))) x,G (.inr (a,.inr (p.1,1))) x,
        G (.inr (a,.inr (p.1,0))) x + G (.inr (a,.inr (p.1,1))) x] p.2 := by
  classical
  unfold CoupledQuint.bankPotential linearMaterialPotential
  rw [Fintype.sum_sum_type]
  simp only [CoupledQuint.publicCoefficient,zero_mul,Finset.sum_const_zero,zero_add,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · rcases p with ⟨g,j⟩
    fin_cases j <;> simp [inGroup,primary,Fin.sum_univ_two]
  · intro k _ diff
    simp [inGroup,Ne.symm diff]
  · simp

theorem registeredTerminalFourier_public {W : Eu n → Type*} {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M)
    (a : Fin 2) (p : Fin (count n) × Fin 3) :
    let F : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W := registeredTerminalFourier «D» T z raw inv
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    F.read (F.masterRow (⟨a,p.1⟩,p.2)) =
      CoupledQuint.bankPotential G a (CoupledQuint.publicCoefficient p) ∘ inv := by
  intro F G
  funext x
  let slow := masterSlowMap (fundedTorusAxis n) raw (inv x)
  let reg := Installation.MasterSeparationWindow.register (n:=n) a
  have coordinate (j : MasterRegister n) :
      slow (reg j) = raw (.inl (basicInput n (Fin «D».ordinaryCount) (RemainingRegister n) a j)) (inv x) := by
    change masterSlowMap (fundedTorusAxis n) raw (inv x) (Installation.MasterSeparationWindow.register a j) = _
    rw [← fundedTorusAxis_public]
    fin_cases a <;> simp [masterSlowMap,basicInput]
  have entry (i : Fin 2) :
      F.read (extendRegister reg (fun j => z.elementary a (.inr (p.1,i),j))) x =
        publicScalar (fundedTorusAxis n) z raw a p.1 i (inv x) := by
    change dotProduct (fun k => ((extendRegister reg (fun j => z.elementary a (.inr (p.1,i),j)) k : ℤ) : ℝ)) slow = _
    rw [extendRead,publicScalar_eq]
    simp only [coordinate]
  change F.read (F.masterRow (⟨a,p.1⟩,p.2)) x = CoupledQuint.bankPotential G a (CoupledQuint.publicCoefficient p) (inv x)
  rw [bankPrimary_at]
  rcases p with ⟨l,j⟩
  fin_cases j
  · exact entry 0
  · exact entry 1
  · change F.read (F.primaryU ⟨a,l⟩ + F.primaryV ⟨a,l⟩) x =
      publicScalar (fundedTorusAxis n) z raw a l 0 (inv x) + publicScalar (fundedTorusAxis n) z raw a l 1 (inv x)
    have sum : F.read (F.primaryU ⟨a,l⟩ + F.primaryV ⟨a,l⟩) x = F.read (F.primaryU ⟨a,l⟩) x + F.read (F.primaryV ⟨a,l⟩) x := by
      have h := (F.physicalReading 1 x).map_add (F.primaryU ⟨a,l⟩) (F.primaryV ⟨a,l⟩)
      change F.read (_+_) x / 1 = F.read _ x / 1 + F.read _ x / 1 at h
      simpa only [div_one] using h
    exact sum.trans (congrArg₂ (·+·) (entry 0) (entry 1))

end Fourier

section Angles

variable {n N d : ℕ} {Reg Lab : Type*}
local notation "Src" => Eu n

/-- At the sole active master-receiver harmonic, the angular first is
the derivative of that very master, in the terminal material chart. -/
theorem receiver_first_harmonic (p : MainPacket Reg Lab n d N) (i : Lab) (side : Bool) :
    p.eventPhase (.inr ((i,0),side)) = p.phase i := by
  funext x
  change p.slow x (TerminalFourierData.harmonicOrder 0 • p.row i) = p.slow x (p.row i)
  norm_num [TerminalFourierData.harmonicOrder]

def rightChannelSign (a : Fin 4) : ℤ := ![-1,1,-1,1] a

/-- The native angular differential includes the original two harmonic
orders and the actual difference/sum sign. Only the derivative of the
slow material scalar occurs; the radius belongs to the position. -/
theorem fundedPair_angularFirst (p : MainPacket Reg Lab n d N)
    (i j : Lab) (h k : Fin 2) (ch : Fin 4) (x : Src)
    (hi : DifferentiableAt ℝ (p.phase i) x) (hj : DifferentiableAt ℝ (p.phase j) x) :
    p.angularFirst (.inl (((i,h),(j,k)),ch)) x =
      (TerminalFourierData.harmonicOrder h : ℝ) • fderiv ℝ (p.phase i) x +
      ((rightChannelSign ch * TerminalFourierData.harmonicOrder k : ℤ):ℝ) • fderiv ℝ (p.phase j) x := by
  let a : ℝ := TerminalFourierData.harmonicOrder h
  let b : ℝ := (rightChannelSign ch * TerminalFourierData.harmonicOrder k : ℤ)
  have φ : p.eventPhase (.inl (((i,h),(j,k)),ch)) = a • p.phase i + b • p.phase j := by
    funext y
    change p.slow y (![TerminalFourierData.harmonicOrder h • p.row i - TerminalFourierData.harmonicOrder k • p.row j,
      TerminalFourierData.harmonicOrder h • p.row i + TerminalFourierData.harmonicOrder k • p.row j,
      TerminalFourierData.harmonicOrder h • p.row i - TerminalFourierData.harmonicOrder k • p.row j,
      TerminalFourierData.harmonicOrder h • p.row i + TerminalFourierData.harmonicOrder k • p.row j] ch) = _
    have scaled (r : ℤ) (l : Lab) :
        p.slow y ((r : Reg → ℤ) * p.row l) = (r : ℝ) * p.slow y (p.row l) := by
      simpa only [zsmul_eq_mul] using
        (show p.slow y (r • p.row l) = r • p.slow y (p.row l) by rw [map_zsmul])
    fin_cases ch <;> simp [a,b,rightChannelSign,MainPacket.phase,Pi.smul_apply,zsmul_eq_mul,sub_eq_add_neg,scaled]
  change fderiv ℝ (p.eventPhase _) x = _
  rw [φ]
  exact ((hi.hasFDerivAt.const_smul a).add (hj.hasFDerivAt.const_smul b)).fderiv

end Angles

section Invoice

open Incidence.ActualCopies

variable {n N : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Src" => Eu n
local notation "BankGroup" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

variable {O : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

abbrev nativeSiteMenu (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site Src)
    (cut : Site → M → ℝ) (inv : Src → M) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (V : Ax → Fin (colors n) → ℝ) :=
  SiteCodeMenu.fromCode base (retainedTerminalTarget «D») (fun s => cut s ∘ inv) (fundedReceiver «D».name) C V

variable {four : SlowDebit.FourPartData O (OldLabel n) (Fin («D».beforePulse+1))
  (PublicMode n) (RetainedSite n («D».beforePulse+1)) (EuclideanSpace ℝ (Fin n))}

def invoicePrimary (a : MasterEntry four) : Primary (count n) :=
  primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2)

def invoiceCopyGroup (a : MasterEntry four) : BankGroup :=
  (fundedReceiver «D».name (retainedTerminalTarget «D» a.2.1.val),.inl (invoicePrimary «D» a,paidSiteColor a.2.1.val))

def invoicePrivate (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (a : MasterEntry four)
    (copy slot : Fin 2) : M → ℝ :=
  CoupledQuint.bankPotential G (invoiceCopyGroup «D» a).1
    (CoupledQuint.privateCoefficient (receiverQuintGroup «D» a.2.1.val (invoicePrimary «D» a) copy) slot)

/-- Restrict the invoice to receiver events. Both copies use one common
partition for their original group. Every individual payer is an
earlier stage of this particular inventory. -/
def fundedReceiverPlan (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ)
    (inv : Src → M) (ε : ℝ) (ψ : BankGroup → Fin 2 → M → ℝ) :
    CopyPlan (MainPacket.ReceiverEvent (Label four) N) (Fin «D».beforePulse) (Fin 2) n where
  scheme o c := match o.1.1 with
    | .inl _ => .unused
    | .inr a => .measuring ε (receiverFiveNames «D» a.2.1.val (invoicePrimary «D» a) c)
  partition o c := match o.1.1 with
    | .inl _ => 0
    | .inr a => ψ (invoiceCopyGroup «D» a) c ∘ inv
  shiftFirst _ _ _ := 0
  baseFirst o c := match o.1.1 with
    | .inl _ => 0
    | .inr a => fderiv ℝ (invoicePrivate «D» G a c 0 ∘ inv)
  stepFirst o c := match o.1.1 with
    | .inl _ => 0
    | .inr a => fderiv ℝ (invoicePrivate «D» G a c 1 ∘ inv)

/-- Complete the receiver restriction into the actual single sum over
pairs and receivers. The pair plan retains all its original labels and
copies. -/
def attachFundedReceivers {L : Type*}
    (pairs : CopyPlan (MainPacket.PairEvent L) (Fin «D».beforePulse) (Fin 2) n)
    (recvs : CopyPlan (MainPacket.ReceiverEvent L N) (Fin «D».beforePulse) (Fin 2) n) :
    CopyPlan (MainPacket.Event L N) (Fin «D».beforePulse) (Fin 2) n where
  scheme := Sum.elim pairs.scheme recvs.scheme
  partition := Sum.elim pairs.partition recvs.partition
  shiftFirst := Sum.elim pairs.shiftFirst recvs.shiftFirst
  baseFirst := Sum.elim pairs.baseFirst recvs.baseFirst
  stepFirst := Sum.elim pairs.stepFirst recvs.stepFirst

/-- Every contributing receiver has a determined site, physical row,
owner, first harmonic and cosine channel. This follows from the mask,
the code and acceleration slots of the same position packet. -/
theorem nonzero_receiver_invoice
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Src W)
    (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site Src)
    (cut : Site → M → ℝ) (inv : Src → M) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (V : Ax → Fin (colors n) → ℝ) (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength : Ax → Src → ℝ) :
    let data := nativeSiteMenu «D» base cut inv C V
    let p := carriedMainPacket T data L id
    let size := receivingScale data (fun i x => terminalNamedAxis (L x) i) strength
    ∀ (o : MainPacket.ReceiverEvent (Label data) N) x, p.amplitude size (.inr o) x ≠ 0 →
      ∃ a : MasterEntry data, o=((.inr a,0),false) ∧
        retainedTerminalTarget «D» a.2.1.val=a.1.val ∧
        fundedReceiver «D».name a.1.val=a.2.2.1.val.1 ∧ inv x ∈ tsupport (cut a.2.1.val) := by
  classical
  intro data p size o x nonzero
  rcases o with ⟨⟨r,h⟩,side⟩
  cases r with
  | inl j =>
    exfalso
    apply nonzero
    simp [MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,size,receivingScale]
  | inr a =>
    have noInvoice (hbad : h≠0 ∨ side=true ∨ data.code a.1 a.2.2.1=0 ∨ data.cutoff a.2.1 x=0) : False := by
      apply nonzero
      rcases hbad with hz|hs|hc|hz
      · cases side <;> simp [MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,p,carriedMainPacket,packet,hz]
      · subst side
        simp [MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,p,carriedMainPacket,packet]
      · cases side <;> simp [MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,p,carriedMainPacket,packet,hc]
      · cases side <;> simp [MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,p,carriedMainPacket,packet,hz]
    have h0 : h=0 := by
      by_contra hn
      exact noInvoice (Or.inl hn)
    have side0 : side=false := by
      cases side with
      | false => rfl
      | true => exact (noInvoice (Or.inr (Or.inl rfl))).elim
    have nonzeroCode : data.code a.1 a.2.2.1≠0 := fun hz => noInvoice (Or.inr (Or.inr (Or.inl hz)))
    have nz : data.cutoff a.2.1 x ≠ 0 := fun hz => noInvoice (Or.inr (Or.inr (Or.inr hz)))
    have site := (retained_site_of_fromCode «D» base (fun s => cut s ∘ inv) C V _ _).mp a.2.1.property
    have owner : fundedReceiver «D».name a.1.val = a.2.2.1.val.1 := by
      by_contra neq
      exact nonzeroCode (by simp [data,nativeSiteMenu,SiteCodeMenu.fromCode,SiteCodeMenu.bind,neq])
    exact ⟨a,by rw [h0,side0],site,owner,subset_tsupport _ nz⟩

/-- Read the active public master of the installed primitive against the
original integer coordinates. The value identity holds on the complete
material domain before differentiating at the retained site. -/
theorem invoice_public_phase {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Src W) (z : NativeInteger n pos Nmin)
    (raw : «D».Inputs → M → ℝ) (inv : Src → M)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) (a : MasterEntry four) :
    let F := registeredTerminalFourier «D» T z raw inv
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    (carriedMainPacket F four L id).phase (.inr a) =
      CoupledQuint.bankPotential G a.2.2.1.val.1 (CoupledQuint.publicCoefficient ((primaryEquiv (count n)).symm (invoicePrimary «D» a))) ∘ inv := by
  intro F G
  funext x
  change F.read _ x / 1 = _
  rw [div_one]
  change F.read (F.masterRow (a.2.2.1.val,a.2.2.2)) x = _
  have modeEta (q : PublicMode n) : (⟨q.1,q.2⟩ : PublicMode n) = q := by
    cases q
    rfl
  simpa only [F,G,invoicePrimary,Equiv.symm_apply_apply,modeEta] using
    congrFun (registeredTerminalFourier_public «D» T z raw inv a.2.2.1.val.1 (a.2.2.1.val.2,a.2.2.2)) x

/-- The actual receiver clause of `Window.Valid.measured`. The antecedent
is the literal nonzero physical invoice. Its support and owner are
deduced from that invoice, and the public angular derivative is computed
from its actual integer row. Only the five measured equations for an
individual site from `elected_funded_firsts` enter. -/
theorem receiverPlan_firsts_of_elected {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Src W) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site Src)
    (cut : Site → M → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Ax → Fin (colors n) → ℝ)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength : Ax → Src → ℝ) (ε : ℝ) (Φ : M → Ax → ℝ) (inv : Src → M)
    (ψ : BankGroup → Fin 2 → M → ℝ) (x : Src) :
    let F := registeredTerminalFourier «D» T z raw inv
    let data := nativeSiteMenu «D» base cut inv C V
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let p := carriedMainPacket F data L id
    let plan := fundedReceiverPlan (N:=N) (four:=data) «D» G inv ε ψ
    let size := receivingScale data (fun i y => terminalNamedAxis (L y) i) strength
    let read (f : M → ℝ) := fderiv ℝ (f ∘ inv) x
    let first := receivingFirst data (fun i => fderiv ℝ ((fun y => Φ y i) ∘ inv))
    (∀ s prim copy, inv x ∈ tsupport (cut s) →
      let bank := fundedReceiver «D».name (retainedTerminalTarget «D» s)
      let j := receiverQuintGroup «D» s prim copy
      let bp := CoupledQuint.bankPotential G bank
      let v := read (fun y => Φ y (retainedTerminalTarget «D» s))
      (Funding.measuring ε (receiverFiveNames «D» s prim copy)).Firsts
        (fun i : Fin «D».beforePulse => read (fun y => Φ y i.castSucc)) v v
        (read (bp (CoupledQuint.publicCoefficient ((layout choices bank).quint j)))) 0
        (read (bp (CoupledQuint.privateCoefficient j 0))) (read (bp (CoupledQuint.privateCoefficient j 1)))) →
    ∀ o copy, plan.partition o copy x * p.amplitude size (.inr o) x ≠ 0 →
      (plan.scheme o copy).Firsts (fun i : Fin «D».beforePulse => read (fun y => Φ y i.castSucc))
        (p.firstLeft first (.inr o) x) (p.firstRight first (.inr o) x) (p.angularFirst (.inr o) x)
        (plan.shiftFirst o copy x) (plan.baseFirst o copy x) (plan.stepFirst o copy x) := by
  intro F data G p plan size read first paid o copy charged
  obtain ⟨a,rfl,site,owner,supp⟩ := nonzero_receiver_invoice «D» F base cut inv C V L strength o x (fun hz => charged (by rw [hz,mul_zero]))
  let bank := fundedReceiver «D».name (retainedTerminalTarget «D» a.2.1.val)
  let prim := invoicePrimary «D» a
  let j := receiverQuintGroup «D» a.2.1.val prim copy
  have bankEq : bank = a.2.2.1.val.1 := by dsimp [bank]; rw [site,owner]
  have primEq : (layout choices bank).quint j = (primaryEquiv (count n)).symm prim := rfl
  have angle : p.angularFirst (.inr ((.inr a,0),false)) x =
      read (CoupledQuint.bankPotential G bank (CoupledQuint.publicCoefficient ((layout choices bank).quint j))) := by
    change fderiv ℝ (p.eventPhase _) x = _
    rw [receiver_first_harmonic,invoice_public_phase «D» T z raw inv L a,primEq,bankEq]
  have out := paid a.2.1.val prim copy supp
  dsimp only at out
  rw [angle]
  change (Funding.measuring ε (receiverFiveNames «D» a.2.1.val prim copy)).Firsts _
    (read (fun y => Φ y a.1.val)) (read (fun y => Φ y a.1.val)) _ 0
    (read (invoicePrivate «D» G a copy 0)) (read (invoicePrivate «D» G a copy 1))
  have recv : read (fun y => Φ y a.1.val) =
      read (fun y => Φ y (retainedTerminalTarget «D» a.2.1.val)) :=
    congrArg (fun t : Ax => read (fun y => Φ y t)) site.symm
  rw [recv]
  exact out

end Invoice

section Copies

open Incidence.ActualCopies

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "BankGroup" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

theorem receiverFiveNames_copyOf (s : Site) (p : Primary (count n)) (b : Fin 2) (t : Fin 5) :
    copyOf («D».name (receiverFiveNames «D» s p b t).castSucc) =
      some ((fundedReceiver «D».name (retainedTerminalTarget «D» s),.inl (p,paidSiteColor s)),b) := by
  simp only [receiverFiveNames, bankPayer_cast, Equiv.apply_symm_apply] <;> rfl

theorem pairThreeNames_copyOf (a : Fin 2) (j : PairIndex (count n)) (b : Fin 2) (t : Fin 3) :
    copyOf («D».name (pairThreeNames «D» a (j,b) t).castSucc) = some (((a,.inr j) : BankGroup),b) := by
  simp only [pairThreeNames, bankPayer_cast, Equiv.apply_symm_apply] <;> rfl

/-- One genuine copy partition works simultaneously for every member
of both kinds of payment. Each payer's actual strength gives the full
constant after the two-copy sum. Its differential annihilates the
allocated term on its own copy. -/
theorem paidCopies_strength (K : Site → Set M) (cut η : Site → M → ℝ)
    (closedCopies : ClosedCopyPrograms «D».name K cut η) :
    let W := fun s => tsupport (η s)
    let R := typeSites W upperSiteLabel (fundedReceiver «D».name)
    ∃ ψ : (g : BankGroup) → SmoothPartitionOfUnity (Fin 2) IM M (R g.1),
      (∀ g, (ψ g).IsSubordinate (goodCopy W upperSiteLabel «D».name g)) ∧
      (∀ (s : Site) (p : Primary (count n)),
        let g : BankGroup := (fundedReceiver «D».name (retainedTerminalTarget «D» s),.inl (p,paidSiteColor s))
        ∀ (f : M → ℝ), ContMDiff IM 𝓘(ℝ,ℝ) ∞ f → support f ⊆ R g.1 →
          ∀ (t : Fin 5) (A : ℝ),
          (∀ x, ∑ b, donorStrength η upperSiteLabel A (receiverFiveNames «D» s p b t).castSucc x •
            (ψ g b x • f x) = A • f x) ∧
          ∀ b x, (mvfderiv IM (donorStrength η upperSiteLabel A (receiverFiveNames «D» s p b t).castSucc) x).smulRight
            (ψ g b x • f x) = 0) ∧
      ∀ (a : Fin 2) (j : PairIndex (count n)),
        let g : BankGroup := (a,.inr j)
        ∀ (f : M → ℝ), ContMDiff IM 𝓘(ℝ,ℝ) ∞ f → support f ⊆ R a →
          ∀ (t : Fin 3) (A : ℝ),
          (∀ x, ∑ b, donorStrength η upperSiteLabel A (pairThreeNames «D» a (j,b) t).castSucc x •
            (ψ g b x • f x) = A • f x) ∧
          ∀ b x, (mvfderiv IM (donorStrength η upperSiteLabel A (pairThreeNames «D» a (j,b) t).castSucc) x).smulRight
            (ψ g b x • f x) = 0 := by
  intro W R
  obtain ⟨ψ,hψ⟩ := ClosedCopyPrograms.partitions (I:=IM) «D».name K cut η closedCopies
  refine ⟨ψ,fun g => (hψ g).1,?_,?_⟩
  · intro s p g f smooth supported t A
    exact ((hψ g).2 f smooth supported).2.2 (fun b => (receiverFiveNames «D» s p b t).castSucc)
      (fun b => receiverFiveNames_copyOf «D» s p b t) A
  · intro a j g f smooth supported t A
    exact ((hψ g).2 f smooth supported).2.2 (fun b => (pairThreeNames «D» a (j,b) t).castSucc)
      (fun b => pairThreeNames_copyOf «D» a j b t) A

end Copies

section Physical

open Incidence.ActualCopies

variable {n N : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Src" => Eu n
local notation "BankGroup" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- The early copy partition and common material coupling interval are
chosen before the terminal chart, carried reference fiber, accelerations,
strengths and physical point. Every active receiver of the actual
integer packet then satisfies the complete first-order payment test at
both of its original copies. The pulse is among its possible receivers,
and every one of its five payers belongs to the earlier part. -/
theorem elected_terminal_receiver_payments {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (Cdrop : ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ Src) (g : ContMDiffRiemannianMetric IM ∞ Src (TangentSpace IM : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : Site → Set M) (cut η : Site → M → ℝ)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor lo hi δ : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) w ρ sf θ sw K O cut η floor)
    (tubes : NestedBankTubes (intrinsicBankLoss (I:=IM) pos (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)))
      (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (cand : NativeFourierCandidate «D» Cdrop f₀ t b g ρ sf θ sw cut η lo hi C code z choices)
    (closedCopies : ClosedCopyPrograms «D».name K cut η) :
    let R := typeSites (fun s => tsupport (η s)) upperSiteLabel (fundedReceiver «D».name)
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let base (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x
    ∃ ψ : (g : BankGroup) → SmoothPartitionOfUnity (Fin 2) IM M (R g.1),
      (∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (η s)) upperSiteLabel «D».name g)) ∧
      ∃ a > (0:ℝ), ∀ ε ∈ Ioc 0 a,
        let Φ := solvedScalarFamily (nativeMeasuring «D») η base ε
        ∀ {Ord : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
          [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
          (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Src W)
          (data : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site Src)
          (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
          (strength : Ax → Src → ℝ) (e : OpenPartialHomeomorph M Src), e∈IsManifold.maximalAtlas IM ∞ M →
          let inv := (e.symm : Src → M)
          let F := registeredTerminalFourier «D» T z raw inv
          let V := restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)
          let four := nativeSiteMenu «D» data cut inv C V
          let recvs := fundedReceiverPlan (N:=N) (four:=four) «D» G inv ε (fun g c y => ψ g c y)
          ∀ (pairs : CopyPlan (MainPacket.PairEvent (Label four)) (Fin «D».beforePulse) (Fin 2) n)
            (physical : Src → Eu N) (initial : Window (Register n) (Label four) (Fin «D».beforePulse) (Fin 2) n N N)
            (price : (attachFundedReceivers «D» pairs recvs).Entry → ℝ)
            (width : (attachFundedReceivers «D» pairs recvs).Entry → Installation.TerminalMetricBudget.Scale),
            let v := carriedTerminalWindow F four L id id (fun i => (fun u => Φ u i) ∘ inv) strength physical
              {initial with plan:=attachFundedReceivers «D» pairs recvs,amplitudePrice:=price,amplitudeWidth:=width}
            ∀ y ∈ v.domain, v.point y ∈ e.target → ∀ o copy,
              v.plan.partition (.inr o) copy (v.point y) * v.main.amplitude v.receiverSize (.inr o) (v.point y) ≠ 0 →
              (v.plan.scheme (.inr o) copy).Firsts (fun i => v.donorFirst i (v.point y))
                (v.main.firstLeft v.receiverFirst (.inr o) (v.point y)) (v.main.firstRight v.receiverFirst (.inr o) (v.point y))
                (v.main.angularFirst (.inr o) (v.point y)) (v.plan.shiftFirst (.inr o) copy (v.point y))
                (v.plan.baseFirst (.inr o) copy (v.point y)) (v.plan.stepFirst (.inr o) copy (v.point y)) := by
  intro R raw G base
  obtain ⟨ψ,sub,_,_⟩ := paidCopies_strength «D» K cut η closedCopies
  obtain ⟨a,ha,hpaid⟩ := elected_funded_firsts «D» z choices Cdrop f₀ hf t b g ρ sf θ sw K O cut η w
    floor lo hi δ sites tubes hθ code C cand
  refine ⟨ψ,sub,a,ha,?_⟩
  intro ε inside Φ Ord W nW iW cW T data L strength e chart inv F V four recvs pairs physical initial price width v y _ target
  apply receiverPlan_firsts_of_elected «D» T z choices raw data cut C V L strength ε Φ inv (fun g c u => ψ g c u) (v.point y)
  intro s prim copy supp
  exact (hpaid ε inside).1 s prim copy e chart (v.point y) target supp

end Physical

end CriticalEmbedding.Endpoint
