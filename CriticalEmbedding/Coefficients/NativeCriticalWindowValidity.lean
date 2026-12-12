import CriticalEmbedding.Coefficients.NativeExplicitWindowValidity
import CriticalEmbedding.Coefficients.NativePrefixChartTransport

/-! Price and install the funded terminal window in the original target
coordinates. Both coordinate indices of the invoice move by the same
finite-index identification. The cutoff support is observed in its
entirety, at any chosen chart center and positive terminal width. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint
open Function Set Filter Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.NativeCircleJets
open Installation.TerminalShapeBudget Installation.FirstJetClass Installation.PolarGap Installation.DonorGramJets
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 CriticalEmbedding.NewBatch06 Correction.Phase1
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private abbrev OldWidth := {r : ℝ // 0<r}
open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation.ElectedHarmonics Stress Matrix
open scoped AtlasParameterInstances

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

universe uOrd

private theorem fundedAffinePreimages {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (center : E) (r : ℝ) {K U : Set E} (opened : IsOpen U) (seen : K ⊆ U) :
    let coord := fun y : E => center + r • y
    IsOpen (coord ⁻¹' U) ∧ (coord ⁻¹' K) ⊆ (coord ⁻¹' U) ∧
      MapsTo coord (coord ⁻¹' U) U ∧ MapsTo coord (coord ⁻¹' K) K := by
  intro coord
  have affine : Continuous (fun y : E => center + r • y) :=
    continuous_const.add (continuous_id.const_smul r)
  exact ⟨opened.preimage affine, fun _ h => seen h, fun _ h => h, fun _ h => h⟩

-- Keep the whole response as a single argument while the prices move
-- from the original graph to the indexed one.
private abbrev fundedPriceOffer {Lab : Type*}
    (P : (Lab → ℝ) → ℝ → (Lab → ℝ) → Prop) : Prop :=
  ∃ coef : Lab → ℝ, (∀ i, 0 < coef i) ∧
    ∃ proj : ℝ, 0 < proj ∧ ∃ mask : Lab → ℝ, P coef proj mask

set_option autoImplicit false in
private theorem transferFundedPrices {Lab : Type*}
    {P Q : (Lab → ℝ) → ℝ → (Lab → ℝ) → Prop}
    (offer : fundedPriceOffer P)
    (transfer : ∀ coef proj mask, P coef proj mask → Q coef proj mask) :
    fundedPriceOffer Q :=
  Exists.elim offer fun coef hc => hc.2.elim fun proj hp => hp.2.elim fun mask h =>
    ⟨coef, hc.1, proj, hp.1, mask, transfer coef proj mask h⟩

section
variable {n : ℕ}

/-- Place the numerical price data on the chosen observation set. The
carried terminal window installs all geometric fields from the actual
finite table and the last map. -/
def fundedChartWindow {Reg Lab Donor Copy : Type*} {N : ℕ}
    (plan : CopyPlan (MainPacket.Event Lab N) Donor Copy n)
    (center : Eu n) (radius : OldWidth) (U K : Set (Eu n))
    (amplitude ratio held cap C : ℝ)
    (main : PacketPrices Lab) (tangent : PacketPrices (MainPacket.Event Lab N))
    (coef : Lab → ℝ) (fund : plan.Entry → ℝ) (pulse : OldWidth) (J : ℕ) :
    Window Reg Lab Donor Copy n N N where
  main := {slow := 0, row := 0, mask := 0, transport := 0, accel := 0}
  plan := plan
  receiverSize := 0
  receiverFirst := 0
  donorPhase := 0
  donorColumn := 0
  donorStrength := 0
  lift := 0
  old := 0
  center := center
  scale := radius
  domain := (fun y => center+(radius:ℝ) • y) ⁻¹' U
  observations := (fun y => center+(radius:ℝ) • y) ⁻¹' K
  μ := amplitude
  C := held
  t := ratio
  eOld := cap
  oldPrice := C
  mainPrices := main
  tangentPrices := tangent
  columnPrice := fun _ => C
  donorError := fun _ => (2:ℝ)^J*C
  coeffPrice := fun i => coef i.1*main.mask i.1*main.accel i.1
  mainError := fun i => (2:ℝ)^J*main.transport i.1
  amplitudePrice := fund
  amplitudeWidth := fun _ => pulse
end

-- The two final jet hypotheses use the same window as the conclusion.
private abbrev fundedChartTail {Reg Ord Res Ax Mode Site : Type*} {n m N : ℕ}
    (four : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (Label four) (Fin m) (Fin 2) n N N)
    (J : ℕ) (K U : Set (Eu n)) (rp : OldWidth)
    (mask coef : Label four → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥four.residual → Bool × Fin 2 → ℝ)
    (cov initial : MainPacket.Event (Label four) N → ℝ)
    (read : ↥four.residual → Bool × Fin 2 → Eu n → Eu N) : Prop :=
  (∀ (i : ↥four.residual) (c : Bool × Fin 2), JetBudget (J+1) rp U (w.point '' w.observations)
    (read i c) (slots i c)) →
  (∀ o, JetBudget (J+1) rp U (w.point '' w.observations)
    (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o) (cov o)) →
  w.Valid J K U initial ∧
    (explicitWindowPrices four J m N mask coef proj C inversePrice slots cov).Covers w

-- The split, physical graph and harmonic readings all use the same
-- coordinate change. Keep each cast visible until the dimension is fixed.
set_option autoImplicit false in
private abbrev fundedChartResponse
    {n d m k N : ℕ} {M Reg Ord Res Mode Site Src : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    (room : d+(m+1)=N)
    (data : Recipe M m k) (strength : ℝ) (P : M → Eu d)
    (weak : Fin k → M → Eu d) (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (K U : Set (Eu n))
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label four) N) (Fin m) (Fin 2) n)
    (J : ℕ) (B a C : ℝ)
    (table : Src → TerminalFourierData Reg Res Mode (Eu n)
      (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (fund : plan.Entry → ℝ) : Prop :=
    let inv := (e.symm : Eu n → M)
    fundedPriceOffer (Lab:=Label four) fun coef proj mask =>
    ∀ (slots : ↥four.residual → Bool × Fin 2 → ℝ) (cov initial : MainPacket.Event (Label four) N → ℝ)
      (u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
      (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
      (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x)) (door : ProjectionDoor (n:=n) P u)
      (source : Src) (r : Fin m → OldWidth)
      (rp : OldWidth) (slope cap : ℝ), (rp:ℝ)≤1 → 0<slope →
      let T := table source
      let cols := actualGraphColumns data P u b δ hi door weak hn
      let F := Reference.referenceGraph u b δ
      let heights := fun i => slope*(r i:ℝ)
      let μp := slope*(rp:ℝ)
      let st := realize (n:=n) data cols F r heights rp μp
      let ctr := data.inChart e
      let bank := cols.inChart e
      let pre := ordinaryPrefix (n:=n) ctr bank (F ∘ inv) r heights m
      let post := pulseStep (n:=n) ctr bank pre rp μp
      ∀ doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F,
        PrefixChartReadings data cols F e U J r rp heights μp slope B a C cap →
        let L := fun x => (HistoryCoordinates.blockIndexIsometry room).toLinearIsometry.comp
          (realizedTerminalSplit data P u b δ hu hb hi door weak hn hw unit r heights rp μp doors (inv x))
        let physical := fun x => HistoryCoordinates.blockIndexIsometry room ((st (m+1)).F (inv x))
        let phase := terminalHistoryPhase data inv
        let size : Fin (m+1) → Eu n → ℝ := terminalHistoryStrength data cols (st m) rp inv
        let main := carriedMainPacket T four L id
        let charges := plan.slowCharge (main.amplitude (receivingScale four (fun i x => terminalNamedAxis (L x) i) size))
        (∀ i : plan.Entry, JetBudget (J+1) rp U K (charges i) (fund i)) →
        (∀ i : plan.Entry,∀ x∈K,|charges i x| ≤ initial i.1) →
          ∀ (center : Eu n) (radius : OldWidth),
            (∀ i : plan.Entry,(radius:ℝ)/(rp:ℝ)≤(1+fund i)⁻¹) →
            (radius:ℝ)≤rp → (radius:ℝ)≤1 → slope*(radius:ℝ)≤1 →
            let a' := (ordinaryReserves B a (m+1)).2
            let inversePrice := 2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a'^2)⁻¹ (2 ^ (J+1) * (C : ℝ) ^ 2) (J+1)
            let mprice := nativeMainPrices four rp mask slots C proj J N m
            let base : Window Reg (Label four) (Fin m) (Fin 2) n N N :=
              fundedChartWindow (n := n) (N := N) (Reg := Reg) (Lab := Label four)
                (Donor := Fin m) (Copy := Fin 2) plan center radius U K
                (slope*(radius:ℝ)) ((radius:ℝ)/(rp:ℝ)) strength cap C mprice
                (nativeTangentPrices (n:=n) rp cov inversePrice) coef fund rp J
            let w := withNativeTangentLift (carriedTerminalWindow T four L id id phase size physical base)
            fundedChartTail (m:=m) (N:=N) four w J K U rp mask coef proj C inversePrice slots cov initial
              (fun i c y => HistoryCoordinates.blockIndexIsometry room
                (post.read (fun x => graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x))
                  (if c.1 then T.sinAccel i x c.2 else T.cosAccel i x c.2)) y))

-- Package the source chart separately, so its local fields are closed
-- before the equality of target dimensions is used.
set_option autoImplicit false in
private abbrev fundedOriginalOffer
    {n d m k : ℕ} {M Reg Ord Res Mode Site Src : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    (data : Recipe M m k) (strength : ℝ) (P : M → Eu d)
    (weak : Fin k → M → Eu d) (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (K U : Set (Eu n))
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plans : ∀ p : ℕ, CopyPlan (MainPacket.Event (Label four) p) (Fin m) (Fin 2) n)
    (J : ℕ) (B a C : ℝ)
    (table : Src → TerminalFourierData Reg Res Mode (Eu n)
      (fun x => normalSpace (I:=IM n) P (e.symm x))) : Prop :=
  let inv := (e.symm : Eu n → M)
  let N := d+(m+1)
  let plan := plans N
  ∀ fund : plan.Entry → ℝ, (∀ a, 0<fund a) →
  fundedPriceOffer (Lab:=Label four) fun coef proj mask =>
  ∀ (slots : ↥four.residual → Bool × Fin 2 → ℝ) (cov initial : MainPacket.Event (Label four) N → ℝ)
    (u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x)) (door : ProjectionDoor (n:=n) P u)
    (source : Src) (r : Fin m → OldWidth)
    (rp : OldWidth) (slope cap : ℝ), (rp:ℝ)≤1 → 0<slope →
    let T := table source
    let cols := actualGraphColumns data P u b δ hi door weak hn
    let F := Reference.referenceGraph u b δ
    let heights := fun i => slope*(r i:ℝ)
    let μp := slope*(rp:ℝ)
    let st := realize (n:=n) data cols F r heights rp μp
    let ctr := data.inChart e
    let bank := cols.inChart e
    let pre := ordinaryPrefix (n:=n) ctr bank (F ∘ inv) r heights m
    let post := pulseStep (n:=n) ctr bank pre rp μp
    let menu := ordinaryInventory bank (fun j x => ctr.weight j x • bank.weak j x)
    ∀ doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F,
      (st m).InChart pre e U → (st (m+1)).InChart post e U →
      ContDiffOn ℝ ∞ pre.F U → ContDiffOn ℝ ∞ post.F U →
      JetBudget (J+1) rp U U (PulseStageMetricBudget.oldError post.F slope (pulseFittedArray ctr bank pre rp μp)) cap →
      WeightedJetBound (J+2) rp U (fderiv ℝ post.F) C →
      (∀ x∈U, fderiv ℝ post.F x∈firstJets (ordinaryReserves B a (m+1)).1
        (ordinaryReserves B a (m+1)).2) →
      (∀ j, ContDiffOn ℝ ∞ (post.read (menu j)) U ∧ WeightedJetBound (J+1) rp U (post.read (menu j)) C ∧
        ∀ x∈U, post.read (menu j) x∈firstJetNormal (fderiv ℝ post.F x)) →
      let L := fun x => realizedTerminalSplit data P u b δ hu hb hi door weak hn hw unit r heights rp μp doors (inv x)
      let physical := (st (m+1)).F ∘ inv
      let phase := terminalHistoryPhase data inv
      let size : Fin (m+1) → Eu n → ℝ := terminalHistoryStrength data cols (st m) rp inv
      let main := carriedMainPacket T four L id
      let charges := plan.slowCharge (main.amplitude (receivingScale four (fun i x => terminalNamedAxis (L x) i) size))
      (∀ i : plan.Entry, JetBudget (J+1) rp U K (charges i) (fund i)) →
      (∀ i : plan.Entry,∀ x∈K,|charges i x| ≤ initial i.1) →
        ∀ start : Window Reg (Label four) (Fin m) (Fin 2) n N N,
          (∀ i : plan.Entry,(start.scale:ℝ)/(rp:ℝ)≤(1+fund i)⁻¹) →
          (start.scale:ℝ)≤rp → (start.scale:ℝ)≤1 → slope*(start.scale:ℝ)≤1 →
          IsOpen start.domain → start.observations⊆start.domain → MapsTo start.point start.domain U →
          MapsTo start.point start.observations K →
          let a' := (ordinaryReserves B a (m+1)).2
          let inversePrice := 2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a'^2)⁻¹ (2 ^ (J+1) * (C : ℝ) ^ 2) (J+1)
          let mprice := nativeMainPrices four rp mask slots C proj J N m
          let base : Window Reg (Label four) (Fin m) (Fin 2) n N N := { start with
            plan := plan
            mainPrices := mprice
            tangentPrices := nativeTangentPrices (n:=n) rp cov inversePrice
            C := strength
            t := (start.scale:ℝ)/(rp:ℝ)
            μ := slope*(start.scale:ℝ)
            eOld := cap
            oldPrice := C
            columnPrice := fun _ => C
            coeffPrice := fun i => coef i.1*mprice.mask i.1*mprice.accel i.1
            mainError := fun i => (2:ℝ)^J*mprice.transport i.1
            donorError := fun _ => (2:ℝ)^J*C
            amplitudePrice := fund
            amplitudeWidth := fun _ => rp }
          let w := withNativeTangentLift (carriedTerminalWindow T four L id id phase size physical base)
          fundedChartTail (m:=m) (N:=N) four w J K U rp mask coef proj C inversePrice slots cov initial
            (fun i c => post.read (fun x => graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x))
              (if c.1 then T.sinAccel i x c.2 else T.cosAccel i x c.2)))

-- Move the target only after the response for the original dimension
-- has been proved. The motive depends on the dimension and its witness.
private theorem moveFundedResponse {a b : ℕ} (h : a = b)
    (R : ∀ n : ℕ, a = n → Prop) (base : R a rfl) : R b h := by
  cases h
  exact base

-- A family of plans permits substitution of the target dimension before
-- specializing to the native invoice. The price selection is uniform in
-- the later chart center, radius, graph and registered Fourier table.
set_option autoImplicit false in
set_option cleanup.letToHave false in
set_option Elab.async false in
private theorem fundedChartSpecialize
    {n d m k : ℕ} {M Reg Ord Res Mode Site Src : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    {p : ℕ} (room : d+(m+1)=p)
    (data : Recipe M m k) (strength : ℝ) (P : M → Eu d)
    (weak : Fin k → M → Eu d) (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (K U : Set (Eu n)) (opened : IsOpen U) (seen : K⊆U)
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plans : ∀ p : ℕ, CopyPlan (MainPacket.Event (Label four) p) (Fin m) (Fin 2) n)
    (J : ℕ) (B a C : ℝ)
    (table : Src → TerminalFourierData Reg Res Mode (Eu n)
      (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (offer : fundedOriginalOffer (n:=n) (d:=d) (m:=m) (k:=k) (Reg:=Reg) (Src:=Src)
      data strength P weak hn hw unit e K U four plans J B a C table) :
    ∀ fund : (plans p).Entry → ℝ, (∀ a, 0<fund a) →
    fundedChartResponse (n:=n) (Reg:=Reg) (Src:=Src) room
      data strength P weak hn hw unit e K U four (plans p) J B a C table fund := by
  refine moveFundedResponse room (fun target index =>
    ∀ fund : (plans target).Entry → ℝ, (∀ a, 0<fund a) →
    fundedChartResponse (n:=n) (Reg:=Reg) (Src:=Src) index
      data strength P weak hn hw unit e K U four (plans target) J B a C table fund) ?_
  intro fund positive
  delta fundedChartResponse
  intro inv
  have quoted := offer fund positive
  let coef : Label four → ℝ := Exists.choose quoted
  have coefSpec := Exists.choose_spec quoted
  let proj : ℝ := Exists.choose coefSpec.2
  have projSpec := Exists.choose_spec coefSpec.2
  let mask : Label four → ℝ := Exists.choose projSpec.2
  have works := Exists.choose_spec projSpec.2
  refine ⟨coef,coefSpec.1,proj,projSpec.1,mask,?_⟩
  intro slots cov initial u b δ hu hb hi door source r rp slope cap small slopePos T cols F heights μp st ctr bank pre post
    doors readings L physical phase size main charges paid bounded center radius fits below narrow height
    a' inversePrice mprice base w
  have geom := fundedAffinePreimages center (radius : ℝ) opened seen
  exact works slots cov initial u b δ hu hb hi door source r rp slope cap small slopePos
    doors readings.before readings.after readings.old_smooth readings.post_smooth readings.shape
    readings.first_bound readings.floor readings.materials paid bounded base fits below narrow height
    geom.1 geom.2.1 geom.2.2.1 geom.2.2.2

variable {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Ord : Type uOrd} {Nmin : Fin 2 → ℕ}

set_option cleanup.letToHave false in
set_option Elab.async false in
/-- The prices are fixed before the placement, pulse graph and Fourier
table. The returned window is the original indexed packet with the
registered scheme and the full cutoff observations. -/
theorem indexed_funded_chart_window {N : ℕ} (room : d+(«D».beforePulse+1)=N)
    (z : NativeInteger n pos Nmin) (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (dcut ds σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (hsf : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf j)) (hds : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds s))
    (hd : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (dcut s))
    (outer : ∀ s, tsupport (dcut s)⊆interior {x | ds s x=1})
    (inner : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s)⊆Icc 0 1)
    (layer : ∀ s, tsupport (dcut s)⊆interior {x | σ s x=1} ∧ tsupport (σ s)⊆interior {x | ds s x=1})
    (ψ : (g : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))) → SmoothPartitionOfUnity (Fin 2) (IM n) M
      (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (mix : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (ε strength : ℝ) (hstrength : 1≤strength) (weights : Fin k → M → ℝ)
    (P : M → Eu d) (hP : ∀ x,Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) P x))
    (weak : Fin k → M → Eu d) (hn : ∀ i x, weights i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |weights i x| ≤ 1) (unit : ∀ i x, weights i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (seen : K⊆U) (chart : U⊆e.target)
    (debit : SlowDebit.FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) (RetainedSite n («D».beforePulse+1)) (Eu n))
    (J : ℕ) (B a C : ℝ) (ha : 0<a) (hC : 0≤C) :
    let inv := (e.symm : Eu n → M)
    let data := innerPulseRecipe «D» raw z choices ρ θ ds σ ε strength weights
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
      restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x) ε
    let four := nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds inv) dcut inv mix
      (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) four
    WholePaymentFirsts.{_,uOrd,0} «D» z choices raw sf dcut ds mix code (fun g c x => ψ g c x) ε Φ →
    (∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.phase j)) → ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase →
    ∀ fund : plan.Entry → ℝ, (∀ a, 0<fund a) →
    fundedChartResponse (N:=N)
      (n:=n) (d:=d) (m:=«D».beforePulse) (k:=k) (M:=M)
      (Reg:=Register n) (Ord:=Ord) (Res:=OldLabel n) (Mode:=PublicMode n)
      (Site:=RetainedSite n («D».beforePulse+1))
      (Src:=TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n)
        (fun x => normalSpace (I:=IM n) P (e.symm x)))
      room data strength P weak hn hw unit e K U four plan J B a C
      (fun source => registeredTerminalFourier «D» source z raw inv) fund := by
  intro inv data Φ four plan firsts phases pulse
  exact fundedChartSpecialize (p:=N) (n:=n) (d:=d) (m:=«D».beforePulse) (k:=k) (M:=M)
    (Reg:=Register n) (Ord:=Ord) (Res:=OldLabel n) (Mode:=PublicMode n)
    (Site:=RetainedSite n («D».beforePulse+1))
    (Src:=TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n)
      (fun x => normalSpace (I:=IM n) P (e.symm x)))
    room data strength P weak hn hw unit e K U opened seen four
    (fun q => nativeInvoicePlan (N:=q) «D» z choices raw inv ε (fun g c x => ψ g c x) four)
    J B a C (fun source => registeredTerminalFourier «D» source z raw inv)
    (explicit_ratio_installed_window (n:=n) (d:=d) (k:=k) (M:=M) (pos:=pos) «D» (Ord:=Ord) (Nmin:=Nmin)
      z choices raw hr ρ sf θ dcut ds σ hsf hds hd outer inner layer ψ sub code mix
      ε strength hstrength weights P hP weak hn hw unit e he K U compact opened seen chart debit J B a C ha hC
      (@firsts) phases pulse)

#print axioms fundedAffinePreimages
#print axioms fundedPriceOffer
#print axioms transferFundedPrices
#print axioms fundedOriginalOffer
#print axioms moveFundedResponse
#print axioms fundedChartSpecialize
#print axioms indexed_funded_chart_window
#print axioms fundedChartWindow

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
