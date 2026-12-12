import CriticalEmbedding.Coefficients.NativeWindowPriceBook
import CriticalEmbedding.Endpoint.NativeInstalledRowErrors

/-! Terminal validity on the elected chart. Coefficient, projection
and mask prices are fixed before the graph response, its source
acceleration table, the pulse width, and the terminal ratio. The
initial occurrence charge stays the pointwise one chosen before
holding the rotation. -/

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

private theorem explicitWindow_phase_pull {X : Type*} {m q t : ℕ}
    (data : Recipe X m q) (inv : Eu t → X) (Φ : X → Fin (m+1) → ℝ)
    (ordinary : ∀ j x, data.phase j x = Φ x j.castSucc)
    (pulse : ∀ x, data.pulsePhase x = Φ x (Fin.last m)) :
    (fun i => (fun x => Φ x i) ∘ inv) = terminalHistoryPhase data inv := by
  funext i
  refine Fin.lastCases (motive := fun a => (fun x => Φ x a) ∘ inv = terminalHistoryPhase data inv a)
    ?_ (fun j => ?_) i
  · rw [terminalHistoryPhase, Fin.lastCases_last]
    exact funext fun x => (pulse (inv x)).symm
  · rw [terminalHistoryPhase, Fin.lastCases_castSucc]
    exact funext fun x => (ordinary j (inv x)).symm

private theorem explicitWindow_size_pull {X : Type*} {m q t p : ℕ}
    (data : Recipe X m q) (cols : InitialColumns X (p+(m+1)) m q)
    (pre : State X (p+(m+1))) (rp : OldWidth) (inv : Eu t → X)
    (unit : data.pulseAmplitude = (fun _ => 1)) :
    let rad := fun x : X => ‖pulseK data cols pre (x,(rp:ℝ)⁻¹*data.pulsePhase x)‖
    let paid (i : Fin (m+1)) : X → ℝ := Fin.lastCases rad data.amplitude i
    (fun i => paid i ∘ inv) = terminalHistoryStrength data cols pre rp inv := by
  intro rad paid
  funext i
  refine Fin.lastCases (motive := fun a => paid a ∘ inv = terminalHistoryStrength data cols pre rp inv a)
    ?_ (fun j => ?_) i
  · funext x
    simp only [paid, Function.comp_apply, terminalHistoryStrength, Fin.lastCases_last, unit, one_mul] <;> rfl
  · simp only [paid, terminalHistoryStrength, Fin.lastCases_castSucc] <;> rfl

universe uOrd

private theorem price_reserve_positive (B a : ℝ) (ha : 0<a) (j : ℕ) :
    0<(ordinaryReserves B a j).2 := by
  induction j with
  | zero => exact ha
  | succ j ih => exact half_pos ih

-- A chart reads the spare and each measured column at the same index.
private theorem explicitAxesPaid {X : Type*} {t p m q J : ℕ}
    (post : FiniteInstallationFamily.State (Eu t) p)
    (cols : InitialColumns X p m q) (inv : Eu t → X)
    (bank : InitialColumns (Eu t) p m q)
    (spare : cols.spare ∘ inv = bank.spare)
    (measured : ∀ i, cols.measured i ∘ inv = bank.measured i)
    (extra : Fin q → Eu t → Eu p)
    (r : OldWidth) (U S : Set (Eu t)) (seen : S ⊆ U) (R : ℝ)
    (rows : ∀ i, ContDiffOn ℝ ∞ (post.read (ordinaryInventory bank extra i)) U ∧
      WeightedJetBound J r U (post.read (ordinaryInventory bank extra i)) R ∧
      ∀ x ∈ U, post.read (ordinaryInventory bank extra i) x ∈ firstJetNormal (fderiv ℝ post.F x)) :
    ∀ i : Fin (m+1), JetBudget J r U S (post.read (packetNamedSeed cols i ∘ inv)) R := by
  have paid := native_named_inventory_price (J := J) post bank extra r U S seen R rows
  intro i
  have same : packetNamedSeed cols i ∘ inv = packetNamedSeed bank i := by
    refine Fin.lastCases (motive := fun a => packetNamedSeed cols a ∘ inv = packetNamedSeed bank a)
      ?_ (fun j => ?_) i
    · simpa only [packetNamedSeed, Fin.lastCases_last] using spare
    · simpa only [packetNamedSeed, Fin.lastCases_castSucc] using measured j
  rw [same]
  exact paid i

-- Rescaling only needs the previous-width budget on the image of the observations.
private theorem explicitSlowJets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t J : ℕ} (S U : Set (Eu t)) (f : Eu t → X) (c : Eu t)
    (s r : OldWidth) (fit : (s:ℝ) ≤ r) (R : ℝ)
    (paid : JetBudget (J+1) r U ((fun y : Eu t => c+(s:ℝ) • y) '' S) f R) :
    positiveJets J S (fun y => f (c+(s:ℝ) • y)) (((s:ℝ)/(r:ℝ))*R) :=
  previous_width_positiveJets J S f c s r fit R paid.2.1
    (fun i hi y hy => paid.2.2 (i+1) (Nat.succ_le_succ hi) _ ⟨y,hy,rfl⟩)

private theorem chart_price_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J n : ℕ} {O S : Set (Eu n)} {f g : Eu n → X} {width : OldWidth} {R : ℝ}
    (opened : IsOpen O) (seen : S⊆O) (same : EqOn f g O) (paid : JetBudget J width O S g R) :
    JetBudget J width O S f R := by
  refine ⟨paid.1.congr (fun _ h => same h),paid.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (opened.mem_nhds (seen hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj y hy

private theorem explicitWindow_mask_smooth {A B : Type*} {t : ℕ}
    (U : Set (Eu t)) (f : A → Eu t → ℝ) (g : B → Eu t → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U) :
    ∀ j, ContDiffOn ℝ ∞ (Sum.elim f g j) U := by
  intro j
  cases j with
  | inl i => exact hf i
  | inr i => exact hg i

private abbrev explicitWindow_paid {Reg Lab Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {t p q : ℕ}
    (v : Window Reg Lab Donor Copy t p q) : Prop :=
  (∀ y∈v.domain, ∀ i j, y∈tsupport (v.main.mask i ∘ v.point) → y∈tsupport (v.b j) →
    ∀ u, Inner.inner ℝ (v.main.transport i (v.point y) u) (v.donorColumn j y)=0) ∧
  (∀ evt y, y∈v.domain → v.main.amplitude v.receiverSize evt (v.point y)≠0 →
    ∑ c, v.plan.partition evt c (v.point y)=1) ∧
  (∀ evt c y, y∈v.domain → v.plan.partition evt c (v.point y)*v.main.amplitude v.receiverSize evt (v.point y)≠0 →
    (v.plan.scheme evt c).Firsts (fun j => v.donorFirst j (v.point y))
      (v.main.firstLeft v.receiverFirst evt (v.point y)) (v.main.firstRight v.receiverFirst evt (v.point y))
      (v.main.angularFirst evt (v.point y)) (v.plan.shiftFirst evt c (v.point y))
      (v.plan.baseFirst evt c (v.point y)) (v.plan.stepFirst evt c (v.point y))) ∧
  (∀ j y, y∈v.domain → v.b j y*(v.C-v.donorStrength j y)=0)

private theorem explicitWindow_transfer {X Y : Type*} (P : X → Y → Prop)
    {x x' : X} {y y' : Y} (hx : x = x') (hy : y = y') (h : P x y) : P x' y' :=
  (congrArg (fun a => P a y') hx).mp ((congrArg (P x) hy).mp h)

-- The pre-held cap and the later derivative price pay different fields.
private theorem explicitWindow_charge_bounds {Reg Lab Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {t p q : ℕ}
    (w : Window Reg Lab Donor Copy t p q) (J : ℕ) (K U : Set (Eu t))
    (initial : MainPacket.Event Lab p → ℝ)
    (inK : MapsTo w.point w.observations K)
    (paid : ∀ e : w.plan.Entry, JetBudget (J+1) (w.amplitudeWidth e) U K
      (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) (w.amplitudePrice e))
    (height : ∀ e : w.plan.Entry, ∀ x ∈ K,
      |w.plan.slowCharge (w.main.amplitude w.receiverSize) e x| ≤ initial e.1) :
    (∀ e, ContDiffOn ℝ (J+1:ℕ) (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) U) ∧
    (∀ e x, x ∈ w.point '' w.observations →
      |w.plan.slowCharge (w.main.amplitude w.receiverSize) e x| ≤ initial e.1) ∧
    (∀ e j, 1 ≤ j → j ≤ J+1 → ∀ x ∈ w.point '' w.observations,
      (w.amplitudeWidth e:ℝ)^j *
        ‖iteratedFDeriv ℝ j (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) x‖ ≤ w.amplitudePrice e) :=
  ⟨fun e => (paid e).1,
    fun e x hx => height e x (inK.image_subset hx),
    fun e j _ hj x hx => (paid e).2.2 j hj x (inK.image_subset hx)⟩

-- Compare the two fixed insertion maps while the label type is still abstract.
private theorem explicitWindow_native_cover {Reg Ord Res Ax Mode Site : Type*} {n m N : ℕ}
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ)
    (r : OldWidth) (w : Window Reg (Label H) (Fin m) (Fin 2) n N N)
    (hmain : w.mainPrices = nativeMainPrices H r mask slots C proj J N m)
    (htan : w.tangentPrices = nativeTangentPrices (n:=n) r cov inversePrice)
    (hold : w.oldPrice = C) (hcol : ∀ j, w.columnPrice j = C)
    (hcoef : ∀ i, w.coeffPrice i = coef i.1*w.mainPrices.mask i.1*w.mainPrices.accel i.1)
    (herr : ∀ i, w.mainError i = (2:ℝ)^J*w.mainPrices.transport i.1)
    (hdonor : ∀ j, w.donorError j = (2:ℝ)^J*C) :
    (explicitWindowPrices H J m N mask coef proj C inversePrice slots cov).Covers w :=
  explicitWindowPrices_covers H J m N mask coef proj C inversePrice slots cov r w
    hmain htan hold hcol hcoef herr hdonor

-- A chart may price any radial function.  Choose the actual pulse radius
-- before exposing the predicate that reads the two histories.
private theorem explicitWindow_history_payment {X : Type*} {m q t p : ℕ}
    (data : Recipe X m q) (cols : InitialColumns X (p+(m+1)) m q)
    (pre : State X (p+(m+1))) (rp : OldWidth) (inv : Eu t → X)
    (Φ : X → Fin (m+1) → ℝ)
    (ordinary : ∀ j x, data.phase j x = Φ x j.castSucc)
    (pulse : ∀ x, data.pulsePhase x = Φ x (Fin.last m))
    (unit : data.pulseAmplitude = (fun _ => 1))
    (pays : (Fin (m+1) → Eu t → ℝ) → (Fin (m+1) → Eu t → ℝ) → Prop)
    (raw : ∀ radial : X → ℝ, pays (fun i => (fun x => Φ x i) ∘ inv)
      (fun i => Fin.lastCases (motive := fun _ => X → ℝ) radial data.amplitude i ∘ inv)) :
    pays (terminalHistoryPhase data inv) (terminalHistoryStrength data cols pre rp inv) :=
  explicitWindow_transfer pays (explicitWindow_phase_pull data inv Φ ordinary pulse)
    (explicitWindow_size_pull (p:=p) data cols pre rp inv unit)
    (raw (fun x => ‖pulseK data cols pre (x,(rp:ℝ)⁻¹*data.pulsePhase x)‖))

-- Normalize the three fields replaced by the tangent price theorem while
-- the underlying window and the two chart states are still independent.
private theorem explicitWindow_lift_prices
    {n d N J : ℕ} {M Reg Lab Donor Copy : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]
    (w : Window Reg Lab Donor Copy n d N) (st : State M N) (loc : State (Eu n) N)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target) (read : st.InChart loc e U)
    (reg : ContDiffOn ℝ ∞ loc.F U) (domain : IsOpen w.domain) (observed : w.observations⊆w.domain)
    (points : MapsTo w.point w.domain U) (r : OldWidth) (small : (w.scale:ℝ)≤r)
    (ratio : (w.scale:ℝ)/(r:ℝ)≤w.t) (B a C : ℝ) (ha : 0<a) (hC : 0≤C)
    (gap : ∀ x∈U, fderiv ℝ loc.F x∈firstJets B a)
    (paid : WeightedJetBound (J+2) r U (fderiv ℝ loc.F) C) (R : MainPacket.Event Lab d → ℝ)
    (cov : ∀ o, JetBudget (J+1) r U (w.point '' w.observations)
      (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o) (R o))
    (hold : w.old = nativePosition (st.F ∘ (e.symm : Eu n → M)) w.center w.scale)
    (hprice : w.oldPrice = C)
    (htan : w.tangentPrices = nativeTangentPrices (n:=n) r R
      (2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a^2)⁻¹ (2 ^ (J+1) * (C : ℝ) ^ 2) (J+1))) :
    let v := withNativeTangentLift w
    v.tangentPrices.Valid v.tangent J U v.observations v.center v.scale v.t ∧
      ContDiffOn ℝ 2 v.old v.domain ∧
      JetBudget J nativeScale v.domain v.observations (fderiv ℝ v.old) v.oldPrice := by
  let physical := st.F ∘ (e.symm : Eu n → M)
  let L := 2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a^2)⁻¹ (2 ^ (J+1) * (C : ℝ) ^ 2) (J+1)
  let fresh := {w with
    old:=nativePosition physical w.center w.scale
    oldPrice:=C
    tangentPrices:=nativeTangentPrices (n:=n) r R L}
  have same : fresh = w := by
    unfold fresh L physical
    rw [← htan, ← hold, ← hprice] <;> rfl
  let P := fun a : Window Reg Lab Donor Copy n d N =>
    let v := withNativeTangentLift a
    v.tangentPrices.Valid v.tangent J U v.observations v.center v.scale v.t ∧
      ContDiffOn ℝ 2 v.old v.domain ∧
      JetBudget J nativeScale v.domain v.observations (fderiv ℝ v.old) v.oldPrice
  have tangent := nativeTangentPrices_valid (J:=J) w st loc e he U opened inside read reg
    domain observed points r small ratio B a C ha hC gap paid R cov
  have old := native_window_old_prices (J:=J) w st loc e he U opened inside read reg
    domain observed points r small C hC paid
  have result : P fresh := ⟨tangent,old.1,old.2.1⟩
  exact (congrArg P same).mp result

-- Changing only the stored lift leaves all four payment identities unchanged.
private theorem explicitWindow_payment_lift {Reg Lab Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n d N : ℕ}
    (v : Window Reg Lab Donor Copy n d N) (paid : explicitWindow_paid v) :
    explicitWindow_paid (withNativeTangentLift v) :=
  paid

-- Check the field relations once for an arbitrary window.  In particular
-- neither the donor estimates nor normal regularity inspect a graph split.
private theorem explicitWindow_valid
    {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    {n d N : ℕ} (w : Window Reg Lab Donor Copy n d N) (J : ℕ)
    (K U : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ)
    (compact : IsCompact K) (opened : IsOpen U) (seen : K⊆U)
    (regular : ∀ i, ContDiffOn ℝ ∞ (w.main.phase i) U)
    (domain : IsOpen w.domain) (obs : w.observations⊆w.domain)
    (points : MapsTo w.point w.domain U) (inK : MapsTo w.point w.observations K)
    (small : (w.scale:ℝ)≤1) (hμ : 0<w.μ) (μsmall : w.μ≤1) (hstrength : 1≤w.C)
    (rp : OldWidth) (fit : (w.scale:ℝ)≤rp) (ratio : w.t=(w.scale:ℝ)/(rp:ℝ))
    (old : 0≤w.eOld)
    (mainPrice : w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t)
    (liftPrice : w.tangentPrices.Valid w.tangent J U w.observations w.center w.scale w.t ∧
      ContDiffOn ℝ 2 w.old w.domain ∧
      JetBudget J nativeScale w.domain w.observations (fderiv ℝ w.old) w.oldPrice)
    (axis rows : Donor → Eu n → Eu N)
    (columns : ∀ j, w.donorColumn j = axis j ∘ w.point)
    (reads : ∀ j, EqOn (axis j) (rows j) U)
    (prices : ∀ j, JetBudget (J+1) rp U (w.point '' w.observations) (rows j) (w.columnPrice j))
    (payment : explicitWindow_paid w)
    (actual : ∀ y∈w.domain, ∀ ξ : StrongDual ℝ (Eu n),
      w.lift (w.point y) ((InnerProductSpace.toDual ℝ (Eu n)).symm ξ)=dualTangentLift (fderiv ℝ w.old y) ξ)
    (inj : ∀ y∈w.domain, Injective (fderiv ℝ w.old y))
    (normal : ∀ y∈w.domain, w.normal y∈(LinearMap.range (fderiv ℝ w.old y).toLinearMap)ᗮ)
    (unit : ∀ j y, ‖w.donorColumn j y‖=1)
    (paid : ∀ e : w.plan.Entry, JetBudget (J+1) (w.amplitudeWidth e) U K
      (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) (w.amplitudePrice e))
    (height : ∀ e : w.plan.Entry, ∀ x ∈ K,
      |w.plan.slowCharge (w.main.amplitude w.receiverSize) e x| ≤ initial e.1)
    (positive : ∀ i, 0<w.amplitudePrice i)
    (terminal : ∀ i, (w.scale:ℝ)/(w.amplitudeWidth i:ℝ)≤(1+w.amplitudePrice i)⁻¹)
    (coefficients : ∀ i, JetBudget J nativeScale w.domain w.observations
      (w.main.coefficient i w.center w.scale) (w.coeffPrice i))
    (budget : (∀ i, JetBudget J nativeScale w.domain w.observations
        (fun y => normalizedNormalShapeRow w.μ w.old (fun z => w.main.column i (w.point z)) y-w.model i y)
        (w.eOld*w.mainError i)) ∧
      (∀ j, JetBudget J nativeScale w.domain w.observations
        (fun y => normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y-w.donorStrength j y • w.rank j y)
        (w.eOld*w.donorError j))) :
    w.Valid J K U initial := by
  have seenU : w.point '' w.observations⊆U :=
    (show MapsTo w.point w.observations U from fun _ hy => points (obs hy)).image_subset
  have ht : w.t≤1 := ratio.le.trans ((div_le_one rp.property).mpr fit)
  have haxis (j : Donor) :
      JetBudget (J+1) rp U (w.point '' w.observations) (axis j) (w.columnPrice j) :=
    chart_price_congr (X := Eu N) (J := J+1) (n := n) (O := U) (S := w.point '' w.observations)
      (width := rp) (R := w.columnPrice j) (f := axis j) (g := rows j) opened seenU (reads j) (prices j)
  have donor (j : Donor) : ContDiffOn ℝ (J+1:ℕ) (w.donorColumn j) w.domain := by
    rw [columns j]
    exact (lastPhysicalBudget_native (J:=J+1) w U rp fit points (axis j) (w.columnPrice j) (haxis j)).1
  have slow (j : Donor) : positiveJets J w.observations (w.donorColumn j) (w.t*w.columnPrice j) := by
    rw [columns j, ratio]
    exact explicitSlowJets (X := Eu N) (t := n) (J := J) w.observations U
      (axis j) w.center w.scale rp fit (w.columnPrice j) (haxis j)
  have amplitude := explicitWindow_charge_bounds w J K U initial inK paid height
  exact {
    openDomain := domain
    observed := obs
    material := points
    compactMaterial := inK
    scale_le := small
    μ_pos := hμ
    μ_le := μsmall
    C_ge := hstrength
    t_nonneg := (div_pos w.scale.property rp.property).le.trans ratio.ge
    t_le := ht
    oldError_nonneg := old
    regularOld := liftPrice.2.1
    oldJets := liftPrice.2.2
    regularMain := mainPrice
    regularTangent := liftPrice.1
    regularDonor := donor
    donorUnit := fun j y _ => (unit j y).le
    nonnegColumn := fun j => (prices j).2.1
    slowColumn := slow
    perpendicular := payment.1
    split := payment.2.1
    measured := payment.2.2.1
    actualLift := actual
    injectiveOld := inj
    differentiableNormal := native_terminal_normal_regular w J K U compact opened seen regular domain obs points inK
      small ht mainPrice amplitude.1 donor
    normality := normal
    supportPlateau := payment.2.2.2
    regularAmplitude := amplitude.1
    boundedAmplitude := amplitude.2.1
    positiveAmplitudePrice := fun i => (positive i).le
    slowAmplitude := amplitude.2.2
    amplitudeRatio := terminal
    coefficients := coefficients
    mainRows := budget.1
    donorRows := budget.2 }

-- Elaborate the price record before introducing the dependent chart data.
private abbrev explicitWindowBase {Reg Lab Donor Copy : Type*} {n p : ℕ}
    (start : Window Reg Lab Donor Copy n p p)
    (plan : CopyPlan (MainPacket.Event Lab p) Donor Copy n)
    (mprice : PacketPrices Lab) (tprice : PacketPrices (MainPacket.Event Lab p))
    (rp : OldWidth) (strength slope C cap : ℝ) (J : ℕ)
    (coef : Lab → ℝ) (fund : plan.Entry → ℝ) : Window Reg Lab Donor Copy n p p where
  main := start.main
  plan := plan
  receiverSize := start.receiverSize
  receiverFirst := start.receiverFirst
  donorPhase := start.donorPhase
  donorColumn := start.donorColumn
  donorStrength := start.donorStrength
  lift := start.lift
  old := start.old
  center := start.center
  scale := start.scale
  domain := start.domain
  observations := start.observations
  mainPrices := mprice
  tangentPrices := tprice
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
  amplitudeWidth := fun _ => rp

-- Keep the given pre-held cap independent of the derivative prices.
private abbrev explicitWindowTail {Reg Ord Res Ax Mode Site : Type*} {n m N : ℕ}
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

-- Price selection precedes the actual graph, its registered table and
-- all widths.  Share this entire family with the physical application.
set_option autoImplicit false in
private abbrev explicitWindowResponse
    {n d m k : ℕ} {M Reg Ord Res Mode Site Src : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    (data : Recipe M m k) (strength : ℝ) (P : M → Eu d)
    (weak : Fin k → M → Eu d) (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (K U : Set (Eu n))
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label four) (d+(m+1))) (Fin m) (Fin 2) n)
    (J : ℕ) (B a C : ℝ)
    (table : Src → TerminalFourierData Reg Res Mode (Eu n)
      (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (fund : plan.Entry → ℝ) : Prop :=
    let inv := (e.symm : Eu n → M)
    let N := d+(m+1)
    ∃ coef : Label four → ℝ, (∀ i,0<coef i) ∧ ∃ proj>0, ∃ mask : Label four → ℝ,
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
            let base := explicitWindowBase start plan mprice (nativeTangentPrices (n:=n) rp cov inversePrice)
              rp strength slope C cap J coef fund
            let w := withNativeTangentLift (carriedTerminalWindow T four L id id phase size physical base)
            explicitWindowTail (m:=m) (N:=N) four w J K U rp mask coef proj C inversePrice slots cov initial
              (fun i c => post.read (fun x => graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x))
                (if c.1 then T.sinAccel i x c.2 else T.cosAccel i x c.2)))

-- Collect the material identities over an arbitrary reference fiber.
-- The graph and its derivatives do not enter the invoice.
set_option autoImplicit false in
private structure ExplicitWindowMaterial
    {n m k N : ℕ} {M Reg Ord Res Mode Site Src : Type*} [Fintype Reg]
    {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (data : Recipe M m k) (strength : ℝ) (inv : Eu n → M) (target U : Set (Eu n))
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label four) N) (Fin m) (Fin 2) n)
    (orig : Label four → Eu n → ℝ)
    (table : Src → TerminalFourierData Reg Res Mode (Eu n) W)
    (Φ : M → Fin (m+1) → ℝ) (fund : plan.Entry → ℝ) : Prop where
  phasesRegular : ∀ i, ContDiffOn ℝ ∞ (orig i) U
  cut : ∀ i : MasterEntry four, ContDiffOn ℝ ∞ (four.cutoff i.2.1) U
  res : ∀ i : ↥four.residual, ContDiffOn ℝ ∞ (four.residualMask i) U
  phaseEq : ∀ (source : Src) (L : ∀ x : Eu n, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N),
    (carriedMainPacket (table source) four L id).phase = orig
  ordinaryAt : ∀ j x, data.phase j x = Φ x j.castSucc
  pulseAt : ∀ x, data.pulsePhase x = Φ x (Fin.last m)
  unitPulse : data.pulseAmplitude = (fun _ => 1)
  paymentAt : ∀ (radial : M → ℝ) (source : Src)
    (L : ∀ x : Eu n, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (physical : Eu n → Eu N)
    (start : Window Reg (Label four) (Fin m) (Fin 2) n N N) (rp : OldWidth),
    MapsTo start.point start.domain target →
    explicitWindow_paid (carriedTerminalWindow (table source) four L id id
      (fun i => (fun x => Φ x i) ∘ inv)
      (fun i => Fin.lastCases (motive := fun _ => M → ℝ) radial data.amplitude i ∘ inv)
      physical {start with C:=strength, plan:=plan, amplitudePrice:=fund, amplitudeWidth:=fun _ => rp})

-- Compare the history and shape-row updates for an arbitrary splitting.
-- The geometry, tangent prices and two old shape rows pass as whole proofs,
-- before the fiber and the axis readings are specialized to a moving graph.
set_option autoImplicit false in
set_option cleanup.letToHave false in
set_option Elab.async false in
private theorem explicitWindow_assemble
    {n d m k : ℕ} {M Reg Ord Res Mode Site Src : Type*} [Fintype Reg]
    {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (data : Recipe M m k) (strength : ℝ) (hstrength : 1≤strength)
    (inv : Eu n → M) (target K U : Set (Eu n))
    (compact : IsCompact K) (opened : IsOpen U) (seen : K⊆U) (chart : U⊆target)
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label four) (d+(m+1))) (Fin m) (Fin 2) n)
    {orig : Label four → Eu n → ℝ}
    {table : Src → TerminalFourierData Reg Res Mode (Eu n) W}
    {Φ : M → Fin (m+1) → ℝ}
    (fund : plan.Entry → ℝ) (positive : ∀ a, 0<fund a)
    (material : ExplicitWindowMaterial (n:=n) (m:=m) (N:=d+(m+1)) (Reg:=Reg) (Src:=Src)
      (W:=W) data strength inv target U four plan orig table Φ fund)
    (J : ℕ) (rp : OldWidth) (slope cap : ℝ) (hL : 0<slope) (nonneg : 0≤cap)
    (mask coef : Label four → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥four.residual → Bool × Fin 2 → ℝ)
    (cov initial : MainPacket.Event (Label four) (d+(m+1)) → ℝ)
    (source : Src) (cols : InitialColumns M (d+(m+1)) m k) (pre last : State M (d+(m+1)))
    (L : ∀ x : Eu n, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu (d+(m+1)))
    (axes : Fin (m+1) → Eu n → Eu (d+(m+1)))
    (start : Window Reg (Label four) (Fin m) (Fin 2) n (d+(m+1)) (d+(m+1)))
    (terminal : ∀ i : plan.Entry, (start.scale:ℝ)/(rp:ℝ)≤(1+fund i)⁻¹)
    (fit : (start.scale:ℝ)≤rp) (small : (start.scale:ℝ)≤1) (μsmall : slope*(start.scale:ℝ)≤1)
    (domain : IsOpen start.domain) (obs : start.observations⊆start.domain)
    (points : MapsTo start.point start.domain U) (inK : MapsTo start.point start.observations K)
    (reads : ∀ i, EqOn (fun x => terminalNamedAxis (L x) i) (axes i) U)
    (axesPaid : ∀ i, JetBudget (J+1) rp U (start.point '' start.observations) (axes i) C) :
    let N := d+(m+1)
    let T := table source
    let physical := last.F ∘ inv
    let phase := terminalHistoryPhase data inv
    let size := terminalHistoryStrength data cols pre rp inv
    let main := carriedMainPacket T four L id
    let charges := plan.slowCharge (main.amplitude (receivingScale four (fun i x => terminalNamedAxis (L x) i) size))
    let mprice := nativeMainPrices four rp mask slots C proj J N m
    let base := explicitWindowBase start plan mprice (nativeTangentPrices (n:=n) rp cov inversePrice)
      rp strength slope C cap J coef fund
    let bare := carriedTerminalWindow T four L id id phase size physical base
    let w := withNativeTangentLift bare
    (∀ i : plan.Entry, JetBudget (J+1) rp U K (charges i) (fund i)) →
    (∀ i : plan.Entry,∀ x∈K,|charges i x| ≤ initial i.1) →
    (∀ v : Window Reg (Label four) (Fin m) (Fin 2) n N N, v.main.phase=orig →
      IsOpen v.domain → v.observations⊆v.domain → MapsTo v.point v.domain U →
      MapsTo v.point v.observations K → (v.scale:ℝ)≤1 → v.t≤1 →
      v.mainPrices.Valid v.main J U v.observations v.center v.scale v.t →
      ∀ i : Label four × Fin N, JetBudget J nativeScale v.domain v.observations
        (v.main.coefficient i v.center v.scale) (coef i.1*v.mainPrices.mask i.1*v.mainPrices.accel i.1)) →
    mprice.Valid main J U start.observations start.center start.scale ((start.scale:ℝ)/(rp:ℝ)) →
    (w.tangentPrices.Valid w.tangent J U w.observations w.center w.scale w.t ∧
      ContDiffOn ℝ 2 w.old w.domain ∧
      JetBudget J nativeScale w.domain w.observations (fderiv ℝ w.old) w.oldPrice) →
    ((∀ y∈w.domain, ∀ ξ : StrongDual ℝ (Eu n),
        w.lift (w.point y) ((InnerProductSpace.toDual ℝ (Eu n)).symm ξ)=dualTangentLift (fderiv ℝ w.old y) ξ) ∧
      (∀ y∈w.domain, Injective (fderiv ℝ w.old y)) ∧
      (∀ y∈w.domain, w.normal y∈(LinearMap.range (fderiv ℝ w.old y).toLinearMap)ᗮ) ∧
      (∀ j y, ‖w.donorColumn j y‖=1) ∧
      (∀ j y, w.donorColumn j y=last.read (cols.measured j) (inv (w.point y)))) →
    (let row := withNativeTangentLift {bare with
        eOld := cap
        mainError := fun i => (2:ℝ)^J*bare.mainPrices.transport i.1
        donorError := fun _ => (2:ℝ)^J*C }
     row.mainPrices.Valid row.main J U row.observations row.center row.scale row.t →
        (∀ i, JetBudget J nativeScale row.domain row.observations
            (fun y => normalizedNormalShapeRow row.μ row.old (fun z => row.main.column i (row.point z)) y-row.model i y)
            (row.eOld*row.mainError i)) ∧
        (∀ j, JetBudget J nativeScale row.domain row.observations
            (fun y => normalizedNormalShapeRow row.μ row.old (row.donorColumn j) y-row.donorStrength j y • row.rank j y)
            (row.eOld*row.donorError j))) →
    w.Valid J K U initial ∧
      (explicitWindowPrices four J m N mask coef proj C inversePrice slots cov).Covers w := by
  intro N T physical phase size main charges mprice base bare w paid height coefficients mainPrice liftPrice geom oldRows
  have equalPhase : main.phase=orig := material.phaseEq source L
  have regular : ∀ i, ContDiffOn ℝ ∞ (main.phase i) U := by
    rw [equalPhase]
    exact material.phasesRegular
  have ht : (start.scale:ℝ)/(rp:ℝ)≤1 := (div_le_one rp.property).mpr fit
  have payment : explicitWindow_paid bare :=
    explicitWindow_history_payment (t:=n) (p:=d) data cols pre rp inv Φ material.ordinaryAt material.pulseAt material.unitPulse
      (fun ph sz => explicitWindow_paid (carriedTerminalWindow T four L id id ph sz physical base))
      (fun radial => material.paymentAt radial source L physical base rp (fun _ hy => chart (points hy)))
  have valid := explicitWindow_valid w J K U initial compact opened seen regular domain obs points inK
    small (mul_pos hL start.scale.property) μsmall hstrength rp fit rfl nonneg mainPrice liftPrice
    (fun j x => terminalNamedAxis (L x) j.castSucc) (fun j => axes j.castSucc)
    (fun _ => rfl) (fun j => reads j.castSucc) (fun j => axesPaid j.castSucc)
    (explicitWindow_payment_lift bare payment) geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1
    paid height positive terminal (coefficients w equalPhase domain obs points inK small ht mainPrice) (oldRows mainPrice)
  exact ⟨valid, explicitWindow_native_cover (m:=m) (N:=N) four J mask coef proj C inversePrice slots cov rp w
      rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

-- The graph estimates need only the abstract recipe, its chart prices, and
-- the four payment identities. The inventory is instantiated once, below.
set_option autoImplicit false in
set_option cleanup.letToHave false in
set_option Elab.async false in
private theorem explicitWindow_core
    {n d m k : ℕ} {M Reg Ord Res Mode Site Src : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    (data : Recipe M m k) (strength : ℝ) (hstrength : 1≤strength)
    (P : M → Eu d) (hP : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) P x))
    (weak : Fin k → M → Eu d) (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (seen : K⊆U) (chart : U⊆e.target)
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label four) (d+(m+1))) (Fin m) (Fin 2) n)
    (J : ℕ) (B a C : ℝ) (ha : 0<a) (hC : 0≤C)
    {orig : Label four → Eu n → ℝ}
    {table : Src → TerminalFourierData Reg Res Mode (Eu n)
      (fun x => normalSpace (I:=IM n) P (e.symm x))}
    {Φ : M → Fin (m+1) → ℝ}
    (ordinary : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (pulse : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (fund : plan.Entry → ℝ) (positive : ∀ a, 0<fund a)
    (material : ExplicitWindowMaterial (n:=n) (m:=m) (N:=d+(m+1)) (Reg:=Reg) (Src:=Src)
      (W:=fun x => normalSpace (I:=IM n) P (e.symm x))
      data strength (e.symm : Eu n → M) e.target U four plan orig table Φ fund) :
    explicitWindowResponse (n:=n) (d:=d) (m:=m) (k:=k) (Reg:=Reg) (Src:=Src)
      data strength P weak hn hw unit e K U four plan J B a C table fund := by
  classical
  delta explicitWindowResponse
  intro inv N
  have coefficientOffer := native_terminal_coefficient_prices (Reg:=Reg)
    (Donor:=Fin m) (Copy:=Fin 2) (d:=N) (N:=N) J orig K U compact opened seen material.phasesRegular
  let coef := coefficientOffer.choose
  have coefPos := coefficientOffer.choose_spec.1
  have coefficients := coefficientOffer.choose_spec.2
  let Msk : Label four → Eu n → ℝ := Sum.elim (fun j : ↥four.residual => four.residualMask j)
    (fun j : MasterEntry four => four.cutoff j.2.1)
  have smask : ∀ j : Label four, ContDiffOn ℝ ∞ (Msk j) U :=
    explicitWindow_mask_smooth U (fun j : ↥four.residual => four.residualMask j)
      (fun j : MasterEntry four => four.cutoff j.2.1) material.res material.cut
  have maskOffer := fixed_packet_field_prices Msk K U compact opened seen smask (J+1)
  let mask := maskOffer.choose
  have maskBill := maskOffer.choose_spec.2
  let rr := ordinaryReserves B a (m+1)
  have rpos : 0<rr.2 := price_reserve_positive B a ha (m+1)
  have projectionOffer := nativeMainPrices_valid (n:=n) (N:=N) (m:=m)
    (W:=fun x => normalSpace (I:=IM n) P (e.symm x)) (Reg:=Reg) (Ord:=Ord) (Res:=Res)
    (Ax:=Fin (m+1)) (Mode:=Mode) (Site:=Site) J rr.1 rr.2 C rpos hC
  let proj := projectionOffer.choose
  have positiveProj := projectionOffer.choose_spec.1
  have packets := projectionOffer.choose_spec.2
  apply Exists.intro coef
  apply And.intro coefPos
  apply Exists.intro proj
  apply And.intro positiveProj
  apply Exists.intro mask
  intro slots cov initial u b δ hu hb hi door source r rp slope cap pulseWidth hL T cols F heights μp st ctr bank
    pre post menu doors before after preReg postReg old df gap inventory L physical phase size main charges paid height
    start terminal fit small μsmall domain obs points inK a' inversePrice mprice base w
  delta explicitWindowTail
  intro extra covBill
  let S := start.point '' start.observations
  have seenU : S⊆U :=
    (show MapsTo start.point start.observations U from fun _ hy => points (obs hy)).image_subset
  have seenK : S⊆K := inK.image_subset
  let horizontal := fun x => graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x))
  have reads := realizedPacket_material_readings data P u b δ hu hb hi hP door weak hn hw unit r heights rp μp
    e he U opened chart post postReg rr.1 rr.2 rpos gap doors after
  let axes := fun i => post.read (packetNamedSeed cols i ∘ inv)
  have axesPaid : ∀ i : Fin (m+1), JetBudget (J+1) rp U S (axes i) C :=
    explicitAxesPaid (t := n) (p := N) (m := m) (q := k) (J := J+1)
      post cols inv bank rfl (fun _ => rfl) (fun j x => ctr.weight j x • bank.weak j x)
      rp U S seenU C inventory
  have mainPrice := packets rp U opened start.center start.scale start.observations
    ((start.scale:ℝ)/(rp:ℝ)) le_rfl seenU T four L id post postReg gap df
    reads.2.1 axes reads.1 axesPaid (fun x => (horizontal x).toContinuousLinearMap) reads.2.2.2 mask slots
    (maskBill rp pulseWidth U S Subset.rfl seenK) extra
  let bare := carriedTerminalWindow T four L id id phase size physical base
  have liftPrice := explicitWindow_lift_prices (J:=J) bare (st (m+1)) post e he U opened chart after postReg
    domain obs points rp fit le_rfl rr.1 rr.2 C rpos hC gap df cov covBill rfl rfl rfl
  have ht : (start.scale:ℝ)/(rp:ℝ)≤1 := (div_le_one rp.property).mpr fit
  have budget := realized_window_old_shape_rows (J:=J) data P u b δ hu hb hi door weak hn hw unit r rp slope hL e he U opened
    chart ordinary pulse T four id id base rfl fit domain obs points ht cap C doors before after preReg postReg old inventory
  have geom := realizedTerminalWindow_geometry data P u b δ hu hb hi door weak hn hw unit r heights rp μp e he U opened
    chart post B a ha postReg gap T four id id base points doors after
  exact explicitWindow_assemble (n:=n) (d:=d) (m:=m) (k:=k) (Reg:=Reg) (Src:=Src)
    (W:=fun x => normalSpace (I:=IM n) P (e.symm x)) data strength hstrength inv e.target K U
    compact opened seen chart four plan (orig:=orig) (table:=table) (Φ:=Φ) fund positive material
    J rp slope cap hL old.2.1 mask coef
    proj C inversePrice slots cov initial source cols (st m) (st (m+1)) L axes start terminal fit small
    μsmall domain obs points inK reads.1 axesPaid paid height coefficients mainPrice liftPrice geom budget

-- Check both representations of the material phase and the four payment
-- identities without introducing a graph split, a pulse width or a price.
set_option cleanup.letToHave false in
set_option Elab.async false in
private theorem explicitWindow_material
    {n k N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
    {W : Eu n → Type} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Ord : Type uOrd} {Nmin : Fin 2 → ℕ}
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
    (ε strength : ℝ) (weights : Fin k → M → ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (chart : U⊆e.target)
    (debit : SlowDebit.FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) (RetainedSite n («D».beforePulse+1)) (Eu n)) :
    let inv := (e.symm : Eu n → M)
    let data := innerPulseRecipe «D» raw z choices ρ θ ds σ ε strength weights
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
      restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x) ε
    let four := nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds inv) dcut inv mix
      (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) four
    WholePaymentFirsts.{_,uOrd,0} «D» z choices raw sf dcut ds mix code (fun g c x => ψ g c x) ε Φ →
    ∀ fund : plan.Entry → ℝ,
    ExplicitWindowMaterial (n:=n) (m:=«D».beforePulse) (N:=N) (Reg:=Register n)
      (Src:=TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W) (W:=W)
      data strength inv e.target U four plan (fundedMaterialPhase «D» z raw inv four)
      (fun source => registeredTerminalFourier «D» source z raw inv) Φ fund := by
  classical
  intro inv data Φ four plan firsts fund
  have pull (g : M → ℝ) (reg : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) : ContDiffOn ℝ ∞ (g ∘ inv) U :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono chart
  have cut (i : MasterEntry four) : ContDiffOn ℝ ∞ (four.cutoff i.2.1) U := pull _ (hd i.2.1.val)
  have res (i : ↥four.residual) : ContDiffOn ℝ ∞ (four.residualMask i) U :=
    pull _ (installedOptionalMask_smooth «D» sf ds hsf hds i.val)
  exact {
    phasesRegular := fundedMaterialPhase_smooth «D» z raw hr four e he U chart
    cut := cut
    res := res
    phaseEq := fun source L => carried_phase_fundedMaterialPhase (N:=N) (W:=W) «D» z raw inv source four L
    ordinaryAt := fun _ _ => rfl
    pulseAt := fun _ => rfl
    unitPulse := rfl
    paymentAt := fun radial source L physical base rp onChart =>
      native_payment_validity (N:=N) (W:=W) «D» z choices raw sf dcut ds σ outer (fun s => (inner s).1) layer ψ sub
        mix code ε Φ (@firsts) strength radial source debit e he L physical base fund (fun _ => rp) onChart }

set_option cleanup.letToHave false in
set_option Elab.async false in
/-- A common price book validates every later pulse graph and material
Fourier table. The terminal ratio pays the individual normalized
derivative price. The zeroth-order payment uses the pre-held cap. -/
theorem explicit_ratio_installed_window
    {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
    («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Ord : Type uOrd} {Nmin : Fin 2 → ℕ}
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
    let N := d+(«D».beforePulse+1)
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) four
    WholePaymentFirsts.{_,uOrd,0} «D» z choices raw sf dcut ds mix code (fun g c x => ψ g c x) ε Φ →
    (∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.phase j)) → ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase →
    ∀ fund : plan.Entry → ℝ, (∀ a, 0<fund a) →
    explicitWindowResponse (n:=n) (d:=d) (m:=«D».beforePulse) (k:=k) (M:=M)
      (Reg:=Register n) (Ord:=Ord) (Res:=OldLabel n) (Mode:=PublicMode n)
      (Site:=RetainedSite n («D».beforePulse+1))
      (Src:=TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n)
        (fun x => normalSpace (I:=IM n) P (e.symm x)))
      data strength P weak hn hw unit e K U four plan J B a C
      (fun source => registeredTerminalFourier «D» source z raw inv) fund := by
  intro inv data Φ four N plan firsts ordinary pulse fund positive
  exact explicitWindow_core (n:=n) (Reg:=Register n) data strength hstrength P hP weak hn hw unit e he K U compact opened seen chart four plan J B a C ha hC ordinary pulse fund positive
    (explicitWindow_material (N:=N) (W:=fun x => normalSpace (I:=IM n) P (e.symm x)) «D» z choices raw hr ρ sf θ dcut ds σ hsf hds hd outer inner layer ψ sub code mix ε strength weights e he U chart debit (@firsts) fund)

#print axioms explicitWindow_phase_pull
#print axioms explicitWindow_size_pull
#print axioms explicitAxesPaid
#print axioms explicitSlowJets
#print axioms price_reserve_positive
#print axioms chart_price_congr
#print axioms explicitWindow_mask_smooth
#print axioms explicitWindow_paid
#print axioms explicitWindow_transfer
#print axioms explicitWindow_charge_bounds
#print axioms explicitWindow_native_cover
#print axioms explicitWindow_history_payment
#print axioms explicitWindow_lift_prices
#print axioms explicitWindow_payment_lift
#print axioms explicitWindow_valid
#print axioms explicitWindowBase
#print axioms explicitWindowTail
#print axioms explicitWindowResponse
#print axioms ExplicitWindowMaterial
#print axioms explicitWindow_assemble
#print axioms explicitWindow_core
#print axioms explicitWindow_material
#print axioms explicit_ratio_installed_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
