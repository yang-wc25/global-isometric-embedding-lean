import CriticalEmbedding.Endpoint.NativeInstalledRowErrors
import CriticalEmbedding.Coefficients.NativeWindowPriceBook

/-! Terminal validity on the elected chart. Coefficient, projection
and mask prices are fixed before the graph response, its source
acceleration table, the pulse width, and the terminal ratio. The
initial occurrence charge stays the pointwise one chosen before
holding the rotation. -/

noncomputable section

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

private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

section Prices

variable {n m N : ℕ} {Ord Res Ax Mode Site : Type*}

/-- Unit widths give exactly the same totals and row charges as the
physical widths since none of the six totals uses a radius field. -/
def explicitWindowPrices
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ) :
    HistoryPrices :=
  let one : OldWidth := ⟨1,zero_lt_one⟩
  let main := nativeMainPrices H one mask slots C proj J N m
  let tang := nativeTangentPrices (n:=n) one cov inversePrice
  { main := ⟨max main.total 0,le_max_right _ _⟩
    tangent := ⟨max tang.total 0,le_max_right _ _⟩
    oldFirst := ⟨max C 0,le_max_right _ _⟩
    columnPositive := ⟨max C 0,le_max_right _ _⟩
    mainError := ⟨max (∑ i : Label H × Fin N,
      (coef i.1*main.mask i.1*main.accel i.1)*((2:ℝ)^J*main.transport i.1)) 0,le_max_right _ _⟩
    donorError := ⟨max ((2:ℝ)^J*C) 0,le_max_right _ _⟩ }

theorem explicitWindowPrices_covers {Reg : Type*}
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ)
    (r : OldWidth) (w : Window Reg (Label H) (Fin m) (Fin 2) n N N)
    (hmain : w.mainPrices=nativeMainPrices H r mask slots C proj J N m)
    (htan : w.tangentPrices=nativeTangentPrices (n:=n) r cov inversePrice)
    (hold : w.oldPrice=C) (hcol : ∀ j,w.columnPrice j=C)
    (hcoef : ∀ i,w.coeffPrice i=coef i.1*w.mainPrices.mask i.1*w.mainPrices.accel i.1)
    (herr : ∀ i,w.mainError i=(2:ℝ)^J*w.mainPrices.transport i.1)
    (hdonor : ∀ j,w.donorError j=(2:ℝ)^J*C) :
    (explicitWindowPrices H J m N mask coef proj C inversePrice slots cov).Covers w := by
  unfold HistoryPrices.Covers
  simp only [hcoef,herr,hmain,htan,hold,hcol,hdonor]
  exact ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _,fun _ => le_max_left _ _,
    le_max_left _ _,fun _ => le_max_left _ _⟩

end Prices

variable {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos) {Ord : Type*} {Nmin : Fin 2 → ℕ}
section CarriedPricing
open Coefficients.DirectedMasterFunding

variable {Q Ax' Site' : Type*}
/-- Registering the actual Fourier coefficients preserves precisely
these phases, for every placement and every material pulse reading. -/
theorem carried_phase_fundedMaterialPhase {N : ℕ} {W : Eu n → Type*}
    [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M)
    (source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (H : SlowDebit.FourPartData Q (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) Site' (Eu n))
    (L : ∀ x,WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) :
    (carriedMainPacket (registeredTerminalFourier «D» source z raw inv) H L id).phase=
      fundedMaterialPhase «D» z raw inv H := by
  let T := registeredTerminalFourier «D» source z raw inv
  funext i
  rw [carriedMainPacket_phase]
  have read : materialPhase T H i=T.read (baseRow T H i) := by
    funext x
    change T.read (baseRow T H i) x / 1=_
    rw [div_one]
  rw [show materialPhase (registeredTerminalFourier «D» source z raw inv) H i=T.read (baseRow T H i) from read]
  cases i with
  | inl j => exact registeredTerminalFourier_old «D» source z raw inv j.val
  | inr j => exact registeredTerminalFourier_public «D» source z raw inv j.2.2.1.val.1 (j.2.2.1.val.2,j.2.2.2)

#print axioms explicitWindowPrices_covers
#print axioms carried_phase_fundedMaterialPhase
end CarriedPricing
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

private theorem price_reserve_positive (B a : ℝ) (ha : 0<a) (j : ℕ) :
    0<(ordinaryReserves B a j).2 := by
  induction j with
  | zero => exact ha
  | succ j ih => exact half_pos ih

private theorem chart_price_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J n : ℕ} {O S : Set (Eu n)} {f g : Eu n → X} {width : OldWidth} {R : ℝ}
    (opened : IsOpen O) (seen : S⊆O) (same : EqOn f g O) (paid : JetBudget J width O S g R) :
    JetBudget J width O S f R := by
  refine ⟨paid.1.congr (fun _ h => same h),paid.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (opened.mem_nhds (seen hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj y hy

/-- A common price book validates every later pulse graph and material
Fourier table. The terminal ratio pays the individual normalized
derivative price. The zeroth-order payment uses the pre-held cap. -/
theorem explicit_ratio_installed_window
    (z : NativeInteger n pos Nmin) (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (dcut ds σ : Site → M → ℝ)
    (hsf : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf j)) (hds : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds s))
    (hd : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (dcut s))
    (outer : ∀ s, tsupport (dcut s)⊆interior {x | ds s x=1})
    (inner : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s)⊆Icc 0 1)
    (layer : ∀ s, tsupport (dcut s)⊆interior {x | σ s x=1} ∧ tsupport (σ s)⊆interior {x | ds s x=1})
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M
      (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (mix : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (ε strength : ℝ) (hstrength : 1≤strength) (weights : Fin k → M → ℝ)
    (P : M → Eu d) (hP : ∀ x,Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) P x))
    (weak : Fin k → M → Eu d) (hn : ∀ i x, weights i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |weights i x|≤1) (unit : ∀ i x, weights i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (seen : K⊆U) (chart : U⊆e.target)
    (debit : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (J : ℕ) (B a C : ℝ) (ha : 0<a) (hC : 0≤C) :
    let inv := (e.symm : Eu n → M)
    let data := innerPulseRecipe «D» raw z choices ρ θ ds σ ε strength weights
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
      restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x) ε
    let four := nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds inv) dcut inv mix
      (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
    let N := d+(«D».beforePulse+1)
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) four
    WholePaymentFirsts «D» z choices raw sf dcut ds mix code (fun g c x => ψ g c x) ε Φ →
    (∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.phase j)) → ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase →
    ∀ fund : plan.Entry → ℝ, (∀ a, 0<fund a) →
    ∃ coef : Label four → ℝ, (∀ i,0<coef i) ∧ ∃ proj>0, ∃ mask : Label four → ℝ,
    ∀ (slots : ↥four.residual → Bool × Fin 2 → ℝ) (cov initial : MainPacket.Event (Label four) N → ℝ)
      (u : M → Eu d) (b : M → Eu («D».beforePulse+1)) (δ : ℝ)
      (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu («D».beforePulse+1)) ∞ b)
      (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x)) (door : ProjectionDoor (n:=n) P u)
      (source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n)
        (fun x => normalSpace (I:=IM n) P (e.symm x))) (r : Fin «D».beforePulse → OldWidth)
      (rp : OldWidth) (slope cap : ℝ), (rp:ℝ)≤1 → 0<slope →
      let T := registeredTerminalFourier «D» source z raw inv
      let cols := actualGraphColumns data P u b δ hi door weak hn
      let F := Reference.referenceGraph u b δ
      let heights := fun i => slope*(r i:ℝ)
      let μp := slope*(rp:ℝ)
      let st := realize (n:=n) data cols F r heights rp μp
      let ctr := data.inChart e
      let bank := cols.inChart e
      let pre := ordinaryPrefix (n:=n) ctr bank (F ∘ inv) r heights «D».beforePulse
      let post := pulseStep (n:=n) ctr bank pre rp μp
      let menu := ordinaryInventory bank (fun j x => ctr.weight j x • bank.weak j x)
      ∀ doors : ∀ i≤«D».beforePulse, ProjectionDoor (n:=n) (st i).F (st (i+1)).F,
        (st «D».beforePulse).InChart pre e U → (st («D».beforePulse+1)).InChart post e U →
        ContDiffOn ℝ ∞ pre.F U → ContDiffOn ℝ ∞ post.F U →
        JetBudget (J+1) rp U U (PulseStageMetricBudget.oldError post.F slope (pulseFittedArray ctr bank pre rp μp)) cap →
        WeightedJetBound (J+2) rp U (fderiv ℝ post.F) C →
        (∀ x∈U, fderiv ℝ post.F x∈firstJets (ordinaryReserves B a («D».beforePulse+1)).1
          (ordinaryReserves B a («D».beforePulse+1)).2) →
        (∀ j, ContDiffOn ℝ ∞ (post.read (menu j)) U ∧ WeightedJetBound (J+1) rp U (post.read (menu j)) C ∧
          ∀ x∈U, post.read (menu j) x∈firstJetNormal (fderiv ℝ post.F x)) →
        let L := fun x => realizedTerminalSplit data P u b δ hu hb hi door weak hn hw unit r heights rp μp doors (inv x)
        let physical := (st («D».beforePulse+1)).F ∘ inv
        let phase := terminalHistoryPhase data inv
        let size := terminalHistoryStrength data cols (st «D».beforePulse) rp inv
        let main := carriedMainPacket T four L id
        let charges := plan.slowCharge (main.amplitude (receivingScale four (fun i x => terminalNamedAxis (L x) i) size))
        (∀ i : plan.Entry, JetBudget (J+1) rp U K (charges i) (fund i)) →
        (∀ i : plan.Entry,∀ x∈K,|charges i x|≤ initial i.1) →
          ∀ start : Window (Register n) (Label four) (Fin «D».beforePulse) (Fin 2) n N N,
            (∀ i : plan.Entry,(start.scale:ℝ)/(rp:ℝ)≤(1+fund i)⁻¹) →
            (start.scale:ℝ)≤rp → (start.scale:ℝ)≤1 → slope*(start.scale:ℝ)≤1 →
            IsOpen start.domain → start.observations⊆start.domain → MapsTo start.point start.domain U →
            MapsTo start.point start.observations K →
            let a' := (ordinaryReserves B a («D».beforePulse+1)).2
            let inversePrice := 2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a'^2)⁻¹ (2^(J+1)*C^2) (J+1)
            let mprice := nativeMainPrices four rp mask slots C proj J N «D».beforePulse
            let base := {start with plan:=plan,amplitudePrice:=fund,amplitudeWidth:=fun _ => rp,
              mainPrices:=mprice,tangentPrices:=nativeTangentPrices (n:=n) rp cov inversePrice,
              C:=strength,t:=(start.scale:ℝ)/(rp:ℝ),μ:=slope*(start.scale:ℝ),eOld:=cap,oldPrice:=C,
              columnPrice:=fun _ => C,coeffPrice:=fun i => coef i.1*mprice.mask i.1*mprice.accel i.1,
              mainError:=fun i => (2:ℝ)^J*mprice.transport i.1,donorError:=fun _ => (2:ℝ)^J*C}
            let w := withNativeTangentLift (carriedTerminalWindow T four L id id phase size physical base)
            (∀ (i : ↥four.residual) (c : Bool × Fin 2), JetBudget (J+1) rp U (w.point '' w.observations)
              (post.read (fun x => graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader P u door (inv x))
                (if c.1 then T.sinAccel i x c.2 else T.cosAccel i x c.2))) (slots i c)) →
            (∀ o, JetBudget (J+1) rp U (w.point '' w.observations)
              (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o) (cov o)) →
            w.Valid J K U initial ∧
              (explicitWindowPrices four J «D».beforePulse N mask coef proj C inversePrice slots cov).Covers w := by
  classical
  intro inv data Φ four N plan firsts ordinary pulse fund positive
  let orig := fundedMaterialPhase «D» z raw inv four
  have phasesRegular := fundedMaterialPhase_smooth «D» z raw hr four e he U chart
  obtain ⟨coef,coefPos,coefficients⟩ := native_terminal_coefficient_prices (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) (d:=N) (N:=N) J orig K U compact opened seen phasesRegular
  have pull (g : M → ℝ) (reg : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) : ContDiffOn ℝ ∞ (g ∘ inv) U :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono chart
  have cut (i : MasterEntry four) : ContDiffOn ℝ ∞ (four.cutoff i.2.1) U := pull _ (hd i.2.1.val)
  have res (i : ↥four.residual) : ContDiffOn ℝ ∞ (four.residualMask i) U :=
    pull _ (installedOptionalMask_smooth «D» sf ds hsf hds i.val)
  let Msk : Label four → Eu n → ℝ := Sum.elim (fun j : ↥four.residual => four.residualMask j)
    (fun j : MasterEntry four => four.cutoff j.2.1)
  have smask (j : Label four) : ContDiffOn ℝ ∞ (Msk j) U := by
    cases j with
    | inl i => exact res i
    | inr i => exact cut i
  obtain ⟨mask,_,maskBill⟩ := fixed_packet_field_prices Msk K U compact opened seen smask (J+1)
  let rr := ordinaryReserves B a («D».beforePulse+1)
  have rpos : 0<rr.2 := price_reserve_positive B a ha («D».beforePulse+1)
  obtain ⟨proj,positiveProj,packets⟩ := nativeMainPrices_valid (n:=n) (N:=N) (m:=«D».beforePulse)
    (W:=fun x => normalSpace (I:=IM n) P (e.symm x)) (Reg:=Register n) (Ord:=Ord) (Res:=OldLabel n)
    («Ax» := Fin («D».beforePulse+1)) (Mode := PublicMode n) («Site» := Site) J rr.1 rr.2 C rpos hC
  refine ⟨coef,coefPos,proj,positiveProj,mask,?_⟩
  intro slots cov initial u b δ hu hb hi door source r rp slope cap pulseWidth hL T cols F heights μp st ctr bank
    pre post menu doors before after preReg postReg old df gap inventory L physical phase size main charges paid height
    start terminal fit small μsmall domain obs points inK a' inversePrice mprice base w extra covBill
  have equalPhase : main.phase=orig := carried_phase_fundedMaterialPhase «D» z raw inv source four L
  have regular (i : Label four) : ContDiffOn ℝ ∞ (main.phase i) U := by
    rw [equalPhase]
    exact phasesRegular i
  let S := w.point '' w.observations
  have seenU : S⊆U := by rintro _ ⟨y,hy,rfl⟩; exact points (obs hy)
  have seenK : S⊆K := by rintro _ ⟨y,hy,rfl⟩; exact inK hy
  let horizontal := fun x => graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader P u door (inv x))
  have reads := realizedPacket_material_readings data P u b δ hu hb hi hP door weak hn hw unit r heights rp μp
    e he U opened chart post postReg rr.1 rr.2 rpos gap doors after
  let axes := fun i => post.read (packetNamedSeed cols i ∘ inv)
  have axesPaid (i : Fin («D».beforePulse+1)) : JetBudget (J+1) rp U S (axes i) C := by
    let all := native_named_inventory_price (J:=J+1) post bank (fun j x => ctr.weight j x • bank.weak j x)
      rp U S seenU C inventory
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [axes,packetNamedSeed,Fin.lastCases_last] using all (Fin.last «D».beforePulse)
    · simpa only [axes,packetNamedSeed,Fin.lastCases_castSucc] using all j.castSucc
  have mainPrice : w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t :=
    packets rp U opened w.center w.scale w.observations w.t le_rfl seenU T four L id post postReg gap df
      reads.2.1 axes reads.1 axesPaid (fun x => (horizontal x).toContinuousLinearMap) reads.2.2.2 mask slots
      (maskBill rp pulseWidth U S Subset.rfl seenK) extra
  let bare := carriedTerminalWindow T four L id id phase size physical base
  have tangentPrice : w.tangentPrices.Valid w.tangent J U w.observations w.center w.scale w.t :=
    nativeTangentPrices_valid (J:=J) bare (st («D».beforePulse+1)) post e he U opened chart after postReg
      domain obs points rp fit le_rfl rr.1 rr.2 C rpos hC gap df cov covBill
  have ht : (start.scale:ℝ)/(rp:ℝ)≤1 := (div_le_one rp.property).mpr fit
  have budget := realized_window_old_shape_rows data P u b δ hu hb hi door weak hn hw unit r rp slope hL e he U opened
    chart ordinary pulse T four id id base rfl fit domain obs points ht cap C doors before after preReg postReg old inventory mainPrice
  have geom := realizedTerminalWindow_geometry data P u b δ hu hb hi door weak hn hw unit r heights rp μp e he U opened
    chart post B a ha postReg gap T four id id base points doors after
  have background := native_window_old_prices (J:=J) base (st («D».beforePulse+1)) post e he U opened chart after postReg
    domain obs points rp fit C df.1 df
  let radial := fun x : M => ‖pulseK data cols (st «D».beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)‖
  have phases : (fun i => (fun u => Φ u i) ∘ inv)=phase := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [phase,terminalHistoryPhase,Fin.lastCases_last] <;> rfl
    · simp only [phase,terminalHistoryPhase,Fin.lastCases_castSucc] <;> rfl
  have sizes : (fun i => paidHistoryStrength «D» σ strength radial i ∘ inv)=size := by
    funext i x
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change radial (inv x)=1*radial (inv x)
      rw [one_mul]
    · simp only [paidHistoryStrength,Function.comp_apply,size,terminalHistoryStrength,Fin.lastCases_castSucc] <;> rfl
  have payment := native_payment_validity «D» z choices raw sf dcut ds σ outer (fun s => (inner s).1) layer ψ sub
    mix code ε Φ firsts strength radial source debit e he L physical base fund (fun _ => rp) (fun y hy => chart (points hy))
  rw [phases,sizes] at payment
  have axis (i : Fin «D».beforePulse) :
      JetBudget (J+1) rp U S (fun x => terminalNamedAxis (L x) i.castSucc) C :=
    chart_price_congr opened seenU (reads.1 i.castSucc) (axesPaid i.castSucc)
  have donor (j : Fin «D».beforePulse) : JetBudget (J+1) nativeScale w.domain w.observations (w.donorColumn j) C :=
    lastPhysicalBudget_native w U rp fit points _ _ (axis j)
  have slow (j : Fin «D».beforePulse) : positiveJets J w.observations (w.donorColumn j) (w.t*C) := by
    apply previous_width_positiveJets J w.observations (fun x => terminalNamedAxis (L x) j.castSucc) w.center w.scale rp fit C df.1
    intro i hi y hy
    exact (axis j).2.2 (i+1) (by omega) _ ⟨y,hy,rfl⟩
  have amplitude (i : w.plan.Entry) : ContDiffOn ℝ (J+1:ℕ)
      (w.plan.slowCharge (w.main.amplitude w.receiverSize) i) U := (paid i).1
  constructor
  · exact {
    openDomain := domain
    observed := obs
    material := points
    compactMaterial := inK
    scale_le := small
    μ_pos := mul_pos hL start.scale.property
    μ_le := μsmall
    C_ge := hstrength
    t_nonneg := (div_pos start.scale.property rp.property).le
    t_le := ht
    oldError_nonneg := old.2.1
    regularOld := background.1
    oldJets := background.2.1
    regularMain := mainPrice
    regularTangent := tangentPrice
    regularDonor := fun j => (donor j).1
    donorUnit := fun j y _ => (geom.2.2.2.1 j y).le
    nonnegColumn := fun _ => df.1
    slowColumn := slow
    perpendicular := payment.1
    split := payment.2.1
    measured := payment.2.2.1
    actualLift := geom.1
    injectiveOld := geom.2.1
    differentiableNormal := native_terminal_normal_regular w J K U compact opened seen regular domain obs points inK
      small ht mainPrice amplitude (fun j => (donor j).1)
    normality := geom.2.2.1
    supportPlateau := payment.2.2.2
    regularAmplitude := amplitude
    boundedAmplitude := fun i x hx => height i x (seenK hx)
    positiveAmplitudePrice := fun i => (positive i).le
    slowAmplitude := fun i j _ hj x hx => (paid i).2.2 j hj x (seenK hx)
    amplitudeRatio := terminal
    coefficients := coefficients w equalPhase domain obs points inK small ht mainPrice
    mainRows := budget.1
    donorRows := budget.2 }
  · exact explicitWindowPrices_covers four J «D».beforePulse N mask coef proj C inversePrice slots cov rp w
      rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms explicit_ratio_installed_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
