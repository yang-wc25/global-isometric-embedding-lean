import CriticalEmbedding.SignedPencils.P03.NativeRegisteredAtlasElection
import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedNativeWindow

/-! # Signed group charts on the actual carried registered graph

Fix the native positive measuring interval before the finite atlas and
the installation scale. On the common raw ball every material core uses
the same rotation. The solved-coordinate carried graph supplies its full
held table, while the original native window supplies both signs of every
nonzero stress. The bindings refer to the positive-scale registered data
at that same raw parameter and material mark.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.Incidence MeasureTheory Filter
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,Eu n)
local notation "Modes" n:arg => Fin 2 × Fin (count n)
local notation "Width" => FiniteInstallationFamily.Scale

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold (IM n) ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _
private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local notation "Marks" => HeldChartMark (Eu n) (n/20)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Tensor" => Eu ((n+1).choose 2)
local notation "Held" => PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)
local notation "PencilJ" => 13603*(Nat.sqrt n+1)
local notation "Erase" => (31*n+9)/10

theorem native_carried_registered_signed_atlas {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q rest : ℕ}
    (D : NativeInventory (IM n) M n pos) (raw : D.Inputs → M → ℝ) (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n (D.beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n)) (metric : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (win : NativeBasicRankWindow D raw z mc ρ sf θ donor sw bM metric lo hi δ C code)
    (hlarge : 6400*(2048+1)≤n) (θsw : Fin 2 → M → ℝ)
    (coords : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (pwidth : ℝ)
    (hsite : InstalledRewrittenSites (I := IM n) pos D.name raw coords ρ sf θ θsw K O donor sw pwidth)
    (recipe : Recipe M D.beforePulse k) (P u : M → Eu d) (graph : M → Eu (D.beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d) ∞ u) (hb : ContMDiff (IM n) (IM (D.beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin D.beforePulse → Width) (μ : Fin D.beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin (D.beforePulse+1)) (Modes n) (RetainedSite n (D.beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin rest)) (χ : Fin D.beforePulse → M → ℝ)
    (pay : Donor → Fin D.beforePulse)
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    {N : ℕ} (f₀ : M → Eu N) (π : Y → M)
    (R χ₀ : OldLine n → Y → ℝ) (A₀ : OldLine n → Y → Eu 4 →L[ℝ] Eu N)
    (hnA : ∀ y i x, A₀ i y x∈normalSpace (I := IM n) f₀ (π y))
    (hΩ : ∀ q y i x, referenceNormalSprayGlobalFamily (I := IM n) f₀ π R χ₀ A₀ q y i x∈normalSpace (I := IM n) f₀ (π y))
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n)
    (hJ : ((PencilJ : ℕ) : ℝ)≤c*Real.sqrt (n : ℝ))
    (hf₀ : ContMDiff (IM n) (IM N) ∞ f₀)
    (hinj₀ : ∀ x, Function.Injective (mfderiv (IM n) (IM N) f₀ x))
    (hπ : ContMDiff IY (IM n) ∞ π) (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ₀ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ, Eu 4 →L[ℝ] Eu N) ∞ (A₀ i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A₀ i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (hrest : rest=n-1) :
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    (∀ s x, x ∈ tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x = 0) →
    let template := registeredFundedMasterData base layout.target recv (fun _ _ => 0) δ C det
    let primal := bM.map (ContinuousLinearEquiv.refl ℝ (Eu n)).symm.toLinearEquiv
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ atlas : NativeCompactMarkAtlas D.atlas n lo hi,
      ∀ Pchart : (i : atlas.ids) → RegisteredNativeMeasurementChart (Register n)
        (InstalledPacket.Label template) Donor Copy Tensor (Eu q) (Eu rest) Marks
        n q D.beforePulse (D.beforePulse+1) (D.beforePulse+1) (d+(D.beforePulse+1)) (d+(D.beforePulse+1))
        (n/20) Erase primal (nativeAtlasHeld D raw z bM mc ρ θ donor sw δ C code lo hi ε atlas i)
        f₀ π R χ₀ A₀ hnA hΩ,
      (∀ i, (Pchart i).K=atlas.K i) →
      ∃ γ>0, ∀ t : ℝ, 0<t → t<γ →
      ∀ᵐ ξ : RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu N)), ξ∈Metric.closedBall 0 γ →
      ∀ i : atlas.ids,
      let center := atlas.center i
      let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let accel := fun x => pulseK data cols (st D.beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∀ (doors : ∀ i≤D.beforePulse, ProjectionDoor (n:=n) (st i).F (st (i+1)).F)
        (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x), recipeInitialColumns names F seed cols.weak = cols →
      let inv := registeredMaterialChartMap (I:=IM n) (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
      ∀ source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) (fun x => normalSpace (I:=IM n) P (inv x)),
      let T := registeredElectedFourier D raw z source inv
      let four := registeredFundedMasterData base layout.target recv (fun s => donor s ∘ inv) δ C det
      let valid := actualGraphColumns_valid data P u graph δ₀ hu hb hiu door wk hw wt unit
      let carr := realize_carries data cols F r μ rp up valid doors (D.beforePulse+1)
      let L := fun x => realizedTerminalSplit data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)
      let fields := fun i y => g (inv y) i
      let strength := fun (i : Fin (D.beforePulse+1)) x => Fin.lastCases
        (data.pulseAmplitude (inv x) * ‖accel (inv x)‖) (fun a => data.amplitude a (inv x)) i
      ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d+(D.beforePulse+1)) (d+(D.beforePulse+1)),
      let w := carriedTerminalWindow T four L id pay fields strength ((st (D.beforePulse+1)).F ∘ inv) initial
      let axes := fun y => recipeCarriedAxes F seed (st (D.beforePulse+1)) carr (inv (w.point y))
      let f := recipeTerminalFrame names data χ inv w.point axes accel
      let order := nativeMeasuredSlotOrder D
      ∀ (y : Eu n) (hx : w.point y ∈ (extChartAt (IM n) (center:M)).target),
      let x := w.point y
      let strength₀ := data.pulseAmplitude (inv x)*‖accel (inv x)‖
      ∀ hs : strength₀ ∈ Icc lo hi,
      let mark := registeredPhysicalPaidMark D raw (inv x) (w.scale:ℝ) ⟨strength₀,hs⟩
      let A := registeredNamedGroupData names order w f (ordinaryPositionOrder names f rfl) Fin.castSucc primal
        (registeredSolvedSlotMatrix primal fields) (fun i => Pi.single i 1) y
      let lift := (nativeClosedAngleMark_onto mark).choose
      lift∈atlas.core i →
      let a := nativeLiftCoordinates (I := IM n) (center:M) lift
      let z' := (a,(Pchart i).vel (t,ξ,a))
      let β := nativeChartTerminalLabel D raw z bM (center : M) (terminalCovectorBasis primal) a.1
      let mask := nativeChartTerminalMask D (center : M) sf sw a.1
      (Pchart i).data (t,ξ,a)=A →
      (Pchart i).β t z'=β → (Pchart i).mask t z'=mask →
      RegisteredSignedGroupPair A (Pchart i).tensor β mask := by
  classical
  intro axis recv det layout old off template primal
  have hex := nativeExact_of_basic_window D raw z mc ρ sf θ donor sw bM metric δ C code win
  obtain ⟨ηₕ,hηₕ,held⟩ := registered_carried_native_held_window (Ord := Ord) (Donor := Donor) (Copy := Copy)
    D raw hr z mc ρ sf θ donor sw lo hi δ C code bM metric hex recipe P u graph δ₀ hu hb hiu door
    wk hw wt unit r μ rp up base names χ pay off
  have hV : finrank ℝ (Eu rest)=n-1 := by simpa only [finrank_euclideanSpace_fin] using hrest
  have hpos : 1≤n/20 := by omega
  obtain ⟨ηₑ,κ,hηₑ,hκ,rotate⟩ := native_basic_window_registered_rotation
    (Reg := Register n) (Lab := InstalledPacket.Label template) (Donor := Donor) (Copy := Copy)
    (S := Tensor) (F := Eu q) (V := Eu rest)
    (q₁ := q) (m₁ := D.beforePulse) (s₁ := D.beforePulse+1) (v₁ := D.beforePulse+1)
    (d₁ := d+(D.beforePulse+1)) (p₁ := d+(D.beforePulse+1))
    (J₁ := PencilJ) (b₁ := n/20) (e₁ := Erase) (l := n/20)
    (D := D) (raw := raw) (z := z) (b := bM) (m := mc) (ρ := ρ) (θ := θ) (d := donor) (ds := sw)
    (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (sf := sf) (metric := metric) (hraw := hr)
    (f := f₀) (π := π) (R := R) (χ := χ₀) (A := A₀) (hnA := hnA) (hΩ := hΩ)
    hlarge θsw coords K O pwidth hsite win c hc hn hJ hf₀ hinj₀ hπ hR hRs hχ hA henergy hpos hV le_rfl
  refine ⟨min ηₕ ηₑ,κ,lt_min hηₕ hηₑ,hκ,?_⟩
  intro ε hε
  have hεₕ : ε∈Ioc 0 ηₕ := ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  obtain ⟨floor,atlas,terminal,hrotation⟩ := rotate ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  refine ⟨floor,atlas,?_⟩
  intro Pchart hK
  obtain ⟨γ,hγ,hraw⟩ := hrotation (fun _ => primal) Pchart hK
  refine ⟨γ,hγ,?_⟩
  intro t ht htγ
  filter_upwards [hraw t ht htγ] with ξ hξ
  intro hball i center g data F cols st accel doors seed same inv source T four valid carr L
    fields strength initial w axes f order y hx x strength₀ hs mark A lift hlift a z' β mask hdata hβ hmask
  have ha : a∈atlas.K i := ⟨lift,hlift,rfl⟩
  have hmark : mark=atlas.decode i a :=
    ((nativeLiftDecode_coordinates (center:M) i.val.2.2 lift (atlas.source i lift hlift)).trans
      (nativeClosedAngleMark_onto mark).choose_spec).symm
  have hB := held ε hεₕ center doors seed same source initial y hx hs
  let mark₀ := atlas.decode i a
  have coreMem := (atlas.K_point i a ha).1
  have hrows : A.held=nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε mark₀
      (materialChartBasis bM coreMem) (nativeMeasuredSlotOrder D) := by
    change A.held=nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε mark
      (materialChartBasis bM ((extChartAt (IM n) (center:M)).map_target hx)) order at hB
    have sameTable (p p' : PaidMark n M lo hi) (eq : p=p')
        (hp : p.1∈(extChartAt (IM n) (center : M)).source)
        (hp' : p'.1∈(extChartAt (IM n) (center : M)).source) :
        nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε p (materialChartBasis bM hp) order =
        nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε p' (materialChartBasis bM hp') order := by
      subst p'
      rfl
    exact hB.trans (sameTable mark mark₀ hmark ((extChartAt (IM n) (center:M)).map_target hx) coreMem)
  have hp : A.primal=primal := rfl
  have hpr : ((Pchart i).data (t,ξ,a)).primal=primal :=
    by simpa only [hdata] using hp
  have htab : ((Pchart i).data (t,ξ,a)).held=nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε mark₀
      (materialChartBasis bM coreMem) (nativeMeasuredSlotOrder D) :=
    by simpa only [hdata] using hrows
  have elected := (hξ hball).1 i a ha hpr htab
  change RegisteredMaterialGroupConclusion ((Pchart i).data (t,ξ,a)) (Pchart i).tensor
    ((Pchart i).β t z') ((Pchart i).mask t z') PencilJ (n/20) Erase (n/20) at elected
  rw [hdata,hβ,hmask] at elected
  obtain ⟨hβ₀,hmask₀,_,hinputs,hindices,_⟩ := terminal i a ha primal
  have hlabels : β=nativeRegisteredTerminalLabel D raw z bM mark₀ center coreMem A.primal := hβ₀
  have hmasks : mask=fun j => installedOptionalMask D sf sw j mark₀.1 := hmask₀
  rw [hlabels,hmasks] at elected ⊢
  exact native_registered_signed_groups_at D raw z mc ρ sf θ donor sw bM δ C code
    ε mark₀ center coreMem A (Pchart i).tensor hrows hinputs hindices elected

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_carried_registered_signed_atlas
