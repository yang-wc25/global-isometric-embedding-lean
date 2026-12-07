import CriticalEmbedding.SignedPencils.P03.NativeExactRotationAtlas
import CriticalEmbedding.SignedPencils.P04.RegisteredPhysicalMarkColumns
import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedNativeWindow

/-! # Both signs on the carried four-column packet selected by one raw rotation

The weak graph seed and the moving weak basis are chosen together at each
core before the rotation. The optional inventory and the funded master
inventory modify disjoint fields of the same installed packet.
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
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket GlobalEmbedding.NormalPolar
open scoped InnerProductSpace BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory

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

theorem native_carried_exact_field_election {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q : ℕ}
    (D : NativeInventory (IM n) M n pos) (raw : D.Inputs → M → ℝ) (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n (D.beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n)) (metric : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (win : NativeBasicRankWindow D raw z mc ρ sf θ donor sw bM metric lo hi δ C code)
    (hlarge : exactNativeGroupThreshold≤n) (θsw : Fin 2 → M → ℝ)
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
    (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin (d-n))) (χ : Fin D.beforePulse → M → ℝ)
    (pay : Donor → Fin D.beforePulse)
    (hP : ContMDiff (IM n) (IM d) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM d) P x))
    (hdim : d=n+(n-1))
    (R cutoff : OldLine n → M × ℝ → ℝ) (A₀ : OldLine n → M × ℝ → Eu 4 →L[ℝ] Eu d)
    (hnA : ∀ t j v, A₀ j t v∈normalSpace (I := IM n) P t.1)
    (hΩ : ∀ q t j v, referenceNormalSprayGlobalFamily (I := IM n) P Prod.fst R cutoff A₀ q t j v∈normalSpace (I := IM n) P t.1)
    (hR : ∀ j t, 0<R j t) (hRs : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (cutoff j))
    (hA : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,Eu 4 →L[ℝ] Eu d) ∞ (A₀ j))
    (henergy : ∀ t j, (∑ k : Fin 4, ‖A₀ j t (EuclideanSpace.single k 1)‖^2)=R j t^2)
    (plateau : ∀ t : M × ℝ, t.2∈Icc lo hi → ∀ j, cutoff j t=1)
    (rank : ∀ t : M × ℝ, t.2∈Icc lo hi → ∀ j,
      3≤finrank ℝ (((A₀ j t).codRestrict (normalSpace (I := IM n) P t.1) (hnA t j)).toLinearMap.range)) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM n) P Prod.fst R cutoff A₀
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ atlas : NativeCompactMarkAtlas D.atlas n lo hi,
      (∀ mark : PaidMark n M lo hi,
        let B := NativeStress.nativeOriginalHeldOperator D raw z mc ρ θ donor sw δ C code ε mark
        let t : M × ℝ := (mark.1,mark.2.2.val)
        let cols := fun j => ((A₀ j t).codRestrict (normalSpace (I := IM n) P t.1) (hnA t j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual D raw z sf sw mark.1 cols mark.2.1).domRestrict B.ker)) →
      let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let acc := fun x => pulseK data cols (st D.beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∃ frame : atlas.ids → ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x,
      ∃ seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
      (∀ i, recipeInitialColumns names F (seed i) cols.weak=cols) ∧
      ∃ radius>0, ∃ elected : Set (RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu d))),
      (∀ᵐ ω, ω∈Metric.closedBall 0 radius → ω∈elected) ∧
      ∀ Φ : (t : M × ℝ) → OldLine n → Eu 4 →L[ℝ] normalSpace (I:=IM n) P t.1,
      ∀ (i : atlas.ids) (doors : ∀ j≤D.beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      let center := atlas.center i
      let inv := registeredMaterialChartMap (I:=IM n) (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
      let pulse := fun x => data.pulseAmplitude (inv x)*‖acc (inv x)‖
      let B := fun (j : OldLine n) (x : Eu n) => Φ (inv x,pulse x) j
      ∀ source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) (fun x => normalSpace (I:=IM n) P (inv x)),
      let src := registeredElectedFourier D raw z source inv
      let fourM := registeredFundedMasterData base layout.target recv (fun s => donor s ∘ inv) δ C det
      let four := registeredOptionalInventory D sf sw inv fourM
      let valid := actualGraphColumns_valid data P u graph δ₀ hu hb hiu door wk hw wt unit
      let carr := realize_carries data cols F r μ rp up valid doors (D.beforePulse+1)
      let L := fun x => realizedTerminalSplit data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)
      let fields := fun i y => g (inv y) i
      let strength := fun (i : Fin (D.beforePulse+1)) x => Fin.lastCases (pulse x) (fun j => data.amplitude j (inv x)) i
      ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d+(D.beforePulse+1)) (d+(D.beforePulse+1)),
      let w := carriedTerminalWindow (registeredFourSlotData src B) four L id pay fields strength ((st (D.beforePulse+1)).F ∘ inv) initial
      let axes := fun y => recipeCarriedAxes F (seed i) (st (D.beforePulse+1)) carr (inv (w.point y))
      let f := recipeTerminalFrame names data χ inv w.point axes acc
      let order := nativeMeasuredSlotOrder D
      ∀ (y : Eu n) (hx : w.point y∈(extChartAt (IM n) (center:M)).target),
      let x := w.point y
      ∀ hs : pulse x∈Icc lo hi,
      let mark := registeredPhysicalPaidMark D raw (inv x) (w.scale:ℝ) ⟨pulse x,hs⟩
      let lift := (nativeClosedAngleMark_onto mark).choose
      lift∈atlas.core i →
      let a := nativeLiftCoordinates (I:=IM n) (center:M) lift
      let A := registeredNamedGroupData names order w f (ordinaryPositionOrder names f rfl) Fin.castSucc bM
        (registeredSolvedSlotMatrix bM fields) (fun j => Pi.single j 1) y
      let j := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)).toLinearEquiv.trans
        (physicalCoefficientTensorEquiv bM)
      let β := nativeChartTerminalLabel D raw z bM (center:M) (terminalCovectorBasis bM) a.1
      let mask := nativeChartTerminalMask D (center:M) sf sw a.1
      let slow := nativeOpenSlowPoint (I:=IM n) (center:M) a
      let G := fun l => (frame i slow.1).symm (Φ slow l (nativeFiniteAccelerationRows z a l 0))
      slow=(inv x,pulse x) ∧ A.primal=bM ∧ A.split=registeredNamedOutputSplit (registeredFundedOrder names order) ∧
        A.held=nativeAtlasHeld D raw z bM mc ρ θ donor sw δ C code lo hi ε atlas i a ∧
        (∀ h, registeredPrimitiveResidual A h=∑ l, originalMaskedSquareEntry (terminalCovectorBasis bM) β mask l h • G l) ∧
        A.residual=(exactColumnResidual (terminalCovectorBasis bM) β mask G).toLinearMap ∧
        (∀ ω∈elected, G=nativeFrameFourierRead z P R cutoff A₀ hΩ (center:M) (frame i) 0 (0,ω,a) →
          RegisteredSignedGroupPair A j β mask) := by
  classical
  intro Ω axis recv det layout old off
  let template := {registeredFundedMasterData base layout.target recv (fun _ _ => 0) δ C det with residual := Finset.univ}
  have hrest : d-n=n-1 := by omega
  obtain ⟨ηA,κ,hηA,hκ,elect⟩ := native_basic_window_exact_registered_election
    (Reg := Register n) (Lab := InstalledPacket.Label template) (Donor := Donor) (Copy := Copy)
    (S := Tensor) (F := Eu q) (q₁ := q) (m₁ := D.beforePulse) (s₁ := D.beforePulse+1)
    (v₁ := D.beforePulse+1) (d₁ := d+(D.beforePulse+1)) (p₁ := d+(D.beforePulse+1))
    (D := D) (raw := raw) (z := z) (b := bM) (m := mc) (ρ := ρ) (θ := θ) (d := donor)
    (ds := sw) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (sf := sf) (hr := hr)
    (f := P) (R := R) (χ := cutoff) (A := A₀) (hnA := hnA) (hΩ := hΩ)
    hlarge hrest hdim θsw coords K O pwidth hsite metric win hP hiP hR hRs hχ hA henergy
  obtain ⟨ηB,hηB,reg⟩ := native_solved_slot_window D raw z mc ρ sf θ donor sw bM metric lo hi δ C code
    (nativeExact_of_basic_window D raw z mc ρ sf θ donor sw bM metric δ C code win)
  refine ⟨min ηA ηB,κ,lt_min hηA hηB,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,atlas,H,chooseRaw⟩ := elect ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hreg := reg ε (by simpa only [abs_of_pos hε.1] using hε.2.trans (min_le_right _ ηB))
  refine ⟨floor,atlas,?_⟩
  intro epi g data F cols st acc
  have fibers (i : atlas.ids) := (exists_registered_carried_graph_seed data P u graph δ₀ hu hb hiu hP hiP
    door wk hw wt unit names (H.anchor i)).2.2
  choose frame seed same smooth smoothSeed axisEq using fibers
  obtain ⟨radius,hrad,good⟩ := chooseRaw (fun _ => bM) frame smooth plateau rank epi
  let elected : Set (RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu d))) := {ω |
    ∀ i a, a∈atlas.K i → nativeExactRegisteredAt
      (Reg := Register n) (Lab := InstalledPacket.Label template) (Donor := Donor) (Copy := Copy)
      (S := Tensor) (F := Eu q) (q₁ := q) (m₁ := D.beforePulse) (s₁ := D.beforePulse+1)
      (v₁ := D.beforePulse+1) (d₁ := d+(D.beforePulse+1)) (p₁ := d+(D.beforePulse+1))
      D raw z bM mc ρ θ donor sw δ C code lo hi ε sf atlas i bM
      (nativeFrameFourierRead z P R cutoff A₀ hΩ (atlas.center i:M) (frame i) 0 (0,ω,a)) a}
  refine ⟨frame,seed,same,radius,hrad,elected,?_,?_⟩
  · filter_upwards [good] with ω hω
    exact fun hball => (hω hball).1
  intro Φ i doors center inv pulse B source src fourM four valid carr L fields strength initial
    w axes f order y hx x hs mark lift hlift a A j β mask printedSlow modelG
  have ha : a∈atlas.K i := ⟨lift,hlift,rfl⟩
  have hmark : atlas.decode i a=mark :=
    (nativeLiftDecode_coordinates (center:M) i.val.2.2 lift (atlas.source i lift hlift)).trans
      (nativeClosedAngleMark_onto mark).choose_spec
  have coord : x=a.1 := by
    have hm : lift.1=inv x := congrArg Prod.fst (nativeClosedAngleMark_onto mark).choose_spec
    change x=(extChartAt (IM n) (center:M)) lift.1
    rw [hm]
    exact ((extChartAt (IM n) (center:M)).right_inv hx).symm
  have physical : (atlas.decode i a).2.1=physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
      (w.scale:ℝ) (atlas.decode i a).1 := by
    simpa only [hmark] using (rfl : mark.2.1=physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) (w.scale:ℝ) mark.1)
  have shared (k : Fin (d-n)) : axes y (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr k)))) =
      terminalWeakReader (L x) (frame i (inv x) (EuclideanSpace.basisFun (Fin (d-n)) ℝ k)) := by
    have incl := (realizedTerminalSplit_registeredWeak data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)).1
    rw [show terminalWeakReader (L x)=_ from incl]
    exact axisEq i (st (D.beforePulse+1)) carr (inv x) k
  have hcol := registered_carried_native_primitive_at D raw z sf sw atlas i a ha source B fourM
    L id names order data χ (fun x => frame i (inv x)) axes acc y w rfl shared coord physical
    (ordinaryPositionOrder names f rfl) Fin.castSucc bM (registeredSolvedSlotMatrix bM fields) (fun j => Pi.single j 1)
  have slow : nativeOpenSlowPoint (I:=IM n) (center:M) a=(inv x,pulse x) :=
    (nativeOpenSlowPoint_on_core D atlas i a ha).trans
      (congrArg (fun p : PaidMark n M lo hi => (p.1,p.2.2.val)) hmark)
  have values (l : OldLine n) : modelG l =
      (frame i (inv x)).symm (B l x (nativeFiniteAccelerationRows z a l 0)) := by
    let read (v : M × ℝ) := (frame i v.1).symm (Φ v l (nativeFiniteAccelerationRows z a l 0))
    exact congrArg read slow
  have hheld : A.held=nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε mark
      (materialChartBasis bM ((extChartAt (IM n) (center:M)).map_target hx)) order := by
    let source' := registeredFourSlotData source B
    let packet := registeredFourSlotData src B
    let base' := registeredOptionalInventory D sf sw inv base
    let angles (l : Fin (verticalSlotCount n)) (a : Fin (count n)) (k : Fin 2) :=
      registered_elected_chart_primaries D raw hr z source' (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
        bM x hx (w.scale:ℝ) (⟨pulse x,hs⟩ : Icc lo hi) (recv (order l)) a k
    have hpulse := registered_physical_mark_pulse D raw names data χ inv id w.point axes acc w.C ε (w.scale:ℝ) y hs
    apply registered_original_held_table j D raw z mc ρ θ donor sw δ C code ε mark id hr
      data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up inv packet base' names order χ acc off
      doors (seed i) (same i) w rfl (ordinaryPositionOrder names f rfl) Fin.castSucc bM
      (registeredSolvedSlotMatrix bM fields) (fun j => Pi.single j 1) y bM center
      ((extChartAt (IM n) (center:M)).map_target hx)
    · rfl
    · exact fun l => hpulse.2 (order l)
    · intro l k
      exact (DFunLike.congr_fun (registered_solved_recipe_first recipe g names χ inv w.point axes acc bM y (order l))
        (bM k)).trans ((registered_material_chart_first (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
          bM x hx (fun m => g m (order l)) (hreg (order l))).2 k)
    · exact fun l a k => (angles l a k).1
    · exact fun l a k => (angles l a k).2.1
    · exact fun l a k t => (angles l a k).2.2 t
  have tableEq (p p' : PaidMark n M lo hi) (eq : p=p')
      (hp : p.1∈(extChartAt (IM n) (center:M)).source)
      (hp' : p'.1∈(extChartAt (IM n) (center:M)).source) :
      nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε p (materialChartBasis bM hp) order =
      nativeMeasuredTable D raw z mc ρ θ donor sw δ C code ε p' (materialChartBasis bM hp') order := by
    subst p'
    rfl
  have held : A.held=nativeAtlasHeld D raw z bM mc ρ θ donor sw δ C code lo hi ε atlas i a :=
    hheld.trans ((tableEq mark (atlas.decode i a) hmark.symm _ _).trans
      (nativeAtlasHeld_on_core D raw z bM mc ρ θ donor sw δ C code lo hi ε atlas i a ha).symm)
  have primitive (h) : registeredPrimitiveResidual A h=
      ∑ l, originalMaskedSquareEntry (terminalCovectorBasis bM) β mask l h • modelG l := by
    simpa only [values] using hcol h
  refine ⟨slow,rfl,rfl,held,primitive,registered_residual_eq_exact_columns A β mask modelG primitive,?_⟩
  intro ω selected matchReadings
  exact (selected i a ha).2 A j rfl held (fun h => by simpa only [← matchReadings] using primitive h)

/-- Apply the field formula to every raw parameter of the first spray.
The selected parameters retain the two original signed charts. -/
theorem native_carried_exact_group_election {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q : ℕ}
    (D : NativeInventory (IM n) M n pos) (raw : D.Inputs → M → ℝ) (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n (D.beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n)) (metric : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (win : NativeBasicRankWindow D raw z mc ρ sf θ donor sw bM metric lo hi δ C code)
    (hlarge : exactNativeGroupThreshold≤n) (θsw : Fin 2 → M → ℝ)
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
    (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin (d-n))) (χ : Fin D.beforePulse → M → ℝ)
    (pay : Donor → Fin D.beforePulse)
    (hP : ContMDiff (IM n) (IM d) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM d) P x))
    (hdim : d=n+(n-1))
    (R cutoff : OldLine n → M × ℝ → ℝ) (A₀ : OldLine n → M × ℝ → Eu 4 →L[ℝ] Eu d)
    (hnA : ∀ t j v, A₀ j t v∈normalSpace (I := IM n) P t.1)
    (hΩ : ∀ q t j v, referenceNormalSprayGlobalFamily (I := IM n) P Prod.fst R cutoff A₀ q t j v∈normalSpace (I := IM n) P t.1)
    (hR : ∀ j t, 0<R j t) (hRs : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (cutoff j))
    (hA : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,Eu 4 →L[ℝ] Eu d) ∞ (A₀ j))
    (henergy : ∀ t j, (∑ k : Fin 4, ‖A₀ j t (EuclideanSpace.single k 1)‖^2)=R j t^2)
    (plateau : ∀ t : M × ℝ, t.2∈Icc lo hi → ∀ j, cutoff j t=1)
    (rank : ∀ t : M × ℝ, t.2∈Icc lo hi → ∀ j,
      3≤finrank ℝ (((A₀ j t).codRestrict (normalSpace (I := IM n) P t.1) (hnA t j)).toLinearMap.range)) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM n) P Prod.fst R cutoff A₀
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ atlas : NativeCompactMarkAtlas D.atlas n lo hi,
      (∀ mark : PaidMark n M lo hi,
        let B := NativeStress.nativeOriginalHeldOperator D raw z mc ρ θ donor sw δ C code ε mark
        let t : M × ℝ := (mark.1,mark.2.2.val)
        let cols := fun j => ((A₀ j t).codRestrict (normalSpace (I := IM n) P t.1) (hnA t j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual D raw z sf sw mark.1 cols mark.2.1).domRestrict B.ker)) →
      let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let acc := fun x => pulseK data cols (st D.beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∃ frame : atlas.ids → ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x,
      ∃ seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
      (∀ i, recipeInitialColumns names F (seed i) cols.weak=cols) ∧
      ∃ radius>0, ∃ elected : Set (RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu d))),
      (∀ᵐ ω, ω∈Metric.closedBall 0 radius → ω∈elected) ∧
      ∀ ω, ∀ (i : atlas.ids) (doors : ∀ j≤D.beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      let center := atlas.center i
      let inv := registeredMaterialChartMap (I:=IM n) (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
      let pulse := fun x => data.pulseAmplitude (inv x)*‖acc (inv x)‖
      let B := fun (j : OldLine n) (x : Eu n) => (Ω (originalSprayRawDecode (OldLine n) d ω) (inv x,pulse x) j).codRestrict
        (normalSpace (I:=IM n) P (inv x)) (hΩ _ _ j)
      ∀ source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) (fun x => normalSpace (I:=IM n) P (inv x)),
      let src := registeredElectedFourier D raw z source inv
      let fourM := registeredFundedMasterData base layout.target recv (fun s => donor s ∘ inv) δ C det
      let four := registeredOptionalInventory D sf sw inv fourM
      let valid := actualGraphColumns_valid data P u graph δ₀ hu hb hiu door wk hw wt unit
      let carr := realize_carries data cols F r μ rp up valid doors (D.beforePulse+1)
      let L := fun x => realizedTerminalSplit data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)
      let fields := fun i y => g (inv y) i
      let strength := fun (i : Fin (D.beforePulse+1)) x => Fin.lastCases (pulse x) (fun j => data.amplitude j (inv x)) i
      ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d+(D.beforePulse+1)) (d+(D.beforePulse+1)),
      let w := carriedTerminalWindow (registeredFourSlotData src B) four L id pay fields strength ((st (D.beforePulse+1)).F ∘ inv) initial
      let axes := fun y => recipeCarriedAxes F (seed i) (st (D.beforePulse+1)) carr (inv (w.point y))
      let f := recipeTerminalFrame names data χ inv w.point axes acc
      let order := nativeMeasuredSlotOrder D
      ∀ (y : Eu n) (hx : w.point y∈(extChartAt (IM n) (center:M)).target),
      let x := w.point y
      ∀ hs : pulse x∈Icc lo hi,
      let mark := registeredPhysicalPaidMark D raw (inv x) (w.scale:ℝ) ⟨pulse x,hs⟩
      let lift := (nativeClosedAngleMark_onto mark).choose
      lift∈atlas.core i →
      let a := nativeLiftCoordinates (I:=IM n) (center:M) lift
      let A := registeredNamedGroupData names order w f (ordinaryPositionOrder names f rfl) Fin.castSucc bM
        (registeredSolvedSlotMatrix bM fields) (fun j => Pi.single j 1) y
      let j := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)).toLinearEquiv.trans
        (physicalCoefficientTensorEquiv bM)
      let β := nativeChartTerminalLabel D raw z bM (center:M) (terminalCovectorBasis bM) a.1
      let mask := nativeChartTerminalMask D (center:M) sf sw a.1
      let G := nativeFrameFourierRead z P R cutoff A₀ hΩ (center:M) (frame i) 0 (0,ω,a)
      A.primal=bM ∧ A.split=registeredNamedOutputSplit (registeredFundedOrder names order) ∧
        A.held=nativeAtlasHeld D raw z bM mc ρ θ donor sw δ C code lo hi ε atlas i a ∧
        (∀ h, registeredPrimitiveResidual A h=∑ l, originalMaskedSquareEntry (terminalCovectorBasis bM) β mask l h • G l) ∧
        A.residual=(exactColumnResidual (terminalCovectorBasis bM) β mask G).toLinearMap ∧
        (ω∈elected → RegisteredSignedGroupPair A j β mask) := by
  classical
  intro Ω axis recv det layout old off
  obtain ⟨η,κ,hη,hκ,physical⟩ := native_carried_exact_field_election (Donor:=Donor) (Copy:=Copy)
    D raw hr z mc ρ sf θ donor sw lo hi δ C code bM metric win hlarge θsw coords K O pwidth hsite
    recipe P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up base names χ pay
    hP hiP hdim R cutoff A₀ hnA hΩ hR hRs hχ hA henergy plateau rank off
  refine ⟨η,κ,hη,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,atlas,run⟩ := physical ε hε
  refine ⟨floor,atlas,?_⟩
  intro epi g data F cols st acc
  obtain ⟨frame,seed,same,radius,hr,elected,hae,all⟩ := run epi
  refine ⟨frame,seed,same,radius,hr,elected,hae,?_⟩
  intro ω i doors center inv pulse B source src fourM four valid carr L fields strength initial
    w axes f order y hx x hs mark lift hlift a A j β mask G
  let Φ := fun (t : M × ℝ) (l : OldLine n) => (Ω (originalSprayRawDecode (OldLine n) d ω) t l).codRestrict
    (normalSpace (I:=IM n) P t.1) (hΩ _ t l)
  obtain ⟨_,hpr,hsp,hheld,hcol,hres,groups⟩ := all Φ i doors source initial y hx hs hlift
  exact ⟨hpr,hsp,hheld,hcol,hres,fun selected => groups ω selected rfl⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_carried_exact_field_election
#print axioms CriticalEmbedding.SignedPencils.P03.native_carried_exact_group_election
