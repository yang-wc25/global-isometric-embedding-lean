import CriticalEmbedding.SignedPencils.P03.NativeBufferedPolarElection
import CriticalEmbedding.SignedPencils.P03.CarriedPhysicalFieldRows

/-!
# The registered carried packet on a selected slow buffer

The original measured rows determine the entire held block. Each elected
normal field determines the true four Fourier columns of its carried
packet. A common raw rotation on the finite set of fields produces both
signed groups of each such packet on its material buffer.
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

local notation "Raw" => RealChartSpace (finrank ℝ (NormalCoefficientParameters n))
local notation "Slow" => M × ℝ
local notation "d₀" => 2*n-1
local notation "NoCut" => (fun (_ : OldLine n) (_ : Slow) => (1:ℝ))
local notation "Tensor" => Eu ((n+1).choose 2)
local notation "Decode" => originalSprayRawDecode (OldLine n) d₀

/-- The carried packet takes continuous linear Fourier columns. Its
underlying normal linear map is exactly the selected rotated coefficient. -/
def nativeBufferedCarriedColumn {P : M → ReferenceAmbient n}
    (a₀ : UnitReferenceSeed (E := Eu n) P) (R : OldLine n → Slow → ℝ)
    (a : NormalCoefficientParameters n) (ω : Raw) (v : Slow) (j : OldLine n) :
    Eu 4 →L[ℝ] normalSpace (I := IM n) P v.1 :=
  (nativeRotatedBufferedColumn a₀ R NoCut a (Decode ω) v j).toContinuousLinearMap

@[simp] theorem nativeBufferedCarriedColumn_apply {P : M → ReferenceAmbient n}
    (a₀ : UnitReferenceSeed (E := Eu n) P) (R : OldLine n → Slow → ℝ)
    (a : NormalCoefficientParameters n) (ω : Raw) (v : Slow) (j : OldLine n) (u : Eu 4) :
    nativeBufferedCarriedColumn a₀ R a ω v j u =
      nativeRotatedBufferedColumn a₀ R NoCut a (Decode ω) v j u := rfl

/-- A material point in a prescribed pulse buffer has its closed-angle
representative in the very same buffer of every native chart which owns
that lift. The chart choice leaves the material point and pulse intact. -/
theorem native_carried_buffer_core_of_lift (A : FiniteJetAtlas (IM n) M)
    {lo hi : ℝ} (T : NativeCompactMarkAtlas A n lo hi) (i : T.ids)
    (U : Set (M × Icc lo hi)) (p : PaidMark n M lo hi) (hU : (p.1,p.2.2)∈closure U)
    (v : NativeClosedAngleMark n M lo hi) (hp : nativeClosedAngleMark_toPaid v=p) (hv : v∈T.core i) :
    nativeLiftCoordinates (I:=IM n) (T.center i:M) v∈nativeBufferedMarkCore T i U := by
  let y := nativeLiftCoordinates (I:=IM n) (T.center i:M) v
  have hy : y∈T.K i := ⟨v,hv,rfl⟩
  have eq : T.decode i y=p :=
    (nativeLiftDecode_coordinates (T.center i:M) i.val.2.2 v (T.source i v hv)).trans hp
  have slow : nativeSlabPoint T i y=(p.1,p.2.2) :=
    congrArg (fun x : PaidMark n M lo hi => (x.1,x.2.2)) eq
  exact ⟨hy,slow.symm ▸ hU⟩

/-- At every paid mark the canonical angular lift has a neighborhood using
one buffered coefficient field and one native held chart. The neighborhood
is in the closed angular lift space, so endpoint representatives are kept. -/
theorem native_carried_material_buffer_neighborhood (A : FiniteJetAtlas (IM n) M)
    {lo hi : ℝ} (T : NativeCompactMarkAtlas A n lo hi) (J : Finset (M × Icc lo hi))
    (U : J → Set (M × Icc lo hi)) (hU : ∀ j,IsOpen (U j))
    (cover : (univ : Set (M × Icc lo hi))⊆⋃ j,U j) (p : PaidMark n M lo hi) :
    let v := (nativeClosedAngleMark_onto p).choose
    ∃ (i : T.ids) (j : J) (V : Set (NativeClosedAngleMark n M lo hi)),IsOpen V ∧ v∈V ∧
      ((p.1,p.2.2)∈U j) ∧ ∀ w∈V,w∈T.core i ∧ (w.1,w.2.2)∈U j ∧
        let y := nativeLiftCoordinates (I:=IM n) (T.center i:M) w
        y∈nativeBufferedMarkCore T i (U j) ∧ T.decode i y=nativeClosedAngleMark_toPaid w := by
  classical
  intro v
  obtain ⟨i,hv⟩ := T.covering v
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cover (mem_univ (p.1,p.2.2)))
  let slow := fun w : NativeClosedAngleMark n M lo hi => (w.1,w.2.2)
  have hc : Continuous slow := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have eq : slow v=(p.1,p.2.2) :=
    congrArg (fun x : PaidMark n M lo hi => (x.1,x.2.2)) (nativeClosedAngleMark_onto p).choose_spec
  let V := interior (T.core i) ∩ slow ⁻¹' U j
  refine ⟨i,j,V,isOpen_interior.inter ((hU j).preimage hc),⟨hv,eq.symm ▸ hj⟩,hj,?_⟩
  intro w hw
  have hw₁ : w∈T.core i := interior_subset hw.1
  have hw₂ : slow w∈U j := hw.2
  refine ⟨hw₁,hw₂,?_,?_⟩
  · exact native_carried_buffer_core_of_lift A T i (U j) (nativeClosedAngleMark_toPaid w)
      (subset_closure hw₂) w rfl hw₁
  · exact nativeLiftDecode_coordinates (T.center i:M) i.val.2.2 w (T.source i w hw₁)

/-! The physical material window and the finite buffer election use the same raw coefficients. -/

section CarriedRows

variable {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {k q : ℕ}
    (D : NativeInventory (IM n) M n pos) (raw : D.Inputs → M → ℝ) (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n (D.beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n))
    (recipe : Recipe M D.beforePulse k) (P u : M → Eu d₀) (graph : M → Eu (D.beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d₀) ∞ u) (hb : ContMDiff (IM n) (IM (D.beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d₀) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin D.beforePulse → Width) (μ : Fin D.beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin (D.beforePulse+1)) (Modes n) (RetainedSite n (D.beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin (d₀-n))) (χ : Fin D.beforePulse → M → ℝ)
    (pay : Donor → Fin D.beforePulse)
    (hP : ContMDiff (IM n) (IM d₀) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) P x))

/-- The rows and signed groups of the actual registered recipe, on a fixed held atlas.
The predicate records which buffer parameters the election may use at each bound. -/
def NativeCarriedBufferedGroupsAt
    (a₀ : UnitReferenceSeed (E := Eu n) P) (ε : ℝ) (atlas : NativeCompactMarkAtlas D.atlas n lo hi)
    (H : NativeHeldNormalAtlas (V := Eu (n-1)) D raw z bM mc ρ θ donor sw δ C code lo hi ε P atlas)
    (accepts : ℝ → NormalCoefficientParameters n → Prop) : Prop :=
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    let g := solvedScalarFamily layout sw old ε
    let data := registeredSolvedRecipe recipe g
    let F := referenceGraph u graph δ₀
    let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
    let st := realize (n:=n) data cols F r μ rp up
    let acc := fun x => pulseK data cols (st D.beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
    ∃ frame : atlas.ids → ∀ x, Eu (d₀-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x,
    ∃ seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
    (∀ i, recipeInitialColumns names F (seed i) cols.weak=cols) ∧
    (∀ i k, ContMDiffOn (IM n) (IM d₀) ∞ (fun x => (frame i x (EuclideanSpace.basisFun (Fin (d₀-n)) ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM n) P (H.anchor i))) ∧
    ∀ (O' : Set Slow) (R₀ : OldLine n → Slow → ℝ), IsOpen O' → univ ×ˢ Icc lo hi⊆O' →
    (∀ j,ContMDiffOn ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ) ∞ (R₀ j) O') →
    (∀ x s,s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) →
    ∀ bound>0, ∃ (R : OldLine n → Slow → ℝ) (J : Finset (M × Icc lo hi)) (U : J → Set (M × Icc lo hi))
      (buffer : J → NormalCoefficientParameters n),
      (∀ j,ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j y,0<R j y) ∧
      (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s),∀ j,R j y=R₀ j y) ∧
      (univ : Set (M × Icc lo hi))⊆⋃ j,U j ∧
      (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ accepts bound (buffer j)) ∧
      (∀ i,(⋃ j,nativeBufferedMarkCore atlas i (U j))=atlas.K i) ∧
      ∃ r₀>0,∀ᵐ ω : Raw,ω∈Metric.closedBall 0 r₀ →
      nativeBufferedPhysicalAtRaw a₀ D raw z mc ρ sf θ donor sw lo hi ε δ C code R NoCut J U buffer atlas ω ∧
      ∀ j₀ : J,let Φ := nativeBufferedCarriedColumn a₀ R (buffer j₀) ω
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
    ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d₀+(D.beforePulse+1)) (d₀+(D.beforePulse+1)),
    let w := carriedTerminalWindow (registeredFourSlotData src B) four L id pay fields strength ((st (D.beforePulse+1)).F ∘ inv) initial
    let axes := fun y => recipeCarriedAxes F (seed i) (st (D.beforePulse+1)) carr (inv (w.point y))
    let f := recipeTerminalFrame names data χ inv w.point axes acc
    let order := nativeMeasuredSlotOrder D
    ∀ (y : Eu n) (hx : w.point y∈(extChartAt (IM n) (center:M)).target),
    let x := w.point y
    ∀ hs : pulse x∈Icc lo hi,
    let mark := registeredPhysicalPaidMark D raw (inv x) (w.scale:ℝ) ⟨pulse x,hs⟩
    let lift := (nativeClosedAngleMark_onto mark).choose
    lift∈atlas.core i → (inv x,(⟨pulse x,hs⟩ : Icc lo hi))∈closure (U j₀) →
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
      RegisteredSignedGroupPair A j β mask

include hr hP hiP in
private theorem carried_groups_of_physical_window
    (a₀ : UnitReferenceSeed (E := Eu n) P) (ε : ℝ) (atlas : NativeCompactMarkAtlas D.atlas n lo hi)
    (H : NativeHeldNormalAtlas (V := Eu (n-1)) D raw z bM mc ρ θ donor sw δ C code lo hi ε P atlas)
    (accepts : ℝ → NormalCoefficientParameters n → Prop)
    (hcap : ∀ bound : ℝ, 0<bound → ∃ limit>0, ∀ a, ‖a‖<limit → accepts bound a) :
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    let template := {registeredFundedMasterData base layout.target recv (fun _ _ => 0) δ C det with residual := Finset.univ}
    nativeBufferedPhysicalWindow (Reg := Register n) (Lab := InstalledPacket.Label template)
      (Donor := Donor) (Copy := Copy) (S := Tensor) (F := Eu q) (q₁ := q)
      (m₁ := D.beforePulse) (s₁ := D.beforePulse+1) (v₁ := D.beforePulse+1)
      (d₁ := d₀+(D.beforePulse+1)) (p₁ := d₀+(D.beforePulse+1))
      a₀ D raw z mc ρ sf θ donor sw bM lo hi ε δ C code atlas H →
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    (∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x => solvedScalarFamily layout sw old ε x j)) →
    NativeCarriedBufferedGroupsAt (Copy := Copy) (D := D) (raw := raw) (z := z) (mc := mc)
      (ρ := ρ) (sf := sf) (θ := θ) (donor := donor) (sw := sw) (lo := lo) (hi := hi)
      (δ := δ) (C := C) (code := code) (bM := bM) (recipe := recipe) (P := P) (u := u)
      (graph := graph) (δ₀ := δ₀) (hu := hu) (hb := hb) (hiu := hiu) (door := door)
      (wk := wk) (hw := hw) (wt := wt) (unit := unit) (r := r) (μ := μ) (rp := rp)
      (up := up) (base := base) (names := names) (χ := χ) (pay := pay) a₀ ε atlas H accepts := by
  classical
  intro axis recv det layout old template physicalWindow off hreg
  unfold NativeCarriedBufferedGroupsAt
  intro axis' recv' det' layout' old' g data F cols st acc
  obtain ⟨frame,seed,same,smooth,rows⟩ := native_carried_physical_field_rows (Donor:=Donor) (Copy:=Copy)
    D raw hr z mc ρ sf θ donor sw lo hi δ C code bM recipe P u graph δ₀ hu hb hiu door wk hw wt unit
    r μ rp up base names χ pay hP hiP ε atlas H.anchor off hreg
  refine ⟨frame,seed,same,smooth,?_⟩
  intro O' R₀ hO sub hRs hRp bound hbnd
  obtain ⟨limit,hLimit,accept⟩ := hcap bound hbnd
  have hsize : d₀-n=n-1 := by omega
  obtain ⟨R,J,U,buffer,hsR,hposR,germ,covers,locals,cores,rad,hrad,selected⟩ :=
    native_buffered_physical_window_aligned a₀ D raw z mc ρ sf θ donor sw bM lo hi ε δ C code hsize
      atlas H physicalWindow (fun _ => bM) frame smooth O' R₀ hO sub hRs hRp limit hLimit
  refine ⟨R,J,U,buffer,hsR,hposR,germ,covers,
    fun j => ⟨(locals j).1,(locals j).2.1,accept (buffer j) (locals j).2.2⟩,cores,rad,hrad,?_⟩
  filter_upwards [selected] with ω elected
  intro hω
  obtain ⟨phys,groups⟩ := elected hω
  refine ⟨phys,?_⟩
  intro j₀ Φ i doors center inv pulse B source src fourM four valid carr L fields strength initial
    w axes f order y hx x hs mark lift hlift hbuf a A j β mask slow G
  have hasCore : a∈nativeBufferedMarkCore atlas i (U j₀) :=
    native_carried_buffer_core_of_lift D.atlas atlas i (U j₀) mark hbuf lift
      (nativeClosedAngleMark_onto mark).choose_spec hlift
  obtain ⟨hslow,hpr,hsp,hheld,hcolumns,hres⟩ := rows Φ i doors source initial y hx hs hlift
  have selectedAt := groups i j₀ a hasCore
  refine ⟨hslow,hpr,hsp,hheld,hcolumns,hres,?_⟩
  exact selectedAt.2 A j hpr hheld hcolumns

end CarriedRows

theorem native_carried_buffered_group_election {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {k q : ℕ}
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
    (recipe : Recipe M D.beforePulse k) (P u : M → Eu d₀) (graph : M → Eu (D.beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d₀) ∞ u) (hb : ContMDiff (IM n) (IM (D.beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d₀) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin D.beforePulse → Width) (μ : Fin D.beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin (D.beforePulse+1)) (Modes n) (RetainedSite n (D.beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin (d₀-n))) (χ : Fin D.beforePulse → M → ℝ)
    (pay : Donor → Fin D.beforePulse)
    (hP : ContMDiff (IM n) (IM d₀) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) P x)) :
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    ∃ a₀ : UnitReferenceSeed (E := Eu n) P, ∃ η κ : ℝ,0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ (atlas : NativeCompactMarkAtlas D.atlas n lo hi)
        (H : NativeHeldNormalAtlas (V := Eu (n-1)) D raw z bM mc ρ θ donor sw δ C code lo hi ε P atlas),
      let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let acc := fun x => pulseK data cols (st D.beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∃ frame : atlas.ids → ∀ x, Eu (d₀-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x,
      ∃ seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
      (∀ i, recipeInitialColumns names F (seed i) cols.weak=cols) ∧
      (∀ i k, ContMDiffOn (IM n) (IM d₀) ∞ (fun x => (frame i x (EuclideanSpace.basisFun (Fin (d₀-n)) ℝ k)).val)
        (nativePhysicalFrameWindow (I:=IM n) P (H.anchor i))) ∧
      ∀ (O' : Set Slow) (R₀ : OldLine n → Slow → ℝ), IsOpen O' → univ ×ˢ Icc lo hi⊆O' →
      (∀ j,ContMDiffOn ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ) ∞ (R₀ j) O') →
      (∀ x s,s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) →
      ∀ bound>0, ∃ (R : OldLine n → Slow → ℝ) (J : Finset (M × Icc lo hi)) (U : J → Set (M × Icc lo hi))
        (buffer : J → NormalCoefficientParameters n),
        (∀ j,ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j y,0<R j y) ∧
        (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s),∀ j,R j y=R₀ j y) ∧
        (univ : Set (M × Icc lo hi))⊆⋃ j,U j ∧
        (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖buffer j‖<bound) ∧
        (∀ i,(⋃ j,nativeBufferedMarkCore atlas i (U j))=atlas.K i) ∧
        ∃ r₀>0,∀ᵐ ω : Raw,ω∈Metric.closedBall 0 r₀ →
        nativeBufferedPhysicalAtRaw a₀ D raw z mc ρ sf θ donor sw lo hi ε δ C code R NoCut J U buffer atlas ω ∧
        ∀ j₀ : J,let Φ := nativeBufferedCarriedColumn a₀ R (buffer j₀) ω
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
      ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d₀+(D.beforePulse+1)) (d₀+(D.beforePulse+1)),
      let w := carriedTerminalWindow (registeredFourSlotData src B) four L id pay fields strength ((st (D.beforePulse+1)).F ∘ inv) initial
      let axes := fun y => recipeCarriedAxes F (seed i) (st (D.beforePulse+1)) carr (inv (w.point y))
      let f := recipeTerminalFrame names data χ inv w.point axes acc
      let order := nativeMeasuredSlotOrder D
      ∀ (y : Eu n) (hx : w.point y∈(extChartAt (IM n) (center:M)).target),
      let x := w.point y
      ∀ hs : pulse x∈Icc lo hi,
      let mark := registeredPhysicalPaidMark D raw (inv x) (w.scale:ℝ) ⟨pulse x,hs⟩
      let lift := (nativeClosedAngleMark_onto mark).choose
      lift∈atlas.core i → (inv x,(⟨pulse x,hs⟩ : Icc lo hi))∈closure (U j₀) →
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
        RegisteredSignedGroupPair A j β mask := by
  classical
  intro axis recv det layout old off
  let template := {registeredFundedMasterData base layout.target recv (fun _ _ => 0) δ C det with residual := Finset.univ}
  obtain ⟨a₀,ηA,κ,hηA,hκ,window⟩ := native_basic_window_buffered_physical
    (Reg := Register n) (Lab := InstalledPacket.Label template) (Donor := Donor) (Copy := Copy)
    (S := Tensor) (F := Eu q) (q₁ := q) (m₁ := D.beforePulse) (s₁ := D.beforePulse+1)
    (v₁ := D.beforePulse+1) (d₁ := d₀+(D.beforePulse+1)) (p₁ := d₀+(D.beforePulse+1))
    D raw z mc ρ sf θ donor sw bM metric lo hi δ C code hP hiP hlarge hr θsw coords K O pwidth hsite win
  obtain ⟨ηB,hηB,solved⟩ := native_solved_slot_window D raw z mc ρ sf θ donor sw bM metric lo hi δ C code
    (nativeExact_of_basic_window D raw z mc ρ sf θ donor sw bM metric δ C code win)
  refine ⟨a₀,min ηA ηB,κ,lt_min hηA hηB,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,atlas,H,physicalWindow⟩ := window ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hreg := solved ε (by simpa only [abs_of_pos hε.1] using hε.2.trans (min_le_right _ ηB))
  refine ⟨floor,atlas,H,?_⟩
  exact carried_groups_of_physical_window (hr := hr) (hP := hP) (hiP := hiP) (Copy := Copy) (D := D) (raw := raw) (z := z) (mc := mc)
      (ρ := ρ) (sf := sf) (θ := θ) (donor := donor) (sw := sw) (lo := lo) (hi := hi)
      (δ := δ) (C := C) (code := code) (bM := bM) (recipe := recipe) (P := P) (u := u)
      (graph := graph) (δ₀ := δ₀) (hu := hu) (hb := hb) (hiu := hiu) (door := door)
      (wk := wk) (hw := hw) (wt := wt) (unit := unit) (r := r) (μ := μ) (rp := rp)
      (up := up) (base := base) (names := names) (χ := χ) (pay := pay) a₀ ε atlas H
    (fun bound a => ‖a‖<bound) (fun bound hbnd => ⟨bound,hbnd,fun _ ha => ha⟩)
    physicalWindow off hreg

/-- Fix the reference seed before the score and solved-slot windows. At the chosen
coupling each carried group uses a parameter from that seed's own terminal ball. -/
theorem native_fixed_seed_carried_buffered_group_election {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {k q : ℕ}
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
    (recipe : Recipe M D.beforePulse k) (P u : M → Eu d₀) (graph : M → Eu (D.beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d₀) ∞ u) (hb : ContMDiff (IM n) (IM (D.beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d₀) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin D.beforePulse → Width) (μ : Fin D.beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin (D.beforePulse+1)) (Modes n) (RetainedSite n (D.beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin (d₀-n))) (χ : Fin D.beforePulse → M → ℝ)
    (pay : Donor → Fin D.beforePulse)
    (hP : ContMDiff (IM n) (IM d₀) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) P x))
    (a₀ : UnitReferenceSeed (E := Eu n) P) (ord : lo≤hi) :
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ (atlas : NativeCompactMarkAtlas D.atlas n lo hi)
        (H : NativeHeldNormalAtlas (V := Eu (n-1)) D raw z bM mc ρ θ donor sw δ C code lo hi ε P atlas),
      ∀ rad κframe : ℝ, 0<rad →
      ContMDiff (IM n) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z mc ρ θ sw ε) →
      NativeOptionalFramesOn D raw z sf sw bM mc ρ θ donor metric lo hi δ C code ε κframe →
      (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) rad,
        TerminalFieldsAt D raw z mc ρ sf θ donor sw lo hi δ C code a₀ a ε) →
      NativeCarriedBufferedGroupsAt (Copy := Copy) (D := D) (raw := raw) (z := z) (mc := mc)
      (ρ := ρ) (sf := sf) (θ := θ) (donor := donor) (sw := sw) (lo := lo) (hi := hi)
      (δ := δ) (C := C) (code := code) (bM := bM) (recipe := recipe) (P := P) (u := u)
      (graph := graph) (δ₀ := δ₀) (hu := hu) (hb := hb) (hiu := hiu) (door := door)
      (wk := wk) (hw := hw) (wt := wt) (unit := unit) (r := r) (μ := μ) (rp := rp)
      (up := up) (base := base) (names := names) (χ := χ) (pay := pay) a₀ ε atlas H
        (fun bound a => ‖a‖<bound ∧ a∈Metric.closedBall (0 : NormalCoefficientParameters n) rad ∧
          TerminalFieldsAt D raw z mc ρ sf θ donor sw lo hi δ C code a₀ a ε) := by
  classical
  intro axis recv det layout old off
  let template := {registeredFundedMasterData base layout.target recv (fun _ _ => 0) δ C det with residual := Finset.univ}
  obtain ⟨ηA,κ,hηA,hκ,window⟩ := native_fixed_seed_buffered_physical
    (Reg := Register n) (Lab := InstalledPacket.Label template) (Donor := Donor) (Copy := Copy)
    (S := Tensor) (F := Eu q) (q₁ := q) (m₁ := D.beforePulse) (s₁ := D.beforePulse+1)
    (v₁ := D.beforePulse+1) (d₁ := d₀+(D.beforePulse+1)) (p₁ := d₀+(D.beforePulse+1))
    a₀ D raw z mc ρ sf θ donor sw bM metric lo hi δ C code hP hiP hlarge hr θsw coords K O pwidth hsite win ord
  obtain ⟨ηB,hηB,solved⟩ := native_solved_slot_window D raw z mc ρ sf θ donor sw bM metric lo hi δ C code
    (nativeExact_of_basic_window D raw z mc ρ sf θ donor sw bM metric δ C code win)
  refine ⟨min ηA ηB,κ,lt_min hηA hηB,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,atlas,H,physicalWindow⟩ := window ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hreg := solved ε (by simpa only [abs_of_pos hε.1] using hε.2.trans (min_le_right _ ηB))
  refine ⟨floor,atlas,H,?_⟩
  intro rad κframe hrad solve frames fields
  apply carried_groups_of_physical_window (hr := hr) (hP := hP) (hiP := hiP) (Copy := Copy) (D := D) (raw := raw) (z := z) (mc := mc)
      (ρ := ρ) (sf := sf) (θ := θ) (donor := donor) (sw := sw) (lo := lo) (hi := hi)
      (δ := δ) (C := C) (code := code) (bM := bM) (recipe := recipe) (P := P) (u := u)
      (graph := graph) (δ₀ := δ₀) (hu := hu) (hb := hb) (hiu := hiu) (door := door)
      (wk := wk) (hw := hw) (wt := wt) (unit := unit) (r := r) (μ := μ) (rp := rp)
      (up := up) (base := base) (names := names) (χ := χ) (pay := pay) a₀ ε atlas H _ ?_
    (physicalWindow rad κframe hrad solve frames fields) off hreg
  intro bound hbnd
  refine ⟨min rad bound,lt_min hrad hbnd,?_⟩
  intro a ha
  have hball : a∈Metric.closedBall (0 : NormalCoefficientParameters n) rad := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ha.le.trans (min_le_left _ _)
  exact ⟨ha.trans_le (min_le_right _ _),hball,fields a hball⟩

/-- For an actual initial terminal point choose the buffer from its
material pulse before reading the four columns. All the derived packets
have the same point and scale as their initial window, so this choice
does not depend on the field subsequently placed in the packet. One
arbitrarily small common rotation works for every such choice. -/
theorem native_carried_material_picks_buffer {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {k q : ℕ}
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
    (recipe : Recipe M D.beforePulse k) (P u : M → Eu d₀) (graph : M → Eu (D.beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d₀) ∞ u) (hb : ContMDiff (IM n) (IM (D.beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d₀) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin D.beforePulse → Width) (μ : Fin D.beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin (D.beforePulse+1)) (Modes n) (RetainedSite n (D.beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin (d₀-n))) (χ : Fin D.beforePulse → M → ℝ)
    (pay : Donor → Fin D.beforePulse)
    (hP : ContMDiff (IM n) (IM d₀) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM d₀) P x)) :
    let axis := fundedTorusAxis n
    let recv := fundedReceiver D.name
    let det := restoredMasterCode z D.name recv (rowCode code)
    let layout := CoupledQuint.measuring pos D.name (upperSiteLabel (p:=D.beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z mc D.name ρ θ raw i x
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    ∃ a₀ : UnitReferenceSeed (E := Eu n) P, ∃ η κ : ℝ,0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor D raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ (atlas : NativeCompactMarkAtlas D.atlas n lo hi)
        (H : NativeHeldNormalAtlas (V := Eu (n-1)) D raw z bM mc ρ θ donor sw δ C code lo hi ε P atlas),
      let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let acc := fun x => pulseK data cols (st D.beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∃ frame : atlas.ids → ∀ x, Eu (d₀-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x,
      ∃ seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
      (∀ i, recipeInitialColumns names F (seed i) cols.weak=cols) ∧
      (∀ i k, ContMDiffOn (IM n) (IM d₀) ∞ (fun x => (frame i x (EuclideanSpace.basisFun (Fin (d₀-n)) ℝ k)).val)
        (nativePhysicalFrameWindow (I:=IM n) P (H.anchor i))) ∧
      ∀ (O' : Set Slow) (R₀ : OldLine n → Slow → ℝ), IsOpen O' → univ ×ˢ Icc lo hi⊆O' →
      (∀ j,ContMDiffOn ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ) ∞ (R₀ j) O') →
      (∀ x s,s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) →
      ∀ bound>0, ∃ (R : OldLine n → Slow → ℝ) (J : Finset (M × Icc lo hi)) (U : J → Set (M × Icc lo hi))
        (buffer : J → NormalCoefficientParameters n),
        (∀ j,ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j y,0<R j y) ∧
        (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s),∀ j,R j y=R₀ j y) ∧
        (univ : Set (M × Icc lo hi))⊆⋃ j,U j ∧
        (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖buffer j‖<bound) ∧
        (∀ i,(⋃ j,nativeBufferedMarkCore atlas i (U j))=atlas.K i) ∧
        ∃ r₀>0,∀ u₀>0,∀ prior : NormalCoefficientParameters n → Prop,
          (∀ᵐ ω : Raw,prior (Decode ω)) →
          ∃ ω∈Metric.ball (0 : Raw) (min u₀ r₀),prior (Decode ω) ∧
          nativeBufferedPhysicalAtRaw a₀ D raw z mc ρ sf θ donor sw lo hi ε δ C code R NoCut J U buffer atlas ω ∧
      ∀ (i : atlas.ids) (doors : ∀ j≤D.beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      let center := atlas.center i
      let inv := registeredMaterialChartMap (I:=IM n) (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
      let pulse := fun x => data.pulseAmplitude (inv x)*‖acc (inv x)‖
      ∀ source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) (fun x => normalSpace (I:=IM n) P (inv x)),
      let src := registeredElectedFourier D raw z source inv
      let fourM := registeredFundedMasterData base layout.target recv (fun s => donor s ∘ inv) δ C det
      let four := registeredOptionalInventory D sf sw inv fourM
      let valid := actualGraphColumns_valid data P u graph δ₀ hu hb hiu door wk hw wt unit
      let carr := realize_carries data cols F r μ rp up valid doors (D.beforePulse+1)
      let L := fun x => realizedTerminalSplit data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)
      let fields := fun i y => g (inv y) i
      let strength := fun (i : Fin (D.beforePulse+1)) x => Fin.lastCases (pulse x) (fun j => data.amplitude j (inv x)) i
      ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d₀+(D.beforePulse+1)) (d₀+(D.beforePulse+1)),
      ∀ (y : Eu n) (hx : initial.point y∈(extChartAt (IM n) (center:M)).target),
      let x := initial.point y
      ∀ hs : pulse x∈Icc lo hi,
      let mark := registeredPhysicalPaidMark D raw (inv x) (initial.scale:ℝ) ⟨pulse x,hs⟩
      let lift := (nativeClosedAngleMark_onto mark).choose
      lift∈atlas.core i →
      ∃ j₀ : J,(inv x,(⟨pulse x,hs⟩ : Icc lo hi))∈U j₀ ∧
        let Φ := nativeBufferedCarriedColumn a₀ R (buffer j₀) ω
        let B := fun (j : OldLine n) (x : Eu n) => Φ (inv x,pulse x) j
      let w := carriedTerminalWindow (registeredFourSlotData src B) four L id pay fields strength ((st (D.beforePulse+1)).F ∘ inv) initial
      let axes := fun y => recipeCarriedAxes F (seed i) (st (D.beforePulse+1)) carr (inv (w.point y))
      let f := recipeTerminalFrame names data χ inv w.point axes acc
      let order := nativeMeasuredSlotOrder D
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
        RegisteredSignedGroupPair A j β mask := by
  classical
  intro axis recv det layout old off
  obtain ⟨a₀,η,κ,hη,hκ,all⟩ := native_carried_buffered_group_election (Donor:=Donor) (Copy:=Copy)
    D raw hr z mc ρ sf θ donor sw lo hi δ C code bM metric win hlarge θsw coords K O pwidth hsite
    recipe P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up base names χ pay hP hiP off
  refine ⟨a₀,η,κ,hη,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,atlas,H,actual⟩ := all ε hε
  refine ⟨floor,atlas,H,?_⟩
  intro g data F cols st acc
  obtain ⟨frame,seed,same,smooth,run⟩ := actual
  refine ⟨frame,seed,same,smooth,?_⟩
  intro O' R₀ hO sub hRs hRp bound hbnd
  obtain ⟨R,J,U,buffer,hsR,hposR,germ,covers,locals,cores,rad,hrad,hgood⟩ :=
    run O' R₀ hO sub hRs hRp bound hbnd
  refine ⟨R,J,U,buffer,hsR,hposR,germ,covers,locals,cores,rad,hrad,?_⟩
  intro u₀ hu prior priorAE
  obtain ⟨ω,hω,hprior,phys,groups⟩ :=
    choose_registered_raw_from_full_measure Decode _ hrad hgood u₀ hu prior priorAE
  refine ⟨ω,hω,hprior,phys,?_⟩
  intro i doors center inv pulse source src fourM four valid carr L fields strength initial y hx
    x hs mark lift hlift
  let s : M × Icc lo hi := (inv x,⟨pulse x,hs⟩)
  obtain ⟨j₀,hbuf⟩ := mem_iUnion.mp (covers (mem_univ s))
  refine ⟨j₀,hbuf,?_⟩
  intro Φ B w axes f order a A j β mask slow G
  exact groups j₀ i doors source initial y hx hs hlift (subset_closure hbuf)

/-- The physical angle in an arbitrary small-scale material test has a
representative on one of these interior buffered charts and each angular
character is the one in the carried recipe. -/
theorem native_carried_buffered_material_angles {lo hi : ℝ}
    (D : NativeInventory (IM n) M n pos) (raw : D.Inputs → M → ℝ)
    {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (T : NativeCompactMarkAtlas D.atlas n lo hi)
    (J : Finset (M × Icc lo hi)) (U : J → Set (M × Icc lo hi)) (hU : ∀ j,IsOpen (U j))
    (cover : (univ : Set (M × Icc lo hi))⊆⋃ j,U j) (x : M) (s : ℝ) (pulse : Icc lo hi) :
    let p := registeredPhysicalPaidMark D raw x s pulse
    let lift := (nativeClosedAngleMark_onto p).choose
    ∃ (i : T.ids) (j : J),lift∈T.core i ∧ (x,pulse)∈U j ∧
      let y := nativeLiftCoordinates (I:=IM n) (T.center i:M) lift
      y∈nativeBufferedMarkCore T i (U j) ∧ T.decode i y=p ∧
        ∀ k,nativeFiniteMarkedAngle z y k=((installedOptionalScalar D raw z k x/s : ℝ) : Real.Angle) := by
  intro p lift
  obtain ⟨i,j,V,_,hv,hU',around⟩ := native_carried_material_buffer_neighborhood D.atlas T J U hU cover p
  obtain ⟨core,_,hy,heq⟩ := around lift hv
  have hp := heq.trans (nativeClosedAngleMark_onto p).choose_spec
  refine ⟨i,j,core,hU',hy,hp,?_⟩
  intro k
  let y := nativeLiftCoordinates (I:=IM n) (T.center i:M) lift
  have hphase : (T.decode i y).2.1=physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s (T.decode i y).1 := by
    rw [hp]
    rfl
  simpa only [hp] using native_finite_acceleration_material_angle D z raw T i y hy.1 s hphase k

end CriticalEmbedding.SignedPencils.P03
