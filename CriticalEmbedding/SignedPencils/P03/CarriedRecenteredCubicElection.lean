import CriticalEmbedding.SignedPencils.P03.NativeRecenteredCubicMarks

/-! # Original carried material windows supply both cubic markers

The chart variable is the physical installation variable. Its torus lift
based at the marked point uses the actual change of the original slow
phases divided by the original scale. The remaining held contribution
to the leading jet is retained as a field on this material chart.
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

theorem native_carried_elected_cubic_marks {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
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
      ∃ ω : RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu d)),
      let A' := fun j t => Ω (originalSprayRawDecode (OldLine n) d ω) t j
      let Ψ := referenceNormalSprayGlobalFamily (I:=IM n) P Prod.fst R cutoff A'
      ∃ hn' : ∀ t j v, A' j t v∈normalSpace (I:=IM n) P t.1,
      ∃ hΨ : ∀ b t j v, Ψ b t j v∈normalSpace (I:=IM n) P t.1,
      (∀ t j, Ψ 0 t j=A' j t) ∧
      (∀ b t j, (∑ k : Fin 4, ‖Ψ b t j (EuclideanSpace.single k 1)‖^2)=R j t^2) ∧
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
      ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d+(D.beforePulse+1)) (d+(D.beforePulse+1)),
      let w := fun (Φ : (t : M × ℝ) → OldLine n → Eu 4 →L[ℝ] normalSpace (I:=IM n) P t.1) =>
        carriedTerminalWindow (registeredFourSlotData src (fun j x => Φ (inv x,pulse x) j))
          four L id pay fields strength ((st (D.beforePulse+1)).F ∘ inv) initial
      let axes := fun t => recipeCarriedAxes F (seed i) (st (D.beforePulse+1)) carr (inv (initial.point t))
      let f := recipeTerminalFrame names data χ inv initial.point axes acc
      let order := nativeMeasuredSlotOrder D
      let packet := fun Φ t => registeredNamedGroupData names order (w Φ) f (ordinaryPositionOrder names f rfl) Fin.castSucc bM
        (registeredSolvedSlotMatrix bM fields) (fun j => Pi.single j 1) t
      let square := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)).toLinearEquiv.trans
        (physicalCoefficientTensorEquiv bM)
      let slow := fun t => (inv (initial.point t),pulse (initial.point t))
      let reader := fun t => (frame i (slow t).1).symm.toContinuousLinearEquiv
      let β := fun t => nativeChartTerminalLabel D raw z bM (center:M) (terminalCovectorBasis bM) (initial.point t)
      let mask := fun t => nativeChartTerminalMask D (center:M) sf sw (initial.point t)
      let field := fun (q : OldLine n → Eu 4 →L[ℝ] Eu d) (t : M × ℝ) j =>
        (Ψ q t j).codRestrict (normalSpace (I:=IM n) P t.1) (hΨ q t j)
      let actual := fun (v : (OldLine n → Eu 4 →L[ℝ] Eu d) × Eu n) => packet (field v.1) v.2
      ∀ y : Eu n, let x := initial.point y
      x∈(extChartAt (IM n) (center:M)).target → ∀ hs : pulse x∈Icc lo hi,
      let mark := registeredPhysicalPaidMark D raw (inv x) (initial.scale:ℝ) ⟨pulse x,hs⟩
      let lift := (nativeClosedAngleMark_onto mark).choose
      lift∈atlas.core i →
      let a := nativeLiftCoordinates (I:=IM n) (center:M) lift
      let marks := fun t : Eu n => (initial.point t,fun j => a.2.1 j +
        (masterSlowMap axis raw (slow t).1 j - masterSlowMap axis raw (slow y).1 j)/(initial.scale:ℝ),
        (slow t).2)
      ∀ heldJet : Eu n → Eu n →L[ℝ] Tensor →L[ℝ] Eu q,
      let jet := fun (v : (OldLine n → Eu 4 →L[ℝ] Eu d) × Eu n) =>
        let incl := (actual (0,v.2)).split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (Fin (verticalSlotCount n) → ℝ) (Eu (d-n)))
        heldJet v.2 + residualShapeDerivative square (β v.2) (mask v.2) incl
          (fun l => reader v.2 (field v.1 (slow v.2) l (nativeFiniteAccelerationRows z (marks v.2) l 1)))
      ∀ stress : ((actual (0,y)).full square).ker, stress≠0 →
      ∃ plus minus : CoordinatedReferenceCubicMarkRows (Y:=Eu (d-n)) (IM:=IM n) n
        P Prod.fst R cutoff A' square (fun v => (actual v).full square) jet y,
        plus.y=slow y ∧ minus.y=slow y ∧ HEq plus.reader (reader y) ∧ HEq minus.reader (reader y) ∧
        plus.stress=stress ∧ minus.stress=stress ∧ plus.sign=1 ∧ minus.sign= -1 ∧
        plus.β=β y ∧ minus.β=β y ∧ plus.mask=mask y ∧ minus.mask=mask y := by
  classical
  intro Ω axis recv det layout old off
  obtain ⟨η,κ,hη,hκ,build⟩ := native_carried_exact_field_election (Donor:=Donor) (Copy:=Copy)
    D raw hr z mc ρ sf θ donor sw lo hi δ C code bM metric win hlarge θsw coords K O pwidth hsite
    recipe P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up base names χ pay
    hP hiP hdim R cutoff A₀ hnA hΩ hR hRs hχ hA henergy plateau rank off
  refine ⟨η,κ,hη,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,T,graphs⟩ := build ε hε
  refine ⟨floor,T,?_⟩
  intro epi g data F cols st acc
  obtain ⟨frame,seed,same,radius,hrad,elected,hae,bind⟩ := graphs epi
  obtain ⟨ω,selected,_,hN,hS,smooth,zero,energy,δ',hδ',all⟩ :=
    native_elected_recentered_cubic_field D z T P R cutoff A₀ hP hiP hR hRs hχ hA hnA henergy
      (fun i a _ => plateau (nativeFiniteSlowPoint D T i a) (T.decode i a).2.2.property)
      (fun i a _ => rank (nativeFiniteSlowPoint D T i a) (T.decode i a).2.2.property)
      elected radius hrad hae
  refine ⟨frame,seed,same,ω,hN,hS,zero,energy,?_⟩
  intro i doors center inv pulse source src fourM four valid carr L fields strength initial
    w axes f order packet square slow reader β mask field actual y x hx hs mark lift hlift a marks heldJet jet stress nonzero
  have ha : a∈T.K i := ⟨lift,hlift,rfl⟩
  have coord : x=a.1 := by
    have hl : lift.1=inv x := congrArg Prod.fst (nativeClosedAngleMark_onto mark).choose_spec
    change x=extChartAt (IM n) (center:M) lift.1
    rw [hl]
    exact ((extChartAt (IM n) (center:M)).right_inv hx).symm
  have fromAtlas : nativeOpenSlowPoint (I:=IM n) (center:M) a=slow y :=
    (bind (field 0) i doors source initial y hx hs hlift).1
  have marked : marks y=a := by
    apply Prod.ext
    · exact coord
    · apply Prod.ext
      · funext j
        simp only [marks,sub_self,zero_div,add_zero]
      · exact (congrArg Prod.snd fromAtlas).symm
  have fixedRank := (all 0 (Metric.mem_ball_self hδ') i a ha).1
  let ref := fun j t => Ω (originalSprayRawDecode (OldLine n) d ω) t j
  have hk (j : OldLine n) : 3≤finrank ℝ (((ref j (slow y)).codRestrict
      (normalSpace (I:=IM n) P (slow y).1) (hN (slow y) j)).toLinearMap.range) := by
    simpa only [← fromAtlas] using fixedRank j
  let held := nativeAtlasHeld D raw z bM mc ρ θ donor sw δ C code lo hi ε T i a
  let split := registeredNamedOutputSplit (registeredFundedOrder names order)
  have hlocal := native_recentered_registered_cubic_at z P R cutoff ref hN hS zero packet y slow marks reader
    β mask square heldJet bM split held (hR · (slow y)) (plateau (slow y) hs) hk
  refine hlocal ?_ stress nonzero
  intro Φ
  obtain ⟨t,hp,hsp,hh,primitive,_,group⟩ := bind Φ i doors source initial y hx hs hlift
  let readΦ (p : M × ℝ) (j : OldLine n) := (frame i p.1).symm (Φ p j (nativeFiniteAccelerationRows z a j 0))
  let readRef (p : M × ℝ) (j : OldLine n) := (frame i p.1).symm
    ⟨ref j p (nativeFiniteAccelerationRows z a j 0),hN p j _⟩
  have hb : nativeChartTerminalLabel D raw z bM (center:M) (terminalCovectorBasis bM) a.1=β y :=
    congrArg (nativeChartTerminalLabel D raw z bM (center:M) (terminalCovectorBasis bM)) coord.symm
  have hm : nativeChartTerminalMask D (center:M) sf sw a.1=mask y :=
    congrArg (nativeChartTerminalMask D (center:M) sf sw) coord.symm
  refine ⟨hp,hsp,hh,?_,?_⟩
  · intro h
    change registeredPrimitiveResidual (packet Φ y) h=∑ j, originalMaskedSquareEntry
      (terminalCovectorBasis bM) (β y) (mask y) j h • reader y (Φ (slow y) j (nativeFiniteAccelerationRows z (marks y) j 0))
    rw [marked]
    simpa only [hb,hm,fromAtlas] using primitive h
  · intro sameReading
    rw [← hb,← hm]
    apply group ω selected
    funext j
    change readΦ (nativeOpenSlowPoint (I:=IM n) (center:M) a) j=readRef (nativeOpenSlowPoint (I:=IM n) (center:M) a) j
    rw [fromAtlas]
    have match := congrFun sameReading j
    change reader y (Φ (slow y) j (nativeFiniteAccelerationRows z (marks y) j 0))=
      reader y (((ref j (slow y)).codRestrict (normalSpace (I:=IM n) P (slow y).1) (hN (slow y) j))
        (nativeFiniteAccelerationRows z (marks y) j 0)) at match
    rw [marked] at match
    exact match

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_carried_elected_cubic_marks
