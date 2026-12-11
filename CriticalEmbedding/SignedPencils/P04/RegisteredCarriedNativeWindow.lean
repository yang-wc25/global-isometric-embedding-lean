import CriticalEmbedding.SignedPencils.P04.RegisteredSolvedHeldFirsts

/-! # The actual carried held operator throughout the native D coupling window

The registered datum uses the original solved slots, fitted pulse
acceleration, native material chart, restored integer rows, named graph
seed and carried terminal window. Their concrete realization gives the
entire native measured table at its actual material pulse and torus mark.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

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
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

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

theorem registered_carried_native_held_window {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q rest : ℕ}
    («D» : NativeInventory (IM n) M n pos) (raw : «D».Inputs → M → ℝ) (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n («D».beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n)) (metric : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (win : NativeExactHeldWindow «D» raw z mc ρ sf θ donor sw bM metric lo hi δ C code)
    (recipe : Recipe M «D».beforePulse k) (P u : M → Eu d) (graph : M → Eu («D».beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d) ∞ u) (hb : ContMDiff (IM n) (IM («D».beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin «D».beforePulse → Width) (μ : Fin «D».beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (Modes n) (RetainedSite n («D».beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin rest)) (χ : Fin «D».beforePulse → M → ℝ)
    (pay : Donor → Fin «D».beforePulse) :
    let axis := fundedTorusAxis n
    let recv := fundedReceiver «D».name
    let det := restoredMasterCode z «D».name recv (rowCode code)
    let layout := CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z mc «D».name ρ θ raw i x
    (∀ s x, x ∈ tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x = 0) →
    ∃ η > (0 : ℝ), ∀ ε ∈ Ioc 0 η, let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let accel := fun x => pulseK data cols (st «D».beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∀ (center : «D».atlas.centers)
        (doors : ∀ i≤«D».beforePulse, ProjectionDoor (n:=n) (st i).F (st (i+1)).F)
        (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x), recipeInitialColumns names F seed cols.weak = cols →
      let inv := registeredMaterialChartMap (I:=IM n) (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
      ∀ source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) (fun x => normalSpace (I:=IM n) P (inv x)),
      let T := registeredElectedFourier «D» raw z source inv
      let four := registeredFundedMasterData base layout.target recv (fun s => donor s ∘ inv) δ C det
      let valid := actualGraphColumns_valid data P u graph δ₀ hu hb hiu door wk hw wt unit
      let carr := realize_carries data cols F r μ rp up valid doors («D».beforePulse+1)
      let L := fun x => realizedTerminalSplit data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)
      let fields := fun i y => g (inv y) i
      let strength := fun (i : Fin («D».beforePulse+1)) x => Fin.lastCases
        (data.pulseAmplitude (inv x) * ‖accel (inv x)‖) (fun a => data.amplitude a (inv x)) i
      ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d+(«D».beforePulse+1)) (d+(«D».beforePulse+1)),
      let w := carriedTerminalWindow T four L id pay fields strength ((st («D».beforePulse+1)).F ∘ inv) initial
      let axes := fun y => recipeCarriedAxes F seed (st («D».beforePulse+1)) carr (inv (w.point y))
      let f := recipeTerminalFrame names data χ inv w.point axes accel
      let order := nativeMeasuredSlotOrder «D»
      let primal := bM.map (ContinuousLinearEquiv.refl ℝ (Eu n)).symm.toLinearEquiv
      ∀ (y : Eu n) (hx : w.point y ∈ (extChartAt (IM n) (center:M)).target),
      let x := w.point y
      let strength₀ := data.pulseAmplitude (inv x)*‖accel (inv x)‖
      ∀ hs : strength₀ ∈ Icc lo hi,
      let mark := registeredPhysicalPaidMark «D» raw (inv x) (w.scale:ℝ) ⟨strength₀,hs⟩
      let A := registeredNamedGroupData names order w f (ordinaryPositionOrder names f rfl) Fin.castSucc primal
        (registeredSolvedSlotMatrix primal fields) (fun i => Pi.single i 1) y
      A.held = nativeMeasuredTable «D» raw z mc ρ θ donor sw δ C code ε mark
        (materialChartBasis bM ((extChartAt (IM n) (center:M)).map_target hx)) order := by
  intro axis recv det layout old off
  obtain ⟨η,hη,regular⟩ := native_solved_slot_window «D» raw z mc ρ sf θ donor sw bM metric lo hi δ C code win
  refine ⟨η,hη,?_⟩
  intro ε hε g data F cols st accel center doors seed same inv source T four valid carr L fields strength
    initial w axes f order primal y hx x strength₀ hs mark A
  let j := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)).toLinearEquiv.trans
    (physicalCoefficientTensorEquiv primal)
  have rangeε : |ε| ≤ η := by simpa only [abs_of_pos hε.1] using hε.2
  let angle (i : Fin (verticalSlotCount n)) (a : Fin (count n)) (h : Fin 2) :=
    registered_elected_chart_primaries «D» raw hr z source (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
      bM x hx (w.scale:ℝ) (⟨strength₀,hs⟩ : Icc lo hi) (recv (order i)) a h
  have pulse := registered_physical_mark_pulse «D» raw names data χ inv id w.point axes accel w.C ε (w.scale:ℝ) y hs
  apply registered_original_held_table j «D» raw z mc ρ θ donor sw δ C code ε mark id hr
    data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up inv T base names order χ accel off
    doors seed same w rfl (ordinaryPositionOrder names f rfl) Fin.castSucc primal
    (registeredSolvedSlotMatrix primal fields) (fun i => Pi.single i 1) y bM center
    ((extChartAt (IM n) (center:M)).map_target hx)
  · rfl
  · exact fun i => pulse.2 (order i)
  · intro i k
    have h := registered_solved_recipe_first recipe g names χ inv w.point axes accel primal y (order i)
    have he := (registered_material_chart_first (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
      bM x hx (fun m => g m (order i)) (regular ε rangeε (order i))).2 k
    exact (DFunLike.congr_fun h (primal k)).trans he
  · exact fun i a h => (angle i a h).1
  · exact fun i a h => (angle i a h).2.1
  · exact fun i a h k => (angle i a h).2.2 k

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_native_held_window
