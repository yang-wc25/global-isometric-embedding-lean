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

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096


section CarriedLocalSampling

open CriticalEmbedding.NewBatch06 SignedPencilScratch
open scoped ENNReal

variable {S F Z «ι» : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype «ι»] [DecidableEq «ι»]

local notation "Shape" => S →L[ℝ] F

variable {E H M T I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n N : ℕ} [Fintype I]

local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "Cols" => EuclideanSpace ℝ (Fin 4) →L[ℝ] Amb
local notation "Raw" => I → Cols

variable {W M₁ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M₁] [ChartedSpace W M₁] [IsManifold 𝓘(ℝ,W) ∞ M₁]

local notation "JetW" => W →L[ℝ] S →L[ℝ] F

/-- Positive nullity supplies a genuine stress. The graph of the Schur
complement continues its normalization on a neighborhood of the base point. -/
private theorem exists_local_unit_stress_of_surjective
    {X : Type*} [TopologicalSpace X] (C : X → Shape) (p : X)
    (hdim : finrank ℝ F < finrank ℝ S) (onto : Function.Surjective (C p))
    (hc : ∀ᶠ x in 𝓝 p, ContinuousAt C x) :
    ∃ τ : ∀ x, (C x).ker, ∀ᶠ x in 𝓝 p,
      ‖(τ x : S)‖ = 1 ∧ ContinuousAt (fun y => (τ y : S)) x := by
  classical
  let B := C p
  obtain ⟨v,hv,hv₀⟩ := B.toLinearMap.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := B.toLinearMap) hdim)
  let σ : B.ker := ⟨v,hv⟩
  have hσ : σ ≠ 0 := fun he => hv₀ (congrArg Subtype.val he)
  let τ : ∀ x, (C x).ker := fun x =>
    if h : (rankQBlockA B (C x)).IsInvertible then
      ⟨normalizedStressGraph B (C x) σ,normalizedStressGraph_mem B (C x) onto h σ⟩
    else 0
  have hp : ∀ᶠ x in 𝓝 p, (rankQBlockA B (C x)).IsInvertible :=
    hc.self_of_nhds.tendsto.eventually (rankQBlockA_eventually_isInvertible B)
  refine ⟨τ,?_⟩
  filter_upwards [hc,hp] with x hx hpiv
  constructor
  · simpa only [τ,dif_pos hpiv] using normalizedStressGraph_norm B (C x) hσ
  · have he : (fun y => (τ y : S)) =ᶠ[𝓝 x] (fun y => normalizedStressGraph B (C y) σ) := by
      have hA : ContinuousAt (fun y => rankQBlockA B (C y)) x :=
        (rankQBlockA_contDiff B).continuous.continuousAt.comp hx
      filter_upwards [hA.tendsto.eventually hpiv.eventually_nhds] with y hy
      simp only [τ,dif_pos hy]
    exact (continuousAt_congr he).2
      ((normalizedStressGraph_smooth B (C x) hpiv σ hσ).continuousAt.comp
        (f := fun y => (C y,σ)) (x := x) (hx.prodMk (continuousAt_const (y := σ))))

set_option maxHeartbeats 1200000 in
/-- With both original signed rows available at every nonzero stress, either
sign gives a priced sampling cover on a nonempty compact neighborhood in K.
The stress is chosen before the sign and the raw radius. The same elected
parameter works at every mark of that neighborhood. -/
private theorem elect_local_paired_priced_native_cover
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {ref : M → Amb} {«π» : T → M} {rad χ : I → T → ℝ} {cols : I → T → Cols}
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ W)
    (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ W) (hW : 0 < finrank ℝ W)
    (K : Set Z) (hK : IsCompact K) (p : K) (C : Raw × Z → Shape) («D» : Raw × Z → JetW)
    (pair : ∀ x : K, ∀ σ : (C (0,(x:Z))).ker, σ ≠ 0 →
      ∃ plus minus : CoordinatedReferenceCubicMarkRows (Y := Y) (IM := IM) n ref «π» rad χ cols j C «D» x,
        plus.stress = σ ∧ minus.stress = σ ∧ plus.sign = 1 ∧ minus.sign = -1)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z)
    (hcount : finrank ℝ Z < installedGroupCount n * 3916)
    {m : ℕ} (coord : (Fin m → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin m → ℝ)) (hprior : volume prior = 0)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,W) ∞ W (TangentSpace 𝓘(ℝ,W) : M₁ → Type _))
    (base : Z → M₁) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,W) ∞ base) :
    ∃ (τ : ∀ z, (C z).ker) (δ : ℝ), 0 < δ ∧
      let B := K ∩ Metric.closedBall (p:Z) δ
      (p:Z) ∈ B ∧ IsCompact B ∧
      ∀ (a : ℝ), a = 1 ∨ a = -1 → ∀ ε : ℝ, 0 < ε →
      ∀ (μ : B → ∀ d, Measure (NativeMarkSource 96 d)), (∀ x d, (μ x d).IsAddHaarMeasure) →
      ∀ (L : B → ∀ d, Set (NativeMarkSource 96 d)), (∀ x d, IsCompact (L x d)) →
      ∃ q ∈ Metric.ball (0 : Raw) ε, coord.symm q ∉ prior ∧
        (∀ x ∈ B, ‖(τ (q,x) : S)‖ = 1) ∧
        PricedSmoothNativeSignedSamplingCover j metric e B (fun x => C (q,x)) (fun x => «D» (q,x))
          (fun x => τ (q,x)) (fun _ => a) μ L := by
  classical
  have hgap : finrank ℝ F < finrank ℝ S := by rw [hdim]; exact Nat.lt_add_of_pos_right hW
  let C₀ := C (0,(p:Z))
  obtain ⟨v,hv,hv₀⟩ := C₀.toLinearMap.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := C₀.toLinearMap) hgap)
  have nonzero : (⟨v,hv⟩ : C₀.ker) ≠ 0 := fun he => hv₀ (congrArg Subtype.val he)
  obtain ⟨row,_,_⟩ := pair p ⟨v,hv⟩ nonzero
  obtain ⟨τ,ht⟩ := exists_local_unit_stress_of_surjective C (0,(p:Z)) hgap row.onto
    ((hs p).mono fun _ h => h.1.continuousAt)
  let good := {z : Raw × Z | ‖(τ z : S)‖ = 1 ∧ ContinuousAt (fun t => (τ t : S)) z}
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (show good ∈ 𝓝 (0,(p:Z)) from ht)
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have small : δ < r := half_lt_self hr
  let B := K ∩ Metric.closedBall (p:Z) δ
  have compact : IsCompact B := hK.inter_right Metric.isClosed_closedBall
  refine ⟨τ,δ,hδ,⟨p.property,Metric.mem_closedBall_self hδ.le⟩,compact,?_⟩
  intro a ha ε hε μ hμ L hL
  have inBall (x : B) : ((0:Raw),(x:Z)) ∈ Metric.ball ((0:Raw),(p:Z)) r := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_self]
    exact max_lt hr ((Metric.mem_closedBall.mp x.property.2).trans_lt small)
  have stress (x : B) : τ (0,(x:Z)) ≠ 0 := by
    have unit : ‖(τ (0,(x:Z)) : S)‖ = 1 := (inside (inBall x)).1
    intro he
    rw [he] at unit
    exact zero_ne_one ((norm_zero : ‖(0:S)‖ = 0).symm.trans unit)
  have chosen (x : B) :
      ∃ c : CoordinatedReferenceCubicMarkRows (Y := Y) (IM := IM) n ref «π» rad χ cols j C «D» x,
        c.stress = τ (0,(x:Z)) ∧ c.sign = a := by
    obtain ⟨plus,minus,hp,hn,sp,sn⟩ := pair ⟨x,x.property.1⟩ _ (stress x)
    rcases ha with h | h
    · exact ⟨plus,hp,sp.trans h.symm⟩
    · exact ⟨minus,hn,sn.trans h.symm⟩
  choose center hτ hsign using chosen
  have cont (x : B) : ∀ᶠ z in 𝓝 ((0:Raw),(x:Z)), ContinuousAt (fun t => (τ t : S)) z  := by
    have ball : ∀ᶠ z in 𝓝 ((0:Raw),(x:Z)), z ∈ Metric.ball ((0:Raw),(p:Z)) r :=
      Metric.isOpen_ball.mem_nhds (inBall x)
    exact ball.mono fun _ hz => (inside hz).2
  obtain ⟨q,hq,hprior',cover⟩ :=
    elect_coordinated_smooth_signed_native_haar_cover_with_radial_section_bound
      j metric hm e hdim B compact C «D» center (fun x => hs ⟨x,x.property.1⟩) τ (fun _ => a) cont
      (fun x => ⟨continuousAt_const,congrArg Subtype.val (hτ x).symm,(hsign x).symm⟩)
      hcount coord prior hprior (min δ ε) (lt_min hδ hε) g base hbase μ hμ L hL
  have bound := Metric.mem_ball.mp hq
  refine ⟨q,Metric.mem_ball.mpr (bound.trans_le (min_le_right _ _)),hprior',?_,cover⟩
  intro x hx
  have member : (q,x) ∈ Metric.ball ((0:Raw),(p:Z)) r := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt ((bound.trans_le (min_le_left _ _)).trans small)
      ((Metric.mem_closedBall.mp hx.2).trans_lt small)
  exact (inside member).1


end CarriedLocalSampling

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
local notation "Tensor" => Eu (Nat.choose (n+1) 2)
local notation "Held" => PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)
local notation "PencilJ" => 13603*(Nat.sqrt n+1)
local notation "Erase" => (31*n+9)/10

private abbrev carriedCenteredRows {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q : ℕ}
    («D» : NativeInventory (IM n) M n pos) (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n («D».beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n))
    (recipe : Recipe M «D».beforePulse k) (P u : M → Eu d) (graph : M → Eu («D».beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d) ∞ u) (hb : ContMDiff (IM n) (IM («D».beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin «D».beforePulse → Width) (μ : Fin «D».beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (Modes n) (RetainedSite n («D».beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin (d-n))) (χ : Fin «D».beforePulse → M → ℝ)
    (pay : Donor → Fin «D».beforePulse)
    (R cutoff : OldLine n → M × ℝ → ℝ) (ε : ℝ) (atlas : NativeCompactMarkAtlas «D».atlas n lo hi)
    (frame : atlas.ids → ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x)
    (seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) (referenceGraph u graph δ₀) x)
    (A' : OldLine n → M × ℝ → Eu 4 →L[ℝ] Eu d) : Prop :=
    let axis := fundedTorusAxis n
    let recv := fundedReceiver «D».name
    let det := restoredMasterCode z «D».name recv (rowCode code)
    let layout := CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z mc «D».name ρ θ raw i x
    let g := solvedScalarFamily layout sw old ε
    let data := registeredSolvedRecipe recipe g
    let F := referenceGraph u graph δ₀
    let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
    let st := realize (n:=n) data cols F r μ rp up
    let acc := fun x => pulseK data cols (st «D».beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
    let Ψ : (OldLine n → Eu 4 →L[ℝ] Eu d) → M × ℝ → OldLine n → Eu 4 →L[ℝ] Eu d := referenceNormalSprayGlobalFamily (I:=IM n) P Prod.fst R cutoff A'
    ∃ hn' : ∀ t j v, A' j t v∈normalSpace (I:=IM n) P t.1,
    ∃ hΨ : ∀ b t j v, Ψ b t j v∈normalSpace (I:=IM n) P t.1,
    (∀ t j, Ψ 0 t j=A' j t) ∧
    (∀ b t j, (∑ k : Fin 4, ‖Ψ b t j (EuclideanSpace.single k 1)‖^2)=R j t^2) ∧
    ∀ (i : atlas.ids) (doors : ∀ j≤«D».beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
    let center := atlas.center i
    let inv := registeredMaterialChartMap (I:=IM n) (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
    let pulse := fun x => data.pulseAmplitude (inv x)*‖acc (inv x)‖
    ∀ source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) (fun x => normalSpace (I:=IM n) P (inv x)),
    let src := registeredElectedFourier «D» raw z source inv
    let fourM := registeredFundedMasterData base layout.target recv (fun s => donor s ∘ inv) δ C det
    let four := registeredOptionalInventory «D» sf sw inv fourM
    let valid := actualGraphColumns_valid data P u graph δ₀ hu hb hiu door wk hw wt unit
    let carr := realize_carries data cols F r μ rp up valid doors («D».beforePulse+1)
    let L := fun x => realizedTerminalSplit data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)
    let fields := fun i y => g (inv y) i
    let strength := fun (i : Fin («D».beforePulse+1)) x => Fin.lastCases (pulse x) (fun j => data.amplitude j (inv x)) i
    ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d+(«D».beforePulse+1)) (d+(«D».beforePulse+1)),
    let w := fun (Φ : (t : M × ℝ) → OldLine n → Eu 4 →L[ℝ] normalSpace (I:=IM n) P t.1) =>
      carriedTerminalWindow (registeredFourSlotData src (fun j x => Φ (inv x,pulse x) j))
        four L id pay fields strength ((st («D».beforePulse+1)).F ∘ inv) initial
    let axes := fun t => recipeCarriedAxes F (seed i) (st («D».beforePulse+1)) carr (inv (initial.point t))
    let f := recipeTerminalFrame names data χ inv initial.point axes acc
    let order := nativeMeasuredSlotOrder «D»
    let packet := fun (Φ : (t : M × ℝ) → OldLine n → Eu 4 →L[ℝ] normalSpace (I:=IM n) P t.1) (t : Eu n) => registeredNamedGroupData names order (w Φ) f (ordinaryPositionOrder names f rfl) Fin.castSucc bM
      (registeredSolvedSlotMatrix bM fields) (fun j => Pi.single j 1) t
    let square := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)).toLinearEquiv.trans
      (physicalCoefficientTensorEquiv bM)
    let slow := fun t => (inv (initial.point t),pulse (initial.point t))
    let reader := fun t => (frame i (slow t).1).symm.toContinuousLinearEquiv
    let β := fun t => nativeChartTerminalLabel «D» raw z bM (center:M) (terminalCovectorBasis bM) (initial.point t)
    let mask := fun t => nativeChartTerminalMask «D» (center:M) sf sw (initial.point t)
    let field := fun (q : OldLine n → Eu 4 →L[ℝ] Eu d) (t : M × ℝ) j =>
      (Ψ q t j).codRestrict (normalSpace (I:=IM n) P t.1) (hΨ q t j)
    let actual := fun (v : (OldLine n → Eu 4 →L[ℝ] Eu d) × Eu n) => packet (field v.1) v.2
    ∀ y : Eu n, let x := initial.point y
    x∈(extChartAt (IM n) (center:M)).target → ∀ hs : pulse x∈Icc lo hi,
    let mark := registeredPhysicalPaidMark (lo:=lo) (hi:=hi) «D» raw (inv x) (initial.scale:ℝ) (⟨pulse x,hs⟩ : Icc lo hi)
    let lift := Exists.choose (nativeClosedAngleMark_onto mark)
    lift∈atlas.core i →
    let a := nativeLiftCoordinates (I:=IM n) (center:M) lift
    let marks := fun t : Eu n => (initial.point t,fun j => a.2.1 j +
      (masterSlowMap axis raw (slow t).1 j - masterSlowMap axis raw (slow y).1 j)/(initial.scale:ℝ),
      (slow t).2)
    ∀ heldJet : Eu n → Eu n →L[ℝ] Tensor →L[ℝ] Eu q,
    let assemble := fun (read : Eu n → OldLine n → Fin 2 → Eu 4)
        (v : (OldLine n → Eu 4 →L[ℝ] Eu d) × Eu n) =>
      let incl := (actual (0,v.2)).split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Fin (verticalSlotCount n) → ℝ) (Eu (d-n)))
      heldJet v.2 + residualShapeDerivative square (β v.2) (mask v.2) incl
        (fun l => reader v.2 (field v.1 (slow v.2) l (read v.2 l 1)))
    let jet := assemble (fun t => nativeFiniteAccelerationRows z (marks t))
    ∀ stress : ((actual (0,y)).full square).ker, stress≠0 →
    ∃ plus minus : CoordinatedReferenceCubicMarkRows (Y:=Eu (d-n)) («IM» := IM n) n
      P Prod.fst R cutoff A' square (fun v => (actual v).full square) jet y,
      plus.y=slow y ∧ minus.y=slow y ∧ HEq plus.reader (reader y) ∧ HEq minus.reader (reader y) ∧
      plus.stress=stress ∧ minus.stress=stress ∧ plus.sign=1 ∧ minus.sign= -1 ∧
      plus.β=β y ∧ minus.β=β y ∧ plus.mask=mask y ∧ minus.mask=mask y

theorem native_carried_elected_cubic_marks {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q : ℕ}
    («D» : NativeInventory (IM n) M n pos) (raw : «D».Inputs → M → ℝ) (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n («D».beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n)) (metric : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (win : NativeBasicRankWindow «D» raw z mc ρ sf θ donor sw bM metric lo hi δ C code)
    (hlarge : exactNativeGroupThreshold≤n) (θsw : Fin 2 → M → ℝ)
    (coords : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (pwidth : ℝ)
    (hsite : InstalledRewrittenSites (I := IM n) pos «D».name raw coords ρ sf θ θsw K O donor sw pwidth)
    (recipe : Recipe M «D».beforePulse k) (P u : M → Eu d) (graph : M → Eu («D».beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d) ∞ u) (hb : ContMDiff (IM n) (IM («D».beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin «D».beforePulse → Width) (μ : Fin «D».beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (Modes n) (RetainedSite n («D».beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin (d-n))) (χ : Fin «D».beforePulse → M → ℝ)
    (pay : Donor → Fin «D».beforePulse)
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
    let recv := fundedReceiver «D».name
    let det := restoredMasterCode z «D».name recv (rowCode code)
    let layout := CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z mc «D».name ρ θ raw i x
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor (lo:=lo) (hi:=hi) «D» raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ atlas : NativeCompactMarkAtlas «D».atlas n lo hi,
      (∀ mark : PaidMark n M lo hi,
        let B := NativeStress.nativeOriginalHeldOperator «D» raw z mc ρ θ donor sw δ C code ε mark
        let t : M × ℝ := (mark.1,mark.2.2.val)
        let cols := fun j => ((A₀ j t).codRestrict (normalSpace (I := IM n) P t.1) (hnA t j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf sw mark.1 cols mark.2.1).domRestrict B.ker)) →
      let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let acc := fun x => pulseK data cols (st «D».beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∃ frame : atlas.ids → ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x,
      ∃ seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
      (∀ i, recipeInitialColumns names F (seed i) cols.weak=cols) ∧
      ∃ sprayPoint : RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu d)),
      carriedCenteredRows (Copy:=Copy) «D» raw z mc ρ sf θ donor sw lo hi δ C code bM
        recipe P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up base names χ pay
        R cutoff ε atlas frame seed (fun j t => Ω (originalSprayRawDecode (OldLine n) d sprayPoint) t j) := by
  classical
  intro Ω axis recv det layout old off
  obtain ⟨η,κ,hη,hκ,build⟩ := native_carried_exact_field_election (Donor:=Donor) (Copy:=Copy)
    «D» raw hr z mc ρ sf θ donor sw lo hi δ C code bM metric win hlarge θsw coords K O pwidth hsite
    recipe P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up base names χ pay
    hP hiP hdim R cutoff A₀ hnA hΩ hR hRs hχ hA henergy plateau rank off
  refine ⟨η,κ,hη,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,T,graphs⟩ := build ε hε
  refine ⟨floor,T,?_⟩
  intro epi g data F cols st acc
  obtain ⟨frame,seed,same,radius,hrad,elected,hae,bind⟩ := graphs epi
  obtain ⟨sprayPoint,selected,_,hN,hS,smooth,zero,energy,δ',hδ',all⟩ :=
    native_elected_recentered_cubic_field «D» z T P R cutoff A₀ hP hiP hR hRs hχ hA hnA henergy
      (fun i a _ => plateau (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
      (fun i a _ => rank (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
      elected radius hrad hae
  refine ⟨frame,seed,same,sprayPoint,hN,hS,zero,energy,?_⟩
  intro i doors center inv pulse source src fourM four valid carr L fields strength initial
    w axes f order packet square slow reader β mask field actual y x hx hs mark lift hlift a marks heldJet assemble jet stress nonzero
  have ha : a∈T.K i := ⟨lift,hlift,rfl⟩
  have coord : x=a.1 := by
    have hl : lift.1=inv x := congrArg Prod.fst (Exists.choose_spec (nativeClosedAngleMark_onto mark))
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
  let ref := fun j t => Ω (originalSprayRawDecode (OldLine n) d sprayPoint) t j
  have hk (j : OldLine n) : 3≤finrank ℝ (((ref j (slow y)).codRestrict
      (normalSpace (I:=IM n) P (slow y).1) (hN (slow y) j)).toLinearMap.range) := by
    let rankAt (t : M × ℝ) : Prop := 3≤finrank ℝ (((ref j t).codRestrict
      (normalSpace (I:=IM n) P t.1) (hN t j)).toLinearMap.range)
    exact (congrArg rankAt fromAtlas).mp (fixedRank j)
  let held := nativeAtlasHeld «D» raw z bM mc ρ θ donor sw δ C code lo hi ε T i a
  let split := registeredNamedOutputSplit (registeredFundedOrder names order)
  have hlocal := native_recentered_registered_cubic_at (I := IM n) z P R cutoff ref hN hS zero packet y slow marks reader
    β mask square heldJet bM split held (hR · (slow y)) (plateau (slow y) hs) hk
  refine hlocal ?_ stress nonzero
  intro Φ
  obtain ⟨t,hp,hsp,hh,primitive,_,group⟩ := bind Φ i doors source initial y hx hs hlift
  let readΦ (p : M × ℝ) (j : OldLine n) := (frame i p.1).symm (Φ p j (nativeFiniteAccelerationRows z a j 0))
  let readRef (p : M × ℝ) (j : OldLine n) := (frame i p.1).symm
    ⟨ref j p (nativeFiniteAccelerationRows z a j 0),hN p j _⟩
  have hb : nativeChartTerminalLabel «D» raw z bM (center:M) (terminalCovectorBasis bM) a.1=β y :=
    congrArg (nativeChartTerminalLabel «D» raw z bM (center:M) (terminalCovectorBasis bM)) coord.symm
  have hm : nativeChartTerminalMask «D» (center:M) sf sw a.1=mask y :=
    congrArg (nativeChartTerminalMask «D» (center:M) sf sw) coord.symm
  refine ⟨hp,hsp,hh,?_,?_⟩
  · intro h
    change registeredPrimitiveResidual (packet Φ y) h=∑ j, originalMaskedSquareEntry
      (terminalCovectorBasis bM) (β y) (mask y) j h • reader y (Φ (slow y) j (nativeFiniteAccelerationRows z (marks y) j 0))
    rw [marked]
    have eq : registeredPrimitiveResidual (packet Φ y) h=∑ j, originalMaskedSquareEntry
        (terminalCovectorBasis bM)
        (nativeChartTerminalLabel «D» raw z bM (center:M) (terminalCovectorBasis bM) a.1)
        (nativeChartTerminalMask «D» (center:M) sf sw a.1) j h •
        readΦ (nativeOpenSlowPoint (I:=IM n) (center:M) a) j := primitive h
    rw [hb,hm,fromAtlas] at eq
    exact eq
  · intro sameReading
    rw [← hb,← hm]
    apply group sprayPoint selected
    funext j
    change readΦ (nativeOpenSlowPoint (I:=IM n) (center:M) a) j=readRef (nativeOpenSlowPoint (I:=IM n) (center:M) a) j
    rw [fromAtlas]
    have hmatch := congrFun sameReading j
    change reader y (Φ (slow y) j (nativeFiniteAccelerationRows z (marks y) j 0))=
      reader y (((ref j (slow y)).codRestrict (normalSpace (I:=IM n) P (slow y).1) (hN (slow y) j))
        (nativeFiniteAccelerationRows z (marks y) j 0)) at hmatch
    rw [marked] at hmatch
    exact hmatch


private theorem carried_native_stress_cardinality (n : ℕ) :
    Nat.choose (n+1) 2 = verticalSlotCount n + (n + (n-1)) := by
  rw [← fundedSlots_eq_vertical]
  cases n with
  | zero => simp
  | succ n =>
    have h₁ : (n+1).choose 2=n+n.choose 2 := by rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right]
    have h₂ : (n+1+1).choose 2=(n+1)+(n+1).choose 2 := by
      rw [Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right]
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
    omega

private theorem carried_native_sampling_dimensions {d q m : ℕ}
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin (d-n))) (hdim : d=n+(n-1))
    (hlarge : exactNativeGroupThreshold ≤ n) :
    finrank ℝ Tensor = finrank ℝ (Eu q) + finrank ℝ (Eu n) ∧
    finrank ℝ (Eu n) < installedGroupCount n * 3916 := by
  have hslots : verticalSlotCount n = m+1 := by simpa using Fintype.card_congr order
  have hnames : q = m+(1+(d-n)) := by simpa using Fintype.card_congr names
  have hn : 6400*(2048+1) ≤ n := (le_max_left _ _).trans hlarge
  simp only [finrank_euclideanSpace_fin]
  rw [carried_native_stress_cardinality,installedGroupCount]
  omega

private theorem carried_recentered_readings {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (phase : Eu n → Fin (n/20) → ℝ) (s : ℝ) (point : Eu n → Eu n) (pulse : Eu n → ℝ)
    (y : Eu n) (a : Marks) (ha : nativeFiniteTorusAngles a = physicalTorusPhase phase s y) :
    let lifted := fun t : Eu n => (point t,fun i => a.2.1 i + (phase t i - phase y i)/s,pulse t)
    let direct := fun t : Eu n => (point t,fun i => phase t i/s,pulse t)
    ∀ t, nativeFiniteAccelerationRows z (lifted t) = nativeFiniteAccelerationRows z (direct t) := by
  intro lifted direct t
  have angles : nativeFiniteTorusAngles (lifted t) = nativeFiniteTorusAngles (direct t) := by
    funext i
    have hbase : (a.2.1 i : Real.Angle) = ((phase y i / s : ℝ) : Real.Angle) := congrFun ha i
    change ((a.2.1 i + (phase t i - phase y i)/s : ℝ) : Real.Angle) =
      ((phase t i/s : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add,hbase,← Real.Angle.coe_add,sub_div,add_comm (phase y i / s),sub_add_cancel]
  funext l
  simp only [nativeFiniteAccelerationRows,nativeFiniteMarkedAngle,angles]

private abbrev carriedCenteredCover {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q : ℕ}
    («D» : NativeInventory (IM n) M n pos) (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n («D».beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n))
    (recipe : Recipe M «D».beforePulse k) (P u : M → Eu d) (graph : M → Eu («D».beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d) ∞ u) (hb : ContMDiff (IM n) (IM («D».beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin «D».beforePulse → Width) (μ : Fin «D».beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (Modes n) (RetainedSite n («D».beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin (d-n))) (χ : Fin «D».beforePulse → M → ℝ)
    (pay : Donor → Fin «D».beforePulse)
    (R cutoff : OldLine n → M × ℝ → ℝ) (ε : ℝ) (atlas : NativeCompactMarkAtlas «D».atlas n lo hi)
    (frame : atlas.ids → ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x)
    (seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) (referenceGraph u graph δ₀) x)
    (A' : OldLine n → M × ℝ → Eu 4 →L[ℝ] Eu d) : Prop :=
    let axis := fundedTorusAxis n
    let recv := fundedReceiver «D».name
    let det := restoredMasterCode z «D».name recv (rowCode code)
    let layout := CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z mc «D».name ρ θ raw i x
    let g := solvedScalarFamily layout sw old ε
    let data := registeredSolvedRecipe recipe g
    let F := referenceGraph u graph δ₀
    let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
    let st := realize (n:=n) data cols F r μ rp up
    let acc := fun x => pulseK data cols (st «D».beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
    let Ψ : (OldLine n → Eu 4 →L[ℝ] Eu d) → M × ℝ → OldLine n → Eu 4 →L[ℝ] Eu d := referenceNormalSprayGlobalFamily (I:=IM n) P Prod.fst R cutoff A'
    ∃ hn' : ∀ t j v, A' j t v∈normalSpace (I:=IM n) P t.1,
    ∃ hΨ : ∀ b t j v, Ψ b t j v∈normalSpace (I:=IM n) P t.1,
    (∀ t j, Ψ 0 t j=A' j t) ∧
    (∀ b t j, (∑ k : Fin 4, ‖Ψ b t j (EuclideanSpace.single k 1)‖^2)=R j t^2) ∧
    ∀ (i : atlas.ids) (doors : ∀ j≤«D».beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
    let center := atlas.center i
    let inv := registeredMaterialChartMap (I:=IM n) (center:M) (ContinuousLinearEquiv.refl ℝ (Eu n))
    let pulse := fun x => data.pulseAmplitude (inv x)*‖acc (inv x)‖
    ∀ source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) (fun x => normalSpace (I:=IM n) P (inv x)),
    let src := registeredElectedFourier «D» raw z source inv
    let fourM := registeredFundedMasterData base layout.target recv (fun s => donor s ∘ inv) δ C det
    let four := registeredOptionalInventory «D» sf sw inv fourM
    let valid := actualGraphColumns_valid data P u graph δ₀ hu hb hiu door wk hw wt unit
    let carr := realize_carries data cols F r μ rp up valid doors («D».beforePulse+1)
    let L := fun x => realizedTerminalSplit data P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up doors (inv x)
    let fields := fun i y => g (inv y) i
    let strength := fun (i : Fin («D».beforePulse+1)) x => Fin.lastCases (pulse x) (fun j => data.amplitude j (inv x)) i
    ∀ initial : Window (Register n) (InstalledPacket.Label four) Donor Copy n (d+(«D».beforePulse+1)) (d+(«D».beforePulse+1)),
    let w := fun (Φ : (t : M × ℝ) → OldLine n → Eu 4 →L[ℝ] normalSpace (I:=IM n) P t.1) =>
      carriedTerminalWindow (registeredFourSlotData src (fun j x => Φ (inv x,pulse x) j))
        four L id pay fields strength ((st («D».beforePulse+1)).F ∘ inv) initial
    let axes := fun t => recipeCarriedAxes F (seed i) (st («D».beforePulse+1)) carr (inv (initial.point t))
    let f := recipeTerminalFrame names data χ inv initial.point axes acc
    let order := nativeMeasuredSlotOrder «D»
    let packet := fun (Φ : (t : M × ℝ) → OldLine n → Eu 4 →L[ℝ] normalSpace (I:=IM n) P t.1) (t : Eu n) => registeredNamedGroupData names order (w Φ) f (ordinaryPositionOrder names f rfl) Fin.castSucc bM
      (registeredSolvedSlotMatrix bM fields) (fun j => Pi.single j 1) t
    let square := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)).toLinearEquiv.trans
      (physicalCoefficientTensorEquiv bM)
    let slow := fun t => (inv (initial.point t),pulse (initial.point t))
    let reader := fun t => (frame i (slow t).1).symm.toContinuousLinearEquiv
    let β := fun t => nativeChartTerminalLabel «D» raw z bM (center:M) (terminalCovectorBasis bM) (initial.point t)
    let mask := fun t => nativeChartTerminalMask «D» (center:M) sf sw (initial.point t)
    let field := fun (q : OldLine n → Eu 4 →L[ℝ] Eu d) (t : M × ℝ) j =>
      (Ψ q t j).codRestrict (normalSpace (I:=IM n) P t.1) (hΨ q t j)
    let actual := fun (v : (OldLine n → Eu 4 →L[ℝ] Eu d) × Eu n) => packet (field v.1) v.2
    let phase := fun t => masterSlowMap axis raw (slow t).1
    let direct := fun t : Eu n => (initial.point t,fun j => phase t j / (initial.scale:ℝ),(slow t).2)
    ∀ heldJet : Eu n → Eu n →L[ℝ] Tensor →L[ℝ] Eu q,
    let assemble := fun (read : Eu n → OldLine n → Fin 2 → Eu 4)
        (v : (OldLine n → Eu 4 →L[ℝ] Eu d) × Eu n) =>
      let incl := (actual (0,v.2)).split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Fin (verticalSlotCount n) → ℝ) (Eu (d-n)))
      heldJet v.2 + residualShapeDerivative square (β v.2) (mask v.2) incl
        (fun l => reader v.2 (field v.1 (slow v.2) l (read v.2 l 1)))
    let jet := assemble (fun t => nativeFiniteAccelerationRows z (direct t))
    let shape := fun v => (actual v).full square
    ∀ (obs : Set (Eu n)), IsCompact obs → ∀ p₀ : obs,
    (∀ y : obs, initial.point y ∈ (extChartAt (IM n) (center:M)).target) →
    ∀ admissible : ∀ y : obs, pulse (initial.point y) ∈ Icc lo hi,
    (∀ y : obs,
      let mark := registeredPhysicalPaidMark (lo:=lo) (hi:=hi) «D» raw (slow y).1 (initial.scale:ℝ)
        (⟨pulse (initial.point y),admissible y⟩ : Icc lo hi)
      Exists.choose (nativeClosedAngleMark_onto mark) ∈ atlas.core i) →
    (∀ y : obs, ∀ᶠ v in 𝓝 (0,(y:Eu n)), ContDiffAt ℝ ∞ shape v ∧ ContDiffAt ℝ ∞ jet v) →
    ∀ (stressMetric : Tensor ≃L[ℝ] StrongDual ℝ Tensor),
    (∀ ξ : Tensor, ξ ≠ 0 → 0 < stressMetric ξ ξ) →
    ∀ samplingBase : Eu n → M, ContMDiff (IM n) (IM n) ∞ samplingBase →
    ∀ prior : Set (RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu d))), volume prior = 0 →
    ∃ (τ : ∀ v, (shape v).ker) (radius : ℝ), 0 < radius ∧
      let core := obs ∩ Metric.closedBall (p₀:Eu n) radius
      (p₀:Eu n) ∈ core ∧ IsCompact core ∧
      ∀ sign : ℝ, sign = 1 ∨ sign = -1 → ∀ tol : ℝ, 0 < tol →
      ∀ (meas : core → ∀ k, Measure (NativeMarkSource 96 k)), (∀ x k, (meas x k).IsAddHaarMeasure) →
      ∀ (supp : core → ∀ k, Set (NativeMarkSource 96 k)), (∀ x k, IsCompact (supp x k)) →
      ∃ b ∈ Metric.ball (0 : OldLine n → Eu 4 →L[ℝ] Eu d) tol,
        (originalSprayRawDecode (OldLine n) d).symm b ∉ prior ∧
        (∀ x ∈ core, ‖(τ (b,x) : Tensor)‖ = 1) ∧
        PricedSmoothNativeSignedSamplingCover square stressMetric bM core
          (fun x => shape (b,x)) (fun x => jet (b,x)) (fun x => τ (b,x)) (fun _ => sign) meas supp

set_option maxHeartbeats 6500000 in
/-- A carried election supplies its own unit stress and both marked signs.
The compact window contains the prescribed material observation. Its leading
jet uses the physical phase, independently of any chosen angle lift. -/
theorem native_carried_elected_local_priced_cover {Nmin : Fin 2 → ℕ} {Ord Donor Copy : Type*}
    [Fintype Donor] [Fintype Copy] {d k q : ℕ}
    («D» : NativeInventory (IM n) M n pos) (raw : «D».Inputs → M → ℝ) (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (mc : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (donor sw : RetainedSite n («D».beforePulse+1) → M → ℝ) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (bM : Basis (Fin n) ℝ (Eu n)) (metric : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (win : NativeBasicRankWindow «D» raw z mc ρ sf θ donor sw bM metric lo hi δ C code)
    (hlarge : exactNativeGroupThreshold≤n) (θsw : Fin 2 → M → ℝ)
    (coords : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (pwidth : ℝ)
    (hsite : InstalledRewrittenSites (I := IM n) pos «D».name raw coords ρ sf θ θsw K O donor sw pwidth)
    (recipe : Recipe M «D».beforePulse k) (P u : M → Eu d) (graph : M → Eu («D».beforePulse+1)) (δ₀ : ℝ)
    (hu : ContMDiff (IM n) (IM d) ∞ u) (hb : ContMDiff (IM n) (IM («D».beforePulse+1)) ∞ graph)
    (hiu : ∀ x, Function.Injective (mfderiv (IM n) (IM d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d) (hw : ∀ h x, recipe.weight h x ≠ 0 → wk h x ∈ normalSpace (I:=IM n) P x)
    (wt : ∀ h x, |recipe.weight h x| ≤ 1) (unit : ∀ h x, recipe.weight h x ≠ 0 → inner ℝ (wk h x) (wk h x) = 1)
    (r : Fin «D».beforePulse → Width) (μ : Fin «D».beforePulse → ℝ) (rp : Width) (up : ℝ)
    (base : FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (Modes n) (RetainedSite n («D».beforePulse+1)) (Eu n))
    (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin (d-n))) (χ : Fin «D».beforePulse → M → ℝ)
    (pay : Donor → Fin «D».beforePulse)
    (hP : ContMDiff (IM n) (IM d) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv (IM n) (IM d) P x))
    (hdim : d=n+(n-1))
    (R cutoff : OldLine n → M × ℝ → ℝ) (A₀ : OldLine n → M × ℝ → Eu 4 →L[ℝ] Eu d)
    (hnA : ∀ t j v, A₀ j t v∈normalSpace (I := IM n) P t.1)
    (hR : ∀ j t, 0<R j t) (hRs : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (R j))
    (hχ : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (cutoff j))
    (hA : ∀ j, ContMDiff ((IM n).prod 𝓘(ℝ)) 𝓘(ℝ,Eu 4 →L[ℝ] Eu d) ∞ (A₀ j))
    (henergy : ∀ t j, (∑ k : Fin 4, ‖A₀ j t (EuclideanSpace.single k 1)‖^2)=R j t^2)
    (plateau : ∀ t : M × ℝ, t.2∈Icc lo hi → ∀ j, cutoff j t=1)
    (rank : ∀ t : M × ℝ, t.2∈Icc lo hi → ∀ j,
      3≤finrank ℝ (((A₀ j t).codRestrict (normalSpace (I := IM n) P t.1) (hnA t j)).toLinearMap.range)) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM n) P Prod.fst R cutoff A₀
    let axis := fundedTorusAxis n
    let recv := fundedReceiver «D».name
    let det := restoredMasterCode z «D».name recv (rowCode code)
    let layout := CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z mc «D».name ρ θ raw i x
    (∀ s x, x∈tsupport (donor s) → terminalSlotSwitch χ (layout.target s) x=0) →
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor (lo:=lo) (hi:=hi) «D» raw z mc ρ sf θ donor sw bM metric δ C code ε κ ∧
      ∃ atlas : NativeCompactMarkAtlas «D».atlas n lo hi,
      (∀ mark : PaidMark n M lo hi,
        let B := NativeStress.nativeOriginalHeldOperator «D» raw z mc ρ θ donor sw δ C code ε mark
        let t : M × ℝ := (mark.1,mark.2.2.val)
        let cols := fun j => ((A₀ j t).codRestrict (normalSpace (I := IM n) P t.1) (hnA t j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf sw mark.1 cols mark.2.1).domRestrict B.ker)) →
      let g := solvedScalarFamily layout sw old ε
      let data := registeredSolvedRecipe recipe g
      let F := referenceGraph u graph δ₀
      let cols := actualGraphColumns data P u graph δ₀ hiu door wk hw
      let st := realize (n:=n) data cols F r μ rp up
      let acc := fun x => pulseK data cols (st «D».beforePulse) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      ∃ frame : atlas.ids → ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM n) P x,
      ∃ seed : atlas.ids → ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM n) F x,
      (∀ i, recipeInitialColumns names F (seed i) cols.weak=cols) ∧
      ∃ sprayPoint : RealChartSpace (finrank ℝ (OldLine n → Eu 4 →L[ℝ] Eu d)),
      carriedCenteredCover (Copy:=Copy) «D» raw z mc ρ sf θ donor sw lo hi δ C code bM
        recipe P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up base names χ pay
        R cutoff ε atlas frame seed (fun j t => Ω (originalSprayRawDecode (OldLine n) d sprayPoint) t j) := by
  classical
  intro Ω axis recv det layout old off
  have normal (b : OldLine n → Eu 4 →L[ℝ] Eu d) (t : M × ℝ) (j : OldLine n) (v : Eu 4) :
      Ω b t j v ∈ normalSpace (I := IM n) P t.1 := by
    change (referenceNormalSphereSpray (I := IM n) P Prod.fst (R j) (cutoff j) (A₀ j)
      (b j) 1 t).toContinuousLinearMap v ∈ normalSpace (I := IM n) P t.1
    rw [LinearMap.coe_toContinuousLinearMap']
    exact referenceNormalSphereSpray_normal (I := IM n) P Prod.fst (R j) (cutoff j) (A₀ j)
      (b j) 1 t (hnA t j) v
  obtain ⟨η,κ,hη,hκ,build⟩ := native_carried_elected_cubic_marks (Donor:=Donor) (Copy:=Copy)
    «D» raw hr z mc ρ sf θ donor sw lo hi δ C code bM metric win hlarge θsw coords K O pwidth hsite
    recipe P u graph δ₀ hu hb hiu door wk hw wt unit r μ rp up base names χ pay
    hP hiP hdim R cutoff A₀ hnA normal hR hRs hχ hA henergy plateau rank off
  refine ⟨η,κ,hη,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,T,graphs⟩ := build ε hε
  refine ⟨floor,T,?_⟩
  intro epi g data F cols st acc
  obtain ⟨frame,seed,same,sprayPoint,hN,hS,zero,energy,rows⟩ := graphs epi
  refine ⟨frame,seed,same,sprayPoint,hN,hS,zero,energy,?_⟩
  intro i doors center inv pulse source src fourM four valid carr L fields strength initial
    w axes f order packet square slow reader β mask field actual phase direct heldJet assemble jet shape
    obs compact p₀ chart admissible lifted smooth stressMetric positive samplingBase hsamplingBase prior nullPrior
  let ref := fun j t => Ω (originalSprayRawDecode (OldLine n) d sprayPoint) t j
  have pair (y : obs) (σ : (shape (0,(y:Eu n))).ker) (hσ : σ ≠ 0) :
      ∃ plus minus : CoordinatedReferenceCubicMarkRows (Y := Eu (d-n)) («IM» := IM n) n
        P Prod.fst R cutoff ref square shape jet y,
        plus.stress = σ ∧ minus.stress = σ ∧ plus.sign = 1 ∧ minus.sign = -1 := by
    let mark := registeredPhysicalPaidMark (lo:=lo) (hi:=hi) «D» raw (slow y).1 (initial.scale:ℝ)
      (⟨pulse (initial.point y),admissible y⟩ : Icc lo hi)
    let a := nativeLiftCoordinates (I := IM n) (center:M) (Exists.choose (nativeClosedAngleMark_onto mark))
    have angle : nativeFiniteTorusAngles a = physicalTorusPhase phase (initial.scale:ℝ) (y:Eu n) :=
      congrArg (fun t : PaidMark n M lo hi => t.2.1) (Exists.choose_spec (nativeClosedAngleMark_onto mark))
    have sameRows := carried_recentered_readings z phase (initial.scale:ℝ) initial.point
      (fun t => (slow t).2) (y:Eu n) a angle
    let shifted := fun t : Eu n => (initial.point t,fun j => a.2.1 j +
      (phase t j - phase y j)/(initial.scale:ℝ),(slow t).2)
    have readings : (fun t => nativeFiniteAccelerationRows z (shifted t)) =
        (fun t => nativeFiniteAccelerationRows z (direct t)) := funext sameRows
    -- Transport the existential as a whole. Rewriting inside the two dependent
    -- stress projections unfolds the complete installed graph.
    let pairedAt (read : Eu n → OldLine n → Fin 2 → Eu 4) : Prop :=
      ∃ plus minus : CoordinatedReferenceCubicMarkRows (Y := Eu (d-n)) («IM» := IM n) n
        P Prod.fst R cutoff ref square shape (assemble read) y,
        plus.stress = σ ∧ minus.stress = σ ∧ plus.sign = 1 ∧ minus.sign = -1
    have shiftedPair : pairedAt (fun t => nativeFiniteAccelerationRows z (shifted t)) := by
      obtain ⟨plus,minus,_,_,_,_,hp,hm,sp,sm,_⟩ :=
        rows i doors source initial (y:Eu n) (chart y) (admissible y) (lifted y) heldJet σ hσ
      exact ⟨plus,minus,hp,hm,sp,sm⟩
    exact (congrArg pairedAt readings).mp shiftedPair
  obtain ⟨dim,count⟩ := carried_native_sampling_dimensions order names hdim hlarge
  have hn : 0 < finrank ℝ (Eu n) := by rw [finrank_euclideanSpace_fin]; exact pos
  exact elect_local_paired_priced_native_cover square stressMetric positive bM dim hn
    obs compact p₀ shape jet pair smooth count (originalSprayRawDecode (OldLine n) d)
    prior nullPrior metric samplingBase hsamplingBase

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_carried_elected_cubic_marks

#print axioms CriticalEmbedding.SignedPencils.P03.native_carried_elected_local_priced_cover
