import CriticalEmbedding.Coefficients.SingularChartAvoidance
import CriticalEmbedding.Coefficients.NonpolarIncidenceCharts

/-! Relative general position on the original energy and incidence charts.
The compactly prescribed marks and all previously chosen simplex faces
remain fixed during each local deformation. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open scoped ContDiff Topology BigOperators Classical InnerProductSpace
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

variable (R : OldLine n → ℝ)
  (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
local notation "Tg" => EnergyTangentProduct a.val
local notation "Par" => (Tg × Pol)
variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))

local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (pol : P →L[ℝ] (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (idx : ProjectorChartIndex n (n-1) (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
local notation "Bad" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R pol
local notation "AtMark" => fullEnergyMarkedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Chart" => originalProjectorChart z.oldRows basis idx
local notation "Rep" => energyHemisphereFamily R a.val

local notation "InChart" => chartNonpolarIncidence (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a basis pol idx
local notation "Joint" => ((Tg×P)×Model)


local notation "Eqn" => nonpolarChartEquations (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) «D» raw z sf ds x s c b R a basis pol idx
local notation "Exc" => ({p : Tg×P | (Rep p.1,p.2)∈Bad} : Set (Tg×P))

/-- Closedness on every affine-polynomial inclusion follows by pulling back
the same full bad set. Low-rank tests ignore the polynomial component;
the two-root and singular-root tests use its image under the chosen map. -/
theorem isClosed_actualChartExceptional (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) : IsClosed Exc := by
  let sphere := energyProductHemisphere R hR a
  let param (q : Tg×P) := (sphere q.1,pol q.2)
  have spCont : Continuous (fun v : Tg => sphere v) := (energyHemisphere_smooth R hR a.val).continuous.subtype_mk _
  have polCont : Continuous (fun p : P => pol p) :=
    continuous_pi fun j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Old x →L[ℝ] Nrm x) j).comp pol).continuous
  have cont : Continuous param := (spCont.comp continuous_fst).prodMk (polCont.comp continuous_snd)
  exact (isClosed_energyExceptional (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol).preimage cont

private theorem pi_top_eq_normed_top {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] :
    (Pi.topologicalSpace : TopologicalSpace (∀ i, F i)) =
      (Pi.normedAddCommGroup (G := F)).toUniformSpace.toTopologicalSpace := by
  let tN : TopologicalSpace (∀ i, F i) := (Pi.normedAddCommGroup (G := F)).toUniformSpace.toTopologicalSpace
  apply le_antisymm
  · intro s hs
    have hball : ∀ a ∈ s, ∃ ε > 0, ∀ b, (∀ j, dist (b j) (a j) < ε) → b ∈ s := by
      letI : NormedAddCommGroup (∀ i, F i) := Pi.normedAddCommGroup (G := F)
      intro a ha
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs a ha
      exact ⟨ε, hε, fun b hb => hsub ((dist_pi_lt_iff hε).mpr hb)⟩
    exact (@isOpen_iff_forall_mem_open (∀ i, F i) Pi.topologicalSpace s).mpr fun a ha => by
      obtain ⟨ε, hε, hsub⟩ := hball a ha
      exact ⟨Set.univ.pi fun j => Metric.ball (a j) ε,
        fun b hb => hsub b fun j => hb j (Set.mem_univ j),
        isOpen_set_pi Set.finite_univ fun j _ => Metric.isOpen_ball,
        fun j _ => Metric.mem_ball_self hε⟩
  · change tN ≤ Pi.topologicalSpace
    rw [← @continuous_id_iff_le (∀ i, F i) tN Pi.topologicalSpace]
    letI : NormedAddCommGroup (∀ i, F i) := Pi.normedAddCommGroup (G := F)
    exact continuous_pi fun j =>
      Metric.continuous_iff.mpr fun a ε hε =>
        ⟨ε, hε, fun b hb => by
          rw [dist_eq_norm]
          exact (norm_le_pi_norm (b - a) j).trans_lt (by simpa only [dist_eq_norm] using hb)⟩

private theorem prod_top_eq_normed_top {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] :
    (@instTopologicalSpaceProd A B _ _ : TopologicalSpace (A × B)) =
      (Prod.normedAddCommGroup (E := A) (F := B)).toUniformSpace.toTopologicalSpace := by
  let tN : TopologicalSpace (A × B) := (Prod.normedAddCommGroup (E := A) (F := B)).toUniformSpace.toTopologicalSpace
  apply le_antisymm
  · intro s hs
    have hball : ∀ p ∈ s, ∃ ε > 0, ∀ q, dist q.1 p.1 < ε → dist q.2 p.2 < ε → q ∈ s := by
      letI : NormedAddCommGroup (A × B) := Prod.normedAddCommGroup
      intro p hp
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs p hp
      exact ⟨ε, hε, fun q h1 h2 => hsub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h1 h2)⟩
    exact (@isOpen_iff_forall_mem_open (A × B) (@instTopologicalSpaceProd A B _ _) s).mpr fun p hp => by
      obtain ⟨ε, hε, hsub⟩ := hball p hp
      exact ⟨Metric.ball p.1 ε ×ˢ Metric.ball p.2 ε,
        fun q hq => hsub q hq.1 hq.2,
        Metric.isOpen_ball.prod Metric.isOpen_ball,
        ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩⟩
  · change tN ≤ @instTopologicalSpaceProd A B _ _
    rw [← @continuous_id_iff_le (A × B) tN (@instTopologicalSpaceProd A B _ _)]
    change @Continuous (A × B) (A × B) tN (@instTopologicalSpaceProd A B _ _) (fun p => (p.1, p.2))
    letI : NormedAddCommGroup (A × B) := Prod.normedAddCommGroup
    refine Continuous.prodMk ?_ ?_
    · exact Metric.continuous_iff.mpr fun p ε hε => ⟨ε, hε, fun q hq => by
        rw [Prod.dist_eq] at hq; exact (le_max_left _ _).trans_lt hq⟩
    · exact Metric.continuous_iff.mpr fun p ε hε => ⟨ε, hε, fun q hq => by
        rw [Prod.dist_eq] at hq; exact (le_max_right _ _).trans_lt hq⟩

/-- Actual small and enlarged energy parameters have simplex avoidance
up to domain dimension strictly less than n+6. On the entire nonpolar
incidence the model dimension drops by c and the guaranteed range is
strictly less than n+6-c. The bad set upstairs is the whole inverse image
of the same parameter deletion. -/
theorem original_energy_and_incidence_general_position
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    relativeSimplexAvoidance Exc univ (n+6) ∧
    ∀ (p : P) (k : Model),((0,p),k)∈InChart →
      let q₀ : Joint := ((0,p),k)
      let cod := n+1-n/20
      ∃ (fr : Fr) (O : Set Joint) (H : ResidualCoordinates (Eqn fr) q₀ O),
        let L := (fderiv ℝ (Eqn fr) q₀).ker
        let V : Set L := {t | (t,0)∈H.chart.target}
        let T : Set L := {t | t∈V ∧ (H.chart.symm (t,0)).1∈Exc}
        IsOpen V ∧ 0∈V ∧ Module.finrank ℝ L+cod=Module.finrank ℝ (Tg×P) ∧
        (∀ q∈H.chart.source,q∈InChart ↔ (H.chart q).2=0) ∧ relativeSimplexAvoidance T V (n+6-cod) := by
  have closed := isClosed_actualChartExceptional (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a pol
    metric hn inj κ frames hR hf hsol
  have hTgTop : (Pi.topologicalSpace : TopologicalSpace Tg) =
      (Pi.normedAddCommGroup (G := fun i : OldLine n => (innerSL ℝ (a.val i)).toLinearMap.ker)).toUniformSpace.toTopologicalSpace :=
    pi_top_eq_normed_top (ι := OldLine n) (F := fun i : OldLine n => (innerSL ℝ (a.val i)).toLinearMap.ker)
  have hProdTop : (@instTopologicalSpaceProd Tg P Pi.topologicalSpace _ : TopologicalSpace (Tg × P)) =
      (@Prod.normedAddCommGroup Tg P
        (Pi.normedAddCommGroup (G := fun i : OldLine n => (innerSL ℝ (a.val i)).toLinearMap.ker)) _).toUniformSpace.toTopologicalSpace :=
    (congrArg (fun t => @instTopologicalSpaceProd Tg P t _) hTgTop).trans
      (@prod_top_eq_normed_top Tg P
        (Pi.normedAddCommGroup (G := fun i : OldLine n => (innerSL ℝ (a.val i)).toLinearMap.ker)) _)
  have openCompl : @IsOpen (Tg × P)
      (@Prod.normedAddCommGroup Tg P
        (Pi.normedAddCommGroup (G := fun i : OldLine n => (innerSL ℝ (a.val i)).toLinearMap.ker)) _).toUniformSpace.toTopologicalSpace
      Excᶜ :=
    hProdTop ▸ closed.isOpen_compl
  have cov := (exceptional_in_real_coordinates (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a basis pol idx
    metric hn hR κ frames hf hsol).1
  constructor
  · exact cov.relative_singular_simplex isOpen_univ (by rw [← Set.compl_eq_univ_sdiff]; exact openCompl)
  · intro p k hit q₀ cod
    obtain ⟨fr,O,H,openV,atV,dim,root,covers⟩ := nonpolar_exceptional_chart_cover (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε
      x s c b R a basis pol idx metric hn hR κ frames hf hsol p k hit
    let L := (fderiv ℝ (Eqn fr) q₀).toLinearMap.ker
    let V : Set L := {t | (t,0)∈H.chart.target}
    let pull (t : L) : Tg×P := (H.chart.symm (t,0)).1
    have cp : @ContinuousOn L (Tg × P) _
        (@Prod.normedAddCommGroup Tg P
          (Pi.normedAddCommGroup (G := fun i : OldLine n => (innerSL ℝ (a.val i)).toLinearMap.ker)) _).toUniformSpace.toTopologicalSpace
        pull V :=
      (contDiff_fst.comp_contDiffOn (H.from_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => h))).continuousOn
    have openGood : IsOpen (V ∩ pull ⁻¹' Excᶜ) := cp.isOpen_inter_preimage openV openCompl
    have eq : V \ {t : L | t∈V ∧ pull t∈Exc}=V ∩ pull ⁻¹' Excᶜ := by
      ext t
      change (_ ∧ ¬(_ ∧ _)) ↔ (_ ∧ ¬_)
      tauto
    exact ⟨fr,O,H,openV,atV,dim,root,covers.relative_singular_simplex openV (by rw [eq]; exact openGood)⟩

#print axioms isClosed_actualChartExceptional
#print axioms original_energy_and_incidence_general_position

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
