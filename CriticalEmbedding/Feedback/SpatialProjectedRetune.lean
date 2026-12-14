import CriticalEmbedding.Feedback.SpatialProjectedMask
import CriticalEmbedding.Feedback.SpatialOwnerHarmonic
import CriticalEmbedding.Feedback.ActualTerminalRetune
import CriticalEmbedding.Feedback.ActualTerminalError

/-! Recover the real strain estimate from the same terminal balance.
The projection charge and entry are fixed before selecting an owner,
a lattice center, a source, a field, or a later installation. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline
  GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal TensorProduct
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
  Correction.IntegerCarriers SignedPencils.P04 GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

def ownerPhaseBudget (J : ℕ) (cap : ℝ) : ℝ :=
  let p := (max 1 (2*cap))^J
  ‖Complex.ofRealCLM‖*p + (2:ℝ)^J*p*‖Complex.I‖

def ownerResidualPrice (n J : ℕ) (B I cap : ℝ) : ℝ :=
  let C := registeredActualProjectionPrice n (J+1) B I
  let T := registeredTerminalTestPrice n (StressCoordinateModel n) J C
  (2:ℝ)^J*registeredTerminalStrainPrice J (ownerPhaseBudget J cap) T

variable {idx M Cut : Type*} {n stage : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

def ownerRetunedEntry (ag : BufferedScalarAtlas idx n M) (geo : MixedPriceGeometry ag)
    (par : PhysicalFeedbackParameters n stage) (J : ℕ) (B I : ℝ) : Pos :=
  let A₀ := (original_charged_chart_displacement_near ag geo).choose_spec.2.choose
  let factor := 4*((n:ℝ)+1)*(1+1*(1*2+2))
  let H := 1+(4*A₀+2*1*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
  let C := registeredActualProjectionPrice n (J+1) B I
  ⟨min (fixedSourceThreshold (C*H*(128/33)) (blockExponent stage/640-par.β) (1/2))
      (fixedSourceThreshold (1*1*(128/33)) (blockExponent stage/640-par.β) (1/2)),by
    have one : 1 ≤ A₀ := (original_charged_chart_displacement_near ag geo).choose_spec.2.choose_spec.1
    have nonneg := zero_le_one.trans one
    have high : 1 ≤ H := by
      unfold H factor
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact lt_min (registered_terminal_radius par high
      (registered_actual_projection_price_nonneg n (J+1) B I)).1
      (registered_terminal_radius par (H:=1) (C:=1) le_rfl zero_le_one).1⟩

theorem owner_reader_prepaid (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (J : ℕ) (B I cap : ℝ) :
    0 ≤ registeredTerminalReaderPrice j (ownerResidualPrice n J B I cap) := by
  have cp := registered_actual_projection_price_nonneg n (J+1) B I
  have tp := registered_terminal_test_price_nonneg (S:=StressCoordinateModel n) (n:=n) J cp
  have hp : 0 ≤ ownerPhaseBudget J cap := by
    have base : 0 ≤ max 1 (2*cap) := zero_le_one.trans (le_max_left _ _)
    unfold ownerPhaseBudget
    positivity
  apply registered_terminal_reader_nonneg
  unfold ownerResidualPrice registeredTerminalStrainPrice
  positivity

variable [Fintype Cut] {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

/-- The projected balance is supplied by the terminal solve on its
actual two physical sums. Their common mask is zero-extended in owner
coordinates. The result reads the original raw rows on the measured
ball, at the unchanged slot width. -/
theorem owner_retuned_strain
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (site : MixedPhysicalSite Letter idx n M) (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t B I cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (J : ℕ) (order : J+1 ≤ ord) (w : Pos) (fit : (w:ℝ) ≤ 2*t)
    (scale : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    {x : ℝ} {c z : CriticalEmbedding.E n}
    (moment : RegisteredActualSlotMomentBound site par 1 x c z)
    (band : Real.sqrt (site.amplitude^x) ≤ Real.sqrt (site.amplitude^blockExponent stage))
    {owner : CriticalEmbedding.E n} {space : ℝ}
    (center : c ∈ closedBall owner space) (buffer : closedBall owner space ⊆ P.window)
    (phase : Letter → M → ℝ) (wave : Letter → ℝ) (key : Letter)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n)) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U : MixedPhysicalWeight Letter n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (u : Pos) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let h := site.amplitude
    let mesh := Real.sqrt (h^blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let O := ball z (2*(A₀*((2*((n:ℝ)+1))*mesh)))
    let d : Pos := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.2⟩
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let symbols := U.carriers (L.phase o) (L.wavelength o)
    let pair := fun f ↦ quarticFoldedSourceRows j symbols symbols symbols e e row 0 f
    let rows := pair (fun y ↦ G.partition cell (e.symm y))
    let extended := pair (G.ownerMask cell o)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let price := ownerResidualPrice n J B I cap
    h ≤ (ownerRetunedEntry site.atlas geo par J B I:ℝ) →
    O ⊆ closedBall owner space →
    wave key = (d:ℝ)^2 → (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2 →
    tsupport (G.partition cell) ⊆ e.source →
    ∀ gate : CriticalEmbedding.E n → ℝ, tsupport gate ⊆ e.target →
      e.symm '' tsupport gate ⊆ rim.body o →
    ∀ (m : ℕ), J ≤ m →
    ∀ (dst : CriticalEmbedding.E n → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ),
    (∀ y, gate (c+(u:ℝ) • y) • dst y = dst y) →
    ForcingJet m u univ univ (fun y ↦ dst ((u:ℝ)⁻¹ • (y-c))) E₀ →
    ∀ V : QuarticModeField n M,
    let strain := fun a b f ↦ quarticPacketComponent e a b
      (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference f)
    let total := registeredTerminalReaderPrice j price * E₀
    (∀ y ∈ P.window ∩ e.target, ∀ a b : CriticalEmbedding.E n,
      let v := N₁.stress.symm (symmetricSquareProduct (CriticalEmbedding.E n) a b)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (strain a b V.realField y : ℂ) + Complex.I*(strain a b V.imagField y : ℂ) -
          carrier y*((extended.1 y v : ℂ)+Complex.I*(extended.2 y v : ℂ)) =
          -(2*(carrier y * dst ((u:ℝ)⁻¹ • (y-c)) q))) →
    0 ≤ total ∧ ∃ err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n),
      ContDiffOn ℝ ∞ err O ∧
      (∀ y ∈ O, ∀ a b, strain a b V.realField y -
        (carrier y * integerReturnPrincipal j rows a b y).re = err y a b) ∧
      (∀ ℓ ≤ J, ∀ a b, ForcingJet ℓ δ O O (fun y ↦ err y a b) (total*‖a‖*‖b‖)) ∧
      ForcingJet J δ O O err total := by
  intro e L geo h mesh A₀ O d δ row carrier symbols pair rows extended proj price enter inside
    period pulse source gate target covered m grade dst E₀ kept jet V strain total identity
  have harmonic := owner_harmonic_on_gates site rim phase wave o key ξ c d registered period
    k hp u pulse J bounded
  have model := harmonic.2.1 O
  have same := (harmonic.2.2 gate target covered).1
  obtain ⟨nonneg,_,invoice⟩ := registered_actual_terminal_retuned_strain site par o P metricEq
    paid J order w fit scale moment band center buffer (ownerPhaseBudget J cap) model.budget.2.1
  have test := invoice inside enter k hi u pulse m grade dst E₀ carrier _ gate kept same jet model
  have mask := (G.ownerMask_geometry cell o source).2.2.2
  apply registered_terminal_real_strain j e site.σ site.reference V.realField V.imagField
    (O:=O) isOpen_ball rows carrier (J:=J) d nonneg jet.budget.2.1
  intro a b v
  apply test v
  intro y hy q eq
  have win := buffer (inside hy)
  have ok := N₁.inside (P.inDomain win)
  have agree : G.ownerMask cell o y = G.partition cell (e.symm y) := (mask y ok).eq_of_nhds
  have read := identity y ⟨win,ok⟩ a b
  rw [stress] at read
  have left : extended.1 y = rows.1 y := by
    simp only [extended,rows,pair,quarticFoldedSourceRows,agree]
  have right : extended.2 y = rows.2 y := by
    simp only [extended,rows,pair,quarticFoldedSourceRows,agree]
  rw [left,right] at read
  exact read q eq

#print axioms owner_reader_prepaid
#print axioms owner_retuned_strain
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
