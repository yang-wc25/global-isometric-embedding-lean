import CriticalEmbedding.Feedback.SpatialProjectedRetune
import CriticalEmbedding.Feedback.ActualTerminalDelayed
import CriticalEmbedding.Feedback.ActualTerminalBalance

/-! Recover the last projected reading with both unentered source
increments. The same next gate keeps the residual and both increments.
No estimate on an unweighted kernel basis is needed. -/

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

variable {n visits grade J : ℕ}


/-- Buy the last two input readings at the physical cube price. The
coefficient uses the original overlap cap and the amplitude-one list.
A later choice of the kernel tests does not change it. -/
theorem registered_owner_late_readings
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (positive : 1 ≤ visits) (fee solution : Fin (visits+1) → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (start : 0 ≤ initial)
    (mass intensity : ℝ≥0) (overlapCap : ℝ) {velocity : ℝ} (vn : 0 ≤ velocity)
    (coeff : Fin (visits+1) → ℝ) (cn : ∀ i, 0 ≤ coeff i)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    let gain := 7*(blockExponent stage/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i, solution i*unit i.val
    let radius := ((mass*intensity:ℝ≥0):ℝ)
    let cap := (radius*overlapCap*velocity)^2*base^2
    let lo : Fin (visits+1) := ⟨visits-1,by omega⟩
    let hi : Fin (visits+1) := Fin.last visits
    let left := coeff lo*cap
    let right := coeff hi*cap
    0 ≤ 2*(left+right) ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ mag : ℝ, 0 ≤ mag → mag ≤ radius →
    ∀ overlap : ℝ, 0 ≤ overlap → overlap ≤ overlapCap → ∀ d : Pos,
    let vals := registeredFineValues fee h par.η gain initial
    let bill := fun i ↦ solution i*h^(-par.η)*((d:ℝ)^3*vals i.val)
    let charge := fun i ↦ |mag| * (overlap*(velocity*(bill i/(d:ℝ)^3)))
    let decay := h^(registeredTerminalLateExponent par visits)
    ∀ (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
      (inc : ℕ → SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ)),
      (∀ i : Fin (visits+1), visits-1 ≤ i.val →
        RegisteredFineReading rect tests (inc i.val) (coeff i*((∑ j, charge j)*charge i))) →
      RegisteredFineReading rect tests (inc (visits-1)) (left*decay) ∧
      RegisteredFineReading rect tests (inc visits) (right*decay) := by
  intro gain unit base radius cap lo hi left right
  have bound := registered_terminal_prefix_charge par visits positive fee solution nf ns initial start
    mass intensity overlapCap vn
  have nn : 0 ≤ cap := bound.1
  refine ⟨mul_nonneg zero_le_two (add_nonneg (mul_nonneg (cn lo) nn) (mul_nonneg (cn hi) nn)),?_⟩
  intro h hp small mag mn size overlap nonneg fit d vals bill charge decay rect tests inc actual
  have paid := (bound.2 h hp small mag mn size overlap nonneg fit d).2
  have late (i : Fin (visits+1)) (gone : visits-1 ≤ i.val) :
      RegisteredFineReading rect tests (inc i.val) (coeff i*cap*decay) := by
    apply (actual i gone).increase
    rw [mul_assoc (coeff i) cap decay]
    exact mul_le_mul_of_nonneg_left (paid i gone) (cn i)
  exact ⟨late lo le_rfl,late hi (Nat.sub_le _ _)⟩

#print axioms registered_owner_late_readings

/-- The terminal jet carries the true two section costs at the same
slow width. The incoming balance need only be held by its own gate.
For the unentered increments only the final two supports are used. -/
theorem registered_owner_delayed_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (positive : 1 ≤ visits) (orders : J ≤ grade)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (c : CriticalEmbedding.E n) (u : Pos)
    (mask : CriticalEmbedding.E n → ℝ) (χ : ℕ → CriticalEmbedding.E n → ℝ)
    (flat : ∀ z ∈ tsupport mask, χ (visits+1) z = 1)
    (next : ∀ z ∈ tsupport (χ visits), χ (visits+1) z = 1)
    (seed : SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ))
    (inc : ℕ → SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ))
    (balance : Fin (visits+1+1) → SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ))
    (total : seed = ∑ i ∈ Finset.range (visits+1), inc i)
    (v left right scale : ℝ) :
    let rect := registeredPrimaryRectangles ids 7 grade (visits+1) (Fin.last (visits+1))
    let x := fun y : CriticalEmbedding.E n ↦ c+(u:ℝ) • y
    let out := balance (Fin.last (visits+1))
    let pref := fun i : Fin (visits+1+1) ↦ registeredDelayedPrefix inc i.val
    let last := registeredDelayedRemainder seed balance pref (Fin.last (visits+1))
    tsupport (out : CriticalEmbedding.E n → V →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport (χ visits) →
    (∀ y, mask (x y) = 0 → inc (visits-1) y = 0 ∧ inc visits y = 0) →
    RegisteredFineReading rect tests out v →
    RegisteredFineReading rect tests (inc (visits-1)) (left*scale) →
    RegisteredFineReading rect tests (inc visits) (right*scale) →
    (∀ y, χ (visits+1) (x y) • last y = last y) ∧
    ForcingJet J u univ univ (fun y ↦ last ((u:ℝ)⁻¹ • (y-c)))
      (2*v + 2*(left+right)*scale) := by
  intro rect x out pref last support foot current first second
  have same : last = out + inc (visits-1) + inc visits :=
    registered_delayed_last_remainder seed inc balance positive total
  rw [same]
  constructor
  · intro y
    have kept : χ (visits+1) (x y) • out y = out y := by
      by_cases hit : x y ∈ tsupport (χ visits)
      · rw [next _ hit,one_smul]
      have zero : y ∉ tsupport (out : CriticalEmbedding.E n → V →L[ℝ] ℂ) :=
        fun hy ↦ hit (support hy)
      rw [image_eq_zero_of_notMem_tsupport zero,smul_zero]
    change χ (visits+1) (x y) • (out y + inc (visits-1) y + inc visits y) =
      out y + inc (visits-1) y + inc visits y
    by_cases here : x y ∈ tsupport mask
    · rw [flat _ here,one_smul]
    obtain ⟨lo,hi⟩ := foot y (image_eq_zero_of_notMem_tsupport here)
    rw [lo,hi,add_zero,add_zero]
    exact kept
  · have tail₁ := RegisteredFineReading.terminal_balance (grid:=ids) (N:=7) (L:=visits)
      orders first c u
    have tail₂ := RegisteredFineReading.terminal_balance (grid:=ids) (N:=7) (L:=visits)
      orders second c u
    have lastJet := RegisteredFineReading.terminal_balance (grid:=ids) (N:=7) (L:=visits)
      orders current c u
    have all := ForcingJet.add isOpen_univ Subset.rfl
      (ForcingJet.add isOpen_univ Subset.rfl lastJet tail₁) tail₂
    rw [show 2*v + 2*(left+right)*scale = 2*v + 2*(left*scale) + 2*(right*scale) by ring]
    exact all

#print axioms registered_owner_delayed_jet

variable {idx M Cut : Type*} {stage : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

variable [Fintype Cut] {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}


/-- Apply the actual retuned strain reader to the same delayed history.
The last source cost is the sum of the two original charges, each
reconstructed from its real and imaginary sections. -/
theorem owner_retuned_delayed_strain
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
    ∀ χ : ℕ → CriticalEmbedding.E n → ℝ,
      tsupport (χ (visits+1)) ⊆ e.target →
      e.symm '' tsupport (χ (visits+1)) ⊆ rim.body o →
      (∀ y ∈ tsupport (G.ownerMask cell o), χ (visits+1) y = 1) →
      (∀ y ∈ tsupport (χ visits), χ (visits+1) y = 1) →
    1 ≤ visits → J ≤ grade →
    ∀ (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (tests : Fin 2 → (N₁.row c).ker)
      (seed : SchwartzMap (CriticalEmbedding.E n) ((N₁.row c).ker →L[ℝ] ℂ))
      (inc : ℕ → SchwartzMap (CriticalEmbedding.E n) ((N₁.row c).ker →L[ℝ] ℂ))
      (balance : Fin (visits+1+1) → SchwartzMap (CriticalEmbedding.E n) ((N₁.row c).ker →L[ℝ] ℂ))
      (v left right lift : ℝ),
    let rect := registeredPrimaryRectangles ids 7 grade (visits+1) (Fin.last (visits+1))
    let shift := fun y : CriticalEmbedding.E n ↦ c+(u:ℝ) • y
    let out := balance (Fin.last (visits+1))
    let pref := fun i : Fin (visits+1+1) ↦ registeredDelayedPrefix inc i.val
    let dst := registeredDelayedRemainder seed balance pref (Fin.last (visits+1))
    let decay := (h^lift)^(registeredTerminalLateExponent par visits)
    let E₀ := 2*v + 2*(left+right)*decay
    seed = ∑ i ∈ Finset.range (visits+1), inc i →
    tsupport (out : CriticalEmbedding.E n → (N₁.row c).ker →L[ℝ] ℂ) ⊆ shift ⁻¹' tsupport (χ visits) →
    (∀ y, G.ownerMask cell o (shift y) = 0 → inc (visits-1) y = 0 ∧ inc visits y = 0) →
    RegisteredFineReading rect tests out v →
    RegisteredFineReading rect tests (inc (visits-1)) (left*decay) →
    RegisteredFineReading rect tests (inc visits) (right*decay) →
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
    period pulse source χ target covered flat next positive orders ids tests seed inc balance v left
    right lift rect shift out pref dst decay E₀ total support foot current first second V strain bill read
  obtain ⟨kept,jet⟩ := registered_owner_delayed_jet positive orders ids tests c u (G.ownerMask cell o)
    χ flat next seed inc balance total v left right decay support foot current first second
  exact owner_retuned_strain j site par rim o P metricEq stress paid J order w fit scale moment
    band center buffer phase wave key ξ bounded registered G cell k hp hi u enter inside period
    pulse source (χ (visits+1)) target covered J le_rfl dst E₀ kept jet V read

#print axioms owner_retuned_delayed_strain
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
