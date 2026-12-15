import CriticalEmbedding.Feedback.NeonMeasuredBandMeanBridge
import CriticalEmbedding.Feedback.PhysicalJointLayers
import CriticalEmbedding.Feedback.PhysicalMeasuredStencils
import CriticalEmbedding.Feedback.PhysicalPlacedHermite
import CriticalEmbedding.Feedback.PhysicalColumnOrder
import CriticalEmbedding.Feedback.HistoryHermitePlacement
import CriticalEmbedding.Feedback.PhysicalBandIntensity
import CriticalEmbedding.Feedback.PhysicalProductColumns

/-!
# Original-metric dichotomy wired to `PhysicalJointLayers`, `PhysicalPlacedHermite`,
`PhysicalMeasuredStencils`, `PhysicalOrderMean`, and `PhysicalOwnerLayer`

This module closes the pre-installation layout purchase, room-level `NormalPlan`
+ `PlacedReturn` + `SolvedColumn` synthesis, multi-room `measured_stencils`
band assembly, `OwnerLayerNormalBoundAt` owner-layer normal-projection bounds,
and `MaterialGridMeanData` delivery on the **very same** installation and
**very same** least failed positive state `(r, p)` of the original-metric
dichotomy (`original_metric_band_mean_dichotomy`).

Strict legal quantifier order throughout:
1. On `(M, g)` elect `(I, atlas, cut, collar, L, α, reserve)` BEFORE `guard`,
   `blocks`, `request`, `Fstar`, `s`.
2. Elect `blocks` BEFORE `request`, `Fstar`, `s`; this fixes `exitGainPrice`
   at every stage `r` (`initial_band r 0 := max 0 (exitGainPrice (blocks.block r) (Q r) guard)`).
3. Pre-pay BEFORE `request`, `Fstar`, `s` at every stage `r`:
   - `PhysicalJointLayers.joint_layer_entry` (`mass`, `total`, `atom`, `PreparedLayout`,
     `ratio`, `error`, and `EntryForRoomsWith.{0, 0, 0}`),
   - `PhysicalOrderMean.installed_grid_mean_at` (`limitMean`),
   - `InstalledDrawWidth.installed_draw_width` (`limitDraw`), and
   - `PhysicalOwnerLayer.physical_owner_layer` at every band `t : Fin (depth r)` (`limitOwner`).
4. Gate `request r` against `demandValueEntry` and the unified pre-installation
   `limitJoint r` BEFORE `Fstar` and `s`.
5. At the least failed positive state `(r, p)`, discharge automatically:
   - `FixedJointHaarEstimate`, `law.real univ ≤ mass`, `law.real univ * menu B ≤ atom`,
     and `productDensity` bounds from `PreparedLayout`,
   - `SpatialGaussianFamily`, `EnergyAgreement`, `G.law₀`, `G.menu` identities,
     and `NormalPlan` from `joint_room_of_native_angular_family`,
   - `PhysicalSourceRowGeometry` on `O = ball center (8 * u)` from
     `installed_draw_width` + `reached_owner_geometry_at` + `reference_hermite_geometry`,
   - `PlacedReturn` and `SolvedColumn.{_, _, _, 0}` (with damping and both ground
     equations discharged via `physical_native_entry` + `hDamp`) from
     `PhysicalPlacedHermite.registered_room_placements`,
   - `LocalNormals` + `SolvedGrid.{0, _, _, 0}` + `HistoryLayerLabels` from
     `PhysicalMeasuredStencils.measured_stencils`, and
   - `MaterialGridMeanData ... (compactPhysicalBook (cost r)) U V Z 0` +
     `OwnerLayerNormalBoundAt` on the very same `site`.
-/

noncomputable section
set_option autoImplicit false

open Set Function Metric Filter MeasureTheory Manifold Bundle Topology
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Installation Correction.Phase1
  Convergence.Smoothing Reference
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint.PhysicalSampleRoom
open CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
  RealizedNormalMean

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonJointFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance neonJointFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

private abbrev neonJointMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonJointMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonJointMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] neonJointMapNorm neonJointMapSeminorm neonJointMapSpace

private abbrev neonJointMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonJointMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := neonJointMapNorm A B
  infer_instance

attribute [local instance 2300] neonJointMapOpNorm neonJointMapTopology

private abbrev neonJointLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] neonJointLinearSeminorm

private abbrev neonJointSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] neonJointSecondSeminorm

private abbrev neonJointShapeAdd (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    AddCommMonoid (StrongDual ℝ V × ChartForm V × ChartForm V × W × W) := by
  letI : AddCommMonoid (StrongDual ℝ V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] ℝ))
  letI : AddCommMonoid (ChartForm V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] StrongDual ℝ V))
  infer_instance

attribute [local instance 2500] neonJointShapeAdd

universe u v w

variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)

/-- Pure finite minimum of a nonempty family of positive real thresholds. -/
private theorem exists_fin_min_pos {m : ℕ} (hm : 0 < m) (f : Fin m → Pos) :
    ∃ c : Pos, ∀ i : Fin m, (c : ℝ) ≤ (f i : ℝ) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let val := Finset.univ.inf' hne (fun i ↦ (f i : ℝ))
  have hpos : 0 < val := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ (f i).property
  exact ⟨⟨val, hpos⟩, fun i ↦ Finset.inf'_le (fun j ↦ (f j : ℝ)) (Finset.mem_univ i)⟩

/-- Pure congruence for `singleHistoryMark` along an equality of centered Gaussian menus. -/
private theorem singleHistoryMark_eq_of_menu_eq {Ω : Type*} {n₀ : ℕ}
    {M₁ M₂ : CenteredGaussianMenu Ω n₀} (hEq : M₁ = M₂) (h1 : M₁.size = 1) (h2 : M₂.size = 1)
    (θ : Ω) (p : ℝ × CriticalEmbedding.E n₀) :
    singleHistoryMark (M₁.mark θ p) h1 = singleHistoryMark (M₂.mark θ p) h2 := by
  subst hEq
  rfl

/-- Pure scalar monotonicity of the signed-cone exponential weight floor in the sheet count. -/
private theorem signed_cone_weight_floor_mono {Kvec δ : ℝ} {card count : ℕ}
    (hK : 0 ≤ Kvec) (hδ : 0 < δ) (hle : card ≤ count) :
    Real.exp (-(Kvec * ((count : ℝ) / δ))) ≤ Real.exp (-(Kvec * ((card : ℝ) / δ))) := by
  refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hK))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hδ.le

/-- Pre-installation column bill matching `PhysicalPlacedHermite.registered_room_placements`
definitionally at stage `stage`, grade `J`, and normal rank `k`. -/
@[reducible] def prepaidColumnBill
    {stage k ℓ : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage) (J need moments : ℕ)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (L α row inverse freq right damping : ℝ) (hd : 0 < damping)
    (fee solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ) : ℝ :=
  let Cχ := (history_fine_masks n ℓ need).choose
  let B := historyVisitBound L α row inverse freq right Cχ
  coveredColumnCost par J k stress fee solution initialOwner L α B row inverse
    damping (1 / 4) moments 1 hd

omit [CompactSpace M] in
/-- Theorem 1 (Product law & signed-cone intensity bridge):
1. On any finite product of compact convex bodies `K (arity j)` with Haar measures
   `μ (arity j)`, `PhysicalProductColumns.materialAngleLaw` is definitionally equal to
   `(compactMaterialHaar (univ.pi ...) (Measure.pi ...)).withDensity (productDensity μ K arity j)`,
   connecting `productColumnMenu` directly to `PreparedLayout` and `physical_native_family`.
2. For any `SpatialGaussianFamily A I` with `Fintype.card I ≤ count` and a uniform
   unit-sphere signed-cone margin `(Kvec, δ > 0)`, every balancing weight
   `((A z).menu b).positiveWeight j` lies in
   `Icc (Real.exp (-(Kvec * ((count : ℝ) / δ)))) (count : ℝ)`,
   discharging the `weightA` hypothesis of `joint_room_of_native_angular_family`. -/
theorem product_signed_cover_weight_bounds
    {s count k : ℕ} {Zang : ℕ → Type} [∀ j, NormedAddCommGroup (Zang j)]
    [∀ j, NormedSpace ℝ (Zang j)] [∀ j, FiniteDimensional ℝ (Zang j)]
    [∀ j, MeasurableSpace (Zang j)] [∀ j, BorelSpace (Zang j)]
    (μ : ∀ j, Measure (Zang j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j, Set (Zang j)) (arity : Fin s → ℕ) :
    (∀ j : Fin s,
      materialAngleLaw (fun i ↦ μ (arity i)) (fun i ↦ K (arity i)) j =
        (compactMaterialHaar (Set.univ.pi fun i ↦ K (arity i))
          (Measure.pi fun i ↦ μ (arity i))).withDensity
            (fun _ ↦ (productDensity μ K arity j : ℝ≥0∞))) ∧
    ∀ {S I P : Type} [Fintype idx] [Fintype I]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [MeasurableSpace P] [BorelSpace P]
      {Kθ : Set P} {site : MixedPhysicalSite Key idx n M} {i : idx} {σ : ℝ}
      {F : M → Y} {N_ch : NormalMeanChart S k F (site.chart i) σ}
      {A : (z : N_ch.domain) → PhysicalMeanCover N_ch z.1 z.2 Kθ},
      SpatialGaussianFamily A I → Fintype.card I ≤ count →
      ∀ {Kvec δ : ℝ}, 0 ≤ Kvec → 0 < δ →
      (∀ (z : N_ch.domain) (b : Fin (A z).count)
        (u : CriticalEmbedding.E ((A z).menu b).dim), ‖u‖ = 1 →
        ∃ j, δ ≤ inner ℝ (((A z).menu b).vector j) u) →
      (∀ (z : N_ch.domain) (b : Fin (A z).count) (j : Fin ((A z).menu b).count),
        ‖((A z).menu b).vector j‖ ≤ Kvec) →
      ∀ (z : N_ch.domain) (b : Fin (A z).count) (j : Fin ((A z).menu b).count),
        ((A z).menu b).positiveWeight j ∈
          Icc (Real.exp (-(Kvec * ((count : ℝ) / δ)))) (count : ℝ) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro S I P _ _ _ _ _ _ _ _ _ _ Kθ site i σ F N_ch A G hcard Kvec δ hK hδ hvisible hnorm z b j
  have hmem := G.menu_weight_bounds_of_unit z b hδ (hvisible z b) j (hnorm z b j)
  exact ⟨(signed_cone_weight_floor_mono hK hδ hcard).trans hmem.1,
    hmem.2.trans (Nat.cast_le.mpr hcard)⟩

omit [T2Space M] [CompactSpace M] in
/-- Internal parameter-stripped extraction of the damping coercivity and both ground
vector equations on `singleHistoryMark ((G.menu a).mark θ (d, z))` from `physical_native_entry`. -/
private theorem native_mark_damping_and_ground
    {k : ℕ} {I P S : Type} [Fintype idx] [Fintype I]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {Kθ : Set P} {site : MixedPhysicalSite Key idx n M} {i : idx}
    {R N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ}
    {A : (z : R.domain) → PhysicalMeanCover R z.1 z.2 Kθ}
    {Zang : I → Type} [∀ a, NormedAddCommGroup (Zang a)] [∀ a, NormedSpace ℝ (Zang a)]
    [∀ a, FiniteDimensional ℝ (Zang a)] [∀ a, MeasurableSpace (Zang a)] [∀ a, BorelSpace (Zang a)]
    {basis : Module.Basis (Fin n) ℝ X}
    {ξ : ∀ a, X × Zang a → StrongDual ℝ X} {anchor : ∀ a, X × Zang a}
    (field : ∀ a, NativeAngularField N₁ basis (fderiv ℝ N₁.row) (ξ a) (anchor a))
    (shift : ∀ a, X → Zang a) (read : ∀ a, P →L[ℝ] Zang a)
    (window : Set X) (op : IsOpen window) (reg : ∀ a, ContDiffOn ℝ ∞ (shift a) window)
    (ρ c : ℝ) (hρ0 : 0 ≤ ρ)
    (inside : ∀ a, ∀ x ∈ window, ∀ θ : Kθ, (x, shift a x + ρ • read a θ.val) ∈ (field a).guard)
    (gate : X → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ window)
    (oneGate : ∀ z ∈ R.domain, gate z = 1)
    (ground : ∀ z ∈ R.domain, N₁.groundVector z = R.groundVector z)
    (G : SpatialGaussianFamily A I)
    (hMenu : G.menu = fun a ↦ (field a).physicalNativeMenu (shift a) window op (reg a) Kθ
      (read a) ρ (inside a) gate sg gs)
    (hSize : ∀ a, (G.menu a).size = 1)
    (unit : ∀ a, G.Coefficients a unitIntensity)
    (hthick : ∀ a, closure R.domain ⊆ interior (unit a).compactCenters)
    (hcompWin : ∀ a, (unit a).compactCenters ⊆ window)
    (hDamp : ∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
      c * ‖y‖ ^ 2 ≤ ((field a).physicalShape (shift a) x (t • read a θ.val)).2.1 y y)
    (d : Pos) (a : I) (θ : Kθ) (z : X) (hzDom : z ∈ R.domain) :
    let m := singleHistoryMark ((G.menu a).mark θ ((d : ℝ), z)) (hSize a)
    let pt := (z, shift a z + ρ • read a θ.val)
    (∀ y : X, c * ‖y‖ ^ 2 ≤ m.damping y y) ∧
    m.realCoeff 0 = R.groundVector z m.frequency ((field a).right pt 0) ∧
    m.imagCoeff 0 = R.groundVector z m.frequency ((field a).right pt 1) := by
  intro m pt
  have hzComp : z ∈ (unit a).compactCenters := interior_subset (hthick a (subset_closure hzDom))
  have hzWin : z ∈ window := hcompWin a hzComp
  have hmeq : m = ((field a).physicalNativeMenu (shift a) window op (reg a) Kθ
      (read a) ρ (inside a) gate sg gs).mark θ ((d : ℝ), z) :=
    singleHistoryMark_eq_of_menu_eq (congrFun hMenu a) (hSize a) rfl θ ((d : ℝ), z)
  have hentry := (field a).physical_native_entry (shift a) window op (reg a) Kθ (read a) ρ
    (inside a) gate sg gs z hzWin (oneGate z hzDom) θ (d : ℝ)
  rw [hmeq]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [hentry.2.2.2.1]
    exact hDamp a z hzComp θ ρ ⟨hρ0, le_rfl⟩ y
  · rw [← ground z hzDom]
    exact hentry.2.2.2.2.2.1
  · rw [← ground z hzDom]
    exact hentry.2.2.2.2.2.2.1

/-- Internal parameter-stripped extraction of `PhysicalSourceRowGeometry` for
`site.reference` on `O = ball center (8 * u)` directly from `PhysicalCorrectionOrderAt`
and `PurchasedNormalRowBounds` on `Z = R.domain`. -/
private theorem reference_row_geometry_on_room [Fintype idx] [DecidableEq idx]
    [BoundarylessManifold IM M]
    {k stage : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
    (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (p : PhysicalIterationState (n := n) (M := M))
    (par : PhysicalFeedbackParameters n stage)
    (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ)
    (Q order : ℕ) (le : order ≤ Q)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p)
    (site : MixedPhysicalSite Key idx n M)
    (hsite : site = physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit
      stage par.β par.beta_pos.le par.fine_width p phase tune)
    (i : idx) (R : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (center : X) (u d : Pos)
    (rowFee inverseFee : ℝ)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (collarDom : closedBall center (16 * (u : ℝ)) ⊆ R.domain)
    (seen : R.domain ⊆ site.obs i)
    (geometry : PurchasedNormalRowBounds R met order R.domain (128 * (u : ℝ)) rowFee inverseFee)
    (hfit : (registeredPrimaryWidth d : ℝ) ≤
      2 * (33 * p.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)))
    (hwithin : (registeredPrimaryWidth d : ℝ) ≤ p.width * p.amplitude ^ (blocks stage).ε) :
    let O := ball center (8 * (u : ℝ))
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead R.stress j‖
    O ⊆ R.domain ∧ O ⊆ site.obs i ∧
    PurchasedNormalRowBounds R met order R.domain
      (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) rowFee inverseFee ∧
    PhysicalSourceRowGeometry R.stress site.σ F R.frame str O O (registeredPrimaryWidth d)
      1 order ((site.scale : ℝ) ^ 2 * α ^ 2) ((site.scale : ℝ) * max L 1)
      (fee * rowFee) (1 + inverseFee) 2 1 := by
  subst hsite
  intro O F str fee
  have h128 : (128 : ℝ) * (u : ℝ) =
      33 * p.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) := by
    rw [roomWidth]
    change 128 * (33 * p.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128) = _
    ring
  have hOZ : O ⊆ R.domain :=
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith only [u.property]))).trans collarDom
  have hOobs : O ⊆ (physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit
      stage par.β par.beta_pos.le par.fine_width p phase tune).obs i :=
    hOZ.trans seen
  have hGeomTau : PurchasedNormalRowBounds R met order R.domain
      (33 * p.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) rowFee inverseFee := by
    rwa [← h128]
  have hfit' : (registeredPrimaryWidth d : ℝ) ≤ 2 * (128 * (u : ℝ)) := by
    rwa [h128]
  have hGeoG := reached_owner_geometry_at (S := S) (k := k) atlas win centers scale hs blocks g F₀
    sm μ L α ρ mp unit floor stage p par phase tune Q source order le i R met R.domain O
    isOpen_ball hOZ Subset.rfl hOobs (128 * (u : ℝ)) rowFee inverseFee geometry
    (registeredPrimaryWidth d) hfit' hwithin
  have hGeoF := reference_hermite_geometry
    (physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune)
    i R met R.domain O isOpen_ball hOZ Subset.rfl geometry (registeredPrimaryWidth d) hfit' hGeoG
  exact ⟨hOZ, hOobs, hGeomTau, hGeoF⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transparent public single-room specification packaging the joint normal-plan
and placed-column conclusion (matching `PhysicalMeasuredStencils.measured_stencils`
lines 99–125 directly) on one constructed `SpatialGaussianFamily`. -/
def RoomJointAndPlacedSpec
    [Fintype idx] [DecidableEq idx]
    {k stage depth N₀ ℓ s : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Zang : ℕ → Type} [∀ j, NormedAddCommGroup (Zang j)] [∀ j, NormedSpace ℝ (Zang j)]
    [∀ j, FiniteDimensional ℝ (Zang j)] [∀ j, MeasurableSpace (Zang j)] [∀ j, BorelSpace (Zang j)]
    (μ : ∀ j, Measure (Zang j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j, Set (Zang j)) (arity : Fin s → ℕ)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (l : Fin depth)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (J q_mom degree order count cap L_slots : ℕ)
    (mass c spatial R₀ initial floor_w angular cutCost total atom : ℝ) (hc : 0 < c)
    (L α rowFee inverseFee cutFee freq right : ℝ)
    (needOwner moments : ℕ) (feeOwner solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ)
    (gradeOwner : ℕ → ℕ) (T : Tensor)
    (site : MixedPhysicalSite Key idx n M) (i : idx) (u : Pos)
    (R : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (A : (z : R.domain) → PhysicalMeanCover R z.1 z.2 (Set.univ.pi fun a : Fin s ↦ K (arity a)))
    {Wroom : Fin s → Type} [∀ a, NormedAddCommGroup (Wroom a)] [∀ a, NormedSpace ℝ (Wroom a)]
    [∀ a, FiniteDimensional ℝ (Wroom a)] [∀ a, MeasurableSpace (Wroom a)] [∀ a, BorelSpace (Wroom a)]
    {N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ}
    {basis : Module.Basis (Fin n) ℝ X}
    {ξ : ∀ a, X × Wroom a → StrongDual ℝ X} {anchor : ∀ a, X × Wroom a}
    (field : ∀ a, NativeAngularField N₁ basis (fderiv ℝ N₁.row) (ξ a) (anchor a))
    (shift : ∀ a, X → Wroom a) (read : ∀ a, (∀ j : Fin s, Zang (arity j)) →L[ℝ] Wroom a)
    (window : Set X) (ρ_ang : ℝ) (mask : M → ℝ) (center : X) (cut : X → ℝ)
    (G : SpatialGaussianFamily A (Fin s))
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (hSize : ∀ a, (G.menu a).size = 1) : Prop :=
  let h := site.amplitude
  let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let w : Pos := ⟨bandWidth par depth h l.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let d : Pos := ⟨bandWidth par depth h l.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨(d : ℝ) * h ^ par.β,
    mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  let body := Set.univ.pi fun a : Fin s ↦ K (arity a)
  let m_ord := max (J + q_mom + n + 1) (N₀ + 3)
  let baseC := historyPurchaseBase stress R₀ initial floor_w
  let feeP := historyPurchaseFee stress degree m_ord count c spatial R₀ mass initial floor_w hc
  let sampling := J + q_mom + n + 1
  let error := bandContinuumFee stress c spatial R₀ mass baseC hc feeP degree J q_mom count cutCost +
    (count : ℝ) * (mass * total)
  let normalBill := jointNormalCost stress atlas win k N₀ J q_mom degree count c spatial R₀ mass
    initial floor_w hc rowFee inverseFee cutFee
  let colBill := prepaidColumnBill (k := k) par J needOwner moments stress
    L α rowFee inverseFee freq right c hc feeOwner solution initialOwner
  let maxC := max 0 (solution 0 * initialOwner)
  ∀ (unit : ∀ a, G.Coefficients a unitIntensity)
    (geo : ∀ a, G.SelectedLabelGeometry a),
    (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' R.domain) →
    (∀ a, (unit a).density = fun _ ↦ (productDensity μ K arity a : ℝ)) →
    (∀ a, closure R.domain ⊆ interior (unit a).compactCenters) →
    (∀ a, ForcingJet (m_ord + degree) w R.domain R.domain (geo a).offset R₀) →
    (∀ a, ForcingJet (m_ord + degree) w R.domain R.domain (geo a).response R₀) →
    (∀ a, ‖read a‖ ≤ 1) →
    (∀ a, (unit a).compactCenters ⊆ window) →
    let shape := fun a ↦ (field a).physicalShape (shift a)
    (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : body, ∀ d₁ : ℝ,
      (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
        fun t ↦ nativeSheetEntry (G.menu a).size t.2.1 (shape a t.2.2 (ρ_ang • read a t.1))) →
    (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : body, ∀ t ∈ Icc 0 ρ_ang, ∀ j ≤ sampling,
      ‖iteratedFDeriv ℝ j (shape a x) (t • read a θ.val)‖ ≤ angular) →
    (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : body, ∀ t ∈ Icc 0 ρ_ang, ∀ y : X,
      c * ‖y‖ ^ 2 ≤ (shape a x (t • read a θ.val)).2.1 y y) →
    (∀ a, WeightedJetBound (m_ord + degree) w
      {t : (∀ j : Fin s, Zang (arity j)) × (ℝ × X) | t.1 ∈ body ∧ t.2.2 ∈ R.domain}
      (flightRawShape (⟨0, (hSize a).symm ▸ Nat.zero_lt_one⟩ : Fin (G.menu a).size)
        (unit a).raw) spatial) →
    let χ := flightWindow center u
    let compactχ := flight_window_compact center u
    let sites := physicalLatticeSites (tsupport χ) compactχ step
    let O := ball center (8 * (u : ℝ))
    let d₀ := registeredPrimaryWidth d
    let vals := registeredFineValues feeOwner h par.η (7 * (blockExponent stage / 5120)) initialOwner
    ∀ (node : Fin s → ↥sites → Fin L_slots → body)
      (rule : Fin s → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments (polynomialMomentExponent (σ := Axes (∀ j : Fin s, Zang (arity j))) q_mom)
          (coords body)) L_slots)
      (trace : Fin s → ↥sites → Fin L_slots →
        (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
        (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
      (∀ a j, (rule a j).node = node a j) →
      (∀ a : Fin s, ∀ j : ↥sites, ∀ t_sl : Fin L_slots,
        let z := physicalLatticeSite (step : ℝ) j.val
        let θ := node a j t_sl
        let mk := singleHistoryMark ((G.menu a).mark θ ((d : ℝ), z)) (hSize a)
        let pt := (z, shift a z + ρ_ang • read a θ.val)
        let β := (field a).right pt
        z ∈ tsupport χ → cut z ≠ 0 → χ z ≠ 0 →
        ‖broadEntries 0 mk‖ ≤ freq ∧ ‖β‖ ≤ right ∧
        ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
          trace a j t_sl β A₁ D₁ a₁ b₁ ∧ D₁ 0 = 0 ∧
          (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
            (physicalSchwartzChirp 2 0 mk.chirp y * (Real.exp (-mk.damping y y) : ℂ))) ∧
          ∀ idx_p : Fin (ℓ + 1), ∀ jj ≤ gradeOwner idx_p.val,
            RegisteredProfileCosts (gradeOwner idx_p.val) jj
              (A₁ idx_p.val) (D₁ idx_p.val) (a₁ idx_p.val) (b₁ idx_p.val)
              (solution idx_p * h ^ (-par.η) * ((d₀ : ℝ) ^ 3 * vals idx_p.val))) →
      let family := fun a ↦ PhysicalStencil.fromPolynomialRule q_mom (coords body) step χ compactχ (rule a)
      let room := G.activeRoom pol T baseC degree step d cut family
      let retained := fun (a : Fin s) (j : ↥sites) (t_sl : Fin L_slots) ↦
        let z := physicalLatticeSite (step : ℝ) j.val
        let mk := singleHistoryMark ((G.menu a).mark (node a j t_sl) ((d : ℝ), z)) (hSize a)
        PlacedReturn (site := site) (i := i) R ℓ (h ^ par.β) O z d mk (trace a j t_sl)
      (∀ a j, (rule a j).node = node a j) ∧
      (∀ a j,
        let φ := polynomialMoments
          (polynomialMomentExponent (σ := Axes (∀ j : Fin s, Zang (arity j))) q_mom)
          (coords body);
        (∑ t_sl, G.law₀.real univ * (rule a j).weight t_sl) = G.law₀.real univ ∧
        (∑ t_sl, (G.law₀.real univ * (rule a j).weight t_sl) • φ ((rule a j).node t_sl)) =
          ∫ θ, φ θ ∂G.law₀) ∧
      (∀ pt : room.Point, cut (physicalLatticeSite (step : ℝ) (room.code pt).2.2) ≠ 0) ∧
      (∃ plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
        plan.owner = i ∧ plan.mask = mask ∧ plan.region = (site.chart i).symm '' R.support ∧
        (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * plan.price ≤ |normalBill| * h ^ (-par.η) ∧
        (Injective room.code ∧ ∀ pt : room.Point,
          (room.code pt).1 < count ∧ (room.code pt).2.1 < cap) ∧
        (∀ pt : room.Point,
          let z := physicalLatticeSite (step : ℝ) (room.code pt).2.2
          room.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
          IsClosed (room.body pt) ∧ room.body pt ⊆ plan.region ∧
          tsupport (room.positions.realPosition pt) ⊆ room.body pt ∧
          tsupport (room.positions.imagPosition pt) ⊆ room.body pt ∧
          ∀ x ∈ room.body pt, ‖site.chart plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
        ForcingJet J d plan.chart.domain plan.chart.support
          (plan.nominal - room.reading (site.chart plan.owner))
          (error * h ^ (3 * blockExponent stage / 8192))) ∧
      (∀ pt : room.Point, ∃ u_f v_f : M → Y,
        ContMDiff IM IY ∞ u_f ∧ ContMDiff IM IY ∞ v_f ∧
        tsupport u_f ⊆ room.body pt ∧ tsupport v_f ⊆ room.body pt ∧
        (∃ (a : Fin s) (j : ↥sites) (t_sl : Fin L_slots),
          let z := physicalLatticeSite (step : ℝ) j.val
          room.code pt = ((Fintype.equivFin (Fin s) a).val, t_sl.val, j.val) ∧
          (rule a j).node t_sl = node a j t_sl ∧
          room.mass pt = G.siteMass pol T baseC degree a step d (fun x ↦ cut x * χ x) z
            (node a j t_sl) ((rule a j).weight t_sl) ∧
          retained a j t_sl u_f v_f) ∧
        ∀ (U V : QuarticWeight n M) (kk : Fin U.count) (ll : Fin V.count),
          U.realField kk = room.positions.realPosition pt →
          U.imagField kk = room.positions.imagPosition pt →
          V.realField ll = u_f → V.imagField ll = v_f →
          SolvedColumn.{_, _, _, 0} (W := U) (T := V) S par J order 2 maxC L α colBill
            site d i kk ll (room.body pt))

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 2 (Single-room closure from `PreparedLayout` + `PhysicalCorrectionOrderAt` +
`PhysicalPlacedHermite.registered_room_placements`):
Discharges `FixedJointHaarEstimate`, `SpatialGaussianFamily`, `EnergyAgreement`,
`NormalPlan`, `PhysicalSourceRowGeometry`, damping & ground equations on every active
mark, `PlacedReturn`, and `SolvedColumn.{_, _, _, 0}` simultaneously for one room,
producing the exact per-room record consumed by `PhysicalMeasuredStencils.measured_stencils`. -/
theorem joint_room_and_placed_columns_of_prepared_layout
    [Fintype idx] [DecidableEq idx] [BoundarylessManifold IM M]
    {k stage depth N₀ ℓ : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Zang : ℕ → Type} [∀ j, NormedAddCommGroup (Zang j)] [∀ j, NormedSpace ℝ (Zang j)]
    [∀ j, FiniteDimensional ℝ (Zang j)] [∀ j, MeasurableSpace (Zang j)] [∀ j, BorelSpace (Zang j)]
    (μ : ∀ j, Measure (Zang j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j, Set (Zang j)) (hKcompact : ∀ j, IsCompact (K j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
    (μ_s L α ρ_g : ℝ) (mp : 0 < μ_s) (unitμ : μ_s ≤ 1) (floorα : 0 < α)
    (p : PhysicalIterationState (n := n) (M := M))
    (par : PhysicalFeedbackParameters n stage)
    (enough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η) (positive : 0 < depth)
    (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ)
    (Q order : ℕ) (leQ : order ≤ Q)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_s L α ρ_g stage Q p)
    (site : MixedPhysicalSite Key idx n M)
    (hsite : site = physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_s mp unitμ
      stage par.β par.beta_pos.le par.fine_width p phase tune)
    (l : Fin depth) (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (J q_mom degree grade count arityCap cap L_slots : ℕ)
    (sufficient : max (J + q_mom + n + 1) (N₀ + 3) + degree ≤ grade)
    (long : q_mom ≤ degree + 1) (high : N₀ + 3 ≤ order) (slots : L_slots ≤ cap)
    (mass c spatial R₀ initial floor_w angular Rad cutCost total atom : ℝ)
    (hc : 0 < c) (rowFee inverseFee cutFee targetFee : ℝ) (ni : 0 ≤ inverseFee)
    (ft : targetFee ≤ initial)
    (hPrep : PreparedLayout.{v, 0} (M := M) μ K par depth count arityCap q_mom mass
      c hc J N₀ degree stress initial floor_w R₀ angular spatial Rad cutCost total atom)
    (needOwner moments : ℕ) (freq right : ℝ)
    (feeOwner solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ)
    (nf : ∀ a, 0 ≤ feeOwner a) (ns : ∀ a, 0 ≤ solution a) (startOwner : 0 ≤ initialOwner)
    (gradeOwner : ℕ → ℕ) (hiOwner : ∀ a, 8 * (J + 1) + 1 ≤ gradeOwner a)
    (lowOwner : ∀ a, gradeOwner a ≤ needOwner)
    (many : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ))
    (s : ℕ) (hs_cnt : s ≤ count) (arity : Fin s → ℕ) (harity : ∀ a, arity a ≤ arityCap)
    (T : Tensor) (i : idx) (u : Pos)
    (roomWidth : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (hsmall : site.amplitude ≤ 1)
    (dw : bandWidth par depth site.amplitude l.succ.val ≤ bandWidth par depth site.amplitude l.val)
    (wv : bandWidth par depth site.amplitude l.val ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    (hv1 : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ 1)
    (width : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (u : ℝ))
    (narrow : bandWidth par depth site.amplitude l.succ.val * (2 / site.amplitude ^ par.β) ≤ (u : ℝ))
    (tube : bandWidth par depth site.amplitude l.succ.val / site.amplitude ^ par.β ≤ (u : ℝ))
    (ratioLe : bandWidth par depth site.amplitude l.succ.val / bandWidth par depth site.amplitude l.val ≤
      historyPurchaseRatio stress degree (max (J + q_mom + n + 1) (N₀ + 3))
        count c spatial R₀ mass initial floor_w hc)
    (paid : Priced site T grade ⟨bandWidth par depth site.amplitude l.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ targetFee)
    (hfit : (registeredPrimaryWidth ⟨bandWidth par depth site.amplitude l.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : ℝ) ≤
      2 * (33 * p.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)))
    (hwithin : (registeredPrimaryWidth ⟨bandWidth par depth site.amplitude l.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : ℝ) ≤
      p.width * p.amplitude ^ (blocks stage).ε)
    (R : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (A : (z : R.domain) → PhysicalMeanCover R z.1 z.2 (Set.univ.pi fun a : Fin s ↦ K (arity a)))
    (labels : ∀ z : R.domain, Fin s ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count))
    (law : ∀ z : R.domain, ∀ a : Fin s,
      ((A z).menu (labels z a).1).law (labels z a).2 =
        (compactMaterialHaar (Set.univ.pi fun a : Fin s ↦ K (arity a))
          (Measure.pi fun a : Fin s ↦ μ (arity a))).withDensity
            (fun _ ↦ (productDensity μ K arity a : ℝ≥0∞)))
    {Wroom : Fin s → Type} [∀ a, NormedAddCommGroup (Wroom a)] [∀ a, NormedSpace ℝ (Wroom a)]
    [∀ a, FiniteDimensional ℝ (Wroom a)] [∀ a, MeasurableSpace (Wroom a)] [∀ a, BorelSpace (Wroom a)]
    {N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ}
    {basis : Module.Basis (Fin n) ℝ X}
    {ξ : ∀ a, X × Wroom a → StrongDual ℝ X} {anchor : ∀ a, X × Wroom a}
    (field : ∀ a, NativeAngularField N₁ basis (fderiv ℝ N₁.row) (ξ a) (anchor a))
    (shift : ∀ a, X → Wroom a) (read : ∀ a, (∀ j : Fin s, Zang (arity j)) →L[ℝ] Wroom a)
    (window : Set X) (op : IsOpen window) (reg : ∀ a, ContDiffOn ℝ ∞ (shift a) window)
    (ρ_ang : ℝ) (hρ0 : 0 ≤ ρ_ang) (hρRad : ρ_ang ≤ Rad * site.amplitude ^ par.β)
    (inside : ∀ a, ∀ x ∈ window, ∀ θ : (Set.univ.pi fun a : Fin s ↦ K (arity a)),
      (x, shift a x + ρ_ang • read a θ.val) ∈ (field a).guard)
    (gate : X → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ window)
    (oneGate : ∀ z ∈ R.domain, gate z = 1)
    (ground : ∀ z ∈ R.domain, N₁.groundVector z = R.groundVector z)
    (column : ∀ z : R.domain, ∀ a, ∀ θ : (Set.univ.pi fun a : Fin s ↦ K (arity a)),
      let pt := (z.1, shift a z.1 + ρ_ang • read a θ.val)
      let β := (field a).right pt
      ((A z).menu (labels z a).1).mark (labels z a).2 θ =
        R.complexColumnMark z.1 (ξ a pt) (β 0) (β 1)
          (nativeGaussianMass (markHessianForm ((field a).hessian pt)
            (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)))
    (hstress : R.stress = stress) (seen : R.domain ⊆ site.obs i)
    (sourceInt : R.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (met : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ R.domain, R.metric z = met)
    (geometry : PurchasedNormalRowBounds R met order R.domain (128 * (u : ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (regMask : ContMDiff IM 𝓘(ℝ, ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' closedBall center (4 * (u : ℝ)))
    (outer : R.support = closedBall center (8 * (u : ℝ)))
    (collarDom : closedBall center (16 * (u : ℝ)) ⊆ R.domain)
    (subDom : R.domain ⊆ ball center (32 * (u : ℝ)))
    (collarSrc : closedBall center (64 * (u : ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smoothCut : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (N₀ + 3) u univ cut cutFee)
    (compactDomain : IsCompact (closure R.domain)) (insideTarget : closure R.domain ⊆ (site.chart i).target)
    (plateau : ∀ (z : R.domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guardA : ∀ (z : R.domain) b, ((A z).guard b) ^ 2 ≤ 1)
    (weightA : ∀ (z : R.domain) b j, ((A z).menu b).positiveWeight j ∈ Icc floor_w (count : ℝ))
    (cutPrice : WeightedJetBound (J + 1) u univ cut cutCost)
    (rangeCut : ∀ x, cut x ∈ Icc (0 : ℝ) 1) :
    let body := Set.univ.pi fun a : Fin s ↦ K (arity a)
    let laws := Measure.pi fun a : Fin s ↦ μ (arity a)
    ∃ (G : SpatialGaussianFamily A (Fin s))
      (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
      (hSize : ∀ a, (G.menu a).size = 1),
      G.menu = (fun a ↦ (field a).physicalNativeMenu (shift a) window op (reg a) body
        (read a) ρ_ang (inside a) gate sg gs) ∧
      G.law₀ = compactMaterialHaar body laws ∧
      RoomJointAndPlacedSpec (N₀ := N₀) μ K arity atlas win par l stress
        J q_mom degree order count cap L_slots mass c spatial R₀ initial floor_w angular
        cutCost total atom hc L α rowFee inverseFee cutFee freq right needOwner moments
        feeOwner solution initialOwner gradeOwner T site i u R A field shift read window
        ρ_ang mask center cut G pol hSize := by
  intro body laws
  rcases u with ⟨u_val, u_pos⟩
  dsimp only at roomWidth
  subst roomWidth
  let u : Pos := ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128, u_pos⟩
  have roomWidth : (u : ℝ) =
      33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 := rfl
  let h := site.amplitude
  let d : Pos := ⟨bandWidth par depth h l.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨(d : ℝ) * h ^ par.β,
    mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  let m_ord := max (J + q_mom + n + 1) (N₀ + 3)
  let baseC := historyPurchaseBase stress R₀ initial floor_w
  let feeP := historyPurchaseFee stress degree m_ord count c spatial R₀ mass initial floor_w hc
  let sampling := J + q_mom + n + 1
  let colBill := prepaidColumnBill (k := k) par J needOwner moments stress
    L α rowFee inverseFee freq right c hc feeOwner solution initialOwner
  let maxC := max 0 (solution 0 * initialOwner)
  obtain ⟨hLawMass, hLawAtom, hDensProps, price, hPriceMem, hDraw⟩ :=
    hPrep s hs_cnt arity harity
  have hBodyCompact : IsCompact body := isCompact_univ_pi fun a ↦ hKcompact (arity a)
  have hRadMem : h ^ par.β ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos site.positive _, Real.rpow_le_one site.positive.le hsmall par.beta_pos.le⟩
  obtain ⟨G, pol, hMenu, _, hLaw, _, hProps⟩ :=
    physical_native_family labels laws inferInstance hBodyCompact (productDensity μ K arity) law
      field shift read window op reg ρ_ang inside gate sg gs oneGate ground column center u
      subDom collarSrc d (h ^ par.β) hRadMem tube order
  have hSize : ∀ a, (G.menu a).size = 1 := fun a ↦ by rw [hMenu]; rfl
  have hCut : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n := fun a ↦ by rw [hMenu]; rfl
  have hGrade : ∀ a, (G.menu a).grade = fun _ ↦ 0 := fun a ↦ by rw [hMenu]; rfl
  have hMulti : ∀ a, (G.menu a).multi = fun _ _ ↦ 0 := fun a ↦ by rw [hMenu]; rfl
  have hCard : Fintype.card (Fin s) ≤ count := by simpa only [Fintype.card_fin] using hs_cnt
  refine ⟨G, pol, hSize, hMenu, hLaw, ?_⟩
  intro unit geo hbuf hdens hthick hgeoOff hgeoResp hread hcompWin shape hgerm hAng hDamp hSpat
    χ compactχ sites O d₀ vals node rule trace hSame hProfiles family room retained
  let hB := max 1 ‖(euclidean (∀ j : Fin s, Zang (arity j))).symm.toContinuousLinearMap‖
  let densityBill := selectedDensityPrice sampling baseC R₀ mass (fun j : Fin (degree + 1) ↦ feeP j.val)
  let bound := max (max 1 densityBill) (max spatial (angular * hB ^ sampling))
  have hCoord : ∀ a, (G.menu a).coordinate = (groundParameterMenu n c bound hc).coordinate :=
    fun a ↦ by rw [hMenu]; rfl
  have hSameAtlas : site.atlas = atlas := by rw [hsite]; rfl
  have hSameWindow : site.window = win.window := by rw [hsite]; rfl
  have hJoint := realize_joint_room R A G pol par enough positive hsmall l stress hstress atlas win
    hSameAtlas hSameWindow T J q_mom degree grade order count cap L_slots u sufficient long high
    hCard slots seen sourceInt met fixed rowFee inverseFee cutFee targetFee ni c spatial R₀ mass
    initial floor_w hc (hLaw.symm ▸ hLawMass) ft geometry mask regMask center subordinate outer
    collarDom cut agree smoothCut jet laws hLaw angular Rad cutCost total atom price hPriceMem.2
    hDraw roomWidth compactDomain insideTarget plateau guardA weightA cutPrice rangeCut
    (hLaw.symm ▸ hLawAtom) dw wv hv1 width narrow ratioLe paid (fun a ↦ (hProps a).1.ge)
    ρ_ang hρ0 hρRad (fun a ↦ (⟨0, (hSize a).symm ▸ Nat.zero_lt_one⟩ : Fin (G.menu a).size))
    hSize hCut hCoord hGrade hMulti (fun a ↦ (hProps a).2.2.1)
    unit (fun a ↦ (productDensity μ K arity a : ℝ)) geo hbuf hdens
    (fun a ↦ (hDensProps a).1) (fun a ↦ (hDensProps a).2.1) hthick
    (fun a ↦ (hProps a).2.2.2.2.2.1) hgeoOff hgeoResp Wroom read N₁ basis ξ anchor field shift window
    hread op hcompWin reg inside hgerm hAng hDamp hSpat node
  obtain ⟨hIntChi, _, _, hAtRule⟩ := hJoint
  obtain ⟨hSameOut, hMomentsOut, hCutLive, hPlanOut⟩ := hAtRule rule hSame
  obtain ⟨hOZ, hOobs, hGeomTau, hGeoF⟩ :=
    reference_row_geometry_on_room atlas win centers scale hs blocks g F₀ sm μ_s L α ρ_g
      mp unitμ floorα p par phase tune Q order leQ source site hsite i R met center u d
      rowFee inverseFee roomWidth collarDom seen geometry hfit hwithin
  have hActive : ∀ a : Fin s, tsupport χ ⊆ (G.plan a).tube.centerWindow := by
    intro a z hz
    have hzBall : z ∈ closedBall center (16 * (u : ℝ)) :=
      Eq.mp (congrArg (z ∈ ·) (flight_window_support center u)) hz
    have hzCtr : z ∈ G.centers a :=
      Eq.mpr (congrArg (z ∈ ·) (hProps a).2.2.2.1) (subset_closure (collarDom hzBall))
    exact (G.plan a).tube.centers hzCtr
  have hCols := G.registered_room_placements pol T baseC degree step d cut q_mom L_slots
    (coords body) χ compactχ rule node hSame (fun a ↦ (hProps a).1.ge) hActive hSize hGrade hMulti
    hCut par J order 2 maxC L α colBill le_rfl (fun a ↦ (hProps a).2.2.1)
    needOwner moments stress rowFee inverseFee freq right c hc feeOwner solution initialOwner
    nf ns startOwner gradeOwner hiOwner lowOwner many R met hstress R.domain Subset.rfl fixed
    center hsmall trace (le_max_right _ _) le_rfl hIntChi narrow hOZ hOobs hGeomTau hGeoF
    (fun a j t_sl hzChi hcutLive hchiLive ↦ by
      have hzDom : physicalLatticeSite (step : ℝ) j.val ∈ R.domain :=
        collarDom (Eq.mp (congrArg (physicalLatticeSite (step : ℝ) j.val ∈ ·)
          (flight_window_support center u)) hzChi)
      obtain ⟨hMarkDamp, hMarkRe, hMarkIm⟩ :=
        native_mark_damping_and_ground field shift read window op reg ρ_ang c hρ0 inside
          gate sg gs oneGate ground G hMenu hSize unit hthick hcompWin hDamp d a (node a j t_sl)
          (physicalLatticeSite (step : ℝ) j.val) hzDom
      obtain ⟨hFreq, hBeta, A₁, D₁, a₁, b₁, hTr, hD0, hA0, hRegProf⟩ :=
        hProfiles a j t_sl hzChi hcutLive hchiLive
      exact ⟨hMarkDamp, hFreq, (field a).right
        (physicalLatticeSite (step : ℝ) j.val,
          shift a (physicalLatticeSite (step : ℝ) j.val) + ρ_ang • read a (node a j t_sl).val),
        hBeta, hMarkRe, hMarkIm, A₁, D₁, a₁, b₁, hTr, hD0, hA0, hRegProf⟩)
  exact ⟨hSameOut, hMomentsOut, hCutLive, hPlanOut, hCols⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transparent public predicate packaging the remaining atomic per-band room cover
(finite cover `Room`, normal charts `R i`, product covers `A i`, `NativeAngularField`s,
`unit`/`geo`, `PositiveMomentRule`s, and per-slot Hermite `RegisteredProfileCosts`)
at band `t` and tensor `T`, with ZERO `FixedJointHaarEstimate`, ZERO `SpatialGaussianFamily`,
ZERO `NormalPlan`, ZERO `PhysicalSourceRowGeometry`, ZERO `SolvedColumn`, ZERO `LocalNormals`,
and ZERO `SolvedGrid` obligations remaining for the caller. -/
def PreparedBandRoomsAt
    [Fintype idx] [DecidableEq idx]
    {k stage depth N₀ ℓ : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Zang : ℕ → Type} [∀ j, NormedAddCommGroup (Zang j)] [∀ j, NormedSpace ℝ (Zang j)]
    [∀ j, FiniteDimensional ℝ (Zang j)] [∀ j, MeasurableSpace (Zang j)] [∀ j, BorelSpace (Zang j)]
    (μ : ∀ j, Measure (Zang j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j, Set (Zang j))
    (par : PhysicalFeedbackParameters n stage)
    (t : Fin depth) (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (J q_mom degree order count arityCap cap overlap : ℕ)
    (c spatial R₀ floor_w angular Rad cutCost rowFee inverseFee cutFee : ℝ)
    (freq right : ℝ) (feeOwner solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ)
    (gradeOwner : ℕ → ℕ)
    (site : MixedPhysicalSite Key idx n M) : Prop :=
  let h := site.amplitude
  let w : Pos := ⟨bandWidth par depth h t.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let d : Pos := ⟨bandWidth par depth h t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨(d : ℝ) * h ^ par.β,
    mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  let u : Pos := ⟨33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
    by have hp := site.positive; positivity⟩
  let m_ord := max (J + q_mom + n + 1) (N₀ + 3)
  let sampling := J + q_mom + n + 1
  let d₀ := registeredPrimaryWidth d
  let vals := registeredFineValues feeOwner h par.η (7 * (blockExponent stage / 5120)) initialOwner
  ∃ (Room : Type) (_ : Fintype Room)
    (owner : Room → idx) (center : Room → X)
    (mask : Room → M → ℝ) (cut : Room → X → ℝ)
    (sheets slots : Room → ℕ) (arity : ∀ i, Fin (sheets i) → ℕ)
    (R : ∀ i, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (met : ∀ i, S ≃L[ℝ] StrongDual ℝ S),
    (∀ i, ball (center i) (32 * (u : ℝ)) ⊆ (site.chart (owner i)).target) ∧
    (∀ x, ∑ i, mask i x = 1) ∧
    (∀ x, (Finset.univ.filter (fun i ↦ x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) ∧
    (∀ i z, cut i z ≠ 0 → z ∈ closedBall (center i) (4 * (u : ℝ))) ∧
    ∀ i : Room,
      let body := Set.univ.pi fun a : Fin (sheets i) ↦ K (arity i a)
      let laws := Measure.pi fun a : Fin (sheets i) ↦ μ (arity i a)
      let χ := flightWindow (center i) u
      let compactχ := flight_window_compact (center i) u
      let sites := physicalLatticeSites (tsupport χ) compactχ step
      sheets i ≤ count ∧ slots i ≤ cap ∧ (∀ a, arity i a ≤ arityCap) ∧
      ∃ (A : (z : (R i).domain) → PhysicalMeanCover (R i) z.1 z.2 body)
        (labels : ∀ z : (R i).domain, Fin (sheets i) ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count))
        (Wroom : Fin (sheets i) → Type) (_ : ∀ a, NormedAddCommGroup (Wroom a))
        (_ : ∀ a, NormedSpace ℝ (Wroom a)) (_ : ∀ a, FiniteDimensional ℝ (Wroom a))
        (_ : ∀ a, MeasurableSpace (Wroom a)) (_ : ∀ a, BorelSpace (Wroom a))
        (N₁ : NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
        (basis : Module.Basis (Fin n) ℝ X)
        (ξ : ∀ a, X × Wroom a → StrongDual ℝ X) (anchor : ∀ a, X × Wroom a)
        (field : ∀ a, NativeAngularField N₁ basis (fderiv ℝ N₁.row) (ξ a) (anchor a))
        (shift : ∀ a, X → Wroom a)
        (read : ∀ a, (∀ j : Fin (sheets i), Zang (arity i j)) →L[ℝ] Wroom a)
        (window : Set X) (op : IsOpen window) (reg : ∀ a, ContDiffOn ℝ ∞ (shift a) window)
        (ρ_ang : ℝ) (_ : 0 ≤ ρ_ang) (_ : ρ_ang ≤ Rad * h ^ par.β)
        (inside : ∀ a, ∀ x ∈ window, ∀ θ : body, (x, shift a x + ρ_ang • read a θ.val) ∈ (field a).guard)
        (gate : X → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ window),
        (∀ z : (R i).domain, ∀ a : Fin (sheets i),
          ((A z).menu (labels z a).1).law (labels z a).2 =
            (compactMaterialHaar body laws).withDensity
              (fun _ ↦ (productDensity μ K (arity i) a : ℝ≥0∞))) ∧
        (∀ z ∈ (R i).domain, gate z = 1) ∧
        (∀ z ∈ (R i).domain, N₁.groundVector z = (R i).groundVector z) ∧
        (∀ z : (R i).domain, ∀ a, ∀ θ : body,
          let pt := (z.1, shift a z.1 + ρ_ang • read a θ.val)
          let β := (field a).right pt
          ((A z).menu (labels z a).1).mark (labels z a).2 θ =
            (R i).complexColumnMark z.1 (ξ a pt) (β 0) (β 1)
              (nativeGaussianMass (markHessianForm ((field a).hessian pt)
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
        (R i).stress = stress ∧ (R i).domain ⊆ site.obs (owner i) ∧
        (R i).domain ⊆ CenteredGaussianMenu.sourceInterior site (owner i) ∧
        (∀ z ∈ (R i).domain, (R i).metric z = met i) ∧
        PurchasedNormalRowBounds (R i) (met i) order (R i).domain (128 * (u : ℝ)) rowFee inverseFee ∧
        ContMDiff IM 𝓘(ℝ, ℝ) ∞ (mask i) ∧
        tsupport (mask i) ⊆ (site.chart (owner i)).source ∩
          (site.chart (owner i)) ⁻¹' closedBall (center i) (4 * (u : ℝ)) ∧
        (R i).support = closedBall (center i) (8 * (u : ℝ)) ∧
        closedBall (center i) (16 * (u : ℝ)) ⊆ (R i).domain ∧
        (R i).domain ⊆ ball (center i) (32 * (u : ℝ)) ∧
        closedBall (center i) (64 * (u : ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site (owner i) ∧
        EqOn (cut i) (mask i ∘ ((site.chart (owner i)).symm : X → M)) (site.chart (owner i)).target ∧
        ContDiff ℝ ∞ (cut i) ∧ WeightedJetBound (N₀ + 3) u univ (cut i) cutFee ∧
        IsCompact (closure (R i).domain) ∧ closure (R i).domain ⊆ (site.chart (owner i)).target ∧
        (∀ (z : (R i).domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1) ∧
        (∀ (z : (R i).domain) b, ((A z).guard b) ^ 2 ≤ 1) ∧
        (∀ (z : (R i).domain) b j, ((A z).menu b).positiveWeight j ∈ Icc floor_w (count : ℝ)) ∧
        WeightedJetBound (J + 1) u univ (cut i) cutCost ∧
        (∀ x, cut i x ∈ Icc (0 : ℝ) 1) ∧
        ∀ (G : SpatialGaussianFamily A (Fin (sheets i)))
          (hSize : ∀ a, (G.menu a).size = 1),
          G.menu = (fun a ↦ (field a).physicalNativeMenu (shift a) window op (reg a) body
            (read a) ρ_ang (inside a) gate sg gs) →
          G.law₀ = compactMaterialHaar body laws →
          ∃ (unit : ∀ a, G.Coefficients a unitIntensity)
            (geo : ∀ a, G.SelectedLabelGeometry a)
            (node : Fin (sheets i) → ↥sites → Fin (slots i) → body)
            (rule : Fin (sheets i) → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
              (polynomialMoments
                (polynomialMomentExponent (σ := Axes (∀ j : Fin (sheets i), Zang (arity i j))) q_mom)
                (coords body)) (slots i))
            (trace : Fin (sheets i) → ↥sites → Fin (slots i) →
              (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
              (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
            (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' (R i).domain) ∧
            (∀ a, (unit a).density = fun _ ↦ (productDensity μ K (arity i) a : ℝ)) ∧
            (∀ a, closure (R i).domain ⊆ interior (unit a).compactCenters) ∧
            (∀ a, ForcingJet (m_ord + degree) w (R i).domain (R i).domain (geo a).offset R₀) ∧
            (∀ a, ForcingJet (m_ord + degree) w (R i).domain (R i).domain (geo a).response R₀) ∧
            (∀ a, ‖read a‖ ≤ 1) ∧
            (∀ a, (unit a).compactCenters ⊆ window) ∧
            let shape := fun a ↦ (field a).physicalShape (shift a)
            (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : body, ∀ d₁ : ℝ,
              (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
                fun t_pt ↦ nativeSheetEntry (G.menu a).size t_pt.2.1
                  (shape a t_pt.2.2 (ρ_ang • read a t_pt.1))) ∧
            (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : body, ∀ t_s ∈ Icc 0 ρ_ang, ∀ j ≤ sampling,
              ‖iteratedFDeriv ℝ j (shape a x) (t_s • read a θ.val)‖ ≤ angular) ∧
            (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : body, ∀ t_s ∈ Icc 0 ρ_ang, ∀ y : X,
              c * ‖y‖ ^ 2 ≤ (shape a x (t_s • read a θ.val)).2.1 y y) ∧
            (∀ a, WeightedJetBound (m_ord + degree) w
              {t_pt : (∀ j : Fin (sheets i), Zang (arity i j)) × (ℝ × X) |
                t_pt.1 ∈ body ∧ t_pt.2.2 ∈ (R i).domain}
              (flightRawShape (⟨0, (hSize a).symm ▸ Nat.zero_lt_one⟩ : Fin (G.menu a).size)
                (unit a).raw) spatial) ∧
            (∀ a j, (rule a j).node = node a j) ∧
            (∀ a : Fin (sheets i), ∀ j : ↥sites, ∀ t_sl : Fin (slots i),
              let z := physicalLatticeSite (step : ℝ) j.val
              let θ := node a j t_sl
              let mk := singleHistoryMark ((G.menu a).mark θ ((d : ℝ), z)) (hSize a)
              let pt := (z, shift a z + ρ_ang • read a θ.val)
              let β := (field a).right pt
              z ∈ tsupport χ → cut i z ≠ 0 → χ z ≠ 0 →
              ‖broadEntries 0 mk‖ ≤ freq ∧ ‖β‖ ≤ right ∧
              ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
                trace a j t_sl β A₁ D₁ a₁ b₁ ∧ D₁ 0 = 0 ∧
                (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
                  (physicalSchwartzChirp 2 0 mk.chirp y * (Real.exp (-mk.damping y y) : ℂ))) ∧
                ∀ idx_p : Fin (ℓ + 1), ∀ jj ≤ gradeOwner idx_p.val,
                  RegisteredProfileCosts (gradeOwner idx_p.val) jj
                    (A₁ idx_p.val) (D₁ idx_p.val) (a₁ idx_p.val) (b₁ idx_p.val)
                    (solution idx_p * h ^ (-par.η) * ((d₀ : ℝ) ^ 3 * vals idx_p.val)))

set_option backward.isDefEq.respectTransparency false in
/-- Transparent public predicate recording the `PhysicalMeasuredStencils.measured_stencils`
band-level injection, closed bodies, wavelength, mass bounds, and `PlacedReturn` records
retained on every assembled `PhysicalBand`. -/
def RetainedMeasuredBandAt
    [Fintype idx] [DecidableEq idx]
    {k stage depth ℓ : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage) (t : Fin depth)
    (count cap : ℕ) (atom_t : ℝ)
    (site : MixedPhysicalSite Key idx n M) (layer : PhysicalBand n M) : Prop :=
  let h := site.amplitude
  let d : Pos := ⟨bandWidth par depth h t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨(d : ℝ) * h ^ par.β,
    mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  let u : Pos := ⟨33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
    by have hp := site.positive; positivity⟩
  ∃ (Room : Type) (_ : Fintype Room)
    (owner : Room → idx) (center : Room → X)
    (sheets slots : Room → ℕ)
    (R : ∀ i, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (cut : Room → X → ℝ),
    (∀ i, sheets i ≤ count ∧ slots i ≤ cap) ∧
    let χ := fun i ↦ flightWindow (center i) u
    let K_chi := fun i ↦ tsupport (χ i)
    let compact := fun i ↦ flight_window_compact (center i) u
    ∃ (locate : Fin layer.count ↪ HistoryLayerLabels K_chi compact sheets slots step)
      (body : Fin layer.count → Set M),
      ∀ pt,
        let y := locate pt
        let z := physicalLatticeSite (step : ℝ) y.2.2.1.val
        (IsClosed (body pt) ∧ body pt ⊆ site.window (owner y.1) ∧
          tsupport (layer.primary.realPosition pt) ⊆ body pt ∧
          tsupport (layer.primary.imagPosition pt) ⊆ body pt ∧
          z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body pt, ‖site.chart (owner y.1) x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
        layer.wavelength pt = (d : ℝ) ^ 2 ∧
        ∃ (m : ℝ) (f g_f : M → Y)
          (mk : PolynomialMark (Fin 1) n (criticalDim n))
          (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
            (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
          m ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom_t) ∧
          layer.primary.realPosition pt = Real.sqrt m • f ∧
          layer.primary.imagPosition pt = Real.sqrt m • g_f ∧
          tsupport f ⊆ body pt ∧ tsupport g_f ⊆ body pt ∧
          cut y.1 z ≠ 0 ∧
          PlacedReturn (site := site) (i := owner y.1) (R y.1) ℓ (h ^ par.β)
            (ball (center y.1) (8 * (u : ℝ))) z d mk trace f g_f

set_option backward.isDefEq.respectTransparency false in
/-- Internal single-band assembly combining `joint_room_and_placed_columns_of_prepared_layout`
across all rooms in `PreparedBandRoomsAt` and feeding them directly into
`PhysicalMeasuredStencils.measured_stencils`. -/
private theorem single_band_of_prepared_band_rooms
    [Fintype idx] [DecidableEq idx] [BoundarylessManifold IM M]
    {k stage depth N₀ ℓ : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Zang : ℕ → Type} [∀ j, NormedAddCommGroup (Zang j)] [∀ j, NormedSpace ℝ (Zang j)]
    [∀ j, FiniteDimensional ℝ (Zang j)] [∀ j, MeasurableSpace (Zang j)] [∀ j, BorelSpace (Zang j)]
    (μ : ∀ j, Measure (Zang j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j, Set (Zang j)) (hKcompact : ∀ j, IsCompact (K j))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (hDepthPos : 0 < depth)
    (enough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (count arityCap q_mom cap overlap : ℕ)
    (mass c : ℝ) (hc : 0 < c)
    (grade degree : Fin depth → ℕ)
    (initial floor_w R₀ angular spatial Rad cutCost total atom error : Fin depth → ℝ)
    (bill normal fee ratio : Fin depth → ℝ) (old : Fin depth → Pos) (limitEntry : Pos)
    (hEntry : EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade
      (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap) (fun _ ↦ count) (fun _ ↦ cap)
      bill (fun _ ↦ 2) atom error normal fee ratio old limitEntry)
    (hPrep : ∀ t : Fin depth, PreparedLayout.{v, 0} (M := M) μ K par depth count arityCap q_mom
      mass c hc (grade t) N₀ (degree t) stress (initial t) (floor_w t) (R₀ t) (angular t)
      (spatial t) (Rad t) (cutCost t) (total t) (atom t))
    (hAtomNN : ∀ t, 0 ≤ atom t)
    (hErrorEq : ∀ t, error t =
      let m_ord := max (grade t + q_mom + n + 1) (N₀ + 3)
      let baseC := historyPurchaseBase stress (R₀ t) (initial t) (floor_w t)
      let feeP := historyPurchaseFee stress (degree t) m_ord count c (spatial t)
        (R₀ t) mass (initial t) (floor_w t) hc
      bandContinuumFee stress c (spatial t) (R₀ t) mass baseC hc feeP (degree t) (grade t)
        q_mom count (cutCost t) + (count : ℝ) * (mass * total t))
    (hRatioEq : ∀ t, ratio t =
      let m_ord := max (grade t + q_mom + n + 1) (N₀ + 3)
      historyPurchaseRatio stress (degree t) m_ord count c (spatial t)
        (R₀ t) mass (initial t) (floor_w t) hc)
    (L α rowFee inverseFee cutFee freq right : ℝ) (floorα : 0 < α) (ni : 0 ≤ inverseFee)
    (needOwner moments : ℕ) (feeOwner solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ)
    (nf : ∀ a, 0 ≤ feeOwner a) (ns : ∀ a, 0 ≤ solution a) (startOwner : 0 ≤ initialOwner)
    (gradeOwner : ℕ → ℕ) (lowOwner : ∀ a, gradeOwner a ≤ needOwner)
    (many : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ))
    (hBillEq : ∀ t, bill t = prepaidColumnBill (k := k) par (grade t) needOwner moments stress
      L α rowFee inverseFee freq right c hc feeOwner solution initialOwner)
    (hNormalEq : ∀ t, normal t = jointNormalCost stress atlas win k N₀ (grade t) q_mom (degree t)
      count c (spatial t) (R₀ t) mass (initial t) (floor_w t) hc rowFee inverseFee cutFee)
    (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
    (μ_s ρ_g : ℝ) (mp : 0 < μ_s) (unitμ : μ_s ≤ 1)
    (p : PhysicalIterationState (n := n) (M := M))
    (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ)
    (Q order : ℕ) (leQ : order ≤ Q)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_s L α ρ_g stage Q p)
    (hAmpEntry : p.amplitude ≤ (limitEntry : ℝ))
    (t : Fin depth) (before : ℕ) (targetFee : ℝ)
    (hSuff : max (grade t + q_mom + n + 1) (N₀ + 3) + degree t ≤ before)
    (hLong : q_mom ≤ degree t + 1) (hHigh : N₀ + 3 ≤ order)
    (hHiOwner : ∀ a, 8 * (grade t + 1) + 1 ≤ gradeOwner a)
    (hFt : targetFee ≤ initial t)
    (T : Tensor) :
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_s mp unitμ
      stage par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h t.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let quote := earlyLayerQuote atlas win (grade t) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
    let C_band := max 0 (solution 0 * initialOwner)
    Priced site T before w targetFee →
    (registeredPrimaryWidth d : ℝ) ≤
      2 * (33 * p.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) →
    (registeredPrimaryWidth d : ℝ) ≤ p.width * p.amplitude ^ (blocks stage).ε →
    PreparedBandRoomsAt (k := k) (N₀ := N₀) μ K par t stress (grade t) q_mom (degree t) order
      count arityCap cap overlap c (spatial t) (R₀ t) (floor_w t) (angular t) (Rad t) (cutCost t)
      rowFee inverseFee cutFee freq right feeOwner solution initialOwner gradeOwner site →
    ∃ layer : PhysicalBand n M,
      RetainedMeasuredBandAt (k := k) (ℓ := ℓ) (S := S) par t count cap (atom t) site layer ∧
      Nonempty (LocalNormals S site layer (N₀ + 2) v (fee t)) ∧
      SolvedGrid.{0, _, _, 0} S par (grade t) order 2 C_band L α quote site T d layer := by
  intro site h v w d quote C_band hPriced hfit hwithin hRooms
  have hAtSite := hEntry site rfl rfl rfl hAmpEntry
  have hAtT := hAtSite.2.2 t
  have hWidths := hAtT.2.2.2.1
  have hRatio : (d : ℝ) / (w : ℝ) ≤
      historyPurchaseRatio stress (degree t) (max (grade t + q_mom + n + 1) (N₀ + 3))
        count c (spatial t) (R₀ t) mass (initial t) (floor_w t) hc := by
    rw [← hRatioEq t]
    exact hAtT.2.1
  rcases hRooms with ⟨Room, instFinRoom, owner, center, mask, cut, sheets, slots, arity, R, met,
    hInsideBall, hPartition, hMany, hInterior, hPerRoom⟩
  let _ : Fintype Room := instFinRoom
  let u : Pos := ⟨33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
    by have hp := site.positive; positivity⟩
  let step : Pos := ⟨(d : ℝ) * h ^ par.β,
    mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  have hRoomData : ∀ i : Room,
      let body := Set.univ.pi fun a : Fin (sheets i) ↦ K (arity i a)
      let χ := flightWindow (center i) u
      let compactχ := flight_window_compact (center i) u
      let sites := physicalLatticeSites (tsupport χ) compactχ step
      let baseC := historyPurchaseBase stress (R₀ t) (initial t) (floor_w t)
      sheets i ≤ count ∧ slots i ≤ cap ∧
      ∃ (A : (z : (R i).domain) → PhysicalMeanCover (R i) z.1 z.2 body)
        (G : SpatialGaussianFamily (site := site) (i := owner i) A (Fin (sheets i)))
        (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
        (hSize : ∀ a, (G.menu a).size = 1)
        (node : Fin (sheets i) → ↥sites → Fin (slots i) → body)
        (rule : Fin (sheets i) → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
          (polynomialMoments
            (polynomialMomentExponent (σ := Axes (∀ j : Fin (sheets i), Zang (arity i j))) q_mom)
            (coords body)) (slots i))
        (trace : Fin (sheets i) → ↥sites → Fin (slots i) →
          (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
          (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
        let family := fun a ↦ PhysicalStencil.fromPolynomialRule q_mom (coords body) step χ compactχ (rule a)
        let room := G.activeRoom pol T baseC (degree t) step d (cut i) family
        let retained := fun (a : Fin (sheets i)) (j : ↥sites) (t_sl : Fin (slots i)) ↦
          let z := physicalLatticeSite (step : ℝ) j.val
          let mk := singleHistoryMark ((G.menu a).mark (node a j t_sl) ((d : ℝ), z)) (hSize a)
          PlacedReturn (site := site) (i := owner i) (R i) ℓ (h ^ par.β)
            (ball (center i) (8 * (u : ℝ))) z d mk (trace a j t_sl)
        (R i).support = closedBall (center i) (8 * (u : ℝ)) ∧
        (∀ a j, (rule a j).node = node a j) ∧
        (∀ a j,
          let φ := polynomialMoments
            (polynomialMomentExponent (σ := Axes (∀ j : Fin (sheets i), Zang (arity i j))) q_mom)
            (coords body);
          (∑ t_sl, G.law₀.real univ * (rule a j).weight t_sl) = G.law₀.real univ ∧
          (∑ t_sl, (G.law₀.real univ * (rule a j).weight t_sl) • φ ((rule a j).node t_sl)) =
            ∫ θ, φ θ ∂G.law₀) ∧
        (∀ pt : room.Point, cut i (physicalLatticeSite (step : ℝ) (room.code pt).2.2) ≠ 0) ∧
        (∃ plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
          plan.owner = owner i ∧ plan.mask = mask i ∧
          plan.region = (site.chart (owner i)).symm '' (R i).support ∧
          (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * plan.price ≤ |normal t| * h ^ (-par.η) ∧
          (Injective room.code ∧ ∀ pt : room.Point,
            (room.code pt).1 < count ∧ (room.code pt).2.1 < cap) ∧
          (∀ pt : room.Point,
            let z := physicalLatticeSite (step : ℝ) (room.code pt).2.2
            room.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
            IsClosed (room.body pt) ∧ room.body pt ⊆ plan.region ∧
            tsupport (room.positions.realPosition pt) ⊆ room.body pt ∧
            tsupport (room.positions.imagPosition pt) ⊆ room.body pt ∧
            ∀ x ∈ room.body pt, ‖site.chart plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
          ForcingJet (grade t) d plan.chart.domain plan.chart.support
            (plan.nominal - room.reading (site.chart plan.owner))
            (error t * h ^ (3 * blockExponent stage / 8192))) ∧
        (∀ pt : room.Point, ∃ u_f v_f : M → Y,
          ContMDiff IM IY ∞ u_f ∧ ContMDiff IM IY ∞ v_f ∧
          tsupport u_f ⊆ room.body pt ∧ tsupport v_f ⊆ room.body pt ∧
          (∃ (a : Fin (sheets i)) (j : ↥sites) (t_sl : Fin (slots i)),
            let z := physicalLatticeSite (step : ℝ) j.val
            room.code pt = ((Fintype.equivFin (Fin (sheets i)) a).val, t_sl.val, j.val) ∧
            (rule a j).node t_sl = node a j t_sl ∧
            room.mass pt = G.siteMass pol T baseC (degree t) a step d (fun x ↦ cut i x * χ x) z
              (node a j t_sl) ((rule a j).weight t_sl) ∧
            retained a j t_sl u_f v_f) ∧
          ∀ (U V : QuarticWeight n M) (kk : Fin U.count) (ll : Fin V.count),
            U.realField kk = room.positions.realPosition pt →
            U.imagField kk = room.positions.imagPosition pt →
            V.realField ll = u_f → V.imagField ll = v_f →
            SolvedColumn.{_, _, _, 0} (W := U) (T := V) S par (grade t) order 2 C_band L α
              (bill t) site d (owner i) kk ll (room.body pt)) := by
    intro i
    obtain ⟨hSh, hSl, hAr, A, labels, Wroom, instN, instS, instFD, instM, instB, N₁, basis,
      ξ, anchor, field, shift, read, window, op, reg, ρ_ang, hρ0, hρRad, inside, gate, sg, gs,
      hLawA, hOneGate, hGround, hCol, hStr, hSeen, hSrcInt, hFixed, hGeom, hRegMask, hSubord,
      hOuter, hCollarDom, hSubDom, hCollarSrc, hAgree, hSmoothCut, hJet, hCompDom, hInTarg,
      hPlat, hGuardA, hWeightA, hCutPrice, hRangeCut, hAtG⟩ := hPerRoom i
    let _ := instN
    let _ := instS
    let _ := instFD
    let _ := instM
    let _ := instB
    obtain ⟨G, pol, hSize, hMenuEq, hLawEq, hOnG⟩ :=
      joint_room_and_placed_columns_of_prepared_layout (k := k) (ℓ := ℓ) μ K hKcompact
        atlas win centers scale hs blocks g F₀ sm μ_s L α ρ_g mp unitμ floorα p par enough
        hDepthPos phase tune Q order leQ source site rfl t stress (grade t) q_mom (degree t)
        before count arityCap cap (slots i) hSuff hLong hHigh hSl mass c (spatial t) (R₀ t)
        (initial t) (floor_w t) (angular t) (Rad t) (cutCost t) (total t) (atom t) hc
        rowFee inverseFee cutFee targetFee ni hFt (hPrep t) needOwner moments freq right
        feeOwner solution initialOwner nf ns startOwner gradeOwner hHiOwner lowOwner many
        (sheets i) hSh (arity i) hAr T (owner i) u rfl
        hAtSite.1 hWidths.1 hWidths.2.1 hWidths.2.2.1 hWidths.2.2.2.1 hWidths.2.2.2.2.1
        hWidths.2.2.2.2.2.1 hRatio hPriced hfit hwithin
        (R i) A labels hLawA field shift read window op reg ρ_ang hρ0 hρRad inside gate sg gs
        hOneGate hGround hCol hStr hSeen hSrcInt (met i) hFixed hGeom (mask i) hRegMask
        (center i) hSubord hOuter hCollarDom hSubDom hCollarSrc (cut i) hAgree hSmoothCut
        hJet hCompDom hInTarg hPlat hGuardA hWeightA hCutPrice hRangeCut
    obtain ⟨unit, geo, node, rule, trace, hbuf, hdens, hthick, hgeoOff, hgeoResp, hread,
      hcompWin, hgerm, hAng, hDamp, hSpat, hSame, hProfiles⟩ := hAtG G hSize hMenuEq hLawEq
    obtain ⟨hSameOut, hMomOut, hCutOut, hPlanOut, hColsOut⟩ :=
      hOnG unit geo hbuf hdens hthick hgeoOff hgeoResp hread hcompWin hgerm hAng hDamp hSpat
        node rule trace hSame hProfiles
    refine ⟨hSh, hSl, A, G, pol, hSize, node, rule, trace, hOuter, hSameOut, hMomOut, hCutOut, ?_, ?_⟩
    · rw [hNormalEq t, hErrorEq t]
      exact hPlanOut
    · rw [hBillEq t]
      exact hColsOut
  choose hSh hSl A G pol hSize node rule trace hOuter hSameOut hMomOut hCutOut hPlanOut hColsOut
    using hRoomData
  let Θ_room : Room → Type := fun i ↦ (∀ j : Fin (sheets i), Zang (arity i j))
  let Kθ_room : ∀ i : Room, Set (Θ_room i) := fun i ↦ Set.univ.pi fun a : Fin (sheets i) ↦ K (arity i a)
  let baseC := historyPurchaseBase stress (R₀ t) (initial t) (floor_w t)
  let retained_all : ∀ i : Room,
      Fin (sheets i) →
      ↥(physicalLatticeSites (tsupport (flightWindow (center i) u)) (flight_window_compact (center i) u) step) →
      Fin (slots i) → (M → Y) → (M → Y) → Prop :=
    fun i a j t_sl f g_f ↦
      let z := physicalLatticeSite (step : ℝ) j.val
      let mk := singleHistoryMark (((G i).menu a).mark (node i a j t_sl) ((d : ℝ), z)) (hSize i a)
      PlacedReturn (site := site) (i := owner i) (R i) ℓ (h ^ par.β)
        (ball (center i) (8 * (u : ℝ))) z d mk (trace i a j t_sl) f g_f
  obtain ⟨layer, _, ⟨locate, body_m, hMeasured⟩, hNormals, hSolvedGrid⟩ :=
    measured_stencils (S := S) (k := k) atlas win par N₀ count cap overlap grade bill atom
      error normal fee ratio old limitEntry hEntry site rfl rfl rfl hAmpEntry t (hAtomNN t)
      owner center u hInsideBall mask hPartition hMany T before order targetFee C_band C_band
      L α le_rfl q_mom (degree t) baseC sheets slots cut hInterior Θ_room Kθ_room R hOuter
      A G pol node retained_all rule hPriced (fun i ↦ by
        obtain ⟨plan, hOwn, hMask, hReg, hPrice, hCode, hRows, hJet⟩ := hPlanOut i
        refine ⟨hSameOut i, hMomOut i, hCutOut i, plan, hOwn, hMask, hReg, hPrice, hCode,
          hRows, hJet, fun pt ↦ ?_⟩
        obtain ⟨u_f, v_f, hu, hv, hsu, hsv, ⟨a, j, t_sl, hCodePt, hNodeEq, hMassEq, hRet⟩, hCol⟩ :=
          hColsOut i pt
        refine ⟨u_f, v_f, hu, hv, hsu, hsv, ⟨a, j, t_sl, hCodePt, hNodeEq, hMassEq, hRet⟩, ?_⟩
        intro W U jj ll hWr hWi hUr hUi
        rw [hOwn]
        exact hCol W U jj ll hWr hWi hUr hUi)
  refine ⟨layer, ?_, hNormals, hSolvedGrid⟩
  refine ⟨Room, instFinRoom, owner, center, sheets, slots, R, cut, fun i ↦ ⟨hSh i, hSl i⟩,
    locate, body_m, fun pt ↦ ?_⟩
  obtain ⟨hGeomPt, hWavePt, m_pt, f_pt, g_pt, hMassPt, hRePt, hImPt, hsf, hsg, hCutPt,
    _, _, hRetPt⟩ := hMeasured pt
  exact ⟨hGeomPt, hWavePt, m_pt, f_pt, g_pt,
    singleHistoryMark (((G (locate pt).1).menu (locate pt).2.1).mark
      (node (locate pt).1 (locate pt).2.1 (locate pt).2.2.1 (locate pt).2.2.2)
      ((d : ℝ), physicalLatticeSite (step : ℝ) (locate pt).2.2.1.val))
      (hSize (locate pt).1 (locate pt).2.1),
    trace (locate pt).1 (locate pt).2.1 (locate pt).2.2.1 (locate pt).2.2.2,
    hMassPt, hRePt, hImPt, hsf, hsg, hCutPt, hRetPt⟩

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 3 (Unified pre-installation stage gate combining `PhysicalJointLayers.joint_layer_entry`,
`PhysicalOrderMean.installed_grid_mean_at`, `InstalledDrawWidth.installed_draw_width`, and
`PhysicalOwnerLayer.physical_owner_layer`):
At a single pre-installation threshold `limit : Pos` (independent of `centers, scale, F₀, μ, p,
phase, tune`), every reached/failed state `(stage, p)` below `limit` carrying
`PhysicalCorrectionOrderAt ... stage Q p` (`order ≤ Q`) and `PhysicalIterationStandard`
simultaneously obtains:
1. `OwnerLayerNormalBoundAt` at EVERY band `t : Fin depth` with its exact pre-paid `atom t`, AND
2. From ANY per-band room cover satisfying `PreparedBandRoomsAt` (ZERO `FixedJointHaarEstimate`,
   ZERO `SpatialGaussianFamily`, ZERO `NormalPlan`, ZERO `PhysicalSourceRowGeometry`,
   ZERO `SolvedColumn`, ZERO `LocalNormals`, ZERO `SolvedGrid` required!), the full band sequence
   `(T, family)` retaining `RetainedMeasuredBandAt` on every band AND
   `Nonempty (MaterialGridMeanData ... (compactPhysicalBook costBook) (PhysicalBand.total family scales) V Z 0)`
   for all `phase', tune', V, Z`! -/
theorem prepaid_joint_layer_band_mean_and_owner_gate
    [Fintype idx] [DecidableEq idx] [BoundarylessManifold IM M]
    {k stage m q ℓ : ℕ} {Jbasis F : Type*} {S : Type} [Fintype Jbasis] [DecidableEq Jbasis]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Zang : ℕ → Type} [∀ j, NormedAddCommGroup (Zang j)] [∀ j, NormedSpace ℝ (Zang j)]
    [∀ j, FiniteDimensional ℝ (Zang j)] [∀ j, MeasurableSpace (Zang j)] [∀ j, BorelSpace (Zang j)]
    (μ : ∀ j, Measure (Zang j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j, Set (Zang j))
    (hKcompact : ∀ j, IsCompact (K j)) (hKconvex : ∀ j, Convex ℝ (K j))
    (hKinside : ∀ j, (0 : Zang j) ∈ interior (K j))
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Jbasis ℝ (StrongDual ℝ X)) (basis : Module.Basis Jbasis ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (needGrid : ℕ → ℕ)
    (count arityCap q_mom cap overlap : ℕ)
    (hMomOrd : blockExponent stage / 640 ≤
      stepExponent (pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m rates
        (historyFirstBook (quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc) raw))
        (refinement_depth stage).choose * (q_mom : ℝ))
    (c : ℝ) (hc : 0 < c)
    (degree : Fin (refinement_depth stage).choose → ℕ)
    (hLong : ∀ t, q_mom ≤ degree t + 1)
    (hSuff : ∀ t : Fin (refinement_depth stage).choose,
      let depth := (refinement_depth stage).choose
      let N₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
      let gradeGrid := historyGrade depth N₀ needGrid
      max (gradeGrid t.succ + q_mom + n + 1) (N₀ + 3) + degree t ≤ gradeGrid t.castSucc)
    (initialBand floor_w R₀ angular spatial Rad cutCost : Fin (refinement_depth stage).choose → ℝ)
    (hInitNN : ∀ t, 0 ≤ initialBand t) (hFloorPos : ∀ t, 0 < floor_w t)
    (hR0NN : ∀ t, 0 ≤ R₀ t) (hRadNN : ∀ t, 0 ≤ Rad t) (hCutNN : ∀ t, 0 ≤ cutCost t)
    (order needOwner moments : ℕ)
    (hOrderBase : historyGrade (refinement_depth stage).choose
      (quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc) needGrid 0 ≤ order)
    (L α rowFee inverseFee cutFee freq right : ℝ) (floorα : 0 < α) (ni : 0 ≤ inverseFee)
    (feeOwner solution : Fin (ℓ + 1) → ℝ) (initialOwner : ℝ)
    (nf : ∀ a, 0 ≤ feeOwner a) (ns : ∀ a, 0 ≤ solution a) (startOwner : 0 ≤ initialOwner)
    (gradeOwner : ℕ → ℕ)
    (hiOwner : ∀ t : Fin (refinement_depth stage).choose, ∀ a,
      8 * (historyGrade (refinement_depth stage).choose
        (quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc)
        needGrid t.succ + 1) + 1 ≤ gradeOwner a)
    (lowOwner : ∀ a, gradeOwner a ≤ needOwner)
    (many : blockExponent stage / 1024 ≤
      2 * (pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m rates
        (historyFirstBook (quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc) raw)).β *
        (moments : ℝ)) :
    let depth := (refinement_depth stage).choose
    let N₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let costBook := historyFirstBook N₀ raw
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m rates costBook
    let gradeGrid := historyGrade depth N₀ needGrid
    ∃ (mass : ℝ) (total atom : Fin depth → ℝ) (limit : Pos),
      1 ≤ mass ∧ (∀ t, 0 ≤ total t) ∧ (∀ t, 0 ≤ atom t) ∧
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        stage m rates costBook fraction ∧
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        stage m rates (compactPhysicalBook costBook) fraction ∧
      (∀ t : Fin depth, PreparedLayout.{v, 0} (M := M) μ K par depth count arityCap q_mom mass
        c hc (gradeGrid t.succ) N₀ (degree t) stress (initialBand t) (floor_w t) (R₀ t)
        (angular t) (spatial t) (Rad t) (cutCost t) (total t) (atom t)) ∧
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ_s ρ_g : ℝ) (mp : 0 < μ_s) (unitμ : μ_s ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_s L α ρ_g stage Q p →
      order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ_s) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      (∀ t : Fin depth,
        (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ_g) else 1) ≤ initialBand t) →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_s mp unitμ
        stage par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let stepR := h ^ (blockExponent stage / 4096)
      let scales := fun i : Fin depth ↦ stepR ^ i.val
      (∀ t : Fin depth,
        OwnerLayerNormalBoundAt.{u, v, w} (k := k) par order stress L α rowFee inverseFee freq right
          feeOwner solution initialOwner gradeOwner c (atom t) count cap site) ∧
      ((∀ t : Fin depth,
          PreparedBandRoomsAt (k := k) (N₀ := N₀) μ K par t stress (gradeGrid t.succ) q_mom
            (degree t) order count arityCap cap overlap c (spatial t) (R₀ t) (floor_w t)
            (angular t) (Rad t) (cutCost t) rowFee inverseFee cutFee freq right
            feeOwner solution initialOwner gradeOwner site) →
        ∃ T : Fin (depth + 1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
          T 0 = site.demand ∧
          (∀ t : Fin depth, RetainedMeasuredBandAt (k := k) (ℓ := ℓ) (S := S) par t count cap
            (atom t) site (family t)) ∧
          (∀ t : Fin depth, T t.succ = renormalize ((family t).defect site (T t.castSucc)) stepR) ∧
          let U := PhysicalBand.total family scales
          ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : MixedPhysicalWeight Key n M),
            Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
              stage m rates (compactPhysicalBook costBook) U V Z (0 : Fin 2).castSucc)) := by
  intro depth N₀ costBook par gradeGrid
  have hDepthPos : 0 < depth := (refinement_depth stage).choose_spec.1
  have hReserve :=
    history_priced_reserve (κ := Key) (q := q) stress dual basis atlas win stage m rates costBook
  have hAngle : par.η < blockExponent stage / 400000 := hReserve.1
  have hEnough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η := hReserve.2
  have hFeePos : ∀ _ : Fin depth, 0 < ((costBook.mean 0).coefficient : ℝ) / 2 := fun _ ↦ by
    have h1 := (history_first_book N₀ raw).2.2.2.1
    linarith only [h1]
  have hHighGrade := (history_grade depth N₀ needGrid).2
  have hOrdStep (t : Fin depth) : gradeGrid t.succ + 1 + 1 ≤ order := by
    have h1 := (hHighGrade t).2.2.1
    have h2 := (hHighGrade t).2.2.2
    dsimp only [gradeGrid, depth, N₀] at h1 h2 ⊢
    omega
  have hN3Order : N₀ + 3 ≤ order := by
    have h1 := (hHighGrade ⟨0, hDepthPos⟩).1
    have h2 := (hHighGrade ⟨0, hDepthPos⟩).2.2.2
    dsimp only [gradeGrid, depth, N₀] at h1 h2 ⊢
    omega
  obtain ⟨mass, hMassOne, atTensor⟩ :=
    joint_layer_entry (M := M) (S := S) (idx := idx) μ K par hDepthPos hAngle
      count arityCap q_mom cap hMomOrd hKcompact hKconvex hKinside
  obtain ⟨total, atom, hTotalNN, hAtomNN, hPrep, _, _, atAtlas⟩ :=
    atTensor stress c hc N₀ (fun t ↦ gradeGrid t.succ) degree initialBand floor_w R₀ angular
      spatial Rad cutCost hInitNN hFloorPos hR0NN hRadNN hCutNN
  let bill : Fin depth → ℝ := fun t ↦
    prepaidColumnBill (k := k) par (gradeGrid t.succ) needOwner moments stress
      L α rowFee inverseFee freq right c hc feeOwner solution initialOwner
  let normal : Fin depth → ℝ := fun t ↦
    jointNormalCost stress atlas win k N₀ (gradeGrid t.succ) q_mom (degree t)
      count c (spatial t) (R₀ t) mass (initialBand t) (floor_w t) hc rowFee inverseFee cutFee
  let m_ord : Fin depth → ℕ := fun t ↦ max (gradeGrid t.succ + q_mom + n + 1) (N₀ + 3)
  let baseC : Fin depth → ℝ := fun t ↦ historyPurchaseBase stress (R₀ t) (initialBand t) (floor_w t)
  let error : Fin depth → ℝ := fun t ↦
    bandContinuumFee stress c (spatial t) (R₀ t) mass (baseC t) hc
      (historyPurchaseFee stress (degree t) (m_ord t) count c (spatial t)
        (R₀ t) mass (initialBand t) (floor_w t) hc) (degree t) (gradeGrid t.succ) q_mom count
      (cutCost t) + (count : ℝ) * (mass * total t)
  let quote : Fin depth → ℝ := fun t ↦
    earlyLayerQuote atlas win (gradeGrid t.succ) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
  let C_band : ℝ := max 0 (solution 0 * initialOwner)
  obtain ⟨limitLayer, hEntry, _⟩ :=
    atAtlas atlas win (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap)
      bill normal (fun _ ↦ ((costBook.mean 0).coefficient : ℝ) / 2) hFeePos
      (fun _ ↦ ⟨1, zero_lt_one⟩)
  obtain ⟨limitMean, hCap1, hCap2, hMean⟩ :=
    installed_grid_mean_at (stage := stage) (m := m) (q := q)
      stress dual basis atlas win rates raw fraction needGrid quote 2 C_band (le_max_left _ _)
  obtain ⟨limitDraw, hDraw⟩ := installed_draw_width (M := M) par
  choose limitOwnerT hOwnerT using fun t : Fin depth ↦
    physical_owner_layer (M := M) (ι₀ := idx) (k := k) par hAngle (gradeGrid t.succ) order
      needOwner moments (hOrdStep t) stress L α rowFee inverseFee freq right floorα feeOwner
      solution initialOwner nf ns startOwner gradeOwner
      (fun a ↦ by
        have h := hiOwner t a
        dsimp only [gradeGrid, depth, N₀] at h ⊢
        omega) lowOwner c (atom t) hc (hAtomNN t) many count cap
  obtain ⟨limitOwner, hOwnerMin⟩ := exists_fin_min_pos hDepthPos limitOwnerT
  let lim1 : Pos := ⟨min (limitMean : ℝ) (limitLayer : ℝ), lt_min limitMean.property limitLayer.property⟩
  let lim2 : Pos := ⟨min (limitDraw : ℝ) (limitOwner : ℝ), lt_min limitDraw.property limitOwner.property⟩
  let limit : Pos := ⟨min (lim1 : ℝ) (lim2 : ℝ), lt_min lim1.property lim2.property⟩
  refine ⟨mass, total, atom, limit, hMassOne, hTotalNN, hAtomNN,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hCap1,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hCap2,
    hPrep, ?_⟩
  intro centers scale hs blocks g F₀ sm μ_s ρ_g mp unitμ p phase tune Q source leQ std exp
    small hInitLe site h stepR scales
  have hleMean : p.amplitude ≤ (limitMean : ℝ) :=
    small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hleLayer : p.amplitude ≤ (limitLayer : ℝ) :=
    small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hleDraw : p.amplitude ≤ (limitDraw : ℝ) :=
    small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleOwner : p.amplitude ≤ (limitOwner : ℝ) :=
    small.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun t ↦ hOwnerT t atlas win centers scale hs blocks g F₀ sm μ_s ρ_g mp unitμ p phase tune
      Q source leQ std exp (hleOwner.trans (hOwnerMin t)), ?_⟩
  intro hAllRooms
  have hAtSite := hEntry site rfl rfl rfl hleLayer
  exact hMean centers scale hs blocks g F₀ sm μ_s L α ρ_g mp unitμ floorα p phase tune Q source
    order leQ std exp hleMean hOrderBase
    (fun t _ layer ↦ RetainedMeasuredBandAt (k := k) (ℓ := ℓ) (S := S) par t count cap (atom t) site layer)
    (fun t _ _ _ _ T hT ↦ by
      let d_t : Pos := ⟨bandWidth par depth h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      have hWts := (hAtSite.2.2 t).2.2.2.1
      have hd_le_v : (d_t : ℝ) ≤ Real.sqrt (h ^ blockExponent stage) :=
        hWts.1.trans hWts.2.1
      obtain ⟨hfit, hwithin⟩ := hDraw p (blocks stage).ε std.2 exp hleDraw d_t hd_le_v
      exact single_band_of_prepared_band_rooms (k := k) (ℓ := ℓ) μ K hKcompact atlas win par
        hDepthPos hEnough stress
        count arityCap q_mom cap overlap mass c hc (fun i ↦ gradeGrid i.succ) degree
        initialBand floor_w R₀ angular spatial Rad cutCost total atom error bill normal
        (fun _ ↦ ((costBook.mean 0).coefficient : ℝ) / 2)
        (fun i ↦ historyPurchaseRatio stress (degree i) (m_ord i) count c (spatial i)
          (R₀ i) mass (initialBand i) (floor_w i) hc)
        (fun _ ↦ ⟨1, zero_lt_one⟩) limitLayer hEntry hPrep hAtomNN (fun _ ↦ rfl) (fun _ ↦ rfl)
        L α rowFee inverseFee cutFee freq right floorα ni needOwner moments feeOwner
        solution initialOwner nf ns startOwner gradeOwner lowOwner many (fun _ ↦ rfl) (fun _ ↦ rfl)
        centers scale hs blocks g F₀ sm μ_s ρ_g mp unitμ p phase tune Q order leQ source
        hleLayer t (gradeGrid t.castSucc)
        (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ_g) else 1)
        (hSuff t) (hLong t) hN3Order (hiOwner t) (hInitLe t) T hT hfit hwithin (hAllRooms t))

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 4 (End-to-end original-metric dichotomy wired to `PhysicalJointLayers`,
`PhysicalPlacedHermite`, `PhysicalMeasuredStencils`, `PhysicalOrderMean`, and
`PhysicalOwnerLayer` in strict legal quantifier order):
Starting from ONLY `hn : 8 ≤ n`, `g : Draft.Metric n M`, `(stress, dual, basis)`,
and compact convex angular bodies `(Zang, μ_ang, K_ang)` with `0 ∈ interior (K_ang j)`:
- Elects `(I, atlas, cut, collar, L, α, reserve)` on `g` BEFORE `guard`, `blocks`, `request`, `Fstar`.
- Elects `blocks` BEFORE `request`, `Fstar`, `s` (fixing `exitGainPrice (blocks.block r) (Q r) guard`).
- Pre-pays `joint_layer_entry` (`mass, total, atom, PreparedLayout, EntryForRoomsWith`),
  `installed_grid_mean_at`, `installed_draw_width`, and `physical_owner_layer` at every stage `r`
  and band `t` BEFORE `request`, `Fstar`, and `s`, gating `request` against all of them.
- Delivers either `∃ F, PrescribedMetricWitness g F` OR a single least failed positive state `(r, p)`
  on the very same installation carrying simultaneously:
  - `collar` + all Round 2 `(a)–(e)` observables (`packet_failure_at_all_purchase_exponents`,
    `packet_observation_blocked_at_all_widths`, `GridSecondForcingAt`,
    `physical_metric_value_of_packet_failure`, constant-`3` `ForcingJet (order r)`),
  - `PhysicalCorrectionOrderAt ... r (Q r) p` and
    `p.amplitude ≤ pricedGridAmplitudeCap ... (compactPhysicalBook (cost r)) (fraction r)`,
  - `OwnerLayerNormalBoundAt` at every band `t : Fin (depth r)` with its pre-paid `atom r t`, AND
  - the zero-`SolvedColumn` / zero-`NormalPlan` / zero-`FixedJointHaarEstimate` room-cover consumer:
    ANY per-band room cover satisfying `PreparedBandRoomsAt` automatically produces `T`,
    `family` (each band retaining `RetainedMeasuredBandAt` with `HistoryLayerLabels` + `PlacedReturn`),
    and `Nonempty (MaterialGridMeanData ... (compactPhysicalBook (cost r)) (PhysicalBand.total family scales) V Z 0)`! -/
theorem original_metric_joint_layer_dichotomy
    [BoundarylessManifold IM M]
    (hn : 8 ≤ n) (g : Draft.Metric n M)
    {k q : ℕ} {Jbasis F : Type*} {S : Type} [Fintype Jbasis] [DecidableEq Jbasis]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Jbasis ℝ (StrongDual ℝ X)) (basis : Module.Basis Jbasis ℝ F)
    {Zang : ℕ → Type} [∀ j, NormedAddCommGroup (Zang j)] [∀ j, NormedSpace ℝ (Zang j)]
    [∀ j, FiniteDimensional ℝ (Zang j)] [∀ j, MeasurableSpace (Zang j)] [∀ j, BorelSpace (Zang j)]
    (μ_ang : ∀ j, Measure (Zang j)) [∀ j, (μ_ang j).IsAddHaarMeasure]
    (K_ang : ∀ j, Set (Zang j))
    (hKcompact : ∀ j, IsCompact (K_ang j)) (hKconvex : ∀ j, Convex ℝ (K_ang j))
    (hKinside : ∀ j, (0 : Zang j) ∈ interior (K_ang j)) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (_collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window)
      (L α reserve : ℝ), 0 < L ∧ 0 < α ∧ 0 < reserve ∧
    ∀ [DecidableEq I] (win : MixedPriceGeometry atlas)
      (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (order sourceOrder m : ℕ → ℕ) (needGrid : ℕ → ℕ → ℕ)
      (rates : ℕ → Fin 3 → MixedInverseRates) (raw : ℕ → NativeGridSeedCosts)
      (fraction : ℕ → Pos)
      (K_q fee_q : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos), (∀ r, (ε r : ℝ) ≤ (fee_q r 1 : ℝ)) →
    let depth := fun r ↦ (refinement_depth r).choose
    let N₀ := fun r ↦ quarticFeedbackBase (m r) (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let costBook := fun r ↦ historyFirstBook (N₀ r) (raw r)
    let par := fun r ↦ pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win
      r (m r) (rates r) (costBook r)
    let gradeGrid := fun r ↦ historyGrade (depth r) (N₀ r) (needGrid r)
    let ord := fun r ↦ max (order r) (gradeGrid r 0)
    let Q := fun r ↦ max (ord r) (Checks.outputGrade (blockExponent (r + 1)))
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K_q r) (fee_q r)) (fun r ↦ quarticBlockVelocityPrice (K_q r)) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
    ∀ (ℓ : ℕ → ℕ) (count arityCap q_mom cap overlap : ℕ → ℕ),
      (∀ r, blockExponent r / 640 ≤ stepExponent (par r) (depth r) * (q_mom r : ℝ)) →
    ∀ (c : ℕ → ℝ) (hc : ∀ r, 0 < c r),
    ∀ (degree : ∀ r, Fin (depth r) → ℕ),
      (∀ r t, q_mom r ≤ degree r t + 1) →
      (∀ r (t : Fin (depth r)),
        max (gradeGrid r t.succ + q_mom r + n + 1) (N₀ r + 3) + degree r t ≤ gradeGrid r t.castSucc) →
    ∀ (floor_w R₀ angular spatial Rad cutCost : ∀ r, Fin (depth r) → ℝ),
      (∀ r t, 0 < floor_w r t) → (∀ r t, 0 ≤ R₀ r t) →
      (∀ r t, 0 ≤ Rad r t) → (∀ r t, 0 ≤ cutCost r t) →
    ∀ (needOwner moments : ℕ → ℕ)
      (rowFee inverseFee cutFee freq right : ℕ → ℝ), (∀ r, 0 ≤ inverseFee r) →
    ∀ (feeOwner solution : ∀ r, Fin (ℓ r + 1) → ℝ) (initialOwner : ℕ → ℝ),
      (∀ r a, 0 ≤ feeOwner r a) → (∀ r a, 0 ≤ solution r a) → (∀ r, 0 ≤ initialOwner r) →
    ∀ (gradeOwner : ℕ → ℕ → ℕ),
      (∀ r (t : Fin (depth r)) a, 8 * (gradeGrid r t.succ + 1) + 1 ≤ gradeOwner r a) →
      (∀ r a, gradeOwner r a ≤ needOwner r) →
      (∀ r, blockExponent r / 1024 ≤ 2 * (par r).β * (moments r : ℝ)) →
    let initialBand := fun r (t : Fin (depth r)) ↦
      if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks.block r) (Q r) guard) else 1
    ∃ (mass : ℕ → ℝ) (total atom : ∀ r, Fin (depth r) → ℝ),
      (∀ r, 1 ≤ mass r) ∧ (∀ r t, 0 ≤ total r t) ∧ (∀ r t, 0 ≤ atom r t) ∧
      (∀ r (t : Fin (depth r)),
        PreparedLayout.{u, 0} (M := M) μ_ang K_ang (par r) (depth r) (count r) (arityCap r)
          (q_mom r) (mass r) (c r) (hc r) (gradeGrid r t.succ) (N₀ r) (degree r t)
          stress (initialBand r t) (floor_w r t) (R₀ r t) (angular r t) (spatial r t)
          (Rad r t) (cutCost r t) (total r t) (atom r t)) ∧
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
    ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
      (∀ r, request' r ≤ request r) ∧
      (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) ∧
      (∀ r, request' r ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        r (m r) (rates r) (compactPhysicalBook (costBook r)) (fraction r)) ∧
      (∀ r, common' r ≤ common r) ∧
    ∀ (μ_s : ℝ) (hμ : 0 < μ_s) (hμ₁ : μ_s ≤ 1) (upper : ℝ), 0 < upper →
    ∃ (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar) (s : Pos),
      (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
      ((∃ F : M → Y, PrescribedMetricWitness g F) ∨
       let β := maxPurchaseExponent
       let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
       let h := installedQuarticAmplitude atlas blocks paid guard hg
       let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
       let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
       let σ := (s : ℝ) * μ_s
       ∀ (c_ctr : I → X) (phase : I → Key → X → ℝ) (tune : I → Key → ℝ),
         ∃ hs : (s : ℝ) ≤ 1,
         let packet := ExecutedPacketFamily atlas c_ctr s hs blocks.block g Fstar σ β
         let weights := ExecutedQuarticWeights atlas c_ctr s hs blocks.block g Fstar σ K_q fee_q β
         ∃ (first : PhysicalIterationState (n := n) (M := M)) (W : Fin 4 → QuarticWeight n M)
           (adjusted : ℕ → ℝ),
           (∀ r, 0 < adjusted r ∧ adjusted r ≤ paid r) ∧
           (∀ r, r ≤ 1 → adjusted r = paid r) ∧
           PricedQuarticWeights atlas c_ctr s hs blocks.block g Fstar σ 0 (β 0) start (K_q 0) (fee_q 0) W ∧
           PricedPacketFamily atlas c_ctr s hs blocks.block g Fstar σ 0 (β 0) start
             (QuarticPacketFamily.ofWeights W) ∧
           start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
           let clipped := fun r ↦ min (min (adjusted r) (common' r)) h
           let capExit := finiteExitCap atlas blocks clipped guard hg
           let sys := finiteExitSystem atlas c_ctr s hs blocks.block g Fstar σ β capExit guard
           let trace := prescribedFirstEdge packet start first
           let eligible := fun r (p : PhysicalIterationState (n := n) (M := M)) ↦
             sys.Reached trace start r p ∧ sys.standard r p ∧
             p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ capExit r ∧ ‖p.low atlas c_ctr s‖ < guard
           sys.raw 0 start first ∧
           passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (capExit 1) first ∧
           sys.Reached weights start 1 first ∧
           ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
             (finiteExitSystem atlas c_ctr s hs blocks.block g Fstar σ β
               (finiteExitCap atlas blocks adjusted guard hg) guard).Reached packet start r p ∧
             p.amplitude ≤ request r ∧ p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) ∧
             p.amplitude ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
               r (m r) (rates r) (compactPhysicalBook (costBook r)) (fraction r) ∧
             p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
             ¬ PhysicalQuarticPacketSolve atlas c_ctr s hs blocks.block g Fstar σ r (β r) p ∧
             (∀ i, 0 < i → i < r → ∀ x, eligible i x →
               PhysicalQuarticPacketSolve atlas c_ctr s hs blocks.block g Fstar σ i (β i) x) ∧
             (∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
               ¬ PhysicalQuarticPacketSolve atlas c_ctr s hs blocks.block g Fstar σ r β' p) ∧
             (∀ Qp : QuarticPacketFamily n M,
               let ta := TransferAtlas.ofBufferedScalarAtlas atlas c_ctr s hs
               let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
               let pair := smoothedCorrectionPair (blocks.block r).grade
                 (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
               ∃ i z, z ∈ atlas.observationSet c_ctr s i ∧
                 ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
                   ¬ Nonempty (QuarticPacketPrices Qp pair.2
                     (installedPosition Fstar pair.1 σ) (ta.chart i) z (blocks.block r)
                     (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) σ p.amplitude
                     (p.amplitude ^ (blockExponent r + 2 * β')))) ∧
             (∀ (β' : ℝ) (hβ' : 0 ≤ β') (hf' : 2 * β' ≤ blockExponent r / 4096),
               let site' := physicalMixedSite atlas win c_ctr s hs (blocks.block r) g Fstar
                 smooth μ_s hμ hμ₁ r β' hβ' hf' p phase tune
               let B := (demandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
               ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c_ctr s) i atlas.radius ∧
                 B < ‖chartTensorField (site'.chart i) site'.demand.val z‖ ∧
                 GridSecondForcingAt atlas c_ctr s site'.demand i z B) ∧
             (let P := physicalTaylorMetricBounds atlas g
              let A := (originalDemandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
              let Fn := installedPosition Fstar p.position σ
              ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c_ctr s) i atlas.radius ∧
                v ≠ 0 ∧
                A * ‖v‖ ^ 2 < |chartHistoryTensor g σ Fn (atlas.nativeCharts c_ctr s i) z v v| ∧
                let y := c_ctr i + (s : ℝ) • z
                let x := (atlas.chart i).symm y
                let u := inverseChartTangent (atlas.chart i) y v
                let error := |originalResidual g Fn x u u| / g.inner x u u
                y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c_ctr s i).symm z = x ∧
                  u ≠ 0 ∧ 0 < g.inner x u u ∧
                  μ_s ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧
                  error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ_s ^ 2 * p.amplitude) ∧
             PhysicalCorrectionOrderAt atlas c_ctr s blocks.block g Fstar μ_s L α guard r (Q r) p ∧
             let site := physicalMixedSite atlas win c_ctr s hs (blocks.block r) g Fstar
               smooth μ_s hμ hμ₁ r (par r).β (par r).beta_pos.le (par r).fine_width p phase tune
             let d_buf := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
             let b_buf := p.width * p.amplitude ^ (blocks.block r).ε
             (Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d_buf ∧ d_buf ≤ b_buf ∧ b_buf ≤ 1 ∧
              ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b_buf →
                let current := (site.scale : ℝ)⁻¹ •
                  (site.reference ∘ ((site.chart i).symm : X → M))
                let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
                ∀ j, j + 1 ≤ order r →
                  ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
                  ∀ (center : X) (body : Set X) (radiusB : ℝ), (ell : ℝ) ≤ radiusB →
                    (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                    (∀ y ∈ body, ‖y - center‖ ≤ radiusB) →
                    ForcingJet (j + 1) ell (site.chart i).target body
                      (Hessian - fun _ ↦ Hessian center) (3 * radiusB)) ∧
             let stepR := p.amplitude ^ (blockExponent r / 4096)
             let scales := fun i : Fin (depth r) ↦ stepR ^ i.val
             (∀ t : Fin (depth r),
               OwnerLayerNormalBoundAt.{u, u, w} (k := k) (par r) (ord r) stress L α
                 (rowFee r) (inverseFee r) (freq r) (right r) (feeOwner r) (solution r)
                 (initialOwner r) (gradeOwner r) (c r) (atom r t) (count r) (cap r) site) ∧
             ((∀ t : Fin (depth r),
                 PreparedBandRoomsAt (k := k) (N₀ := N₀ r) μ_ang K_ang (par r) t stress
                   (gradeGrid r t.succ) (q_mom r) (degree r t) (ord r) (count r) (arityCap r)
                   (cap r) (overlap r) (c r) (spatial r t) (R₀ r t) (floor_w r t) (angular r t)
                   (Rad r t) (cutCost r t) (rowFee r) (inverseFee r) (cutFee r) (freq r) (right r)
                   (feeOwner r) (solution r) (initialOwner r) (gradeOwner r) site) →
               ∃ T : Fin (depth r + 1) → Tensor, ∃ family : Fin (depth r) → PhysicalBand n M,
                 T 0 = site.demand ∧
                 (∀ t : Fin (depth r), RetainedMeasuredBandAt (k := k) (ℓ := ℓ r) (S := S)
                   (par r) t (count r) (cap r) (atom r t) site (family t)) ∧
                 (∀ t : Fin (depth r),
                   T t.succ = renormalize ((family t).defect site (T t.castSucc)) stepR) ∧
                 let U := PhysicalBand.total family scales
                 ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : MixedPhysicalWeight Key n M),
                   Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
                     r (m r) (rates r) (compactPhysicalBook (costBook r)) U V Z (0 : Fin 2).castSucc))) := by
  obtain ⟨I, atlas, cut, collar, L, α, reserve, hL, hα, hres, atWin⟩ :=
    original_metric_band_mean_dichotomy hn g stress dual basis
  refine ⟨I, atlas, cut, collar, L, α, reserve, hL, hα, hres, ?_⟩
  intro _ win guard hg hguard order sourceOrder m needGrid rates raw fraction K_q fee_q ε hslot
    depth N₀ costBook par gradeGrid ord Q
  obtain ⟨blocks, prices, sourceObs, atReq⟩ :=
    atWin win guard hg hguard order sourceOrder m needGrid rates raw fraction
      (fun _ _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ le_rfl) K_q fee_q ε hslot
  refine ⟨blocks, prices, sourceObs, ?_⟩
  intro ℓ count arityCap q_mom cap overlap hMomOrd c hc degree hLong hSuff
    floor_w R₀ angular spatial Rad cutCost hFloorPos hR0NN hRadNN hCutNN
    needOwner moments rowFee inverseFee cutFee freq right ni feeOwner solution initialOwner
    nf ns startOwner gradeOwner hiOwner lowOwner many initialBand
  have hInitNN : ∀ r (t : Fin (depth r)), 0 ≤ initialBand r t := fun r t ↦ by
    dsimp only [initialBand]
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte]
      exact le_max_left _ _
    · simp only [ht, ↓reduceIte]
      exact zero_le_one
  choose mass total atom limitJoint hMassOne hTotalNN hAtomNN _ _ hPrep hAtGate using fun r : ℕ ↦
    prepaid_joint_layer_band_mean_and_owner_gate (k := k) (stage := r) (m := m r) (q := q) (ℓ := ℓ r)
      μ_ang K_ang hKcompact hKconvex hKinside stress dual basis atlas win (rates r) (raw r)
      (fraction r) (needGrid r) (count r) (arityCap r) (q_mom r) (cap r) (overlap r) (hMomOrd r)
      (c r) (hc r) (degree r) (hLong r) (hSuff r) (initialBand r) (floor_w r) (R₀ r) (angular r)
      (spatial r) (Rad r) (cutCost r) (hInitNN r) (hFloorPos r) (hR0NN r) (hRadNN r) (hCutNN r)
      (ord r) (needOwner r) (moments r) (le_max_right _ _) L α (rowFee r) (inverseFee r) (cutFee r)
      (freq r) (right r) hα (ni r) (feeOwner r) (solution r) (initialOwner r) (nf r) (ns r)
      (startOwner r) (gradeOwner r) (hiOwner r) (lowOwner r) (many r)
  refine ⟨mass, total, atom, hMassOne, hTotalNN, hAtomNN, hPrep, ?_⟩
  intro request common req pos
  let gated : ℕ → ℝ := fun r ↦ min (request r) (limitJoint r : ℝ)
  have hgatedPos : ∀ r, 0 < gated r := fun r ↦ lt_min (req r) (limitJoint r).property
  obtain ⟨request', common', req', pos', hreq'_gated, hreq'_entry, hreq'_compact, hcomm'_le, atSlope⟩ :=
    atReq gated common hgatedPos pos
  refine ⟨request', common', req', pos',
    fun r ↦ (hreq'_gated r).trans (min_le_left _ _), hreq'_entry, hreq'_compact, hcomm'_le, ?_⟩
  intro μ_s hμ hμ₁ upper hupper
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, hDich⟩ := atSlope μ_s hμ hμ₁ upper hupper
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, ?_⟩
  rcases hDich with hWitness | hFailed
  · exact Or.inl hWitness
  · right
    intro β paid h spec start σ c_ctr phase tune
    obtain ⟨hs, first, W, adjusted, hadj, hret, hW, hP, hMove, hRest⟩ := hFailed c_ctr phase tune
    refine ⟨hs, first, W, adjusted, hadj, hret, hW, hP, hMove, ?_⟩
    intro clipped capExit sys trace eligible
    obtain ⟨hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj, hampGated, hampEntry,
      hampCompact, hampComm, hampH, hnoSolve, hmin, hAllExp, hAllWidths, hGridForcing, hMetricVal,
      hCorrOrder, hJetAndMean⟩ := hRest
    have hampReq : p.amplitude ≤ request r := hampGated.trans (min_le_left _ _)
    have hampLimitJoint : p.amplitude ≤ (limitJoint r : ℝ) := hampGated.trans (min_le_right _ _)
    obtain ⟨hOwners, hBandRun⟩ :=
      hAtGate r c_ctr s hs blocks.block g Fstar smooth μ_s guard hμ hμ₁ p phase tune
        (Q r) hCorrOrder (le_max_left _ _) helig.2.1 (prices r).2.1 hampLimitJoint (fun _ ↦ le_rfl)
    exact ⟨hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj, hampReq, hampEntry,
      hampCompact, hampComm, hampH, hnoSolve, hmin, hAllExp, hAllWidths, hGridForcing, hMetricVal,
      hCorrOrder, hJetAndMean.1, hOwners, hBandRun⟩

end CriticalEmbedding.Endpoint
end
