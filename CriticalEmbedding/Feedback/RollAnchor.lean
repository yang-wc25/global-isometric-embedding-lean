import CriticalEmbedding.Feedback.RollMass
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
section RegisteredMixedCenterPlacement
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
  (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
    (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
  (Eᵣ : ReachedGaussianPartition Rᵣ)
section OriginalMixedMomentCost
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}

open Filter
variable [DecidableEq L]
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false

/-- Select the entire rule at once. The bad sets are events in the original
common source, so no independence hypothesis on angular readings is needed. -/
theorem registered_roll_stratum_table {m degree slots : ℕ} {arity : Fin m → ℕ}
    {reserve : ℝ} (positive : 0 < reserve)
    (strata : RadialMomentStrata arity degree slots reserve)
    {I : Type*} [Fintype I] (ratio : I → radialMomentBody arity → ℝ)
    (gap price : I → ℝ)
    (paid : ∀ i, (radialMomentHaar arity).real (spectralFailure (ratio i) (gap i)) ≤ price i)
    (small : (∑ i, price i) < reserve) :
    ∃ packet : RadialFixedMomentPacket arity degree slots,
      ∀ i j, SpectralSeparated (ratio i (packet.rule.node j)) (gap i) := by
  letI : IsFiniteMeasure (radialMomentHaar arity) := (compactMaterialHaar_spec _ _
    (isCompact_univ_pi (fun l => nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity l))))).1
  let bad := fun i => spectralFailure (ratio i) (gap i)
  have cost : (radialMomentHaar arity).real (⋃ i, bad i) < reserve :=
    ((measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun i _ => paid i))).trans_lt small
  obtain ⟨U,mass,build⟩ := strata
  have hit (j : Fin slots) : ∃ t ∈ U j, t ∉ ⋃ i, bad i := by
    by_contra miss
    have sub : U j ⊆ ⋃ i, bad i := fun t ht => Classical.byContradiction fun h => miss ⟨t,ht,h⟩
    have lower : reserve ≤ (radialMomentHaar arity).real (U j) := by
      rw [measureReal_def]
      simpa only [ENNReal.toReal_ofReal positive.le] using
        ENNReal.toReal_mono (measure_ne_top (radialMomentHaar arity) (U j)) (mass j).2
    exact (not_lt.mpr (lower.trans (measureReal_mono sub))) cost
  choose node inside safe using hit
  obtain ⟨packet,points⟩ := build node inside
  refine ⟨packet,fun i j => ?_⟩
  rw [points]
  exact spectralSeparated_of_not_failure (fun h => safe j (Set.mem_iUnion.mpr ⟨i,h⟩))

/-- Near an anchor only the low denominators inherit its gap. A separate
bound at the actual site pays the remaining denominators. -/
theorem registered_roll_gap_transport {x y gap : ℝ}
    (anchor : SpectralSeparated x gap) (q : ℕ) (hq : 0 < q)
    (closeness : 2*(q:ℝ)^3*|x-y| ≤ gap) (p : ℤ) :
    (gap/2)/(q:ℝ)^2 ≤ |(q:ℝ)*y-(p:ℝ)| := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have close : (q:ℝ)*|x-y| ≤ (gap/2)/(q:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (q:ℝ)^2)).mpr
    linarith only [closeness]
  have split : (q:ℝ)*x-(p:ℝ) = (q:ℝ)*(x-y)+((q:ℝ)*y-(p:ℝ)) := by ring
  have large := anchor q hq p
  rw [split] at large
  have alt := large.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos hp] at alt
  have double : gap/(q:ℝ)^2 = 2*((gap/2)/(q:ℝ)^2) := by ring
  linarith only [close,double,alt]

/-- The cardinal loss at actual sites is absorbed into a polynomial
denominator loss. In particular this estimate is uniform in the grid size. -/
theorem registered_roll_gap_power {x y gap : ℝ} (gp : 0 ≤ gap)
    (N d : ℕ) (anchor : SpectralSeparated x gap)
    (actual : SpectralSeparated y (gap/(N+1:ℝ)))
    (overlap : ∀ q : ℕ, 0 < q → 2*(q:ℝ)^3*|x-y| ≤ gap ∨ (N+1:ℝ) ≤ (q:ℝ)^d)
    (q : ℕ) (hq : 0 < q) (p : ℤ) :
    (gap/2)/(q:ℝ)^(d+2) ≤ |(q:ℝ)*y-(p:ℝ)| := by
  have one : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp := zero_lt_one.trans_le one
  rw [pow_add,div_mul_eq_div_div]
  rcases overlap q hq with closeness | large
  · apply le_trans _ (registered_roll_gap_transport anchor q hq closeness p)
    exact div_le_div_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ one)) (by positivity)
  · apply le_trans _ (actual q hq p)
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (half_le_self gp) (by positivity)).trans
        (div_le_div_of_nonneg_left gp (by positivity) large)) (by positivity)

#print axioms registered_roll_stratum_table
#print axioms registered_roll_gap_power

/-- Split the event budget between the room centre and the finite set
of physical lattice sites. The reserve is independent of their count. -/
theorem registered_roll_room_table {m degree slots sheets : ℕ} {arity : Fin m → ℕ}
    {reserve : ℝ} (positive : 0 < reserve)
    (strata : RadialMomentStrata arity degree slots reserve)
    (counted : m ≤ sheets) {V : Type*} [Fintype V]
    (ratio : Fin m → Option V → radialMomentBody arity → ℝ)
    {gap C : ℝ} (nn : 0 ≤ C) (small : (sheets:ℝ)*(2*C) < reserve)
    (paid : ∀ j v, (radialMomentHaar arity).real (spectralFailure (ratio j v)
      (gap / v.elim 1 (fun _ => (Fintype.card V:ℝ)+1))) ≤
      C / v.elim 1 (fun _ => (Fintype.card V:ℝ)+1)) :
    ∃ packet : RadialFixedMomentPacket arity degree slots,
      ∀ j k, SpectralSeparated (ratio j none (packet.rule.node k)) gap ∧
        ∀ v, SpectralSeparated (ratio j (some v) (packet.rule.node k))
          (gap/((Fintype.card V:ℝ)+1)) := by
  let den : Option V → ℝ := fun v => v.elim 1 (fun _ => (Fintype.card V:ℝ)+1)
  have cap : (∑ t : Fin m × Option V, C / den t.2) < reserve := by
    rw [Fintype.sum_prod_type]
    apply lt_of_le_of_lt _ small
    have one : (∑ v : Option V, C / den v) ≤ 2*C := by
      rw [Fintype.sum_option]
      simp only [den,Option.elim,div_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have extra : (Fintype.card V:ℝ) * (C / ((Fintype.card V:ℝ)+1)) ≤ C := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < (Fintype.card V:ℝ)+1)).mpr
        nlinarith only [nn]
      linarith only [extra]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      mul_le_mul (Nat.cast_le.mpr counted) one
        (Finset.sum_nonneg (fun v _ => div_nonneg nn (by cases v <;> simp [den] <;> positivity)))
        (by positivity : 0 ≤ (sheets:ℝ))
  obtain ⟨packet,good⟩ := registered_roll_stratum_table positive strata
    (fun t : Fin m × Option V => ratio t.1 t.2) (fun t => gap / den t.2)
    (fun t => C / den t.2) (fun t => paid t.1 t.2) cap
  exact ⟨packet,fun j k => ⟨by simpa only [den,Option.elim,div_one] using good (j,none) k,
    fun v => good (j,some v) k⟩⟩

#print axioms registered_roll_room_table

variable (fullBank : cbk.Anchors δ₁ δpos δsmall)

/-- An anchor and every site of the same room use the same exact moment
rule. Only the site bounds lose the cardinal factor. The threshold is
bought before the room, its actual arities and the physical lattice. -/
theorem OriginalTerminalTemplates.Anchors.registered_roll_table_advance
    (sheets stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (reserve : ℝ) (positive : 0 < reserve) :
    ∃ threshold : ℝ, 0 < threshold ∧
    ∀ {a : ℝ}, 0 < a → a ≤ 1 → a ≤ threshold →
    ∀ {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M}
      {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met
        (nativeRadialLaws (ordinaryLaw i)) (nativeRadialBodies (ordinaryBody i))
        (r*a^par.β) xm},
      OriginalRadialRoomTrace (δ₁:=δ₁) fullBank R true → R.packet.count ≤ sheets →
      ∀ (arity : Fin R.packet.count → ℕ) (layout : R.packet.arity = fun j => arity j + 1)
        {degree slots : ℕ}, RadialMomentStrata arity degree slots reserve →
      ∀ {V : Type} [Fintype V] (c : V → X), (∀ v, c v ∈ R.packet.window) →
      let gap := a^(par.β + blockExponent stage/8192)
      let key := fun j => R.packet.key j ∘ radialMomentCommonRead R.packet.sheet R.packet.arity arity layout
      ∃ packet : RadialFixedMomentPacket arity degree slots,
        ∀ j k, SpectralSeparated (R.packet.fieldRatio j R.center (key j (packet.rule.node k))) gap ∧
          ∀ v, SpectralSeparated (R.packet.fieldRatio j (c v) (key j (packet.rule.node k)))
            (gap/((Fintype.card V:ℝ)+1)) := by
  obtain ⟨fee,one,upper⟩ := finite_radial_sheet_masses sheets fullBank.momentArityBound
  let θ₀ := blockExponent stage/8192
  have ht : 0 < θ₀ := div_pos (blockExponent_pos stage) (by norm_num)
  have rp : 0 < r := δpos.trans_le δsmall
  let price := fee*(fullBank.ordinaryRatioBudget/r)
  have quota := zero_le_one.trans fullBank.ordinaryRatioBudget_spec.1
  have nn : 0 ≤ price := mul_nonneg (zero_le_one.trans one) (div_nonneg quota rp.le)
  let total := (sheets:ℝ)*(2*price)
  have tn : 0 ≤ total := by unfold total; positivity
  have tp : 0 < total+1 := by positivity
  refine ⟨(reserve/(total+1))^θ₀⁻¹,Real.rpow_pos_of_pos (div_pos positive tp) _,?_⟩
  intro a ap small entry i site xm R trace counted arity layout degree slots strata V inst c inside gap key
  let C := price*a^θ₀
  have pow := Real.rpow_pos_of_pos ap θ₀
  have cheap : (sheets:ℝ)*(2*C) < reserve := by
    have bill := Real.rpow_le_rpow ap.le entry ht.le
    rw [Real.rpow_inv_rpow (div_pos positive tp).le ht.ne'] at bill
    have bound := (le_div_iff₀ tp).mp bill
    change a^θ₀*(total+1) ≤ reserve at bound
    change (sheets:ℝ)*(2*(price*a^θ₀)) < reserve
    unfold total at bound
    linarith only [bound,pow]
  have old := OriginalRadialRoomTrace.to_unregistered (anchors:=fullBank) trace
  have widths (j) : arity j ≤ fullBank.momentArityBound := by
    have actual := OriginalRadialRoomTrace.arity_le (anchors:=fullBank) old j
    rw [layout] at actual
    exact Nat.le_of_succ_le_succ actual
  let point : Option V → X := fun v => v.elim R.center c
  have mem (v) : point v ∈ R.packet.window := by
    cases v with
    | none => exact R.subset (Metric.mem_ball_self R.positive)
    | some u => exact inside u
  refine registered_roll_room_table positive strata counted (V:=V)
    (fun j v => R.packet.fieldRatio j (point v) ∘ key j) (gap:=gap)
    (mul_nonneg nn pow.le) cheap ?_
  intro j v
  let den := v.elim (1:ℝ) (fun _ => (Fintype.card V:ℝ)+1)
  have big : 1 ≤ den := by cases v <;> simp [den]
  have dp := zero_lt_one.trans_le big
  have gp : 0 < gap := Real.rpow_pos_of_pos ap _
  have g1 : gap ≤ 1 := Real.rpow_le_one ap.le small (add_pos par.beta_pos ht).le
  let bad := spectralFailure (R.packet.fieldRatio j (point v)) (gap/den)
  have localCost := trace.ordinary_sheet_price (anchors:=fullBank) (fun _ _ => inferInstance)
    (fun _ l => nativeSamplingUnitBall_compact l) j (point v) (mem v) (gap/den)
    (div_pos gp dp).le (div_le_self gp.le big |>.trans g1)
  have projected := material_radial_moment_event_price R.packet.sheet R.packet.arity arity layout j bad
  change (radialMomentHaar arity).real (key j ⁻¹' bad) ≤ C/den
  have pay := projected.trans (mul_le_mul_of_nonneg_left localCost ENNReal.toReal_nonneg)
  have nonneg := div_nonneg (mul_nonneg quota (div_pos gp dp).le)
    (mul_pos rp (Real.rpow_pos_of_pos ap par.β)).le
  apply (pay.trans (mul_le_mul_of_nonneg_right (upper arity counted widths j).1 nonneg)).trans_eq
  dsimp only [C,price,gap,θ₀]
  rw [Real.rpow_add ap]
  field_simp [rp.ne',dp.ne',(Real.rpow_pos_of_pos ap par.β).ne'] <;> ring

#print axioms OriginalTerminalTemplates.Anchors.registered_roll_table_advance

local notation "Pos" => {t : ℝ // 0 < t}

/-- Freeze one rule per labelled fourth room before applying the grid
consumer. Even a label with no sites has a genuine selected anchor. -/
theorem OriginalTerminalTemplates.Anchors.registered_roll_grid_tables
    (sheets stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (reserve : ℝ) (positive : 0 < reserve) :
    ∃ threshold : ℝ, 0 < threshold ∧
    ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude ≤ threshold →
    ∀ (own : M → L) (R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (own x) j₀ met
      (nativeRadialLaws (ordinaryLaw (own x))) (nativeRadialBodies (ordinaryBody (own x)))
      (r*site.amplitude^par.β) x),
      (∀ x, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true) →
      (∀ x, (R x).packet.count ≤ sheets) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)
      (w step : Pos) (fit : ∀ x, 32*(w:ℝ) ≤ (R x).radius),
    let F := fun x => (R x).fourthCell stage T reg w (fit x)
    ∀ (E₀ : ReachedGaussianPartition F) (degree slots : ℕ)
      (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1),
      (∀ i, RadialMomentStrata (arity i) degree slots reserve) →
    let grid := fun i : ↥E₀.labels => physicalLatticeSites
      (closedBall (F i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step
    let gap := site.amplitude^(par.β + blockExponent stage/8192)
    let key := fun (i : ↥E₀.labels) j => (R i.val).packet.key j ∘ radialMomentCommonRead
      (R i.val).packet.sheet (R i.val).packet.arity (arity i) (layout i)
    ∃ table : ∀ i, RadialFixedMomentPacket (arity i) degree slots,
      ∀ (i : ↥E₀.labels) j k,
        let P := (R i.val).packet
        let t := key i j ((table i).rule.node k)
        SpectralSeparated (P.fieldRatio j (R i.val).center t) gap ∧
          ∀ v : ↥(grid i), SpectralSeparated (P.fieldRatio j (physicalLatticeSite (step:ℝ) v.val) t)
            (gap/((Fintype.card ↥(grid i):ℝ)+1)) := by
  obtain ⟨threshold,tp,select⟩ := fullBank.registered_roll_table_advance sheets stage par reserve positive
  refine ⟨threshold,tp,?_⟩
  intro site entry own R trace count T reg w step fit F E₀ degree slots arity layout strata grid gap key
  have mem (i : ↥E₀.labels) (v : ↥(grid i)) :
      physicalLatticeSite (step:ℝ) v.val ∈ (R i.val).packet.window := by
    apply (F i.val).subset
    apply ((E₀.buffer i.val).2 ?_).1
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp v.property
  have pick (i : ↥E₀.labels) := select site.positive site.small entry (trace i.val)
    (count i.val) (arity i) (layout i) (strata i)
    (fun v : ↥(grid i) => physicalLatticeSite (step:ℝ) v.val) (mem i)
  choose table separated using pick
  exact ⟨table,separated⟩

#print axioms OriginalTerminalTemplates.Anchors.registered_roll_grid_tables

/-- The physical count is paid by one extra power beyond the spatial
dimension. Only the scalar displacement is tested in the low modes. -/
theorem registered_roll_lattice_gap (center : X) (R₀ : ℝ) (hr : 0 ≤ R₀)
    (step : Pos) {x y gap : ℝ} (gp : 0 < gap)
    (anchor : SpectralSeparated x gap)
    (actual : SpectralSeparated y
      (gap/((Fintype.card ↥(physicalLatticeSites (closedBall center R₀)
        (isCompact_closedBall _ _) step):ℝ)+1)))
    (motion : 2*(2*(R₀/(step:ℝ))+4)^3*|x-y| ≤ gap)
    (q : ℕ) (hq : 0 < q) (p : ℤ) :
    (gap/2)/(q:ℝ)^(n+1+2) ≤ |(q:ℝ)*y-(p:ℝ)| := by
  refine registered_roll_gap_power gp.le _ (n+1) anchor actual ?_ q hq p
  intro j hj
  let T := 2*(R₀/(step:ℝ))+3
  have rn := div_nonneg hr step.property.le
  have big : 1 ≤ T := by dsimp only [T]; linarith only [rn]
  have tn := zero_le_one.trans big
  by_cases close : (j:ℝ) ≤ 2*(R₀/(step:ℝ))+4
  · exact Or.inl ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg j) close 3)
        (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)).trans motion)
  right
  have far : T+1 ≤ (j:ℝ) := by dsimp only [T]; linarith only [not_le.mp close]
  have size := registered_angle_grid_count center R₀ hr step
  rw [Fintype.card_coe]
  apply (add_le_add size (le_refl (1:ℝ))).trans
  change T^n+1 ≤ (j:ℝ)^(n+1)
  calc
    _ ≤ T^n*(T+1) := by
      have power : (1:ℝ) ≤ T^n := one_le_pow₀ big
      nlinarith only [power,big]
    _ ≤ (j:ℝ)^n*(j:ℝ) := mul_le_mul
      (pow_le_pow_left₀ tn ((le_add_of_nonneg_right zero_le_one).trans far) n) far
      (by positivity) (by positivity)
    _ = _ := (pow_succ _ _).symm

/-- The chosen gap is the physical mesh divided by the coarse width.
For a fourth label the displacement test is therefore independent of the
number of sites and requires four powers of that exact gap. -/
theorem registered_roll_lattice_motion {R₀ w gap x y : ℝ} (step : Pos)
    (rn : 0 ≤ R₀) (width : R₀ ≤ 16*w) (wp : 0 < w)
    (gp : 0 < gap) (one : gap ≤ 1) (mesh : (step:ℝ) = w*gap)
    (slow : 2*36^3*|x-y| ≤ gap^4) :
    2*(2*(R₀/(step:ℝ))+4)^3*|x-y| ≤ gap := by
  have bound : (2*(R₀/(step:ℝ))+4)*gap ≤ 36 := by
    rw [add_mul,mul_assoc,mesh,show R₀/(w*gap)*gap = R₀/w by
      rw [div_mul_eq_div_div,div_mul_cancel₀ _ gp.ne']]
    have rate := (div_le_iff₀ wp).mpr width
    linarith only [one,rate]
  have pos := step.property
  apply le_of_mul_le_mul_right _ (pow_pos gp 3)
  calc
    _ = 2*((2*(R₀/(step:ℝ))+4)*gap)^3*|x-y| := by ring
    _ ≤ 2*36^3*|x-y| := by gcongr
    _ ≤ gap^4 := slow
    _ = _ := by ring

#print axioms registered_roll_lattice_gap
#print axioms registered_roll_lattice_motion

end OriginalMixedMomentCost
end RegisteredMixedCenterPlacement
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
