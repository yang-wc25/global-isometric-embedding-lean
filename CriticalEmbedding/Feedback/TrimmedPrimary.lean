import CriticalEmbedding.Feedback.PrimaryCounting

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

section RegisteredForwardGrid

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

section SharpPrimaryJoin
open Set Filter Function Convergence Correction.IntegerCarriers
open scoped Topology Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

/-- The mesh bound is only needed on the part of each chart that actually
meets its amplitude support. The number of rooms here is computed from the
given partition. No estimate on that number is assumed. -/
theorem ReachedGaussianPartition.registered_trimmed_exact_tags [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (B : Set M) (center : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      ∀ j, |(center (owner i.val) - site.chart (owner i.val) x) j| ≤ (step:ℝ)) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    let room := E₀.chargedGridRoom R order step atoms
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (scale : Fin U.weight.count → ℝ),
    (∀ a, (src a).source = (geometryAt a).1 ∧ (src a).center = (geometryAt a).2.1 ∧
      (src a).frequency = (geometryAt a).2.2 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(geometryAt a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ a, U.weight.realField a = scale a • (src a).onManifold (src a).nativeReal) →
    (∀ a, U.weight.imagField a = scale a • (src a).onManifold (src a).nativeImag) →
    let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ x ∈ B, x ∈ tsupport (E₀.amplitude R i)
    let num := kept.card*sheets*angles
    let T := site.amplitude^(-(P.β+P.β))
    (U.occupiedLetters B).card ≤ (U.occupiedModes B).card ∧
      ((U.occupiedModes B).card:ℝ) ≤ (num:ℝ)*(9*T)^n := by
  classical
  intro d U room geometryAt src scale tagged re im kept num T
  have hT : 1 ≤ T := registered_primary_amplitude site.positive site.small P.beta_pos.le
  have home (a) : (src a).source = owner (room a).val := (tagged a).1
  have live (a) : (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) :=
    (tagged a).2.2.2.1
  have basic := E₀.registered_primary_count R P sheets angles order 3 w bumps
    sheetCap step spacing atoms angleCap src home live (fun a => by
      intro y hy j
      simpa only [NNReal.coe_ofNat] using (tagged a).2.2.2.2 y hy j)
  let tags := physicalMaterialOverlap (n:=n) M L*sheets*angles
  have each (b z) (hz : z ∈ site.obs b) :
      ((activeIntegerPacketModes site.chart (fun a => (src a).source)
        (fun a => (src a).body) b z).card:ℝ) ≤ (tags:ℝ)*(9*T)^n := by
    refine (basic b z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ n)
      (Nat.cast_nonneg _))
    · have tp := zero_lt_one.trans_le hT
      change 0 ≤ 2*((3:ℝ≥0):ℝ)*T+3
      positivity
    · change 2*((3:ℝ≥0):ℝ)*T+3 ≤ 9*T
      rw [NNReal.coe_ofNat]
      linarith only [hT]
  let cover : MixedPrimaryCover site U := {
    source := fun a => (src a).source
    body := fun a => (src a).body
    primary := fun a => .inl a.val
    label := fun _ => Or.inl rfl
    closed := fun a => (src a).closedBody
    realBody := by
      intro a
      rw [re a]
      exact (tsupport_smul_subset_right (fun _ : M => scale a) _).trans (src a).real_spec.2.1
    imagBody := by
      intro a
      rw [im a]
      exact (tsupport_smul_subset_right (fun _ : M => scale a) _).trans (src a).imag_spec.2.1
    countRate := (primaryGridCountRate n tags 2 2).coefficient
    loss := (primaryGridCountRate n tags 2 2).loss*⟨P.β,P.beta_pos.le⟩
    count := fun b z hz => (each b z hz).trans_eq
      (registered_primary_count_price (n:=n) site.positive P.beta_pos.le tags) }
  have letters := U.occupiedLetters_bound cover.hasLetterOrder B
  rw [Nat.mul_one] at letters
  refine ⟨letters,?_⟩
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin layout).symm
  let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let angle := fun a => (enum a).2.2
  let sites (i : ↥E₀.labels) := physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  let idx := fun a => -(pick a).2.val
  have inj : Injective (fun a => (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have scaled : (d:ℝ)*(3/site.amplitude^P.β) = (step:ℝ)*(3*T) := by
    rw [spacing]
    change Real.sqrt site.δ * (3/site.amplitude^P.β) =
      Real.sqrt site.δ * site.amplitude^P.β * (3 * site.amplitude^(-(P.β+P.β)))
    rw [show -(P.β+P.β) = (-P.β)+(-P.β) by ring,Real.rpow_add site.positive,
      Real.rpow_neg site.positive.le]
    field_simp [(Real.rpow_pos_of_pos site.positive P.β).ne'] <;> ring
  refine le_trans ?_ (registered_primary_count_price (n:=n) site.positive P.beta_pos.le num).symm.le
  refine cover.occupied_price_on_trimmed_region B room (fun _ => 0)
    (fun i => center (owner i.val)) (fun _ => step) idx
    (fun a => (pick a).1.val) (fun a => (angle a).val) inj
    kept kept.card sheets angles le_rfl ?_
    (fun a => (pick a).1.isLt.trans_le (sheetCap _))
    (fun a => (angle a).isLt.trans_le (angleCap _ _)) P.β P.beta_pos.le ?_ ?_
  · intro a y hy hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(src a).chart.symm y,hit,live a ⟨y,hy,rfl⟩⟩
  · intro a y hy j
    change |(y - nativeGridCenter (0:X) step (idx a)) j| ≤ (step:ℝ)*(3*T)
    have grid : (geometryAt a).2.1 = nativeGridCenter (0:X) step (idx a) :=
      physicalLatticeSite_original step (pick a).2.val
    rw [← grid]
    exact ((tagged a).2.2.2.2 y hy j).trans_eq scaled
  · intro a y hy hit j
    have seen := spread (room a) ((src a).chart.symm y) hit (live a ⟨y,hy,rfl⟩) j
    have chartEq : site.chart (owner (room a).val) ((src a).chart.symm y) = y := by
      rw [← home a]
      exact (src a).chart.right_inv ((src a).target hy)
    rw [chartEq] at seen
    simpa only [mul_one] using seen

#print axioms ReachedGaussianPartition.registered_trimmed_exact_tags

private theorem registered_primary_probe_exists (d : ℕ) :
    ∃ Q : Finset (CriticalEmbedding.E d), ∀ y, dist y 0 ≤ 5 → ∃ q ∈ Q, dist y q < 1 := by
  let O := fun y : CriticalEmbedding.E d => Metric.ball y 1
  obtain ⟨Q,hQ⟩ := (isCompact_closedBall (0 : CriticalEmbedding.E d) 5).elim_finite_subcover
    O (fun _ => Metric.isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y,Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨Q,?_⟩
  intro y hy
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hQ (Metric.mem_closedBall.mpr hy))
  obtain ⟨mem,seen⟩ := mem_iUnion.mp hq
  exact ⟨q,mem,Metric.mem_ball.mp seen⟩

/-- Chosen in the unit model before any partition, amplitude or flight. -/
noncomputable def registeredPrimaryProbeCount (d : ℕ) : ℕ :=
  (registered_primary_probe_exists d).choose.card

/-- A room meeting B has its center within 5w of the observation in its own
chart. One of a fixed finite collection of test points lies on its plateau.
Use the actual pointwise overlap at each test point separately. -/
theorem ReachedGaussianPartition.registered_trimmed_room_bound
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (B : Set M) (center : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      dist (center (owner i.val)) (site.chart (owner i.val) x) ≤ (w:ℝ)) :
    (Finset.univ.filter fun i : ↥E₀.labels => ∃ x ∈ B, x ∈ tsupport (E₀.amplitude R i)).card ≤
      Fintype.card L * registeredPrimaryProbeCount n * physicalMaterialOverlap (n:=n) M L := by
  classical
  obtain ⟨hw,_,buffer,_,overlap,supportEq,_⟩ := bumps
  let bump := fun i : ↥E₀.labels => materialPhysicalBump
    (site.chart (owner i.val)) (R i.val).center w
  let Q := (registered_primary_probe_exists n).choose
  let I := (Finset.univ : Finset L) ×ˢ Q
  let probe (t : L × X) := (site.chart t.1).symm (center t.1 + (w:ℝ) • t.2)
  let atProbe (t : L × X) := Finset.univ.filter fun i : ↥E₀.labels => probe t ∈ tsupport (bump i)
  let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ x ∈ B, x ∈ tsupport (E₀.amplitude R i)
  let H := physicalMaterialOverlap (n:=n) M L
  have all : kept ⊆ I.biUnion atProbe := by
    intro i hi
    obtain ⟨_,x,hx,live⟩ := Finset.mem_filter.mp hi
    let a := owner i.val
    let e := site.chart a
    let v := (R i.val).center
    have buf : Metric.closedBall v (4*(w:ℝ)) ⊆ e.target := (buffer i).trans inter_subset_right
    have here : x ∈ tsupport (bump i) := by
      have eq : tsupport (E₀.amplitude R i) = tsupport (bump i) :=
        (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq i)
      exact eq ▸ live
    have close : dist (e x) v ≤ 4*(w:ℝ) :=
      (materialPhysicalBump_support_read e v w buf here).2
    have five : dist (center a) v ≤ 5*(w:ℝ) := by
      refine (dist_triangle (center a) (e x) v).trans ?_
      exact (add_le_add (spread i x hx live) close).trans_eq (by ring)
    let y := (w:ℝ)⁻¹ • (v-center a)
    have hy : dist y 0 ≤ 5 := by
      dsimp only [y]
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos w.property,
        inv_mul_eq_div,← dist_eq_norm,dist_comm]
      exact (div_le_iff₀ w.property).mpr five
    obtain ⟨q,mem,nearby⟩ := (registered_primary_probe_exists n).choose_spec y hy
    let z := center a + (w:ℝ) • q
    have back : (w:ℝ) • y = v-center a := by
      dsimp only [y]
      rw [smul_smul,mul_inv_cancel₀ w.property.ne',one_smul]
    have diff : z-v = (w:ℝ) • (q-y) := by
      rw [smul_sub,back]
      dsimp only [z]
      abel
    have localDist : dist z v ≤ (w:ℝ) := by
      rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,abs_of_pos w.property,
        ← dist_eq_norm,dist_comm]
      exact (mul_le_mul_of_nonneg_left nearby.le w.property.le).trans_eq (mul_one _)
    have target : z ∈ e.target := buf (Metric.mem_closedBall.mpr
      (localDist.trans (by linarith only [w.property])))
    have paid : bump i (probe (a,q)) = 1 := by
      change materialPhysicalBump e v w (e.symm z) = 1
      apply materialPhysicalBump_one e v w (e.map_target target)
      rw [e.right_inv target]
      exact localDist.trans (by linarith only [w.property])
    refine Finset.mem_biUnion.mpr ⟨(a,q),Finset.mem_product.mpr ⟨Finset.mem_univ _,mem⟩,?_⟩
    have nz : bump i (probe (a,q)) ≠ 0 := fun hx₀ => one_ne_zero (paid.symm.trans hx₀)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra off
    exact nz (image_eq_zero_of_notMem_tsupport off)
  calc
    kept.card ≤ (I.biUnion atProbe).card := Finset.card_le_card all
    _ ≤ ∑ t ∈ I, (atProbe t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ I, H := Finset.sum_le_sum (fun t _ => overlap (probe t))
    _ = Fintype.card L * registeredPrimaryProbeCount n * H := by
      rw [Finset.sum_const,nsmul_eq_mul]
      dsimp only [I]
      rw [Finset.card_product,Finset.card_univ] <;> rfl

#print axioms ReachedGaussianPartition.registered_trimmed_room_bound


/-- This count is fixed once the atlas and the sheet bound are known.
The term 1 covers the original chart, and the probes cover the return
regions. The spatial price still uses the original two-parameter rate. -/
def registeredReturnCount (n : ℕ) (M L : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [Fintype L] (sheets : ℕ) : ℕ :=
  ((1 + Fintype.card L * registeredPrimaryProbeCount n) * 2^n) *
    physicalMaterialOverlap (n:=n) M L * sheets

theorem registered_radius_three_payment {n : ℕ} {T : ℝ} (ht : 0 ≤ T)
    {base slots count : ℕ} (hc : 2^n * base ≤ count) :
    ((base*slots:ℕ):ℝ)*(2*((3:ℝ≥0):ℝ)*T+3)^n ≤
      ((count*slots:ℕ):ℝ)*(2*((2:ℝ≥0):ℝ)*T+5)^n := by
  let B := 2*((2:ℝ≥0):ℝ)*T+5
  have pos : 0 ≤ B := by dsimp only [B]; positivity
  have sub : 2*((3:ℝ≥0):ℝ)*T+3 ≤ 2*B := by
    dsimp only [B]
    norm_num
    <;> linarith only [ht]
  calc
    _ ≤ ((base*slots:ℕ):ℝ)*(2*B)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sub _) (Nat.cast_nonneg _)
    _ = ((2^n * base * slots : ℕ):ℝ)*B^n := by
      rw [mul_pow]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right slots hc)
      (pow_nonneg pos n)

theorem registeredReturnCount_bounds (n : ℕ) (M L : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [Fintype L] (sheets : ℕ) :
    2^n*(physicalMaterialOverlap (n:=n) M L*sheets) ≤ registeredReturnCount n M L sheets ∧
    Fintype.card L*registeredPrimaryProbeCount n*physicalMaterialOverlap (n:=n) M L*sheets ≤
      registeredReturnCount n M L sheets := by
  let B := Fintype.card L * registeredPrimaryProbeCount n
  let «D» := physicalMaterialOverlap (n:=n) M L*sheets
  have one : 1 ≤ (2:ℕ)^n := Nat.succ_le_of_lt (by positivity)
  have a : 2^n ≤ (1+B)*2^n := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^n) (show 1 ≤ 1+B by omega)
  have b : B ≤ (1+B)*2^n := (show B ≤ 1+B by omega).trans
    (by simpa only [mul_one] using Nat.mul_le_mul_left (1+B) one)
  simpa only [«D»,B,registeredReturnCount,Nat.mul_assoc] using
    And.intro (Nat.mul_le_mul_right «D» a) (Nat.mul_le_mul_right «D» b)

theorem ReachedGaussianPartition.registered_primary_charged_count [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles) :
    let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms j.1 j.2).count
    let enum := (Fintype.equivFin layout).symm
    let room := fun a => (enum a).1.1
    let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a => physicalLatticeSite (step:ℝ) (pick a).2.val
    let num := registeredReturnCount n M L sheets*angles
    ∀ src : Fin (Fintype.card layout) → FixedGaussianMaterial site,
    (∀ a, (src a).source = owner (room a).val) →
    (∀ a, (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a))) →
    (∀ a, ∀ y ∈ (src a).body, ∀ j, |(y-center a) j| ≤ Real.sqrt site.δ*(((3:ℝ≥0):ℝ)/site.amplitude^P.β)) →
    ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) b z).card:ℝ)
        ≤ (num:ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(P.β+P.β))+5)^n := by
  intro layout enum room pick center num src home held tight b z hz
  have paid := E₀.registered_primary_count R P sheets angles order 3 w bumps
    sheetCap step spacing atoms angleCap src home held tight b z hz
  exact paid.trans (registered_radius_three_payment (n:=n) (slots:=angles)
    (T:=site.amplitude^(-(P.β+P.β)))
    (Real.rpow_nonneg site.positive.le _) (registeredReturnCount_bounds n M L sheets).1)

#print axioms registeredReturnCount
#print axioms registeredReturnCount_bounds
#print axioms ReachedGaussianPartition.registered_primary_charged_count

/-- Pay the fresh lattice at the observed width. The site may carry
the fourth tensor as demand. Only its reference, charts and amplitude
enter the homogeneous estimate. The label of every returned node stays
in the secondary register. -/
theorem ReachedGaussianPartition.registered_secondary_exit_prices [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (m depth steps : ℕ) (buffer : Pos) (radius freq shape err : ℝ≥0) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let W := secondarySiteLatticeWeight atoms prim (fun _ => site.δ)
    let room := E₀.chargedGridRoom R order step atoms
    let address := E₀.chargedGridPhaseData R order step d atoms
    let H₀ := quarticFeedbackOrder m depth
    let tags := registeredReturnCount n M L sheets*angles
    let A := spatialPrimaryTotalPrice n tags 1 2 radius
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ shape) → (∀ a, ‖(raw a).frequency‖ ≤ freq) →
      site.δ*((d:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.δ*((d:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      A*(packetTransitionPrice (site.transition H₀) H₀*spatialPrimaryNativePrice H₀ freq shape)*
        site.amplitude^(3/160:ℝ) ≤ 11 →
      A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
        site.amplitude^(3/160:ℝ) ≤ 11 →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 11 11) := by
  intro d W room address H₀ tags A src t width located intensity raw profile frequency gain projection ρ re im move last
  have reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160 := by
    have loss := P.determinant_loss
    unfold physicalFeedbackMargin at loss
    unfold spatialPrimaryLoss
    linarith only [loss,P.eta_pos,blockExponent_le stage]
  have sq : (d:ℝ)^2 = site.δ := Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
  have smallD : (d:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg)).trans_eq Real.sqrt_one
  have count := E₀.registered_primary_charged_count R P sheets angles order w bumps sheetCap
    step spacing atoms angleCap src (fun a => (located a).1) (fun a => (located a).2.1)
    (fun a y hy j => by simpa only [NNReal.coe_ofNat] using (located a).2.2 y hy j)
  have charged (i) (x) (hx : x ∈ (src i).body) (u v : X) :
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((src i).spatialSite.sourceProjection site.reference site.σ u v)
          ((((src i).width:ℝ)^2*(((src i).width:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖)) := by
    rw [width i,sq]
    exact projection i x hx u v
  obtain ⟨row,reconstructed,regular,jet⟩ :=
    Endpoint.charged_rows_of_local_projection_jets src m steps buffer err charged
  let flat : GlobalSamplingPrimary (Fin W.weight.count) n M :=
    ⟨W.weight.realField,W.weight.imagField,W.weight.realSmooth,fun a => by
      rw [im a]
      exact contMDiff_const.smul (src a).imag_spec.1⟩
  let cells := fixedLabelCells W.weight.count
  let law₀ := primaryAtomicLaw (fun _ : Fin W.weight.count ↦ (1:ℝ))
  have unitMass : cells.weight law₀ = (fun _ ↦ 1) :=
    funext fun j ↦ primaryAtomicLaw_cell_weight (fun _ : Fin W.weight.count ↦ (1:ℝ)) (fun _ ↦ zero_le_one) j
  have identity (Q : GlobalSamplingPrimary (Fin W.weight.count) n M) :
      cells.positions law₀ id Q = Q := by
    cases Q with
    | mk r₀ i₀ sr si =>
      simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,
        GlobalSamplingPrimary.reweight,unitMass,id_eq,Real.sqrt_one,one_smul]
  let waves := fun _ : Fin W.weight.count ↦ site.δ
  let paid : SampledPrimaryCosts cells law₀ id flat waves site m depth 11 11 := by
    have same : waves = fun a ↦ ((src a).width:ℝ)^2 := by
      funext a
      rw [width a,sq] <;> rfl
    rw [same]
    refine registeredPrimaryCostsAt site src t law₀ flat 11 m depth steps P.β P.β
      P.beta_pos.le P.beta_pos.le reserve tags 2 radius freq shape err intensity count raw profile
      frequency (fun i => (congrArg Subtype.val (width i)).le.trans smallD)
      (fun i => sq.ge.trans (congrArg (fun u : Pos => (u:ℝ)^2) (width i)).symm.le)
      buffer ?_ row reconstructed regular jet ?_ ?_ move last
    · intro a
      change ((src a).width:ℝ)^2*(((src a).width:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ)
      rw [width a,sq]
      exact gain
    · intro a
      exact (congrArg (fun Q : GlobalSamplingPrimary (Fin W.weight.count) n M ↦ Q.realPosition a)
        (identity flat)).trans ((re a).trans (smul_smul _ _ _).symm)
    · intro a
      exact (congrArg (fun Q : GlobalSamplingPrimary (Fin W.weight.count) n M ↦ Q.imagPosition a)
        (identity flat)).trans ((im a).trans (smul_smul _ _ _).symm)
  let primary := paid.components cells law₀ id flat waves
  have same : W.weight = primary.selected.weight :=
    congrArg MixedPhysicalWeight.weight (Endpoint.charged_site_primary_selected
      atoms prim (fun _ => site.δ) site m depth 11 11 paid).1
  obtain ⟨out,hout,paidAt⟩ := QuarticComponentSolve.exists_weight primary.componentSolve
  have eq : out = W.weight := (show out = primary.selected.weight from hout).trans same.symm
  subst out
  exact ⟨rfl,rfl,paidAt⟩

#print axioms ReachedGaussianPartition.registered_secondary_exit_prices

/-- The local projection can be priced directly at the square of the
original amplitude. The auxiliary divisor only normalizes the rows and
does not change the grid, its width or any field. -/
theorem ReachedGaussianPartition.registered_secondary_exit_at_square [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (m depth : ℕ) (radius freq shape err : ℝ≥0) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let W := secondarySiteLatticeWeight atoms prim (fun _ => site.δ)
    let room := E₀.chargedGridRoom R order step atoms
    let address := E₀.chargedGridPhaseData R order step d atoms
    let H₀ := quarticFeedbackOrder m depth
    let tags := registeredReturnCount n M L sheets*angles
    let A := spatialPrimaryTotalPrice n tags 1 2 radius
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ shape) → (∀ a, ‖(raw a).frequency‖ ≤ freq) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((err:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      A*(packetTransitionPrice (site.transition H₀) H₀*spatialPrimaryNativePrice H₀ freq shape)*
        site.amplitude^(3/160:ℝ) ≤ 11 →
      A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
        site.amplitude^(3/160:ℝ) ≤ 11 →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 11 11) := by
  intro d W room address H₀ tags A src t width located intensity raw profile frequency projection ρ re im move last
  have hδ : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsq : 0 < site.amplitude^(2:ℝ) := Real.rpow_pos_of_pos site.positive _
  let buffer : Pos := ⟨site.δ*(d:ℝ)/site.amplitude^(2:ℝ),div_pos (mul_pos hδ d.property) hsq⟩
  have gain : site.δ*((d:ℝ)/buffer)^1 = site.amplitude^(2:ℝ) := by
    rw [pow_one,← mul_div_assoc]
    apply (div_eq_iff buffer.property.ne').2
    change site.δ*(d:ℝ) = site.amplitude^(2:ℝ)*(site.δ*(d:ℝ)/site.amplitude^(2:ℝ))
    rw [mul_comm (site.amplitude^(2:ℝ)),div_mul_cancel₀ _ hsq.ne']
  refine E₀.registered_secondary_exit_prices R P sheets angles order w bumps sheetCap step spacing
    atoms angleCap prim m depth 1 buffer radius freq shape err src t width located intensity raw
    profile frequency gain.le ?_ re im move last
  intro i x hx u v
  rw [gain]
  exact projection i x hx u v

#print axioms ReachedGaussianPartition.registered_secondary_exit_at_square

/-- The dimension and chart factors are kept in the announced price.
All returns use the given cells and their existing support windows. -/
theorem ReachedGaussianPartition.registered_trimmed_one_mesh [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (within : Real.sqrt site.δ ≤ (w:ℝ)) (B : Set M) (center : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      dist (center (owner i.val)) (site.chart (owner i.val) x) ≤ (step:ℝ)) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    let room := E₀.chargedGridRoom R order step atoms
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (scale : Fin U.weight.count → ℝ),
    (∀ a, (src a).source = (geometryAt a).1 ∧ (src a).center = (geometryAt a).2.1 ∧
      (src a).frequency = (geometryAt a).2.2 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(geometryAt a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ a, U.weight.realField a = scale a • (src a).onManifold (src a).nativeReal) →
    (∀ a, U.weight.imagField a = scale a • (src a).onManifold (src a).nativeImag) →
    let num := registeredReturnCount n M L sheets*angles
    let T := site.amplitude^(-(P.β+P.β))
    let K := ⌊(num:ℝ)*(9*T)^n⌋₊
    let rate := primaryGridCountRate n num 2 2
    (K:ℝ) ≤ (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss*⟨P.β,P.beta_pos.le⟩:ℝ≥0):ℝ)) ∧
      (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
  classical
  intro d U room geometryAt src scale tagged re im num T K rate
  have tp : 0 < T := Real.rpow_pos_of_pos site.positive _
  have stepLe : (step:ℝ) ≤ (w:ℝ) := by
    rw [spacing]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.rpow_le_one site.positive.le site.small P.beta_pos.le)).trans within
  have coords (i : ↥E₀.labels) (x : M) (hx : x ∈ B) (hit : x ∈ tsupport (E₀.amplitude R i))
      (j : Fin n) : |(center (owner i.val) - site.chart (owner i.val) x) j| ≤ (step:ℝ) := by
    have sub := spread i x hx hit
    rw [dist_eq_norm] at sub
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le
      (center (owner i.val) - site.chart (owner i.val) x) j).trans sub
  have pack := E₀.registered_trimmed_room_bound R w bumps B center
    (fun i x hx hit => (spread i x hx hit).trans stepLe)
  obtain ⟨letters,actual⟩ := E₀.registered_trimmed_exact_tags R P sheets angles order w bumps
    sheetCap step spacing atoms angleCap prim B center coords src scale tagged re im
  have paid : (U.occupiedModes B).card ≤ K := by
    apply Nat.le_floor
    refine actual.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have funded := (Nat.mul_le_mul_right sheets pack).trans (registeredReturnCount_bounds n M L sheets).2
    exact_mod_cast Nat.mul_le_mul_right angles funded
  refine ⟨?_,paid,letters.trans paid⟩
  exact (Nat.floor_le (by positivity : 0 ≤ (num:ℝ)*(9*T)^n)).trans_eq
    (registered_primary_count_price (n:=n) site.positive P.beta_pos.le num)

/-- Sum the observation radius and the two transfer distances before
calling the preceding result on the twice enlarged source region. -/
theorem registered_two_return_distances {Cut : Type*} (cells w₂ w₃ : Cut → Set M)
    (c : Cut) (x : M) («D» : M → M → ℝ)
    (tri : ∀ x y z, «D» x z ≤ «D» x y + «D» y z) (r d₂ d₃ : ℝ)
    (nn₂ : 0 ≤ d₂) (nn₃ : 0 ≤ d₃)
    (first : ∀ y ∈ cells c, «D» x y ≤ r)
    (link₂ : ∀ a, ∀ u ∈ w₂ a, ∀ v ∈ cells a, «D» u v ≤ d₂)
    (link₃ : ∀ a, ∀ u ∈ w₃ a, ∀ v ∈ cells a, «D» u v ≤ d₃) :
    ∀ y ∈ returnSourceRegion cells w₂ (returnSourceRegion cells w₃ (cells c)),
      «D» x y ≤ r+d₃+d₂ :=
  returnSourceRegion_distance cells w₂ «D» tri x _ (r+d₃) d₂ nn₂
    (returnSourceRegion_distance cells w₃ «D» tri x _ r d₃ nn₃ first link₃) link₂

/-- A diameter bound only compares points on the parts of B actually
seen in a common chart. Empty charts need no chosen physical point. -/
theorem ReachedGaussianPartition.registered_trimmed_centers_of_diameter
    (B : Set M) (step : Pos)
    (diameter : ∀ i j : ↥E₀.labels, owner i.val = owner j.val →
      ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      ∀ y ∈ B, y ∈ tsupport (E₀.amplitude R j) →
      dist (site.chart (owner i.val) x) (site.chart (owner j.val) y) ≤ (step:ℝ)) :
    ∃ center : L → X, ∀ i : ↥E₀.labels, ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      dist (center (owner i.val)) (site.chart (owner i.val) x) ≤ (step:ℝ) := by
  classical
  have each (l : L) : ∃ z : X, ∀ i : ↥E₀.labels, l = owner i.val →
      ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
        dist z (site.chart (owner i.val) x) ≤ (step:ℝ) := by
    by_cases live : ∃ i : ↥E₀.labels, l = owner i.val ∧ ∃ x ∈ B, x ∈ tsupport (E₀.amplitude R i)
    · obtain ⟨i,hi,x,hx,h⟩ := live
      exact ⟨site.chart (owner i.val) x,fun j hj => diameter i j (hi.symm.trans hj) x hx h⟩
    · exact ⟨0,fun i hi x hx h => False.elim (live ⟨i,hi,x,hx,h⟩)⟩
  choose center good using each
  exact ⟨center,fun i => good (owner i.val) i rfl⟩

#print axioms ReachedGaussianPartition.registered_trimmed_centers_of_diameter
#print axioms ReachedGaussianPartition.registered_trimmed_one_mesh
#print axioms registered_two_return_distances
/-- Use the same trimmed positions for the primary solve, the observed
velocity and subsequent room counts. The coefficient of the grid count
is fixed before any observation or return window is chosen. -/
theorem ReachedGaussianPartition.registered_primary_with_return_prices [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (within : Real.sqrt site.δ ≤ (w:ℝ))
    (m : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape freq err : ℝ≥0)
    (reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160)
    (other : Key → M → ℝ) (later : Key → ℝ) :
    let count := registeredReturnCount n M L sheets
    let slots := angles
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms geometry stage m count slots
      det dv power pre mass intensity shape freq)
    let depth := nativeGridFeedbackDepth n stage
    let H := quarticFeedbackOrder m depth
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    let room := E₀.chargedGridRoom R order step atoms
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (t : Fin U.weight.count → ℝ) (steps : ℕ) (buffer : Pos),
    (∀ i, (src i).width = d) →
    (∀ a, (src a).source = (geometryAt a).1 ∧ (src a).center = (geometryAt a).2.1 ∧
      (src a).frequency = (geometryAt a).2.2 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(geometryAt a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ i, t i ≤ ((mass*intensity:ℝ≥0):ℝ)^2) →
    ∀ raw : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
      ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
      ((src i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) H,
    (∀ i, (raw i).profile ≤ shape) → (∀ i, ‖(raw i).frequency‖ ≤ freq) →
    (d:ℝ)^2*((d:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ) →
    (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((src i).spatialSite.sourceProjection site.reference site.σ u v)
          (((d:ℝ)^2*((d:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖))) →
    let ρ := fun i => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) →
    (∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) →
    let A := spatialPrimaryTotalPrice n (count*slots) 1 2 (mass*intensity)
    A*(packetTransitionPrice (site.transition H) H*spatialPrimaryNativePrice H freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    let phase := chargedPhaseRegister src other
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases phase wave
    ((∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) ∧
    U.weight.mean = 0 ∧ (∀ i, U.label i = Finsupp.single (.inl i.val) 1) ∧
    ∃ cover : MixedPrimaryCover installed U,
      cover.countRate ≤ cost.primaryCount.coefficient ∧
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) ∧
      (∀ i, cover.source i = (src i).source) ∧ (∀ i, cover.body i = (src i).body) ∧
      ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*P.β) →
      ∀ o z, z ∈ site.obs o →
        let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
          cost.primary (P.β+P.η) 0 z) ∧
    ∀ B : Set M, (∀ i j : ↥E₀.labels, owner i.val = owner j.val →
      ∀ x ∈ B, x ∈ tsupport (E₀.amplitude R i) →
      ∀ y ∈ B, y ∈ tsupport (E₀.amplitude R j) →
      dist (site.chart (owner i.val) x) (site.chart (owner j.val) y) ≤ (step:ℝ)) →
      ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
          site.amplitude^(-((cost.primaryCount.loss:ℝ)*(P.β+P.η))) ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
  intro count slots geometry cost depth H d U room geometryAt src t steps buffer width tagged
    intensityCap raw profile frequency gain projection ρ re im A move last phase wave installed
  constructor
  · refine registered_primary_purchase site atoms prim P fine m count slots det dv power pre
      mass intensity shape freq err reserve other later src src t steps buffer width
      (fun a => ⟨rfl,rfl,rfl,Set.Subset.rfl⟩) intensityCap ?_ raw profile frequency gain projection
      re im move last
    exact E₀.registered_primary_charged_count R P sheets angles order w bumps sheetCap step
      spacing atoms angleCap src (fun a => (tagged a).1) (fun a => (tagged a).2.2.2.1)
      (fun a y hy j => by simpa only [NNReal.coe_ofNat] using (tagged a).2.2.2.2 y hy j)
  intro B diameter
  obtain ⟨center,spread⟩ := E₀.registered_trimmed_centers_of_diameter R B step diameter
  obtain ⟨paid,obs,letters⟩ := E₀.registered_trimmed_one_mesh R P sheets angles order w bumps
    sheetCap step spacing atoms angleCap prim within B center spread src ρ tagged re im
  refine ⟨_,paid.trans ?_,obs,letters⟩
  let base := primaryGridCountRate n (count*slots) 2 2
  have widen : base.loss ≤ cost.primaryCount.loss := by
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dv) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  have loss : ((base.loss*⟨P.β,P.beta_pos.le⟩ : ℝ≥0):ℝ) ≤
      (cost.primaryCount.loss:ℝ)*(P.β+P.η) := by
    have bound (b : ℝ≥0) : ((base.loss*b:ℝ≥0):ℝ) = (base.loss:ℝ)*(b:ℝ) := by
      simp only [NNReal.coe_mul]
    exact (bound ⟨P.β,P.beta_pos.le⟩).le.trans
      (mul_le_mul (show (base.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ) from widen)
        (le_add_of_nonneg_right P.eta_pos.le) P.beta_pos.le cost.primaryCount.loss.property)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg loss))
    cost.primaryCount.coefficient.property

#print axioms ReachedGaussianPartition.registered_primary_with_return_prices

section RegisteredMeshRatios
open Convergence Convergence.Smoothing
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

/-- The fine lattice step times the return scale is exactly the coarse mesh. -/
theorem registered_step_mul_return_scale {r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h : ℝ} (hp : 0 < h) :
    Real.sqrt (h^(blockExponent r + 2*P.β)) * h^P.β * h^(-(P.β+P.β)) =
      Real.sqrt (h^(blockExponent r)) := by
  have pos : 0 < h^P.β := Real.rpow_pos_of_pos hp _
  have square : h^(2*P.β) = (h^P.β)^2 := by
    rw [two_mul,Real.rpow_add hp,sq]
  have inverse : h^(-(P.β+P.β)) = ((h^P.β)^2)⁻¹ := by
    rw [Real.rpow_neg hp.le,Real.rpow_add hp,sq]
  rw [Real.rpow_add hp,square,Real.sqrt_mul (Real.rpow_nonneg hp.le _),
    Real.sqrt_sq pos.le,inverse]
  rw [mul_assoc (Real.sqrt (h^(blockExponent r))) (h^P.β) (h^P.β),
    ← sq (h^P.β),mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 pos.ne'),mul_one]

/-- Put a coarse displacement in the units used by the lattice count. -/
theorem registered_step_mul_scaled_return {r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h step : ℝ} (hp : 0 < h)
    (spacing : step = Real.sqrt (h^(blockExponent r + 2*P.β)) * h^P.β) (C : ℝ) :
    step * (C * h^(-(P.β+P.β))) = C * Real.sqrt (h^(blockExponent r)) := by
  rw [mul_left_comm step C,spacing,registered_step_mul_return_scale P hp]

theorem registered_site_step_mul_scaled_return {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (fine : site.exponent = blockExponent r + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ * site.amplitude^P.β) (C : ℝ) :
    (step:ℝ) * (C * site.amplitude^(-(P.β+P.β))) =
      C * Real.sqrt (site.amplitude^(blockExponent r)) := by
  refine registered_step_mul_scaled_return P site.positive ?_ C
  change (step:ℝ) = Real.sqrt (site.amplitude^site.exponent) * site.amplitude^P.β at spacing
  rwa [fine] at spacing

/-- Round the complete chart displacement coefficient once, before the
height, the stage and the set of occupied rooms are selected. -/
noncomputable def registeredAtlasMeshPrice (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) : ℕ :=
  let cmp := original_charged_chart_displacement_near atlas geometry
  ⌈cmp.choose_spec.2.choose * (2*((n:ℝ)+1))⌉₊

theorem registered_atlas_mesh_price_spec (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) :
    let cmp := original_charged_chart_displacement_near atlas geometry
    let A := cmp.choose_spec.2.choose
    let C := registeredAtlasMeshPrice atlas geometry
    1 ≤ A ∧ A * (2*((n:ℝ)+1)) ≤ (C:ℝ) ∧ (C:ℝ) < A * (2*((n:ℝ)+1)) + 1 := by
  intro cmp A C
  have large : 1 ≤ A := cmp.choose_spec.2.choose_spec.1
  have nn : 0 ≤ A := zero_le_one.trans large
  exact ⟨large,Nat.le_ceil _,Nat.ceil_lt_add_one (by positivity : 0 ≤ A * (2*((n:ℝ)+1)))⟩

/-- The original collar pays for the unrounded displacement. The integer
coefficient bounds the same displacement in units of the fine step. -/
theorem registered_radial_mesh_price (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) {r : ℕ} (P : PhysicalFeedbackParameters n r)
    {spectral detPrice : Pos} {h : ℝ} (hp : 0 < h)
    (paid : OriginalChargedRadialMeshAt atlas geometry P spectral detPrice h hp)
    {step : ℝ} (spacing : step = Real.sqrt (h^(blockExponent r + 2*P.β)) * h^P.β) :
    let cmp := original_charged_chart_displacement_near atlas geometry
    let A := cmp.choose_spec.2.choose
    let mesh := Real.sqrt (h^(blockExponent r))
    let width := 33*h^(blockExponent r/2-blockExponent r/640)/128
    let C := registeredAtlasMeshPrice atlas geometry
    let T := h^(-(P.β+P.β))
    (2*((n:ℝ)+1))*mesh ≤ cmp.choose ∧
      A*((2*((n:ℝ)+1))*mesh) ≤ 4*width ∧
      A*((2*((n:ℝ)+1))*mesh) ≤ step*((C:ℝ)*T) := by
  intro cmp A mesh width C T
  refine ⟨paid.2.1,paid.2.2.1,?_⟩
  calc
    _ = (A*(2*((n:ℝ)+1)))*mesh := (mul_assoc _ _ _).symm
    _ ≤ (C:ℝ)*mesh := mul_le_mul_of_nonneg_right
      (registered_atlas_mesh_price_spec atlas geometry).2.1 (Real.sqrt_nonneg _)
    _ = _ := (registered_step_mul_scaled_return P hp spacing (C:ℝ)).symm

/-- Compare the observed and owner displacements with the same atlas
constant, preserving the owner window estimate and the integer price. -/
theorem registered_radial_owner_distance (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) {r : ℕ} (P : PhysicalFeedbackParameters n r)
    {spectral detPrice : Pos} {h : ℝ} (hp : 0 < h)
    (paid : OriginalChargedRadialMeshAt atlas geometry P spectral detPrice h hp)
    {step : ℝ} (spacing : step = Real.sqrt (h^(blockExponent r + 2*P.β)) * h^P.β)
    (centers : L → CriticalEmbedding.E n) (s : Pos) (small : (s:ℝ) ≤ 1)
    (o i : L) (p x y : M) :
    let ob := atlas.nativeCharts centers s o
    let own := atlas.nativeCharts centers s i
    let mesh := Real.sqrt (h^(blockExponent r))
    let width := 33*h^(blockExponent r/2-blockExponent r/640)/128
    let C := registeredAtlasMeshPrice atlas geometry
    p ∈ geometry.window i → x ∈ geometry.window o → y ∈ ob.source → p ∈ ob.source →
    dist (ob x) (ob p) ≤ (2*((n:ℝ)+1))*mesh →
    dist (ob y) (ob p) ≤ (2*((n:ℝ)+1))*mesh →
    y ∈ own.source ∧ dist (own y) (own p) ≤ 4*width ∧
      dist (own y) (own p) ≤ step*((C:ℝ)*h^(-(P.β+P.β))) := by
  intro ob own mesh width C pin xin yin seen first second
  let cmp := original_charged_chart_displacement_near atlas geometry
  let A := cmp.choose_spec.2.choose
  have large : 1 ≤ A := cmp.choose_spec.2.choose_spec.1
  have compare : ChargedAtlasComparisonNear atlas geometry cmp.choose A :=
    cmp.choose_spec.2.choose_spec.2
  obtain ⟨collar,fit,cost⟩ := registered_radial_mesh_price atlas geometry P hp paid spacing
  obtain ⟨inside,move⟩ := compare centers s o i p x y pin xin yin seen
    ((mul_le_of_le_one_left dist_nonneg small).trans (first.trans collar))
    ((mul_le_of_le_one_left dist_nonneg small).trans (second.trans collar))
  have bound := move.trans (mul_le_mul_of_nonneg_left second (zero_le_one.trans large))
  exact ⟨inside,bound.trans fit,bound.trans cost⟩

#print axioms registered_step_mul_return_scale
#print axioms registered_step_mul_scaled_return
#print axioms registered_site_step_mul_scaled_return
#print axioms registered_atlas_mesh_price_spec
#print axioms registered_radial_mesh_price
#print axioms registered_radial_owner_distance
end RegisteredMeshRatios

end SharpPrimaryJoin
end RegisteredForwardGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
