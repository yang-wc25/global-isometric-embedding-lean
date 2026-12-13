import CriticalEmbedding.Feedback.OrdinarySlotError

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
section RegisteredPhysicalSlotSolve
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances
open scoped TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]

section RegisteredKernelProjection

/-- Pay the operator before the test, ball or harmonic width is chosen.
Only the positive derivatives of the material row and its original right
inverse enter this price. -/
theorem MaterialHaarRoom.registered_projection_price
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (c : X) (hc : c ∈ P.window)
    {J ord : ℕ} {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set X, IsOpen U → U ⊆ P.window → U ⊆ Z →
      ForcingJet (J+1) (⟨ℓ,ell⟩ : Pos) U U
        (fun z => metricKernelProjection (N₁.metric z) (N₁.row z)) C := by
  let w : Pos := ⟨ℓ,ell⟩
  let G := F₁ ∘ (chart.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
  let B := physicalMaterialShapeRow N₁.stress σ₁ G N₁.frame str
  obtain ⟨Mrow,_,rows⟩ := exists_physical_material_row_jet_price (k := h)
    N₁.stress (J+1) |R₀*Δ| (abs_nonneg _)
  obtain ⟨C,nn,buy⟩ := Endpoint.exists_physical_projection_positive_jet_price
    (n := n) (q := h) (N₁.metric c) (N₁.positive c (P.inDomain hc)) Mrow R_B (J+1)
  refine ⟨C,nn,?_⟩
  intro U op room sample
  have inside : U ⊆ P.window ∩ chart.target :=
    fun _ hz => ⟨room hz,N₁.inside (P.inDomain (room hz))⟩
  have localGeo : PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str U U w 1 (J+1)
      cG G₀ |R₀*Δ| R_B F₀ E₀ := by
    refine ⟨geo.smooth.mono inside,fun z hz => geo.immersion z (inside hz),
      fun z hz => geo.gram z (sample hz),fun i hi z hz => geo.position i (hi.trans order) z (sample hz),
      geo.rowSmooth.mono inside,fun z hz => geo.onto z (inside hz),fun z hz => geo.reading z (inside hz),
      fun z hz => geo.normal z (inside hz),fun i => (geo.components i).mono inside,?_,
      geo.frameSmooth.mono inside,geo.strengthSmooth.mono inside,fun z hz => geo.inverse z (sample hz),
      fun i hi z hz => geo.frameJets i (hi.trans order) z (sample hz)⟩
    intro i lo hi z hz
    rw [mul_one]
    exact (geo.rows i lo (hi.trans order) z (sample hz)).trans (le_abs_self _)
  have price := rows w U U σ₁ 1 cG G₀ R_B F₀ E₀ G N₁.frame str op Subset.rfl le_rfl localGeo
  have paid := buy w U U B op Subset.rfl localGeo.onto localGeo.rowSmooth price.1 localGeo.inverse
  apply ForcingJet.congr op Subset.rfl paid
  intro z hz
  have row := normalChart_physical_shape N₁ z (P.inDomain (room hz))
    (geo.smooth.contDiffAt ((P.openWindow.inter chart.open_target).mem_nhds (inside hz)))
  simp only [B,G,str,row,metric z (inside hz)]

/-- The displacement is the sum of the variation on the sampled ball
and the measured difference at the anchor. Choosing the solving centre
as anchor makes that second term zero whenever it lies in the ball. -/
theorem registered_projection_on_ball {J : ℕ} {d w : Pos} {C r : ℝ} {u : X}
    {proj : X → S →L[ℝ] S} (paid : ForcingJet (J+1) w (ball u r) (ball u r) proj C)
    (c z : X) (anchor : z ∈ ball u r) (small : (d:ℝ) ≤ 1) :
    let U := ball u r
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let b := max (d:ℝ) (w:ℝ)
    let total := (max 1 (b/(w:ℝ)))^(J+1)*C
    let drift := max ((r+dist u z)/b) ((d:ℝ)/b)*total + ‖proj z-proj c‖
    ForcingJet J d U U proj total ∧
    ForcingJet J d U U (fun y => proj y-proj c) drift ∧
    ForcingJet J d O O (proj ∘ x) total ∧
    ForcingJet J d O O (fun y => proj (x y)-proj c) drift := by
  intro U x O b total drift
  let width : Pos := ⟨b,d.2.trans_le (le_max_left _ _)⟩
  have op : IsOpen U := isOpen_ball
  have fit : (d:ℝ) ≤ width := le_max_left _ _
  have full : ForcingJet (J+1) width U U proj total :=
    paid.change_width (le_refl _) Subset.rfl Subset.rfl
  have test : ForcingJet J d U U proj total := registeredSlotNarrow fit (registered_lower_jet full)
  have radius (y : X) (hy : y ∈ U) : ‖y-z‖ ≤ r+dist u z := by
    rw [← dist_eq_norm]
    exact (dist_triangle y u z).trans (add_le_add (mem_ball.mp hy).le le_rfl)
  have move := Endpoint.centered_variation_jet (width := d) op Subset.rfl (convex_ball u r)
    width fit (Nat.succ_pos J) proj full.smooth total full.budget.2.1
    (fun k _ hk => full.budget.2.2 k hk) z anchor (r+dist u z) radius
  have diff : ForcingJet J d U U (fun y => proj y-proj c) drift := by
    apply ForcingJet.congr op Subset.rfl (ForcingJet.add op Subset.rfl
      (registered_lower_jet move) (ForcingJet.const (proj z-proj c)))
    intro y _
    change proj y-proj c = proj y-proj z+(proj z-proj c)
    abel
  exact ⟨test,diff,registeredKernelPull c small test,registeredKernelPull c small diff⟩

/-- At each fixed test the central projection acts as the identity.
Evaluation uses one continuous linear map on the two operator jets. -/
theorem registered_projection_test {J : ℕ} {d : Pos} {U : Set X} {C D₀ : ℝ}
    {proj : X → S →L[ℝ] S} {c : X} (op : IsOpen U)
    (full : ForcingJet J d U U proj C)
    (diff : ForcingJet J d U U (fun z => proj z-proj c) D₀)
    (q : S) (fixed : proj c q = q) :
    let ev := ContinuousLinearMap.apply ℝ S q
    ForcingJet J d U U (fun z => proj z q) (‖ev‖*C) ∧
      ForcingJet J d U U (fun z => proj z q-q) (‖ev‖*D₀) := by
  intro ev
  refine ⟨ForcingJet.linear op Subset.rfl ev full,?_⟩
  apply ForcingJet.congr op Subset.rfl (ForcingJet.linear op Subset.rfl ev diff)
  intro z _
  change proj z q-q = proj z q-proj c q
  rw [fixed]

/-- Spread the common positive-order allowance over the highest order.
For zero allowance the original scale suffices. -/
def registeredProjectionScale (J : ℕ) (a : ℝ) : ℝ :=
  if a = 0 then 1 else max 1 (|a|⁻¹ ^ (((J+1:ℕ):ℝ)⁻¹))

theorem registeredProjectionScale_spec (J : ℕ) (a : ℝ) :
    1 ≤ registeredProjectionScale J a ∧
    (registeredProjectionScale J a)^(J+1)*|a| ≤ max 1 |a| := by
  unfold registeredProjectionScale
  by_cases zero : a = 0
  · rw [if_pos zero,zero,abs_zero,mul_zero]
    exact ⟨le_rfl,zero_le_one.trans (le_max_left _ _)⟩
  rw [if_neg zero]
  refine ⟨le_max_left _ _,?_⟩
  rcases le_total (|a|⁻¹ ^ (((J+1:ℕ):ℝ)⁻¹)) 1 with h|h
  · rw [max_eq_left h,one_pow,one_mul]
    exact le_max_right _ _
  · have pos : 0 < |a| := abs_pos.mpr zero
    have ne : ((J+1:ℕ):ℝ) ≠ 0 := by positivity
    rw [max_eq_right h,← Real.rpow_mul_natCast (inv_pos.mpr pos).le,
      inv_mul_cancel₀ ne,Real.rpow_one,inv_mul_cancel₀ pos.ne']
    exact le_max_left _ _

theorem registeredProjectionScale_zero (J : ℕ) (R : ℝ) :
    registeredProjectionScale J (R*0) = 1 := by
  rw [mul_zero,registeredProjectionScale,if_pos rfl]

theorem registeredProjectionScale_order_zero (a : ℝ) (ha : a ≠ 0) :
    registeredProjectionScale 0 a = max 1 |a|⁻¹ := by
  rw [registeredProjectionScale,if_neg ha]
  norm_num

theorem registeredProjectionScale_large (J : ℕ) (a : ℝ) (ha : 1 ≤ |a|) :
    registeredProjectionScale J a = 1 := by
  have pos := zero_lt_one.trans_le ha
  have le : |a|⁻¹ ≤ 1 := by simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one ha
  rw [registeredProjectionScale,if_neg (abs_pos.mp pos)]
  exact max_eq_left (Real.rpow_le_one (inv_pos.mpr pos).le le (by positivity))

/-- Enlarge only the clock used by the projection calculation. The
position and frame bounds in this auxiliary geometry are unused by
the positive-order projection price. -/
private theorem registeredProjectionGeometry {J ord : ℕ} {Ω Z : Set X}
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → CriticalEmbedding.E h →L[ℝ] Y}
    {str : X → CriticalEmbedding.E h →L[ℝ] CriticalEmbedding.E h}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) :
    let s := registeredProjectionScale J (R₀*Δ)
    let p := s^(J+1)
    PhysicalSourceRowGeometry j μ G frame str Ω Z (s*ℓ) 1 (J+1)
      cG (p*|G₀|) (max 1 |R₀*Δ|) R_B (p*|F₀|) (p*|E₀|) := by
  intro s p
  obtain ⟨one,cap⟩ := registeredProjectionScale_spec J (R₀*Δ)
  have hs : 0 ≤ s := zero_le_one.trans one
  have pay (i : ℕ) (hi : i ≤ J+1) {v B : ℝ} (hv : 0 ≤ v) (bound : ℓ^i*v ≤ B) :
      (s*ℓ)^i*v ≤ p*|B| := by
    rw [mul_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ one hi) (bound.trans (le_abs_self _))
      (mul_nonneg (pow_nonneg ell.le _) hv) (pow_nonneg hs _)
  refine ⟨geo.smooth,geo.immersion,geo.gram,
    fun i hi z hz => pay i hi (norm_nonneg _) (geo.position i (hi.trans order) z hz),
    geo.rowSmooth,geo.onto,geo.reading,geo.normal,geo.components,?_,
    geo.frameSmooth,geo.strengthSmooth,geo.inverse,?_⟩
  · intro i lo hi z hz
    have orig := geo.rows i lo (hi.trans order) z hz
    rw [← Finset.mul_sum] at orig
    rw [← Finset.mul_sum,mul_one]
    exact (pay i hi (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) orig).trans cap
  · intro i hi z hz
    have orig := geo.frameJets i (hi.trans order) z hz
    exact ⟨pay i hi (norm_nonneg _) orig.1,pay i hi (norm_nonneg _) orig.2⟩

private theorem registeredKernelFromProjection
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (tests : I → (N₁.row c).ker)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    {J ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : tsupport χ ⊆ ball y₀ r)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (cut : ForcingJet (J+1) mesh univ univ χ C) (scale : Pos)
    (scaleOut : Pos → Pos) (ok : ∀ d : Pos, (d:ℝ) ≤ 1 → (scaleOut d:ℝ) ≤ 1)
    (purchase : ∃ F : ℝ, 0 ≤ F ∧ ∀ U : Set X, IsOpen U → U ⊆ P.window → U ⊆ Z →
      ForcingJet (J+1) scale U U (fun z => metricKernelProjection (N₁.metric z) (N₁.row z)) F) :
    ∃ K F : ℝ, 0 ≤ K ∧ 0 ≤ F ∧ ∀ (d : Pos), (d:ℝ) ≤ 1 → ∀ z ∈ ball y₀ r,
    let U := ball y₀ r
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let w := max (d:ℝ) (scale:ℝ)
    let total := (max 1 (w/(scale:ℝ)))^(J+1)*F
    let drift := max ((r+dist y₀ z)/w) ((d:ℝ)/w)*total + ‖proj z-proj c‖
    let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
    let mask := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(J+1)*C
    ForcingJet J d O O (proj ∘ x) total ∧
    ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
    ∀ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
      (input : Fin 2 → SchwartzMap X ℂ)
      (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
      {invFee : ℝ},
    (∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) →
    ∀ {u v gap : ℝ}, 0 ≤ u → 0 ≤ v → 0 < gap →
    (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) →
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ∀ i : I,
    let ev := ContinuousLinearMap.apply ℝ S (tests i).val
    ForcingJet J (scaleOut d) O O (fun y => P.ordinaryDoubleKernelRemainder j c y t (tests i) d A B a b χ)
        (registeredKernelFee N₁.stress ξ β J d ⟨1,zero_lt_one⟩ gate K mask
          (‖ev‖*total) (‖ev‖*drift) cG row sectionFee price gap size) := by
  obtain ⟨V,K,opened,_,cover,inside,hk,buy⟩ :=
    P.registered_offset_extensions j c center t tests J χ compact (held.trans room) geo
  obtain ⟨F,hF,projection⟩ := purchase
  refine ⟨K,F,hk,hF,?_⟩
  intro d small z anchor U proj x O w total drift gate mask
  have op : IsOpen U := isOpen_ball
  obtain ⟨full,diff,actual,changeJet⟩ :=
    registered_projection_on_ball (d := d) (projection U op room sample) c z anchor small
  refine ⟨actual,changeJet,?_⟩
  intro A B a b ids fee hfee input er ei invFee sectionPaid u v gap hu hv pg cost
    field addr ξ β out req size price sectionFee row i ev
  let q := tests i
  have fix : proj c q.val = q.val := metricKernelProjection_of_mem (N₁.metric c) (N₁.row c) q.val q.property
  obtain ⟨test,move⟩ := registered_projection_test op full diff q.val fix
  have restrict {f : X → S} {R : ℝ} (jet : ForcingJet J d U U f R) :
      ForcingJet J d (U ∩ V) (U ∩ V) f R :=
    ⟨jet.smooth.mono inter_subset_left,jet.budget.1.mono inter_subset_left,
      jet.budget.2.1,fun k h y hy => jet.budget.2.2 k h y hy.1⟩
  have gateJet : ForcingJet (J+1) gate (U ∩ V) (U ∩ V) χ mask :=
    cut.change_width le_rfl (subset_univ _) (subset_univ _)
  let one : Pos := ⟨1,zero_lt_one⟩
  obtain ⟨⟨pos⟩,⟨neg⟩⟩ := buy i one le_rfl
  have paid := P.registered_kernel_unit_jet j c t q A B a b χ geo (op.inter opened)
    (inter_subset_right.trans inside) (inter_subset_left.trans sample) order ell hc
    (show (d:ℝ) ≤ one from small) le_rfl (show (d:ℝ) ≤ gate from le_max_left _ _) gateJet hk
    (pos.restrict inter_subset_right) (neg.restrict inter_subset_right)
    ids fee hfee input er ei sectionPaid hu hv pg cost (restrict test) (restrict move)
  exact registeredKernelBuffer (d:=d) P j c t q A B a b χ (op.inter opened)
    (subset_inter held cover) (registered_smaller_width (b:=one) (ok d small) paid)

/-- Buy all fixed tests and both offset projection jets on the original
ball. The certificate is uniform in the harmonic width. The source mask
keeps its own mesh, with the explicit change of width if necessary. -/
theorem MaterialHaarRoom.registered_kernel_on_ball
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (tests : I → (N₁.row c).ker)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    {J ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : tsupport χ ⊆ ball y₀ r)
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (cut : ForcingJet (J+1) mesh univ univ χ C) :
    ∃ K F : ℝ, 0 ≤ K ∧ 0 ≤ F ∧ ∀ (d : Pos), (d:ℝ) ≤ 1 → ∀ z ∈ ball y₀ r,
    let U := ball y₀ r
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let w := max (d:ℝ) ℓ
    let total := (max 1 (w/ℓ))^(J+1)*F
    let drift := max ((r+dist y₀ z)/w) ((d:ℝ)/w)*total + ‖proj z-proj c‖
    let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
    let mask := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(J+1)*C
    ForcingJet J d O O (proj ∘ x) total ∧
    ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
    ∀ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
      (input : Fin 2 → SchwartzMap X ℂ)
      (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
      {invFee : ℝ},
    (∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) →
    ∀ {u v gap : ℝ}, 0 ≤ u → 0 ≤ v → 0 < gap →
    (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) →
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ∀ i : I,
    let ev := ContinuousLinearMap.apply ℝ S (tests i).val
    ForcingJet J d O O (fun y => P.ordinaryDoubleKernelRemainder j c y t (tests i) d A B a b χ)
        (registeredKernelFee N₁.stress ξ β J d ⟨1,zero_lt_one⟩ gate K mask
          (‖ev‖*total) (‖ev‖*drift) cG row sectionFee price gap size) := by
  exact registeredKernelFromProjection P j c center t tests χ compact room sample held geo order ell hc
    cut ⟨ℓ,ell⟩ id (fun _ h => h) (P.registered_projection_price c center metric geo order ell)

/-- The operator and all fixed tests use the enlarged projection clock.
The other geometric and cutoff prices retain their original widths. -/
theorem MaterialHaarRoom.registered_kernel_on_ball_gain
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (tests : I → (N₁.row c).ker)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    {J ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : tsupport χ ⊆ ball y₀ r)
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (cut : ForcingJet (J+1) mesh univ univ χ C) :
    ∃ K F : ℝ, 0 ≤ K ∧ 0 ≤ F ∧ ∀ (d : Pos), (d:ℝ) ≤ 1 → ∀ z ∈ ball y₀ r,
    let U := ball y₀ r
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let clock := registeredProjectionScale J (R₀*Δ)*ℓ
    let w := max (d:ℝ) clock
    let total := (max 1 (w/clock))^(J+1)*F
    let drift := max ((r+dist y₀ z)/w) ((d:ℝ)/w)*total + ‖proj z-proj c‖
    let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
    let mask := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(J+1)*C
    ForcingJet J d O O (proj ∘ x) total ∧
    ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
    ∀ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
      (input : Fin 2 → SchwartzMap X ℂ)
      (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
      {invFee : ℝ},
    (∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) →
    ∀ {u v gap : ℝ}, 0 ≤ u → 0 ≤ v → 0 < gap →
    (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) →
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ∀ i : I,
    let ev := ContinuousLinearMap.apply ℝ S (tests i).val
    ForcingJet J d O O (fun y => P.ordinaryDoubleKernelRemainder j c y t (tests i) d A B a b χ)
        (registeredKernelFee N₁.stress ξ β J d ⟨1,zero_lt_one⟩ gate K mask
          (‖ev‖*total) (‖ev‖*drift) cG row sectionFee price gap size) := by
  have pos : 0 < registeredProjectionScale J (R₀*Δ)*ℓ :=
    mul_pos (zero_lt_one.trans_le (registeredProjectionScale_spec J (R₀*Δ)).1) ell
  have enlarged := registeredProjectionGeometry geo order ell
  exact registeredKernelFromProjection P j c center t tests χ compact room sample held geo order ell hc
    cut ⟨_,pos⟩ id (fun _ h => h) (P.registered_projection_price c center metric enlarged (le_refl (J+1)) pos)

/-- The same prices at full unit width in the affine variable, for reuse
as the next Schwartz input without a second inverse-width charge. -/
theorem MaterialHaarRoom.registered_kernel_on_ball_gain_unit
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (tests : I → (N₁.row c).ker)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    {J ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : tsupport χ ⊆ ball y₀ r)
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (cut : ForcingJet (J+1) mesh univ univ χ C) :
    ∃ K F : ℝ, 0 ≤ K ∧ 0 ≤ F ∧ ∀ (d : Pos), (d:ℝ) ≤ 1 → ∀ z ∈ ball y₀ r,
    let U := ball y₀ r
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let clock := registeredProjectionScale J (R₀*Δ)*ℓ
    let w := max (d:ℝ) clock
    let total := (max 1 (w/clock))^(J+1)*F
    let drift := max ((r+dist y₀ z)/w) ((d:ℝ)/w)*total + ‖proj z-proj c‖
    let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
    let mask := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(J+1)*C
    ForcingJet J d O O (proj ∘ x) total ∧
    ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
    ∀ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
      (input : Fin 2 → SchwartzMap X ℂ)
      (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
      {invFee : ℝ},
    (∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) →
    ∀ {u v gap : ℝ}, 0 ≤ u → 0 ≤ v → 0 < gap →
    (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) →
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ∀ i : I,
    let ev := ContinuousLinearMap.apply ℝ S (tests i).val
    ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => P.ordinaryDoubleKernelRemainder j c y t (tests i) d A B a b χ)
        (registeredKernelFee N₁.stress ξ β J d ⟨1,zero_lt_one⟩ gate K mask
          (‖ev‖*total) (‖ev‖*drift) cG row sectionFee price gap size) := by
  have pos : 0 < registeredProjectionScale J (R₀*Δ)*ℓ :=
    mul_pos (zero_lt_one.trans_le (registeredProjectionScale_spec J (R₀*Δ)).1) ell
  have enlarged := registeredProjectionGeometry geo order ell
  exact registeredKernelFromProjection P j c center t tests χ compact room sample held geo order ell hc
    cut ⟨_,pos⟩ (fun _ => ⟨1,zero_lt_one⟩) (fun _ _ => le_rfl)
      (P.registered_projection_price c center metric enlarged (le_refl (J+1)) pos)

#print axioms MaterialHaarRoom.registered_kernel_on_ball_gain_unit
#print axioms registeredProjectionScale_spec
#print axioms MaterialHaarRoom.registered_kernel_on_ball_gain

#print axioms MaterialHaarRoom.registered_projection_price
#print axioms registered_projection_on_ball
#print axioms registered_projection_test

section RegisteredOldCellProjection
open scoped Classical

/-- The same operator price works on both branches. When the center is
outside the observation ball, subtract the constant test directly. -/
theorem registered_old_cell_projection {J : ℕ} {d w : Pos} {C r : ℝ} {u c : X}
    {proj : X → S →L[ℝ] S}
    (paid : ForcingJet (J+1) w (ball u (2*r)) (ball u (2*r)) proj C)
    (fits : (d:ℝ) ≤ r) (narrow : (d:ℝ) ≤ w) (small : (d:ℝ) ≤ 1)
    (q : S) (fixed : proj c q = q) :
    let U := ball u (2*r)
    let ev := ContinuousLinearMap.apply ℝ S q
    let T := max (‖ev‖*C) ‖q‖
    let shift := T*(if c ∈ U then 4*(r/(w:ℝ)) else 2)
    0 ≤ T ∧ ForcingJet J d U U (fun z => proj z q) T ∧
      ForcingJet J d U U (fun z => proj z q-q) shift := by
  intro U ev T shift
  have rp := d.property.trans_le fits
  have wp := w.property
  have full : ForcingJet J d U U proj C :=
    registeredSlotNarrow narrow (registered_lower_jet paid)
  have test : ForcingJet J d U U (fun z => proj z q) T :=
    (ForcingJet.linear isOpen_ball Subset.rfl ev full).increase (le_max_left _ _)
  refine ⟨(norm_nonneg _).trans (le_max_right _ _),test,?_⟩
  unfold shift
  by_cases inside : c ∈ U
  · rw [if_pos inside]
    obtain ⟨_,diff,_⟩ := registered_projection_on_ball (d:=d) paid c c inside small
    simp only [max_eq_right narrow,div_self w.property.ne',max_self,one_pow,one_mul,
      sub_self,norm_zero,add_zero] at diff
    have distance : dist u c < 2*r := by rw [dist_comm]; exact mem_ball.mp inside
    have low : max ((2*r+dist u c)/(w:ℝ)) ((d:ℝ)/w) ≤ 4*(r/(w:ℝ)) := by
      rw [← mul_div_assoc]
      exact max_le (div_le_div_of_nonneg_right (by linarith only [distance]) w.property.le)
        (div_le_div_of_nonneg_right (by linarith only [fits,rp]) w.property.le)
    have variation := diff.increase (mul_le_mul_of_nonneg_right low paid.budget.2.1)
    have evaluated := (registered_projection_test isOpen_ball full variation q fixed).2
    apply evaluated.increase
    calc
      ‖ev‖*(4*(r/(w:ℝ))*C) = ‖ev‖*C*(4*(r/(w:ℝ))) := by ring
      _ ≤ T*(4*(r/(w:ℝ))) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [if_neg inside, mul_two]
    have constant : ForcingJet J d U U (fun _ => q) T :=
      (ForcingJet.const q).increase (le_max_right _ _)
    exact ForcingJet.sub isOpen_ball Subset.rfl test constant

#print axioms registered_old_cell_projection

set_option maxHeartbeats 6400000 in
/-- Read both evaluated jets from the projection price at the anchor.
The metric is constant on the packet window. The algebraic fixed-point
identity at the solving center only uses membership in its kernel. -/
theorem MaterialHaarRoom.registered_old_cell_basis_jets
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    {J ord : ℕ} {Z : Set X} {u : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (basePoint : X) (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric basePoint)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) (rp : 0 < r)
    (room : ball u (2*r) ⊆ P.window) (sample : ball u (2*r) ⊆ Z) :
    let U := ball u (2*r)
    let proj := fun z => metricKernelProjection (N₁.metric z) (N₁.row z)
    ∃ F : ℝ, 0 ≤ F ∧ ForcingJet (J+1) (⟨ℓ,ell⟩ : Pos) U U proj F ∧
    ∀ (d w : Pos), (d:ℝ) ≤ r → (d:ℝ) ≤ w → (d:ℝ) ≤ 1 →
    ∀ (c : X) {I : Type*} (tests : I → (N₁.row c).ker),
    let C := (max 1 ((w:ℝ)/ℓ))^(J+1)*F
    let T := fun i => max (‖ContinuousLinearMap.apply ℝ S (tests i).val‖*C) ‖(tests i).val‖
    let shift := fun i => T i*(if c ∈ U then 4*(r/(w:ℝ)) else 2)
    (∀ i, 0 ≤ T i) ∧
    (∀ i, ForcingJet J d U U (fun z => proj z (tests i).val) (T i)) ∧
    (∀ i, ForcingJet J d U U (fun z => proj z (tests i).val-(tests i).val) (shift i)) := by
  intro U proj
  have hu : u ∈ P.window := room (mem_ball_self (by positivity))
  have center : u ∈ P.window ∩ chart.target := ⟨hu,N₁.inside (P.inDomain hu)⟩
  have base : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric u :=
    fun z hz => (metric z hz).trans (metric u center).symm
  obtain ⟨F,nn,buy⟩ := P.registered_projection_price u hu base geo order ell
  have paid : ForcingJet (J+1) (⟨ℓ,ell⟩ : Pos) U U proj F := buy U isOpen_ball room sample
  refine ⟨F,nn,paid,?_⟩
  intro d w fits narrow small c I tests C T shift
  have reprice : ForcingJet (J+1) w U U proj C :=
    paid.change_width (v:=w) (le_refl _) Subset.rfl Subset.rfl
  have fixed (i : I) : proj c (tests i).val = (tests i).val :=
    metricKernelProjection_of_mem (N₁.metric c) (N₁.row c) (tests i).val (tests i).property
  have data (i : I) := registered_old_cell_projection (u:=u) (c:=c) (r:=r)
    reprice fits narrow small (tests i).val (fixed i)
  exact ⟨fun i => (data i).1,fun i => (data i).2.1,fun i => (data i).2.2⟩

#print axioms MaterialHaarRoom.registered_old_cell_basis_jets

/-- In the far branch every point of the original support already
lies on the outer annulus for the actual fine width. -/
theorem registered_old_cell_far_offsets {u c : X} {r a β : ℝ} {mesh d : Pos}
    {χ : X → ℝ} (held : tsupport χ ⊆ closedBall u r)
    (outside : c ∉ ball u (2*r)) (hp : 0 < a)
    (fit : (mesh:ℝ) ≤ r) (fine : (d:ℝ) ≤ (mesh:ℝ)*a^β) :
    a^(-β) ≤ r/(d:ℝ) ∧
      ∀ y : X, c+(d:ℝ) • y ∈ tsupport χ → r/(d:ℝ) ≤ ‖y‖ := by
  constructor
  · rw [Real.rpow_neg hp.le,le_div_iff₀ d.property,mul_comm,
      ← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    exact fine.trans (mul_le_mul_of_nonneg_right fit (Real.rpow_nonneg hp.le _))
  · intro y hy
    let x := c+(d:ℝ) • y
    have distX : dist x c = (d:ℝ)*‖y‖ := by
      rw [dist_eq_norm,show x-c = (d:ℝ) • y from add_sub_cancel_left _ _,
        norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
    have upper : dist x u ≤ r := mem_closedBall.mp (held hy)
    have lower : 2*r ≤ dist c u := le_of_not_gt (fun h => outside (mem_ball.mpr h))
    have step := dist_triangle c x u
    rw [dist_comm c x,distX] at step
    rw [div_le_iff₀ d.property,mul_comm]
    linarith only [lower,upper,step]

#print axioms registered_old_cell_far_offsets
end RegisteredOldCellProjection
#print axioms MaterialHaarRoom.registered_kernel_on_ball

theorem registeredAffineWeight {d : Pos} {c z y : X} {r : ℝ}
    (hy : c+(d:ℝ) • y ∈ ball z r) {k K : ℕ} (hk : k ≤ K) :
    ‖y‖^k ≤ (max 1 ((r+dist z c)/(d:ℝ)))^K := by
  have eq : dist (c+(d:ℝ) • y) c = (d:ℝ)*‖y‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos d.2]
  apply (pow_le_pow_left₀ (norm_nonneg y) _ k).trans (pow_le_pow_right₀ (le_max_left _ _) hk)
  apply le_max_of_le_right
  rw [le_div_iff₀ d.2,mul_comm,← eq]
  exact (dist_triangle _ z _).trans (add_le_add (mem_ball.mp hy).le le_rfl)

/-- One fixed-test bill produces a single negative Schwartz source for
all subsequent rectangles. Polynomial weights use the physical support
radius, and derivative orders consume only the unit-width receipt. -/
theorem MaterialHaarRoom.registered_kernel_next_source
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (d : Pos) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    {z : X} {radius : ℝ} (held : tsupport χ ⊆ ball z radius)
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (tests : Fin 2 → (N₁.row c).ker) {J : ℕ} {fee : I → ℝ} :
    let K := (N₁.row c).ker
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' ball z radius
    let Z := x ⁻¹' tsupport χ
    let R := max 1 ((radius+dist z c)/(d:ℝ))
    let rem := fun y q => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ K ℂ (basis.coord i).toContinuousLinearMap
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    (∀ i, ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => rem y (basis i)) (fee i)) →
    ∃ F : SchwartzMap X (K →L[ℝ] ℂ),
      let input := fun j => SchwartzMap.postcompCLM (evaluate j) F
      let u := SchwartzMap.postcompCLM re F
      let v := SchwartzMap.postcompCLM im F
      tsupport (F : X → K →L[ℝ] ℂ) ⊆ Z ∧
      (∀ y q, F y q = -rem y q) ∧
      (∀ i y, input i y = (u y (tests i) : ℂ) + Complex.I * (v y (tests i) : ℂ)) ∧
      (∀ θ : X → ℝ, (∀ w ∈ tsupport χ, θ w = 1) → ∀ y q,
        (θ (x y) : ℂ) * ((u y q : ℂ) + Complex.I * (v y q : ℂ)) = -rem y q) ∧
      ∀ ids : Finset (ℕ × ℕ), ids.sup Prod.snd ≤ J →
        let price := ∑ i, ‖attach i‖ * (R^(ids.sup Prod.fst) * fee i)
        (∀ j, (ids.sup (schwartzSeminormFamily ℂ X ℂ)) (input j) ≤ ‖evaluate j‖ * price) ∧
        (ids.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ K))) u ≤ ‖re‖ * price ∧
        (ids.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ K))) v ≤ ‖im‖ * price := by
  classical
  intro K x O Z R rem attach evaluate re im paid
  let field := P.original j
  let ξ := field.frequency (c,field.offset c+P.samplingRadius • t.val)
  obtain ⟨L,eq⟩ := P.registered_remainder_linear std j c hc t d d.2 A B a b χ reg
    () (fun _ : Unit => fun w => ξ (w-c)) c univ (fun _ _ => Filter.EventuallyEq.rfl)
  have same (q : K) : (fun y => L y q) = fun y => rem y q :=
    funext fun y => eq y (mem_univ y) q
  have globalJet (i : I) : ForcingJet J ⟨1,zero_lt_one⟩ univ univ (fun y => L y (basis i)) (fee i) := by
    rw [same (basis i)]
    have h := registeredKernelBuffer (U:=univ) (w:=⟨1,zero_lt_one⟩) (d:=d)
      P j c t (basis i) A B a b χ isOpen_ball held (paid i)
    simpa only [preimage_univ] using h
  have zero (y : X) (_ : y ∈ (univ : Set X)) (hy : y ∉ Z) (i : I) : L y (basis i) = 0 :=
    (eq y (mem_univ _) _).trans (P.registered_remainder_off j c y t _ d A B a b χ hy)
  have cz : IsCompact Z := registered_harmonic_support_compact c d.2 χ compact
  obtain ⟨F,supp,read,link,gate,prices⟩ := registered_harmonic_next_input isOpen_univ cz
    (subset_univ _) basis tests L (fun i => (globalJet i).smooth) zero
  refine ⟨F,?_⟩
  intro input u v
  refine ⟨supp,fun y q => (read y (mem_univ _) q).trans (congrArg Neg.neg (eq y (mem_univ _) q)),
    link,?_,?_⟩
  · intro θ one y q
    exact (gate (θ ∘ x) (fun w hw => one (x w) hw) y (mem_univ _) q).trans
      (congrArg Neg.neg (eq y (mem_univ _) q))
  · intro ids order price
    have nr : 0 ≤ R := le_max_of_le_left zero_le_one
    apply prices ids (fun i => R^(ids.sup Prod.fst) * fee i)
      (fun i => mul_nonneg (pow_nonneg nr _) (paid i).budget.2.1)
    intro i k l h y hy
    have hl : l ≤ J := (Finset.le_sup (f:=Prod.snd) h).trans order
    have bound := (globalJet i).budget.2.2 l hl y (mem_univ _)
    change (1:ℝ)^l * _ ≤ _ at bound
    rw [one_pow,one_mul] at bound
    exact mul_le_mul (registeredAffineWeight (d:=d) (c:=c) (y:=y) (held hy)
      (Finset.le_sup (f:=Prod.fst) h)) bound (norm_nonneg _) (pow_nonneg nr _)

#print axioms MaterialHaarRoom.registered_kernel_next_source

end RegisteredKernelProjection
end RegisteredPhysicalSlotSolve
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
