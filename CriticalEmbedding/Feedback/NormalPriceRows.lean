import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow
import CriticalEmbedding.Feedback.FirstHermitePosition
import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice

/-! Variation of the true normal reader over an occupied room.
Only first derivatives of the installed frame and the full shape
operator enter the pointwise displacement estimate. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04


private abbrev pointStressMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] pointStressMapNorm pointStressMapSeminorm pointStressMapSpace

private abbrev pointStressMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := pointStressMapNorm A B
  infer_instance

attribute [local instance 2300] pointStressMapOpNorm pointStressMapTopology

private abbrev pointStressDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] pointStressDualSeminorm

private abbrev pointStressFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev pointStressFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pointStressFormNorm pointStressFormSeminorm

private abbrev pointStressFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pointStressFormSpace



local notation "Model" => E n
local notation "Target" => E (criticalDim n)
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
variable {qFrame : ℕ}

/-- The weighted inverse and the three spatial fields refer to this same normal chart on
the whole purchased window. The observation length is free up to twice its radius. -/
def PurchasedNormalRowBounds {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Vg qFrame F e σ) (metric : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (J : ℕ) (room : Set Model) (t rowCost inverseCost : ℝ) : Prop :=
  (∀ z ∈ room, FullMetricRowJetPrice metric (J+513) inverseCost (N.row z)) ∧
    ∀ (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 2*t → ∀ Z ⊆ room,
      WeightedJetBound J v Z N.row rowCost ∧
      WeightedJetBound J v Z (fderiv ℝ N.row) rowCost ∧ WeightedJetBound J v Z N.frame 2

/-- Read fewer derivatives of the same purchased row, its derivative and
its frame. The full inverse witness and both prices remain unchanged. -/
theorem PurchasedNormalRowBounds.lower_order
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ}
    {metric : Vg ≃L[ℝ] StrongDual ℝ Vg} {J K : ℕ} {room : Set Model}
    {t rowFee inverseFee : ℝ}
    (paid : PurchasedNormalRowBounds N metric K room t rowFee inverseFee) (order : J ≤ K) :
    PurchasedNormalRowBounds N metric J room t rowFee inverseFee := by
  constructor
  · intro z hz
    have same := paid.1 z hz
    exact ⟨same.1,same.2.1,same.2.2.1,fun k hk=>same.2.2.2 k
      (hk.trans (Nat.add_le_add_right order 513))⟩
  · intro v fit Z inside
    obtain ⟨row,der,frame⟩:=paid.2 v fit Z inside
    exact ⟨⟨row.1,fun j hj=>row.2 j (hj.trans order)⟩,
      ⟨der.1,fun j hj=>der.2 j (hj.trans order)⟩,
      ⟨frame.1,fun j hj=>frame.2 j (hj.trans order)⟩⟩

section Basic
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {Z : Set (CriticalEmbedding.E n)} {v : {t : ℝ // 0 < t}} {B : ℝ}

theorem reader_zero_le {f : X → V} (price : WeightedJetBound J v Z f B)
    (x : X) (hx : x ∈ Z) : ‖f x‖ ≤ B := by
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using price.2 0 (Nat.zero_le _) x hx

theorem spatial_reader_drift (Z' : Convex ℝ Z)
    {f : X → V} (smooth : ∀ x ∈ Z, DifferentiableAt ℝ f x)
    (paid : ∀ x ∈ Z, (v:ℝ)*‖fderiv ℝ f x‖ ≤ B)
    {z x : X} (hz : z ∈ Z) (hx : x ∈ Z) :
    ‖f x-f z‖ ≤ B*(‖x-z‖/v) := by
  have bound (p : X) (hp : p ∈ Z) : ‖fderiv ℝ f p‖ ≤ B/v :=
    (le_div_iff₀ v.property).mpr ((mul_comm ..).trans_le (paid p hp))
  exact (Z'.norm_image_sub_le_of_norm_fderiv_le smooth bound hz hx).trans_eq (by ring)

theorem reader_chain_estimate {f : X → V} {g : V → W} {x : X}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x))
    (inner : (v:ℝ)*‖fderiv ℝ f x‖ ≤ B)
    {K : ℝ} (outer : ‖iteratedFDeriv ℝ 1 g (f x)‖ ≤ K) :
    (v:ℝ)*‖fderiv ℝ (g ∘ f) x‖ ≤ K*B := by
  rw [norm_iteratedFDeriv_one] at outer
  rw [fderiv_comp x dg df]
  apply (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) v.property.le).trans
  rw [mul_left_comm]
  exact mul_le_mul outer inner (mul_nonneg v.property.le (norm_nonneg _))
    ((norm_nonneg _).trans outer)

theorem frame_drift (Z' : Convex ℝ Z) {f : X → V} (order : 1 ≤ J)
    (smooth : ∀ x ∈ Z, DifferentiableAt ℝ f x)
    (price : WeightedJetBound J v Z f B) {z x : X} (hz : z ∈ Z) (hx : x ∈ Z) :
    ‖f x-f z‖ ≤ B*(‖x-z‖/v) := by
  apply spatial_reader_drift Z' smooth _ hz hx
  intro p hp
  simpa only [pow_one,norm_iteratedFDeriv_one] using price.2 1 order p hp

end Basic

variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

theorem PurchasedNormalRowBounds.section_displacement
    {N : NormalMeanChart (n:=n) Vg qFrame F e σ}
    {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {J : ℕ} {t B K : ℝ} {room : Set X}
    (paid : PurchasedNormalRowBounds N met J room t B K)
    (order : 1 ≤ J) (positive : ∀ a : Vg, a ≠ 0 → 0 < met a a)
    (inside : room ⊆ N.domain) (convex : Convex ℝ room)
    (v : Pos) (fit : (v:ℝ) ≤ 2*t) {z x : X} (hz : z ∈ room) (hx : x ∈ room) :
    ‖metricRowRightInverse met (N.row x) - metricRowRightInverse met (N.row z)‖ ≤ K*B*(‖x-z‖/v) := by
  let g : (Vg →L[ℝ] E qFrame) → E qFrame →L[ℝ] Vg := metricRowRightInverse met
  have row (y : X) (hy : y ∈ room) : DifferentiableAt ℝ N.row y :=
    (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (inside hy))).differentiableAt (by simp)
  have sectionReg (y : X) (hy : y ∈ room) : DifferentiableAt ℝ g (N.row y) :=
    (metricRowRightInverse_smooth met positive (N.row y) (paid.1 y hy).1).differentiableAt (by simp)
  have bound (y : X) (hy : y ∈ room) : (v:ℝ)*‖fderiv ℝ (g ∘ N.row) y‖ ≤ K*B := by
    have outer : ‖iteratedFDeriv ℝ 1 g (N.row y)‖ ≤ K :=
      (paid.1 y hy).2.2.2 1 (by omega)
    have vr : (v:ℝ)*‖fderiv ℝ N.row y‖ ≤ B := by
      have slope := (paid.2 v fit room Subset.rfl).1
      have observed := slope.2 1 order y hy
      rw [pow_one,norm_iteratedFDeriv_one] at observed
      exact observed
    exact reader_chain_estimate (v:=v) (row y hy) (sectionReg y hy) vr outer
  exact spatial_reader_drift convex
    (fun p hp => (sectionReg p hp).comp p (row p hp)) bound hz hx

#print axioms reader_zero_le
#print axioms spatial_reader_drift
#print axioms reader_chain_estimate
#print axioms frame_drift
#print axioms PurchasedNormalRowBounds.section_displacement

/-- The fixed metric is taken at the original centre. No comparison
of two freely chosen right inverses is used. -/
theorem PurchasedNormalRowBounds.symbol_displacement
    {N : NormalMeanChart (n:=n) Vg qFrame F e σ}
    {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {J : ℕ} {t B K : ℝ} {room : Set X}
    (paid : PurchasedNormalRowBounds N met J room t B K)
    (order : 1 ≤ J) (inside : room ⊆ N.domain) (convex : Convex ℝ room)
    (reg : ∀ p ∈ room, ContDiffAt ℝ ∞ (F ∘ (e.symm : X → M)) p)
    (v : Pos) (fit : (v:ℝ) ≤ 2*t) {z x : X} (hz : z ∈ room) (hx : x ∈ room)
    (same : N.metric z = met) :
    let L := fun y => (registeredSymbolLift N z y).toContinuousLinearMap
    ‖L x‖ ≤ 2*K ∧ ‖L x - L z‖ ≤ 2*K*(1+B)*(‖x-z‖/v) := by
  intro L
  let sharp := (InnerProductSpace.toDual ℝ (E qFrame)).symm
  let R := fun y => metricRowRightInverse met (N.row y)
  let ratio := ‖x-z‖/(v:ℝ)
  have nn : 0 ≤ ratio := div_nonneg (norm_nonneg _) v.property.le
  have inverse : ‖R x‖ ≤ K := (paid.1 x hx).2.2.1
  have kn : 0 ≤ K := (norm_nonneg (R x)).trans inverse
  have bn : 0 ≤ B := (paid.2 v fit room Subset.rfl).1.1
  have prices := (paid.2 v fit room Subset.rfl).2.2
  have height (y : X) (hy : y ∈ room) : ‖N.frame y‖ ≤ 2 := reader_zero_le prices y hy
  have smooth (y : X) (hy : y ∈ room) : DifferentiableAt ℝ N.frame y :=
    (N.frameSmooth.contDiffAt (N.openDomain.mem_nhds (inside hy))).differentiableAt (by simp)
  have df : ‖N.frame x - N.frame z‖ ≤ 2*ratio := frame_drift convex order smooth prices hz hx
  have pos : ∀ q : Vg, q ≠ 0 → 0 < met q q := by rw [← same];exact N.positive z (inside hz)
  have dr : ‖R x - R z‖ ≤ K*B*ratio :=
    paid.section_displacement order pos inside convex v fit hz hx
  have calcAt (y : X) (hy : y ∈ room) (A : StrongDual ℝ Vg) :
      L y A = N.frame y (sharp (A.comp (R y))) := by
    unfold R
    rw [normalChart_physical_shape N y (inside hy) (reg y hy),← same]
    rfl
  have value (A : StrongDual ℝ Vg) : ‖sharp (A.comp (R x))‖ ≤ ‖A‖*K := by
    rw [sharp.norm_map]
    exact (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left inverse (norm_nonneg _))
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro A
    rw [calcAt _ hx]
    refine ((N.frame x).le_opNorm _).trans ?_
    exact (mul_le_mul (height x hx) (value A) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro A
    let ax := sharp (A.comp (R x))
    let az := sharp (A.comp (R z))
    have price : ‖ax-az‖ ≤ ‖A‖*(K*B*ratio) := by
      have eq : ax-az = sharp (A.comp (R x-R z)) := by
        unfold ax az
        rw [← map_sub]
        congr 1
        apply ContinuousLinearMap.ext
        intro p
        exact (map_sub A (R x p) (R z p)).symm
      rw [eq,sharp.norm_map]
      exact (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left dr (norm_nonneg _))
    have eq : (L x-L z) A = (N.frame x-N.frame z) ax + N.frame z (ax-az) := by
      change L x A - L z A = _
      rw [calcAt _ hx,calcAt _ hz,map_sub]
      change N.frame x ax - N.frame z az =
        N.frame x ax - N.frame z ax + (N.frame z ax - N.frame z az)
      abel
    rw [eq]
    refine ((norm_add_le _ _).trans (add_le_add
      (((N.frame x - N.frame z).le_opNorm _).trans
        (mul_le_mul df (value A) (norm_nonneg _) (by positivity)))
      (((N.frame z).le_opNorm _).trans
        (mul_le_mul (height z hz) price (norm_nonneg _) (by norm_num))))).trans_eq ?_
    unfold ratio
    ring

#print axioms PurchasedNormalRowBounds.symbol_displacement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
