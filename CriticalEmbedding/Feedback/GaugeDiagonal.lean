import CriticalEmbedding.Feedback.GaugeSupportCosts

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
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore

section GaugeDiagonal

/-- Two unmodulated position profiles in the displacement variable. -/
def registeredGaugeProfile (a b : X → ℝ) (d : Pos) (C «D» : Y)
    (L K : X →L[ℝ] Y) (w : X) : Y :=
  a w • ((d:ℝ) • «D» - L w) - b w • ((-(d:ℝ)) • C - K w)

def registeredGaugeRow (P Q : X → Y) (ξ : StrongDual ℝ X) (d : Pos) (w u : X) : Y :=
  (d:ℝ) • fderiv ℝ P w u - ξ u • Q w

def registeredGaugeCorrection (P Q : X → Y) (ξ : StrongDual ℝ X) (d : Pos) (w u v : X) : ℝ :=
  let r := registeredGaugeRow P Q ξ d w
  let s := registeredGaugeRow Q (-P) ξ d w
  (1/2:ℝ) * (inner ℝ (r u) (r v) + inner ℝ (s u) (s v))

def registeredNativeGram {site : Site} (B : FixedGaussianMaterial site) (y u v : X) : ℝ :=
  (1/2:ℝ) * (inner ℝ (fderiv ℝ B.nativeReal y u) (fderiv ℝ B.nativeReal y v) +
    inner ℝ (fderiv ℝ B.nativeImag y u) (fderiv ℝ B.nativeImag y v))

private def gaugeWave (P Q : X → Y) (ξ : StrongDual ℝ X) (d : Pos) (z x : X) : Y :=
  let w := GaussianPrimary.offset z d x
  let t := ξ (x-z)/(d:ℝ)^2
  (d:ℝ)^3 • (Real.cos t • P w - Real.sin t • Q w)

private theorem gaugeOldOrth (B : Y) (f : X → Y) (ort : ∀ x, inner ℝ B (f x) = 0)
    (x u : X) : inner ℝ B (fderiv ℝ f x u) = 0 := by
  by_cases h : DifferentiableAt ℝ f x
  · let read : Y →L[ℝ] ℝ := innerSL ℝ B
    have zero : read ∘ f = 0 := funext ort
    have eq := (read.hasFDerivAt.comp x h.hasFDerivAt).fderiv
    rw [zero] at eq
    exact (congrArg (fun L : X →L[ℝ] ℝ => L u) eq.symm).trans (by simp)
  rw [fderiv_zero_of_not_differentiableAt h,ContinuousLinearMap.zero_apply,inner_zero_right]

private theorem gaugeLiftOrth {site : Site} (i : L) (z : X) (B : Y)
    (h : ∀ u : X, inner ℝ (fderiv ℝ (site.reference ∘
      ((site.chart i).symm : X → M)) z u) B = 0) (b : StrongDual ℝ X) :
    inner ℝ (registeredSlowColumn (site:=site) i z b) B = 0 := by
  let J := fderiv ℝ (site.reference ∘ ((site.chart i).symm : X → M)) z
  let T := (site.scale:ℝ)⁻¹ • J
  obtain ⟨u,eq⟩ := Installation.dualTangentLift_mem_range T b
  change T u = Installation.dualTangentLift T b at eq
  change inner ℝ (site.slope • Installation.dualTangentLift T b) B = _
  rw [← eq,real_inner_smul_left]
  simp only [T,J,ContinuousLinearMap.smul_apply,real_inner_smul_left,h,mul_zero]

set_option maxHeartbeats 2800000 in
private theorem gaugeWaveRead (P Q : X → Y) (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    (ξ : StrongDual ℝ X) (d : Pos) (z x : X) :
    let w := GaussianPrimary.offset z d x
    let t := ξ (x-z)/(d:ℝ)^2
    DifferentiableAt ℝ (gaugeWave P Q ξ d z) x ∧
    ∀ u, fderiv ℝ (gaugeWave P Q ξ d z) x u =
      (d:ℝ) • (Real.cos t • registeredGaugeRow P Q ξ d w u -
        Real.sin t • registeredGaugeRow Q (-P) ξ d w u) := by
  intro w t
  let y := GaussianPrimary.offset z d
  let phase := fun v => ξ (v-z)/(d:ℝ)^2
  have dy : HasFDerivAt y ((d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id x).sub_const z).const_smul _
  have dt : HasFDerivAt phase (((d:ℝ)^2)⁻¹ • ξ) x := by
    simpa [div_eq_inv_mul,Function.comp_def] using
      (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_mul ((d:ℝ)^2)⁻¹
  have dp := ((sp.differentiable (by simp) (y x)).hasFDerivAt.comp x dy)
  have dq := ((sq.differentiable (by simp) (y x)).hasFDerivAt.comp x dy)
  have diff := ((dt.cos.smul dp).sub (dt.sin.smul dq)).const_smul ((d:ℝ)^3)
  refine ⟨diff.differentiableAt,?_⟩
  intro u
  rw [show fderiv ℝ (gaugeWave P Q ξ d z) x = _ from diff.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    Function.comp_apply,map_smul,smul_eq_mul,registeredGaugeRow,Pi.neg_apply]
  have one : (d:ℝ)^3*(d:ℝ)⁻¹ = (d:ℝ)^2 := by field_simp [d.property.ne'] <;> ring
  have two : (d:ℝ)^3*((d:ℝ)^2)⁻¹ = (d:ℝ) := by field_simp [d.property.ne'] <;> ring
  dsimp only [phase,y,w,t]
  calc
    _ = ((d:ℝ)^3*(d:ℝ)⁻¹) •
          (Real.cos t • fderiv ℝ P w u - Real.sin t • fderiv ℝ Q w u) -
        ((d:ℝ)^3*((d:ℝ)^2)⁻¹) •
          (ξ u • (Real.sin t • P w + Real.cos t • Q w)) := by
            dsimp only [w,t]
            module
    _ = _ := by rw [one,two]; dsimp only [w,t]; module

private theorem gaugeRowOrth (P Q : X → Y) (ξ : StrongDual ℝ X) (d : Pos) (w u : X)
    (B : Y) (hp : ∀ x, inner ℝ B (P x) = 0) (hq : ∀ x, inner ℝ B (Q x) = 0) :
    inner ℝ B (registeredGaugeRow P Q ξ d w u) = 0 := by
  simp only [registeredGaugeRow,inner_sub_right,real_inner_smul_right,
    gaugeOldOrth B P hp w u,hq,mul_zero,sub_zero]

private theorem gaugeRotateInner (u v a b r s : Y) (d c t : ℝ)
    (ur : inner ℝ u r = 0) (us : inner ℝ u s = 0)
    (va : inner ℝ v a = 0) (vb : inner ℝ v b = 0) :
    inner ℝ (u + d • (c • a - t • b)) (v + d • (c • r - t • s)) =
      inner ℝ u v + d^2 * inner ℝ (c • a - t • b) (c • r - t • s) := by
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right]
  rw [show inner ℝ (c • a - t • b) v = inner ℝ v (c • a - t • b) from real_inner_comm _ _]
  simp only [inner_sub_right,real_inner_smul_right,ur,us,va,vb]
  ring

private theorem gaugeRotation (a b r s : Y) (t : ℝ) :
    inner ℝ (Real.cos t • a - Real.sin t • b) (Real.cos t • r - Real.sin t • s) +
    inner ℝ (Real.cos t • b - Real.sin t • (-a)) (Real.cos t • s - Real.sin t • (-r)) =
    inner ℝ a r + inner ℝ b s := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_neg_left,inner_neg_right]
  linear_combination (inner ℝ a r + inner ℝ b s) * Real.sin_sq_add_cos_sq t

set_option maxHeartbeats 4500000 in
private theorem registered_gauge_gram {site : Site} (T U : FixedGaussianMaterial site)
    (P Q : X → Y) (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    (ξ : StrongDual ℝ X) (d : Pos) (z : X)
    (re : U.nativeReal = T.nativeReal + gaugeWave P Q ξ d z)
    (im : U.nativeImag = T.nativeImag + gaugeWave Q (-P) ξ d z)
    (normal : ∀ y w, (inner ℝ (P w) (T.nativeReal y) = 0 ∧ inner ℝ (Q w) (T.nativeReal y) = 0) ∧
      (inner ℝ (P w) (T.nativeImag y) = 0 ∧ inner ℝ (Q w) (T.nativeImag y) = 0))
    (x u v : X) :
    registeredNativeGram U x u v = registeredNativeGram T x u v +
      (d:ℝ)^2 * registeredGaugeCorrection P Q ξ d (GaussianPrimary.offset z d x) u v := by
  let w := GaussianPrimary.offset z d x
  let t := ξ (x-z)/(d:ℝ)^2
  let a := registeredGaugeRow P Q ξ d w
  let b := registeredGaugeRow Q (-P) ξ d w
  have r := gaugeWaveRead P Q sp sq ξ d z x
  have i := gaugeWaveRead Q (-P) sq sp.neg ξ d z x
  have neg (l : X) : registeredGaugeRow (-P) (-Q) ξ d w l = -a l := by
    have eq : fderiv ℝ (-P) w = -fderiv ℝ P w :=
      (sp.differentiable (by simp) w).hasFDerivAt.neg.fderiv
    simp only [registeredGaugeRow,eq,Pi.neg_apply,ContinuousLinearMap.neg_apply,a]
    module
  have ort (V : X → Y) (h : ∀ y w, inner ℝ (P w) (V y) = 0 ∧ inner ℝ (Q w) (V y) = 0)
      (l j : X) : inner ℝ (fderiv ℝ V x l) (a j) = 0 ∧ inner ℝ (fderiv ℝ V x l) (b j) = 0 := by
    have hp (p : X) : inner ℝ (fderiv ℝ V x l) (P p) = 0 :=
      (real_inner_comm _ _).trans (gaugeOldOrth (P p) V (fun y => (h y p).1) x l)
    have hq (p : X) : inner ℝ (fderiv ℝ V x l) (Q p) = 0 :=
      (real_inner_comm _ _).trans (gaugeOldOrth (Q p) V (fun y => (h y p).2) x l)
    exact ⟨gaugeRowOrth P Q ξ d w j _ hp hq,gaugeRowOrth Q (-P) ξ d w j _ hq
      (fun p => by rw [Pi.neg_apply,inner_neg_right,hp,neg_zero])⟩
  have ro := ort T.nativeReal (fun y p => (normal y p).1)
  have io := ort T.nativeImag (fun y p => (normal y p).2)
  have sr : ContDiff ℝ ∞ T.nativeReal := T.spatialSite.local_smooth.1
  have si : ContDiff ℝ ∞ T.nativeImag := T.spatialSite.local_smooth.2
  have rr (l : X) : fderiv ℝ U.nativeReal x l =
      fderiv ℝ T.nativeReal x l + (d:ℝ) • (Real.cos t • a l - Real.sin t • b l) := by
    rw [re,fderiv_add (sr.differentiable (by simp) x) r.1,ContinuousLinearMap.add_apply,r.2]
  have ii (l : X) : fderiv ℝ U.nativeImag x l =
      fderiv ℝ T.nativeImag x l + (d:ℝ) • (Real.cos t • b l - Real.sin t • (-a l)) := by
    rw [im,fderiv_add (si.differentiable (by simp) x) i.1,ContinuousLinearMap.add_apply,i.2]
    exact congrArg (fun y => fderiv ℝ T.nativeImag x l + (d:ℝ) • (Real.cos t • b l - Real.sin t • y)) (neg l)
  unfold registeredNativeGram
  rw [rr u,rr v,ii u,ii v]
  rw [gaugeRotateInner _ _ (a u) (b u) (a v) (b v) (d:ℝ) (Real.cos t) (Real.sin t)
      (ro u v).1 (ro u v).2 (ro v u).1 (ro v u).2,
    gaugeRotateInner _ _ (b u) (-a u) (b v) (-a v) (d:ℝ) (Real.cos t) (Real.sin t) (io u v).2 (by rw [inner_neg_right,(io u v).1,neg_zero])
      (io v u).2 (by rw [inner_neg_right,(io v u).1,neg_zero])]
  change _ = _ + _ * ((1/2:ℝ) * (inner ℝ (a u) (a v) + inner ℝ (b u) (b v)))
  linear_combination ((d:ℝ)^2/2) * gaugeRotation (a u) (b u) (a v) (b v) t

set_option maxHeartbeats 4900000 in
private theorem gaugePositionSplit (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (z : X) (d : Pos) (A B C «D» : Y) (L K : X →L[ℝ] Y) :
    let a := registeredGaugeSignal m χ false
    let b := registeredGaugeSignal m χ true
    let P := registeredGaugeProfile a b d C «D» L K
    let Q := registeredGaugeProfile b (-a) d C «D» L K
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    let V := fun g f => registeredGaugeField g f z ((d:ℝ)^2) A B C «D» L K
    V c s = (fun y => c y • A - s y • B) + gaugeWave P Q m.frequency d z ∧
    V s (-c) = (fun y => s y • A + c y • B) + gaugeWave Q (-P) m.frequency d z := by
  intro a b P Q c s V
  have back (x : X) : x-z = (d:ℝ) • GaussianPrimary.offset z d x :=
    (smul_inv_smul₀ d.property.ne' _).symm
  have first (x : X) : L (x-z) = (d:ℝ) • L (GaussianPrimary.offset z d x) :=
    (congrArg L (back x)).trans (map_smul _ _ _)
  have second (x : X) : K (x-z) = (d:ℝ) • K (GaussianPrimary.offset z d x) :=
    (congrArg K (back x)).trans (map_smul _ _ _)
  constructor <;> funext x <;>
    simp only [V,registeredGaugeField,Pi.add_apply,Pi.neg_apply,gaugeWave,P,Q,
      registeredGaugeProfile,a,b,registeredGaugeSignal,c,s,registeredGroundCarrier,
      Bool.false_eq_true,if_false,if_true,one_smul,Real.cos_add,Real.sin_add,first,second] <;> module

private theorem gaugeProfileSmooth (a b : X → ℝ) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (d : Pos) (C «D» : Y) (L K : X →L[ℝ] Y) :
    ContDiff ℝ ∞ (registeredGaugeProfile a b d C «D» L K) :=
  (sa.smul (contDiff_const.sub L.contDiff)).sub (sb.smul (contDiff_const.sub K.contDiff))

private theorem gaugeMaskCarrier (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ mask : X → ℝ) (ρ : ℝ) (d : Pos) (z : X) (side : Bool) (x : X) :
    registeredGroundCarrier m (fun w => mask (z+(d:ℝ) • w) * χ (ρ • w)) 1 d z side x =
      mask x * registeredGroundCarrier m χ ρ d z side x := by
  have back : z+(d:ℝ) • GaussianPrimary.offset z d x = x := by
    rw [show (d:ℝ) • GaussianPrimary.offset z d x = x-z from smul_inv_smul₀ d.property.ne' _]
    abel
  simp only [registeredGroundCarrier,one_smul,back]
  ring

/-- The added diagonal is positive semidefinite. It vanishes in a
direction precisely when both normalized tangent rows vanish there. -/
theorem registered_gauge_gram_zero (P Q : X → Y) (ξ : StrongDual ℝ X) (d : Pos) (w u : X) :
    0 ≤ registeredGaugeCorrection P Q ξ d w u u ∧
    (registeredGaugeCorrection P Q ξ d w u u = 0 ↔
      registeredGaugeRow P Q ξ d w u = 0 ∧ registeredGaugeRow Q (-P) ξ d w u = 0) := by
  simp only [registeredGaugeCorrection,real_inner_self_eq_norm_sq]
  refine ⟨by positivity,?_⟩
  constructor
  · intro h
    constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖registeredGaugeRow P Q ξ d w u‖,
      sq_nonneg ‖registeredGaugeRow Q (-P) ξ d w u‖]
  rintro ⟨hr,hi⟩
  simp [hr,hi]

private theorem gaugeProfilePaid {m : ℕ} {a b : X → ℝ} {A ρ : ℝ} {Z : Set X}
    (base : ForcingJet m ⟨1,one_pos⟩ univ Z (id : X → X) ρ)
    (ha : ForcingJet m ⟨1,one_pos⟩ univ Z a A)
    (hb : ForcingJet m ⟨1,one_pos⟩ univ Z b A)
    (d : Pos) (C «D» : Y) (L K : X →L[ℝ] Y) :
    ForcingJet m ⟨1,one_pos⟩ univ Z
      (registeredGaugeProfile a b d C «D» L K)
      ((2:ℝ)^m*A*(‖(d:ℝ) • «D»‖ + ‖L‖*ρ) +
       (2:ℝ)^m*A*(‖(-(d:ℝ)) • C‖ + ‖K‖*ρ)) := by
  have affine (v : Y) (L : X →L[ℝ] Y) := ForcingJet.sub isOpen_univ (subset_univ Z)
    (ForcingJet.const v) (ForcingJet.linear isOpen_univ (subset_univ Z) L base)
  exact ForcingJet.sub isOpen_univ (subset_univ Z)
    (ForcingJet.product isOpen_univ (subset_univ Z) ha (affine ((d:ℝ) • «D») L))
    (ForcingJet.product isOpen_univ (subset_univ Z) hb (affine ((-(d:ℝ)) • C) K))

private theorem gaugeRowPaid {m : ℕ} {Z : Set X} {P Q : X → Y} {A : ℝ}
    (p : ForcingJet (m+1) ⟨1,one_pos⟩ univ Z P A)
    (q : ForcingJet (m+1) ⟨1,one_pos⟩ univ Z Q A)
    (ξ : StrongDual ℝ X) (d : Pos) (u : X) :
    ForcingJet m ⟨1,one_pos⟩ univ Z (fun w => registeredGaugeRow P Q ξ d w u)
      (|(d:ℝ)| * (‖u‖*A) + |ξ u| * A) := by
  have dp : ForcingJet m ⟨1,one_pos⟩ univ Z (fderiv ℝ P) A := by
    apply ForcingJet.derivative isOpen_univ p.smooth p.budget.2.1
    intro k hk w hw
    simpa using p.budget.2.2 (k+1) (Nat.succ_le_succ hk) w hw
  have top : ForcingJet m ⟨1,one_pos⟩ univ Z Q A :=
    ⟨q.smooth,q.smooth.of_le (by simp),q.budget.2.1,
      fun k hk => q.budget.2.2 k (hk.trans (Nat.le_succ _))⟩
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y u
  have price : ‖ev‖ ≤ ‖u‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun t => (t.le_opNorm u).trans_eq (mul_comm _ _))
  have view := (ForcingJet.linear isOpen_univ (subset_univ Z) ev dp).increase
    (mul_le_mul_of_nonneg_right price p.budget.2.1)
  exact ForcingJet.sub isOpen_univ (subset_univ Z)
    (ForcingJet.scale isOpen_univ (subset_univ Z) (d:ℝ) view)
    (ForcingJet.scale isOpen_univ (subset_univ Z) (ξ u) top)

def registeredGaugeGramPrice (m : ℕ) (d : Pos) (ξ : StrongDual ℝ X)
    (C «D» : Y) (L K : X →L[ℝ] Y) (ρ A : ℝ) (u v : X) : ℝ :=
  let B := (2:ℝ)^(m+1)*A*(‖(d:ℝ) • «D»‖ + ‖L‖*ρ) +
    (2:ℝ)^(m+1)*A*(‖(-(d:ℝ)) • C‖ + ‖K‖*ρ)
  let bill := fun w : X => |(d:ℝ)| * (‖w‖*B) + |ξ w| * B
  (d:ℝ)^2 * ((2:ℝ)^m*bill u*bill v)

set_option maxHeartbeats 3500000 in
/-- A full table for the difference from the original energy, at unit
scale in the offset. Only one extra derivative of the two slow signals
is used. The window can be chosen after fixing the gauge. -/
theorem registered_gauge_gram_price {m : ℕ} {a b : X → ℝ} {A ρ : ℝ} {Z : Set X}
    (base : ForcingJet (m+1) ⟨1,one_pos⟩ univ Z (id : X → X) ρ)
    (ha : ForcingJet (m+1) ⟨1,one_pos⟩ univ Z a A)
    (hb : ForcingJet (m+1) ⟨1,one_pos⟩ univ Z b A)
    (d : Pos) (ξ : StrongDual ℝ X) (C «D» : Y) (L K : X →L[ℝ] Y)
    (u v : X) :
    let P := registeredGaugeProfile a b d C «D» L K
    let Q := registeredGaugeProfile b (-a) d C «D» L K
    ForcingJet m ⟨1,one_pos⟩ univ Z
      (fun w => (d:ℝ)^2 * registeredGaugeCorrection P Q ξ d w u v)
      (registeredGaugeGramPrice m d ξ C «D» L K ρ A u v) := by
  intro P Q
  have p := gaugeProfilePaid base ha hb d C «D» L K
  have q := gaugeProfilePaid base hb (ForcingJet.neg isOpen_univ (subset_univ _) ha) d C «D» L K
  have r := gaugeRowPaid p q ξ d
  have s := gaugeRowPaid q (ForcingJet.neg isOpen_univ (subset_univ Z) p) ξ d
  let H : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have one : ‖H‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y' => norm_inner_le_norm y y')
  have total := ForcingJet.add isOpen_univ (subset_univ Z)
    (ForcingJet.bilinear isOpen_univ (subset_univ Z) H one (r u) (r v))
    (ForcingJet.bilinear isOpen_univ (subset_univ Z) H one (s u) (s v))
  have bill := ForcingJet.scale isOpen_univ (subset_univ Z) ((d:ℝ)^2)
    (ForcingJet.scale isOpen_univ (subset_univ Z) (1/2:ℝ) total)
  apply bill.increase
  rw [abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_of_eq (by unfold registeredGaugeGramPrice; ring)

/-- Transport an existing approximation without changing its target.
The surcharge is computed on the original compact profile window. -/
theorem registered_gauge_target {site : Site} (T U : FixedGaussianMaterial site)
    (a b : X → ℝ) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (d : Pos) (z : X) (ξ : StrongDual ℝ X) (C «D» : Y) (L K : X →L[ℝ] Y)
    (matchGram : ∀ y u v, registeredNativeGram U y u v = registeredNativeGram T y u v +
      (d:ℝ)^2 * registeredGaugeCorrection (registeredGaugeProfile a b d C «D» L K)
        (registeredGaugeProfile b (-a) d C «D» L K) ξ d (GaussianPrimary.offset z d y) u v)
    (Z : Set X) (compact : IsCompact Z) (k : ℕ) (u v : X) :
    let e : Pos := ⟨1,one_pos⟩
    let ρ := registeredWindowCost (k+1) e Z (id : X → X)
    let A := max (registeredWindowCost (k+1) e Z a) (registeredWindowCost (k+1) e Z b)
    let bill := registeredGaugeGramPrice k d ξ C «D» L K ρ A u v
    let read := fun (B : FixedGaussianMaterial site) (w : X) => registeredNativeGram (site:=site) B (z+(d:ℝ) • w) u v
    ForcingJet k e univ Z (read U - read T) bill ∧
    ∀ model : X → ℝ, ∀ fee : ℝ, ForcingJet k e univ Z (read T - model) fee →
      ForcingJet k e univ Z (read U - model) (fee + bill) := by
  intro e ρ A bill read
  have base := (registered_window_jet (k+1) e Z univ id compact isOpen_univ
    (subset_univ Z) contDiff_id.contDiffOn).1
  have priceA := (registered_window_jet (k+1) e Z univ a compact isOpen_univ
    (subset_univ Z) sa.contDiffOn).1
  have priceB := (registered_window_jet (k+1) e Z univ b compact isOpen_univ
    (subset_univ Z) sb.contDiffOn).1
  have diff : ForcingJet k e univ Z (read U - read T) bill := by
    have paid := registered_gauge_gram_price base
      (priceA.increase («D»:=A) (le_max_left _ _)) (priceB.increase («D»:=A) (le_max_right _ _))
      d ξ C «D» L K u v
    have eq (w : X) : GaussianPrimary.offset z d (z+(d:ℝ) • w) = w := by
      change (d:ℝ)⁻¹ • (z+(d:ℝ) • w-z) = w
      rw [add_comm z,add_sub_cancel_right,inv_smul_smul₀ d.property.ne']
    have same : read U - read T = fun w => (d:ℝ)^2 *
        registeredGaugeCorrection (registeredGaugeProfile a b d C «D» L K)
          (registeredGaugeProfile b (-a) d C «D» L K) ξ d w u v := by
      funext w
      simp only [Pi.sub_apply,read,matchGram,eq]
      ring
    rw [same]
    exact paid
  refine ⟨diff,?_⟩
  intro model fee old
  have same : read U - model = (read T - model) + (read U - read T) := by abel
  rw [same]
  exact ForcingJet.add isOpen_univ (subset_univ Z) old diff

set_option maxHeartbeats 16000000 in
/-- The same material that pays the two ordered source rows also
pays a quadratic Gram correction.  The right hand side retains the
original masked atom at every point, including the cutoff collar. -/
theorem ReachedGaussianPartition.registered_gauge_atom_gram
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let θ := atoms.point j
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F z
    let A := R i.val
    let field := A.packet.original a
    let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
    let N := fun k => field.angular.realGround k pt
    let m := (G.menu a).mark θ ((d:ℝ),z)
    let ξ := m.frequency
    let b := field.angular.right pt
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    let C := fun k => lift (b k)
    let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
    let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let δ := (d:ℝ)^2
    let V := fun g f => registeredGaugeField g f z δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    let a₀ := registeredGaugeSignal m T.cutoff false
    let a₁ := registeredGaugeSignal m T.cutoff true
    let P := registeredGaugeProfile a₀ a₁ d (C 0) (C 1) L₀ L₁
    let «D» := registeredGaugeProfile a₁ (-a₀) d (C 0) (C 1) L₀ L₁
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧ U.frequency = T.frequency ∧
      U.cutoff = T.cutoff ∧ U.body = T.body ∧ U.nativeReal = V c s ∧ U.nativeImag = V s (-c) ∧
      (∀ β, ‖lift β‖ ≤ |site.slope| * (‖β‖/α)) ∧
      (∀ y u v, registeredNativeGram U y u v = registeredNativeGram T y u v +
        δ * registeredGaugeCorrection P «D» ξ d (GaussianPrimary.offset z d y) u v) ∧
      (∀ (k : ℕ) (u v : X),
        let Z := GaussianPrimary.offset z d '' T.body
        let e : Pos := ⟨1,one_pos⟩
        let r := registeredWindowCost (k+1) e Z (id : X → X)
        let base := max (registeredWindowCost (k+1) e Z a₀) (registeredWindowCost (k+1) e Z a₁)
        let fee := registeredGaugeGramPrice k d ξ (C 0) (C 1) L₀ L₁ r base u v
        let read := fun (B : FixedGaussianMaterial site) (w : X) => registeredNativeGram (site:=site) B (z+(d:ℝ) • w) u v
        ForcingJet k e univ Z (read U - read T) fee ∧
        ∀ model : X → ℝ, ∀ price : ℝ, ForcingJet k e univ Z (read T - model) price →
          ForcingJet k e univ Z (read U - model) (price + fee)) ∧
      ∀ y ∈ U.chart.target, ∀ u v : X,
        let dc := fderiv ℝ c y
        let ds := fderiv ℝ s y
        let change := fun w => registeredGaugeChange δ (c y) (s y) (dc w) (ds w) (C 0) (C 1) L₀ L₁ (y-z) w
        let tail := registeredGaugeTail (fderiv ℝ F y) J (fderiv ℝ (fderiv ℝ F) z (y-z))
          (N 0) (N 1) dc ds change
        let slow := fun w t => (δ*dc w+s y*ξ w)*b 1 t + (δ*ds w-c y*ξ w)*b 0 t
        U.spatialSite.sourceProjection site.reference site.σ u v y =
          site.σ⁻¹*(tail u v+tail v u) + slow u v+slow v u := by
  intro G d Q plan θ good active B mask sm T F J A field pt N m ξ b lift C L₀ L₁ c s δ V a₀ a₁ P «D»
  have live : pt ∈ field.angular.guard := A.packet.phasePoint_mem a θ z (A.subset hz)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rc : m.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : m.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  obtain ⟨U,home,center,width,freq,cut,body,vr,vi,price,source⟩ :=
    E₀.registered_gauge_atom R order i a par band hp admitted z hz atoms j ha floor
  let χ := A.ground.cut
  let ρ := Q.radius a d
  have cb : B.cutoff = (fun y => χ (ρ • y)) := rfl
  have orig := registered_moving_frozen m χ (G.menu a).coordinate ρ d z
  let ca := registeredGroundCarrier m χ ρ d z false
  let sa := registeredGroundCarrier m χ ρ d z true
  have oldR : B.nativeReal =
      registeredMovingPosition ca (-sa) z (m.realCoeff 0) (m.imagCoeff 0) 0 := by
    unfold FixedGaussianMaterial.nativeReal FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
    rw [cb]
    exact orig.1
  have oldI : B.nativeImag =
      registeredMovingPosition ca sa z (m.imagCoeff 0) (m.realCoeff 0) 0 := by
    unfold FixedGaussianMaterial.nativeImag FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
    rw [cb]
    exact orig.2
  have cr (y : X) : c y = mask y * ca y := gaugeMaskCarrier m χ mask ρ d z false y
  have sr (y : X) : s y = mask y * sa y := gaugeMaskCarrier m χ mask ρ d z true y
  have tr : T.nativeReal = fun y => c y • N 0 - s y • N 1 := by
    funext y
    rw [show T.nativeReal y = _ from (B.masked_positions mask sm y).1,oldR,rc,ic,cr,sr]
    simp only [registeredMovingPosition,ContinuousLinearMap.zero_apply,Pi.neg_apply]
    module
  have ti : T.nativeImag = fun y => s y • N 0 + c y • N 1 := by
    funext y
    rw [show T.nativeImag y = _ from (B.masked_positions mask sm y).2,oldI,rc,ic,cr,sr]
    simp only [registeredMovingPosition,ContinuousLinearMap.zero_apply]
    module
  have os (k : Fin 2) (β : StrongDual ℝ X) : inner ℝ (lift β) (N k) = 0 :=
    gaugeLiftOrth (site:=site) (owner i.val) z (N k)
      (fun l => (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨l,rfl⟩) β
  have ort (f g : X → ℝ) (w : X) (k : Fin 2) :
      inner ℝ (registeredGaugeProfile f g d (C 0) (C 1) L₀ L₁ w) (N k) = 0 := by
    simp only [registeredGaugeProfile,L₀,L₁,registeredGaugeSlope,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,C,
      inner_sub_left,inner_add_left,real_inner_smul_left,os,mul_zero,add_zero,sub_zero]
  have smoothR : ContDiff ℝ ∞ a₀ := registered_gauge_signal_smooth m T.cutoff false T.regular
  have smoothI : ContDiff ℝ ∞ a₁ := registered_gauge_signal_smooth m T.cutoff true T.regular
  have split := gaugePositionSplit m T.cutoff z d (N 0) (N 1) (C 0) (C 1) L₀ L₁
  have re : U.nativeReal = T.nativeReal + gaugeWave P «D» ξ d z := by rw [tr]; exact vr.trans split.1
  have im : U.nativeImag = T.nativeImag + gaugeWave «D» (-P) ξ d z := by rw [ti]; exact vi.trans split.2
  have normal : ∀ y w, (inner ℝ (P w) (T.nativeReal y) = 0 ∧ inner ℝ («D» w) (T.nativeReal y) = 0) ∧
      (inner ℝ (P w) (T.nativeImag y) = 0 ∧ inner ℝ («D» w) (T.nativeImag y) = 0) := by
    intro y w
    rw [tr,ti]
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right,P,«D»,ort,mul_zero,sub_zero,add_zero]
    <;> exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  have identity := registered_gauge_gram T U P «D»
    (gaugeProfileSmooth _ _ smoothR smoothI _ _ _ _ _)
    (gaugeProfileSmooth _ _ smoothI smoothR.neg _ _ _ _ _)
    ξ d z re im normal
  have off : ContDiff ℝ ∞ (GaussianPrimary.offset z d) := (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact (GaussianPrimary.offset z d '' T.body) :=
    (primaryCutoffBody_compact T.cutoff T.compact z d).image off.continuous
  exact ⟨U,home,center,width,freq,cut,body,vr,vi,price,identity,
    registered_gauge_target T U a₀ a₁ smoothR smoothI d z ξ (C 0) (C 1) L₀ L₁ identity _ compact,source⟩

#print axioms ReachedGaussianPartition.registered_gauge_atom_gram

#print axioms registered_gauge_gram_price
#print axioms registered_gauge_target
#print axioms registered_gauge_gram_zero

/-- The unit in the shared tail budget remains available even at the last
allowed prefix. This estimate also covers the zero displacement and p=0. -/
theorem registered_signed_margin {p J : ℕ} (hp : p ≤ J)
    (fee : ℕ → ℝ × ℝ) (f : ℕ → ℝ) (d w ε : ℝ) (dw : 0 ≤ d) (wp : 0 < w)
    (price : ∀ s : Fin p, w^(s.val+1)*|f (s.val+1)| ≤ (fee (s.val+1)).2)
    (ratio : d/w ≤ ε) (cash : ε*physicalSharedTailPrice J fee ≤ 1/2) :
    f 0 - 1/2 + ε ≤ ∑ k : Fin (p+1), d^k.val*f k.val := by
  let cost := ∑ s : Fin p, |(fee (s.val+1)).2|
  have dn := div_nonneg dw wp.le
  have pos := dn.trans ratio
  have spent : ε*(1+cost) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (physicalSharedTailPrice_prefix J fee hp) pos).trans cash
  have nn : 0 ≤ cost := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have one : d/w ≤ 1 := ratio.trans (by linarith only [spent,mul_nonneg pos nn])
  have each (s : Fin p) : |d^(s.val+1)*f (s.val+1)| ≤ ε*|(fee (s.val+1)).2| := by
    have power : (d/w)^(s.val+1) ≤ ε := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left dn (pow_le_one₀ dn one)).trans ratio
    calc
      _ = (d/w)^(s.val+1)*(w^(s.val+1)*|f (s.val+1)|) := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg dw _),div_pow]
        field_simp [pow_ne_zero _ wp.ne']
      _ ≤ _ := mul_le_mul power ((price s).trans (le_abs_self _))
        (mul_nonneg (pow_nonneg wp.le _) (abs_nonneg _)) pos
  have total : |∑ s : Fin p, d^(s.val+1)*f (s.val+1)| ≤ ε*cost := by
    rw [← Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    dsimp only [cost]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by simpa only [Real.norm_eq_abs] using each s
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  linarith only [spent,(abs_le.mp total).1]

set_option maxHeartbeats 4000000 in
/-- The original mean table and the spent prefix give the same positive
reserve on either band, on the actual equation domain. -/
theorem ReachedGaussianPartition.registered_density_reserve
    (order p J : ℕ) (fit : p ≤ J) (C : ℝ) (i : ↥E₀.labels)
    (a : Fin (R i.val).packet.count) (w : Pos) (fee : ℕ → ℝ × ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (flight : ℝ) (flightNN : 0 ≤ flight)
    (h₀ : ℝ) (hp : 0 < h₀) (hOne : h₀ ≤ 1)
    (length : (1+flight)*h₀^(blockExponent stage/2-par.β-par.η)/128 ≤ (w:ℝ))
    (entry : h₀ ≤ physicalSharedDensityEntry par flight site.atlas.radius fee J)
    (x : ℝ) (band : x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (source : ∀ k ≤ p, WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z)
      (fee k).2)
    {m₀ : ℕ} (slots : Fin m₀ ≃ Fin (R i.val).packet.count) (nativeWidth : Pos) (unit : ℝ)
    (mtj : (R i.val).packet.PhysicalMeanPrice slots site (owner i.val)
      J nativeWidth C unit (keepFloor:=true))
    (d : ℝ) (hd : d ∈ Icc 0 (Real.sqrt (h₀^x))) (z : (E₀.equation R i).domain)
    (seen : z.val ∈ site.obs (owner i.val)) :
    1/2 + 128*h₀^(par.β+par.η) ≤ E₀.actualStrength R order p C i a d z.val := by
  let f := fun k : ℕ => (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z.val
  have first : 1 ≤ f 0 := by
    let part := materialChartPart (site.chart (owner i.val)) (E₀.part i)
    have primitive := (R i.val).divided_material_price_with_floor part (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order J nativeWidth C unit mtj
    dsimp only [f]
    rw [((E₀.sharedTargets R order C 0).densityRead_spec R E₀ order 0 C i a).2 z]
    let G := E₀.gaussian R order i
    change 1 ≤ ((E₀.cover R i) z).selected 0 C
      ((E₀.equation R i).readGlobalMeanTensor (E₀.sharedTargets R order C 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order C]
    exact primitive.2.1 z seen a rfl
  have price (s : Fin p) : (w:ℝ)^(s.val+1)*|f (s.val+1)| ≤ (fee (s.val+1)).2 := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (pow_nonneg w.property.le _),f] using
      (source (s.val+1) (Nat.succ_le_of_lt s.isLt)).2 0 (Nat.zero_le _) z.val z.property
  have cash : 128*h₀^(par.β+par.η)*physicalSharedTailPrice J fee ≤ 1/2 := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      ((physicalSharedDensityEntry_spec par flight site.atlas.radius fee J
        flightNN site.atlas.radius_pos).2 h₀ hp entry).2
  have ratio := physical_band_density_ratio_of_width_le par flight flightNN h₀ hp hOne w length band hd.2
  apply le_trans _ (registered_signed_margin fit fee f d w _ hd.1 w.property price ratio cash)
  linarith only [first]

/-- A single scalar, constant across the center variables. No denominator
appears in the branch in which the entire signed solve is affordable. -/
def registeredRebalanceScale (ε bill : ℝ) : ℝ :=
  if bill ≤ ε then 1 else ε/bill

theorem registered_rebalance_scale (ε bill : ℝ) (positive : 0 < ε) :
    let t := registeredRebalanceScale ε bill
    0 < t ∧ t ≤ 1 ∧ t*bill ≤ ε ∧ (bill ≤ ε → t = 1) := by
  intro t
  by_cases fits : bill ≤ ε
  · simp only [t,registeredRebalanceScale,if_pos fits,one_mul]
    exact ⟨one_pos,le_rfl,fits,fun _ => rfl⟩
  · have large := lt_of_not_ge fits
    have bp := positive.trans large
    have eq : t = ε/bill := if_neg fits
    rw [eq]
    exact ⟨div_pos positive bp,(div_le_one bp).mpr large.le,
      (div_mul_cancel₀ ε bp.ne').le,fun bad => False.elim (fits bad)⟩

set_option maxHeartbeats 4000000 in
/-- Price the signed solve in the original elected basis. The positivity
test uses only the order-zero price on each singleton. Higher derivatives
can have their own, much larger, price on the entire equation domain. -/
theorem ReachedGaussianPartition.registered_signed_sheet
    (H₁ : ReachedGaussianTarget R E₀) (order J : ℕ) (i : ↥E₀.labels)
    {m₀ : ℕ} (slots : Fin m₀ ≃ Fin (R i.val).packet.count) (count : ℕ) (hm : m₀ ≤ count)
    (M₀ γ : ℝ) (positive : 0 < γ) (w : Pos) (slow : ℝ) (one : 1 ≤ slow)
    (value : ∀ z ∈ (E₀.equation R i).domain, ‖(R i.val).packet.templateRaw slots z‖ ≤ M₀)
    (margin : ∀ z ∈ (E₀.equation R i).domain, ∀ a : Fin m₀, ∀ u : X, ‖u‖=1 →
      let p := (R i.val).packet.templateRaw slots z a
      ∃ k, γ ≤ inner ℝ (p.2.1 (p.1 k)) u)
    (raw : WeightedJetBound J w (E₀.equation R i).domain ((R i.val).packet.templateRaw slots) slow)
    («D» : ℝ) (target : ForcingJet J w (E₀.equation R i).domain (E₀.equation R i).domain
      (H₁.chartRead i) (‖integerFeedbackStressRead (E₀.equation R i).stress‖*«D»)) :
    let N := E₀.equation R i
    let G := E₀.gaussian R order i
    let F := fitMeanField (E₀.cover R i) 1 0 (fun z => N.readGlobalMeanTensor H₁.tensorField z.val)
    let price := ‖integerFeedbackStressRead N.stress‖*«D»
    let K := materialSheetPrice (StrongDual ℝ S) n count M₀ γ positive
    ∀ a : Fin (R i.val).packet.count,
      let Δ := H₁.densityRead R E₀ order 1 0 i a
      ForcingJet J w N.domain N.domain Δ ((2:ℝ)^J*((J.factorial:ℝ)*K J*slow^J)*price) ∧
      ∀ z : N.domain, Δ z.val = F z (G.labels z a).1 (G.labels z a).2 ∧
        |Δ z.val| ≤ K 0 * ‖N.readGlobalMeanTensor H₁.tensorField z.val‖ ∧
        |Δ z.val| ≤ K 0 * (‖integerFeedbackStressRead tensor‖*«D») := by
  intro N G F price K a Δ
  have same := H₁.densityRead_spec R E₀ order 1 0 i a
  have bought := H₁.densityRead_paid R E₀ order 1 0 i slots count hm M₀ γ positive
    J w N.domain Subset.rfl slow price one value margin raw target.budget.2 a
  have nn : 0 ≤ price := target.budget.2.1
  have smooth : ContDiffOn ℝ ∞ Δ N.domain := same.1.contDiffOn
  refine ⟨⟨smooth,smooth.of_le (by simp),?_⟩,?_⟩
  · simp only [ite_self,norm_zero,max_eq_right nn] at bought
    exact bought
  intro z
  refine ⟨same.2 z,?_⟩
  have pt : ({z.val} : Set X) ⊆ N.domain := singleton_subset_iff.mpr z.property
  have aux : WeightedJetBound 0 w {z.val} ((R i.val).packet.templateRaw slots) slow :=
    ⟨raw.1,fun k hk y hy => raw.2 k (hk.trans (Nat.zero_le _)) y (pt hy)⟩
  have val : WeightedJetBound 0 w {z.val} (H₁.chartRead i) ‖H₁.chartRead i z.val‖ := by
    refine ⟨norm_nonneg _,?_⟩
    intro k hk y hy
    have eq : y = z.val := hy
    subst y
    simp only [Nat.eq_zero_of_le_zero hk,pow_zero,one_mul,norm_iteratedFDeriv_zero,le_rfl]
  have point := H₁.densityRead_paid R E₀ order 1 0 i slots count hm M₀ γ positive
    0 w {z.val} pt slow _ one value margin aux val a
  have cost : |Δ z.val| ≤ K 0 * ‖H₁.chartRead i z.val‖ := by
    simpa only [Δ,K,pow_zero,one_mul,mul_one,Nat.factorial_zero,Nat.cast_one,
      norm_iteratedFDeriv_zero,Real.norm_eq_abs,ite_self,norm_zero,max_eq_right (norm_nonneg _)] using
      point.2 0 le_rfl z.val (mem_singleton _)
  refine ⟨?_,?_⟩
  · rw [H₁.same i z.property] at cost
    exact cost
  have upper : WeightedJetBound 0 w {z.val} (H₁.chartRead i) price :=
    ⟨nn,fun k hk y hy => target.budget.2.2 k (hk.trans (Nat.zero_le _)) y (pt hy)⟩
  have uniform := H₁.densityRead_paid R E₀ order 1 0 i slots count hm M₀ γ positive
    0 w {z.val} pt slow price one value margin aux upper a
  have cap : |Δ z.val| ≤ K 0 * price := by
    simpa only [Δ,K,pow_zero,one_mul,mul_one,Nat.factorial_zero,Nat.cast_one,
      norm_iteratedFDeriv_zero,Real.norm_eq_abs,ite_self,norm_zero,max_eq_right nn] using
      uniform.2 0 le_rfl z.val (mem_singleton _)
  have stress : N.stress = tensor := (R i.val).tensor_eq
  have eqPrice : price = ‖integerFeedbackStressRead tensor‖*«D» :=
    congrArg (fun A : S ≃ₗ[ℝ] SymmetricSquare X => ‖integerFeedbackStressRead A‖*«D») stress
  rw [eqPrice] at cap
  exact cap

/-- A common fraction of the signed leading response can be folded into
the existing square root. The residual is exactly the signed response
times the measured difference of the two native Grams. -/
theorem registered_same_phase_rebalance {site : Site} (T U : FixedGaussianMaterial site)
    (z : X) (d : Pos) (u v : X) (Z : Set X) (k : ℕ) (fee : ℝ)
    (strength Δ ε bill : ℝ) (pos : 0 < ε) (reserve : 1/2+ε ≤ strength) (paid : |Δ| ≤ bill) :
    let e : Pos := ⟨1,one_pos⟩
    let read := fun (B : FixedGaussianMaterial site) (w : X) =>
      registeredNativeGram (site:=site) B (z+(d:ℝ) • w) u v
    let t := registeredRebalanceScale ε bill
    let root := Real.sqrt (max 0 (strength+t*Δ))
    1/2 ≤ strength+t*Δ ∧ root^2 = strength+t*Δ ∧
      (bill ≤ ε → root^2 = strength+Δ) ∧
      (ForcingJet k e univ Z (read U - read T) fee →
        ForcingJet k e univ Z
          (fun w => root^2*read U w - strength*read U w - t*Δ*read T w) (min ε bill*fee)) := by
  intro e read t root
  obtain ⟨tp,tone,cash,full⟩ := registered_rebalance_scale ε bill pos
  have cap : |t*Δ| ≤ ε := by
    rw [abs_mul,abs_of_pos tp]
    exact (mul_le_mul_of_nonneg_left paid tp.le).trans cash
  have cap' : |t*Δ| ≤ min ε bill := by
    refine le_min cap ?_
    rw [abs_mul,abs_of_pos tp]
    exact (mul_le_of_le_one_left (abs_nonneg _) tone).trans paid
  have floor : 1/2 ≤ strength+t*Δ := by linarith only [reserve,(abs_le.mp cap).1]
  have nn : 0 ≤ strength+t*Δ := le_trans (by norm_num) floor
  have same : root^2 = strength+t*Δ := by
    dsimp only [root]
    rw [max_eq_right nn,Real.sq_sqrt nn]
  refine ⟨floor,same,fun fits => ?_,?_⟩
  · have tt : t = 1 := full fits
    rw [same,tt,one_mul]
  intro diff
  have eq : (fun w => root^2*read U w - strength*read U w - t*Δ*read T w) =
      (t*Δ) • (read U - read T) := by
    funext w
    rw [same,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [eq]
  exact (ForcingJet.scale isOpen_univ (subset_univ Z) (t*Δ) diff).increase
    (mul_le_mul_of_nonneg_right cap' diff.budget.2.1)

#print axioms ReachedGaussianPartition.registered_density_reserve
#print axioms ReachedGaussianPartition.registered_signed_sheet
#print axioms registered_rebalance_scale
#print axioms registered_same_phase_rebalance


section RegisteredGain
variable {S₀ : Type} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]

def registeredGainVelocity (P Q : X → Y) (ξ : StrongDual ℝ X) (d : Pos) (w : X) : X →L[ℝ] Y :=
  (d:ℝ) • fderiv ℝ P w - ξ.smulRight (Q w)

def registeredGainChart {site : Site} (T : FixedGaussianMaterial site) (w : X) : X :=
  T.center + (T.width:ℝ) • w

def registeredGainDerivative {site : Site} (T : FixedGaussianMaterial site) (w : X) : X →L[ℝ] Y :=
  fderiv ℝ (site.reference ∘ (T.chart.symm : X → M)) (registeredGainChart T w)

def registeredGainHalf {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (P Q : X → Y) (w : X) : StrongDual ℝ S₀ :=
  site.σ⁻¹ • integerFeedbackStressRead j (registeredKRead (registeredGainDerivative T w)
    (registeredGainVelocity P Q T.frequency T.width w))

/-- The negative full row in the original tensor coordinates. The inverse
consumes half of this row on the moving projection. -/
def registeredGainRow {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (w : X) : S₀ →L[ℝ] ℂ :=
  let P := registeredCoreProfile T false
  let Q := registeredCoreProfile T true
  (-2:ℝ) • (Complex.ofRealCLM.comp (registeredGainHalf T j P Q w) +
    Complex.I • Complex.ofRealCLM.comp (registeredGainHalf T j Q (-P) w))

private theorem registered_gain_velocity {site : Site} (T : FixedGaussianMaterial site) (x v : X) :
    let d := T.width
    let z := T.center
    let ξ := T.frequency
    let w := GaussianPrimary.offset z d x
    let t := ξ (x-z)/(d:ℝ)^2
    let P := registeredCoreProfile T false
    let Q := registeredCoreProfile T true
    fderiv ℝ T.nativeReal x v =
      Real.cos t • registeredGainVelocity P Q ξ d w v -
      Real.sin t • registeredGainVelocity Q (-P) ξ d w v := by
  intro d z ξ w t P Q
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.cosine_regular)
  have sq : ContDiff ℝ ∞ Q :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.sine_regular)
  have factor : gaugeWave P Q ξ d z = (d:ℝ) • T.nativeReal := by
    funext y
    rw [Pi.smul_apply,registered_K_rotation T]
    dsimp only [gaugeWave,GaussianPrimary.phase,P,Q,d,z,ξ]
    module
  have eq := (gaugeWaveRead P Q sp sq ξ d z x).2 v
  have sr : ContDiff ℝ ∞ T.nativeReal := T.spatialSite.local_smooth.1
  have diff : fderiv ℝ ((d:ℝ) • T.nativeReal) x = (d:ℝ) • fderiv ℝ T.nativeReal x :=
    ((sr.differentiable (by simp) x).hasFDerivAt.const_smul _).fderiv
  rw [factor,diff,ContinuousLinearMap.smul_apply] at eq
  have cancel {a b : Y} (h : (d:ℝ) • a = (d:ℝ) • b) : a = b := by
    simpa only [inv_smul_smul₀ d.property.ne'] using congrArg (fun v : Y => (d:ℝ)⁻¹ • v) h
  exact cancel eq

set_option maxHeartbeats 3600000 in
theorem registered_gain_row_exact {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (x : X) (hx : x ∈ T.chart.target) (u v : X) :
    let w := GaussianPrimary.offset T.center T.width x
    let t := T.frequency (x-T.center)/(T.width:ℝ)^2
    let carrier := Complex.exp (Complex.I * (t:ℂ))
    let test := j.symm (symmetricSquareProduct X u v)
    T.spatialSite.sourceProjection site.reference site.σ u v x +
      (carrier * registeredGainRow T j w test).re = 0 := by
  intro w t carrier test
  let P := registeredCoreProfile T false
  let Q := registeredCoreProfile T true
  let J := registeredGainDerivative T w
  let R := registeredGainVelocity P Q T.frequency T.width w
  let I := registeredGainVelocity Q (-P) T.frequency T.width w
  have back : registeredGainChart T w = x := by
    unfold registeredGainChart w GaussianPrimary.offset
    rw [smul_inv_smul₀ T.width.property.ne',add_comm,sub_add_cancel]
  have read := (registered_joint_form_data T).2.2 u v hx
  have idJ : J = fderiv ℝ (site.reference ∘ (T.chart.symm : X → M)) x := by
    unfold J registeredGainDerivative
    rw [back]
  have phys : T.spatialSite.sourceProjection site.reference site.σ u v x =
      site.σ⁻¹ * (inner ℝ (J u) (fderiv ℝ T.nativeReal x v) +
        inner ℝ (J v) (fderiv ℝ T.nativeReal x u)) := by
    rw [idJ]
    exact read
  have vel (a : X) : fderiv ℝ T.nativeReal x a = Real.cos t • R a - Real.sin t • I a :=
    registered_gain_velocity T x a
  have half (A B : X → Y) :
      registeredGainHalf T j A B w test = site.σ⁻¹ *
        ((inner ℝ (J u) (registeredGainVelocity A B T.frequency T.width w v) +
          inner ℝ (J v) (registeredGainVelocity A B T.frequency T.width w u))/2) := by
    unfold registeredGainHalf test
    rw [ContinuousLinearMap.smul_apply,integerFeedbackStressRead_product]
    rfl
  have re : carrier.re = Real.cos t := by
    rw [show carrier = Complex.exp ((t:ℂ)*Complex.I) by unfold carrier; rw [mul_comm]]
    exact Complex.exp_ofReal_mul_I_re t
  have im : carrier.im = Real.sin t := by
    rw [show carrier = Complex.exp ((t:ℂ)*Complex.I) by unfold carrier; rw [mul_comm]]
    exact Complex.exp_ofReal_mul_I_im t
  rw [phys,vel,vel]
  simp only [registeredGainRow,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,half,Complex.ofRealCLM_apply,Complex.mul_re,Complex.mul_im,
    re,im,Complex.add_re,Complex.add_im,Complex.real_smul,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,smul_eq_mul,inner_sub_right,real_inner_smul_right]
  dsimp only [R,I,P,Q]
  ring

#print axioms registered_gain_row_exact

def registeredGainDomain {site : Site} (T : FixedGaussianMaterial site) : Set X :=
  registeredGainChart T ⁻¹' T.chart.target

def registeredGainWindow {site : Site} (T : FixedGaussianMaterial site) : Set X :=
  GaussianPrimary.offset T.center T.width '' T.body

theorem registered_gain_window {site : Site} (T : FixedGaussianMaterial site) :
    IsOpen (registeredGainDomain T) ∧ IsCompact (registeredGainWindow T) ∧
      registeredGainWindow T ⊆ registeredGainDomain T ∧
      ContDiffOn ℝ ∞ (registeredGainDerivative T) (registeredGainDomain T) := by
  have chart : ContDiff ℝ ∞ (registeredGainChart T) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have off : ContDiff ℝ ∞ (GaussianPrimary.offset T.center T.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have sf : ContDiffOn ℝ ∞ (site.reference ∘ (T.chart.symm : X → M)) T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  refine ⟨T.chart.open_target.preimage chart.continuous,
    (primaryCutoffBody_compact T.cutoff T.compact T.center T.width).image off.continuous,?_,
    (sf.fderiv_of_isOpen T.chart.open_target (m:=∞) (by simp)).comp chart.contDiffOn (fun _ h => h)⟩
  rintro _ ⟨x,hx,rfl⟩
  change T.center + (T.width:ℝ) • ((T.width:ℝ)⁻¹ • (x-T.center)) ∈ T.chart.target
  rw [smul_inv_smul₀ T.width.property.ne',add_comm,sub_add_cancel]
  exact T.target hx

theorem registered_gain_off {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (w : X) (hw : w ∉ registeredGainWindow T) :
    registeredGainRow T j w = 0 := by
  have off : w ∉ tsupport T.cutoff := fun h => hw
    ⟨T.center+(T.width:ℝ) • w,⟨w,h,rfl⟩,GaussianPrimary.offset_centered T.width.property.ne' _ _⟩
  have gone (i : Bool) : registeredCoreProfile T i =ᶠ[𝓝 w] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with y hy
    change T.cutoff y = 0 at hy
    cases i <;> simp [registeredCoreProfile,FixedGaussianMaterial.realShape,
      FixedGaussianMaterial.imagShape,hy]
  have vanish (P Q : X → Y) (p : P =ᶠ[𝓝 w] 0) (q : Q w = 0) :
      registeredGainHalf T j P Q w = 0 := by
    have dp : fderiv ℝ P w = 0 := by simpa using (p.fderiv (𝕜:=ℝ)).eq_of_nhds
    have zero : registeredGainVelocity P Q T.frequency T.width w = 0 := by
      ext v : 1
      simp [registeredGainVelocity,dp,q]
    simp [registeredGainHalf,zero]
  have r := vanish _ (registeredCoreProfile T true) (gone false) (gone true).eq_of_nhds
  have i := vanish _ (-registeredCoreProfile T false) (gone true)
    (by rw [Pi.neg_apply,(gone false).eq_of_nhds,Pi.zero_apply,neg_zero])
  simp [registeredGainRow,r,i]

def registeredGainLift (i : Bool) :
    StrongDual ℝ S₀ →L[ℝ] (S₀ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ S₀ ℝ ℂ)
    (if i then Complex.I • Complex.ofRealCLM else Complex.ofRealCLM)

def registeredGainPrice {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) : ℝ :=
  let A := registeredTransitionShape T N
  let G := registeredWindowCost N ⟨1,one_pos⟩ (registeredGainWindow T) (registeredGainDerivative T)
  let L := ContinuousLinearMap.smulRightL ℝ X Y T.frequency
  let V := |(T.width:ℝ)| * A + ‖L‖*A
  let H := |site.σ⁻¹| * (‖integerFeedbackStressRead j‖*(2^N*G*V))
  |(-2:ℝ)| * (‖registeredGainLift (S₀:=S₀) false‖*H + ‖registeredGainLift (S₀:=S₀) true‖*H)

set_option maxHeartbeats 4200000 in
theorem registered_gain_row_jet {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) :
    ForcingJet N ⟨1,one_pos⟩ (registeredGainDomain T) (registeredGainWindow T)
      (registeredGainRow T j) (registeredGainPrice T j N) := by
  let U := registeredGainDomain T
  let Z := registeredGainWindow T
  let ell : Pos := ⟨1,one_pos⟩
  let P := registeredCoreProfile T false
  let Q := registeredCoreProfile T true
  let A := registeredTransitionShape T N
  obtain ⟨op,compact,sub,sd⟩ := registered_gain_window T
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.cosine_regular)
  have sq : ContDiff ℝ ∞ Q :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.sine_regular)
  have p : ForcingJet (N+1) ell U Z P A := registered_trim_jet
    ((registered_window_jet (N+1) ell Z univ P compact isOpen_univ (subset_univ _) sp.contDiffOn).1.increase
      (le_max_left _ (registeredWindowCost (N+1) ell Z Q))) (subset_univ U) (Subset.refl Z)
  have q : ForcingJet (N+1) ell U Z Q A := registered_trim_jet
    ((registered_window_jet (N+1) ell Z univ Q compact isOpen_univ (subset_univ _) sq.contDiffOn).1.increase
      (le_max_right (registeredWindowCost (N+1) ell Z P) _)) (subset_univ U) (Subset.refl Z)
  have g := (registered_window_jet N ell Z U _ compact op sub sd).1
  let L := ContinuousLinearMap.smulRightL ℝ X Y T.frequency
  have half {R I : X → Y} (r : ForcingJet (N+1) ell U Z R A)
      (i : ForcingJet (N+1) ell U Z I A) :
      ForcingJet N ell U Z (registeredGainHalf T j R I)
        (|site.σ⁻¹| * (‖integerFeedbackStressRead j‖*(2^N*
          registeredWindowCost N ell Z (registeredGainDerivative T)*(|(T.width:ℝ)| * A + ‖L‖*A)))) := by
    have dr : ForcingJet N ell U Z (fderiv ℝ R) A := by
      apply ForcingJet.derivative op r.smooth r.budget.2.1
      intro k hk w hw
      simpa [ell] using r.budget.2.2 (k+1) (Nat.succ_le_succ hk) w hw
    have v := ForcingJet.sub op sub (ForcingJet.scale op sub (T.width:ℝ) dr)
      (ForcingJet.linear op sub L (registered_lower_jet i))
    exact ForcingJet.scale op sub site.σ⁻¹ (ForcingJet.linear op sub (integerFeedbackStressRead j)
      (ForcingJet.bilinear op sub registeredKRead registered_K_norm g v))
  exact ForcingJet.scale op sub (-2:ℝ) (ForcingJet.add op sub
    (ForcingJet.linear op sub (registeredGainLift false) (half p q))
    (ForcingJet.linear op sub (registeredGainLift true) (half q (ForcingJet.neg op sub p))))

#print axioms registered_gain_window
#print axioms registered_gain_off
#print axioms registered_gain_row_jet

variable {K₀ I₀ : Type} [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
  [FiniteDimensional ℝ K₀] [Fintype I₀]

private theorem registered_gain_fixed {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (A : X → S₀ →L[ℝ] S₀)
    {U : Set X} (op : IsOpen U) (sub : registeredGainWindow T ⊆ U)
    (inside : U ⊆ registeredGainDomain T) (smooth : ContDiffOn ℝ ∞ A U) (q : S₀) (N : ℕ) :
    let Z := registeredGainWindow T
    let ell : Pos := ⟨1,one_pos⟩
    let G := registeredWindowCost N ell Z A
    ForcingJet N ell U Z (fun y => (-1/2:ℝ) • registeredGainRow T j y (A y q))
      (|(-1/2:ℝ)| * (2^N*registeredGainPrice T j N*(‖q‖*G))) := by
  intro Z ell G
  have compact := (registered_gain_window T).2.1
  have proj := (registered_window_jet N ell Z U A compact op sub smooth).1
  let ev : (S₀ →L[ℝ] S₀) →L[ℝ] S₀ := ContinuousLinearMap.apply ℝ S₀ q
  have short : ‖ev‖ ≤ ‖q‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun L => (L.le_opNorm _).trans_eq (mul_comm _ _))
  have test := (ForcingJet.linear op sub ev proj).increase (mul_le_mul_of_nonneg_right short proj.budget.2.1)
  exact ForcingJet.scale op sub (-1/2:ℝ) (ForcingJet.bilinear op sub
    (ContinuousLinearMap.id ℝ (S₀ →L[ℝ] ℂ)) ContinuousLinearMap.norm_id_le
    (registered_trim_jet (registered_gain_row_jet T j N) inside (Subset.refl Z)) test)

set_option maxHeartbeats 4800000 in
/-- Initial Schwartz input for the same two harmonic slots. The moving
projection is taken before the two tests. Both price indices are
chosen after the field, so the same field serves every grade. -/
theorem registered_gain_first_input {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (A : X → S₀ →L[ℝ] S₀)
    {U : Set X} (op : IsOpen U) (sub : registeredGainWindow T ⊆ U)
    (inside : U ⊆ registeredGainDomain T) (smooth : ContDiffOn ℝ ∞ A U)
    (incl : K₀ →L[ℝ] S₀) (basis : Module.Basis I₀ ℝ K₀) (tests : Fin 2 → K₀) :
    let Z := registeredGainWindow T
    let ell : Pos := ⟨1,one_pos⟩
    let R := max 1 (registeredWindowCost 0 ell Z (id : X → X))
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ K₀ ℂ (basis.coord i).toContinuousLinearMap
    let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
    let re := (ContinuousLinearMap.compL ℝ K₀ ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ K₀ ℂ ℝ) Complex.imCLM
    ∃ F : SchwartzMap X (K₀ →L[ℝ] ℂ),
      let input := fun i => SchwartzMap.postcompCLM (evaluate i) F
      let r := SchwartzMap.postcompCLM re F
      let s := SchwartzMap.postcompCLM im F
      tsupport (F : X → K₀ →L[ℝ] ℂ) ⊆ Z ∧
      (∀ y ∈ U, ∀ q, F y q = registeredGainRow T j y (A y (incl q))/2) ∧
      (∀ i y, input i y = (r y (tests i) : ℂ) + Complex.I * (s y (tests i) : ℂ)) ∧
      (∀ χ : X → ℝ, (∀ y ∈ Z, χ y = 1) → ∀ y ∈ U, ∀ q,
        (χ y : ℂ) * ((r y q : ℂ) + Complex.I * (s y q : ℂ)) =
          registeredGainRow T j y (A y (incl q))/2) ∧
      ∀ ids : Finset (ℕ × ℕ),
        let N := ids.sup Prod.snd
        let G := registeredWindowCost N ell Z A
        let fee := fun i => R^(ids.sup Prod.fst) *
          (|(-1/2:ℝ)| * (2^N*registeredGainPrice T j N*(‖incl (basis i)‖*G)))
        let price := ∑ i, ‖attach i‖ * fee i
        (∀ i, (ids.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) ≤ ‖evaluate i‖ * price) ∧
        (ids.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ K₀))) r ≤ ‖re‖ * price ∧
        (ids.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ K₀))) s ≤ ‖im‖ * price := by
  classical
  intro Z ell R attach evaluate re im
  have compact := (registered_gain_window T).2.1
  let rem := fun y => ((-1/2:ℝ) • ((registeredGainRow T j y).comp ((A y).comp incl))).toLinearMap
  have bill (i : I₀) (N : ℕ) : ForcingJet N ell U Z (fun y => rem y (basis i))
      (|(-1/2:ℝ)| * (2^N*registeredGainPrice T j N*
        (‖incl (basis i)‖*registeredWindowCost N ell Z A))) :=
    registered_gain_fixed T j A op sub inside smooth (incl (basis i)) N
  have zero (y : X) (_ : y ∈ U) (hy : y ∉ Z) (i : I₀) : rem y (basis i) = 0 := by
    change (-1/2:ℝ) • registeredGainRow T j y (A y (incl (basis i))) = 0
    rw [registered_gain_off T j y hy]
    simp
  obtain ⟨F,supp,read,link,gate,prices⟩ := registered_harmonic_next_input op compact sub
    basis tests rem (fun i => (bill i 0).smooth) zero
  have half (y : X) (q : K₀) : -rem y q = registeredGainRow T j y (A y (incl q))/2 := by
    change -((-1/2:ℝ) • registeredGainRow T j y (A y (incl q))) = _
    rw [Complex.real_smul]
    push_cast
    ring
  refine ⟨F,?_⟩
  intro input r s
  refine ⟨supp,fun y hy q => (read y hy q).trans (half y q),link,
    fun χ hχ y hy q => (gate χ hχ y hy q).trans (half y q),?_⟩
  intro ids N G fee price
  have one : 1 ≤ R := le_max_left _ _
  have nn := zero_le_one.trans one
  apply prices ids fee (fun i => mul_nonneg (pow_nonneg nn _) (bill i N).budget.2.1)
  intro i k l h y hy
  have hl : l ≤ N := Finset.le_sup (f:=Prod.snd) h
  have hk : k ≤ ids.sup Prod.fst := Finset.le_sup (f:=Prod.fst) h
  have jet := (bill i N).budget.2.2 l hl y hy
  change (1:ℝ)^l * _ ≤ _ at jet
  rw [one_pow,one_mul] at jet
  have coord := (registered_window_jet 0 ell Z univ (id : X → X) compact isOpen_univ
    (subset_univ _) contDiff_id.contDiffOn).1.budget.2.2 0 le_rfl y hy
  have radius : ‖y‖ ≤ R := by
    apply le_max_of_le_right
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul,id_eq] using coord
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) radius k).trans
    (pow_le_pow_right₀ one hk)) jet (norm_nonneg _) (pow_nonneg nn _)

#print axioms registered_gain_first_input

/-- Test the finite harmonic feedback on the actual strain, without any
initial projection error left over. Only the last kernel error and the
truncated change of projection survive. -/
theorem registered_gain_feedback {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (x : X) (hx : x ∈ T.chart.target) (u v : X)
    (A : X → S₀ →L[ℝ] S₀) (incl : K₀ →L[ℝ] S₀) (back : S₀ →L[ℝ] K₀)
    (F : SchwartzMap X (K₀ →L[ℝ] ℂ))
    {U : Set X} (hit : GaussianPrimary.offset T.center T.width x ∈ U)
    (input : ∀ y ∈ U, ∀ q, F y q = registeredGainRow T j y (A y (incl q))/2)
    {N : ℕ} (hom : Fin (N+1) → S₀ →L[ℝ] ℂ) (rem : Fin (N+1) → K₀ →ₗ[ℝ] ℂ) (depth : ℕ) :
    let w := GaussianPrimary.offset T.center T.width x
    let t := T.frequency (x-T.center)/(T.width:ℝ)^2
    let carrier := Complex.exp (Complex.I * (t:ℂ))
    let test := j.symm (symmetricSquareProduct X u v)
    let row := registeredGainRow T j w
    let B := incl.comp back
    let H := A w
    let q := registeredProjectionSeries (H-B) test depth
    let drift := -(H ((⇑(H-B))^[depth+1] test))
    (∀ a, H (H a) = H a) →
    (∀ a, hom 0 (H (B a)) = carrier * (F w (back a) + rem 0 (back a))) →
    (∀ i : Fin N, ∀ a, hom i.succ (H (B a)) =
      carrier * (-rem i.castSucc (back a) + rem i.succ (back a))) →
    T.spatialSite.sourceProjection site.reference site.σ u v x +
        (carrier * (row test - row (H test)) + 2 * (∑ i, hom i (H test))).re =
      (2*carrier*rem (Fin.last N) (back q) + carrier*row drift - 2*((∑ i, hom i) drift)).re := by
  intro w t carrier test row B H q drift idem first nextStep
  have start (a : S₀) : hom 0 (H (B a)) = carrier * (row (H (B a))/2 + rem 0 (back a)) := by
    rw [first,input w hit] <;> rfl
  have sum := registered_harmonic_feedback H B idem back carrier row hom rem start nextStep test depth
  have paid : T.spatialSite.sourceProjection site.reference site.σ u v x +
      (carrier * row test).re = 0 := registered_gain_row_exact T j x hx u v
  rw [← sum,Complex.sub_re]
  linarith only [paid]

#print axioms registered_gain_feedback

def registeredGainPhase {site : Site} (T : FixedGaussianMaterial site) (w : X) : ℂ :=
  Complex.exp (Complex.I * ((T.frequency w/(T.width:ℝ):ℝ):ℂ))

def registeredGainPhasePrice {site : Site} (T : FixedGaussianMaterial site) (N : ℕ) : ℝ :=
  ‖Complex.ofRealCLM‖*(max 1 ‖T.frequency‖)^N +
    ‖Complex.I • Complex.ofRealCLM‖*(max 1 ‖T.frequency‖)^N

theorem registered_gain_phase_jet {site : Site} (T : FixedGaussianMaterial site) (N : ℕ) :
    ForcingJet N T.width univ univ (registeredGainPhase T) (registeredGainPhasePrice T N) := by
  obtain ⟨c,s⟩ := registered_K_trig T.frequency 0 T.width N
  apply ForcingJet.congr isOpen_univ (Subset.refl univ) (ForcingJet.add isOpen_univ (Subset.refl univ)
    (ForcingJet.linear isOpen_univ (Subset.refl univ) Complex.ofRealCLM c)
    (ForcingJet.linear isOpen_univ (Subset.refl univ) (Complex.I • Complex.ofRealCLM) s))
  intro w _
  let t := T.frequency w/(T.width:ℝ)
  have eq : registeredGainPhase T w = Complex.exp ((t:ℂ)*Complex.I) :=
    congrArg Complex.exp (mul_comm _ _)
  rw [eq]
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    GaussianPrimary.phase,t,Complex.mul_re,Complex.mul_im]

private theorem registered_gain_physical {site : Site} (T : FixedGaussianMaterial site)
    {N : ℕ} {U : Set X} {f : X → ℂ} {K : ℝ} (op : IsOpen U)
    (sub : registeredGainWindow T ⊆ U) (jet : ForcingJet N T.width U (registeredGainWindow T) f K) :
    let δ : Pos := ⟨(T.width:ℝ)^2,pow_pos T.width.property _⟩
    let off := GaussianPrimary.offset T.center T.width
    ForcingJet N δ (off ⁻¹' U) T.body (fun x => (f (off x)).re) (‖Complex.reCLM‖*K) := by
  intro δ off
  let d := T.width
  let z := T.center
  have smooth : ContDiff ℝ ∞ off := (contDiff_id.sub contDiff_const).const_smul _
  have so := op.preimage smooth.continuous
  have here : T.body ⊆ off ⁻¹' U := fun x hx => sub ⟨x,hx,rfl⟩
  have raw : ForcingJet N δ (off ⁻¹' U) T.body (f ∘ off) K := by
    have sm : ContDiffOn ℝ ∞ (f ∘ off) (off ⁻¹' U) :=
      jet.smooth.comp smooth.contDiffOn (fun _ h => h)
    have same : (fun y => (f ∘ off) (z+(d:ℝ) • y)) = f :=
      funext fun y => congrArg f (GaussianPrimary.offset_centered d.property.ne' z y)
    refine ⟨sm,sm.of_le (by simp),jet.budget.2.1,?_⟩
    intro k hk x hx
    let y := off x
    have back : z+(d:ℝ) • y = x := by
      change z+(d:ℝ) • ((d:ℝ)⁻¹ • (x-z)) = x
      rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
    have b : (d:ℝ)^k * ‖iteratedFDeriv ℝ k f y‖ ≤ K :=
      jet.budget.2.2 k hk y ⟨x,hx,rfl⟩
    rw [← same,registered_affine_jet_norm,back,← mul_assoc,← mul_pow,← pow_two] at b
    exact b
  exact ForcingJet.linear so here Complex.reCLM raw

set_option maxHeartbeats 6000000 in
/-- The homogeneous rows live on the normalized window. Undo the offset
and cancel the actual source before testing at the physical wavelength.
The coefficient of h³ still includes the fixed-depth prices. -/
theorem registered_gain_physical_return {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (u v : X)
    {J L₀ stage : ℕ} (depth : L₀ = nativeGridFeedbackDepth n stage)
    {b gap κ D₀ : ℝ} (tiny : (T.width:ℝ) ≤ 1/2)
    (fit : (T.width:ℝ) ≤ b) (one : b ≤ 1) (pg : 0 < gap) (nk : 0 ≤ κ) (nd : 0 ≤ D₀)
    (window : (T.width:ℝ)/(b*min 1 gap) ≤ D₀*site.amplitude^(physicalFeedbackGain stage))
    {U : Set X} (op : IsOpen U) (sub : registeredGainWindow T ⊆ U) (inside : U ⊆ registeredGainDomain T)
    (A : X → S₀ →L[ℝ] S₀) (incl : K₀ →L[ℝ] S₀) (back : S₀ →L[ℝ] K₀)
    (basis : Module.Basis I₀ ℝ K₀)
    (F : SchwartzMap X (K₀ →L[ℝ] ℂ))
    (input : ∀ y ∈ U, ∀ q, F y q = registeredGainRow T j y (A y (incl q))/2)
    (hom : Fin (L₀+1) → X → S₀ →L[ℝ] ℂ) (rem : Fin (L₀+1) → X → K₀ →ₗ[ℝ] ℂ)
    (fee : Fin (L₀+1) → I₀ → ℝ) (C Δ M₀ : ℝ) (H : Fin (L₀+1) → ℝ) :
    let d := T.width
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let Z := registeredGainWindow T
    let off := GaussianPrimary.offset T.center d
    let test := j.symm (symmetricSquareProduct X u v)
    let B := incl.comp back
    let phase := registeredGainPhase T
    let row := registeredGainRow T j
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := fun a => ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * 2)) * fee a i
    let g := κ*(registeredHarmonicScale (δ:ℝ) 1/min 1 (2*b)*(1+gap⁻¹))
    let bill := doubleReturnResidualFee J (registeredGainPhasePrice T J) M₀
      (registeredGainPrice T j J) (∑ i, H i) ((2:ℝ)^J*C)
    let response := fun y => phase y * (row y test - row y (A y test)) +
      2 * (∑ i, hom i y (A y test))
    (∀ y ∈ U, ∀ a, A y (A y a) = A y a) →
    (∀ y ∈ U, ∀ a, hom 0 y (A y (B a)) =
      phase y * (F y (back a) + rem 0 y (back a))) →
    (∀ y ∈ U, ∀ i : Fin L₀, ∀ a, hom i.succ y (A y (B a)) =
      phase y * (-rem i.castSucc y (back a) + rem i.succ y (back a))) →
    (∀ a i, ForcingJet J d U Z (fun y ↦ rem a y (basis i)) (fee a i)) →
    ForcingJet J d U Z A C → ForcingJet J d U Z (fun y ↦ A y-B) Δ →
    (2:ℝ)^J*Δ ≤ 1/2 → (∀ i, ForcingJet J d U Z (hom i) (H i)) →
    0 ≤ M₀ → (2:ℝ)^J*Δ ≤ g → price 0 ≤ M₀*g →
    (∀ i : Fin L₀, price i.succ ≤ price i.castSucc*g) →
    ForcingJet J δ (off ⁻¹' U) T.body
      (fun x => T.spatialSite.sourceProjection site.reference site.σ u v x + (response (off x)).re)
      (‖Complex.reCLM‖*(bill * (κ*(4*D₀))^(L₀+1) * site.amplitude^(3:ℝ) * ‖test‖)) := by
  intro d δ Z off test B phase row read price g bill response idem first nextStep fixed proj diff
    small stress nm slide start step
  have sq : Real.sqrt (δ:ℝ) = (d:ℝ) := Real.sqrt_sq d.property.le
  have forcing : ForcingJet J d U Z row (registeredGainPrice T j J) := by
    have raw := (registered_gain_row_jet T j J).change_width (v:=d)
      (le_refl J) inside (Subset.refl Z)
    have le : (d:ℝ) ≤ 1 := fit.trans one
    simpa only [div_one,max_eq_left le,one_pow,one_mul] using raw
  have carrier : ForcingJet J d U Z phase (registeredGainPhasePrice T J) :=
    registered_trim_jet (registered_gain_phase_jet T J) (subset_univ U) (subset_univ Z)
  have firstRow (y : X) (hy : y ∈ U) (a : S₀) : hom 0 y (A y (B a)) =
      phase y * (row y (A y (B a))/2 + rem 0 y (back a)) := by
    rw [first y hy,input y hy] <;> rfl
  have paid := ForcingJet.registered_harmonic_high_gain (m:=1) (W:=(δ:ℝ))
    depth site.positive site.small le_rfl (by norm_num) δ.property
    (by rw [sq]; exact tiny) (by rw [sq]; exact fit) one pg nk nd
    (by rw [sq]; exact window) op sub A B idem back basis phase row hom rem fee C Δ
    (registeredGainPhasePrice T J) (registeredGainPrice T j J) M₀ H firstRow nextStep
    fixed proj diff small carrier forcing stress nm slide start step test
  have so : ContDiff ℝ ∞ off := (contDiff_id.sub contDiff_const).const_smul _
  have here : T.body ⊆ off ⁻¹' U := fun x hx => sub ⟨x,hx,rfl⟩
  apply ForcingJet.congr (op.preimage so.continuous) here (registered_gain_physical T op sub paid)
  intro x hx
  have hx' : x ∈ T.chart.target := by
    have home := inside (show off x ∈ U from hx)
    change T.center + (d:ℝ) • ((d:ℝ)⁻¹ • (x-T.center)) ∈ T.chart.target at home
    rwa [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel] at home
  have clock : phase (off x) = Complex.exp (Complex.I *
      ((T.frequency (x-T.center)/(d:ℝ)^2:ℝ):ℂ)) := by
    dsimp only [phase,registeredGainPhase,off,GaussianPrimary.offset,d]
    rw [map_smul,smul_eq_mul,div_eq_inv_mul,div_eq_inv_mul,inv_pow,pow_two,mul_assoc]
  have exactRow : T.spatialSite.sourceProjection site.reference site.σ u v x +
      (phase (off x) * row (off x) test).re = 0 := by
    rw [clock]
    exact registered_gain_row_exact T j x hx' u v
  change _ = (response (off x) - phase (off x) * row (off x) test).re
  rw [Complex.sub_re]
  linarith only [exactRow]

#print axioms registered_gain_phase_jet
#print axioms registered_gain_physical_return

section RegisteredHarmonicDilation

/-- Input and complement prices are transferred using the derivative
index of the requested rectangle. Increasing the argument creates no
additional polynomial-weight loss. -/
theorem registered_gain_dilation_rect {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (one : 1 ≤ a) (f g : SchwartzMap X V) (eq : ∀ y, g y = f (a • y))
    (ids : Finset (ℕ × ℕ)) :
    let p := schwartzSeminormFamily ℝ X V
    (ids.sup p) g ≤ a^(ids.sup Prod.snd)*(ids.sup p) f := by
  intro p
  have pos := zero_lt_one.trans_le one
  have nn : 0 ≤ (ids.sup p) f := apply_nonneg _ _
  apply Seminorm.finset_sup_apply_le (mul_nonneg (pow_nonneg pos.le _) nn)
  rintro ⟨k,l⟩ hi
  have hl : l ≤ ids.sup Prod.snd := Finset.le_sup (f:=Prod.snd) hi
  have fee : SchwartzMap.seminorm ℝ k l f ≤ (ids.sup p) f :=
    Seminorm.le_finset_sup_apply (p:=p) (x:=f) hi
  apply SchwartzMap.seminorm_le_bound ℝ k l g (mul_nonneg (pow_nonneg pos.le _) nn)
  intro y
  have form : (g : X → V) = fun z : X => f (0+a • z) := by
    funext z
    rw [zero_add,eq]
  have weight : ‖y‖ ≤ ‖a • y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    exact le_mul_of_one_le_left (norm_nonneg _) one
  change ‖y‖^k * ‖iteratedFDeriv ℝ l (g : X → V) y‖ ≤ _
  rw [form,registered_affine_jet_norm (f : X → V) 0 ⟨a,pos⟩ l y,zero_add,mul_left_comm]
  exact mul_le_mul (pow_le_pow_right₀ one hl)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) weight k) (norm_nonneg _)).trans
      ((SchwartzMap.le_seminorm ℝ k l f (a • y)).trans fee)) (by positivity) (pow_nonneg pos.le _)

theorem registered_gain_dilation_complex (a : ℝ) (one : 1 ≤ a)
    (f g : SchwartzMap X ℂ) (eq : ∀ y, g y = f (a • y)) (ids : Finset (ℕ × ℕ)) :
    let p := schwartzSeminormFamily ℂ X ℂ
    (ids.sup p) g ≤ a^(ids.sup Prod.snd)*(ids.sup p) f := by
  intro p
  have same (h : SchwartzMap X ℂ) :
      (ids.sup (schwartzSeminormFamily ℝ X ℂ)) h = (ids.sup p) h := by
    rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
    rfl
  rw [← same,← same]
  exact registered_gain_dilation_rect a one f g eq ids

set_option maxHeartbeats 3300000 in
/-- The first harmonic is solved in the ordinary double-carrier
coordinates. Its scale is √2 times the original one. This pullback
retains the physical support, the original phase and the moving test. -/
theorem registered_gain_harmonic_input {site : Site} (T : FixedGaussianMaterial site)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (A : X → S₀ →L[ℝ] S₀)
    (incl : K₀ →L[ℝ] S₀) (F : SchwartzMap X (K₀ →L[ℝ] ℂ))
    (supp : tsupport (F : X → K₀ →L[ℝ] ℂ) ⊆ registeredGainWindow T)
    (Ω : Set X)
    (input : ∀ w ∈ registeredGainChart T ⁻¹' Ω, ∀ q,
      F w q = registeredGainRow T j w (A (registeredGainChart T w) (incl q))/2) :
    let a := Real.sqrt 2
    let d := (T.width:ℝ)
    let «D» := registeredHarmonicScale (d^2) 1
    let x := fun y : X => T.center+«D» • y
    let off := GaussianPrimary.offset T.center T.width
    1 ≤ a ∧ «D» = a*d ∧
    (∀ y, off (x y) = a • y ∧
      registeredGainPhase T (off (x y)) = Complex.exp (Complex.I *
        ((2*T.frequency (x y-T.center)/«D»^2:ℝ):ℂ))) ∧
    ∃ G : SchwartzMap X (K₀ →L[ℝ] ℂ),
      (∀ y, G y = F (a • y)) ∧
      tsupport (G : X → K₀ →L[ℝ] ℂ) ⊆ x ⁻¹' T.body ∧
      (∀ y ∈ x ⁻¹' Ω, ∀ q,
        G y q = registeredGainRow T j (off (x y)) (A (x y) (incl q))/2) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (L : (K₀ →L[ℝ] ℂ) →L[ℝ] V) (ids : Finset (ℕ × ℕ)),
        let p := schwartzSeminormFamily ℝ X V
        (ids.sup p) (SchwartzMap.postcompCLM L G) ≤
          a^(ids.sup Prod.snd)*(ids.sup p) (SchwartzMap.postcompCLM L F) := by
  intro a d «D» x off
  have dp : 0 < d := T.width.property
  have one : 1 ≤ a := by
    change 1 ≤ Real.sqrt 2
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
  have ap := zero_lt_one.trans_le one
  have sq : a^2 = 2 := Real.sq_sqrt (by norm_num)
  have scale : «D» = a*d := by
    simp only [«D»,registeredHarmonicScale,Int.cast_one,div_one,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq dp.le,a]
  have chart (y : X) : registeredGainChart T (a • y) = x y := by
    change T.center+d • (a • y) = T.center+«D» • y
    rw [smul_smul,scale,mul_comm d]
  have back (y : X) : off (x y) = a • y := by
    rw [← chart]
    exact GaussianPrimary.offset_centered dp.ne' _ _
  refine ⟨one,scale,fun y => ⟨back y,?_⟩,?_⟩
  · have vel : T.frequency (off (x y))/(T.width:ℝ) =
        2*T.frequency (x y-T.center)/«D»^2 := by
      change T.frequency (d⁻¹ • (x y-T.center))/d = _
      rw [map_smul,smul_eq_mul,scale,mul_pow,sq]
      field_simp [dp.ne'] <;> ring
    unfold registeredGainPhase
    rw [vel]
  let dil : X ≃L[ℝ] X := (LinearEquiv.smulOfNeZero ℝ X a ap.ne').toContinuousLinearEquiv
  let G := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ dil F
  have same (y : X) : G y = F (a • y) := rfl
  refine ⟨G,same,?_,?_,?_⟩
  · have continuous : Continuous x := continuous_const.add (continuous_id.const_smul «D»)
    apply closure_minimal _ ((primaryCutoffBody_compact T.cutoff T.compact T.center T.width).isClosed.preimage continuous)
    intro y hy
    have live : a • y ∈ Function.support (F : X → K₀ →L[ℝ] ℂ) :=
      show F (a • y) ≠ 0 from fun h => hy ((same y).trans h)
    obtain ⟨z,hz,eq⟩ := supp (subset_tsupport _ live)
    change x y ∈ T.body
    rw [← chart,← eq]
    change T.center + d • (d⁻¹ • (z-T.center)) ∈ T.body
    rwa [smul_inv_smul₀ dp.ne',add_comm,sub_add_cancel]
  · intro y hy q
    have hit : registeredGainChart T (a • y) ∈ Ω := by rw [chart]; exact hy
    rw [same,input (a • y) hit,chart,back]
  intro V _ _ L ids
  exact registered_gain_dilation_rect a one _ _ (fun y => congrArg L (same y)) ids

#print axioms registered_gain_dilation_rect
#print axioms registered_gain_dilation_complex
#print axioms registered_gain_harmonic_input

end RegisteredHarmonicDilation

end RegisteredGain

end GaugeDiagonal

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
