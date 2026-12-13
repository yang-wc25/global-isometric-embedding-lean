import CriticalEmbedding.Feedback.MovingJetPrices
import CriticalEmbedding.Feedback.SampledPureReturn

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
section ChargedAngularMaterial
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
open PhysicalSiteSampling Matrix MvPolynomial
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
variable {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S q F e σ} {y : CriticalEmbedding.E n}
  (P : MaterialHaarRoom law body N y)
local notation "stdX" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

section ChargedPlacedReturn
open GaussianPrimary Filter
open scoped InnerProductSpace ENNReal

/-- Two terms from differentiating the spatial mask, read on the
actual positive-width pair. They are kept in the comparison model. -/
def _root_.CriticalEmbedding.Endpoint.chargedMaskedModel
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (B : FixedGaussianMaterial base) (mask : X → ℝ) (w u v : X) (model : ℝ) : ℝ :=
  let d := (B.width:ℝ)
  let x := B.center + d • w
  let A := mask x
  let dA := fderiv ℝ mask x
  let a := B.realShape
  let b := B.imagShape
  let mixed := fun t => inner ℝ (a w) (envelopeRow a w t) + inner ℝ (b w) (envelopeRow b w t)
  let mass := inner ℝ (a w) (a w) + inner ℝ (b w) (b w)
  let p₃ := (1/2:ℝ) * envelope w^2 * A * (dA u * mixed v + dA v * mixed u)
  let p₄ := (1/2:ℝ) * envelope w^2 * (dA u * dA v) * mass
  A^2 * model + d^3 * p₃ + d^4 * p₄

def _root_.CriticalEmbedding.Endpoint.chargedMaskedGram
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (B : FixedGaussianMaterial base) (mask : X → ℝ) (w u v : X) : ℝ :=
  let x := B.center + (B.width:ℝ) • w
  spatialAmplitudeKernel B.frequency B.realShape B.imagShape B.width w
    (mask x) (fderiv ℝ mask x) u v

private theorem charged_native_gram_transfer
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (B : FixedGaussianMaterial base) (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask)
    (w u v : X) (model fee : ℝ) :
    let x := B.center + (B.width:ℝ) • w
    let gram := (1/2:ℝ) * (inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ B.nativeReal x v) +
      inner ℝ (fderiv ℝ B.nativeImag x u) (fderiv ℝ B.nativeImag x v))
    ‖gram - model‖ ≤ fee →
    ‖chargedMaskedGram B mask w u v - chargedMaskedModel B mask w u v model‖ ≤ (mask x)^2 * fee := by
  intro x gram close
  obtain ⟨value,price⟩ := Endpoint.charged_masked_native_estimate B mask sm w u v
  have result := price model fee close
  rw [value] at result
  exact result

private theorem charged_plateau_offset {z w : X} {ρ : ℝ} {d : {s:ℝ // 0<s}}
    (inside : ‖ρ • w‖ < 1) :
    ‖ρ • primaryOffset z d (z + (d:ℝ) • w)‖ < 1 := by
  have same : primaryOffset z d (z + (d:ℝ) • w) = w := by
    simp [primaryOffset,smul_smul,d.property.ne']
  rwa [same]

private theorem charged_ball_displacement {r A d ρ : ℝ}
    (hd : 0 < d) (hp : 0 < ρ) (flight : d/ρ*A ≤ r/4)
    {y z w : X} (center : z ∈ Metric.closedBall y (r/2)) (cut : ‖ρ • w‖ ≤ 3*A/2) :
    z + d • w ∈ Metric.closedBall y (7*r/8) := by
  apply Metric.mem_closedBall.mpr
  apply (dist_triangle _ z _).trans
  have move : _root_.Dist.dist (z+d • w) z = d/ρ * ‖ρ • w‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hd,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [move]
  linarith only [Metric.mem_closedBall.mp center,flight,mul_le_mul_of_nonneg_left cut (div_pos hd hp).le]

/-- On the paid half-radius ball the outer cutoff can extend past all
of the ground cutoff and still stay strictly in the original room. -/
theorem charged_outer_cutoff (χ : X → ℝ) (compact : HasCompactSupport χ)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A) :
    ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ y ∈ tsupport χ, η y = 1) ∧
    ∀ (y z : X) (r : ℝ), z ∈ Metric.closedBall y (r/2) →
    ∀ (d : {s:ℝ // 0<s}) (ρ : ℝ), 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
      let L₀ := Metric.closedBall y (7*r/8)
      primaryCutoffBody (fun w => χ (ρ • w)) z d ⊆ L₀ ∧
      primaryCutoffBody (fun w => η (ρ • w)) z d ⊆ L₀ ∧
      ∀ w : X, ‖ρ • w‖ < 1 → ∀ t ∈ Icc (0:ℝ) 1, z + t • ((d:ℝ) • w) ∈ L₀ := by
  have inside : tsupport χ ⊆ Metric.ball (0:X) (3*A/2) := by
    intro y hy
    rw [Metric.mem_ball,dist_zero_right]
    linarith only [one,bound y hy]
  obtain ⟨buf⟩ := exists_nativeMaterialBuffer (tsupport χ) _ compact Metric.isOpen_ball inside
  refine ⟨buf.cutoff,buf.smooth,buf.compact,fun _ hx => buf.plateau (buf.includes hx),?_⟩
  intro y z r center d ρ hp flight L₀
  have body (f : X → ℝ) (fit : tsupport f ⊆ Metric.ball (0:X) (3*A/2)) :
      primaryCutoffBody (fun w => f (ρ • w)) z d ⊆ L₀ := by
    intro x hx
    let w := offset z (d:ℝ) x
    have hw : ρ • w ∈ tsupport f :=
      (tsupport_comp_subset_preimage f (continuous_const_smul ρ))
        ((primaryCutoffBody_offset _ z d x).1 hx)
    have cut : ‖ρ • w‖ ≤ 3*A/2 := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp (fit hw)).le
    have same : z+(d:ℝ) • w=x := by
      simp only [w,offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
      abel
    exact same ▸ charged_ball_displacement d.property hp flight center cut
  refine ⟨body χ inside,body buf.cutoff buf.supported,?_⟩
  intro w hw t ht
  rw [smul_comm t (d:ℝ)]
  apply charged_ball_displacement d.property hp flight center
  rw [smul_comm ρ t,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw.le).trans (by linarith only [one])

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
  (W : T.ImageWindow basis probe cols)
  {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

private theorem charged_masked_history_transfer
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : {t:ℝ // 0<t})
    {χ η : X → ℝ} {ρ : ℝ}
    (B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d)
    (w u v : X) (inside : ‖ρ • w‖ < 1) (one : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (model fee : ℝ) :
    let x := T.center p + (d:ℝ) • w
    ‖chargedPositiveGram T basis probe cols s p hp d x u v - model‖ ≤ fee →
    ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v model‖ ≤
      (mask x)^2 * fee := by
  intro x close
  have read := Endpoint.chargedPositiveGram_placed T basis probe cols s p hp d x u v
    (charged_plateau_offset inside) one B
  rw [read] at close
  have transfer := charged_native_gram_transfer B.placed mask sm w u v model fee
  dsimp only at transfer
  rw [B.center,B.width] at transfer
  exact transfer close

include sub balance hG imm in
/-- The constants precede the separated mark, physical width and mask.
The original angular history at that mark constructs both real positions.
The exact mask derivative terms are included throughout the inner region. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_return
    {«ι» : Type*} [Fintype «ι»] (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base i)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
      T.center p ∈ Metric.closedBall y₀ (r/2) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
    ∃ B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
    ∀ (mask : X → ℝ), ContDiff ℝ ∞ mask → ∀ w : X, ‖ρ • w‖ < 1 →
      let z := T.center p
      let x := z + (d:ℝ) • w
      let t := (d:ℝ)/b
      let approx := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
        ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
      ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v approx‖ ≤
        (mask x)^2 * (C * t^(J+1) * Real.exp (-c * ‖w‖^2)) := by
  intro E₁ u v
  let L₀ := Metric.closedBall y₀ (7*r/8)
  have cl : IsCompact L₀ := isCompact_closedBall _ _
  obtain ⟨η,se,ce,plateau,fit⟩ := charged_outer_cutoff χ cc A one bound
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl room
  obtain ⟨c,hc,C,hC,price⟩ := Endpoint.charged_positive_history_taylor T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl room ε positive s 0 J a l
  refine ⟨η,c,hc,C,hC,?_⟩
  intro p hk hp sep center b hb d db ρ rp flight
  obtain ⟨cut,outer,track⟩ := fit y₀ _ r center d ρ rp flight
  have inside := outer.trans source
  have sample := T.sample p hp
  obtain ⟨B,src,cz,wd,fr,co,re,im,R,I⟩ := exists_finitePrimary_reconstructed_material
    base i N.stress σ α nz (F ∘ (e.symm : X → M)) N.frame
    (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) O op phys
    (fun x hx => imm x (ond hx)) (N.frameSmooth.mono ond) contDiffOn_const
    (fun x hx => N.normal x (ond hx)) (T.hessian p) sample.2.2.1 sample.2.2.2.2.1
    (T.frequency p) (T.history basis probe cols s p hp) χ η sc se ce plateau ρ rp.ne' (T.center p) d
    (cut.trans lo) (fun _ hx => (interior_subset (inside hx)).1)
    (by rintro _ ⟨x,hx,rfl⟩; exact (interior_subset (inside hx)).2)
  let forward : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      sample.2.2.1 sample.2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d :=
    ⟨B,src,cz,wd,fr,co,re,im,R,I⟩
  refine ⟨forward,?_⟩
  intro mask sm w hw z x t approx
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos d.property hb.1,(div_le_one hb.1).mpr db⟩
  have eq : t*b = (d:ℝ) := div_mul_cancel₀ _ hb.1.ne'
  obtain ⟨read,paid⟩ := price p hk hp sep b hb t ht w
    (fun a ha => by simpa only [eq] using track w hw a ha)
  have est := charged_receiver_zero E₁ J _ _ _ (paid 0 le_rfl)
  rw [read,eq] at est
  exact charged_masked_history_transfer T basis probe cols s p hp d forward w u v hw unit mask sm
    approx (C * t^(J+1) * Real.exp (-c * ‖w‖^2)) est

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_return

private theorem charged_masked_difference
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : {t:ℝ // 0<t})
    {χ η : X → ℝ} {ρ : ℝ}
    (B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d)
    (w u v : X) (inside : ‖ρ • w‖ < 1) (one : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (model : ℝ) :
    let x := T.center p + (d:ℝ) • w
    let core := chargedPositiveGram T basis probe cols s p hp d x u v
    chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v model =
      mask x • (mask x • (core - model)) := by
  intro x core
  have bound := charged_masked_history_transfer T basis probe cols s p hp d B w u v inside one mask sm core 0
    (by rw [sub_self,norm_zero])
  rw [mul_zero] at bound
  have exactCore := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
  rw [exactCore]
  have pos : B.placed.center+(B.placed.width:ℝ) • w = x := by rw [B.center,B.width]
  dsimp only [chargedMaskedModel]
  rw [pos,smul_eq_mul,smul_eq_mul]
  ring

private theorem charged_double_mask_price (m : ℕ) (Q : Set X) (op : IsOpen Q)
    (error mask actual : X → ℝ) (reg : ContDiffOn ℝ ∞ error Q)
    (same : ∀ x ∈ Q, actual x = mask x • (mask x • error x))
    (fee bound : ℝ) (nn : 0 ≤ bound) (x : X) (hx : x ∈ Q)
    (paid : ∀ k ≤ m, ‖iteratedFDeriv ℝ k error x‖ ≤ bound)
    (bump : ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) univ {x} mask fee) :
    ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {x} actual
      ((2:ℝ)^m*fee*((2:ℝ)^m*fee*bound)) := by
  have sub : ({x} : Set X) ⊆ Q := singleton_subset_iff.mpr hx
  have jet : ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {x} error bound := by
    refine ⟨reg,reg.of_le (by simp),nn,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    simpa only [one_pow,one_mul] using paid k hk
  have cut : ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {x} mask fee :=
    ⟨bump.smooth.mono (subset_univ _),bump.budget.1.mono (subset_univ _),bump.budget.2⟩
  exact ForcingJet.congr op sub (ForcingJet.product op sub cut (ForcingJet.product op sub cut jet)) same

include sub balance hG imm in
/-- A single reconstructed pair pays the complete offset jet of the
positive-width error. The cubic and quartic mask terms remain exact.
The two multiplier costs are taken from the registered partition. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_jets
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {own : M → «ι»}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : «ι» → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base (own i.val))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s m J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let mask := materialChartPart (base.chart (own i.val)) (E₀.amplitude R i)
    let fee := materialNativeAmplitudePrice base.atlas ⟨base.window,base.closed,base.inside⟩ m
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
      T.center p ∈ Metric.closedBall y₀ (r/2) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
    ∃ B : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
    ∀ ell : {s:ℝ // 0<s}, (d:ℝ) ≤ ell → E₀.PhysicalBumps R ell → (base.scale:ℝ) ≤ 1 →
      let z := T.center p
      let t := (d:ℝ)/b
      let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
        ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
      let err := fun w : X => chargedMaskedGram B.placed mask w u v -
        chargedMaskedModel B.placed mask w u v (approx w)
      let Q := {w : X | ‖ρ • w‖ < 1}
      ∀ w ∈ Q, ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {w} err
        ((2:ℝ)^m*fee*((2:ℝ)^m*fee*(C*t^(J+1)*Real.exp (-c*‖w‖^2)))) := by
  intro E₁ u v mask fee
  let L₀ := Metric.closedBall y₀ (7*r/8)
  have cl : IsCompact L₀ := isCompact_closedBall _ _
  obtain ⟨η,_,_,_,_,construct⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    sub balance hG imm base (own i.val) nz K ck ki y₀ r room source χ sc cc unit A one bound ε positive s J a l
  obtain ⟨c,hc,C,hC,price⟩ := Endpoint.charged_positive_history_jets T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl room ε positive s m J a l
  refine ⟨η,c,hc,C,hC,?_⟩
  intro p hk hp sep center b hb d db ρ rp flight
  obtain ⟨B,_⟩ := construct p hk hp sep center b hb d db ρ rp flight
  refine ⟨B,?_⟩
  intro ell within bumps small z t approx err Q w hw
  have sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have cont : Continuous (fun w : X => ‖ρ • w‖) := by fun_prop
  have oq : IsOpen Q := isOpen_lt cont continuous_const
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos d.property hb.1,(div_le_one hb.1).mpr db⟩
  have eq : t*b = (d:ℝ) := div_mul_cancel₀ _ hb.1.ne'
  have track (y) (hy : y ∈ Q) (τ) (hτ : τ ∈ Icc (0:ℝ) 1) :
      z + τ • ((d:ℝ) • y) ∈ L₀ := by
    rw [smul_comm τ (d:ℝ)]
    apply charged_ball_displacement d.property rp flight center
    rw [smul_comm ρ τ,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    change ‖ρ • y‖ < 1 at hy
    exact ((mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hy.le).trans (by linarith only [one])
  have result := price p hk hp sep b hb t ht Q oq
  dsimp only at result
  rw [eq] at result
  obtain ⟨reg,paid⟩ := result track
  let raw := fun y : X => chargedPositiveGram T basis probe cols s p hp d
    (z+(d:ℝ) • y) u v - approx y
  let scaled := fun y : X => mask (z+(d:ℝ) • y)
  have same (y) (hy : y ∈ Q) : err y = scaled y • (scaled y • raw y) :=
    charged_masked_difference T basis probe cols s p hp d B y u v hy unit mask sm (approx y)
  have nonneg : 0 ≤ C*t^(J+1)*Real.exp (-c*‖w‖^2) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg ht.1.le _)) (Real.exp_pos _).le
  exact charged_double_mask_price m Q oq raw scaled err reg same fee _ nonneg w hw
    (fun k hk => paid k hk w hw)
    (E₀.charged_offset_mask_price R i m ell d within bumps small z {w})

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_jets

section ChargedExterior

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 Matrix MvPolynomial
open scoped Matrix ComplexOrder
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
@[reducible] private local instance chargedExteriorFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance chargedExteriorFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
local notation "FlightWidth" => {d : ℝ // 0 < d}

private theorem charged_exterior_columns {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (J N «D» : ℕ)
    (K O : Set P) (ck : IsCompact K) (ko : K⊆O)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (CriticalEmbedding.E n))
    (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ i l,ContDiffOn ℝ ∞ (fun p => H p i l) O) (sξ : ContDiffOn ℝ ∞ ξ O)
    (sc : ∀ f∈fs,SmoothColumnOn O f) (symm : ∀ p∈O,(H p).transpose=H p)
    (pd : ∀ p∈O,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) :
    ∃ c > (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ p (hp : p∈K) (z x : X) (v d b : FlightWidth),
      (d:ℝ) ≤ 1 → (d:ℝ) ≤ b → (v:ℝ) ≤ (d:ℝ)^2 → ∀ ρ ≥ (0:ℝ),
      1 ≤ ‖ρ • primaryOffset z d x‖ → ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
      fs.map (fun f => f p)=normalizeHistory ((b:ℝ):ℂ) vs → (∀ t : Fin vs.length,∀ a,(vs.get t a).totalDegree≤«D») →
      ∀ im : Bool, let C := covectorChannel im
        (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)
      ForcingJet J v univ {x} C (A*((d:ℝ)^4*(ρ^N*Real.exp (-c*‖primaryOffset z d x‖^2)))) := by
  classical
  obtain ⟨amp,ha,columns⟩ := compact_column_spatial_jet K ck fs H 1 J «D»
    (fun f hf a e => (sc f hf a e).mono ko) (fun i l => (sH i l).mono ko)
  obtain ⟨c,hc,B,hB,tail⟩ := exists_physical_annular_carrier K ck H ξ
    (fun i l => (sH i l).continuousOn.mono ko) (sξ.continuousOn.mono ko)
    (fun p hp => symm p (ko hp)) (fun p hp => pd p (ko hp)) J N («D»+1)
  let ball := Metric.closedBall (0:CriticalEmbedding.E n) 1
  have compactBall : IsCompact ball := isCompact_closedBall _ _
  have cont := (nativeCoordinatePoint_joint O H sH symm pd).1.continuousOn.norm
  obtain ⟨W₀,bound⟩ := (ck.prod compactBall).bddAbove_image
    (cont.mono (show K ×ˢ ball ⊆ O ×ˢ (univ:Set (CriticalEmbedding.E n)) from fun _ h => ⟨ko h.1,mem_univ _⟩))
  let w := max 1 W₀
  let root := Real.sqrt (2:ℝ)
  let grow := max 1 (root*w)
  let channel := max (channelBasisPrice n false) (channelBasisPrice n true)
  have cn (i : Bool) : 0 ≤ channelBasisPrice n i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hch : 0 ≤ channel := (cn false).trans (le_max_left ..)
  let A := channel*((2:ℝ)^J*B*(w^J*((fs.length:ℝ)*((max 1 root)^J*(amp*grow^(«D»+1))))))
  have hw : 1≤w := le_max_left ..
  have hg : 1≤grow := le_max_left ..
  have wpos : 0≤w := zero_le_one.trans hw
  have gpos : 0≤grow := zero_le_one.trans hg
  have hA : 0≤A := by dsimp only [A]; positivity
  refine ⟨c,hc,A,hA,?_⟩
  intro p hp z x v d b small db fast ρ hρ outside vs same degree im C
  let W := physicalCoframe (H p) (symm p (ko hp)) (pd p (ko hp))
  have wBound : ‖W.toContinuousLinearMap‖≤w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hw)
    intro a
    by_cases hz : a=0
    · simp [hz]
    have hpos : 0<‖a‖ := norm_pos_iff.mpr hz
    let y := ‖a‖⁻¹ • a
    have hy : ‖y‖=1 := by simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,hpos.ne']
    have hb : y∈ball := by simpa [ball,Metric.mem_closedBall,dist_zero_right,hy]
    have at_unit : ‖W y‖≤w := (show ‖W y‖≤W₀ by
      rw [←nativeForwardPoint_same (H p) (symm p (ko hp)) (pd p (ko hp))]
      exact bound ⟨(p,y),⟨hp,hb⟩,rfl⟩).trans (le_max_right ..)
    have equal : a=‖a‖ • y := by simp [y,smul_smul,hpos.ne']
    calc
      ‖W.toContinuousLinearMap a‖ = ‖‖a‖ • W y‖ := by change ‖W a‖=_; conv_lhs => rw [equal,map_smul]
      _ ≤ w*‖a‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,mul_comm]; gcongr
  let Y₀ := primaryNormalized 1 (W z) d (W x)
  have col (f) (mem : f∈normalizeHistory ((b:ℝ):ℂ) vs) (a : Fin n) :
      SpatialObserverJet J Y₀ (fun y => eval (fun i => (y i:ℂ)) (f a)) (amp*(1+‖Y₀‖)^(«D»+1)) := by
    obtain ⟨g,hg,gEq⟩ := List.mem_map.mp (same.symm ▸ mem)
    have deg : RowDegree «D» f := by
      obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp mem
      let u : Fin vs.length := ⟨t,by simpa only [normalizeHistory_length] using ht⟩
      have row := normalizeHistory_get ((b:ℝ):ℂ) vs u
      change (normalizeHistory ((b:ℝ):ℂ) vs)[t] = _ at row
      rw [←eq,row]
      exact fun i => (totalDegree_smul_le _ _).trans (degree u i)
    subst f
    exact (columns g hg p hp deg Y₀ a).1
  have vd : (v:ℝ) ≤ d := fast.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr small)])
  have phase := tail p hp z x v d small fast ρ hρ outside
  have rows := pulledPrimary_annular_component (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p)
    z x v d b vd db J N («D»+1) ρ B c amp hρ hB.le ha vs col phase
  have raw := covectorChannel_jet im (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)
    J v univ isOpen_univ x (mem_univ _) _ rows
  have len : vs.length=fs.length := by
    simpa only [List.length_map,normalizeHistory_length] using (congrArg List.length same).symm
  have wone : max 1 ‖W.toContinuousLinearMap‖≤w := max_le hw wBound
  have gone : coframeGrowth W≤grow := max_le hg ((mul_le_mul_of_nonneg_left wBound (Real.sqrt_nonneg _)).trans (le_max_right ..))
  have ci : channelBasisPrice n im ≤ channel := by
    cases im
    · exact le_max_left ..
    · exact le_max_right ..
  have dp := d.property
  have ci0 := cn im
  have gp : 0 ≤ coframeGrowth W := zero_le_one.trans (le_max_left ..)
  have wp : 0 ≤ max 1 ‖W.toContinuousLinearMap‖ := zero_le_one.trans (le_max_left ..)
  let R₀ := Real.exp (-c*‖primaryOffset z d x‖^2)
  have rp : 0 ≤ R₀ := (Real.exp_pos _).le
  apply raw.increase
  unfold physicalAnnulusPrice
  rw [len]
  change channelBasisPrice n im*((d:ℝ)^4*((2:ℝ)^J*(ρ^N*(B*R₀))*
    ((max 1 ‖W.toContinuousLinearMap‖)^J*((fs.length:ℝ)*((max 1 (Real.sqrt (2*1)))^J*
      (amp*(coframeGrowth W)^(«D»+1))))))) ≤ _
  rw [mul_one]
  calc
    _ ≤ channel*((d:ℝ)^4*((2:ℝ)^J*(ρ^N*(B*R₀))*
        (w^J*((fs.length:ℝ)*((max 1 root)^J*(amp*grow^(«D»+1))))))) := by
      unfold root
      gcongr
    _ = _ := by dsimp only [A,R₀]; ring

open scoped InnerProductSpace
local notation "Y₉" => CriticalEmbedding.E (criticalDim n)
local notation "V₉" => CriticalEmbedding.E q
local notation "ReadJet" => X × (X →L[ℝ] X)

private theorem charged_read_linear (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    (G : X → Y₉) (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    (x : X) (F A B : X → X) (a b : ℝ)
    (hv : F x = a • A x + b • B x)
    (hj : fderiv ℝ F x = a • fderiv ℝ A x + b • fderiv ℝ B x) :
    reconstructedPosition j μ G F frame strength x =
      a • reconstructedPosition j μ G A frame strength x +
      b • reconstructedPosition j μ G B frame strength x := by
  let «D» := fderiv ℝ G x
  let H := fderiv ℝ (fderiv ℝ G) x
  let lc (C : X → X) (u v : X) :=
    inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u -
      2 * inner ℝ ((«D».adjoint.comp «D»).inverse («D».adjoint (H u v))) (C x)
  have forms : packetLeviCivitaForm G F x =
      a • packetLeviCivitaForm G A x + b • packetLeviCivitaForm G B x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change lc F u v = a * lc A u v + b * lc B u v
    dsimp only [lc]
    rw [hj,hv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have stress : homogeneousStress j G F x =
      a • homogeneousStress j G A x + b • homogeneousStress j G B x := by
    simp only [homogeneousStress,forms,map_add,map_smul]
    module
  let L := freeGramRightInverse (fderiv ℝ G x)
  let T := normalSynthesisMap j μ G frame strength x
  change L (μ • F x) + T (homogeneousStress j G F x) =
    a • (L (μ • A x) + T (homogeneousStress j G A x)) +
    b • (L (μ • B x) + T (homogeneousStress j G B x))
  rw [hv,stress]
  simp only [map_add,map_smul]
  module

private theorem charged_reconstruction_read
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (G : X → Y₉)
    (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    {Ω : Set X} (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : V₉, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) :
    ∃ A : X → (ReadJet) →L[ℝ] Y₉, ContDiffOn ℝ ∞ A Ω ∧ ∀ (C : X → X) x,
      A x (C x, fderiv ℝ C x) = reconstructedPosition j μ G C frame strength x := by
  let U (x : X) (p : ReadJet) := fun y : X => p.1+p.2 (y-x)
  have val (x p) : U x p x = p.1 := by simp [U]
  have der (x p) : fderiv ℝ (U x p) x = p.2 := by
    simpa only [U,Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      ((p.2.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add p.1).fderiv
  let A₀ (x : X) : (ReadJet) →ₗ[ℝ] Y₉ :=
    { toFun := fun p => reconstructedPosition j μ G (U x p) frame strength x
      map_add' := by
        intro p u
        simpa only [one_smul] using charged_read_linear j μ G frame strength x
          (U x (p+u)) (U x p) (U x u) 1 1
          (by simp only [val,one_smul] <;> rfl) (by simp only [der,one_smul] <;> rfl)
      map_smul' := by
        intro t p
        simpa only [RingHom.id_apply,zero_smul,add_zero] using charged_read_linear j μ G frame strength x
          (U x (t • p)) (U x p) (U x p) t 0
          (by simp only [val,zero_smul,add_zero] <;> rfl) (by simp only [der,zero_smul,add_zero] <;> rfl) }
  refine ⟨fun x => (A₀ x).toContinuousLinearMap,?_,?_⟩
  · apply contDiffOn_clm_apply.mpr
    intro p
    let row := physicalMaterialShapeRow j μ G frame strength
    let rinv := fun x => metricRowRightInverse
      (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)
    have g : ContDiffOn ℝ ∞ G Ω := fun x h => (source.regular x h).contDiffWithinAt
    have dg := g.fderiv_of_isOpen op (m := ∞) (by simp)
    have hess := dg.fderiv_of_isOpen op (m := ∞) (by simp)
    have gg := (smooth_frame_gram_coefficients (fderiv ℝ G) dg.contMDiffOn imm).contDiffOn
    have gin := (freeGramRightInverse_contMDiffOn (fderiv ℝ G) dg.contMDiffOn imm).contDiffOn
    have rowReg : ContDiffOn ℝ ∞ row Ω := by
      apply physicalMaterialShapeRow_smooth j μ G frame strength
      intro i
      apply contDiffOn_infty.mpr
      intro q
      exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ G _ op q
        (g.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
        (fun y hy => normal y hy _)
    have rin : ContDiffOn ℝ ∞ rinv Ω :=
      (contMDiffOn_metricRowRightInverse
        (fun _ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv)
        row contMDiffOn_const rowReg.contMDiffOn
        (fun _ _ v hv => real_inner_self_pos.mpr hv) (source.material_onto j)).contDiffOn
    let sharp := (InnerProductSpace.toDual ℝ V₉).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have cv : ContDiffOn ℝ ∞ (fun x => U x p x) Ω := by simp only [val]; exact contDiffOn_const
    have cd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (U x p) x) Ω := by
      simp only [der]
      exact contDiffOn_const
    have form : ContDiffOn ℝ ∞ (fun x => packetLeviCivitaForm G (U x p) x) Ω := by
      apply contDiffOn_clm_apply.mpr
      intro u
      apply contDiffOn_clm_apply.mpr
      intro w
      have uw := (cd.clm_apply (contDiffOn_const (c := u))).inner ℝ (contDiffOn_const (c := w))
      have wu := (cd.clm_apply (contDiffOn_const (c := w))).inner ℝ (contDiffOn_const (c := u))
      have h := (hess.clm_apply (contDiffOn_const (c := u))).clm_apply (contDiffOn_const (c := w))
      exact (uw.add wu).sub (contDiffOn_const.mul ((gg.clm_apply h).inner ℝ cv))
    have stressReg : ContDiffOn ℝ ∞ (fun x => homogeneousStress j G (U x p) x) Ω :=
      ((integerFeedbackStressRead j).contDiff.comp_contDiffOn form).const_smul (1/2 : ℝ)
    have normalReg := hf.clm_apply
      (hs.clm_apply (sharp.contDiff.comp_contDiffOn (stressReg.clm_comp rin)))
    exact (gin.clm_apply (cv.const_smul μ)).add normalReg
  · intro C x
    simpa only [one_smul,zero_smul,add_zero] using charged_read_linear j μ G frame strength x
      (U x (C x,fderiv ℝ C x)) C C 1 0
      (by simp only [val,one_smul,zero_smul,add_zero]) (by simp only [der,one_smul,zero_smul,add_zero])

private theorem charged_front_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (δ : FlightWidth) {O : Set X} (op : IsOpen O) {x : X} {f : X → V}
    (A : ℝ) (nn : 0 ≤ A) (jet : ForcingJet (m+1) δ O {x} f (A*(δ:ℝ))) :
    ForcingJet m δ O {x} (fderiv ℝ f) A := by
  apply ForcingJet.derivative op jet.smooth nn
  intro k hk y hy
  calc
    _ ≤ A*(δ:ℝ)/(δ:ℝ) := by
      apply (le_div_iff₀ δ.property).mpr
      calc
        _ = (δ:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) f y‖ := by rw [pow_succ]; ring
        _ ≤ A*(δ:ℝ) := jet.budget.2.2 _ (Nat.succ_le_succ hk) y hy
    _ = A := (div_eq_iff δ.property.ne').mpr rfl

private theorem charged_outer_jet {m : ℕ} {δ : FlightWidth} (small : (δ:ℝ) ≤ 1)
    {O : Set X} (op : IsOpen O) {x : X} (hx : x ∈ O)
    {f : X → X} {A : X → (ReadJet) →L[ℝ] Y₉} {L P : ℝ} (nn : 0 ≤ P)
    (reg : ForcingJet (m+1) δ O {x} A L)
    (jet : ForcingJet (m+2) δ univ {x} f (P*((δ:ℝ)^2))) :
    ForcingJet m δ O {x} (fderiv ℝ (fun y => A y (f y,fderiv ℝ f y)))
      (((2:ℝ)^(m+1)*L*(1+1))*P) := by
  have dn := δ.property.le
  have seen := singleton_subset_iff.mpr hx
  have d₀ := jet.change_width (v:=δ) (U':=O) (Z':={x}) (Nat.le_succ (m+1)) (subset_univ _) Subset.rfl
  have d₁ : ForcingJet (m+1) δ O {x} f (P*(δ:ℝ)) := by
    have h : P*(δ:ℝ)^2 ≤ P*(δ:ℝ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right dn small) nn
    apply ForcingJet.increase _ h
    simpa only [div_self δ.property.ne',max_self,one_pow,one_mul] using d₀
  have d₂ : ForcingJet (m+1) δ O {x} (fderiv ℝ f) (P*(δ:ℝ)) := by
    apply charged_front_derivative _ _ op _ (mul_nonneg nn dn)
    rw [mul_assoc,← sq]
    exact ⟨jet.smooth.mono (subset_univ _),jet.budget.1.mono (subset_univ _),jet.budget.2⟩
  let I := ContinuousLinearMap.inl ℝ X (X →L[ℝ] X)
  let B := ContinuousLinearMap.inr ℝ X (X →L[ℝ] X)
  have hi : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(y,(0 : X →L[ℝ] X))‖ ≤ 1*‖y‖
    rw [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  have hb : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖((0:X),y)‖ ≤ 1*‖y‖
    rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have left := (ForcingJet.linear op seen I d₁).increase (mul_le_mul_of_nonneg_right hi d₁.budget.2.1)
  have right := (ForcingJet.linear op seen B d₂).increase (mul_le_mul_of_nonneg_right hb d₂.budget.2.1)
  have pair : ForcingJet (m+1) δ O {x} (fun y => (f y,fderiv ℝ f y)) (P*(δ:ℝ)+P*(δ:ℝ)) := by
    have both := ForcingJet.add op seen left right
    rw [one_mul] at both
    apply ForcingJet.congr op seen both
    intro y _
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have product := ForcingJet.bilinear op seen (ContinuousLinearMap.id ℝ ((ReadJet) →L[ℝ] Y₉))
    ContinuousLinearMap.norm_id_le reg pair
  have hL := reg.budget.2.1
  apply charged_front_derivative _ _ op _ (by positivity)
  exact product.increase (by apply le_of_eq; ring)

private def charged_pair_value (R I : X → Y₉) (u v x : X) : ℝ :=
  (1/2:ℝ)*(inner ℝ (fderiv ℝ R x u) (fderiv ℝ R x v)+
    inner ℝ (fderiv ℝ I x u) (fderiv ℝ I x v))

private theorem charged_pair_price {m : ℕ} {δ : FlightWidth}
    {O : Set X} (op : IsOpen O) {x : X} (hx : x ∈ O)
    (R I : X → Y₉) (u v : X) {r P : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (paidR : ForcingJet m δ O {x} (fderiv ℝ R) (P*r))
    (paidI : ForcingJet m δ O {x} (fderiv ℝ I) (P*r)) :
    ForcingJet m δ O {x} (charged_pair_value R I u v) ((2:ℝ)^m*(P*‖u‖)*(P*‖v‖)*r) := by
  have seen := singleton_subset_iff.mpr hx
  let L : Y₉ →L[ℝ] Y₉ →L[ℝ] ℝ := innerSL ℝ
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun b => norm_inner_le_norm a b)
  have view (F : X → Y₉) (paid : ForcingJet m δ O {x} (fderiv ℝ F) (P*r)) (a : X) :
      ForcingJet m δ O {x} (fun y => fderiv ℝ F y a) (P*r*‖a‖) := by
    let ev : (X →L[ℝ] Y₉) →L[ℝ] Y₉ := ContinuousLinearMap.apply ℝ Y₉ a
    have he : ‖ev‖ ≤ ‖a‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun t => (t.le_opNorm a).trans_eq (mul_comm _ _))
    exact (ForcingJet.linear op seen ev paid).increase
      ((mul_le_mul_of_nonneg_right he paid.budget.2.1).trans_eq (mul_comm _ _))
  have realPart := ForcingJet.bilinear op seen L hL (view R paidR u) (view R paidR v)
  have imagPart := ForcingJet.bilinear op seen L hL (view I paidI u) (view I paidI v)
  have total := ForcingJet.scale op seen (1/2:ℝ) (ForcingJet.add op seen realPart imagPart)
  apply total.increase
  rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  calc
    _ = (2:ℝ)^m*P^2*‖u‖*‖v‖*(r*r) := by ring
    _ ≤ (2:ℝ)^m*P^2*‖u‖*‖v‖*r :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.1 hr.2) (by positivity)
    _ = _ := by ring

private theorem charged_reconstruction_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (G : X → Y₉)
    (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    {Ω : Set X} (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : V₉, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (K : Set X) (ck : IsCompact K) (subK : K ⊆ Ω) (m : ℕ) (u v : X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ δ : FlightWidth, (δ:ℝ) ≤ 1 →
    ∀ (P r : ℝ), 0 ≤ P → r ∈ Icc (0:ℝ) 1 → ∀ C : Bool → X → X,
    (∀ im, ForcingJet (m+2) δ univ {x} (C im) (P*((δ:ℝ)^2*r))) →
    let V := fun im => reconstructedPosition j μ G (C im) frame strength
    ForcingJet m δ Ω {x} (charged_pair_value (V false) (V true) u v) (L*P^2*r) := by
  obtain ⟨A,reg,eq⟩ := charged_reconstruction_read j μ α G frame strength op source imm hf hs normal
  obtain ⟨B,hB,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => K) (fun _ => ck)
    (fun _ => A) (fun _ y hy => reg.contDiffAt (op.mem_nhds (subK hy))) 0 (m+1)
  let cost := (2:ℝ)^(m+1)*B*(1+1)
  have hn : 0 ≤ cost := by dsimp only [cost]; positivity
  refine ⟨(2:ℝ)^m*(cost*‖u‖)*(cost*‖v‖),by positivity,?_⟩
  intro x hx δ small P r pn hr C raw V
  have front : ForcingJet (m+1) δ Ω {x} A B := by
    refine ⟨reg,reg.of_le (by simp),hB,?_⟩
    intro k hk z hz
    rw [mem_singleton_iff.mp hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ δ.property.le small)).trans
      (by simpa only [Nat.add_zero] using cap () k hk _ hx)
  have priced (im) : ForcingJet m δ Ω {x} (fderiv ℝ (V im)) (cost*P*r) := by
    have input : ForcingJet (m+2) δ univ {x} (C im) (P*r*((δ:ℝ)^2)) :=
      (raw im).increase (by apply le_of_eq; ring)
    have upper := charged_outer_jet small op (subK hx) (mul_nonneg pn hr.1) front input
    have same : (fun y => A y (C im y,fderiv ℝ (C im) y)) = V im := funext (eq (C im))
    rw [same] at upper
    exact upper.increase (by unfold cost; apply le_of_eq; ring)
  exact (charged_pair_price op (subK hx) (V false) (V true) u v hr (priced false) (priced true)).increase
    (by apply le_of_eq; ring)

private theorem charged_shift_price (m : ℕ) (z x : X) (d δ : FlightWidth)
    (sq : (δ:ℝ) = (d:ℝ)^2) (small : (d:ℝ) ≤ 1) {Q : Set X}
    (oq : IsOpen Q) (hit : primaryOffset z d x ∈ Q) (err : X → ℝ)
    (reg : ContDiffOn ℝ ∞ err Q) (price : ℝ) (nn : 0 ≤ price)
    (paid : ∀ j ≤ m, ‖iteratedFDeriv ℝ j err (primaryOffset z d x)‖ ≤ price) :
    ForcingJet m δ (primaryOffset z d ⁻¹' Q) {x} (err ∘ primaryOffset z d) price := by
  have so : ContDiff ℝ ∞ (primaryOffset z (d:ℝ)) := by unfold primaryOffset; fun_prop
  have ready : ContDiffOn ℝ ∞ (err ∘ primaryOffset z d) (primaryOffset z d ⁻¹' Q) :=
    reg.comp so.contDiffOn (fun _ hx => hx)
  refine ⟨ready,ready.of_le (by simp),nn,?_⟩
  intro j hj y hy
  rw [mem_singleton_iff.mp hy]
  let M₀ := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  let a := -((d:ℝ)⁻¹ • z)
  have eq (u : X) : a+M₀ u = primaryOffset z d u := by
    simp only [M₀,a,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,primaryOffset,smul_sub]
    abel
  have op : ‖M₀‖ ≤ (d:ℝ)⁻¹ := by
    unfold M₀
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr d.property.le) ContinuousLinearMap.norm_id_le
  have estimate := charged_affine_jet_le (f:=err) a M₀ x j
    (by rw [eq]; exact reg.contDiffAt (oq.mem_nhds hit))
  simp only [eq] at estimate
  apply (mul_le_mul_of_nonneg_left estimate (pow_nonneg δ.property.le j)).trans
  have nm : (δ:ℝ)*‖M₀‖ ≤ 1 := calc
    _ ≤ (δ:ℝ)*(d:ℝ)⁻¹ := mul_le_mul_of_nonneg_left op δ.property.le
    _ = (d:ℝ) := by rw [sq,pow_two,mul_assoc,mul_inv_cancel₀ d.property.ne',mul_one]
    _ ≤ 1 := small
  rw [mul_left_comm,← mul_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (mul_nonneg δ.property.le (norm_nonneg _)) nm)).trans (paid j hj)

private theorem charged_squared_mask {m : ℕ} {δ : FlightWidth} {x : X} {U : Set X}
    (op : IsOpen U) (inside : x ∈ U) {mask f : X → ℝ} {A P : ℝ}
    (maskJet : ForcingJet m δ univ {x} mask A) (jet : ForcingJet m δ U {x} f P) :
    ForcingJet m δ U {x} (fun y => mask y ^ 2 * f y) (((2:ℝ)^m*A)^2*P) := by
  have seen := singleton_subset_iff.mpr inside
  have small : ForcingJet m δ U {x} mask A :=
    ⟨maskJet.smooth.mono (subset_univ _),maskJet.budget.1.mono (subset_univ _),maskJet.budget.2⟩
  have total := ForcingJet.product op seen small (ForcingJet.product op seen small jet)
  apply ForcingJet.congr op seen (total.increase (by apply le_of_eq; ring))
  intro y _
  change mask y^2*f y = mask y*(mask y*f y)
  ring

private theorem charged_gram_price_join
    {m : ℕ} {δ : FlightWidth} {x : X} {U : Set X} (op : IsOpen U) (inside : x ∈ U)
    {mask cut raw forward model : X → ℝ} {A B R P₀ P₁ : ℝ}
    (outer : ForcingJet m δ univ {x} mask A) (inner : ForcingJet m δ univ {x} cut B)
    (taylor : ForcingJet m δ U {x} (raw-model) R)
    (annulus : (forward =ᶠ[𝓝 x] raw ∧ cut =ᶠ[𝓝 x] fun _ => 1) ∨
      (ForcingJet m δ U {x} forward P₁ ∧ ForcingJet m δ U {x} raw P₀))
    (pn : 0 ≤ P₀) (qn : 0 ≤ P₁) :
    let cost := fun C : ℝ => ((2:ℝ)^m*C)^2
    let actual := fun y => mask y^2*(forward y-cut y^2*model y)
    ContDiffAt ℝ ∞ actual x ∧ ∀ j ≤ m, (δ:ℝ)^j*‖iteratedFDeriv ℝ j actual x‖ ≤
      cost A*((P₁+cost B*P₀)+cost B*R) := by
  intro cost actual
  have seen := singleton_subset_iff.mpr inside
  rcases annulus with ⟨eq,h1⟩ | ⟨fj,rj⟩
  · have localEq : actual =ᶠ[𝓝 x] (fun y => mask y^2*(cut y^2*((raw-model) y))) := by
      filter_upwards [eq,h1] with y fy cy
      simp only [actual,fy,cy,one_pow,one_mul,Pi.sub_apply]
    have gram := charged_squared_mask op inside outer (charged_squared_mask op inside inner taylor)
    refine ⟨(gram.smooth.contDiffAt (op.mem_nhds inside)).congr_of_eventuallyEq localEq,?_⟩
    intro j hj
    rw [(localEq.iteratedFDeriv ℝ j).eq_of_nhds]
    apply (gram.budget.2.2 j hj x (mem_singleton _)).trans
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (add_nonneg qn (mul_nonneg (sq_nonneg _) pn))) (sq_nonneg _)
  · have gap := ForcingJet.sub op seen fj (charged_squared_mask op inside inner rj)
    have joint := ForcingJet.add op seen gap (charged_squared_mask op inside inner taylor)
    have jet : ForcingJet m δ U {x} actual (cost A*((P₁+cost B*P₀)+cost B*R)) := by
      apply ForcingJet.congr op seen (charged_squared_mask op inside outer joint)
      intro y _
      simp only [actual,Pi.sub_apply,Pi.add_apply]
      ring
    exact ⟨jet.smooth.contDiffAt (op.mem_nhds inside),fun j hj => jet.budget.2.2 _ hj x (mem_singleton _)⟩

private def charged_cut_core (probe : Matrix (Fin rank) (Fin n) ℂ)
    (cols : Matrix (Fin n) (Fin rank) ℂ) (s : ℕ) (p : Z) (hp : p ∈ T.domain)
    (d : FlightWidth) (χ : X → ℝ) (ρ : ℝ) (u v : X) : X → ℝ :=
  let C := pulledPrimary (T.hessian p) (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1
    (T.frequency p) (T.center p) d (T.history basis probe cols s p hp)
  let θ := observationCut χ (T.center p) d ρ
  let V := fun im => reconstructedPosition N.stress σ (F ∘ (e.symm : X → M))
    (fun x => θ x • covectorChannel im C x) N.frame (fun _ => ContinuousLinearMap.id ℝ V₉)
  charged_pair_value (V false) (V true) u v

include sub balance hG imm in
private theorem charged_history_exterior_pair
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (ε : ℝ) (positive : 0 < ε) (s m depth : ℕ) (u v : X) :
    ∃ O : Set X, IsOpen O ∧ L₀ ⊆ O ∧ ∃ c > (0:ℝ), ∃ L ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ d δ : FlightWidth, (δ:ℝ) = (d:ℝ)^2 → (d:ℝ) ≤ b →
    ∀ ρ ∈ Icc (0:ℝ) 1, ∀ x ∈ L₀, 1 ≤ ‖ρ • primaryOffset (T.center p) d x‖ →
      let cost := L*(ρ^depth*Real.exp (-c*‖primaryOffset (T.center p) d x‖^2))
      ForcingJet m δ O {x} (charged_cut_core T basis probe cols s p hp d χ ρ u v) cost ∧
      ForcingJet m δ O {x} (fun y => chargedPositiveGram T basis probe cols s p hp d y u v) cost := by
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl li
  obtain ⟨H,U,ch,ou,hu,uw,selected,avoid⟩ := charged_divisor_price_window T basis W sub K ck ki ε positive s
  let Ω := U ×ˢ (univ : Set ℝ)
  let B := H ×ˢ Icc (0:ℝ) 1
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)
  let A := fun p : Z × ℝ => T.hessian p.1
  let ξ := fun p : Z × ℝ => T.frequency p.1
  let fs := T.bufferedRows basis probe cols s
  have bo : B ⊆ Ω := fun _ hp => ⟨hu hp.1,mem_univ _⟩
  have ud : U ⊆ T.domain := uw.trans W.inside
  have od : MapsTo Prod.fst Ω T.domain := fun _ hp => ud hp.1
  have sh (i j) : ContDiffOn ℝ ∞ (fun p => A p i j) Ω :=
    (T.hessian_smooth i j).comp contDiffOn_fst od
  have reg : ContDiffOn ℝ ∞ ξ Ω := T.frequency_smooth.comp contDiffOn_fst od
  have sym (p : Z × ℝ) (hp : p ∈ Ω) : (A p).transpose = A p := (T.sample _ (od hp)).2.2.1
  have pos (p : Z × ℝ) (hp : p ∈ Ω) : (phaseImaginaryWeight (A p)).PosDef :=
    (T.sample _ (od hp)).2.2.2.2.1
  have sf := T.bufferedRows_smooth basis probe cols sub hG imm U W.observers ou W.openObservers
    ud (fun _ hp => W.centers (uw hp)) (fun p hp => W.rays p (uw hp))
    (fun p hp => W.det p (uw hp)) s avoid
  have inj := fun x (hx : x ∈ O) => imm x (ond hx)
  have norm := fun x (hx : x ∈ O) => N.normal x (ond hx)
  obtain ⟨L,hL,lift⟩ := charged_reconstruction_price N.stress σ α G N.frame str
    op phys inj (N.frameSmooth.mono ond) contDiffOn_const norm L₀ cl lo m u v
  obtain ⟨c,hc,D₀,hD,pay⟩ := charged_exterior_columns (m+2) depth (3*s) B Ω
    (ch.prod isCompact_Icc) bo A ξ fs sh reg sf sym pos
  obtain ⟨L₀',hL₀,cut⟩ := exists_observation_cut_prices χ cc sc (m+2)
  let D₁ := (2:ℝ)^(m+2)*L₀'*D₀
  have hn : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  refine ⟨O,op,lo,c,hc,L*D₁^2+L*D₀^2,by positivity,?_⟩
  intro p hk hp sep b hb d δ sq db ρ hr x hx off cost
  have key := selected p hk sep
  have pk : (p,b) ∈ B := ⟨key,hb.1.le,hb.2⟩
  obtain ⟨len,graded,_⟩ := T.history_equations basis probe cols sub balance s p hp
    (avoid p (hu key)) (W.inverse_image p (uw (hu key)))
  let z := T.center p
  let R₀ := ρ^depth*Real.exp (-c*‖primaryOffset z d x‖^2)
  have rp : R₀ ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le,
    mul_le_one₀ (pow_le_one₀ hr.1 hr.2) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))⟩
  have d1 := db.trans hb.2
  have vd : (δ:ℝ) ≤ d := by rw [sq,pow_two]; exact mul_le_of_le_one_right d.property.le d1
  have small := vd.trans d1
  let θ := observationCut χ z d ρ
  let vs := T.history basis probe cols s p hp
  let C := fun im => covectorChannel im (pulledPrimary (T.hessian p) (T.sample p hp).2.2.1
    (T.sample p hp).2.2.2.2.1 (T.frequency p) z d vs)
  have raw (im : Bool) : ForcingJet (m+2) δ univ {x} (C im) (D₀*((δ:ℝ)^2*R₀)) := by
    have h := pay (p,b) pk z x δ d ⟨b,hb.1⟩ d1 db sq.le ρ hr.1 off vs
      (T.bufferedRows_read basis probe cols s p hp b) (receiver_transport_cap _ graded s len.le) im
    rw [sq,← pow_mul,show 2*2=4 by decide]
    exact h
  have cutJet := (cut z x δ d vd ρ hr).1
  have masked (im : Bool) : ForcingJet (m+2) δ univ {x} (fun y => θ y • C im y)
      (D₁*((δ:ℝ)^2*R₀)) :=
    (ForcingJet.product isOpen_univ (subset_univ _) cutJet (raw im)).increase
      (by unfold D₁; apply le_of_eq; ring)
  constructor
  · exact (lift x hx δ small D₁ R₀ hn rp (fun im y => θ y • C im y) masked).increase
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hL (sq_nonneg D₀))) rp.1)
  · exact (lift x hx δ small D₀ R₀ hD rp C raw).increase
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hL (sq_nonneg D₁))) rp.1)

private theorem charged_outer_zero (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    (G : X → Y₉) (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    (C : Bool → X → X) (θ : X → ℝ) (u v : X) {U : Set X}
    (op : IsOpen U) (zero : ∀ x ∈ U, θ x = 0) :
    let V := fun im => reconstructedPosition j μ G (fun y => θ y • C im y) frame strength
    ∀ x ∈ U, charged_pair_value (V false) (V true) u v x = 0 := by
  intro V
  have vanishes (im) : EqOn (V im) (fun _ => 0) U := by
    intro y hy
    let f := fun w => θ w • C im w
    have germ : f =ᶠ[𝓝 y] (fun _ => (0:X)) := by
      filter_upwards [op.mem_nhds hy] with w hw
      simp only [f,zero w hw,zero_smul]
    have df : fderiv ℝ f y = 0 := by rw [germ.fderiv_eq]; simp
    simpa only [zero_smul,add_zero] using charged_read_linear j μ G frame strength y f f f 0 0
      (by rw [germ.eq_of_nhds]; simp) (by rw [df]; simp)
  intro x hx
  have df (im) : fderiv ℝ (V im) x = 0 := by
    rw [((vanishes im).eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq]
    simp
  simp [charged_pair_value,df]

private theorem charged_back (z : X) (d : FlightWidth) (x : X) :
    z+(d:ℝ) • primaryOffset z d x = x := by
  simp only [primaryOffset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
  abel

theorem charged_cut_read
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : FlightWidth)
    {χ η : X → ℝ} {ρ : ℝ}
    (B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d)
    (u v : X) (one : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (approx : X → ℝ) :
    let z := T.center p
    let raw := fun x => chargedPositiveGram T basis probe cols s p hp d x u v
    let core := charged_cut_core T basis probe cols s p hp d χ ρ u v
    let θ := observationCut χ z d ρ
    let err := fun x =>
      let w := primaryOffset z d x
      chargedMaskedGram B.placed mask w u v -
        chargedMaskedModel B.placed mask w u v ((χ (ρ • w))^2*approx w)
    err = (fun x => mask x^2*(core x-θ x^2*approx (primaryOffset z d x))) ∧
    (∀ x, ‖ρ • primaryOffset z d x‖ < 1 → core x = raw x) ∧
    (∀ U : Set X, IsOpen U → (∀ x ∈ U, θ x = 0) → ∀ x ∈ U, core x = 0) := by
  intro z raw core θ err
  have read : charged_pair_value B.placed.nativeReal B.placed.nativeImag u v = core := by
    rw [B.realField,B.imagField] <;> rfl
  refine ⟨?_,?_,?_⟩
  · funext x
    let w := primaryOffset z d x
    have back : B.placed.center+(B.placed.width:ℝ) • w = x := by
      rw [B.center,B.width]
      exact charged_back z d x
    have h := charged_native_gram_transfer B.placed mask sm w u v (core x) 0
    dsimp only at h
    rw [back,mul_zero] at h
    have cost := h (by
      change ‖charged_pair_value B.placed.nativeReal B.placed.nativeImag u v x - core x‖ ≤ 0
      rw [read,sub_self,norm_zero])
    have exactCore := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm cost (norm_nonneg _)))
    change chargedMaskedGram B.placed mask w u v -
      chargedMaskedModel B.placed mask w u v (θ x^2*approx w) = mask x^2*(core x-θ x^2*approx w)
    rw [exactCore]
    dsimp only [chargedMaskedModel]
    rw [back]
    ring
  · intro x inside
    rw [← read]
    exact (Endpoint.chargedPositiveGram_placed T basis probe cols s p hp d x u v inside one B).symm
  · intro U op off
    let C := pulledPrimary (T.hessian p) (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1
      (T.frequency p) z d (T.history basis probe cols s p hp)
    exact charged_outer_zero N.stress σ (F ∘ (e.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q))
      (fun im => covectorChannel im C) θ u v op off

private theorem charged_global_fee {m : ℕ} {z : X} {d δ : FlightWidth}
    {O : Set X} {χ mask raw core approx : X → ℝ} {ρ A C L fee cut cT cA R P : ℝ}
    (sq : (δ:ℝ) = (d:ℝ)^2) (d1 : (d:ℝ) ≤ 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (unit : ∀ y, ‖y‖ < 1 → χ y = 1) (one : 1 ≤ A)
    (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (op : IsOpen O) (place : ∀ x, ‖ρ • primaryOffset z d x‖ < 3*A/2 → x ∈ O)
    (inner : ∀ x, ‖ρ • primaryOffset z d x‖ < 1 → core x = raw x)
    (zero : ∀ U : Set X, IsOpen U → (∀ x ∈ U, observationCut χ z d ρ x = 0) → ∀ x ∈ U, core x = 0)
    (maskJet : ∀ x, ForcingJet m δ univ {x} mask fee)
    (cutJet : ∀ x, ForcingJet m δ univ {x} (observationCut χ z d ρ) cut)
    (annular : ∀ x, ‖ρ • primaryOffset z d x‖ < 3*A/2 → 1 ≤ ‖ρ • primaryOffset z d x‖ →
      let cost := L*(P*Real.exp (-cA*‖primaryOffset z d x‖^2))
      ForcingJet m δ O {x} core cost ∧ ForcingJet m δ O {x} raw cost)
    (history :
      let Q := {w : X | ‖ρ • w‖ < 3*A/2}
      let diff := fun w => raw (z+(d:ℝ) • w)-approx w
      ContDiffOn ℝ ∞ diff Q ∧ ∀ k ≤ m, ∀ w ∈ Q,
        ‖iteratedFDeriv ℝ k diff w‖ ≤ C*R*Real.exp (-cT*‖w‖^2)) :
    let θ := observationCut χ z d ρ
    let err := fun x => mask x^2*(core x-θ x^2*approx (primaryOffset z d x))
    let B := ((2:ℝ)^m*cut)^2
    let H := ((2:ℝ)^m*fee)^2*((L+B*L)+B*C)
    ContDiff ℝ ∞ err ∧ ∀ x, ∀ k ≤ m, (δ:ℝ)^k * ‖iteratedFDeriv ℝ k err x‖ ≤
      H*(R+P)*Real.exp (-(min cA cT)*‖primaryOffset z d x‖^2) := by
  intro θ err B H
  let Q := {w : X | ‖ρ • w‖ < 3*A/2}
  let diff := fun w => raw (z+(d:ℝ) • w)-approx w
  have regQ : Continuous (fun y : X => ‖ρ • y‖) := by fun_prop
  have oq : IsOpen Q := isOpen_lt regQ continuous_const
  let φ := primaryOffset z (d:ℝ)
  have so : Continuous φ := by unfold φ primaryOffset; fun_prop
  have cont : Continuous (fun x => ρ • φ x) := so.const_smul ρ
  have hB : 0 ≤ B := sq_nonneg _
  have hH : 0 ≤ H := by unfold H; positivity
  suffices all : ∀ x, ContDiffAt ℝ ∞ err x ∧ ∀ k ≤ m,
      (δ:ℝ)^k * ‖iteratedFDeriv ℝ k err x‖ ≤ H*(R+P)*Real.exp (-(min cA cT)*‖φ x‖^2) from
    ⟨contDiff_iff_contDiffAt.mpr (fun x => (all x).1),fun x => (all x).2⟩
  intro x
  by_cases hit : φ x ∈ Q
  · let U := O ∩ (φ ⁻¹' Q)
    have ou : IsOpen U := op.inter (oq.preimage so)
    have xu : x ∈ U := ⟨place x hit,hit⟩
    let F₀ := L*(P*Real.exp (-cA*‖φ x‖^2))
    let T₀ := C*R*Real.exp (-cT*‖φ x‖^2)
    have f0 : 0 ≤ F₀ := by dsimp only [F₀]; positivity
    have t0 : 0 ≤ T₀ := by dsimp only [T₀]; positivity
    have jet := charged_shift_price m z x d δ sq d1 oq hit diff history.1 T₀ t0
      (fun k hk => history.2 k hk _ hit)
    have restricted : ForcingJet m δ U {x} (diff ∘ φ) T₀ :=
      ⟨jet.smooth.mono inter_subset_right,jet.budget.1.mono inter_subset_right,jet.budget.2⟩
    have tay : ForcingJet m δ U {x} (raw-(approx ∘ φ)) T₀ := by
      apply ForcingJet.congr ou (singleton_subset_iff.mpr xu) restricted
      intro y _
      simp only [Pi.sub_apply,Function.comp_apply,diff,φ,charged_back]
    have mixed : (core =ᶠ[𝓝 x] raw ∧ θ =ᶠ[𝓝 x] fun _ => 1) ∨
        (ForcingJet m δ U {x} core F₀ ∧ ForcingJet m δ U {x} raw F₀) := by
      by_cases ins : ‖ρ • φ x‖ < 1
      · have patch : ∀ᶠ y in 𝓝 x, ‖ρ • φ y‖ < 1 :=
          cont.norm.continuousAt.eventually_lt continuousAt_const ins
        exact Or.inl ⟨patch.mono (fun y hy => inner y hy),patch.mono (fun _ hy => unit _ hy)⟩
      obtain ⟨a,b⟩ := annular x hit (le_of_not_gt ins)
      exact Or.inr ⟨⟨a.smooth.mono inter_subset_left,a.budget.1.mono inter_subset_left,a.budget.2⟩,
        ⟨b.smooth.mono inter_subset_left,b.budget.1.mono inter_subset_left,b.budget.2⟩⟩
    obtain ⟨smooth,pay⟩ := charged_gram_price_join ou xu (maskJet x) (cutJet x) tay mixed f0 f0
    refine ⟨smooth,?_⟩
    intro k hk
    apply (pay k hk).trans
    let D₀ := (R+P)*Real.exp (-(min cA cT)*‖φ x‖^2)
    have expBound (t : ℝ) (ht : min cA cT ≤ t) :
        Real.exp (-t*‖φ x‖^2) ≤ Real.exp (-(min cA cT)*‖φ x‖^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (sq_nonneg _))
    have ann : F₀ ≤ L*D₀ := mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_left hR) (expBound cA (min_le_left ..))
        (Real.exp_pos _).le (add_nonneg hR hP)) hL
    have tayCost : T₀ ≤ C*D₀ := by
      dsimp only [T₀]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right hP)
        (expBound cT (min_le_right ..)) (Real.exp_pos _).le (add_nonneg hR hP)) hC
    calc
      _ ≤ ((2:ℝ)^m*fee)^2 * ((L*D₀+B*(L*D₀))+B*(C*D₀)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add ann (mul_le_mul_of_nonneg_left ann hB))
          (mul_le_mul_of_nonneg_left tayCost hB)) (sq_nonneg _)
      _ = _ := by dsimp only [D₀,H]; ring
  · let V := (fun y => ρ • φ y) ⁻¹' (tsupport χ)ᶜ
    have ov : IsOpen V := (isClosed_tsupport χ).isOpen_compl.preimage cont
    have xv : x ∈ V := by
      intro bad
      apply hit
      change ‖ρ • φ x‖ < 3*A/2
      linarith only [one,bound (ρ • φ x) bad]
    have off : ∀ y ∈ V, θ y = 0 := fun _ hy => image_eq_zero_of_notMem_tsupport hy
    have vanishes : err =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ov.mem_nhds xv] with y hy
      simp [err,zero V ov off y hy,off y hy]
    refine ⟨(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq vanishes,?_⟩
    intro k hk
    rw [(vanishes.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hH (add_nonneg hR hP)) (Real.exp_pos _).le

include sub balance hG imm in
/-- Physical jets of the actual pair. Only the leading comparison term
is multiplied by the square of the observer cutoff. The two terms from
differentiating the spatial amplitude remain exact at every point. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_global_jets
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {own : M → «ι»}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : «ι» → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base (own i.val))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s m J depth : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let mask := materialChartPart (base.chart (own i.val)) (E₀.amplitude R i)
    let fee := materialNativeAmplitudePrice base.atlas ⟨base.window,base.closed,base.inside⟩ m
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
      T.center p ∈ Metric.closedBall y₀ (r/2) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ ∈ Ioc (0:ℝ) 1, (d:ℝ)/ρ*A ≤ r/4 →
    ∃ B : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
    ∀ ell : {s:ℝ // 0<s}, (d:ℝ) ≤ ell → E₀.PhysicalBumps R ell → (base.scale:ℝ) ≤ 1 →
      let z := T.center p
      let t := (d:ℝ)/b
      let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
        ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
      let err := fun x : X =>
        let w := primaryOffset z d x
        chargedMaskedGram B.placed mask w u v -
          chargedMaskedModel B.placed mask w u v ((χ (ρ • w))^2*approx w)
      ContDiff ℝ ∞ err ∧ ∀ x, ∀ j ≤ m,
        ((d:ℝ)^2)^j * ‖iteratedFDeriv ℝ j err x‖ ≤
          C*(t^(J+1)+ρ^depth)*Real.exp (-c*‖primaryOffset z d x‖^2) := by
  intro E₁ u v mask fee
  let L₀ := Metric.closedBall y₀ (7*r/8)
  have cl : IsCompact L₀ := isCompact_closedBall _ _
  obtain ⟨η,_,_,_,_,construct⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    sub balance hG imm base (own i.val) nz K ck ki y₀ r room source χ sc cc unit A one bound ε positive s J a l
  obtain ⟨cT,hcT,C,hC,price⟩ := Endpoint.charged_positive_history_jets T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl room ε positive s m J a l
  obtain ⟨O,op,lo,cA,hcA,L,hL,pair⟩ := charged_history_exterior_pair T basis W sub balance hG imm
    K ck ki L₀ cl room χ sc cc ε positive s m depth u v
  obtain ⟨cut,hcut,cutJet⟩ := exists_observation_cut_prices χ cc sc m
  let D₀ := ((2:ℝ)^m*cut)^2
  let H := ((2:ℝ)^m*fee)^2*((L+D₀*L)+D₀*C)
  have hD : 0 ≤ D₀ := sq_nonneg _
  refine ⟨η,min cA cT,lt_min hcA hcT,H,by dsimp only [H]; positivity,?_⟩
  intro p hk hp sep center b hb d db ρ hr flight
  obtain ⟨B,_⟩ := construct p hk hp sep center b hb d db ρ hr.1 flight
  refine ⟨B,?_⟩
  intro ell within bumps small z t approx err
  have sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos d.property hb.1,(div_le_one hb.1).mpr db⟩
  have eq : t*b = (d:ℝ) := div_mul_cancel₀ _ hb.1.ne'
  let Q := {w : X | ‖ρ • w‖ < 3*A/2}
  have regQ : Continuous (fun y : X => ‖ρ • y‖) := by fun_prop
  have oq : IsOpen Q := isOpen_lt regQ continuous_const
  have track (y) (hy : y ∈ Q) (τ) (hτ : τ ∈ Icc (0:ℝ) 1) :
      z + τ • ((d:ℝ) • y) ∈ L₀ := by
    rw [smul_comm τ (d:ℝ)]
    apply charged_ball_displacement d.property hr.1 flight center
    rw [smul_comm ρ τ,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    change ‖ρ • y‖ < 3*A/2 at hy
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hy.le
  have inBall (x) (hx : ‖ρ • primaryOffset z d x‖ < 3*A/2) : x ∈ L₀ := by
    simpa only [one_smul,charged_back] using track _ hx 1 ⟨zero_le_one,le_rfl⟩
  have result := price p hk hp sep b hb t ht Q oq
  dsimp only at result
  rw [eq] at result
  have history := result track
  let δ : FlightWidth := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  have d1 := db.trans hb.2
  have vd : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le d1
  have hr' : ρ ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  obtain ⟨read,inner,zero⟩ := charged_cut_read T basis probe cols s p hp d B u v unit mask sm approx
  unfold err
  rw [read]
  exact charged_global_fee (m:=m) (z:=z) (d:=d) (δ:=δ) (χ:=χ) (ρ:=ρ) (approx:=approx)
    (cT:=cT) (cA:=cA) (cut:=cut) (fee:=fee)
    rfl d1 hC hL (pow_nonneg ht.1.le (J+1)) (pow_nonneg hr.1.le depth)
    unit one bound op (fun x hx => lo (inBall x hx)) inner zero
    (fun x => E₀.charged_source_mask_jet R i m ell δ (vd.trans within) bumps small univ {x})
    (fun x => (cutJet z x δ d vd ρ hr').1)
    (fun x hx => pair p hk hp sep b hb d δ rfl db ρ hr' x (inBall x hx)) history

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_global_jets

end ChargedExterior

end ChargedPlacedReturn

section ChargedPlacedMean

open GaussianPrimary Filter
open scoped InnerProductSpace Classical BigOperators ENNReal

/-- A price for a signed average and every partial sum. The summands may
have different Gaussian offsets and may vanish on the mask's zero set. -/
def _root_.CriticalEmbedding.Endpoint.ChargedSignedControl {Θ : Type*}
    (err mass : Θ → ℝ) (fee : ℝ) : Prop :=
  ∀ β : Θ → ℝ,
    (∀ I : Finset Θ, ‖∑ θ ∈ I, β θ * err θ‖ ≤ fee * ∑ θ ∈ I, ‖β θ‖ * mass θ) ∧
    ∀ [MeasurableSpace Θ] (μ : Measure Θ),
    (∫⁻ θ, ENNReal.ofReal ‖β θ * err θ‖ ∂μ) ≤
      (∫⁻ θ, ENNReal.ofReal (fee * (‖β θ‖ * mass θ)) ∂μ) ∧
    (Integrable (fun θ => ‖β θ‖ * mass θ) μ →
      ‖∫ θ, β θ * err θ ∂μ‖ ≤ fee * (∫ θ, ‖β θ‖ * mass θ ∂μ) ∧
      (AEStronglyMeasurable (fun θ => β θ * err θ) μ →
        Integrable (fun θ => β θ * err θ) μ))

private theorem charged_signed_control {Θ : Type*} (err mass : Θ → ℝ) (fee : ℝ)
    (price : ∀ θ, ‖err θ‖ ≤ fee * mass θ) : ChargedSignedControl err mass fee := by
  intro β
  have dom (θ : Θ) : ‖β θ * err θ‖ ≤ fee * (‖β θ‖ * mass θ) := by
    rw [norm_mul,mul_left_comm fee]
    exact mul_le_mul_of_nonneg_left (price θ) (norm_nonneg _)
  refine ⟨?_,?_⟩
  · intro I
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ _ => dom θ)
  · intro _ μ
    refine ⟨lintegral_mono (fun θ => ENNReal.ofReal_le_ofReal (dom θ)),?_⟩
    intro paid
    have major := paid.const_mul fee
    have ae : ∀ᵐ θ ∂μ, ‖β θ * err θ‖ ≤ fee * (‖β θ‖ * mass θ) :=
      Filter.Eventually.of_forall dom
    refine ⟨?_,fun hm => major.mono' hm ae⟩
    simpa only [integral_const_mul] using norm_integral_le_of_norm_le major ae

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
  (W : T.ImageWindow basis probe cols)
  {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

include sub balance hG imm in
/-- A single buffer and physical width are used throughout a band. The
positions are chosen before the observer and the mask. In particular a
fixed observer may use different offsets from different lattice sites. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_mean
    {«ι» : Type*} [Fintype «ι»] (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base i)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (Θ : Type*) (key : Θ → ↥K),
    (∀ θ, Endpoint.SpectralSeparated (T.originalRate (key θ).val) ε ∧
      T.center (key θ).val ∈ Metric.closedBall y₀ (r/2)) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
    let p := fun θ => (key θ).val
    let hp := fun θ => W.inside (ki (key θ).property)
    ∃ B : ∀ θ, PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian (p θ))
      (T.sample (p θ) (hp θ)).2.2.1 (T.sample (p θ) (hp θ)).2.2.2.2.1 (T.frequency (p θ))
      (T.history basis probe cols s (p θ) (hp θ)) χ η ρ (T.center (p θ)) d,
    ∀ mask : X → ℝ, ContDiff ℝ ∞ mask → ∀ w : Θ → X, (∀ θ, ‖ρ • w θ‖ < 1) →
      let t := (d:ℝ)/b
      let z := fun θ => T.center (p θ)
      let x := fun θ => z θ + (d:ℝ) • w θ
      let err := fun θ =>
        let model := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(p θ,b)),z θ) : (ℝ × (Z × ℝ)) × X),w θ) (t • (((1,0),b • w θ),0)) 0
        chargedMaskedGram (B θ).placed mask (w θ) u v -
          chargedMaskedModel (B θ).placed mask (w θ) u v model
      let mass := fun θ => (mask (x θ))^2 * Real.exp (-c * ‖w θ‖^2)
      ChargedSignedControl err mass (C * t^(J+1)) := by
  intro E₁ u v
  obtain ⟨η,c,hc,C,hC,read⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    sub balance hG imm base i nz K ck ki y₀ r room source χ sc cc unit A one bound ε positive s J a l
  refine ⟨η,c,hc,C,hC,?_⟩
  intro Θ key admitted b hb d db ρ rp flight p hp
  choose B paid using fun θ => read (p θ) (key θ).property (hp θ) (admitted θ).1 (admitted θ).2
    b hb d db ρ rp flight
  refine ⟨B,?_⟩
  intro mask sm w inside t z x err mass
  apply charged_signed_control
  intro θ
  have good := paid θ mask sm (w θ) (inside θ)
  change ‖err θ‖ ≤ (mask (x θ))^2 * (C * t^(J+1) * Real.exp (-c * ‖w θ‖^2)) at good
  rw [mul_left_comm ((mask (x θ))^2)] at good
  exact good

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_mean

end ChargedPlacedMean

end ChargedAngularMaterial
end OriginalMixedMomentCost
end RegisteredMixedCenterPlacement
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
