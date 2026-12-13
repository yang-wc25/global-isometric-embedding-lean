import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature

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

section ReconstructedGroundEnergy

open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
  CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1 Endpoint.GaussianPrimary
  CriticalEmbedding.NewBatch09 Correction.IntegerCarriers Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical ComplexOrder MatrixOrder
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem chargedSpatialKernelZero (ξ : StrongDual ℝ X) (a b : X → Y)
    (y : X) (α : ℝ) (dα : StrongDual ℝ X) (u v : X) :
    spatialAmplitudeKernel ξ a b 0 y α dα u v =
      α^2 * GaussianPrimary.kernel ξ a b 0 y u v := by
  simp only [spatialAmplitudeKernel,zero_pow (by decide : (3:ℕ) ≠ 0),
    zero_pow (by decide : (4:ℕ) ≠ 0),zero_mul,add_zero]

private theorem chargedSingleGroundKernel (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → StrongDual ℝ X) (ρ : ℝ) (y u v : X) :
    let amp := m.chartAmplitude χ coord (fun _ ↦ 0) (fun _ _ ↦ 0) true
    GaussianPrimary.kernel m.frequency (amp false ρ) (amp true ρ) 0 y u v =
      (1/2:ℝ) * (χ (ρ • y))^2 * Real.exp (-(m.damping y y)) *
        (‖m.realCoeff 0‖^2 + ‖m.imagCoeff 0‖^2) * m.frequency u * m.frequency v := by
  intro amp
  let a := fun t : X ↦ χ (ρ • t) • m.realCoeff 0
  let b := fun t : X ↦ χ (ρ • t) • m.imagCoeff 0
  have read (side : Bool) :
      amp side ρ = fun t ↦ chirpedPiece side m.damping m.chirp (a t) (b t) t := by
    funext t
    have poly (w : Fin 1 → Y) :
        m.polynomial coord (fun _ ↦ 0) (fun _ _ ↦ 0) w t = w 0 := by
      simp [PolynomialMark.polynomial,Fin.sum_univ_one]
    have factor : relativeFactor (fun x ↦ m.damping x x) t =
        Real.exp ((‖t‖^2-m.damping t t)/2) := by
      unfold relativeFactor
      congr 1
      ring
    dsimp only [a,b]
    rw [chirpedPiece_common_scale]
    cases side <;> simp only [amp,PolynomialMark.chartAmplitude,PolynomialMark.chirped,
      if_true,Bool.false_eq_true,if_false,poly,factor,chirpedPiece,smul_smul,mul_comm]
  rw [read false,read true,chirped_zero_width m.frequency m.damping m.chirp a b y u v]
  simp only [a,b,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

private theorem chargedNormalGroundAgreement
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S q F e σ) (z : X) (hz : z ∈ N.domain)
    (regular : ContDiffAt ℝ ∞ (F ∘ (e.symm : X → M)) z)
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (hb : ∀ i, b i ∈ (normedMixedStressPencil N.stress (N.row z) ξ).ker)
    (m : PolynomialMark (Fin 1) n (criticalDim n))
    (freq : m.frequency = ξ)
    (damp : m.damping = markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)
    (realCol : m.realCoeff 0 = N.groundVector z m.frequency (b 0))
    (imagCol : m.imagCoeff 0 = N.groundVector z m.frequency (b 1))
    (pre : List (Fin n → MvPolynomial (Fin n) ℂ)) (χ : X → ℝ)
    (coord : Fin n → StrongDual ℝ X) (ρ α : ℝ) (dα : StrongDual ℝ X) (y u v : X) :
    let fs := pre ++ [rankOne (nativeRightColumn b) (1 : MvPolynomial (Fin n) ℂ)]
    let AB := finitePrimaryCovectorAmplitudes H hs hp χ ρ 0 fs
    let V := primaryReconstructedAmplitudes N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) ξ AB.1 AB.2 z 0
    let amp := m.chartAmplitude χ coord (fun _ ↦ 0) (fun _ _ ↦ 0) true
    let reconstructed := spatialAmplitudeKernel ξ (fun t ↦ (V t).1) (fun t ↦ (V t).2) 0 y α dα u v
    reconstructed = spatialAmplitudeKernel m.frequency (amp false ρ) (amp true ρ) 0 y α dα u v ∧
      reconstructed = α^2 * ((1/2:ℝ) * (χ (ρ • y))^2 * Real.exp (-(primaryHessian H y y).im) *
        N.groundEnergy z ξ (b 0) (b 1) * ξ u * ξ v) := by
  intro fs AB V amp reconstructed
  have lift : reconstructed = α^2 * ((1/2:ℝ) * (χ (ρ • y))^2 * Real.exp (-(primaryHessian H y y).im) *
      N.groundEnergy z ξ (b 0) (b 1) * ξ u * ξ v) := by
    unfold reconstructed
    rw [chargedSpatialKernelZero]
    exact congrArg (fun s : ℝ ↦ α^2 * s)
      (normalMeanChart_finitePrimary_kernel_zero N z hz regular H hs hp ξ b hb pre χ ρ y u v)
  have decay : m.damping y y = (primaryHessian H y y).im := by rw [damp] <;> rfl
  refine ⟨lift.trans ?_,lift⟩
  unfold amp
  rw [chargedSpatialKernelZero,chargedSingleGroundKernel m χ coord ρ y u v,
    decay,realCol,imagCol,freq,NormalMeanChart.groundEnergy]

/-- Compare the physical ground packet with the reconstructed packet on the
same angular draw. The normal synthesis already rotates the columns to
(−N₁,N₀). The statement is confined to their masked Hermitian slot at
width zero, for arbitrary offset cutoff scale and test directions. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_ground_packet_zero
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {«ι» H₀ : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {i : «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active)
    (pre : List (Fin n → MvPolynomial (Fin n) ℂ)) (mask : X → ℝ) (ρ : ℝ) (y u v : X) :
    let P := R.packet
    let field := P.original j
    let p := (z,field.offset z + P.samplingRadius • (P.key j θ).val)
    let data := field.angular.physical p (P.phasePoint_mem j θ z (R.subset hz))
    let H := field.angular.hessian p
    let b := field.angular.right p
    let ξ := field.frequency p
    let menu := P.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
      R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
    let m := menu.mark θ (0,z)
    let fs := pre ++ [rankOne (nativeRightColumn b) (1 : MvPolynomial (Fin n) ℂ)]
    let AB := finitePrimaryCovectorAmplitudes H data.2.2.1 data.2.2.2.2.1 R.ground.cut ρ 0 fs
    let V := primaryReconstructedAmplitudes R.normal.stress site.σ
      (site.reference ∘ ((site.chart i).symm : X → M)) R.normal.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) ξ AB.1 AB.2 z 0
    let amp := m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.multi true
    let reconstructed := spatialAmplitudeKernel ξ (fun t ↦ (V t).1) (fun t ↦ (V t).2)
      0 y (mask z) (fderiv ℝ mask z) u v
    reconstructed = spatialAmplitudeKernel m.frequency (amp false ρ) (amp true ρ)
      0 y (mask z) (fderiv ℝ mask z) u v ∧
      reconstructed = (mask z)^2 * ((1/2:ℝ) * (R.ground.cut (ρ • y))^2 *
        Real.exp (-(primaryHessian H y y).im) *
        R.normal.groundEnergy z ξ (b 0) (b 1) * ξ u * ξ v) := by
  intro P field p data H b ξ menu m fs AB V amp reconstructed
  have inRoom : z ∈ P.window := R.subset hz
  have inDomain : z ∈ R.normal.domain := P.inDomain inRoom
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ (site.reference ∘ ((site.chart i).symm : X → M)) z :=
    ((site.smooth ((site.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (R.normal.inside inDomain))).contDiffAt
  have null (k : Fin 2) : b k ∈ (normedMixedStressPencil R.normal.stress (R.normal.row z) ξ).ker :=
    (mem_normedMixedStressPencil_ker_iff _ _ _ _).mpr
      ((mem_mixedStressPencil_ker_iff _ _ _ _).mp (data.1 k))
  have read := P.ground_packet_at j R.ground.smoothGate R.ground.gateSupport
    R.ground.smoothCut R.ground.compactCut R.ground.unitCut z inRoom
    (R.ground.plateau z (subset_closure hz)).eq_of_nhds θ
  exact chargedNormalGroundAgreement R.normal z inDomain regular H data.2.2.1 data.2.2.2.2.1
    ξ b null m read.1 read.2.2.1 read.2.2.2.2.1 read.2.2.2.2.2.1 pre R.ground.cut
    menu.coordinate ρ (mask z) (fderiv ℝ mask z) y u v

#print axioms CriticalEmbedding.Endpoint.charged_ground_packet_zero

section MovingGround

/-- The first moving correction to the frozen sine column. The tangent
coefficient is taken at the original center, with no change of angular point. -/
def registeredGroundMotion (ξ : StrongDual ℝ X) (z : X) («D» : X →L[ℝ] Y) (y : X) : Y :=
  let A := (-1/2:ℝ) • «D»
  (ξ y-ξ z) • (A y-A z)

theorem registered_ground_motion_jet (ξ : StrongDual ℝ X) (z : X) («D» : X →L[ℝ] Y) :
    let C := registeredGroundMotion ξ z «D»
    ContDiff ℝ ∞ C ∧ C z = 0 ∧ fderiv ℝ C z = 0 ∧
    ∀ u : X, fderiv ℝ (fderiv ℝ C) z u u = -(ξ u) • «D» u := by
  intro C
  let A := (-1/2:ℝ) • «D»
  have reg : ContDiff ℝ ∞ C :=
    (ξ.contDiff.sub contDiff_const).smul (A.contDiff.sub contDiff_const)
  have first (x u : X) : fderiv ℝ C x u =
      (ξ x-ξ z) • A u + ξ u • (A x-A z) := by
    have da := (ξ.hasFDerivAt (x:=x)).sub_const (ξ z)
    have db := (A.hasFDerivAt (x:=x)).sub_const (A z)
    change fderiv ℝ (fun y => (ξ y-ξ z) • (A y-A z)) x u = _
    rw [fderiv_fun_smul da.differentiableAt db.differentiableAt,da.fderiv,db.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,add_comm]
  refine ⟨reg,by simp [C,registeredGroundMotion],?_,?_⟩
  · ext u : 1
    simp [first]
  intro u
  have same : (fun y => fderiv ℝ C y u) =
      (fun y => (ξ y-ξ z) • A u + ξ u • (A y-A z)) := funext fun y => first y u
  have h₁ := ((ξ.hasFDerivAt (x:=z)).sub_const (ξ z)).smul_const (A u)
  have h₂ := ((A.hasFDerivAt (x:=z)).sub_const (A z)).const_smul (ξ u)
  have dr : DifferentiableAt ℝ (fderiv ℝ C) z :=
    (reg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have pair : fderiv ℝ (fun y => fderiv ℝ C y u) z u = fderiv ℝ (fderiv ℝ C) z u u := by
    rw [fderiv_clm_apply dr (differentiableAt_const u)]
    simp
  rw [← pair,same,(h₁.add h₂).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,A]
  module

/-- Test the actual position allowance at the center. The second derivative
of the displacement is seen at the square of the observing wavelength. -/
theorem registered_ground_motion_cost (ξ : StrongDual ℝ X) (z : X) («D» : X →L[ℝ] Y)
    (V : X → Y) (u : X) (m : ℕ) (hm : 1 ≤ m) (δ : {d:ℝ // 0<d}) (O : Set X)
    (cost : ℝ)
    (paid : ForcingJet (m+1) δ O {z} (V-(V+registeredGroundMotion ξ z «D»)) cost) :
    (δ:ℝ)^2*(|ξ u| * ‖«D» u‖) ≤ cost*‖u‖*‖u‖ := by
  let C := registeredGroundMotion ξ z «D»
  obtain ⟨reg,_,_,read⟩ := registered_ground_motion_jet ξ z «D»
  have eq : V-(V+registeredGroundMotion ξ z «D») = -C := by unfold C; abel
  rw [eq] at paid
  have upper : (δ:ℝ)^2*‖fderiv ℝ (fderiv ℝ C) z‖ ≤ cost := by
    have jet := paid.budget.2.2 2 (by omega) z (mem_singleton _)
    rw [iteratedFDeriv_neg_apply,norm_neg] at jet
    simpa only [norm_iteratedFDeriv_zero] using
      (show (δ:ℝ)^2*‖iteratedFDeriv ℝ 0 (fderiv ℝ (fderiv ℝ C)) z‖ ≤ cost from by
        rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
        exact jet)
  let H := fderiv ℝ (fderiv ℝ C) z
  have h : ‖H u u‖ = |ξ u| * ‖«D» u‖ := by
    change ‖fderiv ℝ (fderiv ℝ (registeredGroundMotion ξ z «D»)) z u u‖ = _
    rw [read u,norm_smul,Real.norm_eq_abs,abs_neg]
  rw [← h]
  calc
    _ ≤ (δ:ℝ)^2*(‖H‖*‖u‖*‖u‖) :=
      mul_le_mul_of_nonneg_left (((H u).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg _))) (sq_nonneg _)
    _ = (δ:ℝ)^2*‖H‖*‖u‖*‖u‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper (norm_nonneg _)) (norm_nonneg _)

private theorem registered_single_ground_velocity (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (plateau : ∀ x : X, ‖x‖ < 1 → χ x = 1)
    (coord : Fin n → StrongDual ℝ X) (ρ : ℝ) (d : {s:ℝ // 0<s}) (z u : X) :
    let amp := m.chartAmplitude χ coord (fun _ ↦ 0) (fun _ _ ↦ 0) true
    fderiv ℝ (GaussianPrimary.realPosition m.frequency (amp false ρ) (amp true ρ) z d) z u =
      -(m.frequency u) • m.imagCoeff 0 := by
  intro amp
  let f := fun side (y : X) => chirpedPiece side m.damping m.chirp (m.realCoeff 0) (m.imagCoeff 0) y
  have smooth (side) : ContDiff ℝ ∞ (f side) := by
    let view := fun y : X => (((0:ℝ),(0:ℝ)),y)
    have sv : ContDiff ℝ ∞ view := contDiff_const.prodMk contDiff_id
    exact (chirpedPiece_smooth (P:=ℝ) side (fun _ => m.damping) (fun _ => m.chirp)
      (fun _ => m.realCoeff 0) (fun _ => m.imagCoeff 0)
      contDiff_const contDiff_const contDiff_const contDiff_const).comp sv
  have same (side : Bool) : amp side ρ =ᶠ[𝓝 (0:X)] f side := by
    have «near» : ∀ᶠ t : X in 𝓝 0, ‖ρ • t‖ < 1 :=
      (show ContinuousAt (fun t : X => ‖ρ • t‖) 0 from (continuous_id.const_smul ρ).norm.continuousAt).eventually
        (gt_mem_nhds (by simp : ‖ρ • (0:X)‖ < 1))
    filter_upwards [«near»] with t ht
    have poly (w : Fin 1 → Y) :
        m.polynomial coord (fun _ ↦ 0) (fun _ _ ↦ 0) w t = w 0 := by
      simp [PolynomialMark.polynomial,Fin.sum_univ_one]
    have factor : relativeFactor (fun x ↦ m.damping x x) t =
        Real.exp ((‖t‖^2-m.damping t t)/2) := by
      unfold relativeFactor
      congr 1
      ring
    simp only [amp,PolynomialMark.chartAmplitude,PolynomialMark.chirped,if_true,poly,
      plateau t ht,one_smul,factor,f,chirpedPiece]
  have even : (fun y => f false (-y)) = f false := by
    funext y
    simp [f,chirpedPiece]
  have diff (side : Bool) : DifferentiableAt ℝ (amp side ρ) (0:X) :=
    ((smooth side).differentiable (by simp) 0).congr_of_eventuallyEq (same side)
  have reflected := ((smooth false).differentiable (by simp) (-(0:X))).hasFDerivAt.comp 0
    ((hasFDerivAt_id (0:X)).neg)
  change HasFDerivAt (fun y => f false (-y))
    ((fderiv ℝ (f false) (-(0:X))).comp (-(ContinuousLinearMap.id ℝ X))) 0 at reflected
  rw [even,neg_zero] at reflected
  have point := DFunLike.congr_fun reflected.fderiv u
  change fderiv ℝ (f false) 0 u = fderiv ℝ (f false) 0 (-u) at point
  rw [map_neg] at point
  have van : fderiv ℝ (amp false ρ) 0 u = 0 := by
    rw [(same false).fderiv_eq]
    have twice : (2:ℝ) • fderiv ℝ (f false) 0 u = 0 := by
      rw [two_smul]
      exact (congrArg (fun y => y+fderiv ℝ (f false) 0 u) point).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp twice).resolve_left (by norm_num)
  have imag : amp true ρ 0 = m.imagCoeff 0 := by
    rw [(same true).eq_of_nhds]
    simp [f,chirpedPiece]
  have first := (position_derivatives m.frequency (amp false ρ) (amp true ρ) d.property.ne'
    z 0 u (diff false) (diff true)).1
  simpa [GaussianPrimary.phase,GaussianPrimary.envelope,realRow,envelopeRow,van,imag] using first


set_option maxHeartbeats 7500000 in
/-- Read the very same angular point used by the ground packet. The
quadratic correction cancels the Hessian pairing of its center velocity.
Its price is tested on the original position, before any replacement. -/
theorem OriginalSpatialSiteRoom.registered_ground_motion
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {L H₀ : Type*} [Fintype L] {site : MixedPhysicalSite Key L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active)
    (ρ : ℝ) (d : {s:ℝ // 0<s}) :
    let field := R.packet.original j
    let p := (z,field.offset z + R.packet.samplingRadius • (R.packet.key j θ).val)
    let ξ := field.frequency p
    let right := field.angular.right p 1
    let N := fun y : X => field.angular.realGround 1 (y,p.2)
    let G := site.reference ∘ ((site.chart i).symm : X → M)
    let menu := R.packet.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
      R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
    let m := menu.mark θ ((d:ℝ),z)
    let amp := fun side => (fun y : X => menu.cutoff (ρ • y)) • menu.amplitude θ ((d:ℝ),z) side
    let V := GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d
    let C := registeredGroundMotion ξ z (fderiv ℝ N z)
    ContDiff ℝ ∞ C ∧ C z = 0 ∧ fderiv ℝ C z = 0 ∧
    ∀ u : X,
      fderiv ℝ V z u = -(ξ u) • N z ∧
      site.σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) =
        -(ξ u)^2 * right u ∧
      inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) +
        inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ C) z u u) = 0 ∧
      ∀ (grade : ℕ) (_ : 1 ≤ grade) (O : Set X) (δ : {s:ℝ // 0<s}) (cost : ℝ),
        ForcingJet (grade+1) δ O {z} (V-(V+C)) cost →
          (δ:ℝ)^2*|(ξ u)^2 * right u| ≤
            |site.σ⁻¹| * ‖fderiv ℝ G z u‖*(cost*‖u‖*‖u‖) := by
  intro field p ξ right N G menu m amp V C
  obtain ⟨reg,val,first,second⟩ := registered_ground_motion_jet ξ z (fderiv ℝ N z)
  refine ⟨reg,val,first,?_⟩
  intro u
  have live : p ∈ field.angular.guard := R.packet.phasePoint_mem j θ z (R.subset hz)
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ G z :=
    ((site.smooth ((site.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (R.normal.inside (R.packet.inDomain (R.subset hz))))).contDiffAt
  have dr : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (regular.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have plateau : R.ground.gate z = 1 := (R.ground.plateau z (subset_closure hz)).eq_of_nhds
  have freq : m.frequency = ξ := by
    change R.ground.gate z • ξ = ξ
    rw [plateau,one_smul]
  have imag : m.imagCoeff 0 = N z := by
    change R.ground.gate z • N z = N z
    rw [plateau,one_smul]
  have velocity : fderiv ℝ V z u = -(ξ u) • N z := by
    have read := registered_single_ground_velocity m R.ground.cut R.ground.unitCut menu.coordinate ρ d z u
    have eq (side : Bool) : amp side =
        m.chartAmplitude R.ground.cut menu.coordinate (fun _ => 0) (fun _ _ => 0) true side ρ := by
      funext y
      change R.ground.cut (ρ • y) • m.chartAmplitude R.ground.cut menu.coordinate
        (fun _ => 0) (fun _ _ => 0) false side 0 y = _
      simp only [PolynomialMark.chartAmplitude,Bool.false_eq_true,if_false,if_true,smul_smul]
      rw [mul_comm]
    change fderiv ℝ (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d) z u = _
    rw [eq false,eq true]
    exact read.trans (by rw [freq,imag])
  have hp : site.σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (N z) = ξ u * right u := by
    refine (field.angular.realGround_hessian_pairing 1 live u u).trans ?_
    change (1/2:ℝ)*(ξ u * right u + ξ u * right u) = _
    ring
  have move : site.σ⁻¹ * inner ℝ (fderiv ℝ G z u) (fderiv ℝ N z u) = -(ξ u * right u) := by
    refine (field.angular.realGround_first_transport 1 live dr u u).trans ?_
    change -((1/2:ℝ)*(ξ u * right u + ξ u * right u)) = _
    ring
  have nonzero : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have bad : site.σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) =
      -(ξ u)^2 * right u := by
    rw [velocity,real_inner_smul_right,mul_left_comm,hp]
    ring
  have restore : site.σ⁻¹ * inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ C) z u u) =
      (ξ u)^2 * right u := by
    rw [show fderiv ℝ (fderiv ℝ C) z u u = _ from second u,real_inner_smul_right,mul_left_comm,move]
    ring
  refine ⟨velocity,bad,?_,?_⟩
  · apply mul_left_cancel₀ (inv_ne_zero nonzero)
    rw [mul_add,bad,restore,mul_zero,neg_mul,neg_add_cancel]
  intro grade hg O δ cost paid
  have measured := registered_ground_motion_cost ξ z (fderiv ℝ N z) V u grade hg δ O cost paid
  rw [← restore,abs_mul]
  have size : ‖fderiv ℝ (fderiv ℝ C) z u u‖ = |ξ u| * ‖fderiv ℝ N z u‖ := by
    rw [show fderiv ℝ (fderiv ℝ C) z u u = _ from second u,norm_smul,Real.norm_eq_abs,abs_neg]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ C) z u u))
    (abs_nonneg _)) (sq_nonneg (δ:ℝ))).trans
  rw [size]
  exact (show _ = |site.σ⁻¹| * ‖fderiv ℝ G z u‖*((δ:ℝ)^2*(|ξ u| * ‖fderiv ℝ N z u‖)) by ring).le.trans
    (mul_le_mul_of_nonneg_left measured (mul_nonneg (abs_nonneg _) (norm_nonneg _)))

#print axioms OriginalSpatialSiteRoom.registered_ground_motion

/-- Native phase and damping are kept together.  Only the coefficient
multiplying the sine will be transported. -/
def registeredGroundCarrier (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (ρ : ℝ) (d : {s : ℝ // 0<s}) (z : X) (sine : Bool) (x : X) : ℝ :=
  let y := GaussianPrimary.offset z d x
  let t := m.frequency (x-z)/(d:ℝ)^2 + m.chirp y y/2
  ((d:ℝ)^2 * χ (ρ • y) * Real.exp (-(m.damping y y)/2)) *
    (if sine then Real.sin t else Real.cos t)

set_option maxHeartbeats 2500000 in
theorem registered_ground_carrier (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (unit : ∀ x : X, ‖x‖ < 1 → χ x = 1)
    (ρ : ℝ) (d : {s : ℝ // 0<s}) (z : X) :
    let c := registeredGroundCarrier m χ ρ d z false
    let s := registeredGroundCarrier m χ ρ d z true
    ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ s ∧ c z = (d:ℝ)^2 ∧ s z = 0 ∧
      fderiv ℝ c z = 0 ∧ fderiv ℝ s z = m.frequency := by
  intro c s
  let y := GaussianPrimary.offset z d
  let g := fun x => χ (ρ • y x)
  let q := fun (B : X →L[ℝ] StrongDual ℝ X) (x : X) => B (y x) (y x)
  let a := fun x => (d:ℝ)^2 * g x * Real.exp (-(q m.damping x)/2)
  let t := fun x => m.frequency (x-z)/(d:ℝ)^2 + q m.chirp x/2
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sg : ContDiff ℝ ∞ g := smooth.comp (sy.const_smul ρ)
  have sq (B : X →L[ℝ] StrongDual ℝ X) : ContDiff ℝ ∞ (q B) :=
    (B.contDiff.comp sy).clm_apply sy
  have sa : ContDiff ℝ ∞ a :=
    (contDiff_const.mul sg).mul (((sq m.damping).neg.div_const 2).exp)
  have st : ContDiff ℝ ∞ t :=
    ((m.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _).add
      ((sq m.chirp).div_const 2)
  have yz : y z = 0 := by simp [y,GaussianPrimary.offset]
  have eq : g =ᶠ[𝓝 z] (fun _ => 1) := by
    have small : ∀ᶠ x in 𝓝 z, ‖ρ • y x‖ < 1 :=
      (sy.continuous.const_smul ρ).norm.continuousAt.eventually
        (gt_mem_nhds (by simp [yz] : ‖ρ • y z‖ < 1))
    filter_upwards [small] with x hx using unit _ hx
  have dg : HasFDerivAt g (0 : StrongDual ℝ X) z :=
    (hasFDerivAt_const (1:ℝ) z).congr_of_eventuallyEq eq
  have dq (B : X →L[ℝ] StrongDual ℝ X) : HasFDerivAt (q B) (0 : StrongDual ℝ X) z := by
    have deriv := (sq B).differentiable (by simp) z
    suffices h : fderiv ℝ (q B) z = 0 by exact h ▸ deriv.hasFDerivAt
    ext u
    unfold q
    rw [fderiv_clm_apply ((B.contDiff.comp sy).differentiable (by simp) z)
      (sy.differentiable (by simp) z)]
    simp [yz]
  have da : HasFDerivAt a (0 : StrongDual ℝ X) z := by
    unfold a
    simp only [div_eq_inv_mul]
    simpa using (dg.const_mul ((d:ℝ)^2)).mul ((dq m.damping).neg.const_mul (2:ℝ)⁻¹).exp
  have dt : HasFDerivAt t (((d:ℝ)^2)⁻¹ • m.frequency) z := by
    unfold t
    simp only [div_eq_inv_mul]
    simpa [Function.comp_def] using
      ((m.frequency.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).const_mul
        ((d:ℝ)^2)⁻¹).add ((dq m.chirp).const_mul (2:ℝ)⁻¹)
  have az : a z = (d:ℝ)^2 := by simp [a,eq.eq_of_nhds,q,yz]
  have tz : t z = 0 := by simp [t,q,yz]
  change ContDiff ℝ ∞ (fun x => a x * Real.cos (t x)) ∧
    ContDiff ℝ ∞ (fun x => a x * Real.sin (t x)) ∧ a z * Real.cos (t z) = _ ∧
    a z * Real.sin (t z) = _ ∧ fderiv ℝ (fun x => a x * Real.cos (t x)) z = _ ∧
      fderiv ℝ (fun x => a x * Real.sin (t x)) z = _
  refine ⟨sa.mul st.cos,sa.mul st.sin,by simp [az,tz],by simp [tz],?_,?_⟩
  · rw [(da.mul dt.cos).fderiv]
    simp [tz]
  · rw [(da.mul dt.sin).fderiv]
    simp [tz,az,smul_smul,pow_ne_zero 2 d.property.ne']

/-- Moving the sine column at half its tangent speed preserves *both*
central velocities. -/
def registeredMovingPosition (a b : X → ℝ) (z : X) (A B : Y)
    («D» : X →L[ℝ] Y) (x : X) : Y :=
  a x • A + b x • (B + (1/2:ℝ) • «D» (x-z))

theorem registered_moving_velocity (a b : X → ℝ) (z : X) (A B : Y)
    («D» : X →L[ℝ] Y) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) :
    let W := registeredMovingPosition a b z A B «D»
    ContDiff ℝ ∞ W ∧ ∀ x u : X, fderiv ℝ W x u =
      fderiv ℝ a x u • A + fderiv ℝ b x u • (B + (1/2:ℝ) • «D» (x-z)) +
      b x • ((1/2:ℝ) • «D» u) := by
  intro W
  let L := fun x => B + (1/2:ℝ) • «D» (x-z)
  have sl : ContDiff ℝ ∞ L :=
    contDiff_const.add ((«D».contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _)
  refine ⟨(sa.smul contDiff_const).add (sb.smul sl),?_⟩
  intro x u
  have dl : HasFDerivAt L ((1/2:ℝ) • «D») x := by
    simpa [L,Function.comp_def] using
      (((«D».hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_smul (1/2:ℝ)).const_add B)
  have h := (((sa.differentiable (by simp) x).hasFDerivAt.smul_const A).add
    ((sb.differentiable (by simp) x).hasFDerivAt.smul dl))
  rw [show fderiv ℝ W x = _ from h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,L]
  abel

set_option maxHeartbeats 1800000 in
theorem registered_moving_center (a b : X → ℝ) (z : X) (A B : Y)
    («D» : X →L[ℝ] Y) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (da : fderiv ℝ a z = 0) (bz : b z = 0) (u : X)
    (G : X →L[ℝ] Y) (K : Y)
    (na : inner ℝ (G u) A = 0) (nb : inner ℝ (G u) B = 0)
    (transport : inner ℝ (G u) («D» u) + inner ℝ K B = 0) :
    let W := registeredMovingPosition a b z A B «D»
    W z = a z • A ∧ fderiv ℝ W z u = fderiv ℝ b z u • B ∧
    inner ℝ K (fderiv ℝ W z u) + inner ℝ (G u) (fderiv ℝ (fderiv ℝ W) z u u) = 0 := by
  intro W
  obtain ⟨sw,read⟩ := registered_moving_velocity a b z A B «D» sa sb
  have first : fderiv ℝ W z u = fderiv ℝ b z u • B := by
    rw [read]
    simp [da,bz]
  refine ⟨by simp [W,registeredMovingPosition,bz],first,?_⟩
  let L := fun x => B + (1/2:ℝ) • «D» (x-z)
  have dl : HasFDerivAt L ((1/2:ℝ) • «D») z := by
    simpa [L,Function.comp_def] using
      (((«D».hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).const_smul (1/2:ℝ)).const_add B)
  have row (f : X → ℝ) (sf : ContDiff ℝ ∞ f) :
      DifferentiableAt ℝ (fun x => fderiv ℝ f x u) z :=
    ((sf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z).clm_apply
      (differentiableAt_const u)
  have h := (((row a sa).hasFDerivAt.smul_const A).add
    ((row b sb).hasFDerivAt.smul dl)).add
      ((sb.differentiable (by simp) z).hasFDerivAt.smul_const ((1/2:ℝ) • «D» u))
  have diff : DifferentiableAt ℝ (fderiv ℝ W) z :=
    (sw.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have pair : fderiv ℝ (fun x => fderiv ℝ W x u) z u = fderiv ℝ (fderiv ℝ W) z u u := by
    rw [fderiv_clm_apply diff (differentiableAt_const u)]
    simp
  have same : (fun x => fderiv ℝ W x u) =
      (fun x => fderiv ℝ a x u • A + fderiv ℝ b x u • L x + b x • ((1/2:ℝ) • «D» u)) :=
    funext fun x => read x u
  rw [first,← pair,same,h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,L,sub_self,map_zero,smul_zero,add_zero,
    inner_add_right,real_inner_smul_right,na,nb]
  rw [eq_neg_of_add_eq_zero_left transport]
  ring

set_option maxHeartbeats 6500000 in
/-- The selected mark with a moving sine column in each quadrature.
Both velocities and their mixed diagonal are preserved at the center.
The second variations now cancel inside the native fields themselves. -/
theorem OriginalSpatialSiteRoom.registered_unfrozen_pair
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {L H₀ : Type*} [Fintype L] {site : MixedPhysicalSite Key L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active)
    (ρ : ℝ) (d : {s:ℝ // 0<s}) :
    let field := R.packet.original j
    let p := (z,field.offset z + R.packet.samplingRadius • (R.packet.key j θ).val)
    let ξ := field.frequency p
    let N := fun (k : Fin 2) (y : X) => field.angular.realGround k (y,p.2)
    let G := site.reference ∘ ((site.chart i).symm : X → M)
    let menu := R.packet.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
      R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
    let m := menu.mark θ ((d:ℝ),z)
    let c := registeredGroundCarrier m R.ground.cut ρ d z false
    let s := registeredGroundCarrier m R.ground.cut ρ d z true
    let V := registeredMovingPosition c (-s) z (m.realCoeff 0) (m.imagCoeff 0) (fderiv ℝ (N 1) z)
    let W := registeredMovingPosition c s z (m.imagCoeff 0) (m.realCoeff 0) (fderiv ℝ (N 0) z)
    ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ m.frequency = ξ ∧
      V z = (d:ℝ)^2 • N 0 z ∧ W z = (d:ℝ)^2 • N 1 z ∧
      ∀ u : X, fderiv ℝ V z u = -(ξ u) • N 1 z ∧ fderiv ℝ W z u = ξ u • N 0 z ∧
      inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) +
        inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ V) z u u) = 0 ∧
      inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ W z u) +
        inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ W) z u u) = 0 ∧
      ∀ v : X, (1/2:ℝ) * (inner ℝ (fderiv ℝ V z u) (fderiv ℝ V z v) +
        inner ℝ (fderiv ℝ W z u) (fderiv ℝ W z v)) =
          (1/2:ℝ) * (‖m.realCoeff 0‖^2 + ‖m.imagCoeff 0‖^2) * ξ u * ξ v := by
  intro field p ξ N G menu m c s V W
  have live : p ∈ field.angular.guard := R.packet.phasePoint_mem j θ z (R.subset hz)
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ G z :=
    ((site.smooth ((site.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (R.normal.inside (R.packet.inDomain (R.subset hz))))).contDiffAt
  have dr : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (regular.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have plateau : R.ground.gate z = 1 := (R.ground.plateau z (subset_closure hz)).eq_of_nhds
  have freq : m.frequency = ξ := by
    change R.ground.gate z • ξ = ξ
    rw [plateau,one_smul]
  have real : m.realCoeff 0 = N 0 z := by
    change R.ground.gate z • N 0 z = N 0 z
    rw [plateau,one_smul]
  have imag : m.imagCoeff 0 = N 1 z := by
    change R.ground.gate z • N 1 z = N 1 z
    rw [plateau,one_smul]
  obtain ⟨sc,ss,cz,sz,dc,ds⟩ := registered_ground_carrier m R.ground.cut
    R.ground.smoothCut R.ground.unitCut ρ d z
  change ContDiff ℝ ∞ c at sc
  change ContDiff ℝ ∞ s at ss
  change c z = (d:ℝ)^2 at cz
  change s z = 0 at sz
  change fderiv ℝ c z = 0 at dc
  change fderiv ℝ s z = m.frequency at ds
  have ns : ContDiff ℝ ∞ (-s) := ss.neg
  have dn : fderiv ℝ (-s) z = -ξ := by
    have neg : fderiv ℝ (-s) z = -(fderiv ℝ s z) :=
      (ss.differentiable (by simp) z).hasFDerivAt.neg.fderiv
    rw [neg,ds,freq]
  have nz : (-s) z = 0 := by simp [sz]
  have norm (k : Fin 2) (u : X) : inner ℝ (fderiv ℝ G z u) (N k z) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨u,rfl⟩
  have transport (k : Fin 2) (u : X) :
      inner ℝ (fderiv ℝ G z u) (fderiv ℝ (N k) z u) +
        inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (N k z) = 0 := by
    have nzσ : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    apply mul_left_cancel₀ (inv_ne_zero nzσ)
    rw [mul_add,mul_zero]
    exact eq_neg_iff_add_eq_zero.mp ((field.angular.realGround_first_transport k live dr u u).trans
      (congrArg Neg.neg (field.angular.realGround_hessian_pairing k live u u).symm))
  have first (u : X) := registered_moving_center c (-s) z (m.realCoeff 0) (m.imagCoeff 0)
    (fderiv ℝ (N 1) z) sc ns dc nz u (fderiv ℝ G z) (fderiv ℝ (fderiv ℝ G) z u u)
    (by rw [real]; exact norm 0 u) (by rw [imag]; exact norm 1 u) (by rw [imag]; exact transport 1 u)
  have second (u : X) := registered_moving_center c s z (m.imagCoeff 0) (m.realCoeff 0)
    (fderiv ℝ (N 0) z) sc ss dc sz u (fderiv ℝ G z) (fderiv ℝ (fderiv ℝ G) z u u)
    (by rw [imag]; exact norm 1 u) (by rw [real]; exact norm 0 u) (by rw [real]; exact transport 0 u)
  have vr (u : X) : fderiv ℝ V z u = -(ξ u) • N 1 z := by
    rw [(first u).2.1,dn,imag] <;> rfl
  have vi (u : X) : fderiv ℝ W z u = ξ u • N 0 z := by
    rw [(second u).2.1,ds,freq,real]
  refine ⟨(registered_moving_velocity c (-s) z (m.realCoeff 0) (m.imagCoeff 0) (fderiv ℝ (N 1) z) sc ns).1,
    (registered_moving_velocity c s z (m.imagCoeff 0) (m.realCoeff 0) (fderiv ℝ (N 0) z) sc ss).1,freq,?_,?_,?_⟩
  · rw [(first 0).1,cz,real]
  · rw [(second 0).1,cz,imag]
  intro u
  refine ⟨vr u,vi u,(first u).2.2,(second u).2.2,?_⟩
  intro v
  rw [vr u,vr v,vi u,vi v,real,imag]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

#print axioms OriginalSpatialSiteRoom.registered_unfrozen_pair

/-- Away from the center both new velocity terms enter the diagonal
invoice.  At x = z the two increments vanish since the sine is zero. -/
theorem registered_moving_diagonal (a b : X → ℝ) (z : X) (A B : Y)
    («D» : X →L[ℝ] Y) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (x u v : X) :
    let W := registeredMovingPosition a b z A B «D»
    let V := registeredMovingPosition a b z A B 0
    let E := fun h : X => fderiv ℝ b x h • ((1/2:ℝ) • «D» (x-z)) +
      b x • ((1/2:ℝ) • «D» h)
    (∀ h, fderiv ℝ W x h = fderiv ℝ V x h + E h) ∧
    |inner ℝ (fderiv ℝ W x u) (fderiv ℝ W x v) -
      inner ℝ (fderiv ℝ V x u) (fderiv ℝ V x v)| ≤
      ‖E u‖ * ‖fderiv ℝ W x v‖ + ‖fderiv ℝ V x u‖ * ‖E v‖ := by
  intro W V E
  have changeRow (h : X) : fderiv ℝ W x h = fderiv ℝ V x h + E h := by
    rw [(registered_moving_velocity a b z A B «D» sa sb).2,
      (registered_moving_velocity a b z A B 0 sa sb).2]
    simp only [E,ContinuousLinearMap.zero_apply,smul_zero,add_zero,smul_add]
    abel
  refine ⟨changeRow,?_⟩
  have split : inner ℝ (fderiv ℝ W x u) (fderiv ℝ W x v) -
      inner ℝ (fderiv ℝ V x u) (fderiv ℝ V x v) =
      inner ℝ (E u) (fderiv ℝ W x v) + inner ℝ (fderiv ℝ V x u) (E v) := by
    rw [changeRow u,changeRow v,inner_add_left,inner_add_right]
    ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))

#print axioms registered_moving_diagonal

set_option maxHeartbeats 1800000 in
/-- Zero transport recovers the old Fin 1 packet on the entire chart,
including the original cutoff outside the carrier. -/
theorem registered_moving_frozen (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → StrongDual ℝ X)
    (ρ : ℝ) (d : {s:ℝ // 0<s}) (z : X) :
    let c := registeredGroundCarrier m χ ρ d z false
    let s := registeredGroundCarrier m χ ρ d z true
    let amp := fun side => (fun y : X => χ (ρ • y)) •
      m.chartAmplitude χ coord (fun _ => 0) (fun _ _ => 0) false side 0
    GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d =
      registeredMovingPosition c (-s) z (m.realCoeff 0) (m.imagCoeff 0) 0 ∧
    GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z d =
      registeredMovingPosition c s z (m.imagCoeff 0) (m.realCoeff 0) 0 := by
  intro c s amp
  have value (x : X) (side : Bool) :
      let y := GaussianPrimary.offset z d x
      GaussianPrimary.positionAmplitude (amp side) z d x =
        ((d:ℝ)^2 * χ (ρ • y) * Real.exp (-(m.damping y y)/2)) •
          m.chirped coord (fun _ => 0) (fun _ _ => 0) side y := by
    intro y
    have fac : GaussianPrimary.envelope y * relativeFactor (fun t => m.damping t t) y =
        Real.exp (-(m.damping y y)/2) := by
      unfold GaussianPrimary.envelope relativeFactor
      rw [← Real.exp_add]
      congr 1
      ring
    change (d:ℝ)^2 • (GaussianPrimary.envelope y • (χ (ρ • y) •
      m.chartAmplitude χ coord (fun _ => 0) (fun _ _ => 0) false side 0 y)) = _
    rw [← fac]
    simp only [PolynomialMark.chartAmplitude,Bool.false_eq_true,if_false,smul_smul]
    congr 1
    ring
  have poly (w : Fin 1 → Y) (y : X) :
      m.polynomial coord (fun _ => 0) (fun _ _ => 0) w y = w 0 := by
    simp [PolynomialMark.polynomial,Fin.sum_univ_one]
  constructor
  · funext x
    rw [(GaussianPrimary.position_rotation m.frequency (amp false) (amp true) z d x).1,
      value x false,value x true]
    simp only [c,s,registeredMovingPosition,registeredGroundCarrier,GaussianPrimary.phase,
      PolynomialMark.chirped,poly,Bool.false_eq_true,if_true,if_false,Pi.neg_apply,
      ContinuousLinearMap.zero_apply,smul_zero,add_zero,Real.sin_add,Real.cos_add]
    module
  · funext x
    rw [(GaussianPrimary.position_rotation m.frequency (amp false) (amp true) z d x).2,
      value x false,value x true]
    simp only [c,s,registeredMovingPosition,registeredGroundCarrier,GaussianPrimary.phase,
      PolynomialMark.chirped,poly,Bool.false_eq_true,if_true,if_false,
      ContinuousLinearMap.zero_apply,smul_zero,add_zero,Real.sin_add,Real.cos_add]
    module

#print axioms registered_moving_frozen

section RegisteredSlow

/-- The two scalar coefficients of exp(it) (1 - i t), including
the square of the physical wavelength. -/
def registeredSlowPulse (ξ : StrongDual ℝ X) (z : X) (δ : ℝ) (im : Bool) (x : X) : ℝ :=
  let t := ξ (x-z)/δ
  δ^2 * (if im then Real.sin t - t * Real.cos t else Real.cos t + t * Real.sin t)

set_option maxHeartbeats 2000000 in
theorem registered_slow_pulse (ξ : StrongDual ℝ X) (z : X) (δ : ℝ) (hd : δ ≠ 0)
    (im : Bool) :
    let p := registeredSlowPulse ξ z δ im
    ContDiff ℝ ∞ p ∧ p z = (if im then 0 else δ^2) ∧ fderiv ℝ p z = 0 ∧
      ∀ u : X, fderiv ℝ (fderiv ℝ p) z u u = if im then 0 else (ξ u)^2 := by
  intro p
  let t := fun x : X => ξ (x-z)/δ
  let f := fun a : ℝ => δ^2 * (if im then Real.sin a - a * Real.cos a else Real.cos a + a * Real.sin a)
  let g := fun a : ℝ => δ^2 * (a * (if im then Real.sin a else Real.cos a))
  let L := δ⁻¹ • ξ
  have dt (x : X) : HasFDerivAt t L x := by
    simpa [t,L,div_eq_inv_mul,Function.comp_def] using
      (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_mul δ⁻¹
  have tz : t z = 0 := by simp [t]
  have df (a : ℝ) : HasDerivAt f (g a) a := by
    cases im
    · have h := ((Real.hasDerivAt_cos a).add
        ((hasDerivAt_id' a).mul (Real.hasDerivAt_sin a))).const_mul (δ^2)
      convert h using 1
      simp [g] <;> ring
    · have h := ((Real.hasDerivAt_sin a).sub
        ((hasDerivAt_id' a).mul (Real.hasDerivAt_cos a))).const_mul (δ^2)
      convert h using 1
      simp [g] <;> ring
  have dg : HasDerivAt g (if im then 0 else δ^2) (t z) := by
    rw [tz]
    cases im
    · simpa [g] using ((hasDerivAt_id' (0:ℝ)).mul (Real.hasDerivAt_cos 0)).const_mul (δ^2)
    · simpa [g] using ((hasDerivAt_id' (0:ℝ)).mul (Real.hasDerivAt_sin 0)).const_mul (δ^2)
  have st : ContDiff ℝ ∞ t := (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have sp : ContDiff ℝ ∞ p := by
    change ContDiff ℝ ∞ (f ∘ t)
    have sf : ContDiff ℝ ∞ f := by cases im <;> simp [f] <;> fun_prop
    exact sf.comp st
  have read (x : X) : fderiv ℝ p x = g (t x) • L :=
    ((df (t x)).comp_hasFDerivAt x (dt x)).fderiv
  refine ⟨sp,by cases im <;> simp [p,registeredSlowPulse],by rw [read,tz]; simp [g],?_⟩
  intro u
  have same : fderiv ℝ p = fun x => g (t x) • L := funext read
  have h := (dg.comp_hasFDerivAt z (dt z)).smul_const L
  rw [same,show fderiv ℝ (fun x => g (t x) • L) z = _ from h.fderiv]
  cases im <;> simp [L,ContinuousLinearMap.smulRight_apply] <;> field_simp [hd] <;> ring

def registeredSlowRow (a b p q χ : X → ℝ) (A B C «D» : Y) (x : X) : Y :=
  a x • A + b x • B + χ x • (p x • C + q x • «D»)

set_option maxHeartbeats 2200000 in
theorem registered_slow_center (a b χ : X → ℝ) (A B C «D» : Y)
    (ξ : StrongDual ℝ X) (z : X) (δ : ℝ) (hd : δ ≠ 0)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (da : fderiv ℝ a z = 0)
    (db : fderiv ℝ b z = ξ) (one : χ =ᶠ[𝓝 z] (fun _ => 1))
    (u : X) (J K : Y) (na : inner ℝ J A = 0) (nb : inner ℝ J B = 0)
    (pay : inner ℝ K B + ξ u * inner ℝ J C = 0) :
    let W := registeredSlowRow a b (registeredSlowPulse ξ z δ false)
      (registeredSlowPulse ξ z δ true) χ A B C «D»
    fderiv ℝ W z u = ξ u • B ∧
      inner ℝ K (fderiv ℝ W z u) + inner ℝ J (fderiv ℝ (fderiv ℝ W) z u u) = 0 := by
  intro W
  let p := registeredSlowPulse ξ z δ false
  let q := registeredSlowPulse ξ z δ true
  obtain ⟨sp,_,dp,d2p⟩ := registered_slow_pulse ξ z δ hd false
  obtain ⟨sq,_,dq,d2q⟩ := registered_slow_pulse ξ z δ hd true
  let T := fun x => a x • A + b x • B + (p x • C + q x • «D»)
  have germ : W =ᶠ[𝓝 z] T := by
    filter_upwards [one] with x hx
    change χ x = 1 at hx
    simp only [W,registeredSlowRow,hx,one_smul,T,p,q]
  have first (x : X) : fderiv ℝ T x =
      (fderiv ℝ a x).smulRight A + (fderiv ℝ b x).smulRight B +
      ((fderiv ℝ p x).smulRight C + (fderiv ℝ q x).smulRight «D») :=
    ((((sa.differentiable (by simp) x).hasFDerivAt.smul_const A).add
      ((sb.differentiable (by simp) x).hasFDerivAt.smul_const B)).add
      (((sp.differentiable (by simp) x).hasFDerivAt.smul_const C).add
       ((sq.differentiable (by simp) x).hasFDerivAt.smul_const «D»))).fderiv
  have velocity : fderiv ℝ W z u = ξ u • B := by
    rw [germ.fderiv_eq,first]
    simp [da,db,p,q,dp,dq]
  refine ⟨velocity,?_⟩
  have reg : ContDiff ℝ ∞ T := ((sa.smul contDiff_const).add (sb.smul contDiff_const)).add
    ((sp.smul contDiff_const).add (sq.smul contDiff_const))
  have diff : DifferentiableAt ℝ (fderiv ℝ T) z :=
    (reg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have same : (fun x => fderiv ℝ T x u) = fun x =>
      fderiv ℝ a x u • A + fderiv ℝ b x u • B +
        (fderiv ℝ p x u • C + fderiv ℝ q x u • «D») := by
    funext x
    rw [first] <;> rfl
  have row (f : X → ℝ) (sf : ContDiff ℝ ∞ f) :
      HasFDerivAt (fun x => fderiv ℝ f x u) (fderiv ℝ (fun x => fderiv ℝ f x u) z) z :=
    (((sf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z).clm_apply
      (differentiableAt_const u)).hasFDerivAt
  have h := (((row a sa).smul_const A).add ((row b sb).smul_const B)).add
    (((row p sp).smul_const C).add ((row q sq).smul_const «D»))
  have pair : fderiv ℝ (fun x => fderiv ℝ T x u) z u = fderiv ℝ (fderiv ℝ T) z u u := by
    rw [fderiv_clm_apply diff (differentiableAt_const u)]
    simp
  have eval (f : X → ℝ) (sf : ContDiff ℝ ∞ f) :
      fderiv ℝ (fun x => fderiv ℝ f x u) z u = fderiv ℝ (fderiv ℝ f) z u u := by
    rw [fderiv_clm_apply ((sf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const u)]
    simp
  rw [velocity,(germ.fderiv (𝕜:=ℝ)).fderiv_eq,←pair,same,h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    inner_add_right,real_inner_smul_right,na,nb,eval p sp,eval q sq]
  rw [show fderiv ℝ (fderiv ℝ p) z u u = (ξ u)^2 from d2p u,
    show fderiv ℝ (fderiv ℝ q) z u u = 0 from d2q u,eq_neg_of_add_eq_zero_left pay]
  ring

/-- Recover the needed pairing directly from normal transport.  In the
rank-one case no division by a second covector is needed. -/
theorem registered_slow_lift (J : X →L[ℝ] Y) (K : X → Y) (A : Y)
    («D» : X →L[ℝ] Y) (ξ b : StrongDual ℝ X) (σ : ℝ) (nz : σ ≠ 0)
    (pair : ∀ u : X, σ⁻¹ * inner ℝ (K u) A = ξ u * b u)
    (move : ∀ u v : X, σ⁻¹ * inner ℝ (J v) («D» u) =
      -((1/2:ℝ)*(ξ u*b v+ξ v*b u))) :
    ∃ C : Y, ∀ u : X, inner ℝ (K u) A = ξ u * inner ℝ (J u) C := by
  classical
  by_cases z : ∀ u, ξ u = 0
  · refine ⟨0,fun u => ?_⟩
    apply mul_left_cancel₀ (inv_ne_zero nz)
    rw [pair,z,zero_mul,zero_mul,mul_zero]
  obtain ⟨w,hw⟩ := not_forall.mp z
  have finish (C : Y) (h : ∀ u, σ⁻¹ * inner ℝ (J u) C = b u) :
      ∀ u : X, inner ℝ (K u) A = ξ u * inner ℝ (J u) C := by
    intro u
    apply mul_left_cancel₀ (inv_ne_zero nz)
    rw [pair,mul_left_comm σ⁻¹,h]
  by_cases second : ∃ v, ξ v = 0 ∧ b v ≠ 0
  · obtain ⟨v,hv,nonzero⟩ := second
    refine ⟨(-2/ξ w) • «D» w + (2*b w/(ξ w*b v)) • «D» v,finish _ ?_⟩
    intro u
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,mul_add,
      mul_left_comm σ⁻¹,mul_left_comm σ⁻¹ (2*b w/(ξ w*b v)),move,move,hv]
    field_simp [hw,nonzero] <;> ring
  · refine ⟨(-1/ξ w) • «D» w,finish _ ?_⟩
    intro u
    have dep : ξ w*b u-ξ u*b w = 0 := by
      by_contra bad
      apply second
      refine ⟨ξ w • u - ξ u • w,?_,?_⟩
      · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
      · simpa only [map_sub,map_smul,smul_eq_mul] using bad
    rw [real_inner_smul_right,mul_left_comm σ⁻¹,move,←sub_eq_zero.mp dep]
    field_simp [hw] <;> ring

/-- The same cut is used once on the original scale and once on the
smaller offset ball. The latter keeps the additional profile compact. -/
def registeredSlowMask (χ : X → ℝ) (ρ : ℝ) (z : X) (d : {a : ℝ // 0<a}) (x : X) : ℝ :=
  let y := GaussianPrimary.offset z d x
  χ (ρ • y) * χ ((4:ℝ) • y)

theorem registered_slow_plateau (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (ρ : ℝ) (z : X) (d : {a : ℝ // 0<a}) :
    registeredSlowMask χ ρ z d =ᶠ[𝓝 z] (fun _ => 1) := by
  let y := GaussianPrimary.offset z d
  have sy : Continuous y := (continuous_id.sub continuous_const).const_smul _
  have yz : y z = 0 := by simp [y,GaussianPrimary.offset]
  have sm : ∀ᶠ x in 𝓝 z, ‖ρ • y x‖ < 1 :=
    (sy.const_smul ρ).norm.continuousAt.eventually
      (gt_mem_nhds (by simp [yz] : ‖ρ • y z‖ < 1))
  have sm' : ∀ᶠ x in 𝓝 z, ‖(4:ℝ) • y x‖ < 1 :=
    (sy.const_smul (4:ℝ)).norm.continuousAt.eventually
      (gt_mem_nhds (by simp [yz] : ‖(4:ℝ) • y z‖ < 1))
  filter_upwards [sm,sm'] with x hx hx'
  change χ (ρ • y x) * χ ((4:ℝ) • y x) = 1
  rw [unit _ hx,unit _ hx',one_mul]

set_option maxHeartbeats 5500000 in
/-- Both center velocities and the whole two-direction diagonal are
unchanged. The center values themselves now include a slow d⁴ shift. -/
theorem OriginalSpatialSiteRoom.registered_slow_pair
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {L H₀ : Type*} [Fintype L] {site : MixedPhysicalSite Key L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active)
    (ρ : ℝ) (d : {s:ℝ // 0<s}) :
    let field := R.packet.original j
    let p := (z,field.offset z + R.packet.samplingRadius • (R.packet.key j θ).val)
    let ξ := field.frequency p
    let N := fun (k : Fin 2) (y : X) => field.angular.realGround k (y,p.2)
    let G := site.reference ∘ ((site.chart i).symm : X → M)
    let menu := R.packet.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
      R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
    let m := menu.mark θ ((d:ℝ),z)
    let δ := (d:ℝ)^2
    let a := registeredGroundCarrier m R.ground.cut ρ d z false
    let b := registeredGroundCarrier m R.ground.cut ρ d z true
    let P := registeredSlowPulse m.frequency z δ false
    let Q := registeredSlowPulse m.frequency z δ true
    let mask := registeredSlowMask R.ground.cut ρ z d
    ∃ C «D» : Y,
    let V := registeredSlowRow a b P Q mask (m.realCoeff 0) (-(m.imagCoeff 0)) C (-«D»)
    let W := registeredSlowRow a b P Q mask (m.imagCoeff 0) (m.realCoeff 0) «D» C
    m.frequency = ξ ∧ V z = δ • N 0 z + δ^2 • C ∧ W z = δ • N 1 z + δ^2 • «D» ∧
    ∀ u : X, fderiv ℝ V z u = -(ξ u) • N 1 z ∧ fderiv ℝ W z u = ξ u • N 0 z ∧
    inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) +
      inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ V) z u u) = 0 ∧
    inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ W z u) +
      inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ W) z u u) = 0 ∧
    ∀ v : X, (1/2:ℝ) * (inner ℝ (fderiv ℝ V z u) (fderiv ℝ V z v) +
      inner ℝ (fderiv ℝ W z u) (fderiv ℝ W z v)) =
        (1/2:ℝ) * (‖m.realCoeff 0‖^2 + ‖m.imagCoeff 0‖^2) * ξ u * ξ v := by
  intro field p ξ N G menu m δ a b P Q mask
  have live : p ∈ field.angular.guard := R.packet.phasePoint_mem j θ z (R.subset hz)
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ G z :=
    ((site.smooth ((site.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (R.normal.inside (R.packet.inDomain (R.subset hz))))).contDiffAt
  have dr : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (regular.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have plateau : R.ground.gate z = 1 := (R.ground.plateau z (subset_closure hz)).eq_of_nhds
  have freq : m.frequency = ξ := by
    change R.ground.gate z • ξ = ξ
    rw [plateau,one_smul]
  have real : m.realCoeff 0 = N 0 z := by
    change R.ground.gate z • N 0 z = N 0 z
    rw [plateau,one_smul]
  have imag : m.imagCoeff 0 = N 1 z := by
    change R.ground.gate z • N 1 z = N 1 z
    rw [plateau,one_smul]
  let J := fderiv ℝ G z
  let K := fun u : X => fderiv ℝ (fderiv ℝ G) z u u
  have lift (k : Fin 2) : ∃ C : Y, ∀ u, inner ℝ (K u) (N k z) = ξ u * inner ℝ (J u) C := by
    refine registered_slow_lift J K (N k z) (fderiv ℝ (N k) z) ξ (field.angular.right p k)
      site.σ (mul_ne_zero site.scale.property.ne' site.slope_ne) ?_ ?_
    · intro u
      refine (field.angular.realGround_hessian_pairing k live u u).trans ?_
      change (1/2:ℝ)*(ξ u * field.angular.right p k u + ξ u * field.angular.right p k u) = _
      ring
    · exact fun u v => field.angular.realGround_first_transport k live dr u v
  obtain ⟨C,Cr⟩ := lift 1
  obtain ⟨F,Fi⟩ := lift 0
  let «D» := -F
  have hd : δ ≠ 0 := pow_ne_zero 2 d.property.ne'
  have one : mask =ᶠ[𝓝 z] (fun _ => 1) :=
    registered_slow_plateau R.ground.cut R.ground.unitCut ρ z d
  obtain ⟨sa,sb,az,bz,da,db⟩ := registered_ground_carrier m R.ground.cut
    R.ground.smoothCut R.ground.unitCut ρ d z
  have normal (k : Fin 2) (u : X) : inner ℝ (J u) (N k z) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨u,rfl⟩
  refine ⟨C,«D»,?_⟩
  intro V W
  have first (u : X) := registered_slow_center a b mask (m.realCoeff 0) (-(m.imagCoeff 0)) C (-«D»)
    m.frequency z δ hd sa sb da db one u (J u) (K u)
    (by rw [real]; exact normal 0 u) (by rw [imag,inner_neg_right,normal,neg_zero])
    (by rw [imag,inner_neg_right,Cr,freq,neg_add_cancel])
  have second (u : X) := registered_slow_center a b mask (m.imagCoeff 0) (m.realCoeff 0) «D» C
    m.frequency z δ hd sa sb da db one u (J u) (K u)
    (by rw [imag]; exact normal 1 u) (by rw [real]; exact normal 0 u)
    (by rw [real,Fi,freq,show «D» = -F from rfl,inner_neg_right,mul_neg,add_neg_cancel])
  have vr (u : X) : fderiv ℝ V z u = -(ξ u) • N 1 z := by
    rw [(first u).1,freq,imag,neg_smul,smul_neg]
  have vi (u : X) : fderiv ℝ W z u = ξ u • N 0 z := by
    rw [(second u).1,freq,real]
  have Pz : P z = δ^2 := (registered_slow_pulse m.frequency z δ hd false).2.1
  have Qz : Q z = 0 := (registered_slow_pulse m.frequency z δ hd true).2.1
  change a z = δ at az
  change b z = 0 at bz
  refine ⟨freq,?_,?_,?_⟩
  · simp only [V,registeredSlowRow,az,bz,Pz,Qz,one.eq_of_nhds,real,zero_smul,add_zero,one_smul]
  · simp only [W,registeredSlowRow,az,bz,Pz,Qz,one.eq_of_nhds,imag,zero_smul,add_zero,one_smul]
  intro u
  refine ⟨vr u,vi u,(first u).2,(second u).2,?_⟩
  intro v
  rw [vr u,vr v,vi u,vi v,real,imag]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

#print axioms OriginalSpatialSiteRoom.registered_slow_pair

set_option maxHeartbeats 1800000 in
/-- Inverse rotation of the new summand has only constant and linear
terms in offset coordinates. In particular no reciprocal width survives. -/
theorem registered_slow_profile (ξ : StrongDual ℝ X) (z : X) (d : {a : ℝ // 0<a})
    (C «D» : Y) (χ : X → ℝ) (ρ : ℝ) (y : X) :
    let δ := (d:ℝ)^2
    let P := registeredSlowPulse ξ z δ false
    let Q := registeredSlowPulse ξ z δ true
    let x := z + (d:ℝ) • y
    let t := ξ y / (d:ℝ)
    let V := registeredSlowMask χ ρ z d x • (P x • C + Q x • (-«D»))
    let W := registeredSlowMask χ ρ z d x • (P x • «D» + Q x • C)
    δ⁻¹ • (Real.cos t • V + Real.sin t • W) =
      (χ (ρ • y) * χ ((4:ℝ) • y)) • (δ • C + ((d:ℝ)*ξ y) • «D») ∧
    δ⁻¹ • (Real.cos t • W - Real.sin t • V) =
      (χ (ρ • y) * χ ((4:ℝ) • y)) • (δ • «D» + ((d:ℝ)*ξ y) • (-C)) := by
  intro δ P Q x t V W
  have dn : δ ≠ 0 := pow_ne_zero 2 d.property.ne'
  have off : GaussianPrimary.offset z d x = y := GaussianPrimary.offset_centered d.property.ne' z y
  have cut : registeredSlowMask χ ρ z d x = χ (ρ • y) * χ ((4:ℝ) • y) := by
    unfold registeredSlowMask
    rw [off]
  have base : δ*t = (d:ℝ)*ξ y := by
    dsimp only [δ,t]
    field_simp [d.property.ne'] <;> ring
  have ph : ξ (x-z)/δ = t := by
    rw [show x-z = (d:ℝ) • y from add_sub_cancel_left _ _,map_smul,smul_eq_mul,←base]
    exact mul_div_cancel_left₀ _ dn
  have p : P x = δ^2 * (Real.cos t + t*Real.sin t) := by
    simp only [P,registeredSlowPulse,ph,Bool.false_eq_true,if_false]
  have q : Q x = δ^2 * (Real.sin t - t*Real.cos t) := by
    simp only [Q,registeredSlowPulse,ph,if_true]
  have r : δ⁻¹*(Real.cos t*P x+Real.sin t*Q x) = δ := by
    rw [p,q]
    calc
      _ = δ⁻¹ * δ^2 * (Real.sin t^2 + Real.cos t^2) := by ring
      _ = δ := by rw [Real.sin_sq_add_cos_sq,mul_one,sq,←mul_assoc,inv_mul_cancel₀ dn,one_mul]
  have s : δ⁻¹*(Real.sin t*P x-Real.cos t*Q x) = (d:ℝ)*ξ y := by
    rw [p,q,←base]
    calc
      _ = δ⁻¹ * δ^2 * t * (Real.sin t^2 + Real.cos t^2) := by ring
      _ = δ*t := by rw [Real.sin_sq_add_cos_sq,mul_one,sq,←mul_assoc δ⁻¹,inv_mul_cancel₀ dn,one_mul]
  constructor
  · calc
      _ = (χ (ρ • y) * χ ((4:ℝ) • y)) • ((δ⁻¹*(Real.cos t*P x+Real.sin t*Q x)) • C +
          (δ⁻¹*(Real.sin t*P x-Real.cos t*Q x)) • «D») := by
        simp only [V,W,cut]
        module
      _ = _ := by rw [r,s]
  · calc
      _ = (χ (ρ • y) * χ ((4:ℝ) • y)) • ((δ⁻¹*(Real.cos t*P x+Real.sin t*Q x)) • «D» +
          (δ⁻¹*(Real.sin t*P x-Real.cos t*Q x)) • (-C)) := by
        simp only [V,W,cut]
        module
      _ = _ := by rw [r,s]

private theorem registered_slow_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (smooth : ContDiff ℝ ∞ f) (K : Set X) (compact : IsCompact K)
    (support : tsupport f ⊆ K) (N : ℕ) :
    ∃ C : ℝ, ForcingJet N ⟨1,one_pos⟩ univ univ f C := by
  have each (j : ℕ) : ∃ C > (0:ℝ), ∀ y : X, ‖iteratedFDeriv ℝ j f y‖ ≤ C := by
    obtain ⟨C,hC,b⟩ := (compact.image
      (smooth.continuous_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp))).isBounded.exists_pos_norm_le
    refine ⟨C,hC,?_⟩
    intro y
    by_cases hy : y ∈ K
    · exact b _ ⟨y,hy,rfl⟩
    have gone : f =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (support h))
    rw [(gone.iteratedFDeriv ℝ j).eq_of_nhds]
    have zero : ForcingJet j ⟨1,one_pos⟩ univ univ (0 : X → V) 0 := ForcingJet.zero
    have hz := (zero.budget.2.2 j le_rfl y (mem_univ _)).trans hC.le
    change (1:ℝ)^j * _ ≤ _ at hz
    simpa only [one_pow,one_mul] using hz
  choose c hc price using each
  refine ⟨∑ j ∈ Finset.range (N+1), c j,smooth.contDiffOn,
    (smooth.of_le (by simp)).contDiffOn,Finset.sum_nonneg (fun j _ => (hc j).le),?_⟩
  intro j hj y _
  change (1:ℝ)^j * _ ≤ _
  rw [one_pow,one_mul]
  exact (price j y).trans (Finset.single_le_sum (fun i _ => (hc i).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- A uniform table at every fixed profile order. Only the original
cutoff is used to choose the two constants, before d, ξ, C or «D». -/
theorem registered_slow_profile_price (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2) (N : ℕ) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
    ∀ (ρ : ℝ), |ρ| ≤ 1 → ∀ (ξ : StrongDual ℝ X) (d : {a : ℝ // 0<a}) (C «D» : Y),
      ForcingJet N ⟨1,one_pos⟩ univ univ
        (fun y => (χ (ρ • y)*χ ((4:ℝ) • y)) • ((d:ℝ)^2 • C + ((d:ℝ)*ξ y) • «D»))
        ((d:ℝ)^2*((2:ℝ)^N*U*‖C‖)+(d:ℝ)*((2:ℝ)^N*(‖ξ‖*V)*‖«D»‖)) := by
  let ψ := fun y : X => χ ((4:ℝ) • y)
  have smoothψ : ContDiff ℝ ∞ ψ := smooth.comp (contDiff_id.const_smul (4:ℝ))
  have suppψ : tsupport ψ ⊆ Metric.closedBall (0:X) (1/2) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have mem : (4:ℝ) • y ∈ tsupport χ :=
      subset_closure (show (4:ℝ) • y ∈ Function.support χ from hy)
    have size : ‖(4:ℝ) • y‖ ≤ 2 := by simpa [Metric.mem_closedBall] using supp mem
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4)] at size
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  let f := fun y : X => ψ y • y
  have sf : ContDiff ℝ ∞ f := smoothψ.smul contDiff_id
  have sub : tsupport f ⊆ tsupport ψ := by
    intro y hy
    by_contra off
    refine (show y ∉ tsupport f from notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with x hx
    change ψ x = 0 at hx
    change ψ x • x = 0
    rw [hx,zero_smul]
  obtain ⟨U,hU⟩ := registered_slow_fixed ψ smoothψ _ (isCompact_closedBall _ _) suppψ N
  obtain ⟨V,hV⟩ := registered_slow_fixed f sf _ (isCompact_closedBall _ _) (sub.trans suppψ) N
  refine ⟨U,V,hU.budget.2.1,hV.budget.2.1,?_⟩
  intro ρ hr ξ d C «D»
  have cut (y : X) : χ (ρ • y) * χ ((4:ℝ) • y) = ψ y := by
    change χ (ρ • y) * ψ y = ψ y
    by_cases hy : y ∈ tsupport ψ
    · have size : ‖y‖ ≤ 1/2 := by simpa [Metric.mem_closedBall] using suppψ hy
      have lt : ‖ρ • y‖ < 1 := by
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt (size.trans_lt (by norm_num))
      rw [unit _ lt,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  have a := ForcingJet.product isOpen_univ Subset.rfl hU (ForcingJet.const C)
  have b := ForcingJet.product isOpen_univ Subset.rfl
    (ForcingJet.linear isOpen_univ Subset.rfl ξ hV) (ForcingJet.const «D»)
  have bill := ForcingJet.add isOpen_univ Subset.rfl
    (ForcingJet.scale isOpen_univ Subset.rfl ((d:ℝ)^2) a)
    (ForcingJet.scale isOpen_univ Subset.rfl (d:ℝ) b)
  rw [abs_of_nonneg (sq_nonneg (d:ℝ)),abs_of_pos d.property] at bill
  refine ForcingJet.congr isOpen_univ Subset.rfl bill ?_
  intro y _
  simp only [cut,Pi.add_apply,Pi.smul_apply,Function.comp_apply,f,map_smul,smul_eq_mul]
  module

#print axioms registered_slow_profile
#print axioms registered_slow_profile_price

/-- The immersion receipt gives one inverse at the center before either
right column is read. A prescribed inverse can also be used below. -/
theorem registered_slow_inverse (J : X →L[ℝ] Y) (inj : Function.Injective J) :
    ∃ L : Y →L[ℝ] X, ∀ u, L (J u) = u := by
  obtain ⟨L,left⟩ := J.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨L.toContinuousLinearMap,fun u => DFunLike.congr_fun left u⟩

/-- A quantitative choice of lift for the same center equation. This
choice uses no division by ξ or by a component of the right column. -/
theorem registered_slow_priced_lift (J : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (left : ∀ u, L (J u) = u) (σ : ℝ) (nz : σ ≠ 0)
    (b : StrongDual ℝ X) :
    let C := (InnerProductSpace.toDual ℝ Y).symm (σ • b.comp L)
    ‖C‖ ≤ |σ| * (‖b‖ * ‖L‖) ∧
      (∀ u, inner ℝ (J u) C = σ * b u) ∧
      ∀ (K : X → Y) (A : Y) (ξ : StrongDual ℝ X),
        (∀ u : X, σ⁻¹ * inner ℝ (K u) A = ξ u * b u) →
          ∀ u : X, inner ℝ (K u) A = ξ u * inner ℝ (J u) C := by
  intro C
  have read (u : X) : inner ℝ (J u) C = σ * b u := by
    rw [real_inner_comm]
    calc
      _ = (σ • b.comp L) (J u) := InnerProductSpace.toDual_symm_apply
      _ = _ := by rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,left,smul_eq_mul]
  refine ⟨?_,read,?_⟩
  · change ‖(InnerProductSpace.toDual ℝ Y).symm (σ • b.comp L)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (b.opNorm_comp_le L) (abs_nonneg σ)
  intro K A ξ pair u
  apply mul_left_cancel₀ (inv_ne_zero nz)
  rw [pair,read,mul_left_comm σ⁻¹,←mul_assoc σ⁻¹,inv_mul_cancel₀ nz,one_mul]

#print axioms registered_slow_priced_lift

end RegisteredSlow
end MovingGround

end ReconstructedGroundEnergy

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
