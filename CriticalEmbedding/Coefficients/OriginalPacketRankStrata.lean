import CriticalEmbedding.Coefficients.OriginalInstalledFrameRows
import CriticalEmbedding.Coefficients.SlowCompressionPersistence
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import CriticalEmbedding.Coefficients.MovedAngularVariation

/-! # Rank loss of the complete material packet

The paid equations are surjective at each actual mark. After quotienting by
the image of the complete packet, the weak readings therefore account for
its entire cokernel. On the original stress kernel the same finite parameter
that deforms the four physical Fourier columns realizes every linear map to
this cokernel, including at marks where the complete packet loses rank.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Function Set Module Bundle Manifold Matrix Filter GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

/-- Assemble the original paid operator and all weak tests into the
chosen full ordering. This is a linear map on original stresses. -/
def completePacketOperator {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) : V →ₗ[ℝ] (Fin q → ℝ) :=
  LinearMap.pi fun j => match names j with
    | .inl i => (LinearMap.proj i.castSucc).comp Γ
    | .inr (.inl _) => (LinearMap.proj (Fin.last m)).comp Γ
    | .inr (.inr i) => (innerSL ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i))).toLinearMap.comp R

theorem completePacketOperator_ker {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) :
    (completePacketOperator names b Γ R).ker = Γ.ker ⊓ R.ker := by
  classical
  ext v
  change completePacketOperator names b Γ R v=0 ↔ Γ v=0 ∧ R v=0
  constructor
  · intro h
    constructor
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [completePacketOperator] using congrFun h (names.symm (.inr (.inl ())))
      · simpa [completePacketOperator] using congrFun h (names.symm (.inl j))
    · apply b.symm.injective
      rw [map_zero]
      ext i
      rw [← EuclideanSpace.basisFun_inner _ _ (b.symm (R v)) i]
      have hz : inner ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i)) (R v)=0 := by
        simpa [completePacketOperator] using congrFun h (names.symm (.inr (.inr i)))
      calc
        _ = inner ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i)) (b (b.symm (R v))) :=
          (b.inner_map_map _ _).symm
        _ = 0 := by rw [b.apply_symm_apply,hz]
  · rintro ⟨hΓ,hR⟩
    funext i
    obtain ⟨j,rfl⟩ := names.symm.surjective i
    rcases j with j | (j | j) <;> simp [completePacketOperator,hΓ,hR]

section Rows

variable {q m r : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Solve all paid coordinates first and solve the remaining equations
using the original held kernel. No new perturbation of the paid rows
is introduced at this second step. -/
theorem completePacketOperator_onto
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    Surjective (completePacketOperator names b G R) := by
  intro y
  let paid : Fin (m+1) → ℝ := Fin.lastCases (y (names.symm (.inr (.inl ())))) (fun i => y (names.symm (.inl i)))
  let w : CriticalEmbedding.E r := WithLp.toLp 2 (fun j => y (names.symm (.inr (.inr j))))
  obtain ⟨v,hv⟩ := hG paid
  obtain ⟨k,hk⟩ := hR (b w-R v)
  have paidEq : G (v+k.val)=paid := by rw [map_add,k.property,add_zero,hv]
  have weakEq : R (v+k.val)=b w := by
    change R k.val = b w-R v at hk
    rw [map_add,hk]
    abel
  refine ⟨v+k.val,?_⟩
  funext i
  obtain ⟨a,rfl⟩ := names.symm.surjective i
  rcases a with a | (⟨⟩ | a)
  · simpa [completePacketOperator,paidEq,paid]
  · simpa [completePacketOperator,paidEq,paid]
  · change _ = y (names.symm (.inr (.inr a)))
    simp only [completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,innerSL_apply_apply,weakEq,b.inner_map_map,EuclideanSpace.basisFun_inner]
    <;> rfl

end Rows

section Strata

variable {q h r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "HeldRows" => Fin (h+1) → ℝ
local notation "FullRows" => Fin q → ℝ

variable (names : Fin q ≃ Fin h ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)

/-- Linear coordinates of all paid and all weak readings, in the ordering
of the actual frame. The pulse has its own paid coordinate. -/
def completePacketCoordinates : (HeldRows × W) ≃ₗ[ℝ] FullRows := by
  let p := LinearMap.fst ℝ HeldRows W
  let s := LinearMap.snd ℝ HeldRows W
  let F := completePacketOperator names b p s
  refine LinearEquiv.ofBijective F ⟨LinearMap.ker_eq_bot.mp ?_,?_⟩
  · rw [show F.ker=p.ker ⊓ s.ker from completePacketOperator_ker names b p s]
    refine le_antisymm ?_ bot_le
    rintro ⟨y,w⟩ ⟨hy,hw⟩
    change y=0 at hy
    change w=0 at hw
    exact show (y,w)=(0,0) from Prod.ext hy hw
  · apply completePacketOperator_onto names b p s
    · exact fun y => ⟨(y,0),rfl⟩
    · exact fun w => ⟨⟨(0,w),rfl⟩,rfl⟩

variable (G : V →ₗ[ℝ] (Fin (h+1) → ℝ)) (R : V →ₗ[ℝ] W)

theorem completePacketCoordinates_read (v : V) :
    completePacketCoordinates names b (G v,R v) = completePacketOperator names b G R v := by
  funext i
  obtain ⟨j,rfl⟩ := names.symm.surjective i
  rcases j with j | (⟨⟩ | j) <;>
    simp only [completePacketCoordinates,LinearEquiv.ofBijective_apply,completePacketOperator,
      LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply]

local notation "Full" => completePacketOperator names b G R
local notation "K" => G.ker
local notation "B" => R.domRestrict K

/-- Inclusion into the paid kernel of the stresses killed by the entire
packet, including its weak rows. -/
def packetKernelInHeld : (Full).ker →ₗ[ℝ] K :=
  Submodule.inclusion (show (Full).ker≤K by rw [completePacketOperator_ker]; exact inf_le_left)

/-- A weak output, reduced modulo the actual full image. -/
def weakPacketClass : W →ₗ[ℝ] (FullRows ⧸ (Full).range) :=
  (Full).range.mkQ.comp ((completePacketCoordinates names b).toLinearMap.comp (LinearMap.inr ℝ HeldRows W))

theorem weakPacketClass_surjective (paid : Surjective G) : Surjective (weakPacketClass names b G R) := by
  intro t
  obtain ⟨y,rfl⟩ := (Full).range.mkQ_surjective t
  let coords := completePacketCoordinates names b
  let u := coords.symm y
  obtain ⟨v,hv⟩ := paid u.1
  refine ⟨u.2-R v,?_⟩
  have pair : ((0,u.2-R v) : HeldRows × W) = u-(G v,R v) := by
    apply Prod.ext
    · exact (sub_eq_zero.mpr hv.symm).symm
    · rfl
  have member : (Full).range.mkQ (Full v)=0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨v,rfl⟩
  change (Full).range.mkQ (coords (0,u.2-R v))=(Full).range.mkQ y
  rw [pair,map_sub,show coords u=y from coords.apply_symm_apply y,
    completePacketCoordinates_read names b G R,map_sub,member,sub_zero]

theorem weakPacketClass_kernel : (weakPacketClass names b G R).ker=(B).range := by
  ext w
  change (Full).range.mkQ (completePacketCoordinates names b (0,w))=0 ↔ w∈(B).range
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨v,hv⟩
    rw [← completePacketCoordinates_read names b G R] at hv
    have pair := (completePacketCoordinates names b).injective hv
    exact ⟨⟨v,congrArg Prod.fst pair⟩,congrArg Prod.snd pair⟩
  · rintro ⟨v,hv⟩
    refine ⟨v.val,?_⟩
    rw [← completePacketCoordinates_read names b G R]
    exact congrArg (completePacketCoordinates names b) (Prod.ext v.property hv)

/-- The weak cokernel is the full physical cokernel at every rank. -/
def completePacketCokernel (paid : Surjective G) : (W ⧸ (B).range) ≃ₗ[ℝ] (FullRows ⧸ (Full).range) :=
  (Submodule.quotEquivOfEq _ _ (weakPacketClass_kernel names b G R).symm).trans
    ((weakPacketClass names b G R).quotKerEquivOfSurjective (weakPacketClass_surjective names b G R paid))

/-- The full kernel is also the kernel of the weak operator on the
original paid kernel. Both directions retain the original tensor. -/
def completePacketRestrictedKernel : (Full).ker ≃ₗ[ℝ] (B).ker where
  toFun v := ⟨packetKernelInHeld names b G R v,by
    exact ((completePacketOperator_ker names b G R).le v.property).2⟩
  invFun v := ⟨v.val.val,by
    exact (completePacketOperator_ker names b G R).symm.le ⟨v.val.property,v.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Lift prescribed normal data on the full kernel to actual weak values
on the paid kernel. No complement has to vary as the matrix rank changes. -/
theorem completePacket_lift_normal (paid : Surjective G) (T : (Full).ker →ₗ[ℝ] (FullRows ⧸ (Full).range)) :
    ∃ A : K →ₗ[ℝ] W, ∀ v : (Full).ker,
      weakPacketClass names b G R (A (packetKernelInHeld names b G R v))=T v := by
  let embedPaid := packetKernelInHeld names b G R
  have hinj : Injective embedPaid := by
    intro u v eq
    apply Subtype.ext
    exact congrArg (fun w : K => (w : V)) eq
  obtain ⟨retPaid,hret⟩ := embedPaid.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let P := weakPacketClass names b G R
  obtain ⟨J,hJ⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (weakPacketClass_surjective names b G R paid))
  refine ⟨J.comp (T.comp retPaid),?_⟩
  intro v
  have retract : retPaid (embedPaid v)=v := LinearMap.congr_fun hret v
  change P (J (T (retPaid (embedPaid v))))=T v
  rw [retract]
  exact LinearMap.congr_fun hJ (T v)

/-- The dimension of the normal space to the complete matrix rank
stratum, computed from the weak defect and the actual paid nullity. -/
theorem completePacket_stratum_dimensions [FiniteDimensional ℝ V] (paid : Surjective G)
    {n : ℕ} (hgap : Module.finrank ℝ K = n+r) :
    let c := Module.finrank ℝ (W ⧸ (B).range)
    Module.finrank ℝ (FullRows ⧸ (Full).range)=c ∧ Module.finrank ℝ (Full).range+c=q ∧
      Module.finrank ℝ (Full).ker=n+c ∧
      Module.finrank ℝ ((Full).ker →ₗ[ℝ] (FullRows ⧸ (Full).range))=(n+c)*c := by
  intro c
  have co : Module.finrank ℝ (FullRows ⧸ (Full).range)=c := (completePacketCokernel names b G R paid).finrank_eq.symm
  have kernel := (completePacketRestrictedKernel names b G R).finrank_eq
  have total := (Full).range.finrank_quotient_add_finrank
  rw [co,Module.finrank_fin_fun] at total
  have weak := (B).range.finrank_quotient_add_finrank
  have bdim : Module.finrank ℝ W=r := by
    rw [← b.toLinearEquiv.finrank_eq]
    simp
  change c + Module.finrank ℝ (B).range = Module.finrank ℝ W at weak
  rw [bdim] at weak
  have residual := (B).finrank_range_add_finrank_ker
  rw [hgap] at residual
  have nullity : Module.finrank ℝ (Full).ker=n+c := by omega
  exact ⟨co,by omega,nullity,by rw [Module.finrank_linearMap,nullity,co]⟩

end Strata

section Material

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Nrm" => normalSpace (I := IM) f
local notation "Par" => NormalCoefficientParameters n
local notation "Rest" => Fin ((2*n-1)-n)

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalPacketRankStrataCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} (mark : PaidMark n M lo hi)
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n)) {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (e : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f mark.1)

local notation "Γ" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
local notation "rough" H:max => originalFourierResidual (I := IM) «D» raw z sf ds (Prod.fst mark) H (Prod.fst (Prod.snd mark))
local notation "residual" a:max => originalFourierResidual (I := IM) «D» raw z sf ds (Prod.fst mark)
  (fun i => seed.parameterNormal (Prod.fst mark) (a i)) (Prod.fst (Prod.snd mark))
local notation "full" a:max => completePacketOperator names e Γ (residual a)
local notation "vel" i:max => accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (z.oldRows i) (Prod.fst (Prod.snd mark))))
local notation "exactPaid" => NativeExactHeldAt «D» raw z m ρ θ d ds b metric δ C code ε mark
local notation "optFloor" k:max => OriginalOptionalFloor «D» raw z sf ds m ρ θ d metric lo hi δ C code ε k

/-- Differentiate the nonlinear finite parameter in the very same held
fiber. The optional row, old angle, and pulse mark stay fixed. -/
theorem originalPacket_residual_hasDerivAt (a v : Par) (w : Old mark.1) :
    HasDerivAt (fun t : ℝ => (residual (a+t•v)) w)
      ((rough (seed.normalVelocity a mark.1 v)) w) 0 := by
  simp only [originalFourierResidual_apply,terminalFourierVector]
  exact HasDerivAt.fun_sum fun i _ =>
    HasDerivAt.fun_const_smul
      (installedOptionalMask «D» sf ds i mark.1 *
        originalSquare (I := IM) mark.1 (terminalCovector (I := IM) «D» raw z mark.1 i) w)
      (seed.normalVelocity_hasDerivAt a v i mark.1
        (accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (z.oldRows i) mark.2.1))))

/-- The physical coefficient parameter supplies the full first derivative
of the weak operator on the paid kernel, together with independently
specified angular-column velocities. -/
theorem originalPacket_held_velocities (a : Par) (κ : ℝ) (hκ : 0<κ) (floor : optFloor κ)
    (rank : ∀ i,3≤finrank ℝ (seed.deformed a i mark.1).toLinearMap.range)
    (T : (Γ).ker →ₗ[ℝ] Nrm mark.1) (speed : OldLine n → Nrm mark.1) :
    ∃ v : Par,
      (∀ w : (Γ).ker, HasDerivAt (fun t : ℝ => (residual (a+t•v)) w.val) (T w) 0) ∧
      ∀ i, HasDerivAt (fun t : ℝ => seed.parameterNormal mark.1 ((a+t•v) i) (vel i)) (speed i) 0 := by
  let B := fun i => seed.parameterNormal mark.1 (a i)
  have rank' (i) : 3≤finrank ℝ (B i).range := seed.moved_normal_rank a mark.1 i (rank i)
  obtain ⟨H,hrad,reads,readsVel⟩ := native_original_fourier_tangents «D» raw z sf ds m ρ θ d δ C code ε mark
    metric κ hκ floor B rank' T speed
  obtain ⟨v,hv⟩ := seed.normalVelocity_lifts a mark.1 H hrad
  refine ⟨v,?_,?_⟩
  · intro w
    have deriv := originalPacket_residual_hasDerivAt «D» raw z seed sf ds mark a v w.val
    have value : (rough H) w.val = T w := LinearMap.congr_fun reads w
    rwa [hv,value] at deriv
  · intro i
    have deriv := seed.normalVelocity_hasDerivAt a v i mark.1 (vel i)
    rwa [hv,readsVel i] at deriv

/-- At arbitrary rank, all infinitesimal normal maps from the kernel
of the complete stress reading to its physical cokernel occur in the
original finite parameter family. A single parameter velocity realizes
the map on every tensor and the requested angular velocities at once. -/
theorem originalPacket_rank_normal_velocities (a : Par) (κ : ℝ) (hκ : 0<κ) (floor : optFloor κ)
    (rank : ∀ i,3≤finrank ℝ (seed.deformed a i mark.1).toLinearMap.range) (paid : exactPaid)
    (T : (full a).ker →ₗ[ℝ] ((Fin q → ℝ) ⧸ (full a).range)) (speed : OldLine n → Nrm mark.1) :
    ∃ (v : Par) (L : (full a).ker →ₗ[ℝ] (Fin q → ℝ)),
      (∀ w : (full a).ker, HasDerivAt (fun t : ℝ => (full (a+t•v)) w.val) (L w) 0) ∧
      (full a).range.mkQ.comp L=T ∧
      ∀ i, HasDerivAt (fun t : ℝ => seed.parameterNormal mark.1 ((a+t•v) i) (vel i)) (speed i) 0 := by
  have actual : ExactHeldMap n Γ := paid.1
  let coords := completePacketCoordinates names e
  let inclusion := packetKernelInHeld names e Γ (residual a)
  obtain ⟨A,projects⟩ := completePacket_lift_normal names e Γ (residual a) actual.1 T
  obtain ⟨v,dy,speeds⟩ := originalPacket_held_velocities «D» raw z seed m ρ sf θ d ds ε δ C code mark metric
    a κ hκ floor rank A speed
  let weak : Nrm mark.1 →ₗ[ℝ] (Fin q → ℝ) :=
    coords.toLinearMap.comp (LinearMap.inr ℝ (Fin («D».beforePulse+1) → ℝ) (Nrm mark.1))
  let L := weak.comp (A.comp inclusion)
  refine ⟨v,L,?_,LinearMap.ext (fun w => projects w),speeds⟩
  intro w
  have observed := weak.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (dy (inclusion w))
  have eq (t : ℝ) : (full (a+t•v)) w.val=weak ((residual (a+t•v)) w.val) := by
    rw [← completePacketCoordinates_read names e Γ (residual (a+t•v))]
    change coords (Γ w.val,(residual (a+t•v)) w.val)=coords (0,(residual (a+t•v)) w.val)
    rw [show Γ w.val=0 from (inclusion w).property]
  exact observed.congr_of_eventuallyEq (Filter.Eventually.of_forall eq)

/-- Nullity and the determinantal normal dimension for the material
operator, including every singular mark. -/
theorem originalPacket_stratum_dimensions (a : Par) (paid : exactPaid) :
    let B := (residual a).domRestrict (Γ).ker
    let c := finrank ℝ (Nrm mark.1 ⧸ B.range)
    finrank ℝ ((Fin q → ℝ) ⧸ (full a).range)=c ∧ finrank ℝ (full a).range+c=q ∧
      finrank ℝ (full a).ker=n+c ∧
      finrank ℝ ((full a).ker →ₗ[ℝ] ((Fin q → ℝ) ⧸ (full a).range))=(n+c)*c := by
  intro B c
  have held : ExactHeldMap n Γ := paid.1
  have bill : finrank ℝ (Γ).ker=n+((2*n-1)-n) := by rw [held.2.1]; omega
  exact completePacket_stratum_dimensions names e Γ (residual a) held.1 bill

/-- Matrix entries of the kernel-to-cokernel part of a neighboring complete
packet, with kernel and quotient coordinates fixed at the central mark. -/
def originalPacketNormalEntries (a : Par) {«ι» η : Type*}
    (k : Basis «ι» ℝ (full a).ker) (c : Basis η ℝ ((Fin q → ℝ) ⧸ (full a).range))
    (p : Par) : «ι»×η → ℝ :=
  fun ij => c.coord ij.2 ((full a).range.mkQ ((full p) (k ij.1).val))

private theorem originalPacket_value_smooth (w : Old mark.1) :
    ContDiff ℝ ∞ (fun p : Par => (full p) w) := by
  have resid : ContDiff ℝ ∞ (fun p : Par => (residual p) w) := by
    simp only [originalFourierResidual_apply,terminalFourierVector]
    apply ContDiff.sum
    intro i _
    apply ContDiff.const_smul
    let u := accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (z.oldRows i) mark.2.1))
    letI : NormedSpace ℝ (EnergyColumnSpace (Nrm mark.1)) :=
      PiLp.normedSpace (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => Nrm mark.1)
    let ev : EnergyColumnSpace (Nrm mark.1) →L[ℝ] Nrm mark.1 := ({
      toFun := fun H => (energyColumnEquiv.symm H : FourEnergy →ₗ[ℝ] Nrm mark.1) u
      map_add' := fun H K => by rw [map_add]; rfl
      map_smul' := fun c H => by rw [map_smul]; rfl } :
      EnergyColumnSpace (Nrm mark.1) →ₗ[ℝ] Nrm mark.1).toContinuousLinearMap
    have he (p : Par) : ev (seed.parameterColumns mark.1 (p i)) =
        seed.parameterNormal mark.1 (p i) u :=
      congrArg (fun H : FourEnergy →ₗ[ℝ] Nrm mark.1 => H u)
        (energyColumnEquiv.symm_apply_apply (seed.parameterNormal mark.1 (p i)))
    change ContDiff ℝ ∞ (fun p : Par => seed.parameterNormal mark.1 (p i) u)
    rw [← funext he]
    exact ev.contDiff.comp ((seed.parameterColumns_contDiff mark.1).comp (contDiff_apply ℝ _ i))
  let coordinates := (completePacketCoordinates names e).toLinearMap.toContinuousLinearMap
  have pair : ContDiff ℝ ∞ (fun p : Par => (Γ w,(residual p) w)) := contDiff_const.prodMk resid
  have out := coordinates.contDiff.comp pair
  have eq : (coordinates ∘ (fun p : Par => (Γ w,(residual p) w))) = (fun p : Par => (full p) w) :=
    funext fun p => completePacketCoordinates_read names e Γ (residual p) w
  rwa [eq] at out

/-- These fixed finite matrix entries are smooth for the actual physical
Fourier parameter, globally in that parameter at the given material mark. -/
theorem originalPacketNormalEntries_smooth (a : Par) {«ι» η : Type*} [Fintype «ι»] [Fintype η]
    (k : Basis «ι» ℝ (full a).ker) (c : Basis η ℝ ((Fin q → ℝ) ⧸ (full a).range)) :
    ContDiff ℝ ∞ (originalPacketNormalEntries «D» raw z seed m ρ sf θ d ds ε δ C code mark names e a k c) := by
  apply contDiff_pi.mpr
  intro ij
  let read := ((c.coord ij.2).comp (full a).range.mkQ).toContinuousLinearMap
  exact read.contDiff.comp (originalPacket_value_smooth «D» raw z seed m ρ sf θ d ds ε δ C code mark names e (k ij.1).val)

/-- The Fréchet derivative onto the normal coordinates of the full matrix
rank stratum is surjective in the original finite parameter variables.
The same lifting direction may prescribe the velocities of all four-column
angular readings at this mark independently of the normal matrix. -/
theorem originalPacketNormalEntries_submersive (a : Par) {«ι» η : Type*} [Fintype «ι»] [Fintype η]
    (k : Basis «ι» ℝ (full a).ker) (c : Basis η ℝ ((Fin q → ℝ) ⧸ (full a).range))
    (κ : ℝ) (hκ : 0<κ) (floor : optFloor κ)
    (rank : ∀ i,3≤finrank ℝ (seed.deformed a i mark.1).toLinearMap.range) (paid : exactPaid) :
    let F := originalPacketNormalEntries «D» raw z seed m ρ sf θ d ds ε δ C code mark names e a k c
    F a=0 ∧ Surjective (fderiv ℝ F a) ∧ ∀ (Y : «ι»×η → ℝ) (speed : OldLine n → Nrm mark.1),
      ∃ v : Par, fderiv ℝ F a v=Y ∧
        ∀ i, HasDerivAt (fun t : ℝ => seed.parameterNormal mark.1 ((a+t•v) i) (vel i)) (speed i) 0 := by
  intro F
  have center : F a=0 := by
    funext ij
    change c.coord ij.2 ((full a).range.mkQ ((full a) (k ij.1).val))=0
    rw [show (full a) (k ij.1).val=0 from (k ij.1).property,map_zero,map_zero]
  suffices lift : ∀ (Y : «ι»×η → ℝ) (speed : OldLine n → Nrm mark.1),
      ∃ v : Par, fderiv ℝ F a v=Y ∧
        ∀ i, HasDerivAt (fun t : ℝ => seed.parameterNormal mark.1 ((a+t•v) i) (vel i)) (speed i) 0 by
    exact ⟨center,fun Y => (lift Y 0).imp (fun v hv => hv.1),lift⟩
  intro Y speed
  let byRow (i : «ι») := c.equivFun.symm (fun j => Y (i,j))
  let T := k.constr ℝ byRow
  obtain ⟨v,L,der,project,speeds⟩ := originalPacket_rank_normal_velocities «D» raw z seed m ρ sf θ d ds ε δ C code
    mark metric b names e a κ hκ floor rank paid T speed
  refine ⟨v,?_,speeds⟩
  have jac : DifferentiableAt ℝ F a :=
    (originalPacketNormalEntries_smooth «D» raw z seed m ρ sf θ d ds ε δ C code mark names e a k c).differentiable
      (by simp) a
  have vz : (0 : ℝ) • v = (0 : Par) := by
    funext i
    apply ContinuousLinearMap.ext
    intro y
    apply PiLp.ext
    intro j
    change (0 : ℝ) * (v i y) j = 0
    exact zero_mul _
  have ray : HasDerivAt (fun s : ℝ => a+s•v) v 0 := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : Par) = (a + t • v) - (a + (0 : ℝ) • v) - (t - 0) • v
    simp [vz]
  have hj : HasFDerivAt F (fderiv ℝ F a) (a+(0:ℝ)•v) := by
    simpa only [vz,add_zero] using jac.hasFDerivAt
  have observation := hj.comp_hasDerivAt 0 ray
  funext ij
  let read := ((c.coord ij.2).comp (full a).range.mkQ).toContinuousLinearMap
  have cell := (ContinuousLinearMap.proj (R := ℝ) ij).hasFDerivAt.comp_hasDerivAt 0 observation
  have material := read.hasFDerivAt.comp_hasDerivAt 0 (der (k ij.1))
  have same : fderiv ℝ F a v ij=read (L (k ij.1)) := cell.unique material
  rw [same]
  change c.coord ij.2 ((full a).range.mkQ (L (k ij.1)))=Y ij
  rw [show (full a).range.mkQ (L (k ij.1))=T (k ij.1) from LinearMap.congr_fun project _,
    show T (k ij.1)=byRow ij.1 from k.constr_basis ℝ byRow ij.1]
  exact c.coord_equivFun_symm ij.2 _

/-- Recover the original optional metric floor at the same coupling, using
the true chart-frame inequality for every coefficient and the spanning
property at the physical mark. -/
theorem originalFloor_of_optionalFrames (κ : ℝ)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε)) :
    optFloor κ := by
  rintro ⟨x,ζ,p⟩ s card Q hQ
  let v : Fin (n/20) → ℝ := fun i => (ζ i).toReal
  have angles : (fun i => (v i : Real.Angle))=ζ := funext fun i => Real.Angle.coe_toReal (ζ i)
  let hx := mem_extChartAt_source (I := IM) x
  let e₀ := originalStressFrame b x x hx
  let H := nativeIntegerHeldChart b x «D» raw z m ρ θ d ds δ C code ε
  let y := (extChartAt IM x x,v,p.val)
  obtain ⟨U,_,hy,_,frame,_,spans,_,bound,_,_,_,_⟩ := frames x x hx v p
  let Q₀ := e₀.symm Q
  have atMark : H y Q₀=0 := by
    apply PiLp.ext
    intro j
    have entry := nativeIntegerHeldChart_original b x «D» raw z m ρ θ d ds δ C code ε hf hs x hx v p Q₀ j
    change H y Q₀ j=originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (x,(fun i => (v i : Real.Angle)),p)
      (e₀ Q₀) j at entry
    have restore : e₀ Q₀ = Q := e₀.apply_symm_apply Q
    have sameAngle := congrArg (fun u : Fin (n/20) → Real.Angle =>
      originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (x,u,p) Q j) angles
    rw [restore] at entry
    exact entry.trans (sameAngle.trans (congrFun hQ j))
  have mem : Q₀∈Submodule.span ℝ (range fun j => frame j y) := by
    rw [(spans y hy).2]
    exact atMark
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  have build : originalStressFrame b x x hx (∑ j,u j • frame j y)=Q := by
    rw [hu]
    exact e₀.apply_symm_apply Q
  have read (j) : frameOptionalRow «D» raw z sf ds b x frame j y u=originalMaskedOptional «D» raw z sf ds x j Q := by
    simpa only [y] using (frameOptionalRow_original «D» raw z sf ds b x hf frame j x hx v p u).trans
      (congrArg (originalMaskedOptional «D» raw z sf ds x j) build)
  have base := bound s card u
  change κ*stressMetricForm metric x (originalStressFrame b x x hx (∑ j,u j • frame j y))
    (originalStressFrame b x x hx (∑ j,u j • frame j y)) ≤ ∑ j∈s,(frameOptionalRow «D» raw z sf ds b x frame j y u)^2 at base
  simpa only [build,read] using base

/-- The elected packet supplies the rank-three ball, the paid operator
and the metric floor for the same integer geometry at every mark.
All coranks and all kernel and quotient bases are covered. -/
theorem ElectedPulseGeometry.rank_normal_submersion (weight : Fin 4 → M → ℝ)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (t : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4))
    (a : Par) (ha : a∈Metric.closedBall (0 : Par) rad)
    (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm t.1) :
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε t
    let R := originalFourierResidual (I := IM) «D» raw z sf ds t.1 (fun i => seed.parameterNormal t.1 (a i)) t.2.1
    let S := completePacketOperator names frame G R
    let c := finrank ℝ ((Fin q → ℝ) ⧸ S.range)
    finrank ℝ S.ker=n+c ∧ finrank ℝ (S.ker →ₗ[ℝ] ((Fin q → ℝ) ⧸ S.range))=(n+c)*c ∧
      ∀ {«ι» η : Type*} [Fintype «ι»] [Fintype η] (B : Basis «ι» ℝ S.ker)
        (E : Basis η ℝ ((Fin q → ℝ) ⧸ S.range)),
        Surjective (fderiv ℝ (originalPacketNormalEntries «D» raw z seed m ρ sf θ d ds ε δ C code t names frame a B E) a) := by
  intro G R S c
  obtain ⟨κ,hκ,geometric,every,_,fields⟩ := geom
  have floor := originalFloor_of_optionalFrames «D» raw z m ρ sf θ d ds ε δ C code metric b κ geometric.2.1 hf hs
  let fixed : M → Icc (materialPulseLower 4) (materialPulseUpper 4) :=
    fun _ => ⟨materialPulseLower 4,le_rfl,(materialPulseInterval 4).2.1.le⟩
  have supply := (fields a ha).1 1 le_rfl fixed (fun _ => 0) 0 0 (fun _ => 1) (fun _ => 0)
  have rank (i) : 3≤finrank ℝ (seed.deformed a i t.1).toLinearMap.range := (supply.2.2.2.2.1 i t.1).1
  have dims := originalPacket_stratum_dimensions «D» raw z seed m ρ sf θ d ds ε δ C code t metric b names frame a (every t).1
  have hco : c=finrank ℝ (Nrm t.1 ⧸ (R.domRestrict G.ker).range) := dims.1
  refine ⟨dims.2.2.1.trans (congrArg (fun j => n+j) hco.symm),?_,?_⟩
  · simpa only [hco] using dims.2.2.2
  · intro «ι» η _ _ B E
    exact (originalPacketNormalEntries_submersive «D» raw z seed m ρ sf θ d ds ε δ C code t metric b names frame a B E
      κ hκ floor rank (every t).1).2.1

end Material

#print axioms ElectedPulseGeometry.rank_normal_submersion
#print axioms completePacketCokernel
#print axioms originalPacket_stratum_dimensions
#print axioms originalPacket_rank_normal_velocities
#print axioms originalPacketNormalEntries_submersive

end CriticalEmbedding.Coefficients.NativeStress
