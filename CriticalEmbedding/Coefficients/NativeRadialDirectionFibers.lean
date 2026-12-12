import CriticalEmbedding.Coefficients.NativeMovingDirectionCorank
import CriticalEmbedding.SignedPencils.P03.DirectionReadingStrata

/-! # Two independent radial readings on one moving material kernel

The two projective directions vary together with their material point.
The original rotations vary only the kernel graph when differentiating the
two diagonal evaluations. At a zero, its full derivative onto two rows on
the original kernel supplies exactly twice the kernel dimension.
-/

noncomputable section
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section TwoDirections

variable {K H Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- At a zero the two frame actions vanish, so the graph-slope derivative
alone fills the whole space of prescribed linear readings on the kernel. -/
theorem materialGraphVertical_surjective_at_zero (F : (K×H) →L[ℝ] Y) (g : K →L[ℝ] H)
    (full : Surjective F) (zero : materialGraphEvaluation F g=0) :
    Surjective (materialGraphVertical F) := by
  have all := (originalRegisteredPresentation_onto (materialGraphVertical F) (materialGraphEvaluation F g)).mpr
    (graph_evaluation_normal_surjective F full g)
  intro A
  obtain ⟨⟨v,L,R⟩,eq⟩ := all A
  exact ⟨v,by simpa only [originalRegisteredPresentation_apply,zero,ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp,add_zero] using eq⟩

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {p d : ℕ}

local notation "Q" => RealChartSpace p
local notation "Dirs" => (Fin 2 → X)
local notation "Src" => Q × (Z × Dirs)

theorem ae_radial_pair_fiber (U : Set Src) (oU : IsOpen U)
    (F : Z × Dirs → (K×H) →L[ℝ] Y) (sF : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U)
    (g : Src → K →L[ℝ] H) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1))
    (fee : finrank ℝ Z+2*finrank ℝ X<finrank ℝ K*finrank ℝ Y+2*d) :
    ∀ᵐ q : Q,∀ (V : Set (Fin 2 → RealChartSpace d)) (φ : (Fin 2 → RealChartSpace d) → Dirs)
      (z : Fin 2 → RealChartSpace d),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ w∈V,∀ s : Z,(q,s,φ w)∈U → Surjective (F (s,φ w)) →
        materialGraphEvaluation (F (s,φ w)) (g (q,s,φ w))≠0 := by
  let read (z : Src) := materialGraphEvaluation (F z.2) (g z)
  let bad := {z∈U | read z=0 ∧ Surjective (F z.2)}
  let project (z : Src) := (z.1,z.2.2)
  have smoothProject : ContDiff ℝ ∞ project := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have graph (t : Src) : (ContinuousLinearMap.id ℝ K).prod (g t)=
      ContinuousLinearMap.inl ℝ K H+(ContinuousLinearMap.inr ℝ K H).comp (g t) := by
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have smooth : ContDiffOn ℝ ∞ read U := by
    change ContDiffOn ℝ ∞ (fun z : Src => (F z.2).comp ((ContinuousLinearMap.id ℝ K).prod (g z))) U
    simp_rw [graph]
    exact sF.clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp sg))
  have affine (F : (K×H) →L[ℝ] Y) (a : K →L[ℝ] H) :
      materialGraphEvaluation F a=materialGraphEvaluation F 0+materialGraphVertical F a := by
    apply ContinuousLinearMap.ext
    intro x
    change F (x,a x)=F (x,0)+F (0,a x)
    rw [←map_add]
    simp
  have rank (z : Src) (hz : z∈bad) :
      finrank ℝ (K →L[ℝ] Y)≤finrank ℝ (fderiv ℝ read z).range := by
    let insert := (ContinuousLinearMap.id ℝ Q).prod (0 : Q →L[ℝ] Z×Dirs)
    let fix (q : Q) := (q,z.2)
    have di : HasFDerivAt fix insert z.1 := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
    have dg := (((sg.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt.comp z.1 di)
    let L := fderiv ℝ (fun q => g (q,z.2)) z.1
    let b := materialGraphVertical (F z.2)
    have dG : HasFDerivAt (fun q => g (q,z.2)) L z.1 := dg.differentiableAt.hasFDerivAt
    have dr : HasFDerivAt (fun q => read (q,z.2)) (b.comp L) z.1 := by
      change HasFDerivAt (fun q => materialGraphEvaluation (F z.2) (g (q,z.2))) _ _
      have affineRead :
          (fun q : Q => materialGraphEvaluation (F z.2) (g (q,z.2))) =
          (fun q : Q => materialGraphEvaluation (F z.2) 0 + b (g (q,z.2))) :=
        funext fun q => affine (F z.2) (g (q,z.2))
      rw [affineRead]
      simpa only [zero_add] using
        (hasFDerivAt_const (materialGraphEvaluation (F z.2) 0) z.1).add (b.hasFDerivAt.comp z.1 dG)
    have eq : (fderiv ℝ read z).comp insert=b.comp L :=
      ((((smooth.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt).comp z.1 di).unique dr
    have sur : Surjective (fderiv ℝ read z) := by
      have all := (materialGraphVertical_surjective_at_zero (F z.2) (g z) hz.2.2 hz.2.1).comp (epi z hz.1)
      intro T
      obtain ⟨q,hq⟩ := all T
      exact ⟨insert q,(DFunLike.congr_fun eq q).trans hq⟩
    rw [LinearMap.range_eq_top.mpr sur,finrank_top]
  obtain ⟨I,m,O,γ,cI,charts,cover⟩ := projected_zero_set_rank_countable_charts U oU read smooth bad
    (fun _ hz => ⟨hz.1,hz.2.1⟩) (finrank ℝ (K →L[ℝ] Y)) rank project smoothProject.contDiffOn
  letI : Countable I := cI.to_subtype
  have dimRows : finrank ℝ (K →L[ℝ] Y)=finrank ℝ K*finrank ℝ Y := by
    let e : (K →ₗ[ℝ] Y) ≃ₗ[ℝ] (K →L[ℝ] Y) := LinearMap.toContinuousLinearMap
    rw [←e.finrank_eq,Module.finrank_linearMap]
  have dimSrc : finrank ℝ Src=p+(finrank ℝ Z+2*finrank ℝ X) := by
    simp [RealChartSpace,Module.finrank_prod,Module.finrank_pi_fintype,two_mul]
  have price (i : I) : m i<p+finrank ℝ (Fin 2 → RealChartSpace d) := by
    have budget := (charts i).2.2
    rw [dimRows,dimSrc] at budget
    rw [Module.finrank_pi_fintype]
    simp only [RealChartSpace,Module.finrank_fin_fun,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    omega
  have election := ae_joint_fibers_avoid_immersed_patches (T := Fin 2 → RealChartSpace d) m O
    (fun i t => (γ i t).1) (fun i t => (γ i t).2) price
    (fun i => (charts i).2.1.fst.differentiableOn (by simp)) (fun i => (charts i).2.1.snd.differentiableOn (by simp))
  filter_upwards [election] with q keep
  intro V φ z hV hz ana imm
  obtain ⟨w,hw,out⟩ := keep V φ z hV hz ana imm
  refine ⟨w,hw,?_⟩
  intro s hu on zero
  have inside : project (q,s,φ w)∈project '' bad := ⟨(q,s,φ w),⟨hu,zero,on⟩,rfl⟩
  obtain ⟨i,t,ht,eq⟩ := mem_iUnion.mp (cover inside)
  exact out i t ht (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end TwoDirections

private theorem radialFirstDerivative {A B C E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : A × B → C × E) (q : A) (z : B) (sm : ContDiffAt ℝ ∞ F (q,z))
    (onto : Surjective (fderiv ℝ (fun u => F (u,z)) q)) :
    Surjective (fderiv ℝ (fun u => (F (u,z)).1) q) := by
  let read := fun u : A => F (u,z)
  have hd : DifferentiableAt ℝ read q := (sm.differentiableAt (by simp)).comp q
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q z).differentiableAt
  let fst := ContinuousLinearMap.fst ℝ C E
  change Surjective (fderiv ℝ (fst ∘ read) q)
  rw [(fst.hasFDerivAt.comp q hd.hasFDerivAt).fderiv]
  exact (show Surjective fst from fun x => ⟨(x,0),rfl⟩).comp onto

private def packRadialValues {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] :
    (Fin 2 → T →L[ℝ] ℝ) →L[ℝ] (T →L[ℝ] (Fin 2 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.pi
      map_add' := fun x y => by ext t i; rfl
      map_smul' := fun a x => by ext t i; rfl }

private theorem independent_radial_values {T : Type*} [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    (α : Fin 2 → Module.Dual ℝ T) (hi : LinearIndependent ℝ α) (y : Fin 2 → ℝ) :
    ∃ w : T,∀ i,α i w=y i := by
  let L := Fintype.linearCombination ℝ α
  have inj : Injective L := hi.fintypeLinearCombination_injective
  let b := Pi.basisFun ℝ (Fin 2)
  let target := b.constr ℝ y
  obtain ⟨«λ'»,eq⟩ := LinearMap.dualMap_surjective_of_injective (f := L) inj target
  let w := (Module.evalEquiv ℝ T).symm «λ'»
  refine ⟨w,?_⟩
  intro i
  have ev := DFunLike.congr_fun ((Module.evalEquiv ℝ T).apply_symm_apply «λ'») (α i)
  have test := DFunLike.congr_fun eq (b i)
  have row : L (b i)=α i := by simp [L,b,Pi.basisFun_apply,Fintype.linearCombination_apply_single]
  change «λ'» (L (b i))=target (b i) at test
  rw [row,show target (b i)=y i from b.constr_basis ℝ y i] at test
  exact ev.trans test

private theorem radialValuesOnGraph {K H Y T : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) (e : (Fin 2 → ℝ) ≃L[ℝ] Y)
    (v : K × H → T) (onto : Surjective v) (α : Fin 2 → Module.Dual ℝ T)
    (hi : LinearIndependent ℝ α) (rows : ∀ x i, e.symm (F x) i = α i (v x))
    (zero : ∀ k i, α i (v (k,g k)) = 0) :
    Surjective F ∧ materialGraphEvaluation F g = 0 := by
  constructor
  · intro y
    obtain ⟨t,ht⟩ := independent_radial_values α hi (e.symm y)
    obtain ⟨x,hx⟩ := onto t
    refine ⟨x,e.symm.injective (funext fun i => ?_)⟩
    exact (rows x i).trans ((congrArg (α i) hx).trans (ht i))
  · apply ContinuousLinearMap.ext
    intro k
    apply e.symm.injective
    funext i
    exact (rows (k,g k) i).trans ((zero k i).trans (congrFun e.symm.map_zero i).symm)

private theorem radialDimensionPrice {n d m k r l : ℕ}
    (fee : n+1+n/20 < 2*d) (cov : m = n) (ker : k = n) (mark : r = n+1+n/20) (out : l = 2) :
    r+2*m < k*l+2*d := by
  rw [cov,ker,mark,out]
  omega

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => MaterialKernelPatch.compression P (MaterialKernelPatch.center P)
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "PairOut" => EuclideanSpace ℝ (Fin 2)
local notation "Host" => ChartSpace × (Fin 2 → Cov)
local notation "encode" => LinearEquiv.toContinuousLinearEquiv (LinearEquiv.symm (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)))
local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))

def MaterialKernelPatch.radialFull (s : Host) : (ModelKer P × (ModelKer P)ᗮ) →L[ℝ] PairOut :=
  (encode).toContinuousLinearMap.comp (ContinuousLinearMap.pi (fun i : Fin 2 =>
    (ContinuousLinearMap.apply ℝ ℝ (s.2 i)).comp
      ((ContinuousLinearMap.apply ℝ (Cov →L[ℝ] ℝ) (s.2 i)).comp
        ((P.cubicOperator b (s.1,0)).comp (Split P).toContinuousLinearMap))))

private theorem MaterialKernelPatch.radial_incidence_at (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (u : Fin 2 → Cov) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    LinearIndependent ℝ (fun i => materialDirectionReading W (u i) (u i)) →
      (∀ i,u i∈rightAt W C₀ (u i)) →
      Surjective (P.radialFull b (s.1,u)) ∧
        materialGraphEvaluation (P.radialFull b (s.1,u)) (P.rawRead (q,s.1)).1=0 := by
  intro W hs C₀ li radial
  let split := Split P
  let forms := P.formEquiv b s hs
  let read := P.radialFull b (s.1,u)
  have rows (k : ModelKer P × (ModelKer P)ᗮ) (i : Fin 2) :
      (encode).symm (read k) i=materialDirectionReading W (u i) (u i) (forms (split k)) := by
    change (encode).symm (encode _) i=_
    rw [(encode).symm_apply_apply]
    rfl
  let slope := (P.rawRead (q,s.1)).1
  refine radialValuesOnGraph (T := ↥W) read slope encode (fun x => forms (split x))
    (forms.surjective.comp split.surjective) (fun i => materialDirectionReading W (u i) (u i)) li rows ?_
  intro k i
  let G := supportedKernelParametrization (BaseOp P) P.center_onto (P.compression (materialRawDecode (n := n) q,s.1))
  have included : forms (split (k,slope k)) ∈ C₀.ker := by
    rw [P.cubicCompression_ker b q s hs imm,←P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2]
    exact ⟨G k,⟨k,rfl⟩,rfl⟩
  let Q : C₀.ker := ⟨forms (split (k,slope k)),included⟩
  have hz : pencilAt W C₀ (u i) (u i)=0 := radial i
  exact DFunLike.congr_fun hz Q

/-- Two independently detected diagonal readings cannot both vanish
on every point of a post-elected immersed two-direction patch. Every
material point is tested over the same selected raw parameter. -/
theorem MaterialKernelPatch.ae_original_radial_pairs (d₀ : ℕ) (fee : n+1+n/20<2*d₀)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (V : Set (Fin 2 → RealChartSpace d₀)) (φ : (Fin 2 → RealChartSpace d₀) → Fin 2 → Cov)
      (z : Fin 2 → RealChartSpace d₀),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ w∈V,∀ (s : Point P) (hq : (q,s.1)∈P.rawSource),
        let W := Forms b P s
        let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
        let C₀ := P.cubicCompression b q s hs imm
        LinearIndependent ℝ (fun i => materialDirectionReading W (φ w i) (φ w i)) →
          ¬∀ i,φ w i∈rightAt W C₀ (φ w i) := by
  let proj (z : Parameter × Host) := (z.1,z.2.1)
  let U := proj ⁻¹' P.rawSource
  let sl (z : Parameter × Host) := (P.rawRead (proj z)).1
  have pr : ContDiff ℝ ∞ proj := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have op := P.raw_submersion.1
  have sRead := P.raw_submersion.2.1
  have epi := P.raw_submersion.2.2
  have slSm : ContDiffOn ℝ ∞ sl U := (sRead.comp pr.contDiffOn (fun _ h => h)).fst
  have slEpi (z : Parameter × Host) (hz : z∈U) :
      Surjective (fderiv ℝ (fun q => sl (q,z.2)) z.1) := by
    exact radialFirstDerivative P.rawRead z.1 z.2.1
      (sRead.contDiffAt (op.mem_nhds hz)) (epi (proj z) hz)
  let toPoint (z : Parameter×Host) : Point P := (z.2.1,0)
  have into : MapsTo toPoint U (P.support ×ˢ univ) := fun z hz =>
    ⟨P.within_support (materialRawDecode (n := n) z.1,z.2.1) hz,mem_univ _⟩
  have smPoint : ContDiff ℝ ∞ toPoint := (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  have frame := (P.cubic_inputs b hf hflag hsite).2.1.comp smPoint.contDiffOn into
  have fullSm : ContDiffOn ℝ ∞ (fun z : Parameter × Host => P.radialFull b z.2) U := by
    apply contDiffOn_const.clm_comp
    apply (packRadialValues (T := (ModelKer P) × (ModelKer P)ᗮ)).contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro i
    have d' : ContDiff ℝ ∞ (fun z : Parameter × Host => z.2.2 i) :=
      (contDiff_apply ℝ (fun _ : Fin 2 => Cov) i).comp (contDiff_snd.comp contDiff_snd)
    exact (((ContinuousLinearMap.apply ℝ ℝ).contDiff.comp d').contDiffOn).clm_comp
      ((((ContinuousLinearMap.apply ℝ (Cov →L[ℝ] ℝ)).contDiff.comp d').contDiffOn).clm_comp
        (frame.clm_comp contDiffOn_const))
  have dims := P.cubic_dimensions b g geom (P.center.2,0)
    (P.within_support P.center P.mem_source) (imm _)
  have dimY : finrank ℝ PairOut=2 := by simp
  have cost : finrank ℝ ChartSpace+2*finrank ℝ Cov<finrank ℝ (ModelKer P)*finrank ℝ PairOut+2*d₀ :=
    radialDimensionPrice fee dims.1 dims.2.2.2.1 dims.2.2.2.2.2 dimY
  have event := ae_radial_pair_fiber (p := Module.finrank ℝ Raw) (d := d₀) U
    (op.preimage pr.continuous) (P.radialFull b) fullSm sl slSm slEpi cost
  filter_upwards [event] with q good
  intro V φ z hopen hz sm hi
  refine Exists.elim (good V φ z hopen hz sm hi) ?_
  intro w hw
  refine ⟨w,hw.1,?_⟩
  intro s hq W hs C₀ independent all
  have hit := P.radial_incidence_at b q s hq imm (φ w) independent all
  exact hw.2 s.1 hq hit.1 hit.2

end MaterialPatchProofs

#print axioms materialGraphVertical_surjective_at_zero
#print axioms ae_radial_pair_fiber
#print axioms MaterialKernelPatch.radialFull
#print axioms MaterialKernelPatch.ae_original_radial_pairs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
