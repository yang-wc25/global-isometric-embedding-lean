import CriticalEmbedding.Feedback.RadialPaidObstruction

/-!
# Physical support windows at the actual angular scale

The same central stress is normalized once. The resulting bound on its
conversion factor controls every column covector at every point of the
purchased room. A relative bound on each selected physical column then
absorbs motion of the reader, without changing the angular scale.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing Convergence.RegisteredGridSpectrum CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport NewBatch01 NewBatch06 Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Incidence Incidence.OldRows Incidence.OldClassification NativeStress Stress
open scoped Classical ContDiff Topology BigOperators NNReal MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
section Reports
open Metric

local notation "X" => CriticalEmbedding.E n
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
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
  {atlas : BufferedScalarAtlas L n M} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {chart : L → M} {shellRadius : ℝ}
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {labels : Fin (criticalDim n-n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {ledger : OriginalTerminalTemplates (names:=labels) (atlas:=atlas) (g:=g) (spray:=spray)
    (q:=parameter) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
    (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k ↦ nativeSamplingUnitBall k) shellRadius}

open Convergence.RegisteredGridSpectrum


local notation "Vg" => StressCoordinateModel n
local notation "RawSpace" => (CriticalEmbedding.E (inv.beforePulse+1) × ReferenceAmbient n)
local notation "Output" => CriticalEmbedding.E (criticalDim n-n)
local notation "Host" => (HeldChartMark Model (n/20) × Vg)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,Model) M)
local notation "Nrm" => normalSpace (I:=𝓘(ℝ,Model)) f

variable {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius}
  (bank : ledger.Anchors δ₀ positive tiny)

variable {i : L} {x : M}
  (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
  (stamp : HeldChartMark Model (n/20)) (kernel : Set (Old x))
  (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
  {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
  {N : NormalMeanChart Vg (criticalDim n-n) F e σ} {y : Model}

local notation "Core" => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i)
  (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
local notation "haarLaws" => (fun (_ : Core) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "haarBodies" => (fun (_ : Core) k ↦ nativeSamplingUnitBall k)
local notation "unitOn" v₁ => stressMetricForm g x
  ((originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v₁)
  ((originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v₁)=1

/-- A coordinate direction fixes one prescribed-unit central stress. The
conversion factor bounds every covector on this same stress, including
polar forms evaluated at another point of this room. -/
theorem native_sampled_center_stress_at_scale
    {angularScale : ℝ} {P:MaterialHaarRoom haarLaws haarBodies N y}
    (menu:bank.HaarMenu hx stamp kernel frames P angularScale)
    (same:N.metric y=(registeredStressCoordinateMetric n)) (U:ℝ) (hU:0<U)
    (unitPrice:∀ v:Vg,unitOn v → ‖v‖≤U) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
    ∃ v:Vg,v∈(N.row y).ker ∧ unitOn v ∧ ∃ a>0,a≤(max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U ∧
      ∀ H:StrongDual ℝ Vg,H v=a*inner ℝ (nativeMeanGraphRead N P.graph P.coordinates y H) u := by
  let hy:=P.inDomain P.atCenter
  let coord:=(P.menu y P.atCenter).coordinates
  have nz:u≠0:=by intro zero;rw [zero,norm_zero] at unit;norm_num at unit
  obtain ⟨v,nv,dual⟩:=physical_right_kernel_read (hy:=hy) coord u nz
  let co:=originalChartTensorEquiv (registeredMaterialTensor n) hx
  let a:=(Real.sqrt (stressMetricForm g x (co.symm (v:Vg)) (co.symm (v:Vg))))⁻¹
  obtain ⟨ha,ker,_,energy⟩:=actual_row_normalize_stress (registeredMaterialTensor n) g x hx (N.row y) v v.property
    (fun zero=>nv (Subtype.ext zero))
  let q₀:=a • (v:Vg)
  have cost:‖q₀‖≤U:=unitPrice q₀ energy
  let w:=coord.symm u
  have bound:‖(w:Vg)‖≤2:=by
    have paid:=menu.coordinate_bound bank hx stamp kernel frames y P.atCenter u
    simpa only [unit,mul_one] using paid
  have readOne:N.metric y (w:Vg) (v:Vg)=1:=by
    rw [dual,show coord w=u from coord.apply_symm_apply u,real_inner_self_eq_norm_sq,unit,one_pow]
  have scaled:N.metric y (w:Vg) q₀=a:=by
    change N.metric y (w:Vg) (a • (v:Vg))=a
    rw [_root_.map_smul,smul_eq_mul,readOne,mul_one]
  have upper:‖(N.metric y).toContinuousLinearMap‖≤max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖:=by
    rw [same];exact le_max_right _ _
  have cap:a≤(max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U:=calc
    a=‖N.metric y (w:Vg) q₀‖:=by rw [scaled,Real.norm_eq_abs,abs_of_pos ha]
    _≤‖N.metric y (w:Vg)‖*‖q₀‖:=(N.metric y (w:Vg)).le_opNorm q₀
    _≤_:=mul_le_mul (((N.metric y).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul upper bound (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))) cost
      (norm_nonneg _) (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num))
  refine ⟨q₀,ker,energy,a,ha,cap,?_⟩
  intro H
  have named:nativeMeanGraphRead N P.graph P.coordinates y H=coord (N.projectMean y hy H):=
    nativeMeanGraphRead_same N P.graph P.coordinates y hy (P.inGraph P.atCenter) H
  rw [named,←dual,projected_mean_kernel_read]
  exact H.map_smul a (v:Vg)

/-- When the same central stress sees every angular polarization with its
original sign, its full integrated column has norm controlled relative to
that reading. Only the unweighted reader perturbation enters the motion
test; the positive physical margin may be purchased later. -/
theorem native_sampled_relative_margin_at_scale
    {angularScale : ℝ} {P:MaterialHaarRoom haarLaws haarBodies N y}
    (menu:bank.HaarMenu hx stamp kernel frames P angularScale)
    (same:N.metric y=(registeredStressCoordinateMetric n)) (U V physical dR:ℝ) (hU:0<U) (hV:0≤V)
    (hp:0<physical) (hd:0≤dR) (unitPrice:∀ v:Vg,unitOn v → ‖v‖≤U)
    (z:Model) (hz:z∈P.window)
    (change:‖nativeMeanGraphRead N P.graph P.coordinates z-
      nativeMeanGraphRead N P.graph P.coordinates y‖≤dR)
    (selected:∀ v∈(N.row y).ker,unitOn v → ∃ j:Fin P.count,
      let column:=(P.menu z hz).column j
      physical≤column v ∧ ‖column‖≤V*(column v)) :
    let cap:=(max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U
    dR*V≤(2*cap)⁻¹ → ∀ u:CriticalEmbedding.E n,‖u‖=1 →
      ∃ j:Fin P.count,physical/(2*cap)≤ inner ℝ (P.vector z j) u := by
  intro cap movement u unit
  have capPos:0<cap:=mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by norm_num)) hU
  obtain ⟨v,null,energy,a,ha,aCap,all⟩:=native_sampled_center_stress_at_scale bank hx stamp kernel frames menu same
    U hU unitPrice u unit
  obtain ⟨j,measured,normed⟩:=selected v null energy
  let T:=(P.menu z hz).column j
  let R:=nativeMeanGraphRead N P.graph P.coordinates
  have pos:0<T v:=hp.trans_le measured
  have base:T v=a*inner ℝ (R y T) u:=all T
  have basePos:0< inner ℝ (R y T) u:=pos_of_mul_pos_right (show 0<a*inner ℝ (R y T) u by rw [←base];exact pos) ha.le
  have cash:T v/cap≤ inner ℝ (R y T) u:=(div_le_iff₀ capPos).2 <| by
    calc T v=a*inner ℝ (R y T) u:=base
         _≤cap*inner ℝ (R y T) u:=mul_le_mul_of_nonneg_right aCap basePos.le
         _=inner ℝ (R y T) u*cap:=mul_comm _ _
  have back:‖R y-R z‖≤dR:=by rw [norm_sub_rev];exact change
  have err:inner ℝ (R y T) u-inner ℝ (R z T) u≤T v/(2*cap):=calc
    _=inner ℝ ((R y-R z) T) u:=by rw [ContinuousLinearMap.sub_apply,inner_sub_left]
    _≤‖(R y-R z) T‖*‖u‖:=real_inner_le_norm _ _
    _≤dR*(V*(T v)):=by
      rw [unit,mul_one]
      exact ((R y-R z).le_opNorm T).trans (mul_le_mul back normed (norm_nonneg T) hd)
    _=(dR*V)*(T v):=by ring
    _≤(2*cap)⁻¹*(T v):=mul_le_mul_of_nonneg_right movement pos.le
    _=T v/(2*cap):=by rw [div_eq_mul_inv,mul_comm]
  have split:T v/cap=T v/(2*cap)+T v/(2*cap):=by field_simp [ne_of_gt capPos] <;> ring
  have pay:physical/(2*cap)≤T v/(2*cap):=
    div_le_div_of_nonneg_right measured (mul_nonneg (by norm_num) capPos.le)
  have value:P.vector z j=R z T:=by
    change nativeMeanGraphRead N P.graph P.coordinates z (N.primaryColumn z (P.sheetLaw j) (P.mark j z))=_
    rw [←P.menu_column z hz j]
  refine ⟨j,?_⟩
  rw [value]
  exact pay.trans (by linarith only [cash,split,err])

/-- The support window may be the entire purchased room when the
signed directions are tested against their central physical stresses. -/
theorem native_sampled_template_window_at_scale
    {angularScale : ℝ} {P:MaterialHaarRoom haarLaws haarBodies N y}
    (menu:bank.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]Output) × (Model→L[ℝ]Vg→L[ℝ]Output))
    (upper rawCost U V physical dR:ℝ) (hU:0<U) (hV:0≤V) (hp:0<physical) (hd:0≤dR)
    (unitPrice:∀ u:Vg,unitOn u → ‖u‖≤U) (my:N.metric y=(registeredStressCoordinateMetric n))
    («near»:∀ z∈P.window,_root_.dist (N.row z,fderiv ℝ N.row z) nominal<δ₀)
    (frame:∀ z∈P.window,‖N.frame z‖≤upper)
    (rawBound:∀ z∈P.window,‖P.templateRaw (menu.slots bank hx stamp kernel frames) z‖≤rawCost)
    (reader:∀ z∈P.window,‖nativeMeanGraphRead N P.graph P.coordinates z-
      nativeMeanGraphRead N P.graph P.coordinates y‖≤dR)
    (selected:∀ z,∀ hz:z∈P.window,∀ u∈(N.row y).ker,unitOn u → ∃ j:Fin P.count,
      let column:=(P.menu z hz).column j
      physical≤column u ∧ ‖column‖≤V*(column u))
    (movement:dR*V≤(2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))⁻¹) :
    ∃ W:menu.TemplateWindow bank hx stamp kernel frames nominal upper rawCost
      (physical/(2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))),W.domain=P.window := by
  classical
  let slots:=menu.slots bank hx stamp kernel frames
  have margin (z:Model) (hz:z∈P.window) :=
    native_sampled_relative_margin_at_scale bank hx stamp kernel frames menu my U V physical dR
      hU hV hp hd unitPrice z hz (reader z hz) (selected z hz) movement
  refine ⟨{domain:=P.window,opened:=P.openWindow,center:=P.atCenter,subset:=Subset.rfl,
    row_near:=«near»,frame_bound:=frame,regular:=P.templateRaw_smooth slots,cost:=rawBound,
    margin:=?_,«hull»:=?_,accept:=fun _ hz _ _ _ _=>hz},rfl⟩
  · intro z hz a u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    refine ⟨slots.symm j,?_⟩
    rw [(P.templateRaw_columns slots z hz a (slots.symm j)).2.1,slots.apply_symm_apply]
    exact hj
  · letI : Nonempty (Fin P.count):=⟨⟨0,P.positiveCount⟩⟩
    intro z hz
    apply closedBall_subset_convexHull_of_finite_support
    intro u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    exact ⟨j,hj.trans_eq (real_inner_comm u (P.vector z j))⟩

end Reports
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

#print axioms CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.native_sampled_center_stress_at_scale
#print axioms CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.native_sampled_relative_margin_at_scale
#print axioms CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.native_sampled_template_window_at_scale
