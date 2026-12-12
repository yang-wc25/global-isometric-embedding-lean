import CriticalEmbedding.Coefficients.NativeMarkedSchurCharts
import CriticalEmbedding.SignedPencils.P03.RawSchurGraphElection

/-! # The original augmented parameter for ordered Schur incidences

At fixed material chart coordinates, the true raw derivative controls
both the graph slope and the velocity register. An invertible relabeling
of the kernel then supplies precisely the missing ordered-frame
derivatives, while retaining the same material mark and directions.
-/

noncomputable section
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Gauges

variable {Q B V K H «D» : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ K] [FiniteDimensional ℝ H]
  [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]

private abbrev Slope (K H : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] := K →L[ℝ] H
private abbrev Gauge (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] := K →L[ℝ] K
private abbrev Source := (Q × Gauge K) × (B × «D»)
private abbrev SplitSource := (B × V) × ((Slope K H × Gauge K) × «D»)
private abbrev Lifted := (B × V) × ((K →L[ℝ] K×H) × «D»)

private def gaugeInputs (F : Q×B → Slope K H × V) (x : Source (Q := Q) (B := B) («D» := «D») (K := K)) :
    SplitSource (B := B) (V := V) (K := K) (H := H) («D» := «D») :=
  ((x.2.1,(F (x.1.1,x.2.1)).2),((F (x.1.1,x.2.1)).1,x.1.2),x.2.2)

private theorem gaugeInputs_smoothAt (F : Q×B → Slope K H × V) (x : Source (Q := Q) (B := B) («D» := «D») (K := K))
    (d : ContDiffAt ℝ ∞ F (x.1.1,x.2.1)) : ContDiffAt ℝ ∞ (gaugeInputs («D» := «D») F) x := by
  have e := d.comp x ((contDiffAt_fst.fst).prodMk (contDiffAt_snd.fst))
  exact (contDiffAt_snd.fst.prodMk e.snd).prodMk ((e.fst.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd.snd)

private theorem epiFromGaugeDerivative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {L : X →L[ℝ] Y} {x : X} (d : HasFDerivAt f L x) (h : Surjective L) :
    Surjective (fderiv ℝ f x) := by
  rw [d.fderiv]
  exact h

private theorem gaugeInputs_epi (F : Q×B → Slope K H × V) (x : Source (Q := Q) (B := B) («D» := «D») (K := K))
    (d : DifferentiableAt ℝ F (x.1.1,x.2.1)) (epi : Surjective (fderiv ℝ (fun q => F (q,x.2.1)) x.1.1)) :
    Surjective (fderiv ℝ (gaugeInputs («D» := «D») F) x) := by
  let y := (x.1.1,x.2.1)
  let T := fderiv ℝ F y
  have rawDerivative : fderiv ℝ (fun q => F (q,x.2.1)) x.1.1 = T.comp (ContinuousLinearMap.inl ℝ Q B) :=
    (d.hasFDerivAt.comp x.1.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) x.1.1 x.2.1)).fderiv
  have raw : ∀ v : Slope K H × V,∃ q,T (q,0)=v := by
    intro v
    obtain ⟨q,h⟩ := epi v
    rw [rawDerivative] at h
    exact ⟨q,h⟩
  let A := Q × Gauge K
  let B' := B × «D»
  have df : HasFDerivAt (Prod.fst : A × B' → A) (ContinuousLinearMap.fst ℝ A B') x := hasFDerivAt_fst
  have ds : HasFDerivAt (Prod.snd : A × B' → B') (ContinuousLinearMap.snd ℝ A B') x := hasFDerivAt_snd
  have g := d.hasFDerivAt.comp x (df.fst.prodMk ds.fst)
  have all := (ds.fst.prodMk g.snd).prodMk ((g.fst.prodMk df.snd).prodMk ds.snd)
  refine epiFromGaugeDerivative all ?_
  rintro ⟨⟨m,v⟩,⟨t,g⟩,dir⟩
  obtain ⟨q,hq⟩ := raw ((t,v)-T (0,m))
  have hit : T (q,m)=(t,v) := by
    have decomp : (q,m)=(q,0)+(0,m) := by simp
    rw [decomp,map_add,hq,sub_add_cancel]
  refine ⟨((q,g),(m,dir)),?_⟩
  change ((m,(T (q,m)).2),((T (q,m)).1,g),dir)=_
  rw [hit]

private def gaugeLift (x : SplitSource (B := B) (V := V) (K := K) (H := H) («D» := «D»)) :
    Lifted (B := B) (V := V) (K := K) (H := H) («D» := «D») :=
  (x.1,liftedKernelGraphFrame x.2.1.1 x.2.1.2,x.2.2)

private theorem kernelGaugeLift_smooth :
    ContDiff ℝ ∞ (fun x : Slope K H×Gauge K => liftedKernelGraphFrame x.1 x.2) := by
  let j := joinKernelFrame (K := K) (Y := H)
  exact j.contDiff.comp (contDiff_snd.prodMk (contDiff_fst.clm_comp contDiff_snd))

private theorem gaugeLift_smooth :
    ContDiff ℝ ∞ (gaugeLift (B := B) (V := V) (K := K) (H := H) («D» := «D»)) :=
  contDiff_fst.prodMk (((kernelGaugeLift_smooth (K := K) (H := H)).comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd))

private theorem gaugeLift_epi (x : SplitSource (B := B) (V := V) (K := K) (H := H) («D» := «D»))
    (hg : x.2.1.2.IsInvertible) : Surjective (fderiv ℝ gaugeLift x) := by
  let f := fun t : Slope K H×Gauge K => liftedKernelGraphFrame t.1 t.2
  have epi : Surjective (fderiv ℝ f x.2.1) :=
    liftedKernelGraphFrame_parameter_submersion (id : Slope K H → Slope K H) x.2.1.1 differentiableAt_id
      (by rw [fderiv_id]; exact surjective_id) x.2.1.2 hg
  have d := (kernelGaugeLift_smooth (K := K) (H := H)).differentiable (by simp) x.2.1
  let A := B × V
  let B' := (Slope K H × Gauge K) × «D»
  have df : HasFDerivAt (Prod.fst : A × B' → A) (ContinuousLinearMap.fst ℝ A B') x := hasFDerivAt_fst
  have ds : HasFDerivAt (Prod.snd : A × B' → B') (ContinuousLinearMap.snd ℝ A B') x := hasFDerivAt_snd
  have all := df.prodMk ((d.hasFDerivAt.comp x ds.fst).prodMk ds.snd)
  refine epiFromGaugeDerivative all ?_
  rintro ⟨m,t,dir⟩
  obtain ⟨k,hk⟩ := epi t
  exact ⟨(m,k,dir),Prod.ext rfl (Prod.ext hk rfl)⟩

/-- The structural map before choosing any bases of the initial
compression kernel or of the held space. -/
def jointMaterialSchurInput (F : Q×B → Slope K H × V)
    (x : Source (Q := Q) (B := B) («D» := «D») (K := K)) :=
  gaugeLift (gaugeInputs F x)

theorem jointMaterialSchurInput_smooth (F : Q×B → Slope K H × V) (x : Source (Q := Q) (B := B) («D» := «D») (K := K))
    (d : ContDiffAt ℝ ∞ F (x.1.1,x.2.1)) : ContDiffAt ℝ ∞ (jointMaterialSchurInput («D» := «D») F) x :=
  gaugeLift_smooth.contDiffAt.comp x (gaugeInputs_smoothAt F x d)

theorem jointMaterialSchurInput_submersion (F : Q×B → Slope K H × V)
    (x : Source (Q := Q) (B := B) («D» := «D») (K := K))
    (d : ContDiffAt ℝ ∞ F (x.1.1,x.2.1)) (epi : Surjective (fderiv ℝ (fun q => F (q,x.2.1)) x.1.1))
    (hg : x.1.2.IsInvertible) : Surjective (fderiv ℝ (jointMaterialSchurInput («D» := «D») F) x) := by
  have d₀ := (gaugeInputs_smoothAt F x d).differentiableAt (by simp)
  have d₁ := (gaugeLift_smooth (B := B) (V := V) (K := K) (H := H) («D» := «D»)).differentiable (by simp) (gaugeInputs F x)
  unfold jointMaterialSchurInput
  rw [show fderiv ℝ (fun x => gaugeLift (gaugeInputs («D» := «D») F x)) x=_
    from fderiv_comp x d₁ d₀]
  exact (gaugeLift_epi (gaugeInputs F x) hg).comp (gaugeInputs_epi F x (d.differentiableAt (by simp)) epi)

private theorem jointInputInCoordinates {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (F : Q × B → Slope K H × V) (U : Set (Q × B))
    (e : Lifted (B := B) (V := V) (K := K) (H := H) («D» := «D») ≃L[ℝ] T)
    (op : IsOpen U) (sm : ContDiffOn ℝ ∞ F U)
    (sub : ∀ p ∈ U, Surjective (fderiv ℝ (fun q => F (q,p.2)) p.1)) :
    let A := {x : Source (Q := Q) (B := B) (K := K) («D» := «D») |
      (x.1.1,x.2.1) ∈ U ∧ x.1.2.IsInvertible}
    let χ := fun x => e (jointMaterialSchurInput («D» := «D») F x)
    ContDiffOn ℝ ∞ χ A ∧ ∀ x ∈ A, Surjective (fderiv ℝ χ x) := by
  intro A χ
  have point (x : Source (Q := Q) (B := B) (K := K) («D» := «D»)) (hx : x ∈ A) :
      ContDiffAt ℝ ∞ F (x.1.1,x.2.1) := sm.contDiffAt (op.mem_nhds hx.1)
  constructor
  · intro x hx
    exact (e.contDiff.contDiffAt.comp x (jointMaterialSchurInput_smooth F x (point x hx))).contDiffWithinAt
  · intro x hx
    have d := (jointMaterialSchurInput_smooth F x (point x hx)).differentiableAt (by simp)
    have df := (e.toContinuousLinearMap.hasFDerivAt.comp x d.hasFDerivAt).fderiv
    change Surjective (fderiv ℝ (e.toContinuousLinearMap ∘ jointMaterialSchurInput («D» := «D») F) x)
    rw [df]
    exact e.surjective.comp (jointMaterialSchurInput_submersion F x (point x hx) (sub _ hx.1) hx.2)

private def gaugedFrameCoordinates {L W X : Type*}
    [AddCommGroup L] [Module ℝ L] [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (G : ℕ) (e : K ≃ₗ[ℝ] L) (j : (K × H) ≃ₗ[ℝ] W) :=
  letI : FiniteDimensional ℝ L := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  letI : FiniteDimensional ℝ W := FiniteDimensional.of_surjective j.toLinearMap j.surjective
  let toAlg := (LinearMap.toContinuousLinearMap :
    (K →ₗ[ℝ] K × H) ≃ₗ[ℝ] (K →L[ℝ] K × H)).symm
  let frame := (toAlg.trans ((e.arrowCongr j).trans
    (cubicKernelCoordinatesEquiv (L →ₗ[ℝ] W)))).toContinuousLinearEquiv
  let dirs := (LinearEquiv.piCongrRight
    (fun _ : Fin G => cubicKernelCoordinatesEquiv X)).toContinuousLinearEquiv
  (ContinuousLinearEquiv.refl ℝ B).prodCongr (frame.prodCongr dirs)

private theorem gaugeCenterEq {A W : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup W] [Module ℝ W] (T : A →ₗ[ℝ] W) (U : Submodule ℝ W)
    (e : A ≃ₗ[ℝ] U) (he : ∀ x, T x = (e x : W)) :
    T.comp e.symm.toLinearMap = U.subtype :=
  LinearMap.ext fun y => (he (e.symm y)).trans
    (congrArg (fun w : U => (w : W)) (e.apply_symm_apply y))

private theorem gaugeColumnOfCoordinates {A Z W Y : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommMonoid Y] [Module ℝ Y]
    (T : A →ₗ[ℝ] Z) (e : Z ≃ₗ[ℝ] W) (F : Z →ₗ[ℝ] Y)
    (c : CubicKernelCoordinates (A →ₗ[ℝ] W))
    (hc : c = cubicKernelCoordinatesEquiv _ (e.toLinearMap.comp T)) :
    F.comp T = (F.comp e.symm.toLinearMap).comp ((cubicKernelCoordinatesEquiv _).symm c) := by
  rw [hc, LinearEquiv.symm_apply_apply]
  exact LinearMap.ext fun a => (congrArg F (e.symm_apply_apply (T a))).symm

end Gauges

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

section Patch
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

private local instance gaugeSubspaceNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Submodule ℝ X) : NormedSpace ℝ U := inferInstance

private local instance gaugeSubspaceFinite {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) : FiniteDimensional ℝ U := inferInstance

private local instance gaugeKernelSpace : NormedSpace ℝ ↥(ModelKer P) :=
  gaugeSubspaceNorm (X := ↥P.domain) (ModelKer P)

private local instance gaugeKernelFinite : FiniteDimensional ℝ ↥(ModelKer P) :=
  gaugeSubspaceFinite (X := ↥P.domain) (ModelKer P)

-- Only the graph of the raw compression is used here. The high-rank
-- exceptional-set argument for ordered tuples is independent of this chart.
private def MaterialKernelPatch.gaugeOrderedFrame (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) :
    ModelKer P →ₗ[ℝ] Forms b P s :=
  let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
  let T₀ := supportedKernelParametrization (BaseOp P) P.center_onto
    (P.compression (materialRawDecode (n := n) q,s.1))
  (P.formEquiv b s hs).toLinearMap.comp T₀.toLinearMap

private theorem MaterialKernelPatch.gaugeOrderedFrame_image (q : Parameter) (s : Point P)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let T := P.gaugeOrderedFrame b q s hq
    Injective T ∧ T.range=C₀.ker := by
  intro hs C₀ T
  constructor
  · exact (P.formEquiv b s hs).injective.comp
      (CriticalEmbedding.Phase1.kernelParametrization_leftInverse (BaseOp P) P.center_onto
        (P.compression (materialRawDecode (n := n) q,s.1))).injective
  · let T₀ := supportedKernelParametrization (P.compression P.center) P.center_onto
      (P.compression (materialRawDecode (n := n) q,s.1))
    refine (LinearMap.range_comp T₀.toLinearMap (P.formEquiv b s hs).toLinearMap).trans ?_
    exact (P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2).trans
      (P.cubicCompression_ker b q s hs imm).symm

abbrev MaterialKernelPatch.schurAugmentedSource (G : ℕ) :=
  (Parameter × (ModelKer P →L[ℝ] ModelKer P)) × (ChartSpace × (Fin G → Cov))

def MaterialKernelPatch.augmentedMark {G : ℕ} (x : P.schurAugmentedSource G) : Point P :=
  (x.2.1,(P.rawRead (x.1.1,x.2.1)).2)

def MaterialKernelPatch.augmentedDomain (G : ℕ) : Set (P.schurAugmentedSource G) :=
  {x | (x.1.1,x.2.1)∈P.rawSource ∧ x.1.2.IsInvertible}

theorem MaterialKernelPatch.augmentedDomain_open (G : ℕ) : IsOpen (P.augmentedDomain G) :=
  (P.raw_submersion.1.preimage (continuous_fst.fst.prodMk continuous_snd.fst)).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage continuous_fst.snd)

def MaterialKernelPatch.augmentedGaugeFrame {G : ℕ} (x : P.schurAugmentedSource G)
    (h : x∈P.augmentedDomain G) : ModelKer P →ₗ[ℝ] Forms b P (P.augmentedMark x) :=
  (P.gaugeOrderedFrame b x.1.1 (P.augmentedMark x) h.1).comp x.1.2.toLinearMap

private theorem MaterialKernelPatch.augmentedGaugeFrame_image {G : ℕ} (x : P.schurAugmentedSource G)
    (h : x∈P.augmentedDomain G) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) :
    let m := P.augmentedMark x
    let hs := P.within_support (materialRawDecode (n := n) x.1.1,x.2.1) h.1
    let C₀ := P.cubicCompression b x.1.1 m hs imm
    let T := P.augmentedGaugeFrame b x h
    Injective T ∧ T.range=C₀.ker := by
  intro m hs C₀ T
  obtain ⟨injective,eq⟩ := P.gaugeOrderedFrame_image b x.1.1 m h.1 imm
  obtain ⟨gauge,hg⟩ := h.2
  have sur : Surjective x.1.2 := hg ▸ gauge.surjective
  have mono : Injective x.1.2 := hg ▸ gauge.injective
  refine ⟨injective.comp mono,?_⟩
  change ((P.gaugeOrderedFrame b x.1.1 m h.1).comp x.1.2.toLinearMap).range=_
  exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr sur)).trans eq

def MaterialKernelPatch.augmentedKernelEquiv {G : ℕ} (x₀ : P.schurAugmentedSource G)
    (h₀ : x₀∈P.augmentedDomain G) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) :
    let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
    ModelKer P ≃ₗ[ℝ] (P.cubicCompression b x₀.1.1 (P.augmentedMark x₀) hs imm).ker :=
  let cert := P.augmentedGaugeFrame_image b x₀ h₀ imm
  (LinearEquiv.ofInjective (P.augmentedGaugeFrame b x₀ h₀) cert.1).trans (LinearEquiv.ofEq _ _ cert.2)

private def MaterialKernelPatch.augmentedFrameCoordinates {G : ℕ} (x₀ : P.schurAugmentedSource G)
    (h₀ : x₀∈P.augmentedDomain G) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) :=
  let s₀ := P.augmentedMark x₀
  let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
  let W := Forms b P s₀
  let C₀ := P.cubicCompression b x₀.1.1 s₀ hs imm
  let e := P.augmentedKernelEquiv b x₀ h₀ imm
  let j := (Split P).toLinearEquiv.trans (P.formEquiv b s₀ hs)
  gaugedFrameCoordinates (B := Point P) (X := Cov) (W := ↥W) (L := ↥C₀.ker) G e j

/-- Centered coordinates for the entire moving incidence. Its one
source is physical raw, gauge, material chart point, and all directions. -/
def MaterialKernelPatch.augmentedSchurReadout {G : ℕ} (x₀ : P.schurAugmentedSource G)
    (h₀ : x₀∈P.augmentedDomain G) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (x : P.schurAugmentedSource G) :=
  P.augmentedFrameCoordinates b x₀ h₀ imm (jointMaterialSchurInput P.rawRead x)

private local instance augmentedSourceModule (G : ℕ) : Module ℝ (P.schurAugmentedSource G) :=
  (inferInstance : NormedSpace ℝ (P.schurAugmentedSource G)).toModule

theorem MaterialKernelPatch.augmentedSchurReadout_regular {G : ℕ} (x₀ : P.schurAugmentedSource G)
    (h₀ : x₀∈P.augmentedDomain G) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) :
    let F := P.augmentedSchurReadout b x₀ h₀ imm
    ContDiffOn ℝ ∞ F (P.augmentedDomain G) ∧ ∀ x∈P.augmentedDomain G,Surjective (fderiv ℝ F x) := by
  intro F
  exact jointInputInCoordinates P.rawRead P.rawSource (P.augmentedFrameCoordinates b x₀ h₀ imm)
    P.raw_submersion.1 P.raw_submersion.2.1 P.raw_submersion.2.2

theorem MaterialKernelPatch.augmentedSchurReadout_center {G : ℕ} (x₀ : P.schurAugmentedSource G)
    (h₀ : x₀∈P.augmentedDomain G) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) :
    let s₀ := P.augmentedMark x₀
    let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
    let C₀ := P.cubicCompression b x₀.1.1 s₀ hs imm
    P.augmentedSchurReadout b x₀ h₀ imm x₀=(s₀,cubicKernelCoordinatesEquiv _ C₀.ker.subtype,
      fun i => cubicKernelCoordinatesEquiv Cov (x₀.2.2 i)) := by
  intro s₀ hs C₀
  let e := P.augmentedKernelEquiv b x₀ h₀ imm
  have same := gaugeCenterEq (W := ↥(Forms b P s₀))
    (P.augmentedGaugeFrame b x₀ h₀) C₀.ker e (fun _ => rfl)
  exact Prod.ext rfl (Prod.ext (congrArg (cubicKernelCoordinatesEquiv _) same) rfl)

/-- Express the physical gauged frame at every nearby source point in
the single initial-kernel basis. The embedding of held forms is the
one produced directly by the actual material pencil. -/
theorem MaterialKernelPatch.augmentedSchurReadout_column {G : ℕ} (x₀ : P.schurAugmentedSource G)
    (h₀ : x₀∈P.augmentedDomain G) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z))
    (x : P.schurAugmentedSource G) (hx : x∈P.augmentedDomain G) :
    let s₀ := P.augmentedMark x₀
    let m := P.augmentedMark x
    let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
    let e := P.augmentedKernelEquiv b x₀ h₀ imm
    let χ := P.augmentedSchurReadout b x₀ h₀ imm
    (Forms b P m).subtype.comp ((P.augmentedGaugeFrame b x hx).comp e.symm.toLinearMap)=
      (P.movingSchurEmbedding b s₀ hs m).comp ((cubicKernelCoordinatesEquiv _).symm (χ x).2.1) := by
  intro s₀ m hs e χ
  let W := Forms b P s₀
  let C₀ := P.cubicCompression b x₀.1.1 s₀ hs imm
  let lifted := liftedKernelGraphFrame (P.rawRead (x.1.1,x.2.1)).1 x.1.2
  let T := ((Split P).toLinearEquiv.toLinearMap.comp lifted.toLinearMap).comp e.symm.toLinearMap
  exact gaugeColumnOfCoordinates (A := ↥C₀.ker) (W := ↥W) (Z := ↥P.domain)
    T (P.formEquiv b s₀ hs) (P.materialForm b m) (χ x).2.1 rfl

end Patch

#print axioms jointMaterialSchurInput_submersion
#print axioms MaterialKernelPatch.augmentedSchurReadout_regular
#print axioms MaterialKernelPatch.augmentedSchurReadout_center
#print axioms MaterialKernelPatch.augmentedSchurReadout_column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
