import CriticalEmbedding.Coefficients.NativeMarkedSchurCharts
import CriticalEmbedding.SignedPencils.P03.RawSchurGraphElection
import CriticalEmbedding.Coefficients.NativeDiscriminantSlice
import CriticalEmbedding.Coefficients.NativeRegularCubicPencil
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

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

private theorem gaugeReadBack {L W : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (m : L →ₗ[ℝ] W) :
    (cubicKernelCoordinatesEquiv (L →ₗ[ℝ] W)).symm (cubicKernelCoordinatesEquiv _ m) = m :=
  (cubicKernelCoordinatesEquiv (L →ₗ[ℝ] W)).symm_apply_apply m

private abbrev sourceGaugeModule (g : ℕ) :
    Module ℝ ((Q × (K →L[ℝ] K)) × (B × (Fin g → V))) := inferInstance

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

private local instance gauged_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb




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
private local instance gauged_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f




local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)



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

private local instance gauged_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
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

private local instance sourceModule (G : ℕ) : Module ℝ (P.schurAugmentedSource G) :=
  sourceGaugeModule (Q := Parameter) (K := ↥(ModelKer P)) (B := ChartSpace) (V := Cov) G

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
  let j := (Split P).toLinearEquiv.trans (P.formEquiv b s₀ hs)
  let lifted := liftedKernelGraphFrame (P.rawRead (x.1.1,x.2.1)).1 x.1.2
  let C₀ := P.cubicCompression b x₀.1.1 s₀ hs imm
  let F := (j.toLinearMap.comp lifted.toLinearMap).comp e.symm.toLinearMap
  have dec := gaugeReadBack (L := ↥C₀.ker) (W := ↥(Forms b P s₀)) F
  refine Eq.trans ?_ (congrArg (fun R : C₀.ker →ₗ[ℝ] Forms b P s₀ => (P.movingSchurEmbedding b s₀ hs m).comp R) dec.symm)
  apply LinearMap.ext
  intro a
  let t := (Split P) (lifted (e.symm a))
  exact congrArg (P.materialForm b m) ((P.formEquiv b s₀ hs).symm_apply_apply t).symm

end Patch

#print axioms jointMaterialSchurInput_submersion
#print axioms MaterialKernelPatch.augmentedSchurReadout_regular
#print axioms MaterialKernelPatch.augmentedSchurReadout_center
#print axioms MaterialKernelPatch.augmentedSchurReadout_column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Groups

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance groupHeldAdd : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

/-- The two costs of the independent left bases and right readings. -/
theorem signed_material_group_fees {n : ℕ} (tail : 1000000000000≤n) :
    96*(n/(17*96))+n<(n/9-1-96*96)+97*n/100 ∧
    2*(n/(17*96))+13603*(Nat.sqrt n+1)<n/9-1-96*96 := by
  have ht : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hs : 1000000*Nat.sqrt n≤n :=
    (Nat.mul_le_mul_right (Nat.sqrt n) ht).trans (by simpa only [pow_two] using Nat.sqrt_le' n)
  omega

def signedCubicGroups (hC : Surjective C) (τ : C.ker) (sign : ℝ) (S : Set X) (β : J → X)
    (mask : J → ℝ) (n : ℕ) : Prop :=
  ∃ (Q : ExactSignedProjectiveSheet W C τ sign S 96) (I : Type u) (_ : Countable I)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U I),
    Q.d=n/9-1-96*96 ∧
    ∃ v : Fin (n/(17*96)) → SignedGroupMark W C τ sign (Z.goodPart S) β mask 96,
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 96 => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 2 => (v z.1).reading hC z.2)
end Groups
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

/-! For each elected group, retain an actual parameter on the analytic
exact-corank sheet. Its two Schur submersions then hold at the selected
direction itself, along the normalized plane and along the registered
material directions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance regularSheetFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

/-- The marked vectors still carry their full original cubic columns
and independent readings. The stored parameter of each vector connects
those algebraic witnesses to the genuine differential on the common
analytic sheet. -/
structure RegularSignedGroupFamily (hC : Surjective C) (τ : C.ker) (sign : ℝ)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (β : J → X) (mask : J → ℝ) (n : ℕ) where
  sheet : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) 96
  dim : sheet.d=n/9-1-96*96
  analytic : AnalyticOnNhd ℝ sheet.φ sheet.U
  projective : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (sheet.φ y))
  registered : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W P C (sheet.φ y))
  Index : Type u
  countable : Countable Index
  bad : IntrinsicCubicBadCharts W C β mask sheet.φ sheet.U Index
  mark : Fin (n/(17*96)) → SignedGroupMark W C τ sign (bad.goodPart (univ∩(«D»:Set X)∩{u | pivot.read u=1})) β mask 96
  parameter : Fin (n/(17*96)) → Fin sheet.d → ℝ
  inside : ∀ j,parameter j ∈ sheet.U
  at_parameter : ∀ j,sheet.φ (parameter j)=(mark j).u
  left_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 96 => (mark i.1).leftVector i.2)
  weak_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 2 => (mark i.1).reading hC i.2)

variable {W C}

theorem RegularSignedGroupFamily.to_signed {hC : Surjective C} {τ : C.ker} {sign : ℝ}
    {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) :
    signedCubicGroups W C hC τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) β mask n :=
  ⟨F.sheet,F.Index,F.countable,F.bad,F.dim,F.mark,F.left_independent,F.weak_independent⟩

/-- Both normal maps are onto at exactly the directions whose cubic
columns and weak readings are kept. -/
theorem RegularSignedGroupFamily.at_mark {hC : Surjective C} {τ : C.ker} {sign : ℝ}
    {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) (j : Fin (n/(17*96))) :
    finrank ℝ (rightAt W C (F.mark j).u)=96 ∧
    Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (F.mark j).u) ∧
    Surjective (intrinsicTerminalSchur W P C (F.mark j).u) := by
  rw [←F.at_parameter j]
  exact ⟨F.sheet.rightDimension _ (F.inside j),F.projective _ (F.inside j),F.registered _ (F.inside j)⟩

private def sheetOnItsImage {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    (Q : ExactSignedProjectiveSheet W C τ sign S r) :
    ExactSignedProjectiveSheet W C τ sign (Q.φ '' Q.U) r :=
  { d := Q.d
    φ := Q.φ
    read := Q.read
    offset := Q.offset
    ell := Q.ell
    U := Q.U
    openU := Q.openU
    nonemptyU := Q.nonemptyU
    smooth := Q.smooth
    read_eq := Q.read_eq
    normalized := Q.normalized
    onSheet := fun y hy => ⟨y,hy,rfl⟩
    signed := Q.signed
    rightDimension := Q.rightDimension }

private def forgetImage {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    {β : J → X} {mask : J → ℝ} {ChartIdx : Type u} (Q : ExactSignedProjectiveSheet W C τ sign S r)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (v : SignedGroupMark W C τ sign (Z.goodPart (Q.φ '' Q.U)) β mask r) :
    SignedGroupMark W C τ sign (Z.goodPart S) β mask r :=
  { u := v.u
    onSheet := by
      obtain ⟨y,hy,eq⟩ := v.onSheet.1
      have mem : v.u ∈ S := by
        rw [← eq]
        exact Q.onSheet y hy
      exact ⟨mem, v.onSheet.2⟩
    signed := v.signed
    leftBasis := v.leftBasis
    rightPair := v.rightPair
    cubic := v.cubic }

/-- Elect in the image of the chart, then retain a preimage of each
mark. Enlarging the sheet back to S leaves both families unchanged. -/
private theorem regularMarksOnImage {τ : C.ker} {sign : ℝ} {S : Set X} {r G : ℕ}
    {β : J → X} {mask : J → ℝ} {ChartIdx : Type u} (hC : Surjective C)
    (Q : ExactSignedProjectiveSheet W C τ sign S r)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (step : SignedGroupStep W C hC τ sign (Z.goodPart (Q.φ '' Q.U)) β mask r G) :
    ∃ (v : Fin G → SignedGroupMark W C τ sign (Z.goodPart S) β mask r)
      (y : Fin G → Fin Q.d → ℝ),
      (∀ i, y i ∈ Q.U) ∧ (∀ i, Q.φ (y i) = (v i).u) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin 2 => (v z.1).reading hC z.2) := by
  obtain ⟨v,hleft,hweak⟩ := exists_independent_signed_groups W C hC τ sign
    (Z.goodPart (Q.φ '' Q.U)) β mask r G step
  have param (i : Fin G) : ∃ y ∈ Q.U, Q.φ y = (v i).u := (v i).onSheet.1
  choose y hy hit using param
  exact ⟨fun i => forgetImage Q Z (v i), y, hy, hit, hleft, hweak⟩

/-- On an exact sheet with both regularity properties, pay the two
independence bounds and elect all marks in the image of this sheet. -/
private theorem regularOnExactSheet {n : ℕ} (hC : Surjective C)
    (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ) (τ : C.ker) (sign : ℝ)
    (pivot : CubicWitnessPivot X ℝ) («D» : Submodule ℝ X)
    (Q : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{x | pivot.read x=1}) 96)
    (qd : Q.d=n/9-1-96*96) (an : AnalyticOnNhd ℝ Q.φ Q.U)
    (proj : ∀ y∈Q.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (Q.φ y)))
    (reg : ∀ y∈Q.U,Surjective (intrinsicTerminalSchur W P C (Q.φ y)))
    (ChartIdx : Type u) (c : Countable ChartIdx)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (tail : 1000000000000≤n) (hn : finrank ℝ X=n)
    (dimW : finrank ℝ W=2*n-1) (square : finrank ℝ C.ker=n)
    (symm : ∀ Q : W,∀ v w : X,Q.val v w=Q.val w v)
    (double : ∀ v w : X,LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w)≤13603*(Nat.sqrt n+1))
    (minrank : ∀ Q : C.ker,Q≠0 → 97*n/100≤finrank ℝ (kernelForm W C Q).range) :
    Nonempty (RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) := by
  letI : Countable ChartIdx := c
  let Q' := sheetOnItsImage Q
  have imageDim : Q'.d = n/9-1-96*96 := qd
  have stressDim : finrank ℝ W = 2*finrank ℝ X-1 := by
    rw [hn]
    exact dimW
  obtain ⟨left,weak⟩ := signed_material_group_fees tail
  have leftFee : 96*(n/(17*96)) + finrank ℝ X < Q'.d + 97*n/100 := by
    rw [imageDim, hn]
    exact left
  have weakFee : 2*(n/(17*96)) + 13603*(Nat.sqrt n+1) < Q'.d := by
    rw [imageDim]
    exact weak
  have step : SignedGroupStep W C hC τ sign (Z.goodPart (Q.φ '' Q.U)) β mask 96 (n/(17*96)) :=
    signedGroupStep_outside_cubic_bad_charts («ι» := ChartIdx) W C hC τ sign (Q.φ '' Q.U) β mask 96
      (97*n/100) (n/(17*96)) (13603*(Nat.sqrt n+1)) Q' Z
      stressDim (square.trans hn.symm) symm (by decide) minrank double leftFee weakFee
  obtain ⟨v,y,hy,hit,hleft,hweak⟩ :=
    regularMarksOnImage (G := n/(17*96)) hC Q Z step
  exact ⟨{
    sheet := Q
    dim := qd
    analytic := an
    projective := proj
    registered := reg
    Index := ChartIdx
    countable := c
    bad := Z
    mark := v
    parameter := y
    inside := hy
    at_parameter := hit
    left_independent := hleft
    weak_independent := hweak
  }⟩
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! Continuation at the elected projective covectors with the material
parameter kept fixed by the normal chart. The free direction variables
pay for the Schur block, so the nearby parameter itself can be prescribed. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

section MarkedSection

variable {Z H N : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- A regular equation whose derivative is already onto in the second
variable allows the first variable to take every nearby value. The
lift takes the exact specified value at the center. -/
theorem continue_at_fixed_mark (F : Z×H → N) (U : Set (Z×H)) (op : IsOpen U) (z : Z)
    (here : (z,0)∈U) (smooth : ContDiffOn ℝ ∞ F U) (zero : F (z,0)=0)
    (onto : Surjective (fderiv ℝ (fun h : H => F (z,h)) 0)) :
    ∃ (V : Set Z) (lift : Z → H),IsOpen V ∧ z∈V ∧ lift z=0 ∧ ContDiffOn ℝ ∞ lift V ∧
      ∀ w∈V,(w,lift w)∈U ∧ F (w,lift w)=0 := by
  let center : Z×H := (z,0)
  let G (t : Z×H) := (t.1-z,F t)
  let «D» := fderiv ℝ F center
  let Fst := ContinuousLinearMap.fst ℝ Z H
  have sm := smooth.contDiffAt (op.mem_nhds here)
  have dF : HasFDerivAt F «D» center := (sm.differentiableAt (by simp)).hasFDerivAt
  let includeH (h : H) := (z,h)
  have inc : HasFDerivAt includeH (ContinuousLinearMap.inr ℝ Z H) (0:H) :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0:H)
  have dAt : HasFDerivAt F «D» (includeH 0) := dF
  have fixedDeriv : fderiv ℝ (fun h : H => F (z,h)) 0=«D».comp (ContinuousLinearMap.inr ℝ Z H) :=
    (dAt.comp (0:H) inc).fderiv
  have derivG : fderiv ℝ G center=Fst.prod «D» := by
    have fstDeriv : HasFDerivAt (fun t : Z×H => t.1) Fst center := Fst.hasFDerivAt
    have lhs : HasFDerivAt (fun t : Z×H => t.1-z) Fst center := fstDeriv.sub_const z
    exact (lhs.prodMk dF).fderiv
  have epi : Surjective (fderiv ℝ G center) := by
    rw [derivG]
    rintro ⟨b,v⟩
    obtain ⟨h,hh⟩ := onto (v-«D» (b,0))
    rw [fixedDeriv] at hh
    have eq : «D» (0,h)=v-«D» (b,0) := hh
    refine ⟨(b,h),Prod.ext rfl ?_⟩
    change «D» (b,h)=v
    have sum : (b,h)=(b,0)+(0,h) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [sum,map_add,eq,add_comm,sub_add_cancel]
  have sG : ContDiffOn ℝ ∞ G U :=
    (contDiff_fst.contDiffOn.sub contDiffOn_const).prodMk smooth
  have atG : G center=0 := Prod.ext (sub_self z) zero
  obtain ⟨coord⟩ := ClosedIncidence.residualCoordinates G center U op here sG atG epi
  let probe (w : Z) : (fderiv ℝ G center).toLinearMap.ker × (Z×N) := (0,(w-z,0))
  have sp : ContDiff ℝ ∞ probe := contDiff_const.prodMk ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  let V := probe ⁻¹' coord.chart.target
  have hV : IsOpen V := coord.chart.open_target.preimage sp.continuous
  have origin : probe z=coord.chart center := by rw [coord.at_center]; simp [probe]
  have hz : z∈V := by
    change probe z ∈ coord.chart.target
    rw [origin]
    exact coord.chart.map_source coord.center
  let T (w : Z) := coord.chart.symm (probe w)
  have hit (w) (hw : w∈V) : T w∈U ∧ G (T w)=(w-z,0) := by
    have mem : probe w ∈ coord.chart.target := hw
    refine ⟨coord.source_le (coord.chart.map_target mem),?_⟩
    exact (coord.normal_coordinate (T w)).symm.trans (congrArg Prod.snd (coord.chart.right_inv mem))
  have fixed (w) (hw : w∈V) : (T w).1=w := by
    have eq : (T w).1-z = w-z := congrArg Prod.fst (hit w hw).2
    simpa only [sub_add_cancel] using congrArg (fun x : Z => x+z) eq
  have atCenter : T z=center := by
    change coord.chart.symm (probe z)=center
    rw [origin,coord.chart.left_inv coord.center]
  have sT : ContDiffOn ℝ ∞ T V :=
    coord.from_smooth.comp sp.contDiffOn (fun _ hw => hw)
  refine ⟨V,fun w => (T w).2,hV,hz,congrArg Prod.snd atCenter,sT.snd,?_⟩
  intro w hw
  have rep : (w,(T w).2)=T w := Prod.ext (fixed w hw).symm rfl
  rw [rep]
  exact ⟨(hit w hw).1,congrArg Prod.snd (hit w hw).2⟩

end MarkedSection

private theorem schurSectionChainRule {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Y) (g : Y → Z) (x : X) (df : X →L[ℝ] Y) (dg : Y →L[ℝ] Z)
    (hg : HasFDerivAt g dg (f x)) (hf : HasFDerivAt f df x) :
    HasFDerivAt (fun t => g (f t)) (dg.comp df) x :=
  hg.comp x hf

section Operator

variable {Z H X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The actual continued operator has the original nullity. The pivot
is kept invertible for the subsequent continuation of each elected
right vector by its kernel graph. -/
theorem continue_original_operator (A : Z×H → X →L[ℝ] Y) (z : Z)
    (U : Set (Z×H)) (op : IsOpen U) (here : (z,0)∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (onto : Surjective ((rankQNormalBlock (A (z,0))).comp (fderiv ℝ (fun h : H => A (z,h)) 0))) :
    let B := A (z,0)
    ∃ (V : Set Z) (lift : Z → H),IsOpen V ∧ z∈V ∧ lift z=0 ∧ ContDiffOn ℝ ∞ lift V ∧
      ∀ w∈V,(w,lift w)∈U ∧ (rankQBlockA B (A (w,lift w))).IsInvertible ∧
        rankQSchur B (A (w,lift w))=0 ∧ finrank ℝ (A (w,lift w)).ker=finrank ℝ B.ker := by
  intro B
  let S := {T : X →L[ℝ] Y | (rankQBlockA B T).IsInvertible}
  have openS : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (rankQBlockA_contDiff B).continuous
  let O := U ∩ A ⁻¹' S
  have opO : IsOpen O := smooth.continuousOn.isOpen_inter_preimage op openS
  have pivot : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have base : (z,0)∈O := ⟨here,pivot⟩
  let F (t : Z×H) := rankQSchur B (A t)
  have sF : ContDiffOn ℝ ∞ F O := by
    intro t ht
    have sSchur : ContDiffAt ℝ ∞ (rankQSchur B) (A t) :=
      (analyticAt_rankQSchur B (A t) ht.2).contDiffAt
    exact (sSchur.comp t (smooth.contDiffAt (op.mem_nhds ht.1))).contDiffWithinAt
  have zero : F (z,0)=0 := schur_zero_of_same_kernel_finrank B B pivot rfl
  let includeH (h : H) := (z,h)
  have inc : HasFDerivAt includeH (ContinuousLinearMap.inr ℝ Z H) (0:H) :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0:H)
  have dA : HasFDerivAt A (fderiv ℝ A (z,0)) (includeH 0) :=
    ((smooth.contDiffAt (op.mem_nhds here)).differentiableAt (by simp)).hasFDerivAt
  have fixed : DifferentiableAt ℝ (fun h : H => A (z,h)) 0 :=
    (dA.comp (0:H) inc).differentiableAt
  let slice (h : H) := A (z,h)
  have dSlice : HasFDerivAt slice (fderiv ℝ slice 0) 0 := fixed.hasFDerivAt
  have dAt : HasFDerivAt (rankQSchur B) (rankQNormalBlock B) (slice 0) :=
    rankQSchur_hasFDerivAt_self B
  have diff : fderiv ℝ (fun h : H => F (z,h)) 0=
      (rankQNormalBlock B).comp (fderiv ℝ (fun h : H => A (z,h)) 0) :=
    (schurSectionChainRule (X := H) (Y := X →L[ℝ] Y) (Z := B.ker →L[ℝ] B.rangeᗮ)
      slice (rankQSchur B) (0:H) (fderiv ℝ slice 0)
      (rankQNormalBlock B) dAt dSlice).fderiv
  have ontoF : Surjective (fderiv ℝ (fun h : H => F (z,h)) 0) := by
    rw [diff]
    exact onto
  obtain ⟨V,lift,oV,hz,center,sm,stays⟩ := continue_at_fixed_mark F O opO z base sF zero ontoF
  refine ⟨V,lift,oV,hz,center,sm,?_⟩
  intro w hw
  obtain ⟨⟨inside,piv⟩,atZero⟩ := stays w hw
  change rankQSchur B (A (w,lift w))=0 at atZero
  have full : (rankQSchur B (A (w,lift w))).ker = ⊤ := by
    apply top_unique
    intro b _
    change rankQSchur B (A (w,lift w)) b = 0
    rw [atZero, zero_apply]
  refine ⟨inside,piv,atZero,?_⟩
  rw [← (rankQSchurKernelEquiv B (A (w,lift w)) piv).finrank_eq, full, finrank_top]

/-- Carry the two prescribed kernel vectors on the operator chart.
Transport the value and derivative before introducing the kernel graph. -/
private theorem continue_operator_pair (A : Z×H → X →L[ℝ] Y) (z : Z)
    (U : Set (Z×H)) (op : IsOpen U) (here : (z,0)∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (B : X →L[ℝ] Y) (L : H →L[ℝ] (X →L[ℝ] Y))
    (center : A (z,0)=B) (jac : fderiv ℝ (fun h : H => A (z,h)) 0=L)
    (onto : Surjective ((rankQNormalBlock B).comp L)) (pair : Fin 2 → B.ker) :
    ∃ (V : Set Z) (lift : Z → H) (v : Z → Fin 2 → X),
      IsOpen V ∧ z∈V ∧ lift z=0 ∧ ContDiffOn ℝ ∞ lift V ∧
      (∀ i,v z i=(pair i).val) ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,(w,lift w)∈U ∧ finrank ℝ (A (w,lift w)).ker=finrank ℝ B.ker ∧
        ∀ i,v w i∈(A (w,lift w)).ker := by
  subst L
  subst B
  let B₀ := A (z,0)
  obtain ⟨V,lift,ov,zV,lz,sm,stays⟩ := continue_original_operator A z U op here smooth onto
  let family (w : Z) := A (w,lift w)
  have familySmooth : ContDiffOn ℝ ∞ family V :=
    smooth.comp (contDiff_id.contDiffOn.prodMk sm) (fun w hw => (stays w hw).1)
  let v (w : Z) (i : Fin 2) := rankQKernelGraph B₀ (family w) (pair i)
  have fz : family z=B₀ := congrArg (fun h : H => A (z,h)) lz
  have vz (i : Fin 2) : v z i=(pair i).val := by
    change rankQKernelGraph B₀ (family z) (pair i)=_
    rw [fz]
    exact (kernelGraph_continues_on_equal_rank B₀ (pair i)).1
  have sv (i : Fin 2) : ContDiffOn ℝ ∞ (fun w => v w i) V := by
    intro w hw
    have graph : ContDiffAt ℝ ∞ (fun T => rankQKernelGraph B₀ T (pair i)) (family w) :=
      (original_kernel_graph_analytic B₀ (family w) (stays w hw).2.1 (pair i)).contDiffAt
    exact (graph.comp w (familySmooth.contDiffAt (ov.mem_nhds hw))).contDiffWithinAt
  refine ⟨V,lift,v,ov,zV,lz,sm,vz,sv,?_⟩
  intro w hw
  obtain ⟨inside,piv,zero,same⟩ := stays w hw
  refine ⟨inside,same,?_⟩
  intro i
  apply (rankQKernelGraph_mem_ker_iff B₀ (A (w,lift w)) piv (pair i)).mpr
  rw [zero, zero_apply]

/-- Lift a normalized direction, keeping the prescribed original pair
in the kernel. Only the restriction to the normalized plane enters the
derivative of the Schur block. -/
private theorem continue_normalized_pair (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (pencil : X →L[ℝ] (X →L[ℝ] Y)) (z : Z) (U : Set Z) (openU : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=pencil)
    («D» : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (x : X)
    (dx : x∈«D») (px : pivot.read x=1)
    (R : Submodule ℝ X) (rk : (pencil x).ker=R) (pair : Fin 2 → R) (baseRank : finrank ℝ R=96)
    (normal : Surjective ((rankQNormalBlock (pencil x)).comp
      (pencil.comp («D»⊓pivot.read.ker).subtypeL)))
    (guard : Set (Z×X)) (openGuard : IsOpen guard) (admitted : (z,x)∈guard) :
    ∃ (V : Set Z) (u : Z → X) (v : Z → Fin 2 → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      u z=x ∧ (∀ i,v z i=(pair i).val) ∧ ContDiffOn ℝ ∞ u V ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,(w,u w)∈guard ∧ u w∈«D» ∧ pivot.read (u w)=1 ∧ finrank ℝ (A w (u w)).ker=96 ∧
        ∀ i,v w i∈(A w (u w)).ker := by
  subst R
  let H := «D»⊓pivot.read.ker
  let shifted (h : H) := x+(h:X)
  let coord (t : Z×H) := (t.1,shifted t.2)
  have sx : ContDiff ℝ ∞ shifted := contDiff_const.add H.subtypeL.contDiff
  have sc : ContDiff ℝ ∞ coord := contDiff_fst.prodMk (sx.comp contDiff_snd)
  let O := (U×ˢ(univ:Set H))∩coord ⁻¹' guard
  have op : IsOpen O := (openU.prod isOpen_univ).inter (openGuard.preimage sc.continuous)
  have shiftZero : shifted 0=x := by simp only [shifted,Submodule.coe_zero,add_zero]
  have here : (z,0)∈O := by
    refine ⟨⟨hz,mem_univ _⟩,?_⟩
    change (z,shifted 0) ∈ guard
    rw [shiftZero]
    exact admitted
  let operator (t : Z×H) := A t.1 (shifted t.2)
  have sa : ContDiffOn ℝ ∞ (fun t : Z×H => A t.1) O :=
    smooth.comp contDiff_fst.contDiffOn (fun _ ht => ht.1.1)
  have sop : ContDiffOn ℝ ∞ operator O := sa.clm_apply sc.snd.contDiffOn
  have center : operator (z,0)=pencil x := by
    change A z (shifted 0)=pencil x
    rw [shiftZero,atCenter]
  have dshift : HasFDerivAt shifted H.subtypeL (0:H) := H.subtypeL.hasFDerivAt.const_add x
  have dA : HasFDerivAt (A z) (A z) (shifted 0) := (A z).hasFDerivAt
  have jac : fderiv ℝ (fun h : H => operator (z,h)) 0=(A z).comp H.subtypeL :=
    (schurSectionChainRule (X := ↥H) (Y := X) (Z := X →L[ℝ] Y)
      shifted (A z) (0:H) H.subtypeL (A z) dA dshift).fderiv
  have jacOp : fderiv ℝ (fun h : H => operator (z,h)) 0=pencil.comp H.subtypeL :=
    jac.trans (congrArg (fun L : X →L[ℝ] (X →L[ℝ] Y) => L.comp H.subtypeL) atCenter)
  let B := pencil x
  obtain ⟨V,lift,v,ov,zV,lz,sm,vz,sv,stays⟩ :=
    continue_operator_pair operator z O op here sop B (pencil.comp H.subtypeL) center jacOp normal pair
  let u (w : Z) := shifted (lift w)
  have su : ContDiffOn ℝ ∞ u V := sx.comp_contDiffOn sm
  have sub : V⊆U := fun w hw => (stays w hw).1.1.1
  have uz : u z=x := (congrArg shifted lz).trans shiftZero
  refine ⟨V,u,v,ov,zV,sub,uz,vz,su,sv,?_⟩
  intro w hw
  refine ⟨(stays w hw).1.2,«D».add_mem dx (lift w).property.1,?_,?_,?_⟩
  · change pivot.read (x+(lift w:X))=1
    rw [map_add,px,show pivot.read (lift w:X)=0 from (lift w).property.2,add_zero]
  · exact (stays w hw).2.1.trans baseRank
  · exact (stays w hw).2.2

end Operator

section SignedDirections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance continueFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "Op" => originalDirectionOperator W C
local notation "G" n:arg => Fin (n/(17*96))

variable {hC : Surjective C} {τ : C.ker} {sign : ℝ} {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ}
  {β : J → X} {mask : J → ℝ} {n : ℕ}

/-- Continue a previously chosen member of the finite family. The two
right vectors are the original two at the center. The guard can include
any open conditions on the material mark and the covector. -/
theorem RegularSignedGroupFamily.continue_mark
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X) (j : G n)
    (A : Z → X →L[ℝ] (X →L[ℝ] Y)) (z : Z) (U : Set Z) (openU : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op)
    (guard : Set (Z×X)) (openGuard : IsOpen guard) (admitted : (z,(F.mark j).u)∈guard) :
    ∃ (V : Set Z) (u : Z → X) (v : Z → Fin 2 → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      u z=(F.mark j).u ∧ (∀ i,v z i=((F.mark j).rightPair i).val) ∧ ContDiffOn ℝ ∞ u V ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,(w,u w)∈guard ∧ u w∈«D» ∧ pivot.read (u w)=1 ∧ finrank ℝ (A w (u w)).ker=96 ∧
        ∀ i,v w i∈(A w (u w)).ker := by
  have facts := RegularSignedGroupFamily.at_mark (W := W) (C := C) F j
  exact continue_normalized_pair (X := X) («Y» := Y) (Z := Z) A (Op) z U openU hz smooth atCenter
    «D» pivot (F.mark j).u (F.mark j).onSheet.1.1.2 (F.mark j).onSheet.1.2
    (rightAt W C (F.mark j).u) (originalDirectionOperator_ker W C (F.mark j).u)
    (F.mark j).rightPair facts.1
    ((original_schur_normal_onto_iff W C square («D»⊓pivot.read.ker) (F.mark j).u).mpr facts.2.1)
    guard openGuard admitted

/-- Every finite group is continued on one neighborhood of the
specified parameter. Each has its own directions inside the common
elected plane and its own open guard. -/
theorem RegularSignedGroupFamily.continue_all
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X)
    (A : Z → X →L[ℝ] (X →L[ℝ] Y)) (z : Z) (U : Set Z) (openU : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op)
    (guard : G n → Set (Z×X)) (openGuard : ∀ j,IsOpen (guard j)) (admitted : ∀ j,(z,(F.mark j).u)∈guard j) :
    ∃ (V : Set Z) (u : G n → Z → X) (v : G n → Z → Fin 2 → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      ∀ j,u j z=(F.mark j).u ∧ (∀ i,v j z i=((F.mark j).rightPair i).val) ∧ ContDiffOn ℝ ∞ (u j) V ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v j w i) V) ∧
      ∀ w∈V,(w,u j w)∈guard j ∧ u j w∈«D» ∧ pivot.read (u j w)=1 ∧ finrank ℝ (A w (u j w)).ker=96 ∧
        ∀ i,v j w i∈(A w (u j w)).ker := by
  choose V u v op base inside init pair sm sp stays using
    fun j : G n => RegularSignedGroupFamily.continue_mark (W := W) (C := C) F square j
      A z U openU hz smooth atCenter (guard j) (openGuard j) (admitted j)
  let O := U∩⋂ j,V j
  have sub (j : G n) : O⊆V j := fun _ hx => mem_iInter.mp hx.2 j
  refine ⟨O,u,v,openU.inter (isOpen_iInter_of_finite op),⟨hz,mem_iInter.mpr base⟩,inter_subset_left,?_⟩
  exact fun j => ⟨init j,pair j,(sm j).mono (sub j),fun i => (sp j i).mono (sub j),fun w hw => stays j w (sub j hw)⟩

end SignedDirections

#print axioms continue_at_fixed_mark
#print axioms continue_original_operator
#print axioms RegularSignedGroupFamily.continue_mark
#print axioms RegularSignedGroupFamily.continue_all

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

/-! The varying pencil is expressed in the dual coordinates of the
original compressed kernel at the marked center. At every other
material point the resulting operator has exactly the physical right
kernel there. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

set_option synthInstance.maxSize 4096

private local instance materialScalarFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance materialScalarFormFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

section PackedPencil

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

local notation "ScalarForm" => LinearMap.BilinForm ℝ X
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)

private def directionOfFrame (F : K →ₗ[ℝ] ScalarForm) : X →L[ℝ] (X →L[ℝ] Out) :=
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  let A : X →ₗ[ℝ] (X →L[ℝ] Out) :=
    { toFun := fun u => (enc.toLinearMap.comp (F.flip u).flip).toContinuousLinearMap
      map_add' := fun u v => by
        apply ContinuousLinearMap.ext
        intro w
        have h : (F.flip (u + v)).flip w = (F.flip u).flip w + (F.flip v).flip w := by
          apply LinearMap.ext
          intro t
          exact DFunLike.congr_fun ((F t).map_add u v) w
        exact (congrArg enc h).trans (enc.map_add _ _)
      map_smul' := fun r u => by
        apply ContinuousLinearMap.ext
        intro w
        have h : (F.flip (r • u)).flip w = r • (F.flip u).flip w := by
          apply LinearMap.ext
          intro t
          exact DFunLike.congr_fun ((F t).map_smul r u) w
        exact (congrArg enc h).trans (enc.map_smul r _) }
  A.toContinuousLinearMap

private def frameCoordinateReader {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →ₗ[ℝ] B) :
    CubicKernelCoordinates A →L[ℝ] B :=
  let L : CubicKernelCoordinates A →ₗ[ℝ] B := f.comp (cubicKernelCoordinatesEquiv A).symm.toLinearMap
  L.toContinuousLinearMap

private def frameDirectionReader :
    CubicKernelCoordinates (K →ₗ[ℝ] ScalarForm) →L[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  let raw : (K →ₗ[ℝ] ScalarForm) →ₗ[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
    { toFun := directionOfFrame
      map_add' := fun a b => by
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        have h : ((a + b).flip u).flip v = (a.flip u).flip v + (b.flip u).flip v :=
          LinearMap.ext fun _ => rfl
        exact (congrArg enc h).trans (enc.map_add _ _)
      map_smul' := fun r a => by
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        have h : ((r • a).flip u).flip v = r • (a.flip u).flip v :=
          LinearMap.ext fun _ => rfl
        exact (congrArg enc h).trans (enc.map_smul r _) }
  frameCoordinateReader (A := K →ₗ[ℝ] ScalarForm) (B := X →L[ℝ] (X →L[ℝ] Out)) raw

private theorem frameDirectionReader_apply (F : K →ₗ[ℝ] ScalarForm) (u v : X) :
    frameDirectionReader (X := X) (K := K) (cubicKernelCoordinatesEquiv _ F) u v =
      cubicKernelCoordinatesEquiv (Module.Dual ℝ K) ((F.flip u).flip v) := by
  let e := cubicKernelCoordinatesEquiv (K →ₗ[ℝ] ScalarForm)
  exact congrArg (fun T : K →ₗ[ℝ] ScalarForm => directionOfFrame T u v) (e.symm_apply_apply F)

private theorem frameReaderPost {Z A B : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)
    (F : Z → A) (z : Z) (hf : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun w => L (F w)) z :=
  L.contDiff.contDiffAt.comp z hf

end PackedPencil

private theorem smoothComposedCoordinates {Z A B E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (embed : Z → B →ₗ[ℝ] E) (rep : Z → A →ₗ[ℝ] B) (x : Z)
    (emb : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x)
    (rp : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (rep w)) x) :
    ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ ((embed w).comp (rep w))) x := by
  apply coord_map_of_basis (fun w => (embed w).comp (rep w)) x
  intro i
  exact coord_map_apply embed (fun w => rep w (finBasis ℝ A i)) x emb
    (coord_map_apply rep (fun _ => finBasis ℝ A i) x rp contDiffAt_const)

private theorem zeroInDualCoordinates {A B E : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup E] [Module ℝ E] (enc : Module.Dual ℝ A ≃ₗ[ℝ] E)
    (p : A → B) (onto : Surjective p) (y : E) (g : Module.Dual ℝ B)
    (evaluates : ∀ a, enc.symm y a = g (p a)) : y = 0 ↔ g = 0 := by
  constructor
  · intro hy
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := onto b
    rw [← evaluates, hy, map_zero]
    rfl
  · intro hg
    apply enc.symm.injective
    rw [map_zero]
    apply LinearMap.ext
    intro a
    rw [evaluates, hg]
    rfl

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem kernelInDualCoordinates {X A B E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (enc : Module.Dual ℝ A ≃ₗ[ℝ] E) (p : A → B) (onto : Surjective p)
    (F : X →L[ℝ] E) (g : X →ₗ[ℝ] Module.Dual ℝ B)
    (evaluates : ∀ v a,enc.symm (F v) a=g v (p a)) : F.ker=g.ker := by
  apply Submodule.ext
  exact fun v => zeroInDualCoordinates enc p onto (F v) (g v) (evaluates v)

private theorem continueInActualKernels {X E J Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    {hC : Surjective C} {τ : C.ker} {sign : ℝ} {plane P : Submodule ℝ X}
    {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign plane P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X)
    (A : Z → X →L[ℝ] (X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C.ker)))
    (a : Z) (U : Set Z) (openU : IsOpen U) (ha : a∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (base : A a=originalDirectionOperator W C)
    (guard : Fin (n/(17*96)) → Set (Z × X)) (op : ∀ j,IsOpen (guard j))
    (center : ∀ j,(a,(F.mark j).u)∈guard j)
    (ker : ∀ x,x∈U → X → Submodule ℝ X) (eq : ∀ x (hx : x∈U) u,(A x u).ker=ker x hx u) :
    ∃ (V : Set Z) (u : Fin (n/(17*96)) → Z → X) (right : Fin (n/(17*96)) → Z → Fin 2 → X),
      IsOpen V ∧ a∈V ∧ (∀ x∈V,x∈U) ∧
      ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
        ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
        ∀ (x : Z) (_ : x∈V),(x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
          ∃ h : x∈U,finrank ℝ (ker x h (u j x))=96 ∧ ∀ i,right j x i∈ker x h (u j x) := by
  obtain ⟨V,u,r,hV,hV₀,sub,rows⟩ := RegularSignedGroupFamily.continue_all (W := W) (C := C)
    F square A a U openU ha smooth base guard op center
  refine ⟨V,u,r,hV,hV₀,fun _ hx => sub hx,?_⟩
  intro j
  obtain ⟨uj,rj,su,sr,«near»⟩ := rows j
  refine ⟨uj,rj,su,sr,?_⟩
  intro x hx
  obtain ⟨adm,planeMem,unit,rank,membership⟩ := «near» x hx
  refine ⟨adm,planeMem,unit,sub hx,?_⟩
  rw [←eq x (sub hx) (u j x)]
  exact ⟨rank,membership⟩

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle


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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ContinueSources
variable {Q B V K : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev schurContinueSourceModule (g : ℕ) :
    Module ℝ ((Q × (K →L[ℝ] K)) × (B × (Fin g → V))) := inferInstance

private theorem schurContinueInsert_smooth (q : Q) :
    ContDiff ℝ ∞ (fun x : B => ((q,ContinuousLinearMap.id ℝ K),(x,(0 : Fin 0 → V)))) :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

private abbrev schurContinueSubspaceNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (U : Submodule ℝ Y) : NormedSpace ℝ U := inferInstance

private abbrev schurContinueSubspaceFinite {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (U : Submodule ℝ Y) :
    FiniteDimensional ℝ U := inferInstance

end ContinueSources

section MaterialPatchProofs
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance schurContBilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance schurContBilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance schurContOperatorGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance schurContOperatorSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)


variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "ContinueMarkKernel" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))

private local instance schurContinueKernelSpace : NormedSpace ℝ ↥(ContinueMarkKernel) :=
  schurContinueSubspaceNorm (Y := ↥P.domain) ContinueMarkKernel

private local instance schurContinueKernelFinite : FiniteDimensional ℝ ↥(ContinueMarkKernel) :=
  schurContinueSubspaceFinite (Y := ↥P.domain) ContinueMarkKernel

private local instance schurContinueAugmentedModule (g : ℕ) : Module ℝ (P.schurAugmentedSource g) :=
  schurContinueSourceModule (Q := Parameter) (K := ↥(ContinueMarkKernel)) (B := ChartSpace) (V := Cov) g

local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))
local notation "AtComp" src:arg inDom:arg immersion:arg =>
  MaterialKernelPatch.cubicCompression (b := b) (P := P) (Prod.fst (Prod.fst src))
    (MaterialKernelPatch.augmentedMark P src)
    (MaterialKernelPatch.within_support P
      (materialRawDecode (n := n) (Prod.fst (Prod.fst src)),Prod.fst (Prod.snd src))
      (And.left inDom)) immersion

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 4096 in
/-- Identify the whole family with a pencil of ordinary operators in
the fixed dual coordinates of its central kernel. The two input
covectors and the ordered original stress frame are unchanged by this
reindexing. -/
theorem MaterialKernelPatch.augmented_direction_family {d₀ : ℕ} (x₀ : P.schurAugmentedSource d₀)
    (h₀ : x₀∈P.augmentedDomain d₀) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s₀ := P.augmentedMark x₀
    let W₀ := Forms b P s₀
    let C₀ := AtComp x₀ h₀ imm
    let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
    ∃ A : P.schurAugmentedSource d₀ → Cov →L[ℝ] (Cov →L[ℝ] Y),
      ContDiffOn ℝ ∞ A (P.augmentedDomain d₀) ∧ A x₀=originalDirectionOperator W₀ C₀ ∧
      ∀ (x : P.schurAugmentedSource d₀) (hx : x∈P.augmentedDomain d₀),
        let s := P.augmentedMark x
        let C' := AtComp x hx imm
        let e := P.augmentedKernelEquiv b x hx imm
        let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
        ∀ u : Cov,(A x u).ker=rightAt (Forms b P s) C' u ∧
          ∀ (v : Cov) (Q : C₀.ker),(cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (A x u v) Q=
            pencilAt (Forms b P s) C' u v (e (e₀.symm Q)) := by
  intro s₀ W₀ C₀ Y
  let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
  let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
  let χ := P.augmentedSchurReadout b x₀ h₀ imm
  let J := cubicKernelCoordinatesEquiv (C₀.ker →ₗ[ℝ] W₀)
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)
  let embed (x : P.schurAugmentedSource d₀) := P.movingSchurEmbedding b s₀ hs (P.augmentedMark x)
  let rep (x : P.schurAugmentedSource d₀) : C₀.ker →ₗ[ℝ] W₀ := J.symm (χ x).2.1
  let T (x : P.schurAugmentedSource d₀) := (embed x).comp (rep x)
  let A (x : P.schurAugmentedSource d₀) : Cov →L[ℝ] (Cov →L[ℝ] Y) :=
    frameDirectionReader (X := Cov) (K := C₀.ker) (cubicKernelCoordinatesEquiv (C₀.ker →ₗ[ℝ] LinearMap.BilinForm ℝ Cov) (T x))
  have read (x : P.schurAugmentedSource d₀) (u v : Cov) : A x u v=enc (((T x).flip u).flip v) :=
    frameDirectionReader_apply (X := Cov) (K := C₀.ker) (T x) u v
  have smχ := (P.augmentedSchurReadout_regular b x₀ h₀ imm).1
  have smooth : ContDiffOn ℝ ∞ A (P.augmentedDomain d₀) := by
    intro x hx
    have hc := smχ.contDiffAt ((P.augmentedDomain_open d₀).mem_nhds hx)
    have arg : ContDiffAt ℝ ∞ (P.augmentedMark (G := d₀)) x := hc.fst
    have emb : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x :=
      (P.movingSchurEmbedding_smooth b s₀ hs hf hflag hsite (P.augmentedMark x)
        (P.within_support (materialRawDecode (n := n) x.1.1,x.2.1) hx.1)).comp x arg
    have rp : ContDiffAt ℝ ∞ (fun w => J (rep w)) x := by
      have eq : (fun w => J (rep w)) = fun w => (χ w).2.1 :=
        funext fun w => J.apply_symm_apply _
      rw [eq]
      exact hc.snd.fst
    have st : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (T w)) x :=
      smoothComposedCoordinates (A := ↥C₀.ker) (B := ↥W₀) (E := LinearMap.BilinForm ℝ Cov)
        embed rep x emb rp
    exact (frameReaderPost (A := CubicKernelCoordinates (C₀.ker →ₗ[ℝ] LinearMap.BilinForm ℝ Cov))
      (B := Cov →L[ℝ] (Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C₀.ker)))
      (frameDirectionReader (X := Cov) (K := C₀.ker))
      (fun w => cubicKernelCoordinatesEquiv _ (T w)) x st).contDiffWithinAt
  have baseRep : rep x₀ = C₀.ker.subtype := by
    have h : (χ x₀).2.1 = J C₀.ker.subtype :=
      congrArg Prod.fst (congrArg Prod.snd (P.augmentedSchurReadout_center b x₀ h₀ imm))
    exact (congrArg J.symm h).trans (J.symm_apply_apply _)
  have baseT : T x₀ = W₀.subtype.comp C₀.ker.subtype :=
    congrArg₂ (fun (L : W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ Cov) (R : C₀.ker →ₗ[ℝ] W₀) => L.comp R)
      (P.movingSchurEmbedding_center b s₀ hs) baseRep
  have center : A x₀ = originalDirectionOperator W₀ C₀ := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have h : enc (((T x₀).flip u).flip v) = enc (pencilAt W₀ C₀ u v) :=
      congrArg (fun L : C₀.ker →ₗ[ℝ] LinearMap.BilinForm ℝ Cov => enc ((L.flip u).flip v)) baseT
    exact (read x₀ u v).trans (h.trans (originalDirectionOperator_apply W₀ C₀ u v).symm)
  refine ⟨A,smooth,center,?_⟩
  intro x hx s C' e e₀' u
  have col : (Forms b P s).subtype.comp ((P.augmentedGaugeFrame b x hx).comp e₀.symm.toLinearMap)=T x :=
    P.augmentedSchurReadout_column b x₀ h₀ imm x hx
  have evaluates (Q : C₀.ker) (v : Cov) :
      enc.symm (A x u v) Q=pencilAt (Forms b P s) C' u v (e (e₀.symm Q)) := by
    have h : enc.symm (A x u v) = ((T x).flip u).flip v :=
      (congrArg enc.symm (read x u v)).trans (enc.symm_apply_apply _)
    exact (DFunLike.congr_fun h Q).trans
      (congrArg (fun L : C₀.ker →ₗ[ℝ] LinearMap.BilinForm ℝ Cov => L Q u v) col.symm)
  refine ⟨?_,fun v Q => evaluates Q v⟩
  exact kernelInDualCoordinates (X := Cov) (A := ↥C₀.ker) (B := ↥C'.ker) (E := Y) enc (fun Q => e (e₀.symm Q))
    (e.surjective.comp e₀.symm.surjective) (A x u)
    (pencilAt (Forms b P s) C' u) (fun v Q => evaluates Q v)

private def MaterialKernelPatch.fixedRotationMark (q : Parameter) (v : ChartSpace) : P.schurAugmentedSource 0 :=
  ((q,ContinuousLinearMap.id ℝ _),(v,0))

private theorem MaterialKernelPatch.fixedRotationMark_in (q : Parameter) (v : ChartSpace) (h : (q,v)∈P.rawSource) :
    P.fixedRotationMark q v∈P.augmentedDomain 0 :=
  ⟨h,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
/-- Preserve the elected raw rotation while the material mark moves.
The velocity at each new material point is read from that same raw
rotation. Every continued right direction is a member of the true
compressed right kernel there. -/
theorem MaterialKernelPatch.continue_regular_groups_on_material
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s (x : ChartSpace) := (x,(P.rawRead (q,x)).2)
    let C₀ := P.cubicCompression b q (s a) (P.within_support (materialRawDecode (n := n) q,a) ha) imm
    let W₀ := Forms b P (s a)
    finrank ℝ C₀.ker=finrank ℝ Cov →
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov)
      (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (s a)) pivot (P.cubicBeta (s a)) (P.cubicMask (s a)) n)
      (guard : Fin (n/(17*96)) → Set (ChartSpace × Cov)),
      (∀ j,IsOpen (guard j)) → (∀ j,(a,(F.mark j).u)∈guard j) →
      ∃ (V : Set ChartSpace) (u : Fin (n/(17*96)) → ChartSpace → Cov)
        (right : Fin (n/(17*96)) → ChartSpace → Fin 2 → Cov),
        IsOpen V ∧ a∈V ∧ (∀ x∈V,(q,x)∈P.rawSource) ∧
        ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
          ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
          ∀ (x : ChartSpace) (hx : x∈V), (x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
            ∃ h : (q,x)∈P.rawSource,
              let C' := P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm
              finrank ℝ (rightAt (Forms b P (s x)) C' (u j x))=96 ∧
                ∀ i,right j x i∈rightAt (Forms b P (s x)) C' (u j x) := by
  intro s C₀ W₀ square onto τ sign plane pivot F guard op center
  let inc := P.fixedRotationMark q
  have here := P.fixedRotationMark_in q a ha
  refine Exists.elim (P.augmented_direction_family b (d₀ := 0) (inc a) here imm hf hflag hsite) ?_
  intro A cert
  let U := {v : ChartSpace | (q,v)∈P.rawSource}
  have openU : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  have sm : ContDiff ℝ ∞ inc :=
    schurContinueInsert_smooth (Q := Parameter) (B := ChartSpace) (K := ↥(ContinueMarkKernel)) (V := Cov) q
  have maps : MapsTo inc U (P.augmentedDomain 0) := fun v hv => P.fixedRotationMark_in q v hv
  have sA : ContDiffOn ℝ ∞ (A ∘ inc) U := cert.1.comp sm.contDiffOn maps
  exact continueInActualKernels W₀ C₀ F square (A ∘ inc) a U openU ha sA cert.2.1 guard op center
    (fun x h u => rightAt (Forms b P (s x))
      (P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm) u)
    (fun x h u => (cert.2.2 (inc x) (P.fixedRotationMark_in q x h) u).1)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.augmented_direction_family
#print axioms MaterialKernelPatch.continue_regular_groups_on_material

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
