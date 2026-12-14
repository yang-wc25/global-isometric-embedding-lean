import CriticalEmbedding.Coefficients.NativeNominalUnitShell

/-! # Recovering unit stresses at the same mark

On one compact chart the original surjective rows have a common positive
perturbation radius for all later names and all orthonormal output frames.
The recovered physical stress has the same material point, torus angle
and pulse as the perturbed stress. The closed representative is used
only for membership of the numerical shell.
-/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.PhysicalRegister Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Manifold

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

variable (weight : Fin 4 → M → ℝ)
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "Angles" => AngularPolynomial.Torus (n/20)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)

local notation:max "chartShell" g:arg core:arg => nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
  weight Radii baseField parameter bounded c j (g) (core)

/-- The actual shape on the prescribed unit shell is onto in every
admissible paid basis. Compactness refers to the physical shell with
its original material, angular and pulse coordinates. -/
def FullNominalShell
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (core : Set M) : Prop :=
  IsCompact (chartShell g core) ∧
    ∀ w∈chartShell g core,let x := (chart₀).symm w.1.1
      ∀ {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
        Surjective ((completeObservationMap labels (Nrm x) frame).comp (C₀ w.1))

local notation:max "FullAt" center:arg gg:arg material:arg => FullNominalShell
  b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded center j gg material

/-- Compactness uses only the prescribed energy and the original smooth
packet. The regular rotation supplies surjectivity on this same shell. -/
private theorem full_shell_from_regular
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (core : Set M) (compact : IsCompact core) (inside : core⊆(chart₀).source)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    FullAt c g core := by
  refine ⟨nominalUnitChartCore_compact_of_packet (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g core compact inside smooth hf hd hsf hds solved,?_⟩
  intro w hw x h labels frame
  have hit := nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded c j g inside w hw
  have full := nominalPacketShape_surjective_of_regular b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j imm regular x ((chart₀).map_target hit)
    w.1.2.1 w.1.2.2 hf solved labels frame
  have back : chart₀ x = w.1.1 := (chart₀).right_inv hit
  simpa only [back] using full

/-- The full nominal shapes on this material core, including all output
isometries and all admissible row names, lie in one compact family of
surjections chosen from the finite original reference rooms. -/
private theorem complete_rows_of_shell
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J) (sourceRows : FullAt (chart i) g (cores i))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧ (∀ C∈K,Surjective C) ∧
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K := by
  intro c B A
  let X := Host₀×Fibre
  let Y := CriticalEmbedding.E h
  let A₀ (w : X) := A w.1
  let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
    parameter bounded c j
  let D₂ (w : X) := D₁ w.1
  let point (w : X) := w.1.1
  let mat := (extChartAt IM c).symm ∘ point
  have compact : IsCompact B := sourceRows.1
  have insideChart : ∀ w∈B,w.1.1∈(extChartAt IM c).target :=
    nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded c j g (inside i)
  have into : MapsTo (Prod.fst : X→Host₀) B
      ((extChartAt IM c).target ×ˢ (univ : Set (Vel×ℝ))) := fun w hw => ⟨insideChart w hw,mem_univ _⟩
  have dif := nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded c j smooth hf hd hsf hds solved
  have cA : ContinuousOn A₀ B := dif.1.continuousOn.comp continuous_fst.continuousOn into
  have cp : ContDiff ℝ ∞ point := contDiff_fst.comp contDiff_fst
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let Room := ReferenceOutputRoom f B mat labels
  let orbit (room : Room) : Set (Fibre→L[ℝ] Y) :=
    outputOrbitShape (room.shape A₀) '' (room.core ×ˢ orthogonalOutputActions Y)
  have each (room : Room) : IsCompact (orbit room) ∧ ∀ C∈orbit room,Surjective C := by
    let O := room.core ×ˢ orthogonalOutputActions Y
    let op := outputOrbitShape (room.shape A₀)
    have co : ContinuousOn (room.shape A₀) room.core :=
      room.continuousCarrier.clm_comp (cA.mono room.subset)
    have coc : ContinuousOn op O := continuous_snd.continuousOn.clm_comp
      (co.comp continuous_fst.continuousOn (fun p hp => hp.1))
    have kc : IsCompact (op '' O) := (room.compact.prod (isCompact_orthogonalOutputActions (N:=Y))).image_of_continuousOn coc
    have ko : ∀ T∈op '' O,Surjective T := by
      rintro _ ⟨⟨w,T⟩,⟨hw,hT⟩,rfl⟩
      have onto : Surjective (room.shape A₀ w) := by
        change Surjective ((completeObservationMap labels (Nrm (room.base w))
          (room.frame (room.base w))).comp (A w.1))
        have atBase : room.base w = mat w :=
          room.same w hw w (by simpa only [dist_self] using room.positive.le)
        rw [atBase]
        exact sourceRows.2 w (room.subset hw) labels (room.frame (mat w))
      let iso : Y→ₗᵢ[ℝ] Y := ⟨T.toLinearMap,hT⟩
      exact ((LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp iso.injective).comp onto
    exact ⟨kc,ko⟩
  obtain ⟨I,cover⟩ := finite_actual_reference_rooms (f:=f) href imm c point cp B compact insideChart labels
  let family := ⋃ s : I,orbit s.val
  have kc : IsCompact family := isCompact_iUnion (fun s : I => (each s.val).1)
  refine ⟨family,kc,?_,?_⟩
  · intro F hF
    obtain ⟨s,inside⟩ := mem_iUnion.mp hF
    exact (each s.val).2 F inside
  · intro w hw x late frame
    obtain ⟨room,member,hit⟩ := cover w hw
    obtain ⟨T,hT,same,_⟩ := room.late_pair A₀ D₂ w hit late frame
    apply mem_iUnion.mpr
    refine ⟨⟨room,member⟩,⟨(w,T),⟨hit,hT⟩,?_⟩⟩
    exact same

theorem FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧ (∀ C∈K,Surjective C) ∧
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K := by
  have sourceRows := full_shell_from_regular b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded (chart i) j g imm regular
    (cores i) (compactCores i) (inside i) smooth hf hd hsf hds solved
  exact complete_rows_of_shell
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href chart cores inside i sourceRows
    smooth hf hd hsf hds solved labels

private theorem recover_rows_on_shell
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J) (compact : IsCompact (nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded (chart i) j g (cores i)))
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (family : Set (Fibre→L[ℝ] CriticalEmbedding.E h))
    (kFamily : IsCompact family) (full : ∀ C∈family,Surjective C)
    (contains :
      let c := chart i
      let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
      let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈family)
    (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  intro c B A
  let X := Host₀×Fibre
  let point (w : X) := w.1.1
  let energy (p : X×Fibre) := nominalChartEnergy b c j g (point p.1,p.2)
  have insideChart : ∀ w∈B,w.1.1∈(extChartAt IM c).target :=
    nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded c j g (inside i)
  have cp : ContDiff ℝ ∞ point := contDiff_fst.comp contDiff_fst
  have energyC : ContinuousOn energy (B ×ˢ univ) :=
    (nominalChartEnergy_continuousOn b c j g).comp
      (((cp.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun p h => ⟨insideChart p.1 h.1,mem_univ _⟩)
  have en (w : X) (hw : w∈B) (v : Fibre) := nominalChartEnergy_quadratic b c j g (insideChart w hw) v
  obtain ⟨δ₁,hδ,paid⟩ := compact_full_rank_and_energy_kernel_approximation
    B compact family kFamily full energy energyC
    (fun w hw v => (en w hw v).1) (fun w hw v => (en w hw v).2) tolerance htol
  refine ⟨δ₁,hδ,?_⟩
  intro w hw x late frame C₁ F close
  have member : C₁∈family := contains w hw late frame
  obtain ⟨fullNear,recovery⟩ := paid C₁ member F close
  refine ⟨fullNear,?_⟩
  have recover := recovery w hw
  intro v member unit
  obtain ⟨u,ku,eu,vu⟩ := recover v member unit
  refine ⟨u,ku,eu,?_,vu⟩
  exact nominalUnitChartCore_replace_stress b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j g (cores i) (inside i) hf solved w hw u eu late frame ku

theorem nominal_recovery_on_compact_rows
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (family : Set (Fibre→L[ℝ] CriticalEmbedding.E h))
    (kFamily : IsCompact family) (full : ∀ C∈family,Surjective C)
    (contains :
      let c := chart i
      let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
      let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈family)
    (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  have compact := nominalUnitChartCore_compact (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded (chart i) j g imm regular smooth (cores i) (compactCores i) (inside i)
  exact recover_rows_on_shell
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g chart cores inside i compact
    hf solved family kFamily full contains tolerance htol

/-- A single earlier radius controls *every* prescribed-unit stress of a nearby
full shape in any later orthonormal output frame. The returned original unit
stress belongs to the initial compact sampling source at the exact same
material, angular and pulse coordinates. -/
theorem FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  obtain ⟨family,kFamily,full,contains⟩ := FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
    chart cores compactCores inside i smooth hf hd hsf hds solved labels
  exact nominal_recovery_on_compact_rows
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm regular
    chart cores compactCores inside i smooth hf solved family kFamily full contains tolerance htol

/-- The paid radius on one numerical material chart, before a terminal
history or an output frame is chosen. -/
def NominalUnitKernelRecoveryAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (δ₁ tolerance : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,
      let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ →
        ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
        ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
          (w.1,u)∈chartShell g materialCore ∧ ‖v-u‖<tolerance

/-- The output-rank allowance uses the same compact material shell and permits
every late orthonormal normal frame and ordering of the same full output. -/
def NominalFullRowRankAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (δ₁ : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,
    let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ → Surjective F

/-- Transfer a purchased property of nearby operators from the compact shell
to the same point and any actual pulse parameter, including at the cut. -/
theorem nominal_material_property_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ : ℝ)
    (property : (Fibre→L[ℝ] CriticalEmbedding.E h)→Prop)
    (pays : ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ → property F) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ (angle : Vel) (t : ℝ),angle∈Metric.closedBall (0:Vel) Real.pi →
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        property F := by
  intro x hc hx angle t ha pt canonical late frame F close
  have dim := nominalNativeOutputDimension b «D» j x late
  have dn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  have fewer : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre := by omega
  obtain ⟨anchor,mem⟩ := nominalUnitChartCore_has_fiber b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g materialCore inside x hc angle
    (nominalPulseRepresentative t) ha (nominalPulseRepresentative_mem t) hf solved late frame fewer
  have same : C₀ pt=C₀ canonical := congrArg Prod.fst
    (nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j (chart₀ x) angle t)
  have step := pays (pt,anchor) mem
  change let x' := (chart₀).symm (chart₀ x)
         ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
         ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x',
         let C₁ := (completeObservationMap late (Nrm x') frame).comp (C₀ pt)
         ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ → property F at step
  rw [(chart₀).left_inv hx] at step
  apply step late frame F
  rwa [same]

/-- First apply the paid recovery estimate in the numerical chart.
Its base, angle and closed pulse representative are held fixed. -/
private theorem nominal_recover_closed_row
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ tolerance : ℝ)
    (recovery : NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁ tolerance) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ (angle : Vel) (t : ℝ),angle∈Metric.closedBall (0:Vel) Real.pi →
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        nominalChartEnergy b c j g (chart₀ x,v)=1 →
        ∃ u : Fibre,(pt,u)∈chartShell g materialCore ∧ ‖v-u‖<tolerance := by
  intro x hc hx angle t ha pt canonical late frame F close v null gain
  have dim := nominalNativeOutputDimension b «D» j x late
  have dn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  have fewer : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre := by omega
  obtain ⟨anchor,mem⟩ := nominalUnitChartCore_has_fiber b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g materialCore inside x hc angle
    (nominalPulseRepresentative t) ha (nominalPulseRepresentative_mem t) hf solved late frame fewer
  have same : C₀ pt=C₀ canonical := congrArg Prod.fst
    (nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j (chart₀ x) angle t)
  have step := recovery (pt,anchor) mem
  change let x' := (chart₀).symm (chart₀ x)
         ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
         ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x',
         let C₁ := (completeObservationMap late (Nrm x') frame).comp (C₀ pt)
         ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤δ₁ →
           ∀ v∈F.ker,nominalChartEnergy b c j g (chart₀ x,v)=1 →
           ∃ u∈C₁.ker,nominalChartEnergy b c j g (chart₀ x,u)=1 ∧
             (pt,u)∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
               parameter bounded c j g materialCore ∧ ‖v-u‖<tolerance at step
  rw [(chart₀).left_inv hx] at step
  have close' : ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ pt)‖≤δ₁ := by rwa [same]
  have found := step late frame F close' v null gain
  exact Exists.elim found (fun u row => ⟨u,row.2.2⟩)

/-- A single recovered coordinate gives a single original tensor.
Transfer membership and distance along the same right inverse. -/
private theorem recover_original_tensor {U W : Type*}
    (forward : U → W) (back : W → U) (same : ∀ w,forward (back w)=w)
    (energy kernel : U → Prop) (shell nearRow : W → Prop)
    (found : ∃ u,shell u ∧ nearRow u)
    (read : ∀ u,shell u → energy (back u) ∧ kernel (back u)) :
    ∃ Q,energy Q ∧ kernel Q ∧ shell (forward Q) ∧ nearRow (forward Q) := by
  obtain ⟨u,hu,nearby⟩ := found
  have exactRow := read u hu
  exact ⟨back u,exactRow.1,exactRow.2,(congrArg shell (same u)).mpr hu,
    (congrArg nearRow (same u)).mpr nearby⟩

/-- Transfer the recovery radius to the original material fiber at the same
point and pulse. The recovered tensor belongs to the full physical kernel. -/
theorem nominal_material_kernel_recovery_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ tolerance : ℝ)
    (recovery : NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁ tolerance) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ (angle : Vel) (t : ℝ),angle∈Metric.closedBall (0:Vel) Real.pi →
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,(fun i => (angle i : Real.Angle)),pulseMark x t) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g materialCore ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance := by
  intro x hc hx angle t ha pt canonical late frame F close v null V unit
  have gain : nominalChartEnergy b c j g (chart₀ x,v)=1 :=
    (nominalChartEnergy_original b c j g x hx v).trans unit
  have found := nominal_recover_closed_row b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j g materialCore inside hf solved δ₁ tolerance recovery
    x hc hx angle t ha late frame F close v null gain
  let T := originalChartTensorEquiv j hx
  refine recover_original_tensor (fun Q : Old x => T Q) (fun u : Fibre => T.symm u)
    (fun u => T.apply_symm_apply u) (fun Q => stressMetricForm g x Q Q=1)
    (fun Q => Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) (x,(fun i => (angle i : Real.Angle)),pulseMark x t))
    (fun u => (pt,u)∈chartShell g materialCore) (fun u => ‖v-u‖<tolerance) found ?_
  intro u um
  have read := nominalUnitChartCore_unwrapped_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j g materialCore inside x hc angle t ha hf solved u um late frame
  exact ⟨(nominalChartEnergy_original b c j g x hx u).symm.trans read.1,
    (nominalPacketShape_named_kernel b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx angle t hf solved late frame u).mp read.2⟩

/-- Recover one physical stress at the actual torus phase without choosing
a new radius at this material point or width. The same tensor kills the
unwrapped nominal operator in every subsequent ordering and normal frame. -/
theorem nominal_centered_material_kernel_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (δ₁ tolerance : ℝ)
    (recovery : NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁ tolerance) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s t : ℝ,
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) s x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x,pulseMark x t) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g materialCore ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance ∧
            ∀ {k l : ℕ} (order : Fin k ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
              (output : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x),
            (completeObservationMap order (Nrm x) output).comp (C₀ canonical)
              (originalChartTensorEquiv j hx Q)=0 := by
  intro x hc hx s t angle pt canonical late frame F close v null V unit
  let phase := masterSlowMap (fundedTorusAxis n) raw
  have ha : angle∈Metric.closedBall (0:Vel) Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound phase s x
  obtain ⟨Q,unitQ,ket,member,dist⟩ :=
    nominal_material_kernel_recovery_at b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j g materialCore inside hf solved δ₁ tolerance recovery x hc hx
      angle t ha late frame F close v null unit
  have back : (fun i => (angle i : Real.Angle))=physicalTorusPhase phase s x := by
    simpa only [sub_self,smul_zero,add_zero] using centeredMaterialAngle_reduces phase s x x
  rw [back] at ket
  refine ⟨Q,unitQ,ket,member,dist,?_⟩
  intro k l order output
  exact (nominalUnitChartCore_unwrapped_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j g materialCore inside x hc angle t ha hf solved
    (originalChartTensorEquiv j hx Q) member order output).2

/-- Before a failure state, fix a compact family of nominal operators and
a closed full-rank tube. Any later accuracy shrinks only the recovery
radius. The chart and output frame are selected after the radius. -/
theorem FiniteGaussianChartRooms.finite_nominal_rows_from_shells
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (sourceRows : ∀ i : J,FullAt (chart i) g (cores i))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (early : ℝ) (earlyPos : 0<early) :
    ∃ R : ℝ,0<R ∧ R≤early ∧
      (∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) →
      ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧
      (∀ A∈K,∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-A‖≤R → Surjective F) ∧
      (∀ i : J,
        let c := chart i
        let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
          weight Radii baseField parameter bounded c j g (cores i)
        let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code
          weight Radii baseField spray parameter bounded c j
        ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
          ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
          ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
            (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K)) ∧
      (∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) →
        ∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h R) ∧
      ∀ tolerance : ℝ,0<tolerance → ∃ δ₁ : ℝ,0<δ₁ ∧ δ₁≤R ∧ δ₁≤tolerance ∧
        ∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) → ∀ i : J,
        NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
          spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  classical
  let h := («D».beforePulse+1)+((2*n-1)-n)
  let labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)) :=
    Fintype.equivOfCardEq (by simp only [h,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit,Nat.add_assoc])
  have size (l : ℕ) (names : Fin l ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) : l=h := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (names.trans labels.symm)
  have each (i : J) := complete_rows_of_shell
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href
    chart cores inside i (sourceRows i) smooth hf hd hsf hds solved labels
  choose family compact full contains using each
  let K := ⋃ i : J,family i
  have kc : IsCompact K := isCompact_iUnion compact
  have ko : ∀ A∈K,Surjective A := by
    intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact full i A hi
  obtain ⟨radius,positive,onto⟩ := compact_full_rank_and_kernel_sphere_approximation K kc ko 1 zero_lt_one
  let R := min radius early
  have hR : 0<R := lt_min positive earlyPos
  have live : ∀ C∈K,∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C‖≤R → Surjective F := by
    intro C hC F close
    exact (onto C hC F (close.trans (min_le_left _ _))).1
  refine ⟨R,hR,min_le_right _ _,?_,?_,?_⟩
  · intro l names
    have eq := size l names
    subst l
    refine ⟨K,kc,live,?_⟩
    intro i c B A w hw x late frame
    exact mem_iUnion.mpr ⟨i,contains i w hw late frame⟩
  · intro l names
    have eq := size l names
    subst l
    intro i w hw x late frame nominal F close
    exact live nominal (mem_iUnion.mpr ⟨i,contains i w hw late frame⟩) F close
  intro tolerance htol
  have recover (i : J) := recover_rows_on_shell
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g
    chart cores inside i (sourceRows i).1 hf solved (family i) (compact i) (full i) (contains i)
    tolerance htol
  choose widths valid paid using recover
  obtain ⟨d₀,hd₀,bound⟩ := positive_floor_on_finset widths valid Finset.univ
  let δ₁ := min R (min tolerance d₀)
  have cap : δ₁≤d₀ := (min_le_right R (min tolerance d₀)).trans (min_le_right tolerance d₀)
  refine ⟨δ₁,lt_min hR (lt_min htol hd₀),min_le_left _ _,
    (min_le_right R (min tolerance d₀)).trans (min_le_left tolerance d₀),?_⟩
  intro l names
  have eq := size l names
  subst l
  intro i w hw x late frame nominal F close
  exact (paid i w hw late frame F ((close.trans cap).trans (bound i (Finset.mem_univ i)))).2

/-- The earlier regular rotation supplies all the rows before there is
a numerical Gaussian cover. The same bounds persist for later names. -/
theorem FiniteGaussianChartRooms.finite_nominal_rows_before_tolerance
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (early : ℝ) (earlyPos : 0<early) :
    ∃ R : ℝ,0<R ∧ R≤early ∧
      (∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) →
      ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧
      (∀ A∈K,∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-A‖≤R → Surjective F) ∧
      (∀ i : J,
        let c := chart i
        let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
          weight Radii baseField parameter bounded c j g (cores i)
        let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code
          weight Radii baseField spray parameter bounded c j
        ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
          ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
          ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
            (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K)) ∧
      (∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) →
        ∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h R) ∧
      ∀ tolerance : ℝ,0<tolerance → ∃ δ₁ : ℝ,0<δ₁ ∧ δ₁≤R ∧ δ₁≤tolerance ∧
        ∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) → ∀ i : J,
        NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
          spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  have rows (i : J) := full_shell_from_regular b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded (chart i) j g imm regular (cores i)
    (compactCores i) (inside i) smooth hf hd hsf hds solved
  exact FiniteGaussianChartRooms.finite_nominal_rows_from_shells
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href chart cores inside rows
    smooth hf hd hsf hds solved early earlyPos

theorem FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_rotation
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j g (cores i) h δ₁ ∧
      NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  obtain ⟨R,_,_,_,rank,shrink⟩ :=
    FiniteGaussianChartRooms.finite_nominal_rows_before_tolerance
      (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
      (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular
      chart cores compactCores inside smooth hf hd hsf hds solved 1 zero_lt_one
  obtain ⟨δ₁,hδ,small,_,recover⟩ := shrink tolerance htol
  refine ⟨δ₁,hδ,?_⟩
  intro i
  refine ⟨?_,recover h labels i⟩
  intro w hw x late frame nominal F close
  exact rank h labels i w hw late frame F (close.trans small)

#print axioms FiniteGaussianChartRooms.finite_nominal_rows_before_tolerance
#print axioms FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_rotation
#print axioms FullNominalShell
#print axioms FiniteGaussianChartRooms.finite_nominal_rows_from_shells
#print axioms FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
#print axioms nominal_recovery_on_compact_rows
#print axioms FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
#print axioms NominalUnitKernelRecoveryAt
#print axioms NominalFullRowRankAt
#print axioms nominal_material_property_at
#print axioms nominal_material_kernel_recovery_at
#print axioms nominal_centered_material_kernel_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
