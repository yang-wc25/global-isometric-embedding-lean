import CriticalEmbedding.Coefficients.NativeCubicAnalyticFrames
import CriticalEmbedding.SignedPencils.P03.SignedSheetCoordinates

/-! # The analytic projective sheet through an original regular direction

The intrinsic Schur reading takes values in bilinear forms on the left
and right kernels of the original compression. The analytic sheet uses
the actual kernel and orthogonal cokernel of one operator pencil. Both
normal readings have the same kernel on every allowed variation plane.
Their target dimensions agree on the square pencil.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Operators

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance cubicFormAddGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "coord" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)

/-- Coordinate the algebraic functional on the original kernel after both
direction arguments have been evaluated. -/
def originalDirectionOperator : X →L[ℝ] (X →L[ℝ] Y) :=
  let F := (rightKernelFamily W C).compr₂ (coord).toLinearMap
  ((LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] Y) ≃ₗ[ℝ] (X →L[ℝ] Y)).toLinearMap.comp F).toContinuousLinearMap

local notation "op" => originalDirectionOperator W C

theorem originalDirectionOperator_apply (u b : X) : op u b=coord (pencilAt W C u b) := rfl

theorem originalDirectionOperator_ker (u : X) : (op u).ker=rightAt W C u := by
  ext b
  change coord (pencilAt W C u b)=0 ↔ pencilAt W C u b=0
  exact (coord).map_eq_zero_iff

private theorem original_range_annihilator (u : X) :
    (pencilAt W C u).range=(leftAt W C u).dualAnnihilator := by
  let F := (kernelForm W C).flip u
  change (F.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range=F.ker.dualAnnihilator
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_dualMap_eq_dualAnnihilator_ker]

private theorem direction_read_in_range (u : X) (p : Module.Dual ℝ C.ker) :
    coord p∈(op u).range ↔ ∀ l : leftAt W C u,p l=0 := by
  have h : coord p∈(op u).range ↔ p∈(pencilAt W C u).range := by
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b,(coord).injective hb⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b,rfl⟩
  rw [h,original_range_annihilator]
  exact ⟨fun hp l => (Submodule.mem_dualAnnihilator p).mp hp _ l.property,
    fun hp => (Submodule.mem_dualAnnihilator p).mpr (fun l hl => hp ⟨l,hl⟩)⟩

private theorem perpProjectionZero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : Submodule ℝ V) (z : V) :
    Sᗮ.orthogonalProjectionOnto z = 0 ↔ z ∈ S := by
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  simp

private theorem clmDimension (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] :
    finrank ℝ (A →L[ℝ] B) = finrank ℝ A * finrank ℝ B := by
  let e : (A →ₗ[ℝ] B) ≃ₗ[ℝ] (A →L[ℝ] B) := LinearMap.toContinuousLinearMap
  rw [e.symm.finrank_eq, Module.finrank_linearMap]

set_option maxHeartbeats 1000000 in
/-- On any fixed variation plane the vanishing of the projected
operator block is exactly the vanishing of the two original kernel
evaluations on all pairs of vectors. -/
theorem original_schur_normal_zero_iff (P : Submodule ℝ X) (u : X) (v : P) :
    (rankQNormalBlock (op u)) (op (v : X))=0 ↔ intrinsicTerminalSchur W P C u v=0 := by
  have hk := originalDirectionOperator_ker W C u
  have normal := perpProjectionZero (op u).range
  constructor
  · intro hz
    ext l b
    have hb : (b : X)∈(op u).ker := hk.symm ▸ b.property
    have h := DFunLike.congr_fun hz (⟨b,hb⟩ : (op u).ker)
    change (op u).rangeᗮ.orthogonalProjectionOnto (coord (pencilAt W C v b))=0 at h
    exact (direction_read_in_range W C u _).mp ((normal _).mp h) l
  · intro hz
    apply ContinuousLinearMap.ext
    intro b
    change (op u).rangeᗮ.orthogonalProjectionOnto (coord (pencilAt W C v b))=0
    apply (normal _).mpr
    apply (direction_read_in_range W C u _).mpr
    intro l
    have hb : (b : X)∈rightAt W C u := hk ▸ b.property
    exact DFunLike.congr_fun (DFunLike.congr_fun hz l) (⟨b,hb⟩ : rightAt W C u)

private theorem same_kernel_onto_iff {A B H : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ H]
    (F : A →ₗ[ℝ] B) (G : A →ₗ[ℝ] H) (kernels : F.ker=G.ker) (target : finrank ℝ B=finrank ℝ H) :
    Surjective F ↔ Surjective G := by
  have hF := F.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  rw [kernels] at hF
  constructor
  · intro h
    rw [LinearMap.range_eq_top.mpr h,finrank_top] at hF
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  · intro h
    rw [LinearMap.range_eq_top.mpr h,finrank_top] at hG
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

private theorem operatorDimension (A T : Type*) [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T] :
    finrank ℝ T * finrank ℝ A = finrank ℝ (A →ₗ[ℝ] T) := by
  rw [Module.finrank_linearMap, Nat.mul_comm]

private theorem operatorDualDimension (A B : Type*) [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] :
    finrank ℝ B * finrank ℝ A = finrank ℝ (A →ₗ[ℝ] Module.Dual ℝ B) :=
  (congrArg (fun k => k * finrank ℝ A)
    (show finrank ℝ (Module.Dual ℝ B) = finrank ℝ B from Subspace.dual_finrank_eq).symm).trans
    (operatorDimension A (Module.Dual ℝ B))

private theorem operator_space_finrank : finrank ℝ Y=finrank ℝ C.ker :=
  (coord).symm.finrank_eq.trans Subspace.dual_finrank_eq

set_option maxHeartbeats 1000000 in
/-- Surjectivity on the true registered plane is equivalent to
surjectivity of the actual Schur block on that very same plane. -/
theorem original_schur_normal_onto_iff (square : finrank ℝ C.ker=finrank ℝ X) (P : Submodule ℝ X) (u : X) :
    Surjective ((rankQNormalBlock (op u)).comp ((op).comp P.subtypeL)) ↔
      Surjective (intrinsicTerminalSchur W P C u) := by
  let B := op u
  let F := ((rankQNormalBlock B).comp ((op).comp P.subtypeL)).toLinearMap
  let G := intrinsicTerminalSchur W P C u
  apply same_kernel_onto_iff F G
  · ext v
    exact original_schur_normal_zero_iff W C P u v
  · have kernel : B.ker=rightAt W C u := originalDirectionOperator_ker W C u
    have orth := B.range.finrank_add_finrank_orthogonal
    have hB : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ X :=
      B.toLinearMap.finrank_range_add_finrank_ker
    have left := leftAt_finrank_eq_rightAt_of_square W C square u
    have hk := congrArg (fun S : Submodule ℝ X => finrank ℝ S) kernel
    have codim : finrank ℝ B.rangeᗮ=finrank ℝ (leftAt W C u) := by
      have hy := operator_space_finrank W C
      omega
    refine (clmDimension B.ker B.rangeᗮ).trans ((congrArg₂ Nat.mul hk codim).trans ?_)
    letI : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ
    exact operatorDualDimension (leftAt W C u) (rightAt W C u)

private theorem radial_difference_mem (piv : CubicWitnessPivot X ℝ) (u v : X)
    (hu : piv.read u = 1) : v - piv.read v • u ∈ piv.read.ker := by
  change piv.read (v - piv.read v • u) = 0
  simp [hu]

-- Keep the normal block abstract when projecting a preimage to the pivot kernel.
private theorem normalized_plane_onto {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : X →L[ℝ] (X →L[ℝ] V)) (P : Submodule ℝ X) (u : X) (piv : CubicWitnessPivot X ℝ)
    (hu : piv.read u = 1)
    (onP : Surjective ((rankQNormalBlock (A u)).comp (A.comp P.subtypeL))) :
    Surjective ((rankQNormalBlock (A u)).comp (A.comp piv.read.ker.subtypeL)) := by
  let B := A u
  let F := (rankQNormalBlock B).comp A
  have hrad : F u = 0 := rankQBlockD_self B
  intro y
  obtain ⟨v,hv⟩ := onP y
  refine ⟨⟨(v:X) - piv.read (v:X) • u, radial_difference_mem piv u v hu⟩, ?_⟩
  change F ((v:X) - piv.read (v:X) • u) = y
  have vanish : piv.read (v:X) • F u = 0 :=
    (congrArg (fun t : B.ker →L[ℝ] B.rangeᗮ => piv.read (v:X) • t) hrad).trans (by
      ext x
      simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,smul_zero])
  calc
    F ((v:X) - piv.read (v:X) • u) = F (v:X) - piv.read (v:X) • F u := by
      rw [map_sub,map_smul]
    _ = F (v:X) := (congrArg (fun t : B.ker →L[ℝ] B.rangeᗮ => F (v:X) - t) vanish).trans (sub_zero _)
    _ = y := hv

set_option maxHeartbeats 1400000 in
/-- The chart retains the inverse readout on the original affine
hyperplane and all exact-corank points in its material neighborhood.
The open guard keeps surjectivity on the original registered plane at
every point of this neighborhood. -/
theorem original_regular_normalized_sheet (square : finrank ℝ C.ker=finrank ℝ X)
    (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) {r : ℕ}
    (hu : pivot.read u=1) (rank : finrank ℝ (rightAt W C u)=r)
    (schur : Surjective (intrinsicTerminalSchur W P C u)) :
    ∃ d : ℕ,d+1+r*r=finrank ℝ X ∧
      ∃ (ψ : (Fin d → ℝ) → pivot.read.ker) (read : pivot.read.ker →L[ℝ] (Fin d → ℝ))
        (U : Set (Fin d → ℝ)) (O : Set pivot.read.ker),
        IsOpen U ∧ 0∈U ∧ IsOpen O ∧ 0∈O ∧ ψ 0=0 ∧ AnalyticOnNhd ℝ ψ U ∧
        BijOn ψ U (O ∩ {v | finrank ℝ (rightAt W C (u+(v:X)))=r}) ∧
        (∀ y∈U,read (ψ y)=y) ∧ (∀ v∈O,Surjective (intrinsicTerminalSchur W P C (u+(v:X)))) := by
  let B := op u
  let «D» := (op).comp pivot.read.ker.subtypeL
  let E₀ := (op).comp P.subtypeL
  let shift (p : pivot.read.ker) := u+(p:X)
  have hs : Continuous shift := continuous_const.add pivot.read.ker.subtypeL.continuous
  let G := {p : pivot.read.ker | Surjective ((rankQNormalBlock (op (shift p))).comp E₀)}
  have openG : IsOpen G := (isOpen_surjective_angular_normal E₀).preimage ((op).continuous.comp hs)
  have hs0 : shift 0=u := by simp only [shift,Submodule.coe_zero,add_zero]
  have onP := (original_schur_normal_onto_iff W C square P u).mpr schur
  have hG : (0 : pivot.read.ker)∈G := by
    exact (congrArg (fun x => Surjective ((rankQNormalBlock (op x)).comp E₀)) hs0).mpr onP
  have opSquare : finrank ℝ X=finrank ℝ Y := square.symm.trans (operator_space_finrank W C).symm
  have hr : finrank ℝ B.ker=r := by
    rw [show B.ker=rightAt W C u from originalDirectionOperator_ker W C u]
    exact rank
  obtain ⟨d,dim,ψ,read,U,O,openU,zu,openO,zo,good,ψ0,an,bij,inv,_⟩ :=
    exists_exact_corank_sheet_coordinates B opSquare hr «D» (normalized_plane_onto (V := Y) op P u pivot hu onP)
      G (openG.mem_nhds hG)
  have hdim := pivot.finrank_kernel_add_one
  have eqRank (p : pivot.read.ker) : finrank ℝ (B+«D» p).ker=finrank ℝ (rightAt W C (shift p)) := by
    have he : op (shift p)=B+«D» p := map_add op u (p:X)
    rw [←he,originalDirectionOperator_ker]
  refine ⟨d,by omega,ψ,read,U,O,openU,zu,openO,zo,ψ0,an,?_,inv,?_⟩
  · have levels : {p : pivot.read.ker | finrank ℝ (B+«D» p).ker=r}=
        {p : pivot.read.ker | finrank ℝ (rightAt W C (u+(p:X)))=r} := by
      ext p
      change finrank ℝ (B+«D» p).ker=r ↔ finrank ℝ (rightAt W C (shift p))=r
      rw [eqRank]
    rwa [levels] at bij
  · intro v hv
    exact (original_schur_normal_onto_iff W C square P (shift v)).mp (good hv)

theorem normalized_sheet_immersion {V T : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {U : Set T} (openU : IsOpen U) (H : Submodule ℝ V) (u : V)
    (ψ : T → H) (read : H →L[ℝ] T) (an : AnalyticOnNhd ℝ ψ U)
    (inv : ∀ y∈U,read (ψ y)=y) (y : T) (hy : y∈U) :
    Injective (fderiv ℝ (fun t => u+(ψ t : V)) y) := by
  have dψ := (an y hy).differentiableAt.hasFDerivAt
  have recover : (read ∘ ψ)=ᶠ[𝓝 y] id := by
    filter_upwards [openU.mem_nhds hy] with t ht
    exact inv t ht
  have chain : read.comp (fderiv ℝ ψ y)=ContinuousLinearMap.id ℝ T :=
    (read.hasFDerivAt.comp y dψ).unique ((hasFDerivAt_id y).congr_of_eventuallyEq recover)
  have inj : Injective (fderiv ℝ ψ y) := by
    intro a b h
    have := congrArg read h
    change (read.comp (fderiv ℝ ψ y)) a=(read.comp (fderiv ℝ ψ y)) b at this
    rwa [chain] at this
  have dh := (hasFDerivAt_const u y).add (H.subtypeL.hasFDerivAt.comp y dψ)
  change Injective (fderiv ℝ ((fun _ : T => u) + (⇑H.subtypeL ∘ ψ)) y)
  rw [dh.fderiv,zero_add]
  exact H.subtype_injective.comp inj

set_option maxHeartbeats 1000000 in
/-- The public real sheet data used by the physical cubic determinant.
Both the original normalization and the original registered Schur plane
remain fixed on the resulting analytic immersion. -/
theorem original_intrinsic_regular_sheet (square : finrank ℝ C.ker=finrank ℝ X)
    (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (u : X) {r : ℕ}
    (hu : pivot.read u=1) (rank : finrank ℝ (rightAt W C u)=r)
    (schur : Surjective (intrinsicTerminalSchur W P C u)) :
    let d := finrank ℝ X-1-r*r
    ∃ (φ : (Fin d → ℝ) → X) (U : Set (Fin d → ℝ)),IsOpen U ∧ 0∈U ∧ φ 0=u ∧
      AnalyticOnNhd ℝ φ U ∧ (∀ y∈U,Injective (fderiv ℝ φ y)) ∧
      (∀ y∈U,pivot.read (φ y)=1) ∧ (∀ y∈U,finrank ℝ (rightAt W C (φ y))=r) ∧
      ∀ y∈U,Surjective (intrinsicTerminalSchur W P C (φ y)) := by
  intro d
  obtain ⟨k,dim,ψ,read,U,O,openU,zu,_,_,ψ0,an,bij,inv,onP⟩ :=
    original_regular_normalized_sheet W C square P pivot u hu rank schur
  have hd : d=k := by dsimp only [d]; omega
  subst k
  let φ (y : Fin d → ℝ) := u+(ψ y:X)
  refine ⟨φ,U,openU,zu,by simp [φ,ψ0],?_,normalized_sheet_immersion openU _ u ψ read an inv,?_,?_,?_⟩
  · exact fun y hy => analyticAt_const.add ((pivot.read.ker.subtypeL.analyticAt _).comp (an y hy))
  · intro y _
    simp only [φ,map_add,hu,show pivot.read (ψ y : X)=0 from (ψ y).property,add_zero]
  · exact fun y hy => (bij.mapsTo hy).2
  · exact fun y hy => onP _ (bij.mapsTo hy).1

private theorem regularSheetAtDimension {N r : ℕ} (dimX : finrank ℝ X = N)
    (square : finrank ℝ C.ker = finrank ℝ X) (P : Submodule ℝ X)
    (pivot : CubicWitnessPivot X ℝ) (u : X) (hu : pivot.read u = 1)
    (rank : finrank ℝ (rightAt W C u) = r)
    (schur : Surjective (intrinsicTerminalSchur W P C u)) :
    let d := N - 1 - r*r
    ∃ (φ : (Fin d → ℝ) → X) (U : Set (Fin d → ℝ)), IsOpen U ∧ 0∈U ∧ φ 0=u ∧
      AnalyticOnNhd ℝ φ U ∧ (∀ y∈U, Injective (fderiv ℝ φ y)) ∧
      (∀ y∈U, pivot.read (φ y)=1) ∧ (∀ y∈U, finrank ℝ (rightAt W C (φ y))=r) ∧
      ∀ y∈U, Surjective (intrinsicTerminalSchur W P C (φ y)) := by
  subst N
  exact original_intrinsic_regular_sheet W C square P pivot u hu rank schur

end Operators

open Bundle Manifold Matrix CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators InnerProductSpace TensorProduct Bundle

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

open CategoryTheory
open scoped Manifold

local notation "UnitSlow" => M × Icc (0 : ℝ) 1
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

set_option maxHeartbeats 1400000 in
/-- Through a normalized regular direction of the actual measured
pencil there is a full local real analytic sheet. Its bad charts use
the same elected raw rotation, original labels and original integer mask. -/
theorem MaterialKernelPatch.original_regular_direction_bad_charts
    (tail : 1000000000≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {κ : ℝ} (geom : Runtime κ) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (second : (P.rawRead (q,s.1)).2=s.2) (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (pivot : CubicWitnessPivot Cov ℝ)
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,(q,φ w)∉P.ambientFailures b (fun _ => pivot) univ imm)
    (u : Cov) (normalized : pivot.read u=1) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    finrank ℝ (rightAt W C₀ u)=96 → Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ u) →
    ∃ (φ : RealChartSpace Dim₄ → Cov) (U : Set (RealChartSpace Dim₄)),
      IsOpen U ∧ 0∈U ∧ φ 0=u ∧ AnalyticOnNhd ℝ φ U ∧
      (∀ y∈U,Injective (fderiv ℝ φ y)) ∧ (∀ y∈U,pivot.read (φ y)=1) ∧
      (∀ y∈U,finrank ℝ (rightAt W C₀ (φ y))=96) ∧
      (∀ y∈U,Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ (φ y))) ∧
      ∃ (I : Type) (_ : Countable I),
        Nonempty (IntrinsicCubicBadCharts W C₀ (P.cubicBeta s) (P.cubicMask s) φ U I) := by
  intro W hs C₀ rank schur
  obtain ⟨dimX,_,square,_⟩ := P.original_direction_geometry b g ((by decide : 2 ≤ 1000000000).trans tail) imm geom q s hq onto
  obtain ⟨φ,U,openU,base,center,analytic,immersed,normed,exactRank,ontoP⟩ :=
    regularSheetAtDimension (N := n) (r := 96) W C₀ dimX
      (square.trans dimX.symm) (RegSpace P s) pivot u normalized rank schur
  refine ⟨φ,U,openU,base,center,analytic,immersed,normed,exactRank,ontoP,?_⟩
  exact P.original_intrinsic_cubic_bad_charts b g tail imm geom q s hq second onto pivot fiber U openU φ
    analytic immersed normed exactRank ontoP

private theorem regularWindowTail {m : ℕ} (h : nativeComplexDirectionThreshold ≤ m) :
    1000000000 ≤ m :=
  (by norm_num : 1000000000 ≤ (2*(100*13603)+1)^2).trans ((le_max_right _ _).trans h)

set_option maxHeartbeats 1400000 in
/-- Use the original positive coupling window before choosing a raw
rotation or a material patch. On that same rotation the full velocity
is its second chart readout and the compression is onto by its actual
kernel graph. The complex radical bounds below apply to the compressed
forms that enter the cubic sheet at this point. -/
theorem original_regular_cubic_charts_on_window
    (hn : nativeComplexDirectionThreshold ≤ n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (paid : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧ ∃ ε' ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε' κ ∧
      ∀ {ord : lo ≤ hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
        {markChart : ChartSpace → UnitMark}
        (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B markChart)
        (q : Parameter) (v : ChartSpace) (inSource : (q,v)∈P.rawSource)
        (pivot : CubicWitnessPivot Cov ℝ),
        (∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
          (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (u : Fin 4 → RealChartSpace Dim₄),
          IsOpen T → u∈T → ContDiffAt ℝ ∞ φ u → Injective (fderiv ℝ φ u) →
            ∃ w∈T,(q,φ w)∉P.ambientFailures b (fun _ => pivot) univ imm) →
        ∀ u : Cov, pivot.read u = 1 →
          let s := (v,(P.rawRead (q,v)).2)
          let hs := P.within_support (materialRawDecode (n := n) q,v) inSource
          let W := Forms b P s
          let C₀ := P.cubicCompression b q s hs imm
          finrank ℝ (rightAt W C₀ u) = 96 → Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ u) →
          ∃ (c : «D».atlas.centers) (hx : (markChart v).1.1 ∈ (extChartAt IM (c : M)).source),
            «D».atlas.bump c (markChart v).1.1 = 1 ∧
            let basis := (materialCoframe b hx).map (P.cotangentReindex s hs).symm
            let residual := cubicComplexResidual basis W C₀
            finrank ℝ C₀.ker = n ∧
            (∀ a : Fin n → ℂ, a ≠ 0 → finrank ℂ
              (complexPencilRadical residual (Submodule.span ℂ ({a} : Set _))) ≤
                n-1+13603*(Nat.sqrt n+1)) ∧
            (∀ a : Fin 2 → Fin n → ℂ, LinearIndependent ℂ a →
              finrank ℂ (complexPencilRadical residual (Submodule.span ℂ (range a))) ≤
                13603*(Nat.sqrt n+1)) ∧
            ∃ (φ : RealChartSpace Dim₄ → Cov) (O : Set (RealChartSpace Dim₄)),
              IsOpen O ∧ 0∈O ∧ φ 0=u ∧ AnalyticOnNhd ℝ φ O ∧
              (∀ y∈O,Injective (fderiv ℝ φ y)) ∧ (∀ y∈O,pivot.read (φ y)=1) ∧
              (∀ y∈O,finrank ℝ (rightAt W C₀ (φ y))=96) ∧
              (∀ y∈O,Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ (φ y))) ∧
              ∃ (J : Type) (_ : Countable J),
                Nonempty (IntrinsicCubicBadCharts W C₀ (P.cubicBeta s) (P.cubicMask s) φ O J) := by
  have tail := regularWindowTail hn
  obtain ⟨ε',he,κ,hκ,geom,atMark⟩ :=
    NativeMainlineWindow.complex_directions (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      «D» raw smooth z m ρ sf θ d ds b g lo hi δ C code paid upper hu
  refine ⟨nativeComplexDirectionThreshold_fee hn,ε',he,κ,hκ,geom,?_⟩
  intro ord radius B markChart P q v inSource pivot fiber u normalized s hs W C₀ corank regular
  have onto := P.compression_onto_on_rawSource b g imm geom q s inSource
  have dimension : finrank ℝ C₀.ker = n :=
    (P.original_direction_geometry b g ((by decide : 2 ≤ 1000000000).trans tail) imm geom q s inSource onto).2.2.1
  have sheet := P.original_regular_direction_bad_charts b g tail imm geom q s inSource rfl
    onto pivot fiber u normalized corank regular
  obtain ⟨c,hx,hp,same,sub,bounds⟩ :=
    P.complex_direction_geometry b imm q s inSource (atMark (sprayMark ord (markChart v))).2
  obtain ⟨one,two⟩ := bounds _ sub
  exact ⟨c,hx,hp,dimension,one,two,sheet⟩

end MaterialPatchProofs

#print axioms originalDirectionOperator_apply
#print axioms originalDirectionOperator_ker
#print axioms original_regular_normalized_sheet
#print axioms normalized_sheet_immersion
#print axioms original_regular_cubic_charts_on_window
#print axioms original_schur_normal_zero_iff
#print axioms original_schur_normal_onto_iff
#print axioms original_intrinsic_regular_sheet
#print axioms MaterialKernelPatch.original_regular_direction_bad_charts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
