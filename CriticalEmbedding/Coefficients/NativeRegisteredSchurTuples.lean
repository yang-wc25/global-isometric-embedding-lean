import CriticalEmbedding.Coefficients.NativeRadialExceptionalSet
import CriticalEmbedding.SignedPencils.P03.RawSchurGraphElection

/-! # Ordered restricted-Schur failures on the original compression

A normalized high branch first gives an immersed patch at the signed
test dimension. Minimizing the actual right nullity on it gives an
open constant-nullity patch. The radial image bound removes the radial
direction on a further open set. Both radical bases for all sixty-four
directions can then be chosen jointly, in the original kernel.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Tuples

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance registeredTupleGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)

private theorem patch_minimum_nullity {d : ℕ} (U : Set (RealChartSpace d)) (op : IsOpen U)
    (non : U.Nonempty) (φ : RealChartSpace d → X) (sφ : ContinuousOn φ U) :
    ∃ (V : Set (RealChartSpace d)) (r : ℕ), V⊆U ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ t∈V,finrank ℝ (rightAt W C (φ t))=r := by
  let A := fun t => originalDirectionOperator W C (φ t)
  let hits := fun k : ℕ => ∃ t∈U,finrank ℝ (A t).ker=k
  have has : ∃ k,hits k := by
    obtain ⟨t,ht⟩ := non
    exact ⟨_,t,ht,rfl⟩
  let r := Nat.find has
  obtain ⟨t₀,h₀,rank₀⟩ := Nat.find_spec has
  let V := {t∈U | (rankQBlockA (A t₀) (A t)).IsInvertible}
  have cA : ContinuousOn A U := (originalDirectionOperator W C).continuous.comp_continuousOn sφ
  have hV : IsOpen V := (ContinuousOn.isOpen_inter_preimage
    ((rankQBlockA_contDiff (A t₀)).continuous.comp_continuousOn cA) op
    ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  refine ⟨V,r,fun _ h => h.1,hV,⟨t₀,h₀,?_⟩,?_⟩
  · rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  · intro t ht
    have bound₁ := (rankQSchurKernelEquiv (A t₀) (A t) ht.2).finrank_eq
    have bound₂ := (rankQSchur (A t₀) (A t)).ker.finrank_le
    have low : r≤finrank ℝ (A t).ker := Nat.find_min' has ⟨t,ht.1,rfl⟩
    rw [←originalDirectionOperator_ker]
    change finrank ℝ (A t).ker=r
    change finrank ℝ (A t₀).ker=r at rank₀
    omega

private theorem nonradial_open {d : ℕ} (U : Set (RealChartSpace d)) (op : IsOpen U)
    (φ : RealChartSpace d → X) (sm : ContDiffOn ℝ ∞ φ U) :
    IsOpen {t∈U | φ t∉rightAt W C (φ t)} := by
  let A := fun t => originalDirectionOperator W C (φ t) (φ t)
  have cA : ContinuousOn A U :=
    ((originalDirectionOperator W C).continuous.comp_continuousOn sm.continuousOn).clm_apply sm.continuousOn
  have eq : {t∈U | φ t∉rightAt W C (φ t)}=U∩A ⁻¹' ({0} : Set _)ᶜ := by
    ext t
    change (t∈U ∧ φ t∉rightAt W C (φ t)) ↔ _
    rw [←originalDirectionOperator_ker W C (φ t)] <;> rfl
  rw [eq]
  exact cA.isOpen_inter_preimage op isClosed_singleton.isOpen_compl

private theorem registered_ordered_tuple {G r : ℕ} (P : Submodule ℝ X) (u : Fin G → X)
    (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (left : LinearIndependent ℝ (fun k : Fin G × Fin r => (L k.1 k.2 : C.ker)))
    (right : LinearIndependent ℝ (fun k : Fin G × Fin r => materialDirectionReading W (u k.1) (R k.1 k.2)))
    (away : ∀ i,u i∉rightAt W C (u i)) (bad : ∀ i,¬Surjective (intrinsicTerminalSchur W P C (u i))) :
    orderedSchurFailureTuple W P r C.ker.subtype u := by
  refine ⟨Subtype.val_injective,L,R,left,right,away,?_⟩
  intro i epi
  apply bad i
  have eq : framedSchurNormal W P C.ker.subtype (u i)=intrinsicTerminalSchur W P C (u i) := by
    ext p x y
    rfl
  exact eq ▸ epi

/-- The ordered test on a frame depends only on the actual kernel that
it parametrizes. No new choice of compression is needed. -/
theorem ordered_registered_of_kernel_range {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (T : K →ₗ[ℝ] W) (mono : Injective T) (same : T.range=C.ker)
    (P : Submodule ℝ X) {r G : ℕ} (u : Fin G → X)
    (bad : orderedSchurFailureTuple W P r C.ker.subtype u) :
    orderedSchurFailureTuple W P r T u := by
  let e : K ≃ₗ[ℝ] C.ker := (LinearEquiv.ofInjective T mono).trans (LinearEquiv.ofEq _ _ same)
  have F : C.ker.subtype.comp e.toLinearMap=T := by ext x; rfl
  simpa only [LinearEquiv.symm_symm,F] using orderedSchurFailureTuple_reindex W P C.ker.subtype u e.symm bad

/-- A branch of eligible high failures yields an open product patch of
joint failures in the actual ordered kernel frame. Both independence
conditions hold everywhere on that open product patch. -/
theorem original_ordered_high_patch {d J rank G low cap : ℕ}
    (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (square : finrank ℝ C.ker=finrank ℝ X)
    (sym : ∀ Q : W,∀ u v : X,Q.val u v=Q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (floor : ∀ Q : C.ker,Q≠0 → rank≤finrank ℝ (kernelForm W C Q).range)
    (fees : ∀ r,low≤r → r<cap → r*G+finrank ℝ X<d+rank ∧ r*G+J<d)
    (thin : differentiableImageCover {u : X | pivot.read u=1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u∈rightAt W C u ∨ cap≤finrank ℝ (rightAt W C u))} d)
    (U : Set (RealChartSpace d)) (φ : RealChartSpace d → X)
    (op : IsOpen U) (non : U.Nonempty) (smooth : ContDiffOn ℝ ∞ φ U)
    (imm : ∀ t∈U,Injective (fderiv ℝ φ t)) (within : ∀ t∈U,φ t∈highRegisteredSchurFailure W C P pivot low) :
    ∃ (r : ℕ) (O : Set (Fin G → RealChartSpace d)), low≤r ∧ r<cap ∧ IsOpen O ∧ O.Nonempty ∧
      ∀ z∈O,ContDiffAt ℝ ∞ (fun t : Fin G → RealChartSpace d => fun i => φ (t i)) z ∧
        Injective (fderiv ℝ (fun t : Fin G → RealChartSpace d => fun i => φ (t i)) z) ∧
        orderedSchurFailureTuple W P r C.ker.subtype (fun i => φ (z i)) := by
  obtain ⟨V,r,sub,vop,⟨z,hz⟩,level⟩ := patch_minimum_nullity W C U op non φ smooth.continuousOn
  obtain ⟨y,hy,good⟩ := cover_misses_immersed_patch _ thin V φ z vop hz
    (smooth.contDiffAt (op.mem_nhds (sub hz))) (imm z (sub hz))
  have high := within y (sub hy)
  have lo : low≤r := (level y hy) ▸ high.2.1
  have hi : r<cap := by
    by_contra! he
    exact good ⟨high.1,Or.inr (Or.inr ((level y hy).symm ▸ he))⟩
  have radial : φ y∉rightAt W C (φ y) := fun h => good ⟨high.1,Or.inr (Or.inl h)⟩
  let M := {t∈V | φ t∉rightAt W C (φ t)}
  have subM : M⊆U := fun _ h => sub h.1
  have hM : IsOpen M := nonradial_open W C V vop φ (smooth.mono sub)
  obtain ⟨O,hO,live,_,mates⟩ := exists_open_independent_projective_direction_tuples W C dimW square sym J rank
    single double floor M hM ⟨y,hy,radial⟩ φ (smooth.mono subM) (fun t ht => imm t (subM ht))
    pivot.read.toContinuousLinearMap (fun t ht => (within t (subM ht)).1) (fun t ht => level t ht.1)
    G (fees r lo hi).1 (fees r lo hi).2
  refine ⟨r,O,lo,hi,hO,live,?_⟩
  intro z hz
  obtain ⟨inM,mono,L,R,hL,hR⟩ := mates z hz
  refine ⟨contDiffAt_pi.mpr (fun i => (smooth.contDiffAt (op.mem_nhds (subM (inM i)))).comp z
    (ContinuousLinearMap.proj i : (Fin G → RealChartSpace d) →L[ℝ] RealChartSpace d).contDiff.contDiffAt),
    mono,registered_ordered_tuple W C P _ L R hL hR (fun i => (inM i).2)
      (fun i => (within _ (subM (inM i))).2.2)⟩

/-- A simultaneous escape from ordered failures controls the full
normalized high locus on one material fiber. The designated frame may
be any injective presentation of the actual compression kernel. -/
theorem original_high_cover_of_ordered_escape {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (T : K →ₗ[ℝ] W) (mono : Injective T) (same : T.range=C.ker)
    {d J rank G low cap : ℕ} (P : Submodule ℝ X) (j : Fin (finrank ℝ X))
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (square : finrank ℝ C.ker=finrank ℝ X)
    (sym : ∀ Q : W,∀ u v : X,Q.val u v=Q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (floor : ∀ Q : C.ker,Q≠0 → rank≤finrank ℝ (kernelForm W C Q).range)
    (fees : ∀ r,low≤r → r<cap → r*G+finrank ℝ X<d+rank ∧ r*G+J<d)
    (thin : differentiableImageCover {u : X | (originalMaterialPivot j).read u=1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u∈rightAt W C u ∨ cap≤finrank ℝ (rightAt W C u))} d)
    (escape : ∀ (r : ℕ),low≤r → r<cap →
      ∀ (O : Set (Fin G → RealChartSpace d)) (φ : (Fin G → RealChartSpace d) → Fin G → X)
        (z : Fin G → RealChartSpace d),IsOpen O → z∈O → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
          ∃ y∈O,¬orderedSchurFailureTuple W P r T (φ y)) :
    differentiableImageCover (highRegisteredSchurFailure W C P (originalMaterialPivot j) low) d := by
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let S := highRegisteredSchurFailure W C P (originalMaterialPivot j) low
  obtain ⟨I,cI,b,eq⟩ := original_high_schur_analytic_branches W C square P j low
  letI : Countable I := cI
  let A := ULift.{u} {i : I // (b i).domain.Nonempty}
  have within (i : I) (x : X) (hx : x∈e.symm '' (b i).image) : x∈S := by
    obtain ⟨y,hy,rfl⟩ := hx
    change y∈e.symm ⁻¹' S
    rw [eq]
    exact mem_iUnion.mpr ⟨i,hy⟩
  have dim (i : A) : (b i.down.val).dim<d := by
    by_contra! large
    obtain ⟨U,φ,op,live,sm,immersed,«on»⟩ := slice_radial_branch e.symm _ large i.down.property
    obtain ⟨r,O,lr,rc,ho,⟨z,hz⟩,bad⟩ := original_ordered_high_patch W C P (originalMaterialPivot j)
      dimW square sym single double floor fees thin U φ op live sm immersed (fun t ht => within _ _ («on» t ht))
    obtain ⟨y,hy,notBad⟩ := escape r lr rc O (fun v i => φ (v i)) z ho hz (bad z hz).1 (bad z hz).2.1
    exact notBad (ordered_registered_of_kernel_range W C T mono same P _ (bad y hy).2.2)
  refine ⟨A,inferInstance,fun i => (b i.down.val).dim,fun i => (b i.down.val).domain,
    fun i => e.symm ∘ (b i.down.val).map,dim,?_,?_⟩
  · intro i
    exact e.symm.differentiable.comp_differentiableOn fun y hy =>
      ((b i.down.val).analytic y hy).differentiableAt.differentiableWithinAt
  · intro x hx
    have mem : e x∈e.symm ⁻¹' S := by simpa only [mem_preimage,e.symm_apply_apply] using hx
    obtain ⟨i,z,hz,hx⟩ := mem_iUnion.mp (eq ▸ mem)
    exact ⟨ULift.up ⟨i,z,hz⟩,z,hz,(congrArg e.symm hx).trans (e.symm_apply_apply x)⟩

theorem original_64_ordered_fees {n : ℕ} (tail : 1000000000000≤n)
    (topology : signedHighNodeThreshold96≤n) (r : ℕ) (cap : r<2*(Nat.sqrt n+1)) :
    r*64+n<n-(pencilTestDim 96 n+1)+97*n/100 ∧
      r*64+13603*(Nat.sqrt n+1)<n-(pencilTestDim 96 n+1) := by
  have size := (signedHighNodeThreshold96_spec topology).2
  have root : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have bound : 1000000*Nat.sqrt n≤n := (Nat.mul_le_mul_right (Nat.sqrt n) root).trans
    (by simpa only [pow_two] using Nat.sqrt_le' n)
  omega

private theorem registeredHighAtRank {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (T : K →ₗ[ℝ] W) (mono : Injective T) (same : T.range = C.ker)
    {n : ℕ} (tail : 1000000000000 ≤ n) (topology : signedHighNodeThreshold96 ≤ n)
    (P : Submodule ℝ X) (j : Fin (finrank ℝ X))
    (dimX : finrank ℝ X = n) (dimW : finrank ℝ W = 2*n-1) (square : finrank ℝ C.ker = n)
    (sym : ∀ Q : W, ∀ u v : X, Q.val u v = Q.val v u)
    (single : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ n-1+13603*(Nat.sqrt n+1))
    (double : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel W u v) ≤ 13603*(Nat.sqrt n+1))
    (floor : ∀ Q : C.ker, Q ≠ 0 → 97*n/100 ≤ finrank ℝ (kernelForm W C Q).range)
    (thin : differentiableImageCover {u : X | (originalMaterialPivot j).read u = 1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u ∈ rightAt W C u ∨ 2*(Nat.sqrt n+1) ≤ finrank ℝ (rightAt W C u))}
      (n-(pencilTestDim 96 n+1)))
    (escape : ∀ r, 96 ≤ r → r < 2*(Nat.sqrt n+1) →
      ∀ (O : Set (Fin 64 → RealChartSpace (n-(pencilTestDim 96 n+1))))
        (F : (Fin 64 → RealChartSpace (n-(pencilTestDim 96 n+1))) → Fin 64 → X)
        (z : Fin 64 → RealChartSpace (n-(pencilTestDim 96 n+1))), IsOpen O → z ∈ O →
          ContDiffAt ℝ ∞ F z → Injective (fderiv ℝ F z) → ∃ y ∈ O, ¬orderedSchurFailureTuple W P r T (F y)) :
    differentiableImageCover (highRegisteredSchurFailure W C P (originalMaterialPivot j) 96)
      (n-(pencilTestDim 96 n+1)) := by
  refine original_high_cover_of_ordered_escape W C T mono same
    (d := n-(pencilTestDim 96 n+1)) (J := 13603*(Nat.sqrt n+1)) (rank := 97*n/100)
    (G := 64) (low := 96) (cap := 2*(Nat.sqrt n+1)) P j
    ?_ (square.trans dimX.symm) sym ?_ double floor ?_ thin escape
  · rwa [dimX]
  · simpa only [dimX] using single
  · intro r _ cap
    simpa only [dimX] using original_64_ordered_fees tail topology r cap

private theorem graphFrameInjective {K H Y : Type*} (e : K × H → Y) (he : Injective e) (g : K → H) :
    Injective (fun x => e (x,g x)) :=
  fun _ _ h => congrArg Prod.fst (he h)

end Tuples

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
local notation "G" => (Probe «D».atlas → ℝ)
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



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta (P := P) s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

/-- The ordered frame here has the original unsheared graph slope.
Its range equals the kernel of the compression used by the signed
pencil at this same raw value, material mark and velocity. -/
def MaterialKernelPatch.registeredOrderedFrame (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) :
    ModelKer P →ₗ[ℝ] Forms b P s :=
  let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
  let j := (Split P).toLinearEquiv.trans (P.formEquiv b s hs)
  unshearedSchurFrame (Forms b P s) j (P.rawRead (q,s.1)).1

theorem MaterialKernelPatch.registeredOrderedFrame_image (q : Parameter) (s : Point P)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let T := P.registeredOrderedFrame b q s hq
    Injective T ∧ T.range=C₀.ker := by
  intro hs C₀ T
  constructor
  · let j := (Split P).toLinearEquiv.trans (P.formEquiv b s hs)
    exact graphFrameInjective j j.injective (P.rawRead (q,s.1)).1
  · change ((P.formEquiv b s hs).toLinearMap.comp
      (supportedKernelParametrization (BaseOp P) P.center_onto (P.compression (materialRawDecode (n := n) q,s.1))).toLinearMap).range=C₀.ker
    rw [LinearMap.range_comp]
    exact (P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2).trans
      (P.cubicCompression_ker b q s hs imm).symm

/-- For almost every original raw rotation, an ordered-tuple escape
on its moving form frame gives the entire exceptional-image cover
needed for the signed test plane. The finite radius on the tuple
nullity and all numeric prices are discharged on that same raw fiber. -/
theorem MaterialKernelPatch.ae_registered_high_cover_of_ordered_escape
    (tail : 1000000000000≤n) (topology : signedHighNodeThreshold96≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (s : Point P) (hq : (q,s.1)∈P.rawSource),
      Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)) →
        let W := Forms b P s
        let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
        let C₀ := P.cubicCompression b q s hs imm
        let T := P.registeredOrderedFrame b q s hq
        (∀ r,96≤r → r<2*(Nat.sqrt n+1) →
          ∀ (O : Set (Fin 64 → RealChartSpace Dim)) (F : (Fin 64 → RealChartSpace Dim) → Fin 64 → Cov)
            (z : Fin 64 → RealChartSpace Dim),IsOpen O → z∈O → ContDiffAt ℝ ∞ F z →
            Injective (fderiv ℝ F z) → ∃ y∈O,¬orderedSchurFailureTuple W (Reg s) r T (F y)) →
        ∀ j : Fin (finrank ℝ Cov),differentiableImageCover
          (highRegisteredSchurFailure W C₀ (Reg s) (originalMaterialPivot j) 96) Dim := by
  filter_upwards [P.ae_preliminary_direction_cover b g tail topology imm geom hf hflag hsite] with q pre
  intro s hq onto W hs C₀ T avoid j
  have geo := P.original_direction_geometry b g ((by decide : 2≤1000000000000).trans tail)
    imm geom q s hq onto
  have frame := P.registeredOrderedFrame_image b q s hq imm
  exact registeredHighAtRank W C₀ T frame.1 frame.2 tail topology (Reg s) j
    geo.1 geo.2.1 geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 geo.2.2.2.2.2.1 geo.2.2.2.2.2.2
    ((pre s hq onto).2 (originalMaterialPivot j) (Nat.sqrt n+1) (Nat.lt_succ_sqrt n).le) avoid

end MaterialPatchProofs

#print axioms ordered_registered_of_kernel_range
#print axioms original_ordered_high_patch
#print axioms original_high_cover_of_ordered_escape
#print axioms original_64_ordered_fees
#print axioms MaterialKernelPatch.registeredOrderedFrame
#print axioms MaterialKernelPatch.registeredOrderedFrame_image
#print axioms MaterialKernelPatch.ae_registered_high_cover_of_ordered_escape

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
