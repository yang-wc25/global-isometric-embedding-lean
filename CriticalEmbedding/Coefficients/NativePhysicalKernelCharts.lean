import CriticalEmbedding.NewBatch05.TorusSmoothness
import CriticalEmbedding.Coefficients.NativePhysicalSphereSpray
import CriticalEmbedding.Stress.ReferenceNormalSprayChartDimensions
import CriticalEmbedding.Stress.ReferenceNormalSprayCurrentKernelGraph
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Kernel charts and the angular velocities of the actual physical sphere spray

The material optional-row floor separates the original held stresses. The two
integer-character readings and the held and optional Hom sections are smooth
on the closed pulse slab. At each raw parameter in the elected ball the
actual compression kernel and all angular velocities move submersively. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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

private theorem mapKernelOfReading {A B C : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (e : A ≃ₗ[ℝ] B)
    (L : A →ₗ[ℝ] C) (R : B →ₗ[ℝ] C) (read : ∀ w, L w = R (e w)) :
    L.ker.map e.toLinearMap = R.ker := by
  ext t
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (read w).symm.trans hw
  · intro ht
    refine ⟨e.symm t,?_,e.apply_symm_apply t⟩
    change L (e.symm t) = 0
    rw [read,e.apply_symm_apply]
    exact ht

private theorem surjectiveOfReading {A B Y : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (e : A ≃ₗ[ℝ] B) (L : A → Y) (R : B → Y)
    (read : ∀ w,L w=R (e w)) (h : Surjective R) : Surjective L := by
  intro y
  obtain ⟨v,hv⟩ := h y
  exact ⟨e.symm v,(read _).trans ((congrArg R (e.apply_symm_apply v)).trans hv)⟩

private theorem reindexedSurjective {I J X : Type*} (e : I ≃ J) (F : X → J → ℝ)
    (onto : Surjective F) : Surjective (fun x i => F x (e i)) := by
  intro y
  obtain ⟨x,hx⟩ := onto (fun j => y (e.symm j))
  exact ⟨x,funext fun i => (congrFun hx (e i)).trans (congrArg y (e.symm_apply_apply i))⟩

private theorem rowSumInCoordinates {I A B V : Type*} [Fintype I]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : A ≃L[ℝ] B) (L : I → B →L[ℝ] ℝ)
    (v : I → V) (w : A) :
    (∑ i : I,((L i).comp e.toContinuousLinearMap).smulRight (v i)) w =
      (∑ i : I,(L i).smulRight (v i)) (e w) := by
  simp only [ContinuousLinearMap.sum_apply,Finset.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]

private theorem detectsOfFloor {J V : Type*} [Fintype J] [Zero V] {n : ℕ}
    (e : Fin (4*n) ≃ J) (row : J → ℝ) (w : V) {cost : ℝ}
    (pos : w≠0 → 0<cost)
    (floor : ∀ s : Finset J,s.card=(31*n+9)/10 → cost≤∑ i∈s,(row i)^2)
    (vanish : ∀ i,row (e i)=0) : w=0 := by
  have room : (31*n+9)/10 ≤ (Finset.univ : Finset J).card := by
    rw [Finset.card_univ,←Fintype.card_congr e,Fintype.card_fin]
    omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq room
  have zero (j : J) : row j=0 := by simpa only [Equiv.apply_symm_apply] using vanish (e.symm j)
  have bound : cost≤0 := by
    simpa only [zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero] using floor s hs
  exact Classical.byContradiction fun hw => (pos hw).not_ge bound

private theorem ambientRankOfRestriction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (A : X →L[ℝ] Y) (N : Submodule ℝ Y)
    (mem : ∀ x,A x∈N) {r : ℕ} (h : r≤Module.finrank ℝ (A.codRestrict N mem).toLinearMap.range) :
    r≤Module.finrank ℝ A.toLinearMap.range := by
  have eq : A.toLinearMap=N.subtype.comp (A.codRestrict N mem).toLinearMap := rfl
  rw [eq,LinearMap.range_comp,Submodule.finrank_map_subtype_eq]
  exact h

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

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

private theorem smoothHarmonicRead (k : Fin (n/20) → ℤ) (j : Fin 2) :
    ContMDiff MarkModel 𝓘(ℝ,FourEnergy) ∞ (fun v : UnitMark =>
      ![Stress.fourHarmonicAccelerationColumn (markedIntegerAngle k v.2),
        Stress.fourHarmonicAccelerationVelocity (markedIntegerAngle k v.2)] j) := by
  let angle (v : UnitMark) := markedIntegerAngle k v.2
  have sndSm : ContMDiff MarkModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1)) ∞
      (Prod.snd : UnitMark → Angles) := contMDiff_snd
  have angleSm : ContMDiff MarkModel (𝓡 1) ∞ angle := by
    have ch := ((NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial
      (Fin (n/20)) ∞).1 k).1.comp sndSm
    simpa only [Function.comp_def, integerRowCharacter_apply, angle, markedIntegerAngle] using ch
  fin_cases j
  · change ContMDiff MarkModel 𝓘(ℝ,FourEnergy) ∞
      (fun v : UnitMark => Stress.fourHarmonicAccelerationColumn (angle v))
    exact Stress.fourHarmonicAcceleration_readings.1.comp angleSm
  · change ContMDiff MarkModel 𝓘(ℝ,FourEnergy) ∞
      (fun v : UnitMark => Stress.fourHarmonicAccelerationVelocity (angle v))
    exact Stress.fourHarmonicAcceleration_readings.2.1.comp angleSm

private theorem sourceSquare_covector (x : M) (φ : M → ℝ) (Q : Old x) :
    sourceSquare x φ Q=supportedRankCovectorSquare (mfderiv IM 𝓘(ℝ) φ x).toLinearMap
      (stressFiberEquiv IM M x Q) := by
  let ξ := (tangentSpaceCastModel 𝓘(ℝ) (φ x)).toContinuousLinearMap.comp (mfderiv IM 𝓘(ℝ) φ x)
  have eq : ξ.toLinearMap=(mfderiv IM 𝓘(ℝ) φ x).toLinearMap := LinearMap.ext fun _ => rfl
  change referenceNormalSprayStressQuadratic IM M x Q ξ=_
  simpa only [eq] using (referenceNormalSprayStressQuadratic_spec (I := IM) x).2 Q ξ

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'

open CategoryTheory
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

/-- Smoothness of both vector readings includes their second harmonics at the
endpoints of the actual pulse interval. -/
theorem sprayTwoReads_smooth (i : Label) (j : Fin 2) :
    ContMDiff MarkModel 𝓘(ℝ,FourEnergy) ∞ (fun v : UnitMark => sprayTwoReads z v i j) := by
  exact smoothHarmonicRead (M := M) (n := n) (z.oldRows (ℓ i)) j

/-- The whole held matrix and each masked old row are smooth Hom sections
for the actual integer table, including the pulse row and the third master mode. -/
theorem spray_physical_rows_smooth (ord : lo≤hi) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j)) (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) :
    ContMDiff MarkModel (ModelWithCorners.prod IM 𝓘(ℝ,SF →L[ℝ] (HeldIndex → ℝ))) ∞
      (fun v : UnitMark => TotalSpace.mk' (SF →L[ℝ] (HeldIndex → ℝ)) (E := HomTo (HeldIndex → ℝ)) v.1.1 (Held ord v)) ∧
    ∀ i,ContMDiff MarkModel (ModelWithCorners.prod IM 𝓘(ℝ,SF →L[ℝ] ℝ)) ∞
      (fun v : UnitMark => TotalSpace.mk' (SF →L[ℝ] ℝ) (E := HomTo ℝ) v.1.1 (Row v i)) := by
  let φ (i : HeldIndex) (x : M) := Sol x (sprayHeldIndex «D» i)
  let diagonal (i : HeldIndex) (v : UnitMark) :=
    pulseDiagonal (Fin.last «D».beforePulse) (sprayPulse lo hi ord v.1.2).val (sprayHeldIndex «D» i)
  let amp (i : HeldIndex) (v : UnitMark) :=
    siteAmplitude (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) d (sprayHeldIndex «D» i) v.1.1
  let mask (i : Label) (v : UnitMark) := installedOptionalMask «D» sf ds (ℓ i) v.1.1
  have cm : ContMDiff MarkModel IM ∞ (fun v : UnitMark => v.1.1) := contMDiff_fst.fst
  have ca : ContMDiff MarkModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1)) ∞ (Prod.snd : UnitMark → Angles) := contMDiff_snd
  have cd (i) : ContMDiff MarkModel 𝓘(ℝ,ℝ) ∞ (diagonal i) := by
    by_cases eq : sprayHeldIndex «D» i=Fin.last «D».beforePulse
    · simp only [diagonal,pulseDiagonal,if_pos eq]
      exact ((spraySlow_smooth (M := M) ord).snd.comp contMDiff_fst)
    · simp only [diagonal,pulseDiagonal,if_neg eq]
      exact contMDiff_const
  obtain ⟨H,R,hH,hR,eqH,eqR⟩ :=
    referenceNormalSpray_exists_contMDiff_leading_held_masked_rows
      (I := IM) (IX := MarkModel) (M := M) («Y» := UnitMark)
      (n/20) ((n-2)*(n-1)/2) (count n) (colors n) (4*n) univ _ cm.contMDiffOn _ ca.contMDiffOn
      (masterSlowMap axis raw) (masterSlowMap_smooth axis raw hf) φ
      (fun i => (contMDiff_pi_module_iff.mp hsol) (sprayHeldIndex «D» i))
      (fun a l => sprayMasterRow z a l 0) (fun a l => sprayMasterRow z a l 1)
      (fun i => z.oldRows (ℓ i)) (fun i => recv (sprayHeldIndex «D» i)) diagonal amp mask
      (fun i => (cd i).contMDiffOn) (fun i => ((siteAmplitude_contMDiff upperSiteLabel d hinner _).comp cm).contMDiffOn)
      (fun i => ((installedOptionalMask_smooth «D» sf ds hflag hsite _).comp cm).contMDiffOn)
      δ C (fun i => Detector (sprayHeldIndex «D» i))
  have heldEq : H=Held ord := by
    funext v
    apply ContinuousLinearMap.ext
    intro Q
    funext i
    apply (eqH v Q i).trans
    simpa only [sprayMode,sourceSquare_covector,amp,diagonal,φ] using
      (sprayHeld_natural «D» raw z m ρ θ d ds ε δ C code ord v Q i).symm
  have rowEq : R=Row := by
    funext v i
    apply ContinuousLinearMap.ext
    intro Q
    apply (eqR v Q i).trans
    simpa only [sourceSquare_covector,mask] using (sprayRow_natural «D» raw z sf ds v Q i).symm
  exact ⟨heldEq ▸ contMDiffOn_univ.mp hH,fun i => rowEq ▸ contMDiffOn_univ.mp (hR i)⟩

/-- The original metric floor makes the full batch of masked optional
rows separate every point of the very same held kernel. -/
theorem spray_held_kernel_detects (ord : lo≤hi) {κ : ℝ} (hκ : 0<κ)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε κ)
    (v : UnitMark) (w : (Held ord v).ker) (hw : ∀ i,Row v i w.val=0) : w=0 := by
  have oldMem : w.val ∈ (Hold (sprayMark ord v)).ker :=
    (sprayHeld_ker «D» raw z m ρ θ d ds ε δ C code ord v).le w.property
  exact detectsOfFloor (sprayLabel n) (fun i => originalMaskedOptional (I := IM) «D» raw z sf ds v.1.1 i w.val)
    w (fun h => mul_pos hκ (stressMetricForm_pos g v.1.1 w.val (fun eq => h (Subtype.ext eq))))
    (fun s hs => floor (sprayMark ord v) s hs w.val oldMem) hw

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)
local notation "HW" ord:arg v:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ
  (LinearMap.ker (ContinuousLinearMap.toLinearMap (Held ord v)))))

/-- Euclidean coordinates for the held stresses at a fixed mark. The norm on
the original symmetric-square quotient need not be Hilbertian. -/
def sprayHeldCoordinates (ord : lo≤hi) (v : UnitMark) : HW ord v ≃L[ℝ] (Held ord v).ker :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ (Held ord v).ker) => ℝ))).trans
    ((Module.finBasis ℝ (Held ord v).ker).equivFun.toContinuousLinearEquiv).symm

local notation "eHeld" => sprayHeldCoordinates «D» raw z m ρ θ d ds ε δ C code

/-- Graph coordinates live on the kernel of the physical compression. Its
image under the two actual changes of held coordinates is exactly the kernel
of the original weak Fourier measurement for each raw table. -/
def NativeCurrentKernelGraph (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (q : Raw) (v : UnitMark) : Prop :=
  let Ω := Ωat B radius ord
  let coord := eHeld ord v
  let oldCoord := coord.toLinearEquiv.trans (LinearEquiv.ofEq _ _
    (sprayHeld_ker «D» raw z m ρ θ d ds ε δ C code ord v))
  let rows := fun i => ((Row v i).comp (Held ord v).ker.subtypeL).comp coord.toContinuousLinearMap
  ∃ hΩ : ∀ p i j,Ω p v.1 i (sprayTwoReads z v i j)∈Nrm v.1.1,
    let «G» := fun (p : Raw) (i : Label) (j : Fin 2) =>
      (⟨Ω p v.1 i (sprayTwoReads z v i j),hΩ p i j⟩ : Nrm v.1.1)
    let comp := fun p => ∑ i : Label,(rows i).smulRight («G» p i 0)
    ∃ onto : Surjective (comp q),
      (∀ p,(comp p).ker.map oldCoord.toLinearMap =
        (wk (fun l => columnCoordinates (Ω p v.1 ((sprayLabel n).symm l))) (sprayMark ord v)).ker) ∧
      Module.finrank ℝ (comp q).ker=n ∧
      Module.finrank ℝ ((comp q).ker →L[ℝ] (comp q).kerᗮ)=n*(n-1) ∧
      let graph := fun p => (supportedRankKernelGraph (comp q) onto (comp p),fun i => «G» p i 1)
      HasFDerivAt graph (fderiv ℝ graph q) q ∧ Surjective (fderiv ℝ graph q)

/-- The graph submersion follows from the derivative on the same raw ball.
The coordinate dimension and the kernel equality both concern the original
reference immersion, its masked old rows and the original compression. -/
theorem current_kernel_graph_at (ord : lo≤hi) (hn : 2≤n) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (q : Raw) (v : UnitMark) (imm : Injective (mfderiv IM 𝓘(ℝ,Amb) f v.1.1))
    (hh : Surjective (Hold (sprayMark ord v))) {κ : ℝ} (hκ : 0<κ)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε κ)
    (normal : ∀ p i t,(Ωat B radius ord) p v.1 i t∈Nrm v.1.1)
    (epi : Surjective (wk (fun l => columnCoordinates ((Ωat B radius ord) q v.1 ((sprayLabel n).symm l))) (sprayMark ord v))) :
    let «G» := fun (p : Raw) (i : Label) (j : Fin 2) =>
      ((Ωat B radius ord) p v.1 i).codRestrict (Nrm v.1.1) (normal p i) (sprayTwoReads z v i j)
    (HasFDerivAt «G» (fderiv ℝ «G» q) q ∧ Surjective (fderiv ℝ «G» q)) →
    NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B q v := by
  intro «G» hG
  unfold NativeCurrentKernelGraph
  intro Ω e old rows
  let hΩ (p i j) := normal p i (sprayTwoReads z v i j)
  refine ⟨hΩ,?_⟩
  intro G' comp
  let oldRead (p : Raw) := wk (fun l => columnCoordinates (Ω p v.1 ((sprayLabel n).symm l))) (sprayMark ord v)
  have read (p : Raw) (w : HW ord v) : comp p w=oldRead p (old w) :=
    (rowSumInCoordinates e (fun i => (Row v i).comp (Held ord v).ker.subtypeL)
      (fun i => G' p i 0) w).trans
      (spray_compression_eq (f := f) «D» raw z m ρ sf θ d ds ε δ C code ord v (Ω p v.1) (normal p) (e w))
  have onto : Surjective (comp q) := surjectiveOfReading old (comp q) (oldRead q) (read q) epi
  refine ⟨onto,fun p => mapKernelOfReading old (comp p).toLinearMap (oldRead p).toLinearMap (read p),?_⟩
  · have hHeld : Surjective (Held ord v) :=
      reindexedSurjective (sprayHeldIndex «D») (Hold (sprayMark ord v)) hh
    have dims := referenceNormalSpray_physical_signedKernel_chart_finranks n hn f v.1.1 imm
      (Held ord v).toLinearMap hHeld e.toLinearEquiv (comp q) onto
    refine ⟨dims.2.2.1,dims.2.2.2.1,?_⟩
    intro graph
    have detect (w : HW ord v) (h : ∀ i,rows i w=0) : w=0 := by
      apply e.injective
      rw [map_zero]
      exact spray_held_kernel_detects «D» raw z m ρ sf θ d ds ε δ C code g ord hκ floor v (e w) h
    exact referenceNormalSprayGlobalFamily_hasSurjectiveFDerivAt_currentKernelGraph_readings
      (I := IM) f (Prod.fst : UnitSlow → M) (Rads radius ord) (fun _ _ => (1:ℝ))
      (Coeffs B ord) v.1 (sprayTwoReads z v) rows detect q hΩ hG onto

/-- Every point and every pulse-torus mark in one raw ball use the same
spray that preserves the radii, ranks and the physical Fourier epimorphisms. -/
theorem physical_spray_current_graphs (ord : lo≤hi) (hn : 2≤n) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hh : ∀ k : Marks,Surjective (Hold k)) {κ : ℝ} (hκ : 0<κ)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε κ)
    (ball : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B) :
    let Ω := Ωat B radius ord
    ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
      (∀ i,seedColumnEnergy (Ω q v.1 i)=((Rads radius ord) i v.1)^2) ∧
      (∀ i,3≤Module.finrank ℝ (Ω q v.1 i).toLinearMap.range) ∧
      Surjective (wk (fun i => columnCoordinates (Ω q v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
      NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B q v := by
  intro Ω
  obtain ⟨hΩ,_,_,energy,a,ha,all⟩ := ball
  refine ⟨a,ha,?_⟩
  intro q hq v
  obtain ⟨rank,epi,hG,dG⟩ := all q hq v
  refine ⟨energy q v.1,?_,epi,?_⟩
  · exact fun i => ambientRankOfRestriction (Ω q v.1 i) (Nrm v.1.1) (hΩ q v.1 i) (rank i)
  · exact current_kernel_graph_at «D» raw z m ρ sf θ d ds ε δ C code g ord hn radius B q v (imm _)
      (hh _) hκ floor (fun p i => hΩ p v.1 i) epi ⟨hG,dG⟩

/-- The same original comparison and the same positive coupling elect one
coefficient table with graph and speed freedom at every material mark. The
row-detection floor is obtained at that coupling from the funded held window. -/
theorem elect_current_graphs_from_original_comparison (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε' y.1 y.2 E.fourier (fun i => radius i (y.1,y.2.val))))) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B ∧
          ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
            (∀ i,seedColumnEnergy ((Ωat B radius ord) q v.1 i)=((Rads radius ord) i v.1)^2) ∧
            (∀ i,3≤Module.finrank ℝ ((Ωat B radius ord) q v.1 i).toLinearMap.range) ∧
            Surjective (SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f
              (fun i => columnCoordinates ((Ωat B radius ord) q v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
            NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B q v := by
  obtain ⟨η,hη,select⟩ := elect_physical_spray_from_original_comparison (b := b) («D» := «D»)
    (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g)
    ord hn href imm hf hflag hsite hinner win
  obtain ⟨a,κ,ha,hκ,floor⟩ := NativeExactHeldWindow.original_optional_floor «D» raw z sf ds b m ρ θ d g lo hi δ C code win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,_,paid⟩ := win
  refine ⟨min η (min a a₀),lt_min hη (lt_min ha ha₀),?_⟩
  intro ε' he
  obtain ⟨E,atE⟩ := select ε' ⟨he.1,he.2.trans (min_le_left _ _)⟩
  have hbound : ε'≤min a a₀ := he.2.trans (min_le_right _ _)
  have hflo := floor ε' (by rw [abs_of_pos he.1]; exact hbound.trans (min_le_left _ _))
  have hpaid := paid ε' ⟨he.1,hbound.trans (min_le_right _ _)⟩
  refine ⟨E,?_⟩
  intro radius rad hr comp
  obtain ⟨V,B,_,op,slab,_,sm,norm,_,_,ball⟩ := atE radius rad hr comp
  exact ⟨V,B,op,slab,sm,norm,ball,physical_spray_current_graphs «D» raw z m ρ sf θ d ds ε' δ C code g
    ord (by omega) radius B imm (fun v => (hpaid.2.2.2 v).1.1) hκ hflo ball⟩

#print axioms sprayTwoReads_smooth
#print axioms spray_physical_rows_smooth
#print axioms spray_held_kernel_detects
#print axioms current_kernel_graph_at
#print axioms physical_spray_current_graphs
#print axioms elect_current_graphs_from_original_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
