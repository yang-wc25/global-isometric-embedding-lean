import CriticalEmbedding.Coefficients.NativeHeldKernelTransport
import CriticalEmbedding.Coefficients.NativeNormalEnergySeed
import CriticalEmbedding.Stress.ReferenceNormalSprayNormalCoordinates

/-! # The epimorphism from the frozen stress kernel to the reference normal

The parameter is an arbitrary fixed linear map from the finite physical
scalar-probe values to the ambient space of the reference immersion.
Projection to its actual normal bundle and restriction to the true
frozen kernel leave a surjective matrix variation on every chart.
The least rank-loss codimension is n+1 on the n-dimensional material
base, so one parameter works at every material point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Matrix Set Filter Function MeasureTheory Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation HeldHomotopy KernelTransport Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section RestrictedParameter

variable {U V G S X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {p h w : ℕ}

/-- Restrict on the actual stress kernel and project onto the actual
normal coordinates. Neither operation restricts the parameter derivative. -/
def restricted (L : U →L[ℝ] G) (N : V →L[ℝ] S) : (G →L[ℝ] V) →L[ℝ] (U →L[ℝ] S) :=
  (ContinuousLinearMap.compL ℝ U V S N).comp ((ContinuousLinearMap.compL ℝ U G V).flip L)

theorem restricted_surjective (L : U →L[ℝ] G) (N : V →L[ℝ] S) (iL : Injective L) (sN : Surjective N) :
    Surjective (restricted L N) := by
  intro T
  obtain ⟨r,hr⟩ := N.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sN)
  obtain ⟨A,hA⟩ := comp_read_onto L iL (r.toContinuousLinearMap.comp T)
  refine ⟨A,?_⟩
  change N.comp (A.comp L)=T
  change A.comp L = r.toContinuousLinearMap.comp T at hA
  rw [hA]
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun hr (T v)

theorem ae_full_restricted_table
    (b : Module.Basis (Fin w) ℝ U) (c : S ≃L[ℝ] (Fin (h+1) → ℝ))
    (coords : (Fin p → ℝ) ≃L[ℝ] (G →L[ℝ] V)) (O : Set X) (hO : IsOpen O)
    (L : X → U →L[ℝ] G) (N : X → V →L[ℝ] S)
    (hL : ContDiffOn ℝ ∞ L O) (hN : ContDiffOn ℝ ∞ N O)
    (inj : ∀ x∈O, Injective (L x)) (onto : ∀ x∈O, Surjective (N x))
    (fee : Module.finrank ℝ X < w-h) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x∈O, Surjective ((N x).comp ((coords t).comp (L x))) := by
  let K := fun x => c.toContinuousLinearMap.comp (N x)
  let read := fun z : (Fin p → ℝ) × X => table b ((K z.2).comp ((coords z.1).comp (L z.2)))
  have hk : ContDiffOn ℝ ∞ K O := contDiffOn_const.clm_comp hN
  have smooth : ContDiffOn ℝ ∞ read (univ ×ˢ O) := (table b).contDiff.comp_contDiffOn
    ((hk.comp contDiffOn_snd (fun _ hz => hz.2)).clm_comp
      ((coords.contDiff.comp contDiff_fst).contDiffOn.clm_comp (hL.comp contDiffOn_snd (fun _ hz => hz.2))))
  have sub (t : Fin p → ℝ) (x : X) (hx : x∈O) : Surjective (fderiv ℝ (fun v => read (v,x)) t) := by
    let F := restricted (L x) (K x)
    let A := (table b).toContinuousLinearMap.comp (F.comp coords.toContinuousLinearMap)
    change Surjective (fderiv ℝ (fun v => A v) t)
    rw [A.hasFDerivAt.fderiv]
    exact (table b).surjective.comp ((restricted_surjective _ _ (inj x hx)
      (c.surjective.comp (onto x hx))).comp coords.surjective)
  have bad := jointFirstRankProjectionNull O hO read smooth sub (by simpa using fee :
    Module.finrank ℝ X < (h+1-h)*(w-h))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp bad] with t good
  intro x hx y
  obtain ⟨v,hv⟩ := table_onto b ((K x).comp ((coords t).comp (L x)))
    (fun low => good ⟨x,hx,low⟩) (c y)
  exact ⟨v,c.injective hv⟩

end RestrictedParameter

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {n : ℕ} {pos : 0<n}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "S" => SymmetricSquare E
local notation "Y" => StressCoordinateModel n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup S)
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ S)
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ S)

variable (b : Module.Basis (Fin n) ℝ E) (D : NativeInventory I M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) {lo hi : ℝ}

local notation "Values" => (Fin (D.beforePulse+1) → ℝ)
local notation "Marks" => PaidMark n M lo hi
local notation "Param" => ((Probe D.atlas → ℝ) →L[ℝ] ReferenceAmbient n)
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

def parameters : (Fin (Module.finrank ℝ Param) → ℝ) ≃L[ℝ] Param :=
  (Module.finBasis ℝ Param).equivFun.symm.toContinuousLinearEquiv

def frozenRead (c : M) (s : ℝ) (a : E) : Y →L[ℝ] Values :=
  plainChart b D raw z m ρ θ d ds δ C code ε c (a,0,s)

local notation "Read" => frozenRead b D raw z m ρ θ d ds δ C code ε

private theorem frozenRead_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c x : M) (hx : x∈(extChartAt I c).source)
    (s : Icc lo hi) (Q : Y) :
    Read c s.val (extChartAt I c x) Q = Hold (x,0,s) (originalStressFrame b c x hx Q) := by
  have h := plainChart_original b D raw z m ρ θ d ds δ C code ε hf hs c x hx 0 s Q
  have angle0 : (fun j : Fin (n/20) => ((0 : Fin (n/20) → ℝ) j : Real.Angle))=0 := by ext; simp
  rw [angle0] at h
  exact h

private theorem frozenRead_smooth (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c : M) (s : ℝ) :
    ContDiffOn ℝ ∞ (Read c s) (extChartAt I c).target := by
  let fixed (y : E) : HeldChartMark E (n/20) := (y,0,s)
  have path : ContDiff ℝ ∞ fixed := contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  have whole := nativeIntegerHeldChart_smooth b c D raw z m ρ θ d ds δ C code ε hf hd hs
  exact contDiffOn_const.clm_comp (whole.comp path.contDiffOn (fun _ hy => ⟨hy,mem_univ _⟩))

private theorem frozenRead_surjective (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c : M) (s : Icc lo hi)
    (onto : ∀ k : Marks, Surjective (Hold k)) (y : E) (hy : y∈(extChartAt I c).target) :
    Surjective (Read c s.val y) := by
  let e := extChartAt I c
  have hx := e.map_target hy
  intro f
  obtain ⟨Q,hQ⟩ := onto (e.symm y,0,s) f
  let frame := originalStressFrame b c _ hx
  refine ⟨frame.symm Q,?_⟩
  have h := frozenRead_original b D raw z m ρ θ d ds δ C code ε hf hs c _ hx s (frame.symm Q)
  rw [e.right_inv hy,frame.apply_symm_apply] at h
  exact h.trans hQ

/-- A neighborhood of a chart center in which the true frozen kernel
has coordinates in the fixed center kernel. The ambient inclusion and
its point-dependent linear range are part of the result. -/
private theorem sourceChart (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (onto : ∀ k : Marks, Surjective (Hold k)) (c : M) (s : Icc lo hi) :
    let y₀ := extChartAt I c c
    let B := Read c s.val
    ∃ U : Set E, IsOpen U ∧ y₀∈U ∧ U⊆(extChartAt I c).target ∧
      ∃ F : E → (B y₀).ker →L[ℝ] Y, ContDiffOn ℝ ∞ F U ∧
        ∀ y∈U, Injective (F y) ∧ ∀ v, B y v=0 ↔ v∈range (F y) := by
  letI : CompleteSpace Values := FiniteDimensional.complete ℝ Values
  let y₀ := extChartAt I c c
  let B := Read c s.val
  let target := (extChartAt I c).target
  have mem := (extChartAt I c).map_source (mem_extChartAt_source (I := I) c)
  have smooth := frozenRead_smooth b D raw z m ρ θ d ds δ C code ε hf hd hs c s.val
  have sur := frozenRead_surjective b D raw z m ρ θ d ds δ C code ε hf hs c s onto y₀ mem
  obtain ⟨r,hr⟩ := (B y₀).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let R := r.toContinuousLinearMap
  have right (f) : B y₀ (R f)=f := DFunLike.congr_fun hr f
  let U := target ∩ (fun y => (B y).comp R) ⁻¹' {A | IsUnit A}
  have hU : IsOpen U := (smooth.clm_comp contDiffOn_const).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) c) Units.isOpen
  have one : (B y₀).comp R=1 := by
    apply ContinuousLinearMap.ext
    exact right
  have memU : y₀∈U := ⟨mem,by change IsUnit ((B y₀).comp R); rw [one]; exact isUnit_one⟩
  let F := fun y => (stepMap (B y) R).comp (B y₀).ker.subtypeL
  refine ⟨U,hU,memU,(fun _ hy => hy.1),F,?_,?_⟩
  · intro y hy
    exact ((stepMap_smoothAt B (fun _ => R) y
      (smooth.contDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds hy.1)) contDiffAt_const hy.2).clm_comp
      contDiffAt_const).contDiffWithinAt
  · intro y hy
    let e := kernelStep (B y₀) (B y) R right hy.2
    have val (v : (B y₀).ker) : F y v=(e v:Y) := rfl
    refine ⟨fun v w eq => e.injective (Subtype.ext eq),?_⟩
    intro v
    constructor
    · intro hv
      let k : (B y).ker := ⟨v,hv⟩
      exact ⟨e.symm k,congrArg Subtype.val (e.apply_symm_apply k)⟩
    · rintro ⟨w,rfl⟩
      exact (e w).property

variable (f : M → ReferenceAmbient n)

local notation "Nrm" => normalSpace (I := I) f

/-- The original normal value, prior to restricting to either kernel. -/
def normalRead (P : Param) (x : M) : Old x →L[ℝ] Nrm x :=
  (Nrm x).orthogonalProjectionOnto.comp (P.comp (originalProbes D.atlas x))

/-- Surjectivity is tested on the original kernel and actual normal fiber. -/
def Good (P : Param) (x : M) (s : Icc lo hi) : Prop :=
  ∀ y : Nrm x, ∃ Q : Old x, Hold (x,0,s) Q=0 ∧ normalRead D f P x Q=y

include b in
/-- Every material point has an open neighborhood on which the same
ambient parameter gives a surjection onto every true normal fiber,
outside a parameter null set. -/
theorem neighborhood_good [BoundarylessManifold I M] (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (onto : ∀ k : Marks, Surjective (Hold k))
    (hmap : ContMDiff I 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv I 𝓘(ℝ,ReferenceAmbient n) f x)) (s : Icc lo hi) (c : M) :
    ∃ U : Set M, IsOpen U ∧ c∈U ∧ ∀ᵐ t ∂(volume : Measure (Fin (Module.finrank ℝ Param) → ℝ)),
      ∀ x∈U, Good D raw z m ρ θ d ds δ C code ε f (parameters D t) x s := by
  let e := extChartAt I c
  let y₀ := e c
  let B := Read c s.val
  let F₀ := (B y₀).ker
  let S₀ := Nrm (e.symm y₀)
  have he : IsOpen e.target := isOpen_extChartAt_target (I := I) c
  have hc := mem_extChartAt_source (I := I) c
  have h₀ : y₀∈e.target := e.map_source hc
  have hmat := contMDiffOn_extChartAt_symm (I := I) (n := ∞) c
  obtain ⟨U,hU,hyU,hUt,F,hF,frame⟩ :=
    sourceChart b D raw z m ρ θ d ds δ C code ε hf hd hs onto c s
  obtain ⟨W,hW,hyW,hWt,_,normal⟩ :=
    exists_local_referenceNormal_projection_coordinates (I := I) (IX := 𝓘(ℝ,E)) f hmap inj e.symm
      e.target he hmat y₀ h₀
  let O := U∩W
  have hO : IsOpen O := hU.inter hW
  let probe := chartProbes D.atlas b c
  let entry (y : E) : F₀ →L[ℝ] (Probe D.atlas → ℝ) := (probe y).comp (F y)
  let project (y : E) : ReferenceAmbient n →L[ℝ] S₀ :=
    S₀.orthogonalProjectionOnto.comp (Nrm (e.symm y)).starProjection
  have hentry : ContDiffOn ℝ ∞ entry O :=
    ((chartProbes_smooth D.atlas b c).mono (fun _ hy => hUt hy.1)).clm_comp (hF.mono inter_subset_left)
  have hentryInj (y : E) (hy : y∈O) : Injective (entry y) :=
    (chartProbes_injective D.atlas b c y (hUt hy.1)).comp (frame y hy.1).1
  have hproject : ContDiffOn ℝ ∞ project O := by
    have moving := ((smooth_immersion_normal_projection (I := I) f hmap inj).comp_contMDiffOn hmat).contDiffOn
    exact contDiffOn_const.clm_comp (moving.mono (fun _ hy => hUt hy.1))
  have sproject (y : E) (hy : y∈O) : Surjective (project y) := by
    obtain ⟨eS,heS⟩ := normal y hy.2
    intro g
    let k := eS.symm g
    refine ⟨(k:ReferenceAmbient n),?_⟩
    change S₀.orthogonalProjectionOnto ((Nrm (e.symm y)).starProjection (k:ReferenceAmbient n))=g
    rw [(Nrm (e.symm y)).starProjection_mem_subspace_eq_self k,heS,eS.apply_symm_apply]
  have hE : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b
  have hdimS : Module.finrank ℝ S₀=n-2+1 := by
    have dS := immersion_normal_rank (I := I) f (e.symm y₀) (inj _)
    change Module.finrank ℝ S₀=(2*n-1)-Module.finrank ℝ E at dS
    omega
  have hdimF : Module.finrank ℝ F₀=2*n-1 := by
    have hs₀ := frozenRead_surjective b D raw z m ρ θ d ds δ C code ε hf hs c s onto y₀ h₀
    have dims := (B y₀).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs₀,finrank_top,Module.finrank_fin_fun] at dims
    have ambient : Module.finrank ℝ Y=(n+1).choose 2 := finrank_euclideanSpace_fin
    have names := D.heldCount
    have total := stressHeldCount pos
    change D.beforePulse+1+Module.finrank ℝ F₀=Module.finrank ℝ Y at dims
    omega
  let bF := Module.finBasisOfFinrankEq ℝ F₀ hdimF
  let cS := (Module.finBasisOfFinrankEq ℝ S₀ hdimS).equivFun.toContinuousLinearEquiv
  have full := ae_full_restricted_table bF cS (parameters D) O hO entry project hentry hproject hentryInj sproject
    (by omega : Module.finrank ℝ E < (2*n-1)-(n-2))
  let region := e.source ∩ e ⁻¹' O
  have hreg : IsOpen region := (continuousOn_extChartAt (I := I) c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) hO
  refine ⟨region,hreg,⟨hc,hyU,hyW⟩,?_⟩
  filter_upwards [full] with t ht
  intro x hx goal
  let y := e x
  let eqx : e.symm y=x := e.left_inv hx.1
  obtain ⟨eS,heS⟩ := normal y hx.2.2
  let projected : ReferenceAmbient n →L[ℝ] S₀ := S₀.orthogonalProjectionOnto
  have eSinj : ∀ a b : Nrm x, projected (a:ReferenceAmbient n)=projected (b:ReferenceAmbient n) → a=b := by
    have transport (x' : M) (heq : e.symm y=x') : ∀ a b : Nrm x',
        projected (a:ReferenceAmbient n)=projected (b:ReferenceAmbient n) → a=b := by
      subst x'
      intro a b h
      exact eS.injective ((heS a).symm.trans (h.trans (heS b)))
    exact transport x eqx
  obtain ⟨v,hv⟩ := ht y hx.2 (projected goal)
  let Q := originalStressFrame b c x hx.1 (F y v)
  have inFrame : F y v∈range (F y) := ⟨v,rfl⟩
  have ker : B y (F y v)=0 := ((frame y hx.2.1).2 _).mpr inFrame
  have hker : Hold (x,0,s) Q=0 :=
    (frozenRead_original b D raw z m ρ θ d ds δ C code ε hf hs c x hx.1 s (F y v)).symm.trans ker
  refine ⟨Q,hker,eSinj _ _ ?_⟩
  have hp := chartProbes_original D.atlas b c x hx.1 (F y v)
  change projected ((Nrm (e.symm y)).starProjection
    (parameters D t (chartProbes D.atlas b c (extChartAt I c x) (F y v))))=projected goal at hv
  rw [eqx,hp] at hv
  exact hv

include b in
/-- Compactness turns the local projected rank tests into one common
election over the entire material manifold, including all components. -/
theorem ae_good [BoundarylessManifold I M] (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (onto : ∀ k : Marks, Surjective (Hold k))
    (hmap : ContMDiff I 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv I 𝓘(ℝ,ReferenceAmbient n) f x)) (s : Icc lo hi) :
    ∀ᵐ t ∂(volume : Measure (Fin (Module.finrank ℝ Param) → ℝ)), ∀ x : M,
      Good D raw z m ρ θ d ds δ C code ε f (parameters D t) x s := by
  classical
  choose U hU memU good using neighborhood_good b D raw z m ρ θ d ds δ C code ε f large hf hd hs onto hmap inj s
  obtain ⟨centers,cover⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,memU x⟩)
  have allGood := ae_all_iff.mpr (fun c : centers => good c.val)
  filter_upwards [allGood] with t ht
  intro x
  obtain ⟨c,hs'⟩ := mem_iUnion.mp (cover (mem_univ x))
  obtain ⟨hc,hx⟩ := mem_iUnion.mp hs'
  exact ht ⟨c,hc⟩ x hx

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

local notation "Lifts" => HeldChartMark E (n/20)
local notation "TransportParam" => ((Probe D.atlas → ℝ) →L[ℝ] Values)
local notation "Compare" => originalComparison g D raw z m ρ θ d ds δ C code ε
local notation "ModelCompare" => chartComparison b g D raw z m ρ θ d ds δ C code ε

/-- Projection along the prescribed-metric lift, in the original stress
fiber at the current angle and pulse. -/
def heldProjection (k : Marks) : Old k.1 →L[ℝ] Old k.1 :=
  ContinuousLinearMap.id ℝ _ - (originalHeldLift g D raw z m ρ θ d ds δ C code ε k).comp (Hold k)

local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g

theorem heldProjection_fixed (k : Marks) (Q : Old k.1) (hQ : Hold k Q=0) : Proj k Q=Q := by
  change Q-originalHeldLift g D raw z m ρ θ d ds δ C code ε k (Hold k Q)=Q
  rw [hQ,map_zero,sub_zero]

theorem heldProjection_spec (k : Marks) (onto : Surjective (Hold k)) (Q : Old k.1) :
    Hold k (Proj k Q)=0 ∧ ∀ w, Hold k w=0 → stressMetricCLM g k.1 (Q-Proj k Q) w=0 := by
  let R := originalHeldLift g D raw z m ρ θ d ds δ C code ε k
  have h := HeldSplitting.lift_spec (stressMetricCLM g k.1) (Hold k) (stressMetricForm_pos g k.1) onto (Hold k Q)
  change Hold k (Q-R (Hold k Q))=0 ∧ ∀ w, Hold k w=0 → stressMetricCLM g k.1 (Q-(Q-R (Hold k Q))) w=0
  refine ⟨by rw [map_sub,show Hold k (R (Hold k Q))=Hold k Q from h.1,sub_self],?_⟩
  intro w hw
  rw [sub_sub_cancel]
  change stressMetricCLM g k.1 (HeldSplitting.lift (stressMetricCLM g k.1) (Hold k) (Hold k Q)) w = 0
  exact h.2 w hw

/-- The enlarged moving map before angular polynomial approximation.
Its target is the normal space of the original reference immersion. -/
def movingRead (P : TransportParam) (t : ℕ → unitInterval) (N : ℕ) (T : Param) (k : Marks) :
    Old k.1 →L[ℝ] Nrm k.1 :=
  (normalRead D f T k.1).comp ((Compare P t N k).comp (Proj k))

/-- Actual coordinates for the projector, including the current-angle
reading in the prescribed-metric lift. -/
def chartProjection (c : M) (y : Lifts) : Y →L[ℝ] Y :=
  ContinuousLinearMap.id ℝ Y - (displayHeldLift b c g D raw z m ρ θ d ds δ C code ε y).comp
    (nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε y)

local notation "CP" => chartProjection b D raw z m ρ θ d ds δ C code ε g

theorem chartProjection_smooth (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (onto : ∀ k : Marks, Surjective (Hold k)) (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi) :
    ContDiffAt ℝ ∞ (CP c) (extChartAt I c c,v,s.val) := by
  let y : Lifts := (extChartAt I c c,v,s.val)
  have mem : y∈(extChartAt I c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ) × ℝ)) :=
    ⟨(extChartAt I c).map_source (mem_extChartAt_source (I := I) c),mem_univ _⟩
  have smooth := (nativeIntegerHeldChart_smooth b c D raw z m ρ θ d ds δ C code ε hf hd hs).contDiffAt
    (((isOpen_extChartAt_target (I := I) c).prod isOpen_univ).mem_nhds mem)
  exact contDiffAt_const.sub ((displayHeldLift_smoothAt b c g D raw z m ρ θ d ds δ C code ε hf hd hs
    v s (onto _)).clm_comp smooth)

theorem chartProjection_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (onto : ∀ k : Marks, Surjective (Hold k))
    (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y) :
    originalStressFrame b c x hx (CP c (extChartAt I c x,v,s.val) Q) =
      Proj (x,(fun i => (v i:Real.Angle)),s) (originalStressFrame b c x hx Q) := by
  let k : Marks := (x,(fun i => (v i:Real.Angle)),s)
  let y : Lifts := (extChartAt I c x,v,s.val)
  let frame := originalStressFrame b c x hx
  let value := nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε y Q
  have named : (fun i => value i)=Hold k (frame Q) := by
    funext i
    exact nativeIntegerHeldChart_original b c D raw z m ρ θ d ds δ C code ε hf hs x hx v s Q i
  have lift := displayHeldLift_original b c g D raw z m ρ θ d ds δ C code ε hf hs x hx v s value (onto k)
  change frame (Q-displayHeldLift b c g D raw z m ρ θ d ds δ C code ε y value) =
    frame Q-originalHeldLift g D raw z m ρ θ d ds δ C code ε k (Hold k (frame Q))
  rw [map_sub,lift,named]

/-- All local lifts use one fixed polynomial parameter on the material
probes and the normal projection of the same reference immersion. -/
def chartRead (c : M) (lo : ℝ) (P : TransportParam) (t : ℕ → unitInterval) (N : ℕ) (T : Param)
    (y : Lifts) : Y →L[ℝ] ReferenceAmbient n :=
  (Nrm ((extChartAt I c).symm y.1)).starProjection.comp
    (T.comp ((chartProbes D.atlas b c y.1).comp ((ModelCompare P c lo t N y).comp (CP c y))))

local notation "CR" => chartRead b D raw z m ρ θ d ds δ C code ε f g
local notation "MR" => movingRead D raw z m ρ θ d ds δ C code ε f g

/-- A single global section on the actual stress and normal bundles
whose restrictions are epimorphisms. The coordinate conclusions prove
smoothness and identify those coordinates on every common domain. -/
def MovingNormalEpimorphism : Prop :=
  ∃ (P : TransportParam) (t : ℕ → unitInterval) (N : ℕ) (T : Param),
    (∀ k : Marks, Surjective ((MR P t N T k).comp (Hold k).ker.subtypeL)) ∧
    (∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi), ContDiffAt ℝ ∞
      (CR c lo P t N T) (extChartAt I c c,v,s.val)) ∧
    ∀ (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
      CR c lo P t N T (extChartAt I c x,v,s.val) Q =
        (MR P t N T (x,(fun i => (v i:Real.Angle)),s) (originalStressFrame b c x hx Q) : ReferenceAmbient n)

theorem moving_normal_epimorphism [BoundarylessManifold I M] (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (onto : ∀ k : Marks, Surjective (Hold k))
    (hmap : ContMDiff I 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv I 𝓘(ℝ,ReferenceAmbient n) f x))
    (transport : ActualKernelComparison b g D raw z m ρ θ d ds δ C code ε (lo := lo) (hi := hi)) :
    MovingNormalEpimorphism b D raw z m ρ θ d ds δ C code ε f g (lo := lo) (hi := hi) := by
  classical
  obtain ⟨P,t,N,_,_,_,fiber,smooth,original⟩ := transport
  have select : ∃ T : Param, ∀ k : Marks,
      Good D raw z m ρ θ d ds δ C code ε f T k.1 ⟨lo,le_rfl,k.2.2.property.1.trans k.2.2.property.2⟩ := by
    by_cases h : lo≤hi
    · obtain ⟨a,ha⟩ := (ae_good b D raw z m ρ θ d ds δ C code ε f large hf hd hs onto hmap inj ⟨lo,le_rfl,h⟩).exists
      exact ⟨parameters D a,fun k => ha k.1⟩
    · exact ⟨0,fun k => (h (k.2.2.property.1.trans k.2.2.property.2)).elim⟩
  obtain ⟨T,hT⟩ := select
  refine ⟨P,t,N,T,?_,?_,?_⟩
  · intro k y
    obtain ⟨Q,hker,hQ⟩ := hT k y
    obtain ⟨iso,hiso⟩ := fiber k
    let ref := heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1
    let target : (Hold ref).ker := ⟨Q,hker⟩
    let u := iso.symm target
    have hit : Compare P t N k u=Q := (hiso u).symm.trans (congrArg Subtype.val (iso.apply_symm_apply target))
    refine ⟨u,?_⟩
    change normalRead D f T k.1 (Compare P t N k (Proj k u))=y
    rw [heldProjection_fixed D raw z m ρ θ d ds δ C code ε g k u u.property,hit,hQ]
  · intro c v s
    let y : Lifts := (extChartAt I c c,v,s.val)
    let chart := extChartAt I c
    have mem : y.1∈chart.target := chart.map_source (mem_extChartAt_source (I := I) c)
    have baseN := ((smooth_immersion_normal_projection (I := I) f hmap inj).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := I) c)).contDiffOn
    have hn := (baseN.contDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds mem)).comp y contDiffAt_fst
    have hp := ((chartProbes_smooth D.atlas b c).contDiffAt
      ((isOpen_extChartAt_target (I := I) c).mem_nhds mem)).comp y contDiffAt_fst
    exact hn.clm_comp (contDiffAt_const.clm_comp (hp.clm_comp
      ((smooth c v s).clm_comp (chartProjection_smooth b D raw z m ρ θ d ds δ C code ε g hf hd hs onto c v s))))
  · intro c x hx v s Q
    let y : Lifts := (extChartAt I c x,v,s.val)
    let k : Marks := (x,(fun i => (v i:Real.Angle)),s)
    let frame := originalStressFrame b c x hx
    let w := CP c y Q
    let u := ModelCompare P c lo t N y w
    have proj := chartProjection_original b D raw z m ρ θ d ds δ C code ε g hf hs onto c x hx v s Q
    have comp : frame u=Compare P t N k (frame w) := original c x hx v s w
    have probe := chartProbes_original D.atlas b c x hx u
    change (Nrm ((extChartAt I c).symm (extChartAt I c x))).starProjection
      (T (chartProbes D.atlas b c (extChartAt I c x) u)) =
      (Nrm x).starProjection (T (originalProbes D.atlas x (Compare P t N k (Proj k (frame Q)))))
    rw [(extChartAt I c).left_inv hx,probe,comp,proj]

/-- The actual paid data and the reference immersion produce the
smooth enlarged map for every sufficiently small positive coupling. -/
theorem original_normal_epimorphism [BoundarylessManifold I M] (sf : OldLine n → M → ℝ) (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j))
    (hmap : ContMDiff I 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv I 𝓘(ℝ,ReferenceAmbient n) f x))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a,
      MovingNormalEpimorphism b D raw z m ρ θ d ds δ C code ε f g (lo := lo) (hi := hi) := by
  obtain ⟨a,ha,transport⟩ := original_kernel_comparison b g D raw z m ρ θ d ds δ C code sf large hf hd win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,works,paid⟩ := win
  refine ⟨min a a₀,lt_min ha ha₀,?_⟩
  intro e he
  have h₀ : e∈Ioc 0 a₀ := ⟨he.1,he.2.trans (min_le_right _ _)⟩
  have h₁ : e∈Ioc 0 a := ⟨he.1,he.2.trans (min_le_left _ _)⟩
  exact moving_normal_epimorphism b D raw z m ρ θ d ds δ C code e f g large hf hd
    (works e (by rw [abs_of_pos he.1]; exact h₀.2)).1 (fun k => ((paid e h₀).2.2.2 k).1.1)
    hmap inj (transport e h₁)

#print axioms ae_full_restricted_table
#print axioms ae_good
#print axioms moving_normal_epimorphism
#print axioms original_normal_epimorphism

end CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal

