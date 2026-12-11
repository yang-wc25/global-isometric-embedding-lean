import CriticalEmbedding.Endpoint.NativeMaterialTransport
import CriticalEmbedding.Endpoint.PhysicalPrimaryStressBudget
import CriticalEmbedding.Foundations.Phase1.KernelAtlas

/-!
# Actual kernel frames and the early material image section

The frame is chosen on a single graph of the original normal row. Its
coordinate reader is the fixed projection to the central kernel. The
frame at each material center is then continued by the original metric
projector in the observation variable. These are precisely the rows used
by the physical transport, rather than independently selected bases.

Ordinariness of the actual stress pencil and positivity of the original
two-column Gram force the complex carrier rank. Thus the image section
is purchased on an open material window before any transport degree,
observation order, or width.
-/

noncomputable section
open Set Filter Manifold Bundle Matrix MvPolynomial
open scoped ContDiff Topology BigOperators Classical ComplexOrder MatrixOrder ComplexConjugate
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 GlobalEmbedding.Paper CriticalEmbedding.Convergence

variable {n k : ℕ} {S M : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable («D» : NormalMeanChart S k F e σ)
local notation "X₀" => E n
local notation "I₀" => Fin n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

/-- The existing graph construction applies to the original row on its
actual open domain. No global smooth extension of that row is assumed. -/
theorem exists_native_kernel_graph (z₀ : X₀) (hz₀ : z₀∈«D».domain) :
    ∃ c : KernelAtlasChart «D».row («D».row z₀).ker z₀,c.domain⊆«D».domain := by
  obtain ⟨U,op,here,sub,A,reg,chart⟩ := exists_local_kernel_chart «D».row «D».openDomain «D».rowSmooth hz₀ («D».onto z₀ hz₀)
  choose eqv forward backward using chart
  refine ⟨{
    domain := U
    isOpen_domain := op
    center_mem := here
    inclusion := A
    smooth_inclusion := reg
    coordinates := («D».row z₀).ker.orthogonalProjectionOnto
    fiberEquiv := eqv
    inclusion_eq := fun z hz v => (forward z hz v).symm
    coordinates_eq := fun z hz v => (backward z hz v).symm },sub⟩

section Graph
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {z₀ : E n} (c : KernelAtlasChart «D».row («D».row z₀).ker z₀)
  (basis : Module.Basis κ ℝ («D».row z₀).ker)

/-- The basis at a new center is the image of the one early basis. -/
def nativeGraphFrame (z : X₀) (hz : z∈c.domain) : Module.Basis κ ℝ («D».row z).ker :=
  basis.map (c.fiberEquiv z hz).toLinearEquiv

/-- The central value is varied with the material center, while the
observation variable uses the original oblique kernel projection. -/
def nativeGraphRows (z x : X₀) (a : κ) : S :=
  «D».kernelPart x (c.inclusion z (basis a))

theorem nativeGraphRows_same (z : X₀) (hz : z∈c.domain) :
    nativeGraphRows «D» c basis z=materialKernelRows «D» z (nativeGraphFrame «D» c basis z hz) := by
  funext x a
  change «D».kernelPart x (c.inclusion z (basis a))=«D».kernelPart x ((basis.map (c.fiberEquiv z hz).toLinearEquiv) a:S)
  rw [c.inclusion_eq z hz]
  rfl

/-- Read actual left stresses by the fixed graph coordinates. This
formula is defined before choosing either marked stress. -/
def nativeGraphLeft (q : Fin 2 → S) (i : Fin 2) (a : κ) : ℝ :=
  basis.coord a (c.coordinates (q i))

theorem nativeGraphLeft_same (z : X₀) (hz : z∈c.domain) (q : Fin 2 → S)
    (hq : ∀ i,q i∈(«D».row z).ker) :
    nativeGraphLeft «D» c basis q=actualLeftCoordinates («D».row z) (nativeGraphFrame «D» c basis z hz) q hq := by
  funext i a
  change basis.repr (c.coordinates (q i)) a=
    basis.repr ((c.fiberEquiv z hz).symm ⟨q i,hq i⟩) a
  rw [c.coordinates_eq z hz ⟨q i,hq i⟩]

/-- Keep the full operator of the actual material projection smooth. -/
theorem nativeKernelProjector_smooth :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.id ℝ S-
      (metricRowRightInverse («D».metric x) («D».row x)).comp («D».row x)) «D».domain := by
  have inv := (contMDiffOn_metricRowRightInverse «D».metric «D».row «D».metricSmooth.contMDiffOn
    «D».rowSmooth.contMDiffOn «D».positive «D».onto).contDiffOn
  exact contDiffOn_const.sub (inv.clm_comp «D».rowSmooth)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- These joint derivatives retain both the moving graph basis and the
observation projector. The two variables need not move at the same speed. -/
theorem nativeGraphRows_joint (Ω : Set Z) (center : Z → X₀)
    (hc : ContDiffOn ℝ ∞ center Ω) (inside : MapsTo center Ω c.domain) (a : κ) :
    ContDiffOn ℝ ∞ (fun p : Z × X₀ => nativeGraphRows «D» c basis (center p.1) p.2 a)
      (Ω ×ˢ «D».domain) := by
  have chart : ContDiffOn ℝ ∞ (fun z => c.inclusion (center z) (basis a)) Ω :=
    (c.smooth_inclusion.comp hc inside).clm_apply contDiffOn_const
  have left := (nativeKernelProjector_smooth «D»).comp contDiffOn_snd (fun (p : Z × X₀) (hp : p ∈ Ω ×ˢ «D».domain) => hp.2)
  have right := chart.comp contDiffOn_fst (fun (p : Z × X₀) (hp : p ∈ Ω ×ˢ «D».domain) => hp.1)
  exact left.clm_apply right

theorem nativeGraphLeft_smooth (Ω : Set Z) (q : Z → Fin 2 → S)
    (hq : ∀ i,ContDiffOn ℝ ∞ (fun p => q p i) Ω) (i : Fin 2) (a : κ) :
    ContDiffOn ℝ ∞ (fun p => nativeGraphLeft «D» c basis (q p) i a) Ω :=
  ((basis.coord a).toContinuousLinearMap.comp c.coordinates).contDiff.comp_contDiffOn (hq i)

/-- The carrier entries use the original covector coordinates. The
material derivatives of that covector and of both row variables survive. -/
theorem nativeGraphSymbol_joint (Ω : Set Z) (center : Z → X₀) (ξ : Z → StrongDual ℝ X₀)
    (hc : ContDiffOn ℝ ∞ center Ω) (inside : MapsTo center Ω c.domain)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (a : κ) (i : I₀) :
    ContDiffOn ℝ ∞ (fun p : Z × X₀ =>
      physicalKernelSymbol «D».stress (nativeGraphRows «D» c basis (center p.1)) (ξ p.1) p.2 a i)
      (Ω ×ˢ «D».domain) := by
  have rows := nativeGraphRows_joint «D» c basis Ω center hc inside a
  have key := hξ.comp contDiffOn_fst (fun (p : Z × X₀) (hp : p ∈ Ω ×ˢ «D».domain) => hp.1)
  have terms (l : I₀) : ContDiffOn ℝ ∞ (fun p : Z × X₀ =>
      ((ξ p.1) (e₀ l):ℂ)*physicalKernelSymbol «D».stress
        (nativeGraphRows «D» c basis (center p.1)) (InnerProductSpace.toDual ℝ X₀ (e₀ l)) p.2 a i)
      (Ω ×ˢ «D».domain) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (key.clm_apply contDiffOn_const)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ X₀ (e₀ l))
          (InnerProductSpace.toDual ℝ X₀ (e₀ i))).contDiff.comp_contDiffOn rows))
  apply (ContDiffOn.sum fun l _ => terms l).congr
  intro p _
  exact physicalKernelSymbol_coordinates «D».stress _ _ _ a i

/-- The genuine connection matrix uses the same graph family and the
actual Levi-Civita form of G at the observation point. -/
theorem nativeGraphConnection_joint (Ω : Set Z) (center : Z → X₀) (hc : ContDiffOn ℝ ∞ center Ω)
    (inside : MapsTo center Ω c.domain) (G : X₀ → E (criticalDim n))
    (hG : ContDiffOn ℝ ∞ G «D».domain) (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ G x))
    (a : κ) (i : I₀) :
    ContDiffOn ℝ ∞ (fun p : Z × X₀ =>
      physicalConnectionMatrix «D».stress G (nativeGraphRows «D» c basis (center p.1)) p.2 a i)
      (Ω ×ˢ «D».domain) := by
  have form := (homogeneousStress_smooth «D».stress G (fun _ => e₀ i) «D».openDomain hG imm contDiffOn_const).comp
    contDiffOn_snd (fun (p : Z × X₀) (hp : p ∈ Ω ×ˢ «D».domain) => hp.2)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (form.clm_apply
    (nativeGraphRows_joint «D» c basis Ω center hc inside a))

end Graph

section ActualRank
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem complex_left_onto {ν : Type*} [Fintype ν] [DecidableEq ν]
    (L : Matrix (Fin 2) κ ℂ) (A : Matrix κ ν ℂ) (W : Matrix ν ν ℂ)
    (positive : (twoColumnGram (W*(L*A).transpose)).PosDef) : Function.Surjective L.mulVec := by
  let U := W*(L*A).transpose
  have gram : (twoColumnGram U).rank=2 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero positive.det_pos.ne'
  have low : 2≤L.rank := calc
    2=(twoColumnGram U).rank := gram.symm
    _≤U.rank := Matrix.rank_mul_le_right U.conjTranspose U
    _≤((L*A).transpose).rank := Matrix.rank_mul_le_right W _
    _=(L*A).rank := Matrix.rank_transpose _
    _≤L.rank := Matrix.rank_mul_le_left L A
  exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm L.rank_le_card_height (by simpa only [Fintype.card_fin] using low))

/-- The actual ordinary sample forces rank n-2 over C. Positivity is
used on the projected pair, so no independently full left matrix is
passed to this theorem. -/
theorem ordinary_physical_symbol_rank (z : X₀) (hz : z∈«D».domain) (ξ : StrongDual ℝ X₀)
    (b : Fin 2 → StrongDual ℝ X₀) (l : Fin 2 → S) (H : Matrix I₀ I₀ ℂ)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (basis : Module.Basis κ ℝ («D».row z).ker) (dim : Module.finrank ℝ («D».row z).ker=n)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker=2) :
    Module.finrank ℂ (Complex.I • physicalKernelSymbol «D».stress (materialKernelRows «D» z basis) ξ z).mulVecLin.range+2=n := by
  let rows := materialKernelRows «D» z basis
  let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) basis l (fun i => (sample.2.1 i).1) i a:ℂ)
  let B := nativeRightColumn b
  let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ X₀ (e₀ i)) z
  let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
  have ⟨base,sm,within⟩ := materialKernelRows_spec «D» z hz basis
  have table : (L*symbolColumns dir B).transpose=pair.1 :=
    (native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hz) «D».row z («D».onto z hz)
      ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)) basis rows base
      (fun a => ((sm a).contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp))
      within ξ b l sample.1 (fun i => (sample.2.1 i).1)).1
  have hs : H.transpose=H := sample.2.2.1
  have hp : (phaseImaginaryWeight H).PosDef := sample.2.2.2.2.1
  have onto : Function.Surjective L.mulVec := by
    apply complex_left_onto L (symbolColumns dir B) (realMatrixC (nativeRoot H))
    rw [table,nativeRoot_gram H hs hp,sqrtWeightedColumns_gram_eq_phaseRowGram H _ _ hs sample.2.2.2.1 hp.posSemidef]
    exact sample.2.2.2.2.2.2.1
  have rank := L.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Fintype.card_fin] at rank
  have card : Fintype.card κ=n := (Module.finrank_eq_card_basis basis).symm.trans dim
  rw [Module.finrank_pi,card] at rank
  rw [marked_ordinary_cokernel «D» z hz ξ b l H sample basis dim ordinary]
  change Module.finrank ℂ L.mulVecLin.ker + 2 = n
  omega

end ActualRank

section MaterialPivot
variable {κ Z : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {z₀ : E n} (c : KernelAtlasChart «D».row («D».row z₀).ker z₀)
  (basis : Module.Basis κ ℝ («D».row z₀).ker)

/-- On an actual ordinary material family the rank hypothesis of the
pivot lemma is a consequence. The frame, probes and column selector are
chosen before every finite transport order and every physical width. -/
theorem exists_ordinary_material_pivot (sub : c.domain⊆«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (Ω : Set Z) (op : IsOpen Ω) (center : Z → X₀) (ξ : Z → StrongDual ℝ X₀)
    (hc : ContDiffOn ℝ ∞ center Ω) (inside : MapsTo center Ω c.domain)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (b : Z → Fin 2 → StrongDual ℝ X₀)
    (l : Z → Fin 2 → S) (H : Z → Matrix I₀ I₀ ℂ)
    (sample : ∀ p∈Ω,NativePhysicalSampleAt «D».stress («D».metric (center p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row (center p)) (fderiv ℝ «D».row (center p)) (ξ p) (b p) (l p) (H p))
    (ordinary : ∀ p∈Ω,Module.finrank ℝ (mixedStressPencil «D».stress («D».row (center p)) (ξ p)).ker=2)
    (p₀ : Z) (hp₀ : p₀∈Ω) :
    let M₀ := fun p => Complex.I • physicalKernelSymbol «D».stress
      (nativeGraphRows «D» c basis (center p)) (ξ p) (center p)
    Module.finrank ℂ (M₀ p₀).mulVecLin.range+2=n ∧
      ∃ (probe : Matrix (Fin (Module.finrank ℂ (M₀ p₀).mulVecLin.range)) κ ℂ)
        (cols : Matrix I₀ (Fin (Module.finrank ℂ (M₀ p₀).mulVecLin.range)) ℂ) (U : Set Z),
        IsOpen U ∧ p₀∈U ∧ U⊆Ω ∧ (∀ p∈U,(probe*M₀ p*cols).det≠0) ∧
        (∀ i a,ContDiffOn ℝ ∞ (fun p => pivotComplement probe cols (M₀ p) i a) U) ∧
        ∀ p∈U,∀ y∈(M₀ p).mulVecLin.range,M₀ p *ᵥ (pivotComplement probe cols (M₀ p) *ᵥ y)=y := by
  intro M₀
  have rank (p : Z) (hp : p∈Ω) : Module.finrank ℂ (M₀ p).mulVecLin.range+2=n := by
    have hz := inside hp
    have inD := sub hz
    have actual := ordinary_physical_symbol_rank «D» (center p) inD (ξ p) (b p) (l p) (H p)
      (sample p hp) (nativeGraphFrame «D» c basis (center p) hz)
      (normalChart_cokernel_dimension «D» (center p) inD balance) (ordinary p hp)
    change Module.finrank ℂ (Complex.I • physicalKernelSymbol «D».stress
      (nativeGraphRows «D» c basis (center p)) (ξ p) (center p)).mulVecLin.range+2=n
    rw [nativeGraphRows_same «D» c basis (center p) hz]
    exact actual
  refine ⟨rank p₀ hp₀,?_⟩
  refine exists_material_pivot_window Ω op M₀ ?_ p₀ hp₀ ?_
  · intro a i
    exact contDiffOn_const.mul ((nativeGraphSymbol_joint «D» c basis Ω center ξ hc inside hξ a i).comp
      (contDiffOn_id.prodMk hc) (fun p hp => ⟨hp,sub (inside hp)⟩))
  · intro p hp
    have a := rank p hp
    have b := rank p₀ hp₀
    omega

/-- A fixed graph gives one derivative purchase for its entire compact
center body. This statement deliberately does not quantify over arbitrary
bases after that purchase. -/
theorem exists_native_graph_frame_price (K : Set X₀) (compact : IsCompact K) (inside : K⊆c.domain) (J : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ a : κ,∀ z∈K,∀ j≤J,
      ‖iteratedFDeriv ℝ j (fun y => c.inclusion y (basis a)) z‖≤C := by
  obtain ⟨C,hC,cap⟩ := exists_compact_coefficient_jet_price (fun _ : κ => K) (fun _ => compact)
    (fun a y => c.inclusion y (basis a))
    (fun a z hz => (c.smooth_inclusion.clm_apply contDiffOn_const).contDiffAt
      (c.isOpen_domain.mem_nhds (inside hz))) 0 J
  refine ⟨C,hC,?_⟩
  intro a z hz j hj
  simpa only [Nat.add_zero] using cap a j hj z hz

end MaterialPivot

section LocalJets
variable {P X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual observer derivatives are jointly smooth on the original
open domain. No continuation outside that domain enters this identity. -/
theorem spatial_slice_jet_smoothOn (f : P × X → V) (W : Set (P × X)) (op : IsOpen W)
    (smooth : ContDiffOn ℝ ∞ f W) (q : ℕ) :
    ContDiffOn ℝ ∞ (fun t : P × X => iteratedFDeriv ℝ q (fun y => f (t.1,y)) t.2) W := by
  let inclusion := ContinuousLinearMap.inr ℝ P X
  let pull : ((P × X) [×q]→L[ℝ] V) →L[ℝ] (X [×q]→L[ℝ] V) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin q => inclusion)
  have full : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ q f) W := by
    intro t ht
    exact ((smooth.contDiffAt (op.mem_nhds ht)).iteratedFDeriv_right (m:=∞) (i:=q) (by simp)).contDiffWithinAt
  apply (pull.contDiff.comp_contDiffOn full).congr
  intro t ht
  let base : P × X := (t.1,0)
  let shifted := fun s : P × X => f (base+s)
  let T := (fun s : P × X => base+s) ⁻¹' W
  have openT : IsOpen T := op.preimage (continuous_const.add continuous_id)
  have openV : IsOpen (inclusion ⁻¹' T) := openT.preimage inclusion.continuous
  have path (y : X) : base+inclusion y=(t.1,y) := by simp [base,inclusion]
  have here : inclusion t.2∈T := by change base+inclusion t.2∈W; rwa [path]
  have reg : ContDiffOn ℝ ∞ shifted T := smooth.comp
    (contDiffOn_const.add contDiffOn_id) (fun s hs => hs)
  have jets := inclusion.iteratedFDerivWithin_comp_right reg openT.uniqueDiffOn openV.uniqueDiffOn here (i:=q) (by simp)
  rw [iteratedFDerivWithin_of_isOpen q openV here,iteratedFDerivWithin_of_isOpen q openT here] at jets
  have chart : (fun y : X => f (t.1,y))=shifted ∘ inclusion :=
    funext fun y => congrArg f (path y).symm
  rw [chart]
  change iteratedFDeriv ℝ q (shifted ∘ inclusion) t.2=
    (iteratedFDeriv ℝ q f t).compContinuousLinearMap (fun _ => inclusion)
  rw [jets]
  change (iteratedFDeriv ℝ q (fun s : P × X => f (base+s)) (inclusion t.2)).compContinuousLinearMap
    (fun _ => inclusion)=_
  rw [iteratedFDeriv_comp_add_left,path]

end LocalJets

section LocalMaterials
variable {κ ν Z : Type*} [Fintype κ] [Fintype ν] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Poly" => MvPolynomial I₀ ℂ
local notation "ColN" => ν → Poly

theorem entryTaylor_material_smoothOn (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (opO : IsOpen O)
    (f : Z × X₀ → ℂ) (smooth : ContDiffOn ℝ ∞ f (Ω ×ˢ O))
    (center : Z → X₀) (hc : ContDiffOn ℝ ∞ center Ω) (inside : MapsTo center Ω O) (q : ℕ) :
    SmoothCoefficientsOn Ω (fun z => entryTaylor (fun y => f (z,y)) (center z) q) := by
  have jets := (spatial_slice_jet_smoothOn f (Ω ×ˢ O) (opΩ.prod opO) smooth q).comp
    (contDiffOn_id.prodMk hc) (fun z hz => ⟨hz,inside hz⟩)
  have row (word : Fin q → I₀) : ContDiffOn ℝ ∞
      (fun z => iteratedFDeriv ℝ q (fun y => f (z,y)) (center z) (fun l => e₀ (word l))) Ω :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => X₀) ℂ (fun l => e₀ (word l))).contDiff.comp_contDiffOn jets
  unfold entryTaylor
  apply SmoothCoefficientsOn.mul (SmoothCoefficientsOn.const _)
  apply SmoothCoefficientsOn.sum
  intro word _
  simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (row word)
    (SmoothCoefficientsOn.const (∏ l : Fin q,X (word l) : Poly))

theorem matrixTaylor_material_smoothOn (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (opO : IsOpen O)
    (m : ℝ) (f : Z → X₀ → Matrix κ ν ℂ)
    (smooth : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => f p.1 p.2 a i) (Ω ×ˢ O))
    (center : Z → X₀) (hc : ContDiffOn ℝ ∞ center Ω) (inside : MapsTo center Ω O) (q : ℕ) (a : κ) (i : ν) :
    SmoothCoefficientsOn Ω (fun z => matrixTaylor m (f z) (center z) q a i) :=
  SmoothCoefficientsOn.mul (SmoothCoefficientsOn.const _)
    (entryTaylor_material_smoothOn Ω O opΩ opO _ (smooth a i) center hc inside q)

theorem spatialEntries_material_smoothOn (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (opO : IsOpen O)
    (f : Z → X₀ → Matrix κ ν ℂ)
    (smooth : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => f p.1 p.2 a i) (Ω ×ˢ O))
    (center : Z → X₀) (hc : ContDiffOn ℝ ∞ center Ω) (inside : MapsTo center Ω O) (l : I₀) (a : κ) (i : ν) :
    ContDiffOn ℝ ∞ (fun z => spatialEntries (f z) (center z) l a i) Ω := by
  have jets := (spatial_slice_jet_smoothOn _ (Ω ×ˢ O) (opΩ.prod opO) (smooth a i) 1).comp
    (contDiffOn_id.prodMk hc) (fun z hz => ⟨hz,inside hz⟩)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => X₀) ℂ (fun _ => e₀ l)
  have read := ev.contDiff.comp_contDiffOn jets
  change ContDiffOn ℝ ∞ (fun z => iteratedFDeriv ℝ 1 (fun y => f z y a i) (center z)
    (fun _ => EuclideanSpace.basisFun I₀ ℝ l)) Ω at read
  simpa only [spatialEntries,iteratedFDeriv_one_apply] using read

/-- The complete normalized operator needs only the original joint
open material-observation domain. It retains all higher Taylor rows
and remains smooth at zero normalization width. -/
theorem nativeMaterialOperator_smoothOn (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (opO : IsOpen O)
    (m : ℝ) (H : Z → Matrix I₀ I₀ ℂ) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ ν ℂ) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ) (b : Z → ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (inside : MapsTo center Ω O)
    (sc : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => conn p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ l a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hb : ContDiffOn ℝ ∞ b Ω) (q : ℕ) (f : Z → ColN) (hf : SmoothColumnOn Ω f) :
    SmoothColumnOn Ω (fun z => nativeMaterialOperator m (H z) (center z) (car z) (conn z) (dir z) (b z) q (f z)) := by
  let V := fun z i => dir z i (center z)
  have hV (i a j) : ContDiffOn ℝ ∞ (fun z => V z i a j) Ω :=
    (sd i a j).comp (contDiffOn_id.prodMk hc) (fun z hz => ⟨hz,inside hz⟩)
  have hT (i a j) := spatialEntries_material_smoothOn Ω O opΩ opO car sc center hc inside i a j
  have hD (i a j) : ContDiffOn ℝ ∞
      (fun z => drift (spatialEntries (car z) (center z)) (V z) (H z) i a j) Ω := by
    simp only [drift, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hT i a j).add (ContDiffOn.sum fun t _ => (hH t i).mul (hV t a j))
  have multiplied (a i) : ContDiffOn ℝ ∞ (fun p : Z × X₀ => (Complex.I • car p.1 p.2) a i) (Ω ×ˢ O) :=
    contDiffOn_const.mul (sc a i)
  apply materialStressOperator_smooth m H _ V _ _ _ q hH hD hV _ _ _ q le_rfl f hf
  · intro s _ a j
    simpa only [Matrix.smul_apply] using SmoothCoefficientsOn.scale (hb.pow (s+1))
      (matrixTaylor_material_smoothOn Ω O opΩ opO m (fun z y => Complex.I • car z y) multiplied center hc inside (s+2) a j)
  · intro s _ a j
    simpa only [Matrix.smul_apply] using SmoothCoefficientsOn.scale (hb.pow (s+1))
      (matrixTaylor_material_smoothOn Ω O opΩ opO m conn sg center hc inside s a j)
  · intro s _ i a j
    simpa only [Matrix.smul_apply] using SmoothCoefficientsOn.scale (hb.pow (s+1))
      (matrixTaylor_material_smoothOn Ω O opΩ opO m (fun z => dir z i) (sd i) center hc inside (s+1) a j)

theorem native_material_coefficients_smoothOn {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (opO : IsOpen O)
    (s : ℕ) (m : ℝ) (hm : 0<m) (H : Z → Matrix I₀ I₀ ℂ) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ ν ℂ) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (U : Z → Matrix I₀ (Fin 2) ℂ) (b : Z → ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (inside : MapsTo center Ω O)
    (sc : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => conn p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ l a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) Ω)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) Ω)
    (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (unit : ∀ z∈Ω,(probe*(Complex.I • car z (center z))*cols).det≠0)
    (positive : ∀ z∈Ω,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z∈Ω,∀ u≤3*s+n,∀ v≤3*s+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z))≠0) :
    let Q := fun z => nativeMaterialOperator m (H z) (center z) (car z) (conn z) (dir z) (b z)
    let R := fun z => pivotComplement probe cols (Complex.I • car z (center z))
    ∀ j≤s,∀ f∈materialCoefficients Q R L B m U b j,SmoothColumnOn Ω f := by
  intro Q R
  have hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) Ω :=
    pivotComplement_smooth probe cols (fun a i => contDiffOn_const.mul
      ((sc a i).comp (contDiffOn_id.prodMk hc) (fun z hz => ⟨hz,inside hz⟩))) unit
  exact materialCoefficients_smooth s Q R L B m hm U b
    (fun q _ _ f hf => nativeMaterialOperator_smoothOn Ω O opΩ opO m H center car conn dir b hH hc inside sc sg sd hb q f hf)
    hR hL hB hU hb positive (by simpa only [Fintype.card_fin] using reserve)

end LocalMaterials

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
