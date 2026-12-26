import CriticalEmbedding.Coefficients.NativePhysicalHermiteOperators

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
variable {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
open IsManifold
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section PureOrdinaryComplement

open Module Matrix GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder

/-- Positive definiteness of the measured row Gram separates the two actual
left stresses. The first table is real linear in each left stress. -/
private theorem ordinary_left_stresses_independent
    {S V W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι₀:Type*} [Fintype ι₀] [DecidableEq ι₀]
    (stress:S≃ₗ[ℝ]SymmetricSquare V) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis ι₀ ℝ V) (C:S→L[ℝ]W) (D₁:V→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ V) (right:Fin 2→StrongDual ℝ V) (left:Fin 2→S)
    (H:Matrix ι₀ ι₀ ℂ) (physical:NativePhysicalSampleAt stress metric basis C D₁ ξ right left H) :
    LinearIndependent ℝ (fun i:Fin 2↦(⟨left i,(physical.2.1 i).1⟩:C.ker)) := by
  classical
  let columns:=nativePhysicalPair stress metric basis C D₁ ξ right left
  let x (u:Fin 2) (k:ι₀):S→ₗ[ℝ]ℝ:=
    (basis.coord k).comp (contractionKernelCovectorOperator stress.toLinearMap (right u)).toLinearMap
  have read (k:ι₀) (i:Fin 2):
      columns.1 k i=Complex.mk (x 0 k (left i)) (x 1 k (left i)) := by
    simp only [columns,nativePhysicalPair,openedRightTable,physicalRightColumns,
      Fintype.linearCombination_apply_single,one_smul,fullShapeJetTable,fullShapeJetTableFor]
    rfl
  have independent:LinearIndependent ℝ left:=by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff relation
    let v:Fin 2→ℂ:=fun i↦(coeff i:ℂ)
    have zero (u:Fin 2) (k:ι₀):∑i,coeff i*x u k (left i)=0:=by
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (x u k) relation
    have xv:columns.1 *ᵥ v=0:=by
      funext k
      apply Complex.ext
      · simpa [Matrix.mulVec,dotProduct,v,read,Complex.re_sum,mul_comm] using zero 0 k
      · simpa [Matrix.mulVec,dotProduct,v,read,Complex.im_sum,mul_comm] using zero 1 k
    have gram : (phaseRowGram columns.1 columns.2).PosDef:=physical.2.2.2.2.2.2.1
    have cancel:(phaseRowGram columns.1 columns.2) *ᵥ v=0:=by
      rw [phaseRowGram_eq_weighted H columns.1 columns.2 physical.2.2.1 physical.2.2.2.1,
        ←Matrix.mulVec_mulVec,xv,Matrix.mulVec_zero]
    have eq:v=0:=gram.mulVec_injective (cancel.trans (Matrix.mulVec_zero _).symm)
    intro i
    exact Complex.ofReal_eq_zero.mp (congrFun eq i)
  exact LinearIndependent.of_comp C.ker.subtype independent

/-- An exact section on the image of the frozen pencil. It is one continuous
linear operator on the whole dual, so both real parts of every residual and
all their Schwartz seminorms can use the same operator. -/
private theorem ordinary_complementary_section
    {K V:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (symbol:V→ₗ[ℝ]StrongDual ℝ K) (q:Fin 2→K) (independent:LinearIndependent ℝ q)
    (left:∀v i,symbol v (q i)=0) (square:finrank ℝ V=finrank ℝ K)
    (corank:finrank ℝ symbol.ker=2) :
    ∃T:StrongDual ℝ K→L[ℝ]V,∀f:StrongDual ℝ K,
      (∀i,f (q i)=0) ↔ symbol (T f)=f := by
  classical
  let read:StrongDual ℝ K→ₗ[ℝ](Fin 2→ℝ):=LinearMap.pi
    (fun i↦(ContinuousLinearMap.apply ℝ ℝ (q i)).toLinearMap)
  let combine:=Fintype.linearCombination ℝ q
  let extract:=combine.leftInverse
  have recover (i:Fin 2):extract (q i)=Pi.single i 1:=by
    have eq:=LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr independent.fintypeLinearCombination_injective) (Pi.single i (1:ℝ))
    simpa only [extract,combine,Fintype.linearCombination_apply_single,one_smul] using eq
  have onto:Function.Surjective read:=by
    intro v
    let f:K→L[ℝ]ℝ:=∑i:Fin 2,v i • (ContinuousLinearMap.proj i).comp extract.toContinuousLinearMap
    refine ⟨f,funext fun i↦?_⟩
    change f (q i)=v i
    fin_cases i <;> simp [f,recover,Fin.sum_univ_two]
  have included:symbol.range≤read.ker:=by
    rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i↦left v i)
  have rangeRead:finrank ℝ read.range=2:=by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun]
  have dualDim:finrank ℝ K=finrank ℝ (StrongDual ℝ K):=
    (InnerProductSpace.toDual ℝ K).toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  have eq:symbol.range=read.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq included
    have h₁:=symbol.finrank_range_add_finrank_ker
    have h₂:=read.finrank_range_add_finrank_ker
    omega
  let eD : K ≃ₗ[ℝ] StrongDual ℝ K := (InnerProductSpace.toDual ℝ K).toLinearEquiv
  let W : Submodule ℝ K := symbol.range.map eD.symm.toLinearMap
  haveI : CompleteSpace ↥W := FiniteDimensional.complete ℝ ↥W
  let bW := Module.Basis.ofVectorSpace ℝ ↥W
  have hWmem (w : ↥W) : eD w.val ∈ symbol.range := by
    rcases w.property with ⟨f, hf, hfw⟩
    simpa [← hfw] using hf
  let selectW : ↥W →ₗ[ℝ] V := bW.constr ℝ (fun i => (hWmem (bW i)).choose)
  have hsel (w : ↥W) : symbol (selectW w) = eD w.val := by
    have heq : symbol.comp selectW = eD.toLinearMap.comp W.subtype :=
      bW.ext fun i => by
        simp only [LinearMap.comp_apply, selectW, Module.Basis.constr_basis, Submodule.coe_subtype]
        exact (hWmem (bW i)).choose_spec
    exact DFunLike.congr_fun heq w
  let T : StrongDual ℝ K →L[ℝ] V :=
    (selectW.comp (W.orthogonalProjectionOnto.toLinearMap.comp eD.symm.toLinearMap)).toContinuousLinearMap
  refine ⟨T,fun f↦⟨fun h↦?_,fun h i↦?_⟩⟩
  · have hf:f∈symbol.range:=by rw [eq]; exact LinearMap.mem_ker.mpr (funext h)
    let w : ↥W := ⟨eD.symm f, ⟨f, hf, rfl⟩⟩
    change symbol (selectW (W.orthogonalProjectionOnto (w : K))) = f
    rw [W.orthogonalProjectionOnto_mem_subspace_eq_self w, hsel w]
    exact eD.apply_symm_apply f
  · rw [←h]
    exact left (T f) i

/-- Polymorphic Schwartz postcomposition via a linear map on finite-dimensional
normed spaces, avoiding `ContinuousLinearMap.topologicalSpace` vs norm-topology
diamonds on `StrongDual` / `→L[ℝ]`. -/
private def postcompLinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F) :
    SchwartzMap Model E →L[ℝ] SchwartzMap Model F :=
  SchwartzMap.postcompCLM T.toContinuousLinearMap

private theorem postcompLinear_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F)
    (f : SchwartzMap Model E) (y : Model) : postcompLinear T f y = T (f y) := by
  simp [postcompLinear, SchwartzMap.postcompCLM_apply]

/-- Polymorphic cutoff-to-Schwartz conversion, avoiding `HasCompactSupport`
topology diamonds on `StrongDual`. -/
private theorem compact_smul_to_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (O : Set Model) (op : IsOpen O) (c : Model) (d : ℝ) (hd : 0 < d)
    (g : Model → F) (hg : ContDiffOn ℝ ∞ g O)
    (χ : Model → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (support : tsupport χ ⊆ O) :
    ∃ f : SchwartzMap Model F, ∀ y, f y = (1/2 : ℝ) • (χ (c + d • y) • g (c + d • y)) := by
  let div : Model ≃L[ℝ] Model :=
    { toLinearEquiv := {
        toFun := fun x ↦ d • x, invFun := fun x ↦ d⁻¹ • x,
        left_inv := fun x ↦ by simp [smul_smul, hd.ne'],
        right_inv := fun x ↦ by simp [smul_smul, hd.ne'],
        map_add' := fun x y ↦ smul_add _ _ _, map_smul' := fun a x ↦ smul_comm _ _ _ }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let cut := fun x ↦ χ x • g x
  have global : ContDiff ℝ ∞ cut := ground_cut_extension O op g hg χ smooth support
  have finite : HasCompactSupport cut := compact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ subset_tsupport χ (fun h ↦ hx (by simp [cut, h]))) (isClosed_tsupport χ))
  let f : SchwartzMap Model F :=
    (1/2 : ℝ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ div
      (SchwartzMap.compSubConstCLM ℝ (-c) (finite.toSchwartzMap global))
  refine ⟨f, fun y ↦ ?_⟩
  change (1/2 : ℝ) • (χ (d • y - -c) • g (d • y - -c)) = _
  rw [sub_neg_eq_add, add_comm (d • y) c]

/-- The complement of the two transported stresses is precisely the image of
the original ordinary symbol. The same section solves the real and imaginary
residuals after multiplication by the positive harmonic's imaginary unit. -/
theorem MaterialHaarRoom.pure_draw_complementary_section
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) :
    let field:=P.original j
    let pt:=(c,field.offset c+P.samplingRadius • t.val)
    let ξ:=field.frequency pt
    let C:=N₁.row c
    let M₀:StrongDual ℝ Model→ₗ[ℝ]StrongDual ℝ C.ker:=mixedStressPencil N₁.stress C ξ
    let physical:=field.angular.physical pt (field.inside c hc t)
    let q:=fun i:Fin 2↦(⟨field.angular.left pt i,(physical.2.1 i).1⟩:C.ker)
    finrank ℝ M₀.ker=2 →
    ∃T:StrongDual ℝ C.ker→L[ℝ]StrongDual ℝ Model,
      (∀r:StrongDual ℝ C.ker,(∀i,r (q i)=0) ↔ M₀ (T r)=r) ∧
      ∀m:ℝ,m≠0→∀r s:SchwartzMap Model (StrongDual ℝ C.ker),
        (∀y i,r y (q i)=0)→(∀y i,s y (q i)=0)→
        ∃a b:SchwartzMap Model (StrongDual ℝ Model),
          (∀y,(-m) • M₀ (b y)=r y ∧ m • M₀ (a y)=s y) ∧
          a=m⁻¹ • postcompLinear T.toLinearMap s ∧ b=(-m⁻¹) • postcompLinear T.toLinearMap r := by
  intro field pt ξ C M₀ physical q corank
  have independent:LinearIndependent ℝ q:=ordinary_left_stresses_independent N₁.stress (N₁.metric c)
    P.basis C (fderiv ℝ N₁.row c) ξ (field.angular.right pt) (field.angular.left pt)
    (field.angular.hessian pt) physical
  have square:finrank ℝ (StrongDual ℝ Model)=finrank ℝ C.ker:=by
    calc
      _=finrank ℝ Model:=(InnerProductSpace.toDual ℝ Model).toContinuousLinearEquiv.toLinearEquiv.finrank_eq.symm
      _=finrank ℝ C.ker:=(P.menu c hc).coordinates.toLinearEquiv.finrank_eq.symm
  obtain ⟨T,ht⟩:=ordinary_complementary_section M₀ q independent
    (fun v i↦(physical.2.1 i).2 v) square corank
  refine ⟨T,ht,?_⟩
  intro m hm r s hr hs
  refine ⟨m⁻¹ • postcompLinear T.toLinearMap s,(-m⁻¹) • postcompLinear T.toLinearMap r,?_,rfl,rfl⟩
  intro y
  constructor
  · ext v
    simp [postcompLinear_apply, map_smul, smul_smul, hm, (ht _).mp (hr y)]
  · ext v
    simp [postcompLinear_apply, map_smul, smul_smul, hm, (ht _).mp (hs y)]

end PureOrdinaryComplement

#print axioms MaterialHaarRoom.pure_draw_complementary_section

section PureOrdinaryAllRows

open Module Matrix Manifold IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open scoped LineDeriv ComplexConjugate

variable {Letter:Type*} [DecidableEq Letter]
local notation "Wordₛ" => Letter →₀ ℤ

/-- Express the actual pulled quartic source as a function with values in the
full dual of the fixed kernel. Both real components include the half factor,
the spatial mask and the projection in the displaced metric. -/
theorem MaterialHaarRoom.quartic_full_kernel_source
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (c:Model) (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let w:Wordₛ:=Finsupp.single label harmonic
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    ∃r s:SchwartzMap Model (StrongDual ℝ (N₁.row c).ker),∀y (q:(N₁.row c).ker),
      let x:=c+d • y
      let v:=metricKernelProjection (N₁.metric x) (N₁.row x) q.val
      r y q=(rows.1 x v)/2 ∧ s y q=(rows.2 x v)/2 := by
  intro word rows
  let O:=P.window∩chart.target
  have op:IsOpen O:=P.openWindow.inter chart.open_target
  have binary:=fun a↦pure_quartic_binary_regular ka kb kc chart he op inter_subset_right ia ib ic sa sb sc a grade
  let H:=fun a z↦quarticIntegerBinary ka kb kc chart z a grade
  let re:=fun z↦integerFeedbackStressRead N₁.stress ((H word z).1+(H (-word) z).1)
  let im:=fun z↦integerFeedbackStressRead N₁.stress ((H (-word) z).2-(H word z).2)
  have reSmooth:ContDiffOn ℝ ∞ re O:=(integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary word).fst.add (binary (-word)).fst)
  have imSmooth:ContDiffOn ℝ ∞ im O:=by
    have hsub:im=fun z↦integerFeedbackStressRead N₁.stress (H (-word) z).2 -
        integerFeedbackStressRead N₁.stress (H word z).2 :=
      funext fun z↦map_sub (integerFeedbackStressRead N₁.stress) _ _
    rw [hsub]
    exact ((integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn (binary (-word)).snd).sub
      ((integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn (binary word).snd)
  have projections:=contDiffOn_metricKernelProjection N₁.metric N₁.row N₁.metricSmooth N₁.rowSmooth
    N₁.positive N₁.onto
  have inDomain:O⊆N₁.domain:=fun _ hx↦P.inDomain hx.1
  let embed:((N₁.row c).ker)→L[ℝ]Vg:=(N₁.row c).ker.subtypeL
  let sections:=fun x↦(metricKernelProjection (N₁.metric x) (N₁.row x)).comp embed
  have sectionsSmooth:ContDiffOn ℝ ∞ sections O:=(projections.mono inDomain).clm_comp contDiffOn_const
  let R:Model→Model:=(chart:M→Model) ∘ (chart.symm:Model→M)
  have localId {x:Model} (hx:x∈chart.target):R=ᶠ[𝓝 x] id:=
    Filter.eventually_of_mem (chart.open_target.mem_nhds hx) (fun z hz↦chart.right_inv hz)
  have same {x:Model} (hx:x∈chart.target):
      rows.1 x=χ x • re x ∧ rows.2 x=χ x • im x := by
    have der:fderiv ℝ R x=ContinuousLinearMap.id ℝ Model:=by rw [(localId hx).fderiv_eq,fderiv_id]
    have val:R x=x:=chart.right_inv hx
    change χ x • integerFeedbackStressRead _ (((H word (R x)).1+(H (-word) (R x)).1).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_ ∧
      χ x • integerFeedbackStressRead _ (((H (-word) (R x)).2-(H word (R x)).2).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_
    rw [der,val];exact ⟨rfl,rfl⟩
  have make (σ:Model→StrongDual ℝ Vg) (regular:ContDiffOn ℝ ∞ σ O):
      ∃f:SchwartzMap Model (StrongDual ℝ (N₁.row c).ker),∀y q,let x:=c+d • y
        f y q=χ x*(σ x (sections x q))/2:=by
    obtain ⟨f,hf⟩:=compact_smul_to_schwartz (n:=n) O op c d hd
      (fun x↦(σ x).comp (sections x)) (regular.clm_comp sectionsSmooth) χ smooth compact support
    refine ⟨f,fun y q↦?_⟩
    have hq:=congrArg (fun L:StrongDual ℝ (N₁.row c).ker↦L q) (hf y)
    rw [hq]
    simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
    ring
  obtain ⟨r,hr⟩:=make re reSmooth
  obtain ⟨s,hs⟩:=make im imSmooth
  refine ⟨r,s,?_⟩
  intro y q x v
  rw [hr,hs]
  by_cases hx:x∈O
  · rw [(same hx.2).1,(same hx.2).2];exact ⟨rfl,rfl⟩
  · have zero:χ x=0:=image_eq_zero_of_notMem_tsupport (fun h↦hx (support h))
    change χ x*(re x (sections x q))/2=_ ∧ χ x*(im x (sections x q))/2=_
    simp [rows,quarticFoldedSourceRows,zero]

/-- Package the frozen first-order readings as a Schwartz function on all
kernel tests. Differentiation and multiplication by an offset coordinate act
on the two physical envelopes. -/
private def ordinaryFullRow {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m:ℝ) (x f:Fin n→K→L[ℝ]ℂ) (A:SchwartzMap Model ℂ) :
    SchwartzMap Model (K→L[ℝ]ℂ) :=
  let attach:=fun (L:K→L[ℝ]ℂ)↦SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight L)
  (∑i,attach (x i) (∂_{EuclideanSpace.single i (1:ℝ)} A)) -
    (Complex.I*(m:ℂ)) • ∑i,attach (f i) (SchwartzMap.smulLeftCLM ℂ (fun y:Model↦(y i:ℂ)) A)

private theorem ordinaryFullRow_read {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m:ℝ) (x f:Fin n→K→L[ℝ]ℂ) (A:SchwartzMap Model ℂ) (y:Model) (q:K):
    ordinaryFullRow m x f A y q=physicalOrdinaryStressRow m (fun i↦x i q) (fun i↦f i q) A y:=by
  have temp (i:Fin n):(fun z:Model↦(z i:ℂ)).HasTemperateGrowth:=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  simp only [ordinaryFullRow,SchwartzMap.sum_apply,SchwartzMap.sub_apply,SchwartzMap.smul_apply,
    SchwartzMap.postcompCLM_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temp _),SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    physicalOrdinaryStressRow]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

/-- Complex position and covector columns for an arbitrary fixed kernel test.
Their two real parts are taken from the same ordered pair of sampled right
covectors as the two-by-two Hermite solve. -/
private def ordinaryColumnsOnKernel
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) :
    (Fin n→C.ker→L[ℝ]ℂ)×(Fin n→C.ker→L[ℝ]ℂ) :=
  let x:=fun (u:Fin 2) (i:Fin n)↦
    ((basis.coord i).toContinuousLinearMap.comp (contractionKernelCovectorOperator stress.toLinearMap (b u))).comp C.ker.subtypeL
  let f:=fun (u:Fin 2) (i:Fin n)↦
    ((metricRowCoefficient metric C (mixedStressCovector stress ξ (b u))).comp (dC (basis i))).comp C.ker.subtypeL
  let combine:=fun (a b:StrongDual ℝ C.ker)↦Complex.ofRealCLM.comp a+Complex.I • Complex.ofRealCLM.comp b
  (fun i↦combine (x 0 i) (x 1 i),fun i↦combine (f 0 i) (f 1 i))

private theorem ordinaryColumnsOnKernel_read
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) (l:Fin 2→S)
    (keep:∀i,l i∈C.ker) (i:Fin n) (k:Fin 2) :
    let columns:=ordinaryColumnsOnKernel stress metric basis C dC ξ b
    let pair:=nativePhysicalPair stress metric basis C dC ξ b l
    columns.1 i ⟨_,keep k⟩=pair.1 i k ∧ columns.2 i ⟨_,keep k⟩=pair.2 i k := by
  simp only [ordinaryColumnsOnKernel,nativePhysicalPair,openedRightTable,physicalRightColumns,
    Fintype.linearCombination_apply_single,one_smul,columnsOfRealImag,fullShapeJetTable,fullShapeJetTableFor]
  constructor <;> apply Complex.ext <;> simp

/-- First-order image of the two solved kernel columns, evaluated on the
entire fixed kernel. -/
def MaterialHaarRoom.ordinaryKernelAction
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (t:body (P.sheet j) (P.arity j)) (m:ℝ)
    (A B:SchwartzMap Model ℂ) : SchwartzMap Model ((N₁.row c).ker→L[ℝ]ℂ) :=
  let field:=P.original j
  let p:=(c,field.offset c+P.samplingRadius • t.val)
  let columns:=ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) (field.frequency p) (field.angular.right p)
  ordinaryFullRow m columns.1 columns.2 A+
    ordinaryFullRow m (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (columns.1 i))
      (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (columns.2 i)) B

/-- Lift the two-row solution for the actual folded word to an identity on
every stress in the source kernel. Both quadratures of the complementary
displacement use the same inverse for the original measured symbol. -/
theorem MaterialHaarRoom.pure_quartic_complete_rows
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j c t) ε₀)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap)
    (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap) (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (hm:0<harmonic) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let field:=P.original j
    let p:=(c,field.offset c+P.samplingRadius • t.val)
    let ξ:=field.frequency p
    let M₀:StrongDual ℝ Model→ₗ[ℝ]StrongDual ℝ (N₁.row c).ker:=mixedStressPencil N₁.stress (N₁.row c) ξ
    let w:Wordₛ:=Finsupp.single label harmonic
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    finrank ℝ M₀.ker=2 →
    ∃A B:SchwartzMap Model ℂ,∃a b:SchwartzMap Model (StrongDual ℝ Model),∀y (q:(N₁.row c).ker),
      let x:=c+d • y
      let v:=metricKernelProjection (N₁.metric x) (N₁.row x) q.val
      P.ordinaryKernelAction j c t harmonic A B y q+
          Complex.I*(harmonic:ℂ)*((M₀ (a y) q:ℂ)+Complex.I*(M₀ (b y) q:ℂ))=
        ((rows.1 x v:ℂ)+Complex.I*(rows.2 x v:ℂ))/2 := by
  intro field p ξ M₀ w rows corank
  let K:=(N₁.row c).ker
  let m:ℝ:=harmonic
  have hm':0<m:=Int.cast_pos.mpr hm
  let physical:=field.angular.physical p (field.inside c hc t)
  let q:Fin 2→K:=fun i↦⟨field.angular.left p i,(physical.2.1 i).1⟩
  obtain ⟨A,B,left⟩:=P.pure_quartic_physical_rows j c hc t positive selected lower upper paid he
    ka kb kc ia ib ic sa sb sc χ smooth compact support label harmonic hm grade d hd
  obtain ⟨r,s,actual⟩:=P.quartic_full_kernel_source c he ka kb kc ia ib ic sa sb sc
    χ smooth compact support label harmonic grade d hd
  let G:=P.ordinaryKernelAction j c t m A B
  let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
  let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
  let er := r - postcompLinear re.toLinearMap G
  let ei := s - postcompLinear im.toLinearMap G
  have readings (i:Fin 2) (y:Model):G y (q i)=
      ((r y (q i):ℝ):ℂ)+Complex.I*((s y (q i):ℝ):ℂ):=by
    have col:=ordinaryColumnsOnKernel_read N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ (field.angular.right p) (field.angular.left p) (fun l↦(physical.2.1 l).1)
    have h:=left i y
    have data:=actual y (q i)
    have hcol1 (k:Fin n) :
        ((ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
          ((P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • ↑t))
          ((P.original j).angular.right (c,(P.original j).offset c+P.samplingRadius • ↑t))).1 k) (q i) =
        (nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
          ((P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • ↑t))
          ((P.original j).angular.right (c,(P.original j).offset c+P.samplingRadius • ↑t))
          ((P.original j).angular.left (c,(P.original j).offset c+P.samplingRadius • ↑t))).1 k i := (col k i).1
    have hcol2 (k:Fin n) :
        ((ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
          ((P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • ↑t))
          ((P.original j).angular.right (c,(P.original j).offset c+P.samplingRadius • ↑t))).2 k) (q i) =
        (nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
          ((P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • ↑t))
          ((P.original j).angular.right (c,(P.original j).offset c+P.samplingRadius • ↑t))
          ((P.original j).angular.left (c,(P.original j).offset c+P.samplingRadius • ↑t))).2 k i := (col k i).2
    simp only [G,MaterialHaarRoom.ordinaryKernelAction,_root_.add_apply,
      ordinaryFullRow_read,ContinuousLinearMap.comp_apply,Complex.conjCLE_apply,hcol1,hcol2]
    dsimp only [m]
    change physicalOrdinaryStressRow (harmonic:ℝ)
        ((nativePhysicalPair _ _ _ _ _ _ _ _).1.col i) ((nativePhysicalPair _ _ _ _ _ _ _ _).2.col i) A y +
      physicalOrdinaryStressRow (harmonic:ℝ)
        (fun a => conj ((nativePhysicalPair _ _ _ _ _ _ _ _).1 a i))
        (fun a => conj ((nativePhysicalPair _ _ _ _ _ _ _ _).2 a i)) B y = _
    rw [h,data.1,data.2];push_cast;ring
  obtain ⟨_,_,right⟩:=P.pure_draw_complementary_section j c hc t corank
  have her (y:Model) (test:K) : er y test = r y test - (G y test).re := by
    simp [er, postcompLinear_apply, re]; rfl
  have hei (y:Model) (test:K) : ei y test = s y test - (G y test).im := by
    simp [ei, postcompLinear_apply, im]; rfl
  have eR (y:Model) (i:Fin 2):er y (q i)=0:=by
    rw [her]; simp [readings]
  have eI (y:Model) (i:Fin 2):ei y (q i)=0:=by
    rw [hei]; simp [readings]
  obtain ⟨a,b,back,_,_⟩:=right m hm'.ne' er ei eR eI
  refine ⟨A,B,a,b,?_⟩
  intro y test x v
  have br:=DFunLike.congr_fun (back y).1 test
  have bi:=DFunLike.congr_fun (back y).2 test
  rw [her] at br
  rw [hei] at bi
  change (-m)*(M₀ (b y) test)=r y test-(G y test).re at br
  change m*(M₀ (a y) test)=s y test-(G y test).im at bi
  obtain ⟨realPart,imagPart⟩:=actual y test
  change G y test+Complex.I*(m:ℂ)*((M₀ (a y) test:ℂ)+Complex.I*(M₀ (b y) test:ℂ))=_
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im] <;> linarith

end PureOrdinaryAllRows

#print axioms MaterialHaarRoom.quartic_full_kernel_source
#print axioms MaterialHaarRoom.pure_quartic_complete_rows

section PhysicalPureSymbolExpansion

open Module Matrix GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped LineDeriv ComplexConjugate

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

/-- The real symbol with both the angular covector and the displacement
covector frozen. The material stress test still moves with the shape. -/
def MaterialHaarRoom.projectedOrdinarySymbol
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (c:Model)
    (ξ β:StrongDual ℝ Model) (q:(N₁.row c).ker) (z:Model):ℝ :=
  mixedStressCovector N₁.stress ξ β
    (metricKernelProjection (N₁.metric z) (N₁.row z) q.val)

/-- Differentiate the actual metric projection at the same frozen point.
The derivative of the source metric disappears when evaluated on its kernel. -/
theorem MaterialHaarRoom.projectedOrdinarySymbol_jet
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (c:Model) (hc:c∈P.window)
    (ξ β:StrongDual ℝ Model) (q:(N₁.row c).ker) (v:Model) :
    P.projectedOrdinarySymbol c ξ β q c=mixedStressPencil N₁.stress (N₁.row c) ξ β q ∧
    fderiv ℝ (P.projectedOrdinarySymbol c ξ β q) c v =
      -metricRowCoefficient (N₁.metric c) (N₁.row c) (mixedStressCovector N₁.stress ξ β)
        (fderiv ℝ N₁.row c v q.val) := by
  let projC:=fun x↦metricKernelProjection (N₁.metric x) (N₁.row x)
  let read:=mixedStressCovector N₁.stress ξ β
  let eval:((Vg→L[ℝ]Vg)→L[ℝ]ℝ):=read.comp (ContinuousLinearMap.apply ℝ Vg q.val)
  have smooth:ContDiffAt ℝ ∞ projC c:=(contDiffOn_metricKernelProjection N₁.metric N₁.row
    N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto).contDiffAt (N₁.openDomain.mem_nhds (P.inDomain hc))
  have hder:=eval.hasFDerivAt.comp c ((smooth.differentiableAt (by simp)).hasFDerivAt)
  have exactProjection:=fderiv_metricKernelProjection_apply_of_mem N₁.openDomain N₁.metric N₁.row
    (N₁.metricSmooth.of_le (by simp)) (N₁.rowSmooth.of_le (by simp)) N₁.positive N₁.onto
    (P.inDomain hc) v q.val q.property
  constructor
  · simp only [MaterialHaarRoom.projectedOrdinarySymbol,metricKernelProjection_of_mem _ _ _ q.property]
    rfl
  · change fderiv ℝ (eval ∘ projC) c v = _
    rw [hder.fderiv]
    change read (fderiv ℝ projC c v q.val)=_
    rw [exactProjection,map_neg]
    rfl

/-- The differential and the two divided differences are written in the
original offset variable. They are linear in the coefficient field. -/
def materialFirstDifference {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d:ℝ) (c:Model) (g:Model→F) (Y:Model):F :=
  d⁻¹ • (g (c+d • Y)-g c)

def materialSecondDifference {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d:ℝ) (c:Model) (g:Model→F) (Y:Model):F :=
  (d⁻¹)^2 • (g (c+d • Y)-g c-d • fderiv ℝ g c Y)

/-- The complete modulated scalar operator in one physical row, including
its carrier wavelength, envelope prefactor and connection term. -/
def ordinaryOffsetOperator (d m:ℝ) (c:Model) (A:Model→ℂ)
    (dir:Fin n→Model→ℂ) (Γ:Model→ℂ) (f:SchwartzMap Model ℂ) (Y:Model):ℂ :=
  let x:=c+d • Y
  Complex.I*(m:ℂ)/(d:ℂ)*A x*f Y+
    (∑i,dir i x*fderiv ℝ (f:Model→ℂ) Y (axisₛ i))+(d:ℂ)*Γ x*f Y

def ordinaryOffsetFirst (m:ℝ) (c:Model) (A:Model→ℂ) (dir:Fin n→Model→ℂ)
    (f:SchwartzMap Model ℂ) (Y:Model):ℂ :=
  Complex.I*(m:ℂ)*fderiv ℝ A c Y*f Y+
    ∑i,dir i c*fderiv ℝ (f:Model→ℂ) Y (axisₛ i)

def ordinaryOffsetRemainder (d m:ℝ) (c:Model) (A:Model→ℂ) (dir:Fin n→Model→ℂ)
    (Γ:Model→ℂ) (f:SchwartzMap Model ℂ) (Y:Model):ℂ :=
  (d:ℂ)*(Complex.I*(m:ℂ)*materialSecondDifference d c A Y*f Y+
    (∑i,materialFirstDifference d c (dir i) Y*fderiv ℝ (f:Model→ℂ) Y (axisₛ i))+
    Γ (c+d • Y)*f Y)

theorem ordinaryOffsetOperator_eq (d m:ℝ) (hd:d≠0) (c:Model) (A:Model→ℂ)
    (dir:Fin n→Model→ℂ) (Γ:Model→ℂ) (f:SchwartzMap Model ℂ) (Y:Model):
    ordinaryOffsetOperator d m c A dir Γ f Y=
      Complex.I*(m:ℂ)/(d:ℂ)*A c*f Y+ordinaryOffsetFirst m c A dir f Y+
        ordinaryOffsetRemainder d m c A dir Γ f Y := by
  have h:(d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd
  have directions:
      ∑i,dir i (c+d • Y)*fderiv ℝ (f:Model→ℂ) Y (axisₛ i)=
        (∑i,dir i c*fderiv ℝ (f:Model→ℂ) Y (axisₛ i))+
          (d:ℂ)*∑i,materialFirstDifference d c (dir i) Y*fderiv ℝ (f:Model→ℂ) Y (axisₛ i):=by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [materialFirstDifference,Complex.real_smul,Complex.ofReal_inv]
    field_simp <;> ring
  simp only [ordinaryOffsetOperator,ordinaryOffsetFirst,ordinaryOffsetRemainder,materialSecondDifference,
    Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv,directions]
  field_simp;ring

/-- The original packet's two real right covectors and both signs of their
imaginary combination, expressed throughout the same moving kernel section. -/
def MaterialHaarRoom.ordinaryOffsetSymbols
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model)
    (t:body (P.sheet j) (P.arity j)) (q:(N₁.row c).ker) (sign:ℝ) :
    (Model→ℂ)×(Fin n→Model→ℂ)×(Model→ℂ) :=
  let field:=P.original j
  let p:=(c,field.offset c+P.samplingRadius • t.val)
  let β:=field.angular.right p
  let read:=fun (ζ:StrongDual ℝ Model) (x:Model)↦
    (P.projectedOrdinarySymbol c ζ (β 0) q x:ℂ)+Complex.I*(sign:ℂ)*(P.projectedOrdinarySymbol c ζ (β 1) q x:ℂ)
  let metricStress:=fun (u:Fin 2) (x:Model)↦homogeneousStress N₁.stress (F₁ ∘ chart.symm)
    (fun _↦(InnerProductSpace.toDual ℝ Model).symm (β u)) x
    (metricKernelProjection (N₁.metric x) (N₁.row x) q.val)
  (read (field.frequency p),fun i↦read (EuclideanSpace.proj i),
    fun x↦(metricStress 0 x:ℂ)+Complex.I*(sign:ℂ)*(metricStress 1 x:ℂ))

/-- On every kernel test the first-order part of the real projected operator
equals the two-row construction, using the material coordinate basis selected
when the packet was bought. -/
theorem MaterialHaarRoom.ordinaryKernelAction_first
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j:Fin P.count) (c:Model) (hc:c∈P.window) (t:body (P.sheet j) (P.arity j))
    (m:ℝ) (A B:SchwartzMap Model ℂ) (Y:Model) (q:(N₁.row c).ker):
    let pos:=P.ordinaryOffsetSymbols j c t q 1
    let neg:=P.ordinaryOffsetSymbols j c t q (-1)
    P.ordinaryKernelAction j c t m A B Y q=
      ordinaryOffsetFirst m c pos.1 pos.2.1 A Y+ordinaryOffsetFirst m c neg.1 neg.2.1 B Y ∧
    pos.1 c=0 ∧ neg.1 c=0 := by
  intro pos neg
  let field:=P.original j
  let p:=(c,field.offset c+P.samplingRadius • t.val)
  let ξ:=field.frequency p
  let β:=field.angular.right p
  let cols:=ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c) ξ β
  let sym:=fun (ζ:StrongDual ℝ Model) (u:Fin 2)↦P.projectedOrdinarySymbol c ζ (β u) q
  have regular (u:Fin 2):DifferentiableAt ℝ (sym ξ u) c:=by
    let proj:=fun y↦metricKernelProjection (N₁.metric y) (N₁.row y)
    have reg:ContDiffAt ℝ ∞ proj c:=(contDiffOn_metricKernelProjection _ _ N₁.metricSmooth
      N₁.rowSmooth N₁.positive N₁.onto).contDiffAt (N₁.openDomain.mem_nhds (P.inDomain hc))
    exact ((mixedStressCovector N₁.stress ξ (β u)).contDiff.contDiffAt.comp c
      (reg.clm_apply contDiffAt_const)).differentiableAt (by simp)
  let form (u:Fin 2):Model→L[ℝ]ℝ:=
    (metricRowCoefficient (N₁.metric c) (N₁.row c) (mixedStressCovector N₁.stress ξ (β u))).comp
      ((ContinuousLinearMap.apply ℝ _ q.val).comp (fderiv ℝ N₁.row c))
  have der (u:Fin 2):fderiv ℝ (sym ξ u) c= -form u:=by
    ext v
    exact (P.projectedOrdinarySymbol_jet c hc ξ (β u) q v).2
  have rowD (i:Fin n):cols.1 i q=pos.2.1 i c ∧ conj (cols.1 i q)=neg.2.1 i c:=by
    have h0:=(P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj i) (β 0) q 0).1
    have h1:=(P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj i) (β 1) q 0).1
    have heval (a : StrongDual ℝ Model) :
        contractionKernelCovectorOperator N₁.stress.toLinearMap a q.val =
          contractionKernelCovectorEval (N₁.stress q.val) a := rfl
    dsimp only [pos,neg,MaterialHaarRoom.ordinaryOffsetSymbols]
    rw [h0,h1]
    simp [cols,ordinaryColumnsOnKernel,std,EuclideanSpace.basisFun_repr,mixedStressPencil_apply,
      field,p,β,ξ,heval]
  let F:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (form 0)+Complex.I • Complex.ofRealCLM.comp (form 1)
  have readF (i:Fin n):cols.2 i q=F (axisₛ i):=by
    simp [cols,F,form,ordinaryColumnsOnKernel,std,EuclideanSpace.basisFun_apply]
  have plus:fderiv ℝ pos.1 c Y= -F Y:=by
    have h:=((Complex.ofRealCLM.hasFDerivAt.comp c (regular 0).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 1).hasFDerivAt).const_smul Complex.I)).fderiv
    have heq : pos.1 = (Complex.ofRealCLM ∘ sym ξ 0) + Complex.I • (Complex.ofRealCLM ∘ sym ξ 1) := by
      funext x; simp [pos,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym]
    rw [heq,h]
    simp [F,der,Complex.real_smul]; ring
  have minus:fderiv ℝ neg.1 c Y= -conj (F Y):=by
    have h:=((Complex.ofRealCLM.hasFDerivAt.comp c (regular 0).hasFDerivAt).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 1).hasFDerivAt).const_smul Complex.I)).fderiv
    have heq : neg.1 = (Complex.ofRealCLM ∘ sym ξ 0) - Complex.I • (Complex.ofRealCLM ∘ sym ξ 1) := by
      funext x; simp [neg,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym,sub_eq_add_neg]
    rw [heq,h]
    simp [F,der,Complex.real_smul]; ring
  have vanish (u:Fin 2):sym ξ u c=0:=((P.projectedOrdinarySymbol_jet c hc ξ (β u) q 0).1).trans
    (DFunLike.congr_fun ((field.angular.physical p (field.inside c hc t)).1 u) q)
  refine ⟨?_,by simp [pos,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym,vanish],
             by simp [neg,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym,vanish]⟩
  let Fbar:=Complex.conjCLE.toContinuousLinearMap.comp F
  have expanded:=physical_coordinate_expand F Y
  have expandedBar:=physical_coordinate_expand Fbar Y
  change ordinaryFullRow m cols.1 cols.2 A Y q+
    ordinaryFullRow m (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (cols.1 i))
      (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (cols.2 i)) B Y q=_
  rw [ordinaryFullRow_read,ordinaryFullRow_read]
  have xp:(fun i↦cols.1 i q)=fun i↦pos.2.1 i c:=funext fun i↦(rowD i).1
  have xn:(fun i↦(Complex.conjCLE.toContinuousLinearMap.comp (cols.1 i)) q)=fun i↦neg.2.1 i c:=
    funext fun i↦(rowD i).2
  rw [xp,xn]
  have x1:(∑i,cols.2 i q*(Y i:ℂ))=F Y:=by
    rw [expanded]
    exact Finset.sum_congr rfl (fun i _↦by rw [readF,mul_comm])
  have x2:(∑i,(Complex.conjCLE.toContinuousLinearMap.comp (cols.2 i)) q*(Y i:ℂ))=conj (F Y):=by
    change (∑i,conj (cols.2 i q)*(Y i:ℂ))=Fbar Y
    rw [expandedBar]
    exact Finset.sum_congr rfl (fun i _↦by rw [readF,mul_comm]; rfl)
  simp only [physicalOrdinaryStressRow,ordinaryOffsetFirst,plus,minus,x1,x2]
  ring

/-- Exact residual of the two actual kernel columns, on every fixed test
and before pricing any Taylor remainder. -/
theorem MaterialHaarRoom.two_column_offset_residual
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j:Fin P.count) (c:Model) (hc:c∈P.window) (t:body (P.sheet j) (P.arity j))
    (m d:ℝ) (hd:0<d) (A B:SchwartzMap Model ℂ) (Y:Model) (q:(N₁.row c).ker):
    let pos:=P.ordinaryOffsetSymbols j c t q 1
    let neg:=P.ordinaryOffsetSymbols j c t q (-1)
    ordinaryOffsetOperator d m c pos.1 pos.2.1 pos.2.2 A Y+
      ordinaryOffsetOperator d m c neg.1 neg.2.1 neg.2.2 B Y-P.ordinaryKernelAction j c t m A B Y q=
        ordinaryOffsetRemainder d m c pos.1 pos.2.1 pos.2.2 A Y+
        ordinaryOffsetRemainder d m c neg.1 neg.2.1 neg.2.2 B Y := by
  intro pos neg
  obtain ⟨paid,pz,nz⟩:=P.ordinaryKernelAction_first std j c hc t m A B Y q
  rw [ordinaryOffsetOperator_eq d m hd.ne',ordinaryOffsetOperator_eq d m hd.ne',paid,pz,nz]
  ring

private theorem ordinaryReturnCovectors_smooth (c : Model) (d : ℝ)
    (β : Fin 2 → StrongDual ℝ Model) (carrier : Model → ℂ) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) {Ω : Set Model}
    (phase : ContDiffOn ℝ ∞ carrier Ω) :
    ContDiffOn ℝ ∞ (fun x ↦ (ordinaryReturnCovectors c d β carrier A B a b x).1) Ω ∧
    ContDiffOn ℝ ∞ (fun x ↦ (ordinaryReturnCovectors c d β carrier A B a b x).2) Ω := by
  let y := fun x : Model ↦ d⁻¹ • (x-c)
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sA := (A.smooth'.comp sy).contDiffOn (s := Ω)
  have sB := (B.smooth'.comp sy).contDiffOn (s := Ω)
  have sa := (a.smooth'.comp sy).contDiffOn (s := Ω)
  have sb := (b.smooth'.comp sy).contDiffOn (s := Ω)
  have re := Complex.reCLM.contDiff.comp_contDiffOn phase
  have im := Complex.imCLM.contDiff.comp_contDiffOn phase
  have plus := phase.mul (sA.add sB)
  have minus := (phase.mul (contDiffOn_const (c := Complex.I))).mul (sA.sub sB)
  let sharp := (InnerProductSpace.toDual ℝ Model).symm.toContinuousLinearEquiv.toContinuousLinearMap
  constructor
  · exact ((((Complex.reCLM.contDiff.comp_contDiffOn plus).smul contDiffOn_const).add
      ((Complex.reCLM.contDiff.comp_contDiffOn minus).smul contDiffOn_const)).const_smul d |>.add
      ((sharp.contDiff.comp_contDiffOn ((re.smul sa).sub (im.smul sb))).const_smul (d^2)))
  · exact ((((Complex.imCLM.contDiff.comp_contDiffOn plus).smul contDiffOn_const).add
      ((Complex.imCLM.contDiff.comp_contDiffOn minus).smul contDiffOn_const)).const_smul d |>.add
      ((sharp.contDiff.comp_contDiffOn ((re.smul sb).add (im.smul sa))).const_smul (d^2)))

/-- Read one complex scalar times a fixed real right covector through the
two real Levi-Civita stresses of the original map. -/
def ordinaryColumnStrain (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (β : StrongDual ℝ Model) (f : Model → ℂ) (x : Model) (t : Vg) : ℂ :=
  let e := (InnerProductSpace.toDual ℝ Model).symm β
  (homogeneousStress j G (fun y ↦ (f y).re • e) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ (f y).im • e) x t : ℂ)

private theorem ordinaryColumnStrain_read
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (β : StrongDual ℝ Model) (f : Model → ℂ) (x : Model) (t : Vg)
    (hf : DifferentiableAt ℝ f x) :
    let e := (InnerProductSpace.toDual ℝ Model).symm β
    let v := contractionKernelCovectorOperator j.toLinearMap β t
    ordinaryColumnStrain j G β f x t =
      f x * (homogeneousStress j G (fun _ ↦ e) x t : ℂ) + fderiv ℝ f x v := by
  intro e v
  let re := fun y ↦ (f y).re
  let im := fun y ↦ (f y).im
  have dr := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have di := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have r := homogeneousStress_cutoff j G re (fun _ ↦ e) dr.differentiableAt (differentiableAt_const e)
  have h := homogeneousStress_cutoff j G im (fun _ ↦ e) di.differentiableAt (differentiableAt_const e)
  change (homogeneousStress j G (fun y ↦ re y • e) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ im y • e) x t : ℂ) = _
  rw [r,h,cutoffStress_eq_mixed,cutoffStress_eq_mixed]
  have realD : fderiv ℝ re x = Complex.reCLM.comp (fderiv ℝ f x) := dr.fderiv
  have imagD : fderiv ℝ im x = Complex.imCLM.comp (fderiv ℝ f x) := di.fderiv
  have sharp : InnerProductSpace.toDual ℝ Model e = β :=
    (InnerProductSpace.toDual ℝ Model).apply_symm_apply β
  have hv : contractionKernelCovectorEval (j t) β = v := rfl
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    mixedStressCovector_apply,sharp,hv,realD,imagD,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply]
  apply Complex.ext <;> simp [re,im,Complex.mul_re,Complex.mul_im] <;> ring

/-- The carrier and the spatially rescaled profile are both differentiated.
The scalar cutoff contributes its own conormal term at the same physical
point. Its contribution is present even outside the central plateau. -/
theorem ordinaryOffsetOperator_cut_column
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (ξ β : StrongDual ℝ Model) (k : Model → Vg)
    (c : Model) (d m : ℝ) (hd : d ≠ 0) (carrier : Model → ℂ)
    (χ : Model → ℝ) (f : SchwartzMap Model ℂ) (y : Model) :
    let x := c + d • y
    let z := fun p : Model ↦ d⁻¹ • (p-c)
    let packet := fun p ↦ (χ p : ℂ) * ((d : ℂ) * (carrier p * f (z p)))
    let symbol := fun p ↦ (mixedStressCovector j ξ β (k p) : ℂ)
    let dir := fun i p ↦ (mixedStressCovector j (EuclideanSpace.proj i) β (k p) : ℂ)
    let Γ := fun p ↦ (homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm β) p (k p) : ℂ)
    DifferentiableAt ℝ carrier x → DifferentiableAt ℝ χ x →
    (∀ v, fderiv ℝ carrier x v = Complex.I * (m : ℂ) / (d : ℂ)^2 * carrier x * (ξ v : ℂ)) →
    ordinaryColumnStrain j G β packet x (k x) =
      carrier x * ((χ x : ℂ) * ordinaryOffsetOperator d m c symbol dir Γ f y +
        (d : ℂ) * f y * (mixedStressCovector j (fderiv ℝ χ x) β (k x) : ℂ)) := by
  intro x z packet symbol dir Γ phase cut speed
  let v := contractionKernelCovectorOperator j.toLinearMap β (k x)
  have hdz := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul (d⁻¹ : ℝ)
  have restored : z x = y := by simp [z,x,smul_smul,hd]
  have hprofile := (f.smooth'.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x hdz
  have hcut := Complex.ofRealCLM.hasFDerivAt.comp x cut.hasFDerivAt
  have hp := hcut.mul ((phase.hasFDerivAt.mul hprofile).const_mul (d : ℂ))
  have reg : DifferentiableAt ℝ packet x := hp.differentiableAt
  rw [ordinaryColumnStrain_read j G β packet x (k x) reg]
  have value : packet x = (χ x : ℂ) * ((d : ℂ) * (carrier x * f y)) := by
    simp only [packet,restored]
  have der := congrArg (fun L : Model →L[ℝ] ℂ ↦ L v) hp.fderiv
  change fderiv ℝ packet x v = _ at der
  change _ + fderiv ℝ packet x v = _
  rw [value,der]
  have read (i : Fin n) : dir i x = (v i : ℂ) := rfl
  have atx : d⁻¹ • (x-c) = y := restored
  have hfcoe : f.toFun = (f : Model → ℂ) := rfl
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,Complex.ofRealCLM_apply,
    id_eq,Pi.smul_apply,Pi.mul_apply,atx,hfcoe,map_smul,Complex.real_smul,Complex.ofReal_inv,Function.comp_apply]
  rw [speed v,physical_coordinate_expand (fderiv ℝ (f : Model → ℂ) y) v]
  change _ = carrier x * ((χ x : ℂ) * (Complex.I * (m : ℂ) / (d : ℂ) * (ξ v : ℂ) * f y +
    (∑ i, dir i x * fderiv ℝ (f : Model → ℂ) y (axisₛ i)) +
    (d : ℂ) * Γ x * f y) + (d : ℂ) * f y * (fderiv ℝ χ x v : ℂ))
  simp only [read]
  have dc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  field_simp [Γ,dc] <;> ring

/-- On the paid phase germ the double character used by the material table
has exactly the frequency of the ordinary column at wavelength d². -/
theorem ordinary_double_character_speed {κ : Type*} [DecidableEq κ]
    (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ) (ξ : StrongDual ℝ Model)
    (center x : Model) (d : ℝ) (wavelength : wave l = d^2)
    (affine : φ l =ᶠ[𝓝 x] fun y ↦ ξ (y-center)) :
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    DifferentiableAt ℝ carrier x ∧ ∀ v, fderiv ℝ carrier x v =
      Complex.I * (2 : ℂ) / (d : ℂ)^2 * carrier x * (ξ v : ℂ) := by
  classical
  intro carrier
  let h : ℂ := Complex.I * 2 / (d : ℂ)^2
  let g := fun y : Model ↦ Complex.exp (h * (ξ (y-center) : ℂ))
  have repr : carrier =ᶠ[𝓝 x] g := by
    filter_upwards [affine] with z hz
    let row := Finsupp.single l (2 : ℤ)
    have sum : (∑ k ∈ row.support, (row k : ℝ) * φ k z / wave k) = 2 * ξ (z-center) / d^2 := by
      simp [row,hz,wavelength]
    change (∏ k ∈ row.support, Complex.exp (Complex.I * ((φ k z / wave k : ℝ) : ℂ)) ^ row k) = _
    rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp row φ wave) z,sum]
    apply congrArg Complex.exp
    dsimp only [h]
    push_cast
    ring
  have hd := ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const center)
  have derivG := ((Complex.ofRealCLM.hasFDerivAt.comp x hd).const_smul h).cexp
  have reg : DifferentiableAt ℝ g x := derivG.differentiableAt
  refine ⟨reg.congr_of_eventuallyEq repr,?_⟩
  intro v
  rw [repr.fderiv_eq,repr.eq_of_nhds]
  have read := congrArg (fun L : Model →L[ℝ] ℂ ↦ L v) derivG.fderiv
  simpa [g,h,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using read

private theorem ordinaryOffsetOperator_join_right (c y : Model) (h : ℂ)
    (dr mr : ℝ) (A B Γ Θ : Model → ℂ) (p q : Fin n → Model → ℂ)
    (f : SchwartzMap Model ℂ) :
    ordinaryOffsetOperator dr mr c (fun x ↦ A x + h*B x)
      (fun i x ↦ p i x + h*q i x) (fun x ↦ Γ x + h*Θ x) f y =
        ordinaryOffsetOperator dr mr c A p Γ f y + h*ordinaryOffsetOperator dr mr c B q Θ f y := by
  let x := c + dr • y
  have sums : (∑ i, (p i x + h*q i x)*fderiv ℝ (f : Model → ℂ) y (axisₛ i)) =
      (∑ i, p i x*fderiv ℝ (f : Model → ℂ) y (axisₛ i)) +
        h*(∑ i, q i x*fderiv ℝ (f : Model → ℂ) y (axisₛ i)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  dsimp only [ordinaryOffsetOperator]
  rw [sums]
  ring

/-- The two actual right covectors of the sampled ordinary mode produce the
offset operator on the moving test. The same doubled material character
multiplies the transition-region term for both signs. -/
theorem MaterialHaarRoom.ordinaryOffsetSymbols_cut_realization
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count) (c y : Model)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (s d : ℝ) (hd : d ≠ 0)
    (f : SchwartzMap Model ℂ) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c + d • y
    let G := F₁ ∘ (chart.symm : Model → M)
    let field := P.original j
    let p := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency p
    let β := field.angular.right p
    let k := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z) q.val
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let packet := fun z ↦ (χ z : ℂ) * ((d : ℂ) * (carrier z * f (d⁻¹ • (z-c))))
    let read := fun i ↦ ordinaryColumnStrain N₁.stress G (β i) packet x (k x)
    let cut := fun i ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β i) (k x) : ℂ)
    let symbols := P.ordinaryOffsetSymbols j c t q s
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) → DifferentiableAt ℝ χ x →
    read 0 + Complex.I*(s : ℂ)*read 1 =
      carrier x * ((χ x : ℂ) * ordinaryOffsetOperator d 2 c symbols.1 symbols.2.1 symbols.2.2 f y +
        (d : ℂ) * f y * (cut 0 + Complex.I*(s : ℂ)*cut 1)) := by
  intro x G field p ξ β k carrier packet read cut symbols affine reg
  let A := fun (i : Fin 2) z ↦ (mixedStressCovector N₁.stress ξ (β i) (k z) : ℂ)
  let Q := fun (i : Fin 2) (u : Fin n) z ↦
    (mixedStressCovector N₁.stress (EuclideanSpace.proj u) (β i) (k z) : ℂ)
  let Γ := fun (i : Fin 2) z ↦ (homogeneousStress N₁.stress G
    (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm (β i)) z (k z) : ℂ)
  let h := Complex.I * (s : ℂ)
  have phase := ordinary_double_character_speed l φ wave ξ center x d wavelength affine
  have col (i : Fin 2) : read i = carrier x * ((χ x : ℂ) *
      ordinaryOffsetOperator d 2 c (A i) (Q i) (Γ i) f y + (d : ℂ)*f y*cut i) :=
    ordinaryOffsetOperator_cut_column N₁.stress G ξ (β i) k c d 2 hd carrier χ f y
      phase.1 reg phase.2
  have joined : ordinaryOffsetOperator d 2 c symbols.1 symbols.2.1 symbols.2.2 f y =
      ordinaryOffsetOperator d 2 c (A 0) (Q 0) (Γ 0) f y +
        h*ordinaryOffsetOperator d 2 c (A 1) (Q 1) (Γ 1) f y :=
    ordinaryOffsetOperator_join_right c y h d 2 (A 0) (A 1) (Γ 0) (Γ 1) (Q 0) (Q 1) f
  rw [col 0,col 1,joined]
  dsimp only [h]
  ring

/-- Subtract the solved Hermite row from the two measured cut columns.
Only their existing Taylor remainders and their two cutoff derivatives
remain, with the phase evaluated at the same physical point. -/
theorem MaterialHaarRoom.two_column_cut_residual
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c y : Model) (hc : c ∈ P.window)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (d : ℝ) (hd : 0 < d)
    (A B : SchwartzMap Model ℂ) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c + d • y
    let G := F₁ ∘ (chart.symm : Model → M)
    let field := P.original j
    let p := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency p
    let β := field.angular.right p
    let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let scalar := fun (f : SchwartzMap Model ℂ) z ↦
      (χ z : ℂ) * ((d : ℂ) * (carrier z * f (d⁻¹ • (z-c))))
    let read := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
      ordinaryColumnStrain N₁.stress G (β 0) (scalar f) x k +
        Complex.I*(s : ℂ)*ordinaryColumnStrain N₁.stress G (β 1) (scalar f) x k
    let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) k : ℂ) +
      Complex.I*(s : ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) k : ℂ)
    let rem := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
      let sym := P.ordinaryOffsetSymbols j c t q s
      ordinaryOffsetRemainder d 2 c sym.1 sym.2.1 sym.2.2 f y
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) → DifferentiableAt ℝ χ x →
    read 1 A + read (-1) B - carrier x * (χ x : ℂ) * P.ordinaryKernelAction j c t 2 A B y q =
      carrier x * ((χ x : ℂ) * (rem 1 A + rem (-1) B) +
        (d : ℂ) * (A y * cut 1 + B y * cut (-1))) := by
  intro x G field p ξ β k carrier scalar read cut rem affine reg
  let op := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
    let sym := P.ordinaryOffsetSymbols j c t q s
    ordinaryOffsetOperator d 2 c sym.1 sym.2.1 sym.2.2 f y
  have component (s : ℝ) (f : SchwartzMap Model ℂ) :
      read s f = carrier x * ((χ x : ℂ)*op s f + (d : ℂ)*f y*cut s) :=
    P.ordinaryOffsetSymbols_cut_realization j c y t q s d hd.ne' f χ l φ wave center wavelength affine reg
  have cancel : op 1 A + op (-1) B - P.ordinaryKernelAction j c t 2 A B y q =
      rem 1 A + rem (-1) B :=
    P.two_column_offset_residual std j c hc t 2 d hd A B y q
  rw [component 1 A,component (-1) B,←cancel]
  ring

/-- Compute the material stress of a modulated, varying complementary
covector. Its connection and its envelope derivative stay together in H,
while the derivative of its scalar multiplier produces the mixed symbol. -/
private theorem varyingOrdinaryColumn_read
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (e : Model → Model) (f : Model → ℂ) (x : Model) (t : Vg)
    (hf : DifferentiableAt ℝ f x) (he : DifferentiableAt ℝ e x) :
    let val := (homogeneousStress j G (fun z ↦ (f z).re • e z) x t : ℂ) +
      Complex.I * (homogeneousStress j G (fun z ↦ (f z).im • e z) x t : ℂ)
    let v := contractionKernelCovectorOperator j.toLinearMap (InnerProductSpace.toDual ℝ Model (e x)) t
    val = f x * (homogeneousStress j G e x t : ℂ) + fderiv ℝ f x v := by
  intro val v
  let re := fun y ↦ (f y).re
  let im := fun y ↦ (f y).im
  have dr := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have di := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have r := homogeneousStress_cutoff j G re e dr.differentiableAt he
  have h := homogeneousStress_cutoff j G im e di.differentiableAt he
  change (homogeneousStress j G (fun y ↦ re y • e y) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ im y • e y) x t : ℂ) = _
  rw [r,h,cutoffStress_eq_mixed,cutoffStress_eq_mixed]
  have realD : fderiv ℝ re x = Complex.reCLM.comp (fderiv ℝ f x) := dr.fderiv
  have imagD : fderiv ℝ im x = Complex.imCLM.comp (fderiv ℝ f x) := di.fderiv
  have hv : contractionKernelCovectorEval (j t) (InnerProductSpace.toDual ℝ Model (e x)) = v := rfl
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    mixedStressCovector_apply,hv,realD,imagD,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply]
  apply Complex.ext <;> simp [re,im,Complex.mul_re,Complex.mul_im] <;> ring

/-- The d² complementary displacement has the same frozen symbol as the
ordinary inverse. Its additional mixed symbol is exactly the projection
drift, evaluated on the original Schwartz covector at the offset point. -/
theorem ordinary_double_complement_strain
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target) (ξ : StrongDual ℝ Model)
    (c y : Model) (d : ℝ) (hd : d ≠ 0) (t k : Vg)
    (a : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c + d • y
    let z := fun u : Model ↦ d⁻¹ • (u-c)
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let e := fun u ↦ (InnerProductSpace.toDual ℝ Model).symm (a (z u))
    let f := fun u ↦ (χ u : ℂ) * ((d : ℂ)^2 * carrier u)
    let read := (homogeneousStress j G (fun u ↦ (f u).re • e u) x k : ℂ) +
      Complex.I * (homogeneousStress j G (fun u ↦ (f u).im • e u) x k : ℂ)
    (φ l =ᶠ[𝓝 x] fun u ↦ ξ (u-center)) → DifferentiableAt ℝ χ x →
    read - carrier x * (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) t : ℂ) =
      carrier x * ((χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) (k-t) : ℂ) +
        (d : ℂ)^2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) +
          (mixedStressCovector j (fderiv ℝ χ x) (a y) k : ℂ))) := by
  intro x z carrier e f read affine cut
  let L := mixedStressCovector j ξ (a y)
  have restore : z x = y := by simp [z,x,smul_smul,hd]
  have sy : ContDiff ℝ ∞ z := (contDiff_id.sub contDiff_const).const_smul _
  let sharp := (InnerProductSpace.toDual ℝ Model).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have se : ContDiff ℝ ∞ e := sharp.contDiff.comp (a.smooth'.comp sy)
  have phase := ordinary_double_character_speed l φ wave ξ center x d wavelength affine
  have hf := (Complex.ofRealCLM.hasFDerivAt.comp x cut.hasFDerivAt).mul
    (phase.1.hasFDerivAt.const_mul ((d : ℂ)^2))
  let v := contractionKernelCovectorOperator j.toLinearMap (a y) k
  have base : InnerProductSpace.toDual ℝ Model (e x) = a y := by
    simp only [e,restore,LinearIsometryEquiv.apply_symm_apply]
  have actual := varyingOrdinaryColumn_read j G e f x k hf.differentiableAt
    (se.differentiable (by simp) x)
  dsimp only at actual
  change read = f x * (homogeneousStress j G e x k : ℂ) +
    fderiv ℝ f x (contractionKernelCovectorOperator j.toLinearMap _ k) at actual
  rw [base] at actual
  have df := congrArg (fun Dv : Model →L[ℝ] ℂ ↦ Dv v) hf.fderiv
  change fderiv ℝ f x v = _ at df
  change read = f x * (homogeneousStress j G e x k : ℂ) + fderiv ℝ f x v at actual
  rw [actual,df,map_sub]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Function.comp_apply]
  rw [phase.2 v]
  change _ - _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((L k - L t : ℝ) : ℂ) +
    (d : ℂ)^2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  simp only [f,Complex.ofReal_sub]
  have dc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  change _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((ξ v : ℂ) - (L t : ℂ)) +
    (d : ℂ)^2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  field_simp [dc,L] <;> ring

/-- Expand the stress of the two already placed covectors into the six
actual columns. Both quadratures use the same scalar amplitudes and the
same Riesz representatives as the placement. -/
theorem ordinaryReturnCovectors_stress_columns
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (c : Model) (d : ℝ) (β : Fin 2 → StrongDual ℝ Model) (carrier : Model → ℂ)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    (χ : Model → ℝ) (x : Model) (t : Vg) (cut : DifferentiableAt ℝ χ x)
    (phase : DifferentiableAt ℝ carrier x) :
    let y := fun u : Model ↦ d⁻¹ • (u-c)
    let f := fun (P : SchwartzMap Model ℂ) u ↦ (χ u : ℂ)*((d : ℂ)*(carrier u * P (y u)))
    let g := fun u ↦ (χ u : ℂ)*((d : ℂ)^2*carrier u)
    let sharp := (InnerProductSpace.toDual ℝ Model).symm
    let E := fun (h : SchwartzMap Model (StrongDual ℝ Model)) u ↦ sharp (h (y u))
    let column := fun (s : Model → ℂ) (e : Model → Model) ↦
      (homogeneousStress j G (fun u ↦ (s u).re • e u) x t : ℂ) +
        Complex.I*(homogeneousStress j G (fun u ↦ (s u).im • e u) x t : ℂ)
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    (homogeneousStress j G (fun u ↦ χ u • (cov u).1) x t : ℂ) +
        Complex.I*(homogeneousStress j G (fun u ↦ χ u • (cov u).2) x t : ℂ) =
      (ordinaryColumnStrain j G (β 0) (f A) x t + Complex.I*ordinaryColumnStrain j G (β 1) (f A) x t) +
      (ordinaryColumnStrain j G (β 0) (f B) x t - Complex.I*ordinaryColumnStrain j G (β 1) (f B) x t) +
      (column g (E a) + Complex.I*column g (E b)) := by
  intro y f g sharp E column cov
  let scalar : Fin 6 → Model → ℂ := ![f A,fun u ↦ Complex.I*f A u,f B,
    fun u ↦ -Complex.I*f B u,g,fun u ↦ Complex.I*g u]
  let dir : Fin 6 → Model → Model := ![fun _ ↦ sharp (β 0),fun _ ↦ sharp (β 1),
    fun _ ↦ sharp (β 0),fun _ ↦ sharp (β 1),E a,E b]
  have regularY : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have hc := Complex.ofRealCLM.differentiableAt.comp x cut
  have hf (P : SchwartzMap Model ℂ) : DifferentiableAt ℝ (f P) x :=
    hc.mul ((phase.mul ((P.smooth'.comp regularY).differentiable (by simp) x)).const_mul _)
  have hg : DifferentiableAt ℝ g x := hc.mul (phase.const_mul _)
  have hs (i : Fin 6) : DifferentiableAt ℝ (scalar i) x := by
    fin_cases i <;> first | exact hf A | exact (hf A).const_mul _ | exact hf B |
      exact (hf B).const_mul _ | exact hg | exact hg.const_mul _
  have he (P : SchwartzMap Model (StrongDual ℝ Model)) : DifferentiableAt ℝ (E P) x :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      ((P.smooth'.comp regularY).differentiable (by simp) x)
  have hv (i : Fin 6) : DifferentiableAt ℝ (dir i) x := by
    fin_cases i <;> first | exact differentiableAt_const _ | exact he a | exact he b
  have quadrature (op : ℂ →L[ℝ] ℝ) (i : Fin 6) :
      DifferentiableAt ℝ (fun u ↦ op (scalar i u) • dir i u) x :=
    (op.differentiableAt.comp x (hs i)).smul (hv i)
  let sr := fun (i : Fin 6) u ↦ (scalar i u).re • dir i u
  let si := fun (i : Fin 6) u ↦ (scalar i u).im • dir i u
  have realEq : (fun u ↦ χ u • (cov u).1) = fun u ↦ ∑ i, sr i u := by
    funext u
    simp [cov,ordinaryReturnCovectors,sr,scalar,dir,E,f,g,y,sharp,Fin.sum_univ_succ,
      ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_im,
      map_sub,map_add,map_smul,smul_add,smul_sub,smul_smul]
    <;> module
  have imagEq : (fun u ↦ χ u • (cov u).2) = fun u ↦ ∑ i, si i u := by
    funext u
    simp [cov,ordinaryReturnCovectors,si,scalar,dir,E,f,g,y,sharp,Fin.sum_univ_succ,
      ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_im,
      map_sub,map_add,map_smul,smul_add,smul_sub,smul_smul]
    <;> module
  have rsum := homogeneousStress_finset_sum j G Finset.univ sr x
    (fun i _ ↦ quadrature Complex.reCLM i)
  have isum := homogeneousStress_finset_sum j G Finset.univ si x
    (fun i _ ↦ quadrature Complex.imCLM i)
  rw [realEq,imagEq,rsum,isum]
  have neg (h : Model → Model) (dh : DifferentiableAt ℝ h x) :
      homogeneousStress j G (fun u ↦ -(h u)) x t = -homogeneousStress j G h x t := by
    have add := homogeneousStress_add j G h (fun u ↦ -(h u)) dh dh.neg
    simp only [add_neg_cancel,homogeneousStress_zero] at add
    have zero : homogeneousStress j G h x t + homogeneousStress j G (fun u ↦ -(h u)) x t = 0 :=
      (congrArg (fun L : StrongDual ℝ Vg ↦ L t) add).symm
    linarith only [zero]
  have sign (s : Model → ℂ) (e : Model → Model) (ss : DifferentiableAt ℝ s x) (se : DifferentiableAt ℝ e x) :
      homogeneousStress j G (fun u ↦ -(s u).im • e u) x t =
          -homogeneousStress j G (fun u ↦ (s u).im • e u) x t ∧
      homogeneousStress j G (fun u ↦ -(s u).re • e u) x t =
          -homogeneousStress j G (fun u ↦ (s u).re • e u) x t := by
    constructor
    · simpa only [neg_smul] using neg (fun u => (s u).im • e u) ((Complex.imCLM.differentiableAt.comp x ss).smul se)
    · simpa only [neg_smul] using neg (fun u => (s u).re • e u) ((Complex.reCLM.differentiableAt.comp x ss).smul se)
  let e₁ := fun _ : Model ↦ sharp (β 1)
  have nA := (sign (f A) e₁ (hf A) (differentiableAt_const _)).1
  have nB := (sign (f B) e₁ (hf B) (differentiableAt_const _)).2
  have nb := (sign g (E b) hg (he b)).1
  change homogeneousStress j G (fun u ↦ -((f A u).im) • sharp (β 1)) x t = _ at nA
  change homogeneousStress j G (fun u ↦ -((f B u).re) • sharp (β 1)) x t = _ at nB
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ,sr,si,scalar,dir,column,ordinaryColumnStrain,
      Complex.mul_re,Complex.mul_im,← neg_smul] at nA nB nb ⊢ <;>
    linarith only [nA,nB,nb]

/-- The paid rows and their right inverses control the complete mixed-symbol
drift of the complementary profile. The price is uniform in the center,
the cutoff, the profile and the chosen center-kernel test. -/
theorem exists_ordinary_cut_complement_drift_price
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (met : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ u : Vg, u ≠ 0 → 0 < met u u) (R₀ R_B : ℝ) (rowNN : 0 ≤ R₀)
    (N : ℕ) (first : 1 ≤ N) :
    ∃ MP : ℝ, 0 ≤ MP ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω K : Set Model)
      (μ Δ cG G₀ F₀ E₀ : ℝ) (G : Model → Target)
      (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
      (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame),
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → Δ ≤ 1 →
      PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ N cG G₀ R₀ R_B F₀ E₀ →
      ∀ c ∈ K, ∀ d : ℝ, 0 < d → d ≤ (b : ℝ) →
      ∀ (χ : Model → ℝ) (bχ : {s : ℝ // 0 < s}) (Cχ : ℝ),
        ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (ξ : StrongDual ℝ Model) (a : SchwartzMap Model (StrongDual ℝ Model)) (p : ℕ),
        let B := physicalMaterialShapeRow j μ G frame strength
        let P := fun u ↦ metricKernelProjection met (B u)
        let x := fun y : Model ↦ c + d • y
        let e := EuclideanSpace.basisFun (Fin n) ℝ
        let L := fun i ↦ mixedStressCovector j ξ (InnerProductSpace.toDual ℝ Model (e i))
        let rectangle := ∑ i ∈ Finset.range (N+1),
            (SchwartzMap.seminorm ℝ p i a + SchwartzMap.seminorm ℝ (p+1) i a)
        let cost := fun i ↦ (2 : ℝ)^N * ((max 1 (d/(bχ : ℝ)))^N*Cχ) *
          (‖L i‖ * ((2 : ℝ)^N*MP*(d/(b : ℝ))*‖e i‖*rectangle))
        ∀ (q : (B c).ker) (y : Model) (k : ℕ), k ≤ N →
          ‖y‖^p * ‖iteratedFDeriv ℝ k (fun z ↦ χ (x z) *
            mixedStressCovector j ξ (a z) (P (x z) q.val - q.val)) y‖ ≤
            (∑ i, cost i)*‖q.val‖ := by
  classical
  obtain ⟨Mrow,_,material⟩ := exists_physical_material_row_jet_price (k := qFrame) j N R₀ rowNN
  obtain ⟨MP,hMP,buy⟩ := exists_physicalHermite_cut_complement_projection_price
    (Q := CriticalEmbedding.E qFrame) (n := n) met positive R_B Mrow N first
  refine ⟨MP,hMP,?_⟩
  intro b Ω K μ Δ cG G₀ F₀ E₀ G frame strength op convex inside small geo c hc d hd fit χ bχ Cχ cut support
  intro ξ a p B P x e L rectangle cost q y k hk
  obtain ⟨rows,sections⟩ := material b Ω K μ Δ cG G₀ R_B F₀ E₀ G frame strength op inside small geo
  have pay := buy b Ω K B op convex inside geo.onto geo.rowSmooth rows sections c hc d hd fit χ bχ Cχ cut support
  let term := fun (i : Fin n) z ↦ χ (x z) * (L i (P (x z) q.val - q.val) * (a z (e i)))
  have bound (i : Fin n) : ‖y‖^p * ‖iteratedFDeriv ℝ k (term i) y‖ ≤ cost i * ‖q.val‖ :=
    pay (L i) (e i) a p q y k hk
  have expand (z : Model) (v : Vg) :
      mixedStressCovector j ξ (a z) v = ∑ i, L i v * a z (e i) := by
    have heval (l : StrongDual ℝ Model) :
        contractionKernelCovectorOperator j.toLinearMap l v =
          contractionKernelCovectorEval (j v) l := rfl
    have coords := congrArg (fun l : StrongDual ℝ Model ↦
      ξ (contractionKernelCovectorOperator j.toLinearMap l v)) (primaryDerivative_coordinates (a z))
    simpa only [L,e,mixedStressCovector_apply,map_sum,map_smul,ContinuousLinearMap.coe_sum',
      ContinuousLinearMap.coe_smul',Finset.sum_apply,Pi.smul_apply,heval,smul_eq_mul,mul_comm] using coords
  have eq : (fun z ↦ χ (x z) * mixedStressCovector j ξ (a z) (P (x z) q.val-q.val)) =
      fun z ↦ ∑ i, term i z := by
    funext z
    rw [expand,Finset.mul_sum]
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
  have projections : ContDiffOn ℝ ∞ P Ω := contDiffOn_metricKernelProjection
    (fun _ ↦ met) B contDiffOn_const geo.rowSmooth (fun _ _ ↦ positive) geo.onto
  have regular (i : Fin n) : ContDiffAt ℝ (k : ℕ) (term i) y := by
    by_cases hit : x y ∈ Ω
    · have proj := (projections.contDiffAt (op.mem_nhds hit)).comp y sx.contDiffAt
      have test := (proj.clm_apply (contDiffAt_const (c := q.val))).sub (contDiffAt_const (c := q.val))
      have slot := (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.contDiffAt.comp y a.smooth'.contDiffAt
      have sc := (contDiffOn_univ.mp cut.smooth).contDiffAt.comp y sx.contDiffAt
      exact (sc.mul (((L i).contDiff.contDiffAt.comp y test).mul slot)).of_le (by simp)
    · have off : x y ∉ tsupport χ := fun h ↦ hit (inside (support h))
      have zero := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto sx.continuous.continuousAt
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact zero.mono fun z hz ↦ by simp [term,show χ (x z) = 0 from hz]
  rw [eq,iteratedFDeriv_fun_sum_apply (fun i _ ↦ regular i)]
  calc
    _ ≤ ‖y‖^p * ∑ i, ‖iteratedFDeriv ℝ k (term i) y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
    _ ≤ _ := by rw [Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_le_sum (fun i _ ↦ bound i)

/-- A selected ordinary doubled word supplies its own two kernel profiles,
its two complementary profiles, and two actual global displacements.
The outer cutoff is chosen from the true folded support and equals one
on a neighborhood of it. The forcing and the projected Hermite equation
are read from the same two lower-weight Fourier rows. -/
theorem MaterialHaarRoom.exists_placed_quartic_double_return
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    {floor cap : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (l : κ) (grade : Fin 3) (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2 : ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (χ : Model → ℝ) (U V : M → Target),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      (∀ y (q : (N₁.row c).ker), let z := c + d • y
        let v := metricKernelProjection (N₁.metric z) (N₁.row z) q.val
        P.ordinaryKernelAction j c t 2 A B y q +
          Complex.I*2*((sym (a y) q : ℂ) + Complex.I*(sym (b y) q : ℂ)) =
            ((rows.1 z v : ℂ) + Complex.I*(rows.2 z v : ℂ))/2) ∧
      ∀ z ∈ Ω, ∀ u w : Model,
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let k := metricKernelProjection (N₁.metric z) (N₁.row z) v
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I := IM) σ₁ F₁ f) z
        ((strain U : ℝ) : ℂ) + Complex.I*((strain V : ℝ) : ℂ) =
          carrier z * (((rows.1 z v - rows.1 z k : ℝ) : ℂ) +
            Complex.I*((rows.2 z v - rows.2 z k : ℝ) : ℂ)) +
          2 * ((homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).1) z k : ℂ) +
            Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).2) z k : ℂ)) := by
  classical
  intro Ω field addr ξ β sym label rows carrier G str rank metric geo
  have op : IsOpen Ω := P.openWindow.inter chart.open_target
  obtain ⟨A,B,a,b,solve⟩ := P.pure_quartic_complete_rows j c hc t pos sel lower upper paid he
    ka kb kc ia ib ic sa sb sc source ss cs sub l 2 (by decide) grade d hd rank
  obtain ⟨χ,Eχ,regularχ,compactχ,insideχ,_,openχ,includeχ,oneχ⟩ :=
    CriticalEmbedding.Convergence.Smoothing.exists_buffer_cutoff cs op sub
  have hnear (z : Model) (hz : z ∈ tsupport source) : χ =ᶠ[𝓝 z] fun _ ↦ 1 :=
    oneχ.eventuallyEq_of_mem (openχ.mem_nhds (includeχ hz))
  have outside : ∀ z ∈ Ω, z ∉ tsupport χ → rows.1 z = 0 ∧ rows.2 z = 0 := by
    intro z _ off
    have inactive : z ∉ tsupport source := fun hit ↦ off (subset_tsupport χ
      (show χ z ≠ 0 by rw [(hnear z hit).eq_of_nhds]; exact one_ne_zero))
    simp [rows,quarticFoldedSourceRows,image_eq_zero_of_notMem_tsupport inactive]
  let H := fun w z ↦ quarticIntegerBinary ka kb kc chart z w grade
  let re := fun z ↦ integerFeedbackStressRead N₁.stress ((H label z).1+(H (-label) z).1)
  let im := fun z ↦ integerFeedbackStressRead N₁.stress ((H (-label) z).2-(H label z).2)
  have binary := fun w ↦ pure_quartic_binary_regular ka kb kc chart he op inter_subset_right
    ia ib ic sa sb sc w grade
  have sr : ContDiffOn ℝ ∞ re Ω := (integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary label).fst.add (binary (-label)).fst)
  have si : ContDiffOn ℝ ∞ im Ω := by
    have hsub : im = fun z ↦ integerFeedbackStressRead N₁.stress (H (-label) z).2 -
        integerFeedbackStressRead N₁.stress (H label z).2 :=
      funext fun z ↦ map_sub (integerFeedbackStressRead N₁.stress) _ _
    rw [hsub]
    exact ((integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn (binary (-label)).snd).sub
      ((integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn (binary label).snd)
  let path := (chart : M → Model) ∘ (chart.symm : Model → M)
  have same (z : Model) (hz : z ∈ Ω) : rows.1 z = source z • re z ∧ rows.2 z = source z • im z := by
    have eq : path =ᶠ[𝓝 z] id := Filter.eventually_of_mem (chart.open_target.mem_nhds hz.2) fun y hy ↦ chart.right_inv hy
    have df : fderiv ℝ path z = ContinuousLinearMap.id ℝ Model := eq.fderiv_eq.trans fderiv_id
    change source z • integerFeedbackStressRead _ (((H label (path z)).1 + (H (-label) (path z)).1).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _ ∧
      source z • integerFeedbackStressRead _ (((H (-label) (path z)).2 - (H label (path z)).2).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _
    rw [df,eq.eq_of_nhds]; exact ⟨rfl,rfl⟩
  have smoothR : ContDiffOn ℝ ∞ rows.1 Ω := (ss.contDiffOn.smul sr).congr (fun z hz ↦ (same z hz).1)
  have smoothI : ContDiffOn ℝ ∞ rows.2 Ω := (ss.contDiffOn.smul si).congr (fun z hz ↦ (same z hz).2)
  have angle : carrier = fun z ↦ Complex.exp (Complex.I*((2 * φ l z / wave l : ℝ) : ℂ)) := by
    funext z
    have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp label φ wave) z
    simpa [carrier,materialIntegerPhase,label,Finsupp.prod] using value
  have frequency : ContDiffOn ℝ ∞ carrier Ω := by
    rw [angle]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul regφ).div_const _))).cexp
  have positive := N₁.positive c (P.inDomain hc)
  obtain ⟨U,V,su,sv,ku,kv,read⟩ := ordinaryReturnCovectors_placed F₁ sF chart he
    N₁.stress (N₁.metric c) positive nonzero c d β carrier A B a b χ rows.1 rows.2 N₁.frame str
    op inter_subset_right compactχ insideχ Subset.rfl outside frequency regularχ.contDiffOn smoothR smoothI geo
  refine ⟨A,B,a,b,χ,U,V,regularχ,compactχ,insideχ,hnear,su,sv,ku,kv,?_,?_⟩
  · simpa only [sym,rows,label,ξ,field,addr,Int.cast_ofNat,ContinuousLinearMap.coe_coe] using solve
  · intro z hz u w v k cov strain
    have row := normalChart_physical_shape N₁ z (P.inDomain hz.1)
      (geo.smooth.contDiffAt (op.mem_nhds hz))
    simpa only [k,metric z hz,row] using read z hz u w

end PhysicalPureSymbolExpansion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
