import CriticalEmbedding.Coefficients.NativeHighSchurStrata

/-! # Direction ranks on the actual moving Grassmann chart

At an individual point the full held evaluation can have a proper image.
Project onto that fixed image before taking the Schur residual. The
projection costs no extra parameter. Variations of the original graph
slope produce all normal variations of its evaluated matrix.
-/

noncomputable section
set_option quotPrecheck false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Graph

variable {K H Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Evaluation of the original frame graph, before a change of its basis. -/
def materialGraphEvaluation (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) : K →L[ℝ] Y :=
  F.comp ((ContinuousLinearMap.id ℝ K).prod g)

def materialGraphVertical (F : (K × H) →L[ℝ] Y) : (K →L[ℝ] H) →L[ℝ] (K →L[ℝ] Y) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V => F.comp ((0 : K →L[ℝ] K).prod V)
      map_add' := fun V W => by
        ext x
        change F (0,V x+W x)=F (0,V x)+F (0,W x)
        rw [←map_add]
        simp
      map_smul' := fun c V => by
        ext x
        change F (0,c • V x)=c • F (0,V x)
        rw [←map_smul]
        simp }

private theorem materialGraphEvaluation_affine (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) :
    materialGraphEvaluation F g=materialGraphEvaluation F 0+materialGraphVertical F g := by
  ext x
  change F (x,g x)=F (x,0)+F (0,g x)
  rw [←map_add]
  simp

/-- For any target matrix, a lift through the full held evaluation
splits into a vertical graph variation and a change of the source frame.
The latter contributes zero to the actual Schur normal. -/
theorem graph_evaluation_normal_surjective (F : (K × H) →L[ℝ] Y) (sur : Surjective F) (g : K →L[ℝ] H) :
    Surjective ((rankQNormalBlock (materialGraphEvaluation F g)).comp (materialGraphVertical F)) := by
  apply (originalRegisteredPresentation_onto (materialGraphVertical F) (materialGraphEvaluation F g)).mp
  obtain ⟨s,rs⟩ := F.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  intro «D»
  let R := ((ContinuousLinearMap.fst ℝ K H).comp s.toContinuousLinearMap).comp «D»
  let V := ((ContinuousLinearMap.snd ℝ K H).comp s.toContinuousLinearMap).comp «D»-g.comp R
  refine ⟨(V,0,R),?_⟩
  rw [originalRegisteredPresentation_apply]
  ext x
  have split : (0,V x)+(R x,g (R x))=s («D» x) := by
    apply Prod.ext
    · change 0+(s («D» x)).1=(s («D» x)).1
      simp
    · change ((s («D» x)).2-g (R x))+g (R x)=(s («D» x)).2
      abel
  change F (0,V x)+(0+F (R x,g (R x)))=«D» x
  rw [zero_add,←map_add,split]
  exact LinearMap.congr_fun rs («D» x)

end Graph

section Moving

variable {p : ℕ} {K H Y Z : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "Par" => RealChartSpace p
local notation "Src" => Par × Z

variable (U : Set (RealChartSpace p × Z)) (F : Z → (K × H) →L[ℝ] Y)
    (g : (RealChartSpace p × Z) → K →L[ℝ] H)
local notation "Mrd" z:arg => materialGraphEvaluation (F (Prod.snd z)) (g z)

private theorem anchored_graph_rank_null (oU : IsOpen U)
    (sf : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1)) (r : ℕ) :
    volume (Prod.fst '' {z∈U | finrank ℝ (Mrd z).range=r ∧
      finrank ℝ Z<(finrank ℝ (F z.2).range-r)*(finrank ℝ K-r)})=0 := by
  let bad := {z∈U | finrank ℝ (Mrd z).range=r ∧
    finrank ℝ Z<(finrank ℝ (F z.2).range-r)*(finrank ℝ K-r)}
  apply avoidance_image_null_of_locally_null volume bad Prod.fst
  rintro z ⟨hz,hr,fee⟩
  let T := (F z.2).range
  let π := T.orthogonalProjectionOnto
  let C (t : Src) := materialGraphEvaluation (π.comp (F t.2)) (g t)
  let B := C z
  have project (t : Src) : C t=π.comp (Mrd t) := rfl
  have full : Surjective (π.comp (F z.2)) := by
    intro y
    obtain ⟨x,eq⟩ := y.property
    exact ⟨x,by change π (F z.2 x)=y; rw [eq]; exact T.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have recover (k : K) : ((B k : T) : Y)=(Mrd z) k := by
    let t : T := ⟨(Mrd z) k,⟨(k,g z k),rfl⟩⟩
    change ((π (t:Y):T):Y)=(t:Y)
    exact congrArg Subtype.val (T.orthogonalProjectionOnto_mem_subspace_eq_self t)
  have kerB : B.ker=(Mrd z).ker := by
    ext x
    change B x=0 ↔ (Mrd z) x=0
    rw [←recover]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have kdim := (Mrd z).toLinearMap.finrank_range_add_finrank_ker
  have bdim := B.toLinearMap.finrank_range_add_finrank_ker
  have kd : finrank ℝ B.ker=finrank ℝ K-r := by rw [kerB]; omega
  have br : finrank ℝ B.range=r := by rw [kerB] at bdim; omega
  let i₁ := ContinuousLinearMap.inl ℝ K H
  let i₂ := ContinuousLinearMap.inr ℝ K H
  have graph (t : Src) : (ContinuousLinearMap.id ℝ K).prod (g t)=i₁+i₂.comp (g t) := by
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have diff : ContDiffOn ℝ ∞ C U := by
    change ContDiffOn ℝ ∞ (fun t => (π.comp (F t.2)).comp ((ContinuousLinearMap.id ℝ K).prod (g t))) U
    simp_rw [graph]
    exact (contDiffOn_const.clm_comp sf).clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp sg))
  let O := {t | (rankQBlockA B (C t)).IsInvertible}
  let N := U∩O
  have op : IsOpen N := ((rankQBlockA_contDiff B).comp_contDiffOn diff).continuousOn.isOpen_inter_preimage
    oU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have on : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hn : z∈N := ⟨hz,on⟩
  let normal (t : Src) := rankQSchur B (C t)
  have sm : ContDiffOn ℝ ∞ normal N := by
    intro t ht
    exact ((analyticAt_rankQSchur B (C t) ht.2).contDiffAt (n := ∞)).comp_contDiffWithinAt t
      ((diff.mono inter_subset_left) t ht)
  have nzero : normal z=0 := schur_zero_of_same_kernel_finrank B B on rfl
  let L : Par →L[ℝ] Src := (ContinuousLinearMap.id ℝ Par).prod 0
  let inc (u : Par) : Src := (u,z.2)
  have di : HasFDerivAt inc L z.1 := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have dg := ((sg.contDiffAt (oU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.1 di
  let sl := fun u : Par => g (u,z.2)
  have slD : HasFDerivAt sl (fderiv ℝ sl z.1) z.1 := dg.differentiableAt.hasFDerivAt
  let V := materialGraphVertical (π.comp (F z.2))
  have dc : HasFDerivAt (fun u : Par => C (u,z.2)) (V.comp (fderiv ℝ sl z.1)) z.1 := by
    change HasFDerivAt (fun u => materialGraphEvaluation (π.comp (F z.2)) (sl u)) _ _
    have affine :
        (fun u : Par => materialGraphEvaluation (π.comp (F z.2)) (sl u)) =
        (fun u : Par => materialGraphEvaluation (π.comp (F z.2)) 0 + V (sl u)) :=
      funext fun u => materialGraphEvaluation_affine (π.comp (F z.2)) (sl u)
    rw [affine]
    simpa only [zero_add] using
      (hasFDerivAt_const (materialGraphEvaluation (π.comp (F z.2)) 0) z.1).add (V.hasFDerivAt.comp z.1 slD)
  have dN := ((sm.contDiffAt (op.mem_nhds hn)).differentiableAt (by simp)).hasFDerivAt
  have identity : (fderiv ℝ normal z).comp L=(rankQNormalBlock B).comp (V.comp (fderiv ℝ sl z.1)) :=
    (dN.comp z.1 di).unique ((rankQSchur_hasFDerivAt_self B).comp z.1 dc)
  have sur : Surjective (fderiv ℝ normal z) := by
    have s₀ := (graph_evaluation_normal_surjective (π.comp (F z.2)) full (g z)).comp (epi z hz)
    intro w
    obtain ⟨u,hu⟩ := s₀ w
    exact ⟨L u,(DFunLike.congr_fun identity u).trans hu⟩
  have cod : finrank ℝ B.rangeᗮ=finrank ℝ T-r := by
    have h := B.range.finrank_add_finrank_orthogonal
    omega
  let homEq : (B.ker →ₗ[ℝ] B.rangeᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.rangeᗮ) := LinearMap.toContinuousLinearMap
  have nd : finrank ℝ (B.ker →L[ℝ] B.rangeᗮ)=(finrank ℝ K-r)*(finrank ℝ T-r) := by
    rw [←homEq.finrank_eq,Module.finrank_linearMap,kd,cod]
  have price : finrank ℝ Src<p+finrank ℝ (fderiv ℝ normal z).range := by
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,nd,Module.finrank_prod]
    have hp : finrank ℝ Par=p := by simp [RealChartSpace]
    rw [hp,Nat.mul_comm]
    exact Nat.add_lt_add_left fee _
  obtain ⟨V₀,hV,hzV,_,null⟩ := avoidance_euclidean_local_projection_null op sm contDiff_fst.contDiffOn hn nzero price
  refine ⟨V₀∩N,hV.inter op,⟨hzV,hn⟩,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨ht,hN⟩,rfl⟩
  have dimt := (Mrd t).toLinearMap.finrank_range_add_finrank_ker
  have incl : (Mrd t).ker≤(C t).ker := by
    intro x hx
    change π ((Mrd t) x)=0
    rw [show (Mrd t) x=0 from hx,map_zero]
  have small := Submodule.finrank_mono incl
  have piv : (rankQBlockA B (C t)).IsInvertible := hN.2.2
  have upper := (rankQSchurKernelEquiv B (C t) piv).finrank_eq
  have bound := (rankQSchur B (C t)).ker.finrank_le
  have rank_t : finrank ℝ (Mrd t).range=r := ht.2.1
  have nullity : finrank ℝ (C t).ker=finrank ℝ B.ker := by omega
  exact ⟨t,⟨hN.1,schur_zero_of_same_kernel_finrank B (C t) piv nullity⟩,rfl⟩

/-- The raw value is common to every marked evaluation, even when its
full held image and the kernel of its graph change rank. -/
theorem ae_material_graph_direction_bill (oU : IsOpen U)
    (sf : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1)) :
    ∀ᵐ q : Par,∀ s,(q,s)∈U →
      let r := finrank ℝ (materialGraphEvaluation (F s) (g (q,s))).range
      (finrank ℝ (F s).range-r)*(finrank ℝ K-r)≤finrank ℝ Z := by
  have each (r : ℕ) := measure_eq_zero_iff_ae_notMem.mp (anchored_graph_rank_null U F g oU sf sg epi r)
  filter_upwards [ae_all_iff.mpr each] with q all
  intro s hs r
  by_contra! fail
  exact all r ⟨(q,s),⟨hs,rfl,fail⟩,rfl⟩

end Moving

private theorem three_directions_after_charge {n : ℕ} (hn : 1000000000000≤n) :
    13603*(Nat.sqrt n+1)+3≤n := by
  have floor : 1000000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have linear : 1000000*Nat.sqrt n≤n := by
    apply (Nat.mul_le_mul_right (Nat.sqrt n) floor).trans
    simpa only [pow_two] using Nat.sqrt_le' n
  omega

private theorem direction_rank_nonzero {n d k r c : ℕ}
    (tail : 1000000000000 ≤ n) (total : d+k=2*n-1)
    (single : k≤n-1+13603*(Nat.sqrt n+1)) (dims : r+c=n) (high : c=n)
    (price : (d-r)*(n-r)≤n+1+n/20+n) : False := by
  have budget := three_directions_after_charge tail
  have three : 3≤d := by omega
  have zero : r=0 := by omega
  rw [zero,Nat.sub_zero,Nat.sub_zero] at price
  have impossible := (Nat.mul_le_mul_right n three).trans price
  omega

private theorem direction_corank_bound {n r c S : ℕ}
    (tail : 1000000000000≤n) (dims : r+c=n) (bill : (n-r)*(n-r)≤n+1+n/20+n)
    (hS : n≤S*S) : c<2*S := by
  by_contra! high
  have size : 2*S≤n-r := by omega
  have cost := (Nat.mul_le_mul size size).trans bill
  have count : (2*S)*(2*S)=4*(S*S) := by ring
  rw [count] at cost
  omega

private theorem read_rank_represented {A B V T : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup T] [Module ℝ T]
    (F : A →ₗ[ℝ] T) (L : B →ₗ[ℝ] V) (i : A →ₗ[ℝ] B) (onto : Surjective i)
    (c : V ≃ₗ[ℝ] T) (same : ∀ x,F x=c (L (i x))) :
    finrank ℝ F.range=finrank ℝ L.range := by
  have e : F=c.toLinearMap.comp (L.comp i) := LinearMap.ext same
  rw [e,LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr onto)]
  exact (L.range.equivMapOfInjective c.toLinearMap c.injective).finrank_eq.symm

private theorem readRankOnKernel {A B V T : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup T] [Module ℝ T]
    {S : Submodule ℝ B} (F : A →ₗ[ℝ] T) (L : S →ₗ[ℝ] V)
    (i : A →ₗ[ℝ] B) (image : i.range = S) (c : V ≃ₗ[ℝ] T)
    (same : ∀ x, ∀ hx : i x ∈ S, F x = c (L ⟨i x,hx⟩)) :
    finrank ℝ F.range = finrank ℝ L.range := by
  have inside (x : A) : i x ∈ S := image ▸ (show i x ∈ i.range from ⟨x,rfl⟩)
  let e := i.codRestrict S inside
  have onto : Surjective e := by
    rintro ⟨y,hy⟩
    have member : y ∈ i.range := image.symm ▸ hy
    obtain ⟨x,hx⟩ := member
    exact ⟨x,Subtype.ext hx⟩
  exact read_rank_represented F L e onto c (fun x => same x (inside x))

private theorem directionBillTransfer {d r k m d' r' n m' : ℕ}
    (all : d = d') (graph : r = r') (ker : k = n) (host : m = m')
    (bill : (d-r)*(k-r) ≤ m) : (d'-r')*(n-r') ≤ m' := by
  rwa [all,graph,ker,host] at bill

private theorem directionFirstDerivative {A B C E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : A × B → C × E) (q : A) (z : B) (sm : ContDiffAt ℝ ∞ F (q,z))
    (onto : Surjective (fderiv ℝ (fun u => F (u,z)) q)) :
    Surjective (fderiv ℝ (fun u => (F (u,z)).1) q) := by
  let read := fun u : A => F (u,z)
  have hd : DifferentiableAt ℝ read q := (sm.differentiableAt (by simp)).comp q
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q z).differentiableAt
  let fst := ContinuousLinearMap.fst ℝ C E
  change Surjective (fderiv ℝ (fst ∘ read) q)
  rw [(fst.hasFDerivAt.comp q hd.hasFDerivAt).fderiv]
  exact (show Surjective fst from fun x => ⟨(x,0),rfl⟩).comp onto

section DirectionEstimate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance directionFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem excludeLargeDirectionCorank (C₀ : W →ₗ[ℝ] E) {n : ℕ}
    (tail : 1000000000000 ≤ n) (dimCov : finrank ℝ X = n) (dimW : finrank ℝ W = 2*n-1)
    (square : finrank ℝ C₀.ker = n)
    (single : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ n-1+13603*(Nat.sqrt n+1))
    (price : ∀ u : X,
      let r := finrank ℝ ((kernelForm W C₀).flip u).range
      (finrank ℝ (W.subtype.flip u).range-r)*(n-r) ≤ n+1+n/20+n) :
    Injective (originalDirectionOperator W C₀) ∧ ∀ u : X, Surjective (W.subtype.flip u) →
      ∀ S : ℕ, n ≤ S*S → finrank ℝ (rightAt W C₀ u) < 2*S := by
  have dims (u : X) :
      finrank ℝ ((kernelForm W C₀).flip u).range+finrank ℝ (rightAt W C₀ u)=n := by
    have hh := ((kernelForm W C₀).flip u).finrank_range_add_finrank_ker
    change _+finrank ℝ (leftAt W C₀ u)=_ at hh
    rw [leftAt_finrank_eq_rightAt_of_square W C₀ (square.trans dimCov.symm)] at hh
    exact hh.trans square
  constructor
  · apply (LinearMap.ker_eq_bot (f := (originalDirectionOperator W C₀).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    by_contra ne
    have eq : rightAt W C₀ u=⊤ := by
      rw [←originalDirectionOperator_ker,show originalDirectionOperator W C₀ u=0 from hu]
      simp
    have dimr : finrank ℝ (rightAt W C₀ u)=n := by rw [eq,finrank_top,dimCov]
    exact direction_rank_nonzero tail
      ((W.subtype.flip u).finrank_range_add_finrank_ker.trans dimW)
      (single u ne) (dims u) dimr (price u)
  · intro u onto S hS
    have full : finrank ℝ (W.subtype.flip u).range=n := by
      rw [LinearMap.range_eq_top.mpr onto,finrank_top,Subspace.dual_finrank_eq,dimCov]
    let r := finrank ℝ ((kernelForm W C₀).flip u).range
    have bill : (n-r)*(n-r)≤n+1+n/20+n := by simpa only [full] using price u
    exact direction_corank_bound tail (dims u) bill hS

end DirectionEstimate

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


local notation "DOut" => CubicKernelCoordinates (Cov →L[ℝ] ℝ)
local notation "Host" => ChartSpace × Cov
local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

private def directionOutput : (Cov →L[ℝ] ℝ) ≃L[ℝ] DOut :=
  (cubicKernelCoordinatesEquiv (Cov →L[ℝ] ℝ)).toContinuousLinearEquiv

/-- The full held evaluation on an ordinary moving coordinate chart. -/
def MaterialKernelPatch.directionFull (y : Host) :
    (ModelKer P × (ModelKer P)ᗮ) →L[ℝ] DOut :=
  (directionOutput (n := n)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ (Cov →L[ℝ] ℝ) y.2).comp ((P.cubicOperator b (y.1,0)).comp (Split P).toContinuousLinearMap))

private theorem MaterialKernelPatch.direction_ranks (q : Parameter) (s : Point P)
    (hq : (q,s.1)∈P.rawSource) (u : Cov) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let F₀ := P.directionFull b (s.1,u)
    let g₀ := (P.rawRead (q,s.1)).1
    finrank ℝ F₀.range=finrank ℝ (W.subtype.flip u).range ∧
      finrank ℝ (materialGraphEvaluation F₀ g₀).range=finrank ℝ ((kernelForm W C₀).flip u).range := by
  intro W hs C₀ F₀ g₀
  let split := Split P
  let i := (P.formEquiv b s hs).toLinearMap.comp split.toLinearMap
  let c := (LinearMap.toContinuousLinearMap : (Module.Dual ℝ Cov) ≃ₗ[ℝ] (Cov →L[ℝ] ℝ)).trans
    (directionOutput (n := n)).toLinearEquiv
  have full (x) : F₀ x=c ((W.subtype.flip u) (i x)) := rfl
  refine ⟨read_rank_represented F₀.toLinearMap (W.subtype.flip u) i
    ((P.formEquiv b s hs).surjective.comp split.surjective) c full,?_⟩
  let inc := (ContinuousLinearMap.id ℝ (ModelKer P)).prod g₀
  let read := i.comp inc.toLinearMap
  have eq : read.range=C₀.ker := by
    change ((P.formEquiv b s hs).toLinearMap.comp
      (supportedKernelParametrization (BaseOp P) P.center_onto (P.compression (materialRawDecode (n := n) q,s.1))).toLinearMap).range=C₀.ker
    rw [LinearMap.range_comp,P.cubicCompression_ker]
    exact P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2
  exact readRankOnKernel (S := C₀.ker) (materialGraphEvaluation F₀ g₀).toLinearMap
    ((kernelForm W C₀).flip u) read eq c (fun _ _ => rfl)

/-- At almost every original raw perturbation, all directions at all
points of this material chart satisfy the simultaneous rank price. The
velocity entries introduce no marked dimensions. -/
theorem MaterialKernelPatch.ae_original_direction_bill
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (s : Point P) (hq : (q,s.1)∈P.rawSource) (u : Cov),
      let W := Forms b P s
      let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
      let C₀ := P.cubicCompression b q s hs imm
      let r := finrank ℝ ((kernelForm W C₀).flip u).range
      (finrank ℝ (W.subtype.flip u).range-r)*(n-r)≤n+1+n/20+n := by
  let proj (z : Parameter × Host) := (z.1,z.2.1)
  let U := proj ⁻¹' P.rawSource
  let slope (z : Parameter × Host) := (P.rawRead (proj z)).1
  have projSm : ContDiff ℝ ∞ proj := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have op := P.raw_submersion.1
  have sRead := P.raw_submersion.2.1
  have epi := P.raw_submersion.2.2
  have slopeSm : ContDiffOn ℝ ∞ slope U := (sRead.comp projSm.contDiffOn (fun _ h => h)).fst
  have vertical (z : Parameter × Host) (hz : z∈U) :
      Surjective (fderiv ℝ (fun q => slope (q,z.2)) z.1) := by
    exact directionFirstDerivative P.rawRead z.1 z.2.1
      (sRead.contDiffAt (op.mem_nhds hz)) (epi (proj z) hz)
  let toPoint (z : Parameter × Host) : Point P := (z.2.1,0)
  have into : MapsTo toPoint U (P.support ×ˢ univ) := fun z hz =>
    ⟨P.within_support (materialRawDecode (n := n) z.1,z.2.1) hz,mem_univ _⟩
  have smPoint : ContDiff ℝ ∞ toPoint := (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  have frame := (P.cubic_inputs b hf hflag hsite).2.1.comp smPoint.contDiffOn into
  have fullSm : ContDiffOn ℝ ∞ (fun z : Parameter × Host => P.directionFull b z.2) U := by
    let ev := (ContinuousLinearMap.apply ℝ (Cov →L[ℝ] ℝ) : Cov →L[ℝ] (Cov →L[ℝ] (Cov →L[ℝ] ℝ)) →L[ℝ] (Cov →L[ℝ] ℝ))
    have evalSm := ev.contDiff.comp (contDiff_snd.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Parameter × Host → Host)))
    exact contDiffOn_const.clm_comp (evalSm.contDiffOn.clm_comp (frame.clm_comp contDiffOn_const))
  have good := ae_material_graph_direction_bill U (P.directionFull b) slope (op.preimage projSm.continuous)
    fullSm slopeSm vertical
  filter_upwards [good] with q hq
  intro s hs u W supp C₀ r
  have counts := hq (s.1,u) hs
  have ranks := P.direction_ranks b q s hs u imm
  have dims := P.cubic_dimensions b g geom s supp (imm _)
  have hd : finrank ℝ Host=n+1+n/20+n := by
    rw [Module.finrank_prod,dims.2.2.2.2.2,dims.1]
  exact directionBillTransfer ranks.1 ranks.2 dims.2.2.2.1 hd counts

/-- The direction pencil is injective on the original real vector space.
Where the full held evaluation is onto its right corank is strictly
below twice the real square-root ceiling. These conclusions hold on
the same raw event and allow arbitrary material points and directions. -/
theorem MaterialKernelPatch.ae_original_large_corank_excluded
    (tail : 1000000000000≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {κ : ℝ} (geom : Runtime κ) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (s : Point P) (hq : (q,s.1)∈P.rawSource),
      Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)) →
      let W := Forms b P s
      let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
      let C₀ := P.cubicCompression b q s hs imm
      Injective (originalDirectionOperator W C₀) ∧ ∀ u : Cov,Surjective (W.subtype.flip u) →
        ∀ S : ℕ,n≤S*S → finrank ℝ (rightAt W C₀ u)<2*S := by
  filter_upwards [P.ae_original_direction_bill b g imm geom hf hflag hsite] with q paid
  intro s hq epi W hs C₀
  have dims := P.original_direction_geometry b g
    ((by decide : 2≤1000000000000).trans tail) imm geom q s hq epi
  exact excludeLargeDirectionCorank W C₀ tail dims.1 dims.2.1 dims.2.2.1 dims.2.2.2.2.1 (paid s hq)

end Patch

#print axioms materialGraphEvaluation
#print axioms materialGraphVertical
#print axioms graph_evaluation_normal_surjective
#print axioms ae_material_graph_direction_bill
#print axioms MaterialKernelPatch.directionFull
#print axioms MaterialKernelPatch.ae_original_direction_bill
#print axioms MaterialKernelPatch.ae_original_large_corank_excluded

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
