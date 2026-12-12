import CriticalEmbedding.Coefficients.NativeHighSchurStrata
import CriticalEmbedding.SignedPencils.P03.RawSchurGraphElection
import CriticalEmbedding.SignedPencils.P03.DirectionReadingStrata

/-! Joint preflight of the full graph lifts, radial fibers and ordered Schur estimates. -/


/-! # Direction ranks on the actual moving Grassmann chart

At an individual point the full held evaluation can have a proper image.
Project onto that fixed image before taking the Schur residual. The
projection costs no extra parameter. Variations of the original graph
slope produce all normal variations of its evaluated matrix.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch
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
        have pair : ((0 : K), c • V x) = c • ((0 : K), V x) := by
          apply Prod.ext
          · change (0 : K) = c • (0 : K)
            exact (smul_zero c).symm
          · rfl
        exact (congrArg F pair).trans (map_smul F c ((0 : K), V x)) }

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
  let B := materialGraphEvaluation F g
  change Surjective ((rankQNormalBlock B).comp (materialGraphVertical F))
  obtain ⟨p,left⟩ := B.ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr B.ker.subtype_injective)
  obtain ⟨s,rs⟩ := F.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  intro T
  let «D» : K →L[ℝ] Y := B.rangeᗮ.subtypeL.comp (T.comp p.toContinuousLinearMap)
  let R := ((ContinuousLinearMap.fst ℝ K H).comp s.toContinuousLinearMap).comp «D»
  let V := ((ContinuousLinearMap.snd ℝ K H).comp s.toContinuousLinearMap).comp «D»-g.comp R
  have decomp (x : K) : materialGraphVertical F V x + B (R x) = «D» x := by
    have split : (0,V x)+(R x,g (R x))=s («D» x) := by
      apply Prod.ext
      · change 0+(s («D» x)).1=(s («D» x)).1
        exact zero_add _
      · change ((s («D» x)).2-g (R x))+g (R x)=(s («D» x)).2
        exact sub_add_cancel _ _
    change F (0,V x)+F (R x,g (R x))=«D» x
    rw [← map_add, split]
    exact LinearMap.congr_fun rs («D» x)
  have normal (y : Y) : B.rangeᗮ.orthogonalProjectionOnto y = 0 ↔ y ∈ B.range := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    simp
  refine ⟨V,?_⟩
  apply ContinuousLinearMap.ext
  intro k
  have forgotten : B.rangeᗮ.orthogonalProjectionOnto (B (R k.val)) = 0 :=
    (normal _).mpr ⟨R k.val,rfl⟩
  have projected := congrArg B.rangeᗮ.orthogonalProjectionOnto (decomp k.val)
  rw [map_add, forgotten, add_zero] at projected
  change B.rangeᗮ.orthogonalProjectionOnto (materialGraphVertical F V k.val) = T k
  refine projected.trans ?_
  have eq : p k.val = k := LinearMap.congr_fun left k
  change B.rangeᗮ.orthogonalProjectionOnto ((T (p k.val) : B.rangeᗮ) : Y) = T k
  rw [eq, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

end Graph

private theorem directionChainRule {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Y) (g : Y → Z) (x : X) (df : X →L[ℝ] Y) (dg : Y →L[ℝ] Z)
    (hg : HasFDerivAt g dg (f x)) (hf : HasFDerivAt f df x) :
    HasFDerivAt (fun t => g (f t)) (dg.comp df) x :=
  hg.comp x hf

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
  -- The full image is frozen at z. Nearby graphs can have larger images.
  let T := (F z.2).range
  let π := T.orthogonalProjectionOnto
  let C (t : Src) := materialGraphEvaluation (π.comp (F t.2)) (g t)
  let B := C z
  have full : Surjective (π.comp (F z.2)) := by
    intro y
    obtain ⟨x,eq⟩ := y.property
    have hx : F z.2 x = (y : Y) := eq
    exact ⟨x,(congrArg π hx).trans (T.orthogonalProjectionOnto_mem_subspace_eq_self y)⟩
  have recover (k : K) : ((B k : T) : Y)=(Mrd z) k := by
    let t : T := ⟨(Mrd z) k,⟨(k,g z k),rfl⟩⟩
    change ((π (t:Y):T):Y)=(t:Y)
    exact congrArg Subtype.val (T.orthogonalProjectionOnto_mem_subspace_eq_self t)
  have kerB : B.ker=(Mrd z).ker := by
    ext x
    change B x=0 ↔ (Mrd z) x=0
    rw [←recover]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have kdim : finrank ℝ (Mrd z).range + finrank ℝ (Mrd z).ker = finrank ℝ K :=
    (Mrd z).toLinearMap.finrank_range_add_finrank_ker
  have bdim : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ K :=
    B.toLinearMap.finrank_range_add_finrank_ker
  rw [hr] at kdim
  have kd : finrank ℝ B.ker = finrank ℝ K - r := by rw [kerB]; omega
  have br : finrank ℝ B.range = r := by rw [kerB] at bdim; omega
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
  have hPivot : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hn : z∈N := ⟨hz,hPivot⟩
  let normal (t : Src) := rankQSchur B (C t)
  have sm : ContDiffOn ℝ ∞ normal N := by
    intro t ht
    have smoothC := diff.contDiffAt (oU.mem_nhds ht.1)
    have smoothSchur : ContDiffAt ℝ ∞ (rankQSchur B) (C t) :=
      (analyticAt_rankQSchur B (C t) ht.2).contDiffAt
    exact (smoothSchur.comp t smoothC).contDiffWithinAt
  have nzero : normal z=0 := schur_zero_of_same_kernel_finrank B B hPivot rfl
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
    have dVertical := V.hasFDerivAt.comp z.1 slD
    exact dVertical.const_add (materialGraphEvaluation (π.comp (F z.2)) 0)
  have dN := ((sm.contDiffAt (op.mem_nhds hn)).differentiableAt (by simp)).hasFDerivAt
  have dSlice := dN.comp z.1 di
  have dAt : HasFDerivAt (rankQSchur B) (rankQNormalBlock B) (C (z.1,z.2)) :=
    rankQSchur_hasFDerivAt_self B
  have dSchur := directionChainRule (fun u : Par => C (u,z.2)) (rankQSchur B) z.1
    (V.comp (fderiv ℝ sl z.1)) (rankQNormalBlock B) dAt dc
  change HasFDerivAt (fun u : Par => normal (u,z.2)) ((fderiv ℝ normal z).comp L) z.1 at dSlice
  change HasFDerivAt (fun u : Par => normal (u,z.2))
    ((rankQNormalBlock B).comp (V.comp (fderiv ℝ sl z.1))) z.1 at dSchur
  have identity : (fderiv ℝ normal z).comp L=(rankQNormalBlock B).comp (V.comp (fderiv ℝ sl z.1)) :=
    dSlice.unique dSchur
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
  have fstSm : ContDiffOn ℝ ∞ (Prod.fst : Src → Par) N := contDiff_fst.contDiffOn
  obtain ⟨V₀,hV,hzV,_,null⟩ := avoidance_euclidean_local_projection_null op sm fstSm hn nzero price
  refine ⟨V₀∩N,hV.inter op,⟨hzV,hn⟩,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨ht,hN⟩,rfl⟩
  have dimt : finrank ℝ (Mrd t).range + finrank ℝ (Mrd t).ker = finrank ℝ K :=
    (Mrd t).toLinearMap.finrank_range_add_finrank_ker
  have incl : (Mrd t).ker≤(C t).ker := by
    intro x hx
    change π ((Mrd t) x)=0
    rw [show (Mrd t) x=0 from hx,map_zero]
  have rank_t : finrank ℝ (Mrd t).range = r := ht.2.1
  rw [rank_t] at dimt
  have piv : (rankQBlockA B (C t)).IsInvertible := hN.2.2
  -- Projection can only enlarge the kernel. The invertible pivot gives the reverse bound.
  have nullity : finrank ℝ (C t).ker = finrank ℝ B.ker := by
    apply le_antisymm
    · rw [← (rankQSchurKernelEquiv B (C t) piv).finrank_eq]
      exact (rankQSchur B (C t)).ker.finrank_le
    · have lower := Submodule.finrank_mono incl
      omega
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
    simpa only [pow_two] using Nat.le_sqrt'.mp (le_refl (Nat.sqrt n))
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
  have rangeEq : F.range = L.range.map c.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨L (i x), ⟨i x,rfl⟩, (same x).symm⟩
    · rintro ⟨z, ⟨v,rfl⟩, rfl⟩
      obtain ⟨x,rfl⟩ := onto v
      exact ⟨x,same x⟩
  rw [rangeEq]
  exact c.finrank_map_eq _

private theorem readRankOnKernel {A B V T : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup T] [Module ℝ T]
    {S : Submodule ℝ B} (F : A →ₗ[ℝ] T) (L : S →ₗ[ℝ] V)
    (i : A →ₗ[ℝ] B) (image : i.range = S) (c : V ≃ₗ[ℝ] T)
    (same : ∀ x, ∀ hx : i x ∈ S, F x = c (L ⟨i x,hx⟩)) :
    finrank ℝ F.range = finrank ℝ L.range := by
  have inside (x : A) : i x ∈ S := by
    rw [← image]
    exact ⟨x,rfl⟩
  let e := i.codRestrict S inside
  have onto : Surjective e := by
    rintro ⟨y,hy⟩
    have member : y ∈ i.range := by rw [image]; exact hy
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
  · intro x y hxy
    apply sub_eq_zero.mp
    by_contra ne
    have hz : originalDirectionOperator W C₀ (x-y) = 0 := by
      rw [map_sub,hxy,sub_self]
    have eq : rightAt W C₀ (x-y) = ⊤ := by
      rw [← originalDirectionOperator_ker,hz]
      simp
    have dimr : finrank ℝ (rightAt W C₀ (x-y)) = n := by rw [eq,finrank_top,dimCov]
    exact direction_rank_nonzero tail
      ((W.subtype.flip (x-y)).finrank_range_add_finrank_ker.trans dimW)
      (single (x-y) ne) (dims (x-y)) dimr (price (x-y))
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

private local instance MovingDirectionCorank_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance MovingDirectionCorank_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Runtime" =>
  NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section DirectionPatch
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance directionBilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance directionBilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance directionOperatorGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance directionOperatorSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private def directionCoordinates (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃L[ℝ] CubicKernelCoordinates V :=
  (cubicKernelCoordinatesEquiv V).toContinuousLinearEquiv

private def directionDualEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] :
    Module.Dual ℝ X ≃ₗ[ℝ] CubicKernelCoordinates (X →L[ℝ] ℝ) :=
  (LinearMap.toContinuousLinearMap : Module.Dual ℝ X ≃ₗ[ℝ] (X →L[ℝ] ℝ)).trans
    (directionCoordinates (X →L[ℝ] ℝ)).toLinearEquiv

private def directionApply (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →L[ℝ] OrdinaryBilinearForm X →L[ℝ] (X →L[ℝ] ℝ) :=
  ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ)

private def directionEvaluation {A W X T : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (out : (X →L[ℝ] ℝ) →L[ℝ] T) (split : A →L[ℝ] W)
    (frame : W →L[ℝ] OrdinaryBilinearForm X) (u : X) : A →L[ℝ] T :=
  out.comp ((directionApply X u).comp (frame.comp split))

private theorem directionCompositionSmooth {Z A W V Y T : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (out : Y →L[ℝ] T) (split : A →L[ℝ] W) (U : Set Z)
    (frame : Z → W →L[ℝ] V) (read : Z → V →L[ℝ] Y)
    (sf : ContDiffOn ℝ ∞ frame U) (sr : ContDiffOn ℝ ∞ read U) :
    ContDiffOn ℝ ∞ (fun z => out.comp ((read z).comp ((frame z).comp split))) U :=
  contDiffOn_const.clm_comp (sr.clm_comp (sf.clm_comp contDiffOn_const))

private theorem directionReadSmooth {Z X : Type*} (Y : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (U : Set Z) (u : Z → X)
    (su : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.apply ℝ Y (u z)) U := by
  let ev : X →L[ℝ] ((X →L[ℝ] Y) →L[ℝ] Y) := ContinuousLinearMap.apply ℝ Y
  have post (T : Type _) [NormedAddCommGroup T] [NormedSpace ℝ T]
      (L : X →L[ℝ] T) : ContDiffOn ℝ ∞ (fun z => L (u z)) U :=
    L.contDiff.comp_contDiffOn su
  exact post ((X →L[ℝ] Y) →L[ℝ] Y) ev

private theorem directionEvaluationSmooth {Z A W X T : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (out : (X →L[ℝ] ℝ) →L[ℝ] T) (split : A →L[ℝ] W) (U : Set Z)
    (frame : Z → W →L[ℝ] OrdinaryBilinearForm X) (u : Z → X)
    (sf : ContDiffOn ℝ ∞ frame U) (su : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun z => directionEvaluation out split (frame z) (u z)) U :=
  directionCompositionSmooth (V := OrdinaryBilinearForm X) (Y := X →L[ℝ] ℝ)
    out split U frame (fun z => directionApply X (u z)) sf
    (directionReadSmooth (X →L[ℝ] ℝ) U u su)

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
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance MovingDirectionCorank_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ


local notation "DOut" => CubicKernelCoordinates (Cov →L[ℝ] ℝ)
local notation "Host" => ChartSpace × Cov
local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

private def directionOutput : (Cov →L[ℝ] ℝ) ≃L[ℝ] DOut :=
  directionCoordinates (Cov →L[ℝ] ℝ)

/-- The full held evaluation on an ordinary moving coordinate chart. -/
def MaterialKernelPatch.directionFull (y : Host) :
    (ModelKer P × (ModelKer P)ᗮ) →L[ℝ] DOut :=
  directionEvaluation (X := Cov) (W := P.domain) (T := DOut)
    (directionOutput (n := n)).toContinuousLinearMap (Split P).toContinuousLinearMap
    (P.cubicOperator b (y.1,0)) y.2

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
  let i : (ModelKer P × (ModelKer P)ᗮ) →ₗ[ℝ] W :=
    (P.formEquiv b s hs).toLinearMap.comp split.toContinuousLinearMap.toLinearMap
  let c := directionDualEquiv Cov
  have full (x) : F₀ x=c ((W.subtype.flip u) (i x)) := rfl
  refine ⟨read_rank_represented F₀.toLinearMap (W.subtype.flip u) i
    ((P.formEquiv b s hs).surjective.comp split.surjective) c full,?_⟩
  let inc := (ContinuousLinearMap.id ℝ (ModelKer P)).prod g₀
  let read : ModelKer P →ₗ[ℝ] W := i.comp inc.toLinearMap
  have eq : read.range=C₀.ker := by
    let G := supportedKernelParametrization (BaseOp P) P.center_onto
      (P.compression (materialRawDecode (n := n) q,s.1))
    refine (LinearMap.range_comp G.toLinearMap (P.formEquiv b s hs).toLinearMap).trans ?_
    exact (P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2).trans
      (P.cubicCompression_ker b q s hs imm).symm
  exact readRankOnKernel (S := C₀.ker) (materialGraphEvaluation F₀ g₀).toLinearMap
    ((kernelForm W C₀).flip u) read eq c (fun _ _ => rfl)

set_option synthInstance.maxSize 4096 in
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
  have frame : ContDiffOn ℝ ∞ (fun z : Parameter × Host => P.cubicOperator b (toPoint z)) U :=
    (P.cubic_inputs b hf hflag hsite).2.1.comp smPoint.contDiffOn into
  have fullSm : ContDiffOn ℝ ∞ (fun z : Parameter × Host => P.directionFull b z.2) U := by
    have d : ContDiff ℝ ∞ (fun z : Parameter × Host => z.2.2) := contDiff_snd.comp contDiff_snd
    exact directionEvaluationSmooth (X := Cov) (W := P.domain) (T := DOut)
      (directionOutput (n := n)).toContinuousLinearMap (Split P).toContinuousLinearMap U
      (fun z => P.cubicOperator b (toPoint z)) (fun z => z.2.2) frame d.contDiffOn
  have good := ae_material_graph_direction_bill (p := Module.finrank ℝ Raw) U
    (P.directionFull b) slope (op.preimage projSm.continuous)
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

end DirectionPatch

#print axioms materialGraphEvaluation
#print axioms materialGraphVertical
#print axioms graph_evaluation_normal_surjective
#print axioms ae_material_graph_direction_bill
#print axioms MaterialKernelPatch.directionFull
#print axioms MaterialKernelPatch.ae_original_direction_bill
#print axioms MaterialKernelPatch.ae_original_large_corank_excluded

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end


/-! # Two independent radial readings on one moving material kernel

The two projective directions vary together with their material point.
The original rotations vary only the kernel graph when differentiating the
two diagonal evaluations. At a zero, its full derivative onto two rows on
the original kernel supplies exactly twice the kernel dimension.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section TwoDirections
open Submodule

variable {K H Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- At a zero, subtract the graph component of a lift through the full
evaluation. The remaining vertical variation realizes the same reading. -/
theorem materialGraphVertical_surjective_at_zero (F : (K×H) →L[ℝ] Y) (g : K →L[ℝ] H)
    (full : Surjective F) (zero : materialGraphEvaluation F g=0) :
    Surjective (materialGraphVertical F) := by
  obtain ⟨s,rs⟩ := F.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr full)
  intro A
  let R := ((ContinuousLinearMap.fst ℝ K H).comp s.toContinuousLinearMap).comp A
  let V := ((ContinuousLinearMap.snd ℝ K H).comp s.toContinuousLinearMap).comp A - g.comp R
  refine ⟨V,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have split : (0,V x) + (R x,g (R x)) = s (A x) := by
    apply Prod.ext
    · change 0 + (s (A x)).1 = (s (A x)).1
      exact zero_add _
    · change ((s (A x)).2 - g (R x)) + g (R x) = (s (A x)).2
      exact sub_add_cancel _ _
  have vanish : F (R x,g (R x)) = 0 := DFunLike.congr_fun zero (R x)
  change F (0,V x) = A x
  calc
    F (0,V x) = F (0,V x) + F (R x,g (R x)) := by rw [vanish,add_zero]
    _ = F ((0,V x) + (R x,g (R x))) := (map_add F _ _).symm
    _ = F (s (A x)) := congrArg F split
    _ = A x := LinearMap.congr_fun rs (A x)

private theorem radialGraphSmooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : Set A) (F : A → (K × H) →L[ℝ] Y) (g : A → K →L[ℝ] H)
    (sF : ContDiffOn ℝ ∞ F U) (sg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun t => materialGraphEvaluation (F t) (g t)) U := by
  let i₁ := ContinuousLinearMap.inl ℝ K H
  let i₂ := ContinuousLinearMap.inr ℝ K H
  have graph : (fun t => (ContinuousLinearMap.id ℝ K).prod (g t)) =
      (fun t => i₁ + i₂.comp (g t)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have smooth : ContDiffOn ℝ ∞ (fun t => (ContinuousLinearMap.id ℝ K).prod (g t)) U := by
    rw [graph]
    exact contDiffOn_const.add (contDiffOn_const.clm_comp sg)
  exact sF.clm_comp smooth

/-- Restrict the differential to the raw variables. All material data
then remain fixed, so the derivative factors through the vertical map. -/
private theorem radialGraphDerivativeOnto {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : B → (K × H) →L[ℝ] Y) (g : A × B → K →L[ℝ] H) (z : A × B)
    (sg : DifferentiableAt ℝ g z)
    (smooth : DifferentiableAt ℝ (fun t => materialGraphEvaluation (F t.2) (g t)) z)
    (epi : Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1))
    (full : Surjective (F z.2)) (zero : materialGraphEvaluation (F z.2) (g z) = 0) :
    Surjective (fderiv ℝ (fun t => materialGraphEvaluation (F t.2) (g t)) z) := by
  let read (t : A × B) := materialGraphEvaluation (F t.2) (g t)
  let embed : A → A × B := fun q => (q,z.2)
  let insert : A →L[ℝ] (A × B) := (ContinuousLinearMap.id ℝ A).prod 0
  let slope := g ∘ embed
  let L := fderiv ℝ slope z.1
  let V := materialGraphVertical (F z.2)
  have di : HasFDerivAt embed insert z.1 :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have dg : HasFDerivAt g (fderiv ℝ g z) (embed z.1) := sg.hasFDerivAt
  have dSlope : HasFDerivAt (g ∘ embed) ((fderiv ℝ g z).comp insert) z.1 :=
    dg.comp z.1 di
  have ds : HasFDerivAt slope L z.1 := dSlope.differentiableAt.hasFDerivAt
  have dv : HasFDerivAt (V ∘ slope) (V.comp L) z.1 := V.hasFDerivAt.comp z.1 ds
  have affine : read ∘ embed =
      (fun q => materialGraphEvaluation (F z.2) 0 + V (slope q)) := by
    funext q
    apply ContinuousLinearMap.ext
    intro k
    change F z.2 (k,slope q k) = F z.2 (k,0) + F z.2 (0,slope q k)
    rw [← map_add]
    simp
  have dr : HasFDerivAt (read ∘ embed) (V.comp L) z.1 := by
    rw [affine]
    exact dv.const_add (materialGraphEvaluation (F z.2) 0)
  have dRead : HasFDerivAt read (fderiv ℝ read z) (embed z.1) := smooth.hasFDerivAt
  have restricted : HasFDerivAt (read ∘ embed) ((fderiv ℝ read z).comp insert) z.1 :=
    dRead.comp z.1 di
  have eq : (fderiv ℝ read z).comp insert = V.comp L :=
    restricted.fderiv.symm.trans dr.fderiv
  have onto : Surjective (V.comp L) :=
    (materialGraphVertical_surjective_at_zero (F z.2) (g z) full zero).comp epi
  intro T
  obtain ⟨q,hq⟩ := onto T
  exact ⟨insert q,(DFunLike.congr_fun eq q).trans hq⟩

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {p d : ℕ}

local notation "Q" => RealChartSpace p
local notation "Dirs" => (Fin 2 → X)
local notation "Src" => Q × (Z × Dirs)

theorem ae_radial_pair_fiber (U : Set Src) (oU : IsOpen U)
    (F : Z × Dirs → (K×H) →L[ℝ] Y) (sF : ContDiffOn ℝ ∞ (fun z : Src => F z.2) U)
    (g : Src → K →L[ℝ] H) (sg : ContDiffOn ℝ ∞ g U)
    (epi : ∀ z∈U,Surjective (fderiv ℝ (fun q => g (q,z.2)) z.1))
    (fee : finrank ℝ Z+2*finrank ℝ X<finrank ℝ K*finrank ℝ Y+2*d) :
    ∀ᵐ q : Q,∀ (V : Set (Fin 2 → RealChartSpace d)) (φ : (Fin 2 → RealChartSpace d) → Dirs)
      (z : Fin 2 → RealChartSpace d),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ w∈V,∀ s : Z,(q,s,φ w)∈U → Surjective (F (s,φ w)) →
        materialGraphEvaluation (F (s,φ w)) (g (q,s,φ w))≠0 := by
  let read (z : Src) := materialGraphEvaluation (F z.2) (g z)
  let bad := {z∈U | read z=0 ∧ Surjective (F z.2)}
  let project (z : Src) := (z.1,z.2.2)
  have smoothProject : ContDiff ℝ ∞ project := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have smooth : ContDiffOn ℝ ∞ read U := radialGraphSmooth U (fun z : Src => F z.2) g sF sg
  have rank (z : Src) (hz : z∈bad) :
      finrank ℝ (K →L[ℝ] Y) ≤ finrank ℝ (fderiv ℝ read z).range := by
    have sur : Surjective (fderiv ℝ read z) :=
      radialGraphDerivativeOnto F g z
        ((sg.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp))
        ((smooth.contDiffAt (oU.mem_nhds hz.1)).differentiableAt (by simp))
        (epi z hz.1) hz.2.2 hz.2.1
    rw [LinearMap.range_eq_top.mpr sur,finrank_top]
  obtain ⟨I,m,O,γ,cI,charts,cover⟩ := projected_zero_set_rank_countable_charts U oU read smooth bad
    (fun _ hz => ⟨hz.1,hz.2.1⟩) (finrank ℝ (K →L[ℝ] Y)) rank project smoothProject.contDiffOn
  letI : Countable I := cI.to_subtype
  have dimRows : finrank ℝ (K →L[ℝ] Y)=finrank ℝ K*finrank ℝ Y := by
    let e : (K →ₗ[ℝ] Y) ≃ₗ[ℝ] (K →L[ℝ] Y) := LinearMap.toContinuousLinearMap
    rw [←e.finrank_eq,Module.finrank_linearMap]
  have dimSrc : finrank ℝ Src=p+(finrank ℝ Z+2*finrank ℝ X) := by
    simp [RealChartSpace,Module.finrank_prod,Module.finrank_pi_fintype,two_mul]
  have dimPair : finrank ℝ (Fin 2 → RealChartSpace d) = 2*d := by
    simp [RealChartSpace,Module.finrank_pi_fintype,two_mul]
  have price (i : I) : m i < p + finrank ℝ (Fin 2 → RealChartSpace d) := by
    have budget : m i + finrank ℝ (K →L[ℝ] Y) ≤ finrank ℝ Src := (charts i).2.2
    rw [dimRows,dimSrc] at budget
    rw [dimPair]
    omega
  have election := ae_joint_fibers_avoid_immersed_patches (p := p) (T := Fin 2 → RealChartSpace d) m O
    (fun i t => (γ i t).1) (fun i t => (γ i t).2) price
    (fun i => (charts i).2.1.fst.differentiableOn (by simp)) (fun i => (charts i).2.1.snd.differentiableOn (by simp))
  filter_upwards [election] with q keep
  intro V φ z hV hz ana imm
  obtain ⟨w,hw,out⟩ := keep V φ z hV hz ana imm
  refine ⟨w,hw,?_⟩
  intro s hu ontoF zero
  have inside : project (q,s,φ w)∈project '' bad := ⟨(q,s,φ w),⟨hu,zero,ontoF⟩,rfl⟩
  obtain ⟨i,t,ht,eq⟩ := mem_iUnion.mp (cover inside)
  exact out i t ht (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end TwoDirections

private theorem radialFirstDerivative {A B C E : Type*}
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

private def packRadialValues {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] :
    (Fin 2 → T →L[ℝ] ℝ) →L[ℝ] (T →L[ℝ] (Fin 2 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.pi
      map_add' := fun x y => by ext t i; rfl
      map_smul' := fun a x => by ext t i; rfl }

set_option synthInstance.maxSize 4096 in
/-- Evaluate a single slot with an arbitrary normed codomain. -/
private theorem smoothRadialSlot {A T X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set A) (coeff : A → T →L[ℝ] (X →L[ℝ] Y)) (dir : A → X)
    (hf : ContDiffOn ℝ ∞ coeff U) (hd : ContDiffOn ℝ ∞ dir U) :
    ContDiffOn ℝ ∞ (fun z => (ContinuousLinearMap.apply ℝ Y (dir z)).comp (coeff z)) U := by
  let ev : X →L[ℝ] ((X →L[ℝ] Y) →L[ℝ] Y) := ContinuousLinearMap.apply ℝ Y
  exact (ev.contDiff.comp_contDiffOn hd).clm_comp hf

set_option synthInstance.maxSize 4096 in
/-- Evaluate the two diagonal readings before specializing to the
material chart and its chosen graph splitting. -/
private def radialFrameEval {T W X Y : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (frame : W →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) (dir : Fin 2 → X)
    (split : T →L[ℝ] W) (pack : (Fin 2 → ℝ) →L[ℝ] Y) : T →L[ℝ] Y :=
  pack.comp (ContinuousLinearMap.pi (fun i : Fin 2 =>
    (ContinuousLinearMap.apply ℝ ℝ (dir i)).comp
      ((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (dir i)).comp
        (frame.comp split))))

set_option synthInstance.maxSize 4096 in
/-- Assemble the two diagonal evaluations using a fixed splitting of
the source. Only the frame and the two directions move. -/
private theorem radialFrameSmooth {A T W X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set A) (frame : A → W →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) (dir : A → Fin 2 → X)
    (split : T →L[ℝ] W) (pack : (Fin 2 → ℝ) →L[ℝ] Y)
    (hf : ContDiffOn ℝ ∞ frame U) (hd : ContDiffOn ℝ ∞ dir U) :
    ContDiffOn ℝ ∞ (fun z => radialFrameEval (T := T) (W := W) (X := X) (Y := Y)
      (frame z) (dir z) split pack) U := by
  let first (z : A) (i : Fin 2) :=
    (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (dir z i)).comp ((frame z).comp split)
  let rows (z : A) (i : Fin 2) :=
    (ContinuousLinearMap.apply ℝ ℝ (dir z i)).comp (first z i)
  have hs : ContDiffOn ℝ ∞ (fun _ : A => split) U := contDiffOn_const
  have hp : ContDiffOn ℝ ∞ (fun _ : A => pack) U := contDiffOn_const
  have sm : ContDiffOn ℝ ∞ rows U := by
    apply contDiffOn_pi.mpr
    intro i
    have d : ContDiffOn ℝ ∞ (fun z => dir z i) U :=
      (ContinuousLinearMap.proj i : (Fin 2 → X) →L[ℝ] X).contDiff.comp_contDiffOn hd
    have h₁ : ContDiffOn ℝ ∞ (fun z => first z i) U :=
      smoothRadialSlot (Y := X →L[ℝ] ℝ) U (fun z => (frame z).comp split)
        (fun z => dir z i) (hf.clm_comp hs) d
    exact smoothRadialSlot (Y := ℝ) U (fun z => first z i) (fun z => dir z i) h₁ d
  exact hp.clm_comp ((packRadialValues (T := T)).contDiff.comp_contDiffOn sm)

private theorem independent_radial_values {T : Type*} [AddCommGroup T] [Module ℝ T]
    (α : Fin 2 → Module.Dual ℝ T) (hi : LinearIndependent ℝ α) (y : Fin 2 → ℝ) :
    ∃ w : T,∀ i,α i w=y i := by
  have hf : LinearIndependent ℝ (fun i t => α i t) :=
    hi.map' (LinearMap.ltoFun ℝ T ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have h := span_flip_eq_top_iff_linearIndependent.mpr hf
  change Submodule.span ℝ ((LinearMap.pi α).range : Set (Fin 2 → ℝ)) = ⊤ at h
  have onto : Surjective (LinearMap.pi α) :=
    LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using h)
  obtain ⟨w,hw⟩ := onto y
  exact ⟨w,fun i => congrFun hw i⟩

private theorem radialValuesOnGraph {K H Y T : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup T] [Module ℝ T]
    (F : (K × H) →L[ℝ] Y) (g : K →L[ℝ] H) (e : (Fin 2 → ℝ) ≃L[ℝ] Y)
    (v : K × H → T) (onto : Surjective v) (α : Fin 2 → Module.Dual ℝ T)
    (hi : LinearIndependent ℝ α) (rows : ∀ x i, e.symm (F x) i = α i (v x))
    (zero : ∀ k i, α i (v (k,g k)) = 0) :
    Surjective F ∧ materialGraphEvaluation F g = 0 := by
  constructor
  · intro y
    obtain ⟨t,ht⟩ := independent_radial_values α hi (e.symm y)
    obtain ⟨x,hx⟩ := onto t
    refine ⟨x,e.symm.injective (funext fun i => ?_)⟩
    exact (rows x i).trans ((congrArg (α i) hx).trans (ht i))
  · apply ContinuousLinearMap.ext
    intro k
    apply e.symm.injective
    funext i
    exact (rows (k,g k) i).trans ((zero k i).trans (congrFun e.symm.map_zero i).symm)

private theorem radialDimensionPrice {n d m k r l : ℕ}
    (fee : n+1+n/20 < 2*d) (cov : m = n) (ker : k = n) (mark : r = n+1+n/20) (out : l = 2) :
    r+2*m < k*l+2*d := by
  rw [cov,ker,mark,out]
  omega

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle Manifold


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

private local instance RadialDirectionFibers_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance RadialDirectionFibers_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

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
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance RadialDirectionFibers_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "PairOut" => EuclideanSpace ℝ (Fin 2)
local notation "Host" => (ChartSpace × (Fin 2 → Cov))
private def radialPairEquiv : (Fin 2 → ℝ) ≃L[ℝ] PairOut :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance radialFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance radialFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance radialOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance radialOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option synthInstance.maxSize 4096 in
def MaterialKernelPatch.radialFull (s : Host) : (ModelKer P × (ModelKer P)ᗮ) →L[ℝ] PairOut :=
  radialFrameEval (T := ModelKer P × (ModelKer P)ᗮ) (W := ↥P.domain) (X := Cov) (Y := PairOut)
    (P.cubicOperator b (s.1,0)) s.2 (Split P).toContinuousLinearMap radialPairEquiv.toContinuousLinearMap

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option synthInstance.maxSize 4096 in
private theorem MaterialKernelPatch.radial_incidence_at (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (u : Fin 2 → Cov) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    LinearIndependent ℝ (fun i => materialDirectionReading W (u i) (u i)) →
      (∀ i,u i∈rightAt W C₀ (u i)) →
      Surjective (P.radialFull b (s.1,u)) ∧
        materialGraphEvaluation (P.radialFull b (s.1,u)) (P.rawRead (q,s.1)).1=0 := by
  intro W hs C₀ li radial
  let split := Split P
  let forms := P.formEquiv b s hs
  let read := P.radialFull b (s.1,u)
  let scores := fun i => materialDirectionReading W (u i) (u i)
  let slope := (P.rawRead (q,s.1)).1
  have rows (k : ModelKer P × (ModelKer P)ᗮ) (i : Fin 2) :
      radialPairEquiv.symm (read k) i = scores i (forms (split k)) := by
    let values := fun j => scores j (forms (split k))
    have encoded : read k = radialPairEquiv values := rfl
    exact congrFun ((congrArg radialPairEquiv.symm encoded).trans
      (radialPairEquiv.symm_apply_apply values)) i
  refine radialValuesOnGraph (T := ↥W) read slope radialPairEquiv (fun x => forms (split x))
    (forms.surjective.comp split.surjective) scores li rows ?_
  intro k i
  let G := supportedKernelParametrization (BaseOp P) P.center_onto
    (P.compression (materialRawDecode (n := n) q,s.1))
  have graph : G.range.map forms.toLinearMap = C₀.ker :=
    (P.form_kernel_graph b (materialRawDecode (n := n) q,s.1) hq s.2).trans
      (P.cubicCompression_ker b q s hs imm).symm
  have member : forms (split (k,slope k)) ∈ G.range.map forms.toLinearMap :=
    ⟨G k,⟨k,rfl⟩,rfl⟩
  let Q : C₀.ker := ⟨forms (split (k,slope k)),graph.le member⟩
  have hz : pencilAt W C₀ (u i) (u i) = 0 := radial i
  exact DFunLike.congr_fun hz Q

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- Two independently detected diagonal readings cannot both vanish
on every point of a post-elected immersed two-direction patch. Every
material point is tested over the same selected raw parameter. -/
theorem MaterialKernelPatch.ae_original_radial_pairs (d₀ : ℕ) (fee : n+1+n/20<2*d₀)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (V : Set (Fin 2 → RealChartSpace d₀)) (φ : (Fin 2 → RealChartSpace d₀) → Fin 2 → Cov)
      (z : Fin 2 → RealChartSpace d₀),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ w∈V,∀ (s : Point P) (hq : (q,s.1)∈P.rawSource),
        let W := Forms b P s
        let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
        let C₀ := P.cubicCompression b q s hs imm
        LinearIndependent ℝ (fun i => materialDirectionReading W (φ w i) (φ w i)) →
          ¬∀ i,φ w i∈rightAt W C₀ (φ w i) := by
  let proj (z : Parameter × Host) := (z.1,z.2.1)
  let U := proj ⁻¹' P.rawSource
  let sl (z : Parameter × Host) := (P.rawRead (proj z)).1
  have pr : ContDiff ℝ ∞ proj := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have op := P.raw_submersion.1
  have sRead := P.raw_submersion.2.1
  have epi := P.raw_submersion.2.2
  have slSm : ContDiffOn ℝ ∞ sl U := (sRead.comp pr.contDiffOn (fun _ h => h)).fst
  have slEpi (z : Parameter × Host) (hz : z∈U) :
      Surjective (fderiv ℝ (fun q => sl (q,z.2)) z.1) := by
    exact radialFirstDerivative P.rawRead z.1 z.2.1
      (sRead.contDiffAt (op.mem_nhds hz)) (epi (proj z) hz)
  let toPoint (z : Parameter×Host) : Point P := (z.2.1,0)
  have into : MapsTo toPoint U (P.support ×ˢ univ) := fun z hz =>
    ⟨P.within_support (materialRawDecode (n := n) z.1,z.2.1) hz,mem_univ _⟩
  have smPoint : ContDiff ℝ ∞ toPoint := (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  have frame := (P.cubic_inputs b hf hflag hsite).2.1.comp smPoint.contDiffOn into
  have fullSm : ContDiffOn ℝ ∞ (fun z : Parameter × Host => P.radialFull b z.2) U :=
    radialFrameSmooth (A := Parameter × Host) (T := ModelKer P × (ModelKer P)ᗮ)
      (W := ↥P.domain) (X := Cov) (Y := PairOut)
      U (fun z => P.cubicOperator b (toPoint z)) (fun z => z.2.2)
      (Split P).toContinuousLinearMap radialPairEquiv.toContinuousLinearMap frame
      (contDiff_snd.comp contDiff_snd).contDiffOn
  have dims := P.cubic_dimensions b g geom (P.center.2,0)
    (P.within_support P.center P.mem_source) (imm _)
  have dimY : finrank ℝ PairOut=2 := by simp
  have cost : finrank ℝ ChartSpace+2*finrank ℝ Cov<finrank ℝ (ModelKer P)*finrank ℝ PairOut+2*d₀ :=
    radialDimensionPrice fee dims.1 dims.2.2.2.1 dims.2.2.2.2.2 dimY
  have event := ae_radial_pair_fiber (p := Module.finrank ℝ Raw) (d := d₀) U
    (op.preimage pr.continuous) (P.radialFull b) fullSm sl slSm slEpi cost
  filter_upwards [event] with q good
  intro V φ z hopen hz sm hi
  refine Exists.elim (good V φ z hopen hz sm hi) ?_
  intro w hw
  refine ⟨w,hw.1,?_⟩
  intro s hq W hs C₀ independent all
  have hit := P.radial_incidence_at b q s hq imm (φ w) independent all
  exact hw.2 s.1 hq hit.1 hit.2

end MaterialPatchProofs

#print axioms materialGraphVertical_surjective_at_zero
#print axioms ae_radial_pair_fiber
#print axioms MaterialKernelPatch.radialFull
#print axioms MaterialKernelPatch.ae_original_radial_pairs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end


/-! # The radial and full-evaluation exceptional directions

The ambient reading estimate applies before the compression is chosen.
On any sufficiently large normalized radial branch it gives two
independent diagonal readings in the original held space. Their
independence persists on a product neighborhood of the two directions.
-/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Normalization

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem normalize_projective_cover (S : Set X) (pivot : CubicWitnessPivot X ℝ) {a : ℕ}
    (I : Type) [Countable I] (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (γ : ∀ i,RealChartSpace (m i) → X) (paid : ∀ i,IsOpen (O i) ∧ ContDiffOn ℝ ∞ (γ i) (O i) ∧ m i<a)
    (hit : ∀ x∈S,pivot.read x=1 → ∃ i z,z∈O i ∧ ∃ t : ℝ,t≠0 ∧ t • x=γ i z) :
    differentiableImageCover {x∈S | pivot.read x=1} a := by
  let ell := pivot.read.toContinuousLinearMap
  let V (i) := {z∈O i | ell (γ i z)≠0}
  let φ (i) (z) := (ell (γ i z))⁻¹ • γ i z
  have sm (i) : DifferentiableOn ℝ (φ i) (V i) := by
    have raw := (paid i).2.1.differentiableOn (by simp)
    have val := ell.differentiable.comp_differentiableOn raw
    exact ((val.mono (show V i⊆O i from fun _ h => h.1)).inv (fun _ h => h.2)).smul
      (raw.mono (fun _ h => h.1))
  refine ⟨ULift.{u} I,inferInstance,fun i => m i.down,fun i => V i.down,fun i => φ i.down,
    fun i => (paid i.down).2.2,fun i => sm i.down,?_⟩
  rintro x ⟨hs,hn⟩
  obtain ⟨i,z,hz,t,ht,eq⟩ := hit x hs hn
  have scale : ell (γ i z)=t := by
    rw [←eq,map_smul,show ell x=1 from hn,smul_eq_mul,mul_one]
  refine ⟨ULift.up i,z,⟨hz,scale.symm ▸ ht⟩,?_⟩
  change (ell (γ i z))⁻¹ • γ i z=x
  rw [scale,←eq,inv_smul_smul₀ ht]

theorem cover_misses_immersed_patch {a : ℕ} (S : Set X) (chart : differentiableImageCover S a)
    (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X) (z : RealChartSpace a)
    (op : IsOpen V) (hz : z∈V) (sm : ContDiffAt ℝ ∞ φ z) (imm : Injective (fderiv ℝ φ z)) :
    ∃ y∈V,φ y∉S := by
  obtain ⟨I,ci,m,O,γ,small,diff,hit⟩ := chart
  letI : Countable I := ci
  have fee (i) : m i<0+finrank ℝ (RealChartSpace a) := by simpa [RealChartSpace] using small i
  have h := ae_joint_fibers_avoid_immersed_patches (T := RealChartSpace a) m O
    (fun _ _ => (0 : RealChartSpace 0)) γ fee (fun _ => differentiableOn_const (0 : RealChartSpace 0)) diff
  obtain ⟨q,out⟩ := h.exists
  obtain ⟨y,hy,away⟩ := out V φ z op hz sm imm
  refine ⟨y,hy,?_⟩
  intro hs
  obtain ⟨i,t,ht,eq⟩ := hit _ hs
  exact away i t ht (Subsingleton.elim _ _) eq

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance radialSetFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (pivot : CubicWitnessPivot X ℝ)

private theorem normalized_ne_zero {x : X} (h : pivot.read x=1) : x≠0 := by
  rintro rfl
  exact zero_ne_one (pivot.read.map_zero.symm.trans h)

/-- All non-surjective ambient evaluations on the named projective
chart have an actual image cover of dimensions at most the original
two-direction charge. -/
theorem original_ambient_failure_image_cover {J a : ℕ} (fee : J<a)
    (dimW : finrank ℝ W=2*finrank ℝ X-1)
    (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J) :
    differentiableImageCover {u : X | ¬Surjective (W.subtype.flip u) ∧ pivot.read u=1} a := by
  obtain ⟨I,ci,m,O,γ,paid,hit⟩ := fullStressEvaluation_failure_projective_cover W dimW sym J single double
  letI : Countable I := ci
  exact normalize_projective_cover {u : X | ¬Surjective (W.subtype.flip u)} pivot I m O γ
    (fun i => ⟨(paid i).1,(paid i).2.1,lt_of_le_of_lt (paid i).2.2 fee⟩)
    (fun u hu hn => hit u (normalized_ne_zero pivot hn) hu)

private theorem diagonal_image_cover {J a : ℕ} (L : Submodule ℝ (Module.Dual ℝ W))
    (fee : finrank ℝ L+J<a) (dimW : finrank ℝ W=2*finrank ℝ X-1)
    (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J) :
    differentiableImageCover {u : X | materialDirectionReading W u u∈L ∧ pivot.read u=1} a := by
  obtain ⟨I,ci,m,O,γ,paid,hit⟩ := directionReading_projective_cover W dimW sym L J single double
  letI : Countable I := ci
  exact normalize_projective_cover {u : X | materialDirectionReading W u u∈L} pivot I m O γ
    (fun i => ⟨(paid i).1,(paid i).2.1,lt_of_le_of_lt (paid i).2.2 fee⟩)
    (fun u hu hn => hit u (normalized_ne_zero pivot hn) ⟨u,normalized_ne_zero pivot hn,hu⟩)

private theorem diagonal_coord_smooth (u : X) :
    let e := (finBasis ℝ (Module.Dual ℝ W)).equivFun
    ContDiffAt ℝ ∞ (fun z => e (materialDirectionReading W z z)) u := by
  intro e
  apply contDiffAt_pi.mpr
  intro i
  let coef := (LinearMap.proj i).comp e.toLinearMap
  let Q := (Module.evalEquiv ℝ W).symm coef
  have val (z : X) : e (materialDirectionReading W z z) i=Q.val z z :=
    (DFunLike.congr_fun ((Module.evalEquiv ℝ W).apply_symm_apply coef) (materialDirectionReading W z z)).symm
  let dual : Module.Dual ℝ X ≃ₗ[ℝ] (X →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let op := (dual.toLinearMap.comp Q.val).toContinuousLinearMap
  simp_rw [val]
  exact op.contDiff.contDiffAt.clm_apply contDiffAt_id

/-- Independent diagonal readings on a product neighborhood of two
points of the same smooth immersed normalized patch. -/
theorem original_independent_diagonal_pair {J a : ℕ} (room : J+1<a)
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X) (op : IsOpen V) (live : V.Nonempty)
    (sm : ContDiffOn ℝ ∞ φ V) (imm : ∀ z∈V,Injective (fderiv ℝ φ z))
    (norm : ∀ z∈V,pivot.read (φ z)=1) :
    let Φ (z : Fin 2 → RealChartSpace a) := fun i => φ (z i)
    ∃ (O : Set (Fin 2 → RealChartSpace a)) (z : Fin 2 → RealChartSpace a),IsOpen O ∧ z∈O ∧
      ContDiffAt ℝ ∞ Φ z ∧ Injective (fderiv ℝ Φ z) ∧
      ∀ t∈O,(∀ i,t i∈V) ∧ LinearIndependent ℝ (fun i => materialDirectionReading W (Φ t i) (Φ t i)) := by
  intro Φ
  let row (y) := materialDirectionReading W (φ y) (φ y)
  obtain ⟨z,hz⟩ := live
  have choose (L : Submodule ℝ (Module.Dual ℝ W)) (small : finrank ℝ L≤1) : ∃ w∈V,row w∉L := by
    have chart := diagonal_image_cover W pivot L (show finrank ℝ L+J<a by omega) dimW sym single double
    obtain ⟨w,hw,miss⟩ := cover_misses_immersed_patch _ chart V φ z op hz (sm.contDiffAt (op.mem_nhds hz)) (imm z hz)
    exact ⟨w,hw,fun h => miss ⟨h,norm w hw⟩⟩
  obtain ⟨u,hu,non⟩ := choose ⊥ (by simp)
  have ne : row u≠0 := by simpa only [Submodule.mem_bot] using non
  let L := Submodule.span ℝ {row u}
  have size : finrank ℝ L≤1 := by rw [finrank_span_singleton ne]
  obtain ⟨v,hv,out⟩ := choose L size
  let z₀ : Fin 2 → RealChartSpace a := ![u,v]
  have indep : LinearIndependent ℝ (fun i => row (z₀ i)) := by
    have eq : (fun i => row (z₀ i))=![row u,row v] := by funext i; fin_cases i <;> rfl
    rw [eq,LinearIndependent.pair_iff' ne]
    intro r h
    exact out (h ▸ L.smul_mem r (Submodule.subset_span (Set.mem_singleton _)))
  let e := (finBasis ℝ (Module.Dual ℝ W)).equivFun
  let coord (t : Fin 2 → RealChartSpace a) := fun i => e (row (t i))
  let T := Set.pi univ (fun _ : Fin 2 => V)
  have openT : IsOpen T := isOpen_set_pi finite_univ (fun _ _ => op)
  have inz : z₀∈T := by intro i _; fin_cases i <;> first | exact hu | exact hv
  have smAt (t : Fin 2 → RealChartSpace a) (ht : t∈T) (i : Fin 2) :
      ContDiffAt ℝ ∞ (fun x : Fin 2 → RealChartSpace a => φ (x i)) t :=
    (sm.contDiffAt (op.mem_nhds (ht i (mem_univ _)))).comp t
      (ContinuousLinearMap.proj i : (Fin 2 → RealChartSpace a) →L[ℝ] RealChartSpace a).contDiff.contDiffAt
  have cont : ContinuousOn coord T := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    have d : ContDiffAt ℝ ∞ (fun y => e (materialDirectionReading W y y)) (φ (t i)) :=
      diagonal_coord_smooth W (φ (t i))
    exact (d.comp t (smAt t ht i)).continuousAt
  let O := T∩coord ⁻¹' {v | LinearIndependent ℝ v}
  have ho : IsOpen O := cont.isOpen_inter_preimage openT isOpen_setOfPred_linearIndependent
  have zO : z₀∈O := ⟨inz,indep.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)⟩
  have dΦ : HasFDerivAt Φ
      (ContinuousLinearMap.pi fun i : Fin 2 => (fderiv ℝ φ (z₀ i)).comp
        (ContinuousLinearMap.proj i : (Fin 2 → RealChartSpace a) →L[ℝ] RealChartSpace a)) z₀ :=
    hasFDerivAt_pi.mpr fun i => (((sm.contDiffAt (op.mem_nhds (inz i (mem_univ _)))).differentiableAt
      (by simp)).hasFDerivAt).comp z₀
        (ContinuousLinearMap.proj i : (Fin 2 → RealChartSpace a) →L[ℝ] RealChartSpace a).hasFDerivAt
  refine ⟨O,z₀,ho,zO,contDiffAt_pi.mpr (smAt z₀ inz),?_,?_⟩
  · rw [dΦ.fderiv]
    intro x y eq
    exact funext fun i => (imm _ (inz i (mem_univ _))) (congrFun eq i)
  · intro t ht
    exact ⟨fun i => ht.1 i (mem_univ _),LinearIndependent.of_comp e.toLinearMap ht.2⟩

end Normalization

section RadialStrata

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
private local instance radialImageFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (pivot : CubicWitnessPivot X ℝ)

def originalRadialDirections : Set X := {u | pivot.read u=1 ∧ u∈rightAt W C u}

private theorem radial_analytic_branches :
    let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch (finrank ℝ X)),
      e.symm ⁻¹' originalRadialDirections W C pivot=⋃ i,(b i).image := by
  intro e
  let op := originalDirectionOperator W C
  let F (t : RealChartSpace (finrank ℝ X)) := (pivot.read (e.symm t)-1,op (e.symm t) (e.symm t))
  have smooth : ContDiff ℝ ω F :=
    ((pivot.read.toContinuousLinearMap.contDiff.comp e.symm.contDiff).sub contDiff_const).prodMk
      ((op.contDiff.comp e.symm.contDiff).clm_apply e.symm.contDiff)
  obtain ⟨I,c,b,eq⟩ := analytic_vector_zero_branches univ isOpen_univ F (fun _ _ => smooth.contDiffAt.analyticAt)
  refine ⟨I,c,b,?_⟩
  rw [←eq,univ_inter]
  ext t
  change (pivot.read (e.symm t)=1 ∧ e.symm t∈rightAt W C (e.symm t)) ↔ F t=0
  rw [←originalDirectionOperator_ker]
  exact ⟨fun h => Prod.ext (sub_eq_zero.mpr h.1) h.2,fun h => ⟨sub_eq_zero.mp (congrArg Prod.fst h),congrArg Prod.snd h⟩⟩

/-- An analytic branch of large dimension supplies a smooth immersed
test patch of exactly the requested dimension through any one of its
points. All points of that patch stay on the branch. -/
theorem slice_radial_branch {N a : ℕ} (e : RealChartSpace N ≃L[ℝ] X)
    (b : RealAnalyticBranch N) (h : a≤b.dim) (live : b.domain.Nonempty) :
    ∃ (V : Set (RealChartSpace a)) (φ : RealChartSpace a → X),
      IsOpen V ∧ V.Nonempty ∧ ContDiffOn ℝ ∞ φ V ∧
      (∀ t∈V,Injective (fderiv ℝ φ t)) ∧ ∀ t∈V,φ t∈e '' b.image := by
  obtain ⟨z,hz⟩ := live
  obtain ⟨i,inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank ℝ (RealChartSpace a)≤finrank ℝ (RealChartSpace b.dim) by simpa [RealChartSpace] using h)
  let j := i.toContinuousLinearMap
  let t (y : RealChartSpace a) := z+j y
  let V := t ⁻¹' b.domain
  have smooth : ContDiff ℝ ∞ t := contDiff_const.add j.contDiff
  have non : (0 : RealChartSpace a)∈V := by simpa only [V,mem_preimage,t,map_zero,add_zero] using hz
  let φ := e ∘ b.map ∘ t
  refine ⟨V,φ,b.isOpen_domain.preimage smooth.continuous,⟨0,non⟩,?_,?_,?_⟩
  · have sm : ContDiffOn ℝ ∞ b.map b.domain :=
      fun y hy => ((b.analytic y hy).contDiffAt (n := ∞)).contDiffWithinAt
    exact e.contDiff.comp_contDiffOn (sm.comp (smooth.contDiffOn (s := V)) (fun _ hy => hy))
  · intro x hx
    have dt : HasFDerivAt t j x := j.hasFDerivAt.const_add z
    have hm := (b.analytic (t x) hx).differentiableAt.hasFDerivAt
    rw [show fderiv ℝ φ x=e.toContinuousLinearMap.comp ((fderiv ℝ b.map (t x)).comp j) from
      (e.toContinuousLinearMap.hasFDerivAt.comp x (hm.comp x dt)).fderiv]
    exact e.injective.comp ((b.immersive _ hx).comp inj)
  · intro x hx
    exact ⟨b.map (t x),⟨t x,hx,rfl⟩,rfl⟩

theorem original_radial_image_cover {J a : ℕ} (room : J+1<a)
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (sym : ∀ q : W,∀ u v : X,q.val u v=q.val v u)
    (single : ∀ u : X,u≠0 → finrank ℝ (W.subtype.flip u).ker≤finrank ℝ X-1+J)
    (double : ∀ u v : X,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (pairs : ∀ (V : Set (Fin 2 → RealChartSpace a)) (φ : (Fin 2 → RealChartSpace a) → Fin 2 → X)
      (z : Fin 2 → RealChartSpace a),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ t∈V,LinearIndependent ℝ (fun i => materialDirectionReading W (φ t i) (φ t i)) →
        ¬∀ i,φ t i∈rightAt W C (φ t i)) :
    differentiableImageCover (originalRadialDirections W C pivot) a := by
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  obtain ⟨I,c,b,cover⟩ := radial_analytic_branches W C pivot
  letI : Countable I := c
  let T := ULift.{u} {i : I // (b i).domain.Nonempty}
  have within (i : I) (x : X) (hx : x∈e.symm '' (b i).image) : x∈originalRadialDirections W C pivot := by
    obtain ⟨v,hv,rfl⟩ := hx
    change v∈e.symm ⁻¹' originalRadialDirections W C pivot
    rw [cover]
    exact mem_iUnion.mpr ⟨i,hv⟩
  have small (i : T) : (b i.down.val).dim<a := by
    by_contra! large
    obtain ⟨V,φ,ho,non,sm,imm,«on»⟩ := slice_radial_branch e.symm _ large i.down.property
    have radial (x) (hx : x∈V) := within i.down.val _ («on» x hx)
    obtain ⟨O,z,openO,hz,dΦ,inj,eligible⟩ := original_independent_diagonal_pair W pivot room dimW sym single double
      V φ ho non sm imm (fun t ht => (radial t ht).1)
    obtain ⟨w,hw,avoid⟩ := pairs O (fun t i => φ (t i)) z openO hz dΦ inj
    obtain ⟨inside,read⟩ := eligible w hw
    exact avoid read (fun i => (radial (w i) (inside i)).2)
  refine ⟨T,inferInstance,fun i => (b i.down.val).dim,fun i => (b i.down.val).domain,
    fun i => e.symm ∘ (b i.down.val).map,small,?_,?_⟩
  · intro i
    exact e.symm.differentiable.comp_differentiableOn fun y hy =>
      ((b i.down.val).analytic y hy).differentiableAt.differentiableWithinAt
  · intro x hx
    have mem : e x∈e.symm ⁻¹' originalRadialDirections W C pivot := by
      simpa only [mem_preimage,e.symm_apply_apply] using hx
    obtain ⟨i,z,hz,eq⟩ := mem_iUnion.mp (cover ▸ mem)
    exact ⟨ULift.up ⟨i,z,hz⟩,z,hz,(congrArg e.symm eq).trans (e.symm_apply_apply x)⟩

private theorem lower_image_union (A B S : Set X) (d : ℕ)
    (ca : differentiableImageCover A d) (cb : differentiableImageCover B d) (incl : S⊆A∪B) :
    differentiableImageCover S d := by
  obtain ⟨Ia,a,ma,Oa,fa,sa,da,ha⟩ := ca
  obtain ⟨Ib,b,mb,Ob,fb,sb,db,hb⟩ := cb
  letI : Countable Ia := a
  letI : Countable Ib := b
  refine ⟨Ia⊕Ib,inferInstance,Sum.elim ma mb,Sum.rec Oa Ob,Sum.rec fa fb,
    (fun i => by cases i with | inl j => exact sa j | inr j => exact sb j),
    (fun i => by cases i with | inl j => exact da j | inr j => exact db j),?_⟩
  intro x hx
  rcases incl hx with h | h
  · obtain ⟨i,hit⟩ := ha x h
    exact ⟨.inl i,hit⟩
  · obtain ⟨i,hit⟩ := hb x h
    exact ⟨.inr i,hit⟩

private theorem directionCoverAtRank {n J d S : ℕ} (room : J+1<d)
    (dimX : finrank ℝ X = n) (dimW : finrank ℝ W = 2*n-1)
    (sym : ∀ q : W, ∀ u v : X, q.val u v = q.val v u)
    (single : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ n-1+J)
    (double : ∀ u v : X, LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v) ≤ J)
    (low : ∀ u : X, Surjective (W.subtype.flip u) → finrank ℝ (rightAt W C u) < 2*S)
    (pairs : ∀ (V : Set (Fin 2 → RealChartSpace d)) (φ : (Fin 2 → RealChartSpace d) → Fin 2 → X)
      (z : Fin 2 → RealChartSpace d), IsOpen V → z ∈ V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      ∃ t ∈ V, LinearIndependent ℝ (fun i => materialDirectionReading W (φ t i) (φ t i)) →
        ¬∀ i, φ t i ∈ rightAt W C (φ t i)) :
    differentiableImageCover {u : X | pivot.read u = 1 ∧
      (¬Surjective (W.subtype.flip u) ∨ u ∈ rightAt W C u ∨ 2*S ≤ finrank ℝ (rightAt W C u))} d := by
  have wdim : finrank ℝ W = 2*finrank ℝ X-1 := by rwa [dimX]
  have one (u : X) (hu : u ≠ 0) : finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J := by
    rw [dimX]
    exact single u hu
  let A := {u : X | ¬Surjective (W.subtype.flip u) ∧ pivot.read u = 1}
  have ca : differentiableImageCover A d :=
    original_ambient_failure_image_cover W pivot ((Nat.lt_succ_self J).trans room) wdim sym one double
  have cb := original_radial_image_cover W C pivot room wdim sym one double pairs
  apply lower_image_union A (originalRadialDirections W C pivot) _ d ca cb
  rintro u ⟨hn,h⟩
  rcases h with h | h | h
  · exact Or.inl ⟨h,hn⟩
  · exact Or.inr ⟨hn,h⟩
  · exact Or.inl ⟨fun epi => (low u epi).not_ge h,hn⟩

end RadialStrata

private theorem radialDimensionBounds {n k : ℕ} (tail : 1000000000000 ≤ n) (small : k+1 ≤ n/9) :
    n+1+n/20 < 2*(n-(k+1)) ∧ 13603*(Nat.sqrt n+1)+1 < n-(k+1) := by
  have root : 1000000 ≤ Nat.sqrt n := Nat.le_sqrt.mpr tail
  have size : 1000000*Nat.sqrt n ≤ n :=
    (Nat.mul_le_mul_right (Nat.sqrt n) root).trans (Nat.sqrt_le n)
  omega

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

private local instance RadialExceptionalSet_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance RadialExceptionalSet_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)


local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance RadialExceptionalSet_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

/-- The three preliminary exceptional loci on the real projective
chart have strictly fewer parameters than the signed test threshold.
The same raw rotations work for all slow points, angles and pulse marks. -/
theorem MaterialKernelPatch.ae_preliminary_direction_cover
    (tail : 1000000000000≤n) (topology : signedHighNodeThreshold96≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let d₀ := n-(pencilTestDim 96 n+1)
    ∀ᵐ q : Parameter,∀ (s : Point P) (hq : (q,s.1)∈P.rawSource),
      Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)) →
        let W := Forms b P s
        let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
        let C₀ := P.cubicCompression b q s hs imm
        Injective (originalDirectionOperator W C₀) ∧ ∀ (pivot : CubicWitnessPivot Cov ℝ) (S : ℕ), n≤S*S →
          differentiableImageCover {u : Cov | pivot.read u=1 ∧
            (¬Surjective (W.subtype.flip u) ∨ u∈rightAt W C₀ u ∨ 2*S≤finrank ℝ (rightAt W C₀ u))} d₀ := by
  intro d₀
  let J := 13603*(Nat.sqrt n+1)
  have bounds := radialDimensionBounds tail (signedHighNodeThreshold96_spec topology).2
  have fee : n+1+n/20 < 2*d₀ := bounds.1
  have room : J+1 < d₀ := bounds.2
  filter_upwards [P.ae_original_radial_pairs b g d₀ fee imm geom hf hflag hsite,
    P.ae_original_large_corank_excluded b g tail imm geom hf hflag hsite] with q radial cap
  intro s hq onto W hs C₀
  have geo := P.original_direction_geometry b g ((by decide : 2≤1000000000000).trans tail)
    imm geom q s hq onto
  have control := cap s hq onto
  refine ⟨control.1,?_⟩
  intro pivot S hS
  refine directionCoverAtRank W C₀ pivot (S := S) room geo.1 geo.2.1 geo.2.2.2.1
    geo.2.2.2.2.1 geo.2.2.2.2.2.1 (fun u hu => control.2 u hu S hS) ?_
  intro V φ z hV hz an inj
  exact Exists.elim (radial V φ z hV hz an inj) fun w hw => ⟨w,hw.1,hw.2 s hq⟩

end MaterialPatchProofs

#print axioms cover_misses_immersed_patch
#print axioms original_ambient_failure_image_cover
#print axioms original_independent_diagonal_pair
#print axioms originalRadialDirections
#print axioms slice_radial_branch
#print axioms original_radial_image_cover
#print axioms MaterialKernelPatch.ae_preliminary_direction_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end


/-! # Ordered restricted-Schur failures on the original compression

A normalized high branch first gives an immersed patch at the signed
test dimension. Minimizing the actual right nullity on it gives an
open constant-nullity patch. The radial image bound removes the radial
direction on a further open set. Both radical bases for all sixty-four
directions can then be chosen jointly, in the original kernel.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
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
  have openPivot := ((rankQBlockA_contDiff (A t₀)).continuous.comp_continuousOn cA).isOpen_inter_preimage
    op ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hV : IsOpen V := openPivot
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

private local instance RegisteredSchurTuples_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance RegisteredSchurTuples_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)


local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance RegisteredSchurTuples_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "BaseOp" P:arg => MaterialKernelPatch.compression P (MaterialKernelPatch.center P)
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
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
  · let T₀ := supportedKernelParametrization (P.compression P.center) P.center_onto
      (P.compression (materialRawDecode (n := n) q,s.1))
    refine (LinearMap.range_comp T₀.toLinearMap (P.formEquiv b s hs).toLinearMap).trans ?_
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

end
