import CriticalEmbedding.Coefficients.NativeRadialDirectionFibers

/-! # The radial and full-evaluation exceptional directions

The ambient reading estimate applies before the compression is chosen.
On any sufficiently large normalized radial branch it gives two
independent diagonal readings in the original held space. Their
independence persists on a product neighborhood of the two directions.
-/

noncomputable section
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
    (fun _ _ => (0 : RealChartSpace 0)) γ fee (fun _ => differentiableOn_const) diff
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
  have cont : ContinuousOn coord T := fun t ht => (continuousAt_pi.mpr
    (fun i => ((diagonal_coord_smooth W (φ (t i))).comp t (smAt t ht i)).continuousAt)).continuousWithinAt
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
  · exact e.contDiff.comp_contDiffOn ((fun y hy => ((b.analytic y hy).contDiffAt (n := ∞)).contDiffWithinAt :
        ContDiffOn ℝ ∞ b.map b.domain).comp smooth.contDiffOn (fun _ hy => hy))
  · intro x hx
    have dt : HasFDerivAt t j x := by simpa only [zero_add] using (hasFDerivAt_const z x).add j.hasFDerivAt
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
    obtain ⟨V,φ,ho,non,sm,imm,on⟩ := slice_radial_branch e.symm _ large i.down.property
    have radial (x) (hx : x∈V) := within i.down.val _ (on x hx)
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
