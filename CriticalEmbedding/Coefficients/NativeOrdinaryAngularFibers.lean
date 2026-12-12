import CriticalEmbedding.SignedPencils.P04.OpenedPhysicalKernels
import CriticalEmbedding.SignedPencils.P04.SmoothImplicitPatch
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Parameterize all the ordinary angular directions along the selected
time curve, retaining a fixed right inverse for the four Schur equations.
The free variables are recovered by a fixed linear projection. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Filter Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology InnerProductSpace

section Graph

variable {P K Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Project out the fixed right inverse. This projection supplies the inverse
to the angular graph, including for a nonsymmetric operator pencil. -/
def originalAngularFreePart (N : K →L[ℝ] Z) (R : Z →L[ℝ] K) (hR : N.comp R=ContinuousLinearMap.id ℝ Z) :
    K →L[ℝ] N.ker :=
  ((ContinuousLinearMap.id ℝ K)-(R.comp N)).codRestrict N.ker (by
    intro v
    change N (v-R (N v))=0
    rw [map_sub,show N (R (N v))=N v from DFunLike.congr_fun hR (N v),sub_self])

theorem originalAngularFreePart_split (N : K →L[ℝ] Z) (R : Z →L[ℝ] K)
    (hR : N.comp R=ContinuousLinearMap.id ℝ Z) (v : K) :
    (originalAngularFreePart N R hR v:K)+R (N v)=v := sub_add_cancel _ _

theorem originalAngularFreePart_of_split (N : K →L[ℝ] Z) (R : Z →L[ℝ] K)
    (hR : N.comp R=ContinuousLinearMap.id ℝ Z) (v : N.ker) (a : Z) :
    originalAngularFreePart N R hR ((v:K)+R a)=v := by
  apply Subtype.ext
  change (v:K)+R a-R (N ((v:K)+R a))=v
  have z : N (v:K)=0 := v.property
  rw [map_add,z,zero_add,show N (R a)=a from DFunLike.congr_fun hR a]
  simp

/-- A zero-level chart is unique in every nearby angular fiber, retains
every point of the old zero-offset time curve, and uses all the coordinates
in the kernel of the actual angular derivative. -/
theorem original_full_angular_zero_chart
    (S : (P×ℝ)×K → Z) (c : P) (t₀ : ℝ) (N : K →L[ℝ] Z) (onto : Surjective N)
    (smooth : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)),ContDiffAt ℝ ∞ S z)
    (normal : HasFDerivAt (fun k => S ((c,t₀),k)) N 0)
    (central : ∀ᶠ t in 𝓝 t₀,S ((c,t),0)=0) :
    ∃ (R : Z →L[ℝ] K) (inverse : N.comp R=ContinuousLinearMap.id ℝ Z)
      (angle : (P×ℝ)×N.ker → K),
      (∀ᶠ t in 𝓝 t₀,angle ((c,t),0)=0) ∧
      (∀ z,originalAngularFreePart N R inverse (angle z)=z.2) ∧
      (∀ᶠ z in 𝓝 ((c,t₀),(0:N.ker)),ContDiffAt ℝ ∞ angle z ∧ S (z.1,angle z)=0) ∧
      ∀ᶠ z in 𝓝 ((c,t₀),(0:K)),
        S z=0 ↔ z.2=angle (z.1,originalAngularFreePart N R inverse z.2) := by
  obtain ⟨R,inverse⟩ := N.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let V := N.ker
  let T := (P×ℝ)×V
  let base : T := ((c,t₀),0)
  let free := originalAngularFreePart N R inverse
  let take (w : T×Z) : (P×ℝ)×K := (w.1.1,(w.1.2:K)+R w.2)
  let F := S ∘ take
  have st : ContDiff ℝ ∞ take := (contDiff_fst.comp contDiff_fst).prodMk
    ((N.ker.subtypeL.contDiff.comp (contDiff_snd.comp contDiff_fst)).add (R.contDiff.comp contDiff_snd))
  have tb : take (base,0)=((c,t₀),(0:K)) := by simp [take,base]
  have F0 : F (base,0)=0 := by change S (take (base,0))=0; rw [tb]; exact central.self_of_nhds
  have stAt : ContinuousAt take (base,(0:Z)) := st.continuous.continuousAt
  have nearTake : ∀ᶠ z in 𝓝 (take (base,0)), ContDiffAt ℝ ∞ S z := by
    rw [tb]
    exact smooth
  have sF : ∀ᶠ w in 𝓝 (base,(0:Z)),ContDiffAt ℝ ∞ F w :=
    (stAt.tendsto.eventually nearTake).mono fun w hw => hw.comp w st.contDiffAt
  have der : HasFDerivAt (fun a : Z => F (base,a)) (ContinuousLinearMap.id ℝ Z) 0 := by
    have h := (show HasFDerivAt (fun k => S ((c,t₀),k)) N (R 0) from by simpa only [map_zero] using normal).comp
      (0:Z) R.hasFDerivAt
    simpa only [F,take,base,Function.comp_def,Submodule.coe_zero,zero_add,inverse] using h
  have insert : HasFDerivAt (fun a : Z => (base,a)) (ContinuousLinearMap.inr ℝ T Z) 0 :=
    (hasFDerivAt_const base (0:Z)).prodMk (hasFDerivAt_id 0)
  have iv : (fderiv ℝ F (base,0) ∘L ContinuousLinearMap.inr ℝ T Z).IsInvertible := by
    rw [((sF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp 0 insert).unique der]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let g := sF.self_of_nhds.implicitFunction (by simp) iv
  have g0 : g base=0 := sF.self_of_nhds.implicitFunction_apply_self (by simp) iv
  have sg := sF.self_of_nhds.contDiffAt_implicitFunction (by simp) iv
  have zero : ∀ᶠ z in 𝓝 base,F (z,g z)=0 := by
    simpa only [F0] using sF.self_of_nhds.eventually_apply_implicitFunction (by simp) iv
  have sgNear := smoothNear_implicit_branch F g base (by simpa only [g0] using sF) sg
    (by simpa only [g0] using iv) zero
  have onlyOne := sF.self_of_nhds.eventually_apply_eq_iff_implicitFunction (by simp) iv
  let angle (z : T) := (z.2:K)+R (g z)
  let centerLine (t : ℝ) : T×Z := (((c,t),0),0)
  have line : Continuous centerLine := ((continuous_const.prodMk continuous_id).prodMk continuous_const).prodMk continuous_const
  have along := (line.tendsto t₀).eventually onlyOne
  let decompose (z : (P×ℝ)×K) : T×Z := ((z.1,free z.2),N z.2)
  have dec : Continuous decompose :=
    (continuous_fst.prodMk (free.continuous.comp continuous_snd)).prodMk (N.continuous.comp continuous_snd)
  have atBase : decompose ((c,t₀),(0:K))=(base,0) := by simp [decompose,free,base]
  have td : Tendsto decompose (𝓝 ((c,t₀),(0:K))) (𝓝 (base,0)) := by
    simpa only [atBase] using dec.tendsto ((c,t₀),(0:K))
  have nearby := td.eventually onlyOne
  refine ⟨R,inverse,angle,?_,fun z => originalAngularFreePart_of_split N R inverse z.2 (g z),?_,?_⟩
  · filter_upwards [along,central] with t hr ht
    have eq : F (centerLine t)=F (base,0) := calc
      F (centerLine t)=S ((c,t),0) := by simp [F,take,centerLine]
      _ = 0 := ht
      _ = F (base,0) := F0.symm
    have gt : g ((c,t),(0:V))=0 := hr.mp eq
    simp only [angle,gt,map_zero,Submodule.coe_zero,add_zero]
  · filter_upwards [sgNear,zero] with z h hz
    exact ⟨(N.ker.subtypeL.contDiff.contDiffAt.comp z contDiffAt_snd).add (R.contDiff.contDiffAt.comp z h),hz⟩
  · filter_upwards [nearby] with z h
    have split := originalAngularFreePart_split N R inverse z.2
    have form : F (decompose z)=S z := by
      change S (z.1,(free z.2:K)+R (N z.2))=S z
      exact congrArg (fun k : K => S (z.1,k)) split
    change F (decompose z)=F (base,0) ↔ g (z.1,free z.2)=N z.2 at h
    have unique : S z=0 ↔ g (z.1,free z.2)=N z.2 := by simpa only [form,F0] using h
    constructor
    · intro hz
      change z.2=(free z.2:K)+R (g (z.1,free z.2))
      rw [unique.mp hz]
      exact split.symm
    · intro hz
      apply unique.mpr
      have eq := congrArg N hz
      change N z.2=N ((free z.2:K)+R (g (z.1,free z.2))) at eq
      have hfree : N (free z.2 : K) = 0 := (free z.2).property
      rw [map_add,hfree,zero_add,show N (R (g (z.1,free z.2)))=g (z.1,free z.2) from
        DFunLike.congr_fun inverse _] at eq
      exact eq.symm

end Graph

section Rows
variable {P X H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Eliminating the range component changes a test vector only by a column
of the current pencil, so the projected left row recovers the given one. -/
private theorem angular_left_recovery (B C : X →L[ℝ] H)
    (pivot : (rankQBlockA B C).IsInvertible) (l : H) (hl : ∀ x, ⟪l,C x⟫_ℝ = 0) :
    schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l) = l := by
  apply (InnerProductSpace.toDual ℝ H).injective
  ext y
  let u := (rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y)
  let x := rankQRangeSection B u
  have perp : y - C x ∈ B.rangeᗮ := by
    apply B.range.orthogonalProjectionOnto_eq_zero_iff.mp
    rw [map_sub]
    change B.range.orthogonalProjectionOnto y - rankQBlockA B C u = 0
    exact sub_eq_zero.mpr (pivot.self_apply_inverse _).symm
  have proj : (schurCokernelProjection B C y : H) = y - C x := by
    have h : schurCokernelProjection B C y = B.rangeᗮ.orthogonalProjectionOnto (y - C x) := by
      rw [map_sub]
      rfl
    rw [h]
    exact congrArg Subtype.val
      (B.rangeᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y - C x,perp⟩)
  change ⟪schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l),y⟫_ℝ = ⟪l,y⟫_ℝ
  rw [schurCokernelGraph_inner,B.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right,
    proj,inner_sub_right,hl,sub_zero]

private theorem schur_zero_iff_ordinary (B C : X →L[ℝ] H)
    (pivot : (rankQBlockA B C).IsInvertible) (two : finrank ℝ B.ker=2) :
    rankQSchur B C=0 ↔ finrank ℝ C.ker=2 := by
  rw [rankQSchur_eq_zero_iff_rank B C pivot]
  have hB := B.toLinearMap.finrank_range_add_finrank_ker
  have hC := C.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ C.toLinearMap.range=finrank ℝ B.toLinearMap.range ↔ finrank ℝ C.toLinearMap.ker=2
  change finrank ℝ B.toLinearMap.ker=2 at two
  omega

theorem original_angular_free_dimension (B : X →L[ℝ] H) (K : Submodule ℝ X)
    (N : K →L[ℝ] (B.ker →L[ℝ] B.rangeᗮ)) (onto : Surjective N) (sq : finrank ℝ X=finrank ℝ H)
    (two : finrank ℝ B.ker=2) : finrank ℝ N.ker+4=finrank ℝ K := by
  have index : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ X :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have orth := B.range.finrank_add_finrank_orthogonal
  have cok : finrank ℝ B.rangeᗮ=2 := by omega
  have equivalence : (B.ker →ₗ[ℝ] B.rangeᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.rangeᗮ) :=
    LinearMap.toContinuousLinearMap
  have bill : finrank ℝ (B.ker →L[ℝ] B.rangeᗮ)=4 := by
    rw [←equivalence.finrank_eq,Module.finrank_linearMap ℝ ℝ B.ker B.rangeᗮ,two,cok]
  have full : N.toLinearMap.range=⊤ := LinearMap.range_eq_top.mpr onto
  have total : finrank ℝ N.toLinearMap.range + finrank ℝ N.ker = finrank ℝ K :=
    N.toLinearMap.finrank_range_add_finrank_ker
  rw [full,finrank_top,bill] at total
  omega

private theorem angular_graph_nulls (B C : X →L[ℝ] H)
    (hp : (rankQBlockA B C).IsInvertible) (hz : rankQSchur B C = 0)
    (v : B.ker) (u : B.rangeᗮ) :
    C (rankQKernelGraph B C v) = 0 ∧ ∀ x, ⟪schurCokernelGraph B C u,C x⟫_ℝ = 0 := by
  constructor
  · exact (rankQKernelGraph_mem_ker_iff B C hp v).mpr (by rw [hz] <;> rfl)
  · intro x
    rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C hp,hz]
    simp

private abbrev angularRowChart {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : P → X →L[ℝ] X →L[ℝ] H) (U : Set P) (c : P) (K : Submodule ℝ X)
    (ξ : ℝ → X) (r : ℝ → Fin 2 → X) (l : ℝ → Fin 2 → H) (t₀ : ℝ)
    (N : K →L[ℝ] Z) : Prop :=
    let V := N.ker
    let base : (P×ℝ)×V := ((c,t₀),0)
    ∃ (R : Z →L[ℝ] K) (hR : N.comp R=ContinuousLinearMap.id ℝ _)
      (angle : (P×ℝ)×V → K) (right : (P×ℝ)×V → Fin 2 → X) (left : (P×ℝ)×V → Fin 2 → H),
      finrank ℝ V+4=finrank ℝ K ∧
      (∀ z,originalAngularFreePart N R hR (angle z)=z.2) ∧
      (∀ᶠ t in 𝓝 t₀,angle ((c,t),0)=0 ∧ right ((c,t),0)=r t ∧ left ((c,t),0)=l t) ∧
      (∀ᶠ z in 𝓝 base,
        let dir := ξ z.1.2+(angle z:X)
        z.1.1∈U ∧ ContDiffAt ℝ ∞ angle z ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => right w i) z) ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => left w i) z) ∧
          finrank ℝ (A z.1.1 dir).ker=2 ∧ (∀ i,A z.1.1 dir (right z i)=0) ∧
          ∀ i x,⟪left z i,A z.1.1 dir x⟫_ℝ=0) ∧
      ∀ᶠ z : ((P×ℝ)×K) in 𝓝 ((c,t₀),0),
        finrank ℝ (A z.1.1 (ξ z.1.2+(z.2:X))).ker=2 ↔
          z.2=angle (z.1,originalAngularFreePart N R hR z.2)

set_option maxHeartbeats 900000 in
private theorem lift_angular_graph_rows {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Submodule ℝ X) (c : P) (t₀ : ℝ) (U : Set P)
    (B : X →L[ℝ] H) (two : finrank ℝ B.ker = 2)
    (operator : (P×ℝ)×K → X →L[ℝ] H)
    (r : ℝ → Fin 2 → X) (l : ℝ → Fin 2 → H)
    (angle : (P×ℝ)×V → K)
    (field : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)), z.1.1 ∈ U ∧ ContDiffAt ℝ ∞ operator z)
    (piv : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)), (rankQBlockA B (operator z)).IsInvertible)
    (anchor : ∀ᶠ t in 𝓝 t₀, angle ((c,t),0)=0)
    (localA : ∀ᶠ z in 𝓝 ((c,t₀),(0:V)), ContDiffAt ℝ ∞ angle z ∧ rankQSchur B (operator (z.1,angle z))=0)
    (reference : ∀ᶠ t in 𝓝 t₀,
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,operator ((c,t),0) (r t i)=0) ∧ ∀ i x,⟪l t i,operator ((c,t),0) x⟫_ℝ=0) :
    ∃ (right : (P×ℝ)×V → Fin 2 → X) (left : (P×ℝ)×V → Fin 2 → H),
      (∀ᶠ t in 𝓝 t₀,angle ((c,t),0)=0 ∧ right ((c,t),0)=r t ∧ left ((c,t),0)=l t) ∧
      ∀ᶠ z in 𝓝 ((c,t₀),(0:V)),
        let D := operator (z.1,angle z)
        z.1.1∈U ∧ ContDiffAt ℝ ∞ angle z ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => right w i) z) ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => left w i) z) ∧
          finrank ℝ D.ker=2 ∧ (∀ i,D (right z i)=0) ∧
          ∀ i x,⟪left z i,D x⟫_ℝ=0 := by
  let base := ((c,t₀),(0:V))
  let center := ((c,t₀),(0:K))
  have pivotLine : ∀ᶠ t in 𝓝 t₀,(rankQBlockA B (operator ((c,t),0))).IsInvertible :=
    (show Tendsto (fun t : ℝ => ((c,t),(0:K))) (𝓝 t₀) (𝓝 center) from
      (continuous_const.prodMk continuous_id |>.prodMk continuous_const).continuousAt).eventually piv
  let act (z : (P×ℝ)×V) : (P×ℝ)×K := (z.1,angle z)
  let C (z : (P×ℝ)×V) := operator (act z)
  let C₀ (t : ℝ) := operator ((c,t),0)
  let right (z : (P×ℝ)×V) (i : Fin 2) := rankQKernelGraph B (C z) (rankQKernelProjection B (r z.1.2 i))
  let left (z : (P×ℝ)×V) (i : Fin 2) := schurCokernelGraph B (C z) (B.rangeᗮ.orthogonalProjectionOnto (l z.1.2 i))
  have ab : angle base=0 := anchor.self_of_nhds
  have actBase : act base=center := Prod.ext rfl ab
  have actCont : ContinuousAt act base := continuousAt_fst.prodMk localA.self_of_nhds.1.continuousAt
  have ta : Tendsto act (𝓝 base) (𝓝 center) := by
    simpa only [actBase] using actCont.tendsto
  have prop := ta.eventually (field.and piv)
  have lineTime : ContinuousAt (fun z : (P×ℝ)×V => z.1.2) base := continuousAt_snd.comp continuousAt_fst
  have useRef := lineTime.tendsto.eventually reference
  have all : ∀ᶠ z in 𝓝 base,
      (∀ i,ContDiffAt ℝ ∞ (fun w => right w i) z) ∧ (∀ i,ContDiffAt ℝ ∞ (fun w => left w i) z) ∧
      finrank ℝ (C z).ker=2 ∧ (∀ i,C z (right z i)=0) ∧ ∀ i x,⟪left z i,C z x⟫_ℝ=0 := by
    filter_upwards [prop,localA,useRef] with z h data ref
    have st := (contDiffAt_snd.comp z contDiffAt_fst : ContDiffAt ℝ ∞ (fun w : (P×ℝ)×V => w.1.2) z)
    have sr : ContDiffAt ℝ ∞ C z := h.1.2.comp z (contDiffAt_fst.prodMk data.1)
    have zeroS : rankQSchur B (C z) = 0 := data.2
    have nulls (i : Fin 2) := angular_graph_nulls B (C z) h.2 zeroS
      (rankQKernelProjection B (r z.1.2 i)) (B.rangeᗮ.orthogonalProjectionOnto (l z.1.2 i))
    have smoothR (i : Fin 2) : ContDiffAt ℝ ∞ (fun w : (P×ℝ)×V => r w.1.2 i) z := by
      have hr : ContDiffAt ℝ ∞ (fun t => r t i) z.1.2 := ref.1 i
      exact hr.comp z st
    have smoothL (i : Fin 2) : ContDiffAt ℝ ∞ (fun w : (P×ℝ)×V => l w.1.2 i) z := by
      have hl : ContDiffAt ℝ ∞ (fun t => l t i) z.1.2 := ref.2.1 i
      exact hl.comp z st
    have lifts (i : Fin 2) := schur_lifted_pair_smooth B C
      (fun w : (P×ℝ)×V => B.rangeᗮ.orthogonalProjectionOnto (l w.1.2 i))
      (fun w : (P×ℝ)×V => rankQKernelProjection B (r w.1.2 i)) z sr
      (B.rangeᗮ.orthogonalProjectionOnto.contDiff.contDiffAt.comp z (smoothL i))
      ((rankQKernelProjection B).contDiff.contDiffAt.comp z (smoothR i)) h.2
    exact ⟨fun i => (lifts i).1,fun i => (lifts i).2,(schur_zero_iff_ordinary B (C z) h.2 two).mp data.2,
      fun i => (nulls i).1,fun i => (nulls i).2⟩
  refine ⟨right,left,?_,?_⟩
  · filter_upwards [anchor,pivotLine,reference] with t ha hp hr
    have here : C ((c,t),(0:V))=C₀ t := by simp only [C,act,ha,C₀]
    have pivot₀ : (rankQBlockA B (C₀ t)).IsInvertible := hp
    refine ⟨ha,funext (fun i => ?_),funext (fun i => ?_)⟩
    · change rankQKernelGraph B (C ((c,t),0)) (rankQKernelProjection B (r t i))=r t i
      rw [here]
      exact rankQKernelGraph_projection_of_mem_ker B (C₀ t) pivot₀ (r t i) (hr.2.2.1 i)
    · change schurCokernelGraph B (C ((c,t),0)) (B.rangeᗮ.orthogonalProjectionOnto (l t i))=l t i
      rw [here]
      exact angular_left_recovery B (C₀ t) pivot₀ (l t i) (hr.2.2.2 i)
  · filter_upwards [prop,localA,all] with z h ha rows
    exact ⟨h.1.1,ha.1,rows⟩

set_option maxHeartbeats 900000 in
private theorem assemble_angular_rows {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (A : P → X →L[ℝ] X →L[ℝ] H) (U : Set P) (c : P)
    (K : Submodule ℝ X) (ξ : ℝ → X) (r : ℝ → Fin 2 → X) (l : ℝ → Fin 2 → H) (t₀ : ℝ)
    (N : K →L[ℝ] Z) (onto : Surjective N) (dim : finrank ℝ N.ker + 4 = finrank ℝ K)
    (B : X →L[ℝ] H) (two : finrank ℝ B.ker=2)
    (S : (P×ℝ)×K → Z)
    (localS : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)),ContDiffAt ℝ ∞ S z)
    (derivative : HasFDerivAt (fun k => S ((c,t₀),k)) N 0)
    (zeroLine : ∀ᶠ t in 𝓝 t₀,S ((c,t),0)=0)
    (field : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)),z.1.1 ∈ U ∧
      ContDiffAt ℝ ∞ (fun w : (P×ℝ)×K => A w.1.1 (ξ w.1.2+(w.2:X))) z)
    (piv : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)), (rankQBlockA B (A z.1.1 (ξ z.1.2+(z.2:X)))).IsInvertible)
    (zero : ∀ z : (P×ℝ)×K,S z=0 ↔ rankQSchur B (A z.1.1 (ξ z.1.2+(z.2:X)))=0)
    (oldRows : ∀ᶠ t in 𝓝 t₀,
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,A c (ξ t+((0:K):X)) (r t i)=0) ∧ ∀ i x,⟪l t i,A c (ξ t+((0:K):X)) x⟫_ℝ=0) :
    angularRowChart (Z := Z) A U c K ξ r l t₀ N := by
  let operator (z : (P×ℝ)×K) := A z.1.1 (ξ z.1.2+(z.2:X))
  obtain ⟨R,hR,angle,anchor,recover,localA,chart⟩ :=
    original_full_angular_zero_chart S c t₀ N onto localS derivative zeroLine
  have curve : ∀ᶠ z in 𝓝 ((c,t₀),(0:N.ker)),ContDiffAt ℝ ∞ angle z ∧
      rankQSchur B (operator (z.1,angle z))=0 :=
    localA.mono fun z h => ⟨h.1,(zero (z.1,angle z)).mp h.2⟩
  obtain ⟨right,left,along,rows⟩ :=
    lift_angular_graph_rows (V := N.ker) K c t₀ U B two operator r l angle field piv anchor curve oldRows
  unfold angularRowChart
  intro V base
  refine ⟨R,hR,angle,right,left,dim,recover,along,rows,?_⟩
  filter_upwards [piv,chart] with z hp he
  exact (schur_zero_iff_ordinary B (operator z) hp two).symm.trans ((zero z).symm.trans he)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem assemble_schur_angular_chart
    (A : P → X →L[ℝ] X →L[ℝ] H) (U : Set P) (c : P)
    (K : Submodule ℝ X) (ξ : ℝ → X) (r : ℝ → Fin 2 → X)
    (l : ℝ → Fin 2 → H) (t₀ : ℝ) (B : X →L[ℝ] H)
    (N : K →L[ℝ] (B.ker →L[ℝ] B.rangeᗮ)) (onto : Surjective N)
    (dim : finrank ℝ N.ker + 4 = finrank ℝ K) (two : finrank ℝ B.ker = 2)
    (field : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)),z.1.1 ∈ U ∧
      ContDiffAt ℝ ∞ (fun w : (P×ℝ)×K => A w.1.1 (ξ w.1.2+(w.2:X))) z)
    (piv : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)), (rankQBlockA B (A z.1.1 (ξ z.1.2+(z.2:X)))).IsInvertible)
    (derivative : HasFDerivAt (fun k : K => rankQSchur B (A c (ξ t₀+(k:X)))) N 0)
    (zeroLine : ∀ᶠ t in 𝓝 t₀,rankQSchur B (A c (ξ t+((0:K):X)))=0)
    (oldRows : ∀ᶠ t in 𝓝 t₀,
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,A c (ξ t+((0:K):X)) (r t i)=0) ∧ ∀ i x,⟪l t i,A c (ξ t+((0:K):X)) x⟫_ℝ=0) :
    angularRowChart
      (Z := B.ker →L[ℝ] B.rangeᗮ) A U c K ξ r l t₀ N := by
  let operator (z : (P×ℝ)×K) := A z.1.1 (ξ z.1.2+(z.2:X))
  let S (z : (P×ℝ)×K) := rankQSchur B (operator z)
  have localS : ∀ᶠ z in 𝓝 ((c,t₀),(0:K)), ContDiffAt ℝ ∞ S z :=
    (field.and piv).mono fun z hz => (rankQSchur_contDiffAt B (operator z) hz.2).comp z hz.1.2
  exact assemble_angular_rows (Z := B.ker →L[ℝ] B.rangeᗮ) A U c K ξ r l t₀ N onto
    dim B two S localS derivative zeroLine field piv (fun _ => Iff.rfl) oldRows

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ordinary_rows_at_pivot
    (A : P → X →L[ℝ] X →L[ℝ] H) (U : Set P) (openU : IsOpen U) (c : P) (hc : c∈U)
    (sA : ContDiffOn ℝ ∞ A U) (K : Submodule ℝ X) (ξ : ℝ → X) (r : ℝ → Fin 2 → X)
    (l : ℝ → Fin 2 → H) (t₀ : ℝ) (sq : finrank ℝ X=finrank ℝ H)
    (B : X →L[ℝ] H) (N : K →L[ℝ] (B.ker →L[ℝ] B.rangeᗮ))
    (hB : A c (ξ t₀) = B)
    (hN : N = (rankQNormalBlock B).comp ((A c).comp K.subtypeL))
    (onto : Surjective N)
    (reference : ∀ᶠ t in 𝓝 t₀,
      ContDiffAt ℝ ∞ ξ t ∧ (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧ finrank ℝ (A c (ξ t)).ker=2 ∧
      (∀ i,A c (ξ t) (r t i)=0) ∧ ∀ i x,⟪l t i,A c (ξ t) x⟫_ℝ=0) :
    angularRowChart
      (Z := B.ker →L[ℝ] B.rangeᗮ) A U c K ξ r l t₀ N := by
  let center : (P×ℝ)×K := ((c,t₀),0)
  let operator (z : (P×ℝ)×K) := A z.1.1 (ξ z.1.2+(z.2:X))
  let S (z : (P×ℝ)×K) := rankQSchur B (operator z)
  have op₀ (t : ℝ) : operator ((c,t),0)=A c (ξ t) :=
    congrArg (fun x : X => A c x) (add_zero (ξ t))
  have zeroBase : operator center=B := (op₀ t₀).trans hB
  have pi₀ : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have field : ∀ᶠ z in 𝓝 center,z.1.1∈U ∧ ContDiffAt ℝ ∞ operator z := by
    have c₁ : ContinuousAt (fun z : (P×ℝ)×K => z.1.1) center := continuousAt_fst.comp continuousAt_fst
    have c₂ : ContinuousAt (fun z : (P×ℝ)×K => z.1.2) center := continuousAt_snd.comp continuousAt_fst
    filter_upwards [c₁.tendsto.eventually (openU.mem_nhds hc),c₂.tendsto.eventually reference] with z hz ht
    exact ⟨hz,((sA.contDiffAt (openU.mem_nhds hz)).comp z (contDiffAt_fst.comp z contDiffAt_fst)).clm_apply
      ((ht.1.comp z (contDiffAt_snd.comp z contDiffAt_fst)).add (K.subtypeL.contDiff.contDiffAt.comp z contDiffAt_snd))⟩
  have piv : ∀ᶠ z in 𝓝 center,(rankQBlockA B (operator z)).IsInvertible := by
    have cont := (rankQBlockA_contDiff B).continuous.continuousAt.comp field.self_of_nhds.2.continuousAt
    have pivBase : (rankQBlockA B (operator center)).IsInvertible := by
      rw [zeroBase]
      exact pi₀
    exact cont.eventually pivBase.eventually_nhds
  let inject : K →L[ℝ] (X →L[ℝ] H) := (A c).comp K.subtypeL
  have op_eq (k : K) : operator ((c,t₀),k)=B+inject k :=
    ((A c).map_add (ξ t₀) (k : X)).trans
      (congrArg (fun T : X →L[ℝ] H => T + inject k) hB)
  have derivative : HasFDerivAt (fun k => S ((c,t₀),k)) N 0 := by
    have eqCurve : (fun k : K => S ((c,t₀),k)) =
        (fun k : K => rankQSchur B (B+inject k)) :=
      funext fun k => congrArg (rankQSchur B) (op_eq k)
    rw [eqCurve,hN]
    exact rankQSchur_hasFDerivAt_add_packet B inject
  have two : finrank ℝ B.ker=2 := by
    rw [← hB]
    exact reference.self_of_nhds.2.2.2.1
  let central (t : ℝ) : (P×ℝ)×K := ((c,t),0)
  have cc : Continuous central := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have pivotLine : ∀ᶠ t in 𝓝 t₀,(rankQBlockA B (operator ((c,t),0))).IsInvertible :=
    (cc.tendsto t₀).eventually piv
  have zeroLine : ∀ᶠ t in 𝓝 t₀,S ((c,t),0)=0 := by
    filter_upwards [reference,pivotLine] with t ht hp
    apply (schur_zero_iff_ordinary B (operator ((c,t),0)) hp two).mpr
    rw [op₀ t]
    exact ht.2.2.2.1
  have oldRows : ∀ᶠ t in 𝓝 t₀,
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,operator ((c,t),0) (r t i)=0) ∧ ∀ i x,⟪l t i,operator ((c,t),0) x⟫_ℝ=0 := by
    filter_upwards [reference] with t ht
    rw [op₀ t]
    exact ⟨ht.2.1,ht.2.2.1,ht.2.2.2.2⟩
  exact assemble_schur_angular_chart A U c K ξ r l t₀ B N onto
    (original_angular_free_dimension B K N onto sq two) two field piv derivative zeroLine oldRows

set_option maxHeartbeats 900000 in
/-- Every nearby ordinary angle in the full pivot slice has a unique free
coordinate. At free coordinate zero the central time curve, both right
vectors and both left vectors agree exactly with the input germ. -/
theorem original_ordinary_free_angle_rows
    (A : P → X →L[ℝ] X →L[ℝ] H) (U : Set P) (openU : IsOpen U) (c : P) (hc : c∈U)
    (sA : ContDiffOn ℝ ∞ A U) (K : Submodule ℝ X) (ξ : ℝ → X) (r : ℝ → Fin 2 → X)
    (l : ℝ → Fin 2 → H) (t₀ : ℝ) (sq : finrank ℝ X=finrank ℝ H)
    (onto : Surjective ((rankQNormalBlock (A c (ξ t₀))).comp ((A c).comp K.subtypeL)))
    (reference : ∀ᶠ t in 𝓝 t₀,
      ContDiffAt ℝ ∞ ξ t ∧ (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧ finrank ℝ (A c (ξ t)).ker=2 ∧
      (∀ i,A c (ξ t) (r t i)=0) ∧ ∀ i x,⟪l t i,A c (ξ t) x⟫_ℝ=0) :
    let B := A c (ξ t₀)
    let N := (rankQNormalBlock B).comp ((A c).comp K.subtypeL)
    angularRowChart (Z := B.ker →L[ℝ] B.rangeᗮ) A U c K ξ r l t₀ N := by
  intro B N
  exact ordinary_rows_at_pivot A U openU c hc sA K ξ r l t₀ sq B N rfl rfl onto reference

end Rows

#print axioms original_full_angular_zero_chart
#print axioms original_angular_free_dimension
#print axioms original_ordinary_free_angle_rows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
