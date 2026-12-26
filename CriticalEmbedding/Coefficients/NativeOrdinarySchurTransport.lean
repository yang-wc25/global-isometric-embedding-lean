import CriticalEmbedding.SignedPencils.P04.MovingOrdinaryHost

/-! Schur transport for the ordinary material pencil.  These constructions
keep the reference angular slice and both complete reference row functions.
They are used by the original material opening without depending on its
Gaussian election or spectral reserve. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Pencil

variable {E X H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Correct the angular coordinate of the moving material pencil.
The same Schur matrix is retained for all angular arguments in the
reference chart, including directions outside the defect locus. -/
theorem original_moving_schur_chart
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (z₀ : E) (mem : z₀∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K : Submodule ℝ X)
    (onto : Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp K.subtypeL))) :
    let B := A z₀ ξ
    ∃ θ : E × K → K,(fun a => θ (z₀,a)) =ᶠ[𝓝 0] id ∧
      ∀ᶠ z in 𝓝 (z₀,(0:K)),
        let C := A z.1 (ξ+(θ z:X))
        let C₀ := A z₀ (ξ+(z.2:X))
        z.1∈U ∧ ContDiffAt ℝ ∞ θ z ∧ (fderiv ℝ (fun a => θ (z.1,a)) z.2).IsInvertible ∧
        (rankQBlockA B C).IsInvertible ∧ (rankQBlockA B C₀).IsInvertible ∧
        rankQSchur B C=rankQSchur B C₀ ∧ finrank ℝ C.ker=finrank ℝ C₀.ker := by
  intro B
  let o := (z₀,(0:K))
  let op (z : E × K) := A z.1 (ξ+(z.2:X))
  let S : E × K → (B.ker →L[ℝ] B.rangeᗮ) := fun z => rankQSchur B (op z)
  have atBase : op o=B := by simp [op,o,B]
  have domain : ∀ᶠ z : (E×K) in 𝓝 o,z.1∈U :=
    (continuous_fst.tendsto o).eventually (opened.mem_nhds mem)
  have so : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ op z := domain.mono fun z hz =>
    ((smooth.contDiffAt (opened.mem_nhds hz)).comp z contDiffAt_fst).clm_apply
      (contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp z contDiffAt_snd))
  have pi : ∀ᶠ z in 𝓝 o,(rankQBlockA B (op z)).IsInvertible := by
    have hop : Tendsto op (𝓝 o) (𝓝 B) := by
      simpa only [atBase] using so.self_of_nhds.continuousAt.tendsto
    exact hop.eventually (rankQBlockA_eventually_isInvertible B)
  have ss : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ S z :=
    (so.and pi).mono fun z h => (rankQSchur_contDiffAt B (op z) h.2).comp z h.1
  let v := (A z₀).comp K.subtypeL
  have add (a : K) : op (z₀,0+a)=B+v a := by simp [op,B,v]
  have hd : HasFDerivAt (fun a : K => S (z₀,0+a)) ((rankQNormalBlock B).comp v) 0 := by
    simpa only [S,add] using rankQSchur_hasFDerivAt_add_packet B v
  obtain ⟨θ,here,move⟩ := exists_smooth_schur_level_identification (A := B.ker →L[ℝ] B.rangeᗮ)
    S z₀ 0 ((rankQNormalBlock B).comp v) onto ss hd
  have center : θ (z₀,(0:K))=0 := here.self_of_nhds
  have toNew : Tendsto (fun z : E×K => (z.1,θ z)) (𝓝 o) (𝓝 o) := by
    have hcomp : ContinuousAt (fun z : E×K => (z.1,θ z)) o :=
      continuousAt_fst.prodMk move.self_of_nhds.1.continuousAt
    simpa only [o,center] using hcomp.tendsto
  have toOld : Tendsto (fun z : E×K => (z₀,z.2)) (𝓝 o) (𝓝 o) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  refine ⟨θ,here,?_⟩
  filter_upwards [domain,move,toNew.eventually pi,toOld.eventually pi] with z hz solved fresh old
  have exactSchur : rankQSchur B (op (z.1,θ z))=rankQSchur B (op (z₀,z.2)) := solved.2.1
  have left := (rankQSchurKernelEquiv B (op (z.1,θ z)) fresh).finrank_eq
  have right := (rankQSchurKernelEquiv B (op (z₀,z.2)) old).finrank_eq
  refine ⟨hz,solved.1,solved.2.2,fresh,old,exactSchur,?_⟩
  change finrank ℝ (op (z.1,θ z)).ker=finrank ℝ (op (z₀,z.2)).ker
  rw [←left,←right,exactSchur]

theorem original_signed_moving_schur_chart {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (c : E) (hc : c∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K R : Submodule ℝ X) (inside : R≤K)
    (narrow : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp R.subtypeL)))
    (pair : H →L[ℝ] S →L[ℝ] ℝ) (σ₀ : S) (sign : ℝ)
    (positive : 0<sign*pair (A c ξ ξ) σ₀) :
    ∃ θ : E × K → K,(fun a => θ (c,a)) =ᶠ[𝓝 0] id ∧
      ∀ᶠ t : (E × K) × S in 𝓝 ((c,(0:K)),σ₀),
        let v := ξ+(θ t.1:X)
        let w := ξ+(t.1.2:X)
        t.1.1∈U ∧ ContDiffAt ℝ ∞ θ t.1 ∧ (fderiv ℝ (fun a => θ (t.1.1,a)) t.1.2).IsInvertible ∧
        finrank ℝ (A t.1.1 v).ker=finrank ℝ (A c w).ker ∧ 0<sign*pair (A t.1.1 v v) t.2 := by
  have wide : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp K.subtypeL)) := by
    intro y
    obtain ⟨r,hr⟩ := narrow y
    exact ⟨⟨(r:X),inside r.property⟩,hr⟩
  obtain ⟨angle,fixed,vary⟩ := original_moving_schur_chart A U opened c hc smooth ξ K wide
  let z₀ : (E × K) × S := ((c,0),σ₀)
  let direction (t : E × K) := ξ+(angle t:X)
  let signed (t : (E × K) × S) := sign*pair (A t.1.1 (direction t.1) (direction t.1)) t.2
  have ξ₀ : direction (c,0)=ξ := by
    have h : angle (c,0)=0 := fixed.self_of_nhds
    simp [direction,h]
  have start : 0<signed z₀ := by
    change 0<sign*pair (A c (direction (c,0)) (direction (c,0))) σ₀
    rw [ξ₀]
    exact positive
  have sdir : ContinuousAt direction (c,0) :=
    continuousAt_const.add (K.subtypeL.continuous.continuousAt.comp vary.self_of_nhds.2.1.continuousAt)
  have first : ContinuousAt (fun t : (E × K) × S => A t.1.1) z₀ :=
    (smooth.continuousOn.continuousAt (opened.mem_nhds hc)).comp (continuousAt_fst.comp continuousAt_fst)
  have dir : ContinuousAt (fun t : (E × K) × S => direction t.1) z₀ :=
    sdir.comp (f := fun t : (E × K) × S => t.1) (x := z₀) continuousAt_fst
  have cs : ContinuousAt signed z₀ :=
    continuousAt_const.mul ((pair.continuous.continuousAt.comp ((first.clm_apply dir).clm_apply dir)).clm_apply continuousAt_snd)
  refine ⟨angle,fixed,?_⟩
  filter_upwards [(continuous_fst.tendsto z₀).eventually vary,cs.eventually (Ioi_mem_nhds start)] with t ht hs
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.2.2.2,hs⟩

theorem contDiffOn_clm_of_eval {E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E} (A : E → X →L[ℝ] Y)
    (heval : ∀ x : X, ContDiffOn ℝ ∞ (fun p => A p x) U) :
    ContDiffOn ℝ ∞ A U := by
  let b := Module.finBasis ℝ X
  have eq : A = fun p => ∑ i, (b.coord i).toContinuousLinearMap.smulRight (A p (b i)) := by
    funext p; ext x
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  rw [eq]
  refine ContDiffOn.sum fun i _ => ?_
  let L : Y →L[ℝ] (X →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ X Y (b.coord i).toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn (heval (b i))

theorem contDiffOn_bilinear_of_eval {E X H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set E} (A : E → X →L[ℝ] X →L[ℝ] H)
    (heval : ∀ u v : X, ContDiffOn ℝ ∞ (fun p => A p u v) U) :
    ContDiffOn ℝ ∞ A U :=
  contDiffOn_clm_of_eval A fun u => contDiffOn_clm_of_eval (fun p => A p u) (fun v => heval u v)

theorem original_signed_moving_schur_chart_of_eval {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (c : E) (hc : c∈U) (heval : ∀ u v : X, ContDiffOn ℝ ∞ (fun p => A p u v) U)
    (ξ : X) (K R : Submodule ℝ X) (inside : R≤K)
    (narrow : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp R.subtypeL)))
    (pair : H →L[ℝ] S →L[ℝ] ℝ) (σ₀ : S) (sign : ℝ)
    (positive : 0<sign*pair (A c ξ ξ) σ₀) :
    ∃ θ : E × K → K,(fun a => θ (c,a)) =ᶠ[𝓝 0] id ∧
      ∀ᶠ t : (E × K) × S in 𝓝 ((c,(0:K)),σ₀),
        let v := ξ+(θ t.1:X)
        let w := ξ+(t.1.2:X)
        t.1.1∈U ∧ ContDiffAt ℝ ∞ θ t.1 ∧ (fderiv ℝ (fun a => θ (t.1.1,a)) t.1.2).IsInvertible ∧
        finrank ℝ (A t.1.1 v).ker=finrank ℝ (A c w).ker ∧ 0<sign*pair (A t.1.1 v v) t.2 :=
  original_signed_moving_schur_chart A U opened c hc (contDiffOn_bilinear_of_eval A heval)
    ξ K R inside narrow pair σ₀ sign positive

end Pencil

section Rows
variable {X H E T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- For an actual left null vector the graph row is recovered from
its orthogonal projection onto the reference cokernel. -/
theorem original_cokernel_graph_recovers (B C : X →L[ℝ] H)
    (pivot : (rankQBlockA B C).IsInvertible) (l : H) (null : ∀ v,⟪l,C v⟫_ℝ=0) :
    schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l)=l := by
  apply (InnerProductSpace.toDual ℝ H).injective
  ext y
  change ⟪schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l),y⟫_ℝ=⟪l,y⟫_ℝ
  rw [schurCokernelGraph_inner,B.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right]
  let x := rankQRangeSection B ((rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y))
  have zero : B.range.orthogonalProjectionOnto (y-C x)=0 := by
    rw [map_sub]
    change B.range.orthogonalProjectionOnto y-(rankQBlockA B C)
      ((rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y))=0
    rw [pivot.self_apply_inverse,sub_self]
  have mem : y-C x∈B.rangeᗮ := (B.range.orthogonalProjectionOnto_eq_zero_iff).mp zero
  have eq : (schurCokernelProjection B C y:H)=y-C x := by
    calc
      _ = (B.rangeᗮ.orthogonalProjectionOnto (y-C x):H) := by rw [map_sub]; rfl
      _ = _ := congrArg Subtype.val (B.rangeᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y-C x,mem⟩)
  rw [eq,inner_sub_right,null,sub_zero]

/-- Equal Schur residuals transfer both row equations and reproduce
the precise old row on its own slice, for any common pivot. -/
theorem original_schur_pair_transport (B C C' : X →L[ℝ] H)
    (old : (rankQBlockA B C).IsInvertible) (fresh : (rankQBlockA B C').IsInvertible)
    (same : rankQSchur B C'=rankQSchur B C) (r : X) (l : H)
    (right : C r=0) (left : ∀ v,⟪l,C v⟫_ℝ=0) :
    let kr := rankQKernelProjection B r
    let kl := B.rangeᗮ.orthogonalProjectionOnto l
    rankQKernelGraph B C kr=r ∧ schurCokernelGraph B C kl=l ∧
      C' (rankQKernelGraph B C' kr)=0 ∧ ∀ v,⟪schurCokernelGraph B C' kl,C' v⟫_ℝ=0 := by
  intro kr kl
  have rr := rankQKernelGraph_projection_of_mem_ker B C old r right
  have ll := original_cokernel_graph_recovers B C old l left
  refine ⟨rr,ll,?_,?_⟩
  · apply (rankQKernelGraph_mem_ker_iff B C' fresh kr).mpr
    rw [same]
    apply (rankQKernelGraph_mem_ker_iff B C old kr).mp
    change C (rankQKernelGraph B C (rankQKernelProjection B r))=0
    rwa [rr]
  · intro v
    calc
      _ = ⟪kl,rankQSchur B C' (rankQKernelProjection B v)⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C' fresh]
      _ = ⟪kl,rankQSchur B C (rankQKernelProjection B v)⟫_ℝ := by rw [same]
      _ = ⟪schurCokernelGraph B C kl,C v⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C old]
      _ = 0 := by rw [ll]; exact left v

/-- Start with the two entire reference functions along time. The
material and angular variations enter the same smooth graph. Smooth
input curves may have any number of reference time parameters. -/
theorem transport_original_ordinary_rows (A : E → X →L[ℝ] X →L[ℝ] H)
    (U : Set E) (opened : IsOpen U) (z₀ : E) (inU : z₀∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K : Submodule ℝ X)
    (onto : Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp K.subtypeL)))
    (time : T) (displ : T → K) (r : T → Fin 2 → X) (l : T → Fin 2 → H) (atTime : displ time=0)
    (curve : ∀ᶠ t in 𝓝 time,ContDiffAt ℝ ∞ displ t ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧ (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,A z₀ (ξ+(displ t:X)) (r t i)=0) ∧
      ∀ i v,⟪l t i,A z₀ (ξ+(displ t:X)) v⟫_ℝ=0) :
    ∃ (δ : E×T → K) (right : E×T → Fin 2 → X) (left : E×T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time,δ (z₀,t)=displ t ∧ right (z₀,t)=r t ∧ left (z₀,t)=l t) ∧
      ∀ᶠ z in 𝓝 (z₀,time),
        let B := A z.1 (ξ+(δ z:X))
        z.1∈U ∧ ContDiffAt ℝ ∞ δ z ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => right w i) z) ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => left w i) z) ∧
          (∀ i,B (right z i)=0) ∧ (∀ i v,⟪left z i,B v⟫_ℝ=0) ∧
          finrank ℝ B.ker=finrank ℝ (A z₀ (ξ+(displ z.2:X))).ker := by
  let B := A z₀ ξ
  obtain ⟨θ,fix,«near»⟩ := original_moving_schur_chart A U opened z₀ inU smooth ξ K onto
  let argument (z : E×T) := (z.1,displ z.2)
  let δ (z : E×T) := θ (argument z)
  let C (z : E×T) := A z.1 (ξ+(δ z:X))
  let C₀ (t : T) := A z₀ (ξ+(displ t:X))
  let right (z : E×T) (i : Fin 2) := rankQKernelGraph B (C z) (rankQKernelProjection B (r z.2 i))
  let left (z : E×T) (i : Fin 2) := schurCokernelGraph B (C z) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
  have src : Tendsto argument (𝓝 (z₀,time)) (𝓝 (z₀,(0:K))) := by
    have dcont : ContinuousAt (fun w : E×T => displ w.2) (z₀,time) :=
      curve.self_of_nhds.1.continuousAt.comp continuousAt_snd
    have ac : ContinuousAt argument (z₀,time) := continuousAt_fst.prodMk dcont
    have atBase : argument (z₀,time)=(z₀,(0:K)) := Prod.ext rfl atTime
    simpa only [atBase] using ac.tendsto
  have hlocal := src.eventually «near»
  have hcurve := (continuous_snd.tendsto (z₀,time)).eventually curve
  have hdata : ∀ᶠ z : (E×T) in 𝓝 (z₀,time),
      ∀ i,rankQKernelGraph B (C₀ z.2) (rankQKernelProjection B (r z.2 i))=r z.2 i ∧
        schurCokernelGraph B (C₀ z.2) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))=l z.2 i ∧
        C z (right z i)=0 ∧ ∀ v,⟪left z i,C z v⟫_ℝ=0 := by
    filter_upwards [hlocal,hcurve] with z hz hc
    have row (i : Fin 2) := original_schur_pair_transport B (C₀ z.2) (C z)
      hz.2.2.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.1 (r z.2 i) (l z.2 i) (hc.2.2.2.1 i) (hc.2.2.2.2 i)
    exact row
  refine ⟨δ,right,left,?_,?_⟩
  · have line := (continuous_const.prodMk continuous_id :
        Continuous (fun t : T => (z₀,t))).continuousAt (x := time)
    have fixed : ∀ᶠ t in 𝓝 time,θ (z₀,displ t)=displ t := by
      exact curve.self_of_nhds.1.continuousAt.tendsto.eventually
        (show ∀ᶠ a in 𝓝 (displ time),θ (z₀,a)=a from atTime.symm ▸ fix)
    filter_upwards [fixed,line.tendsto.eventually hdata] with t ht rows
    have eq : C (z₀,t)=C₀ t := congrArg (fun a : K => A z₀ (ξ+(a:X))) ht
    refine ⟨ht,funext (fun i => ?_),funext (fun i => ?_)⟩
    · change rankQKernelGraph B (C (z₀,t)) _=r t i
      rw [eq]
      exact (rows i).1
    · change schurCokernelGraph B (C (z₀,t)) _=l t i
      rw [eq]
      exact (rows i).2.1
  · filter_upwards [hlocal,hcurve,hdata] with z hz hc rows
    have sd : ContDiffAt ℝ ∞ δ z := hz.2.1.comp z
      (contDiffAt_fst.prodMk (hc.1.comp z contDiffAt_snd))
    have sc : ContDiffAt ℝ ∞ C z := ((smooth.contDiffAt (opened.mem_nhds hz.1)).comp z contDiffAt_fst).clm_apply
      (contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp z sd))
    have smoothR (i : Fin 2) : ContDiffAt ℝ ∞ (fun w : E×T => r w.2 i) z := by
      have hr : ContDiffAt ℝ ∞ (fun t => r t i) z.2 := hc.2.1 i
      exact hr.comp z contDiffAt_snd
    have smoothL (i : Fin 2) : ContDiffAt ℝ ∞ (fun w : E×T => l w.2 i) z := by
      have hl : ContDiffAt ℝ ∞ (fun t => l t i) z.2 := hc.2.2.1 i
      exact hl.comp z contDiffAt_snd
    have lifts (i : Fin 2) := schur_lifted_pair_smooth B C
      (fun z : E×T => B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
      (fun z : E×T => rankQKernelProjection B (r z.2 i)) z sc
      (B.rangeᗮ.orthogonalProjectionOnto.contDiff.contDiffAt.comp z (smoothL i))
      ((rankQKernelProjection B).contDiff.contDiffAt.comp z (smoothR i)) hz.2.2.2.1
    exact ⟨hz.1,sd,fun i => (lifts i).1,fun i => (lifts i).2,fun i => (rows i).2.2.1,
      fun i => (rows i).2.2.2,hz.2.2.2.2.2.2⟩

/-- Transport rows in an arbitrary presentation of the right kernel and
left pairings. The coordinate space may vary with the base point. -/
theorem transport_original_presented_rows {Y : E → Type*}
    [∀ p, AddCommGroup (Y p)] [∀ p, Module ℝ (Y p)]
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (c : E) (hc : c ∈ U) (smooth : ContDiffOn ℝ ∞ A U)
    (K : Submodule ℝ X) (u : X) (time : T) (ψ : T → K)
    (r : T → Fin 2 → X) (l : T → Fin 2 → H)
    (normal : Surjective ((rankQNormalBlock (A c (u + (ψ time : X)))).comp ((A c).comp K.subtypeL)))
    (R : ∀ p, p ∈ U → X → Submodule ℝ X) (cot : ∀ p, p ∈ U → X ≃ₗ[ℝ] Y p)
    (polar : ∀ p, p ∈ U → X → Y p → H → ℝ)
    (ker : ∀ p (h : p ∈ U) ξ, (A p ξ).ker = R p h ξ)
    (pair : ∀ p (h : p ∈ U) ξ v z, ⟪z, A p ξ v⟫_ℝ = polar p h ξ (cot p h v) z)
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u + (ψ t : X)
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, cot c hc (r t i) ∈ (R c hc ξ).map (cot c hc).toLinearMap) ∧
      ∀ i η, polar c hc ξ η (l t i) = 0) :
    ∃ (angle : E × T → X) (right : E × T → Fin 2 → X) (left : E × T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time, angle (c,t) = u + (ψ t : X) ∧ right (c,t) = r t ∧ left (c,t) = l t) ∧
      ∀ᶠ y in 𝓝 (c,time), ∃ h : y.1 ∈ U,
        ContDiffAt ℝ ∞ angle y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
        finrank ℝ (R y.1 h (angle y)) = finrank ℝ (R c hc (u + (ψ y.2 : X))) ∧
        (∀ i, right y i ∈ R y.1 h (angle y)) ∧
        (∀ i, cot y.1 h (right y i) ∈ (R y.1 h (angle y)).map (cot y.1 h).toLinearMap) ∧
        ∀ i η, polar y.1 h (angle y) η (left y i) = 0 := by
  let ξ (t : T) := u + (ψ t : X)
  let inc (t : T) := ψ t - ψ time
  have eq (t : T) : ξ time + (inc t : X) = ξ t := by
    change (u + (ψ time : X)) + ((ψ t - ψ time : K) : X) = u + (ψ t : X)
    rw [Submodule.coe_sub]
    abel
  have reference : ∀ᶠ t in 𝓝 time, ContDiffAt ℝ ∞ inc t ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, A c (ξ time + (inc t : X)) (r t i) = 0) ∧
      ∀ i v, ⟪l t i, A c (ξ time + (inc t : X)) v⟫_ℝ = 0 := by
    filter_upwards [ref] with t h
    rw [eq]
    refine ⟨h.1.sub contDiffAt_const, h.2.1, h.2.2.1, ?_, ?_⟩
    · intro i
      obtain ⟨v, hv, ev⟩ := h.2.2.2.1 i
      have e : v = r t i := (cot c hc).injective ev
      change r t i ∈ (A c (ξ t)).ker
      rw [ker c hc (ξ t), ← e]
      exact hv
    · intro i v
      rw [pair c hc (ξ t) v (l t i)]
      exact h.2.2.2.2 i (cot c hc v)
  obtain ⟨χ, rights, lefts, fixed, vary⟩ :=
    transport_original_ordinary_rows A U opened c hc smooth (ξ time) K normal
      time inc r l (sub_self _) reference
  let dir (y : E × T) := ξ time + (χ y : X)
  refine ⟨dir, rights, lefts, ?_, ?_⟩
  · filter_upwards [fixed] with t h
    exact ⟨(congrArg (fun a : K => ξ time + (a : X)) h.1).trans (eq t), h.2⟩
  · filter_upwards [vary] with y h
    obtain ⟨hy, hχ, hr, hl, rz, lz, dim⟩ := h
    have member (i : Fin 2) : rights y i ∈ R y.1 hy (dir y) := by
      rw [← ker y.1 hy (dir y)]
      exact rz i
    refine ⟨hy, contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp y hχ), hr, hl,
      ?_, member, fun i => ⟨_, member i, rfl⟩, ?_⟩
    · rw [← ker y.1 hy (dir y), ← ker c hc (u + (ψ y.2 : X))]
      rw [eq y.2] at dim
      exact dim
    · intro i η
      obtain ⟨v, rfl⟩ := (cot y.1 hy).surjective η
      exact (pair y.1 hy (dir y) v (lefts y i)).symm.trans (lz i v)

theorem transport_original_presented_rows_of_eval {Y : E → Type*}
    [∀ p, AddCommGroup (Y p)] [∀ p, Module ℝ (Y p)]
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (c : E) (hc : c ∈ U) (heval : ∀ u v : X, ContDiffOn ℝ ∞ (fun p => A p u v) U)
    (K : Submodule ℝ X) (u : X) (time : T) (ψ : T → K)
    (r : T → Fin 2 → X) (l : T → Fin 2 → H)
    (normal : Surjective ((rankQNormalBlock (A c (u + (ψ time : X)))).comp ((A c).comp K.subtypeL)))
    (R : ∀ p, p ∈ U → X → Submodule ℝ X) (cot : ∀ p, p ∈ U → X ≃ₗ[ℝ] Y p)
    (polar : ∀ p, p ∈ U → X → Y p → H → ℝ)
    (ker : ∀ p (h : p ∈ U) ξ, (A p ξ).ker = R p h ξ)
    (pair : ∀ p (h : p ∈ U) ξ v z, ⟪z, A p ξ v⟫_ℝ = polar p h ξ (cot p h v) z)
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u + (ψ t : X)
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, cot c hc (r t i) ∈ (R c hc ξ).map (cot c hc).toLinearMap) ∧
      ∀ i η, polar c hc ξ η (l t i) = 0) :
    ∃ (angle : E × T → X) (right : E × T → Fin 2 → X) (left : E × T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time, angle (c,t) = u + (ψ t : X) ∧ right (c,t) = r t ∧ left (c,t) = l t) ∧
      ∀ᶠ y in 𝓝 (c,time), ∃ h : y.1 ∈ U,
        ContDiffAt ℝ ∞ angle y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
        finrank ℝ (R y.1 h (angle y)) = finrank ℝ (R c hc (u + (ψ y.2 : X))) ∧
        (∀ i, right y i ∈ R y.1 h (angle y)) ∧
        (∀ i, cot y.1 h (right y i) ∈ (R y.1 h (angle y)).map (cot y.1 h).toLinearMap) ∧
        ∀ i η, polar y.1 h (angle y) η (left y i) = 0 :=
  transport_original_presented_rows A U opened c hc (contDiffOn_bilinear_of_eval A heval)
    K u time ψ r l normal R cot polar ker pair ref

end Rows

#print axioms contDiffOn_clm_of_eval
#print axioms contDiffOn_bilinear_of_eval
#print axioms original_signed_moving_schur_chart_of_eval
#print axioms transport_original_presented_rows_of_eval

#print axioms original_moving_schur_chart
#print axioms original_signed_moving_schur_chart
#print axioms original_cokernel_graph_recovers
#print axioms original_schur_pair_transport
#print axioms transport_original_ordinary_rows
#print axioms transport_original_presented_rows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
