import CriticalEmbedding.SignedPencils.P03.MovingSchurGraphPullback
import CriticalEmbedding.SignedPencils.P03.DirectionReadingStrata

/-! # The two parallel square readings at the original marked kernel

A pair of independent square readings annihilating the graph of the original
kernel restricts to two independent readings on its fixed complement.
The derivative in the original parameters therefore supplies two full
kernel columns at the same material mark. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory

section Readings

variable {K H Z X : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def materialSquareSlot (M : MaterialCubicOperator Z X) (u : X) : StrongDual ℝ Z :=
  (M.flip u).flip u

def materialSquarePair (M : MaterialCubicOperator Z X) (u : Fin 2 → X) : Z →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i => materialSquareSlot M (u i)

theorem materialSquarePair_onto (M : MaterialCubicOperator Z X) (u : Fin 2 → X)
    (hi : LinearIndependent ℝ (fun i => (materialSquareSlot M (u i)).toLinearMap)) :
    Function.Surjective (materialSquarePair M u) := by
  have h : LinearIndependent ℝ (fun i z => materialSquareSlot M (u i) z) := hi.map' (LinearMap.ltoFun ℝ Z ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have hs := span_flip_eq_top_iff_linearIndependent.mpr h
  change span ℝ ((materialSquarePair M u).toLinearMap.range : Set (Fin 2 → ℝ)) = ⊤ at hs
  exact LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using hs)

private theorem complement_reading_onto {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (R : K × H →L[ℝ] A) (T : K →L[ℝ] H) (hr : Function.Surjective R)
    (hz : ∀ k : K, R (k,T k) = 0) :
    Function.Surjective (R.comp (ContinuousLinearMap.inr ℝ K H)) := by
  intro a
  obtain ⟨⟨k,h⟩,he⟩ := hr a
  refine ⟨h-T k,?_⟩
  change R (0,h-T k) = a
  calc R (0,h-T k) = R ((k,h)-(k,T k)) := by simp
       _ = R (k,h)-R (k,T k) := map_sub _ _ _
       _ = a := by rw [hz,he,sub_zero]

private theorem postcompose_onto {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (r : H →L[ℝ] A) (hr : Function.Surjective r) :
    Function.Surjective (ContinuousLinearMap.compL ℝ K H A r) := by
  obtain ⟨s,hs⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  intro f
  refine ⟨s.comp f,?_⟩
  ext1 x
  exact DFunLike.congr_fun hs (f x)

/-- At a zero of the two restrictions the derivative of the restrictions
in the kernel graph coordinates has the full dimension twice dim K. -/
theorem parallelSquare_graph_derivative_onto
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (j : (K × H) ≃L[ℝ] Z) (M : MaterialCubicOperator Z X) (u : Fin 2 → X)
    (T : Q → K →L[ℝ] H) (q : Q) (hT : DifferentiableAt ℝ T q)
    (ht : Function.Surjective (fderiv ℝ T q))
    (hi : LinearIndependent ℝ (fun i => (materialSquareSlot M (u i)).toLinearMap))
    (hz : ∀ k : K, ∀ i : Fin 2, M (j (k,T q k)) (u i) (u i) = 0) :
    Function.Surjective (fderiv ℝ (fun v =>
      (materialSquarePair M u).comp (j.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod (T v)))) q) := by
  let R := (materialSquarePair M u).comp j.toContinuousLinearMap
  let RK := R.comp (ContinuousLinearMap.inl ℝ K H)
  let RH := R.comp (ContinuousLinearMap.inr ℝ K H)
  let post := ContinuousLinearMap.compL ℝ K H (Fin 2 → ℝ) RH
  have hrH : Function.Surjective RH := complement_reading_onto R (T q)
    ((materialSquarePair_onto M u hi).comp j.surjective) (fun k => funext (hz k))
  have he (v : Q) : (materialSquarePair M u).comp
      (j.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod (T v))) = RK + post (T v) := by
    ext1 k
    change R (k,T v k) = R (k,0) + R (0,T v k)
    rw [← map_add]
    simp
  have hder : HasFDerivAt (fun v => RK + post (T v)) (post.comp (fderiv ℝ T q)) q := by
    simpa only [zero_add] using (hasFDerivAt_const (𝕜 := ℝ) RK q).fun_add (post.hasFDerivAt.comp q hT.hasFDerivAt)
  simp_rw [he]
  rw [hder.fderiv]
  exact (postcompose_onto RH hrH).comp ht

end Readings

section Election

variable {K H Z X S : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {p d : ℕ} (j : (K × H) ≃L[ℝ] Z)
  (M : S → MaterialCubicOperator Z X) (O : Set S) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (T : RealChartSpace p × S → K →L[ℝ] H) (hT : ContDiffOn ℝ ∞ T D)
  (ht : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1))

private abbrev PairSource (p : ℕ) (S X : Type*) := (RealChartSpace p × S) × (Fin 2 → X)

private def pairResidual (w : PairSource p S X) : K →L[ℝ] (Fin 2 → ℝ) :=
  (materialSquarePair (M w.1.2) w.2).comp (j.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod (T w.1)))

private def pairDomain : Set (PairSource p S X) := {w | w.1 ∈ D ∧ w.1.2 ∈ O}

include hO hD in
private theorem pairDomain_open : IsOpen (pairDomain (X := X) O D) :=
  (hD.preimage continuous_fst).inter (hO.preimage (continuous_snd.comp continuous_fst))

include hM hT in
private theorem pairResidual_smooth :
    ContDiffOn ℝ ∞ (pairResidual j M T) (pairDomain O D) := by
  let b := finBasis ℝ K
  let e := ((b.constr (M' := Fin 2 → ℝ) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let cols := fun (w : PairSource p S X) c => pairResidual j M T w (b c)
  have he : e ∘ cols = pairResidual j M T := by
    funext w
    have h : b.constr ℝ (cols w) = (pairResidual j M T w).toLinearMap := b.ext fun c => by simp [cols]
    exact congrArg (LinearMap.toContinuousLinearMap : (K →ₗ[ℝ] (Fin 2 → ℝ)) ≃ₗ[ℝ] (K →L[ℝ] (Fin 2 → ℝ))) h
  rw [← he]
  apply e.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro c
  apply contDiffOn_pi.mpr
  intro i
  have hs := hM.comp (contDiff_snd.comp contDiff_fst).contDiffOn (show MapsTo _ (pairDomain (X := X) O D) O from fun _ hw => hw.2)
  have hgraph := hT.comp contDiff_fst.contDiffOn (show MapsTo _ (pairDomain (X := X) O D) D from fun _ hw => hw.1)
  have hu : ContDiff ℝ ∞ (fun w : PairSource p S X => w.2 i) := (contDiff_apply ℝ (fun _ : Fin 2 => X) i).comp contDiff_snd
  exact ((hs.clm_apply (j.contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk (hgraph.clm_apply (contDiffOn_const (c := b c)))))).clm_apply hu.contDiffOn).clm_apply hu.contDiffOn

include hO hM hD hT ht in
/-- The same original parameter works for every mark. A full-dimensional
product of two immersed direction patches cannot consist of independent
pairs whose two square readings vanish on that marked kernel. -/
theorem ae_parallelSquare_original_kernelGraph
    (hcost : finrank ℝ S + 2*finrank ℝ X < 2*finrank ℝ K + 2*d) :
    ∀ᵐ q : RealChartSpace p, ∀ (U : Set (Fin 2 → RealChartSpace d))
      (φ : (Fin 2 → RealChartSpace d) → Fin 2 → X) (z : Fin 2 → RealChartSpace d),
      IsOpen U → z ∈ U → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ U, ∀ s ∈ O, (q,s) ∈ D →
        LinearIndependent ℝ (fun i => (materialSquareSlot (M s) (φ w i)).toLinearMap) →
        ¬ ∀ (k : K) (i : Fin 2), M s (originalGraphFrame j (T (q,s)) k) (φ w i) (φ w i) = 0 := by
  classical
  let A := PairSource p S X
  let F := pairResidual j M T
  let Ω := pairDomain (X := X) O D
  let bad : Set A := {w | w ∈ Ω ∧ F w = 0 ∧
    LinearIndependent ℝ (fun i => (materialSquareSlot (M w.1.2) (w.2 i)).toLinearMap)}
  have ho := pairDomain_open (X := X) O hO D hD
  have hf := pairResidual_smooth j M O hM D T hT
  have hb : bad ⊆ Ω ∩ F ⁻¹' {0} := fun _ h => ⟨h.1,h.2.1⟩
  have hdim : finrank ℝ (K →L[ℝ] (Fin 2 → ℝ)) = 2*finrank ℝ K := by
    let e : (K →ₗ[ℝ] (Fin 2 → ℝ)) ≃ₗ[ℝ] (K →L[ℝ] (Fin 2 → ℝ)) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,Module.finrank_linearMap]
    simp [mul_comm]
  have hr (w : A) (hw : w ∈ bad) : 2*finrank ℝ K ≤ finrank ℝ (fderiv ℝ F w).range := by
    rcases w with ⟨⟨q,s⟩,u⟩
    let ins := (ContinuousLinearMap.inl ℝ (RealChartSpace p × S) (Fin 2 → X)).comp
      (ContinuousLinearMap.inl ℝ (RealChartSpace p) S)
    have hins : ((ContinuousLinearMap.id ℝ (RealChartSpace p)).prod (0 : RealChartSpace p →L[ℝ] S)).prod
        (0 : RealChartSpace p →L[ℝ] (Fin 2 → X)) = ins :=
      ContinuousLinearMap.ext fun v => by simp [ins]
    have hslice : HasFDerivAt (fun v : RealChartSpace p => ((v,s),u)) ins q := by
      simpa only [hins] using ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const (𝕜 := ℝ) s q)).prodMk (hasFDerivAt_const (𝕜 := ℝ) u q)
    have hdiff := ((hf.contDiffAt (ho.mem_nhds hw.1)).differentiableAt (by simp)).hasFDerivAt
    have hd := (hdiff.comp q hslice).fderiv
    have hTq : DifferentiableAt ℝ (fun v => T (v,s)) q :=
      ((hT.contDiffAt (hD.mem_nhds hw.1.1)).differentiableAt (by simp)).comp q
        (differentiableAt_id.prodMk (differentiableAt_const s))
    have hfull := parallelSquare_graph_derivative_onto j (M s) u (fun v => T (v,s)) q hTq
      (ht (q,s) hw.1.1) hw.2.2 (fun k i => congrFun (DFunLike.congr_fun hw.2.1 k) i)
    have hres : Function.Surjective ((fderiv ℝ F ((q,s),u)).comp ins) := by
      rw [← hd]
      exact hfull
    have hsur : Function.Surjective (fderiv ℝ F ((q,s),u)) :=
      fun x => by obtain ⟨v,hv⟩ := hres x; exact ⟨ins v,hv⟩
    rw [LinearMap.range_eq_top.mpr hsur,finrank_top,hdim]
  let proj := fun w : A => (w.1.1,w.2)
  obtain ⟨I,m,V,g,hI,hg,hcov⟩ := projected_zero_set_rank_countable_charts Ω ho F hf bad hb
    (2*finrank ℝ K) hr proj ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
  letI : Countable I := hI.to_subtype
  have hsrc : finrank ℝ A = p+finrank ℝ S+2*finrank ℝ X := by
    simp [A,PairSource,RealChartSpace,Module.finrank_prod,Module.finrank_pi_fintype,Finset.sum_const]
  have hbound (i : I) : m i < p+2*d := by
    have h := (hg i).2.2
    rw [hsrc] at h
    omega
  have hall := ae_directionTupleFiberRegular m V (fun i y => (g i y).1) (fun i y => (g i y).2)
    hbound (fun i => (hg i).2.1.fst.differentiableOn (by simp)) (fun i => (hg i).2.1.snd.differentiableOn (by simp))
  filter_upwards [hall] with q hq
  intro U φ z hU hz hφ hi
  obtain ⟨w,hw,hmiss⟩ := hq U φ z hU hz hφ hi
  refine ⟨w,hw,?_⟩
  intro s hs hD' hind hzero
  have hB : ((q,s),φ w) ∈ bad := by
    refine ⟨⟨hD',hs⟩,?_,hind⟩
    ext1 k
    exact funext (hzero k)
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp (hcov ⟨((q,s),φ w),hB,rfl⟩)
  exact hmiss i y hy (congrArg Prod.fst he) (congrArg Prod.snd he)

end Election

end CriticalEmbedding.SignedPencils.P03
