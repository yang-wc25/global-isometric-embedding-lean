import CriticalEmbedding.SignedPencils.P03.DirectionTupleElection
import CriticalEmbedding.SignedPencils.P03.CubicGoodSheetOpen

/-! # Positive-dimensional fibers of eligible real direction tuples

Continue the two entire kernel bases at each chosen direction on their
exact-nullity loci. The joint independence tests remain open on the
product. On an immersed real constant-corank branch this gives a
nonempty open parameter set of dimension G*d in the fixed-kernel fiber.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module SignedPencilScratch
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

local instance directionTupleNeighborhoodHeldFormsAddCommGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

private def tupleReadingCoordinates :
    X →L[ℝ] X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ W) :=
  let B : X →ₗ[ℝ] X →ₗ[ℝ] Module.Dual ℝ W := LinearMap.lflip.toLinearMap.comp W.subtype.flip
  let A := B.compr₂ (cubicKernelCoordinatesEquiv (Module.Dual ℝ W)).toLinearMap
  ((LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] CubicKernelCoordinates (Module.Dual ℝ W)) ≃ₗ[ℝ]
    (X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ W))).toLinearMap.comp A).toContinuousLinearMap

/-- Independence at one tuple persists on the entire nearby locus
where the same right and left nullities are retained. -/
theorem projective_tuple_independence_persists {G r : ℕ} (u : Fin G → X)
    (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (hL : LinearIndependent ℝ (fun k : Fin G × Fin r => (L k.1 k.2 : C.ker)))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => materialDirectionReading W (u k.1) (R k.1 k.2))) :
    ∀ᶠ y in 𝓝 u,
      (∀ i, finrank ℝ (leftAt W C (y i)) = finrank ℝ (leftAt W C (u i))) →
      (∀ i, finrank ℝ (rightAt W C (y i)) = finrank ℝ (rightAt W C (u i))) →
      ∃ (L' : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (y i)))
        (R' : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (y i))),
        LinearIndependent ℝ (fun k : Fin G × Fin r => (L' k.1 k.2 : C.ker)) ∧
        LinearIndependent ℝ (fun k : Fin G × Fin r => materialDirectionReading W (y k.1) (R' k.1 k.2)) := by
  classical
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let el := cubicKernelCoordinatesEquiv C.ker
  let er := cubicKernelCoordinatesEquiv X
  let ew := cubicKernelCoordinatesEquiv (Module.Dual ℝ W)
  choose q hq hqs hqmem using fun i =>
    exists_cubic_kernel_basis_sections (kernelForm W C).flip (u i) (L i)
  choose v hv hvs hvmem using fun i =>
    exists_cubic_kernel_basis_sections (rightKernelFamily W C) (u i) (R i)
  let left := fun (y : Fin G → X) (k : Fin G × Fin r) => q k.1 (y k.1) k.2
  let right := fun (y : Fin G → X) (k : Fin G × Fin r) =>
    tupleReadingCoordinates W (y k.1) (er.symm (v k.1 (y k.1) k.2))
  have hlc : ContinuousAt left u := by
    apply continuousAt_pi.mpr
    intro k
    exact (hqs k.1 k.2).continuousAt.comp
      (f := fun y : Fin G → X => y k.1) (x := u) (continuous_apply k.1).continuousAt
  have hrc : ContinuousAt right u := by
    apply continuousAt_pi.mpr
    intro k
    have hc : ContinuousAt (fun y : Fin G → X => v k.1 (y k.1) k.2) u :=
      (hvs k.1 k.2).continuousAt.comp
        (f := fun y : Fin G → X => y k.1) (x := u) (continuous_apply k.1).continuousAt
    exact ((tupleReadingCoordinates W).continuous.continuousAt.comp
      (f := fun y : Fin G → X => y k.1) (x := u)
      (continuous_apply k.1).continuousAt).clm_apply
        (er.symm.toContinuousLinearEquiv.continuous.continuousAt.comp (x := u) hc)
  have hl0 : LinearIndependent ℝ (left u) := by
    have he : left u = fun k : Fin G × Fin r => el (L k.1 k.2:C.ker) := funext fun k => hq k.1 k.2
    rw [he]
    exact hL.map' el.toLinearMap (LinearMap.ker_eq_bot.mpr el.injective)
  have hr0 : LinearIndependent ℝ (right u) := by
    have he : right u = fun k : Fin G × Fin r => ew (materialDirectionReading W (u k.1) (R k.1 k.2)) := by
      funext k
      change tupleReadingCoordinates W (u k.1) (er.symm (v k.1 (u k.1) k.2)) = _
      rw [hv]
      change tupleReadingCoordinates W (u k.1) (er.symm (er (R k.1 k.2:X))) = _
      rw [er.symm_apply_apply]
      rfl
    rw [he]
    exact hR.map' ew.toLinearMap (LinearMap.ker_eq_bot.mpr ew.injective)
  have hpiv : ∀ᶠ y in 𝓝 u, ∀ i,
      (finrank ℝ (leftAt W C (y i)) = finrank ℝ (leftAt W C (u i)) →
        ∃ b : Basis (Fin r) ℝ (leftAt W C (y i)), ∀ j,(b j:C.ker)=el.symm (q i (y i) j)) ∧
      (finrank ℝ (rightAt W C (y i)) = finrank ℝ (rightAt W C (u i)) →
        ∃ b : Basis (Fin r) ℝ (rightAt W C (y i)), ∀ j,(b j:X)=er.symm (v i (y i) j)) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.tendsto.eventually ((hqmem i).and (hvmem i))
  filter_upwards [hpiv,hlc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hl0),
    hrc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hr0)] with y hy hyl hyr
  intro hl hr
  choose L' hL' using fun i => (hy i).1 (hl i)
  choose R' hR' using fun i => (hy i).2 (hr i)
  refine ⟨L',R',LinearIndependent.of_comp el.toLinearMap ?_,LinearIndependent.of_comp ew.toLinearMap ?_⟩
  · have he : (fun k : Fin G × Fin r => el (L' k.1 k.2:C.ker)) = left y := by
      funext k
      rw [hL',el.apply_symm_apply]
    change LinearIndependent ℝ (fun k : Fin G × Fin r => el (L' k.1 k.2 : C.ker))
    rw [he]
    exact hyl
  · have he : (fun k : Fin G × Fin r => ew (materialDirectionReading W (y k.1) (R' k.1 k.2))) = right y := by
      funext k
      rw [hR']
      rfl
    change LinearIndependent ℝ (fun k : Fin G × Fin r =>
      ew (materialDirectionReading W (y k.1) (R' k.1 k.2)))
    rw [he]
    exact hyr

/-- A nonempty open subset of the full product of direction parameters
consists of eligible tuples at the same original material kernel. -/
theorem exists_open_independent_projective_direction_tuples
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (J R : ℕ) (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    {d r : ℕ} (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U) (hi : ∀ z ∈ U,Function.Injective (fderiv ℝ φ z))
    (ell : StrongDual ℝ X) (hn : ∀ z ∈ U,ell (φ z)=1) (hlevel : ∀ z ∈ U,finrank ℝ (rightAt W C (φ z))=r)
    (G : ℕ) (hleft : r*G+finrank ℝ X < d+R) (hright : r*G+J < d) :
    ∃ O : Set (Fin G → RealChartSpace d), IsOpen O ∧ O.Nonempty ∧
      finrank ℝ (Fin G → RealChartSpace d) = G*d ∧
      ∀ z ∈ O, (∀ i,z i ∈ U) ∧
        Function.Injective (fderiv ℝ (fun y : Fin G → RealChartSpace d => fun i => φ (y i)) z) ∧
        ∃ (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (φ (z i))))
          (B : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (φ (z i)))),
          LinearIndependent ℝ (fun k : Fin G × Fin r => (L k.1 k.2 : C.ker)) ∧
          LinearIndependent ℝ (fun k : Fin G × Fin r => materialDirectionReading W (φ (z k.1)) (B k.1 k.2)) := by
  classical
  obtain ⟨p,hl,hr⟩ := exists_independent_projective_direction_tuple W C hW hsquare hsym J R hsingle hdouble
    hrank U hU hne φ hφ hi ell hn hlevel G hleft hright
  choose z₀ hz₀ hφ₀ using fun i => (p i).mem
  let u := fun i => (p i).u
  let F := fun z : Fin G → RealChartSpace d => fun i => φ (z i)
  have he : F z₀ = u := funext hφ₀
  have hc : ContinuousAt F z₀ := continuousAt_pi.mpr fun i =>
    (hφ.continuousOn.continuousAt (hU.mem_nhds (hz₀ i))).comp
      (f := fun z : Fin G → RealChartSpace d => z i) (x := z₀) (continuous_apply i).continuousAt
  have hreg := projective_tuple_independence_persists W C u (fun i => (p i).left) (fun i => (p i).right) hl hr
  have htend : Tendsto F (𝓝 z₀) (𝓝 u) := by rw [← he]; exact hc.tendsto
  have hnear := htend.eventually hreg
  have hlocal : ∀ᶠ z : Fin G → RealChartSpace d in 𝓝 z₀, ∀ i, z i ∈ U := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.tendsto.eventually (hU.mem_nhds (hz₀ i))
  obtain ⟨O,hO,ho,hp⟩ := mem_nhds_iff.mp (inter_mem hlocal hnear)
  refine ⟨O,ho,⟨z₀,hp⟩,by simp [Module.finrank_pi_fintype,RealChartSpace],?_⟩
  intro z hz
  have ha := hO hz
  have hder : HasFDerivAt F (ContinuousLinearMap.pi (fun i : Fin G =>
      (fderiv ℝ φ (z i)).comp (ContinuousLinearMap.proj i))) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact ((hφ.contDiffAt (hU.mem_nhds (ha.1 i))).differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_apply i z)
  refine ⟨ha.1,?_,ha.2 ?_ ?_⟩
  · change Function.Injective (fderiv ℝ F z)
    rw [hder.fderiv]
    intro a b hab
    exact funext fun i => hi (z i) (ha.1 i) (congrFun hab i)
  · intro i
    rw [leftAt_finrank_eq_rightAt_of_square W C hsquare,leftAt_finrank_eq_rightAt_of_square W C hsquare]
    exact (hlevel (z i) (ha.1 i)).trans ((hφ₀ i) ▸ (hlevel (z₀ i) (hz₀ i))).symm
  · intro i
    exact (hlevel (z i) (ha.1 i)).trans ((hφ₀ i) ▸ (hlevel (z₀ i) (hz₀ i))).symm

end CriticalEmbedding.SignedPencils.P03

