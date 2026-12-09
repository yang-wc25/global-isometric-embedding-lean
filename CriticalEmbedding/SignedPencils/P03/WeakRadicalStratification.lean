import CriticalEmbedding.SignedPencils.P03.AnalyticSingularCharts
import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames
import CriticalEmbedding.NewBatch01.Continuation.PencilSchurBlock

/-! # Projective branches of the actual earlier-radical bad set

Normalize one nonzero coordinate and fix the actual nullity. On a
rectangular Schur pivot the nullity stratum is the zero set of the
residual block. Its real analytic branches thus retain the same kernel
dimension, including singular points of this residual equation.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff

theorem analytic_vector_zero_branches {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set (RealChartSpace n)) (hU : IsOpen U) (f : RealChartSpace n → F)
    (hf : AnalyticOnNhd ℝ f U) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      U ∩ f ⁻¹' {0} = ⋃ i, (b i).image := by
  let c := (finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let eqn := fun i (z : RealChartSpace n) => c (f z) i
  have hq (i : Fin (finrank ℝ F)) : AnalyticOnNhd ℝ (eqn i) U := by
    let p : (Fin (finrank ℝ F) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    intro z hz
    change AnalyticAt ℝ (p ∘ c ∘ f) z
    exact (p.analyticAt _).comp ((c.analyticAt _).comp (hf z hz))
  obtain ⟨I,hI,b,hb⟩ := realAnalytic_system_countable_branches U hU eqn hq
  refine ⟨I,hI,b,(?_ : U ∩ f ⁻¹' {0} = U ∩ {x | ∀ i,eqn i x = 0}).trans hb⟩
  ext x
  constructor
  · rintro ⟨hx,hz⟩
    exact ⟨hx,fun i => by change c (f x) i = 0; rw [show f x=0 from hz,map_zero]; rfl⟩
  · rintro ⟨hx,hz⟩
    exact ⟨hx,c.injective ((funext hz).trans c.map_zero.symm)⟩

section ConstantRank

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The full normalized nullity stratum of a rectangular real linear
pencil has a countable analytic immersed cover. The Schur pivot uses the
actual kernel and range at its center. -/
theorem normalized_pencil_kernel_stratum_branches {n : ℕ}
    (A : RealChartSpace n →L[ℝ] (V →L[ℝ] Y)) (j : Fin n) (k : ℕ) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      {x | x j = 1 ∧ finrank ℝ (A x).ker = k} = ⋃ i, (b i).image := by
  classical
  let R := {x : RealChartSpace n | x j = 1 ∧ finrank ℝ (A x).ker = k}
  let U := fun x : R => pencilSchurDomain A x.val
  have hU (x : R) : IsOpen (U x) := pencilSchurDomain_isOpen A x.val
  obtain ⟨S,hS,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  letI : Countable S := hS.to_subtype
  let B := fun i : S => A i.val.val
  let F := fun i : S => ℝ × ((B i).ker →L[ℝ] (B i).rangeᗮ)
  let f := fun (i : S) (z : RealChartSpace n) => ((z j-1,rankQSchur (B i) (A z)) : F i)
  have hana (i : S) : AnalyticOnNhd ℝ (f i) (U i.val) := by
    intro z hz
    exact (((ContinuousLinearMap.proj j : RealChartSpace n →L[ℝ] ℝ).analyticAt z).sub analyticAt_const).prod
      ((analyticAt_rankQSchur (B i) (A z) hz).comp (A.analyticAt z))
  choose J hJ b him using fun i : S => analytic_vector_zero_branches (U i.val) (hU i.val) (f i) (hana i)
  letI (i : S) : Countable (J i) := hJ i
  refine ⟨(i : S) × J i,inferInstance,fun t => b t.1 t.2,?_⟩
  ext z
  constructor
  · intro hz
    have hmem : z ∈ ⋃ i ∈ S,U i := by
      rw [hunion]
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,pencilSchurDomain_self A z⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    obtain ⟨his,hiU⟩ := mem_iUnion.mp hi
    let a : S := ⟨i,his⟩
    have hker : finrank ℝ (A z).ker = finrank ℝ (B a).ker := hz.2.trans i.property.2.symm
    have hf0 : f a z = 0 := Prod.ext (sub_eq_zero.mpr hz.1)
      (schur_zero_of_same_kernel_finrank (B a) (A z) hiU hker)
    have he : z ∈ U i ∩ (f a) ⁻¹' {0} := ⟨hiU,hf0⟩
    obtain ⟨s,hs⟩ := mem_iUnion.mp ((him a) ▸ he)
    exact mem_iUnion.mpr ⟨⟨a,s⟩,hs⟩
  · intro hz
    obtain ⟨⟨i,s⟩,hs⟩ := mem_iUnion.mp hz
    have hi : z ∈ U i.val ∩ (f i) ⁻¹' {0} := (him i).symm ▸ (mem_iUnion.mpr ⟨s,hs⟩)
    have hq : f i z = 0 := hi.2
    have hzero : rankQSchur (B i) (A z) = 0 := congrArg Prod.snd hq
    have hr := (rankQSchurKernelEquiv (B i) (A z) hi.1).finrank_eq
    have hk0 : (0 : (B i).ker →L[ℝ] (B i).rangeᗮ).ker = ⊤ := by
      ext v
      exact iff_of_true rfl trivial
    rw [hzero,hk0,finrank_top] at hr
    have hh : finrank ℝ (A z).ker = finrank ℝ (B i).ker := hr.symm
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hq),hh.trans i.val.property.2⟩

end ConstantRank

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def earlierRadicalBadCone
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (S : Submodule ℝ (Module.Dual ℝ E)) : Set X :=
  {x | 2 ≤ finrank ℝ (earlierRight W C S x)}

theorem earlierRadicalBadCone_closed
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (S : Submodule ℝ (Module.Dual ℝ E)) : IsClosed (earlierRadicalBadCone W C S) := by
  let A := earlierCoordinatePencil W C S
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ 2 ≤ finrank ℝ (earlierRight W C S x) at hx
  have hker (v : X) : (A v).ker = earlierRight W C S v :=
    earlierCoordinatePencil_ker W C S v
  have hn : ¬ 2 ≤ finrank ℝ (A x).ker := by rwa [hker x]
  filter_upwards [(pencilSchurDomain_isOpen A x).mem_nhds (pencilSchurDomain_self A x)] with y hy
  have he := (rankQSchurKernelEquiv (A x) (A y) hy).finrank_eq
  have hle : finrank ℝ (A y).ker ≤ finrank ℝ (A x).ker :=
    he ▸ Submodule.finrank_le (rankQSchur (A x) (A y)).ker
  change ¬ 2 ≤ finrank ℝ (earlierRight W C S y)
  rw [← hker y]
  exact fun h => hn (h.trans hle)

theorem earlierRight_smul_ne_zero
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (S : Submodule ℝ (Module.Dual ℝ E)) {t : ℝ} (ht : t ≠ 0) (x : X) :
    earlierRight W C S (t • x) = earlierRight W C S x := by
  rw [← earlierCoordinatePencil_ker,← earlierCoordinatePencil_ker,map_smul]
  ext v
  change t • earlierCoordinatePencil W C S x v = 0 ↔ earlierCoordinatePencil W C S x v = 0
  simp [ht]

theorem earlierRadicalBadCone_smul
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (S : Submodule ℝ (Module.Dual ℝ E)) (t : ℝ) (ht : t ≠ 0) (x : X) :
    t • x ∈ earlierRadicalBadCone W C S ↔ x ∈ earlierRadicalBadCone W C S := by
  change 2 ≤ finrank ℝ (earlierRight W C S (t • x)) ↔ 2 ≤ finrank ℝ (earlierRight W C S x)
  rw [earlierRight_smul_ne_zero W C S ht]

/-- Every bad ray has a normalized representative on an actual smooth
branch of dimension at most the previous weak span dimension plus the
given double-kernel bound. Both the branches and their dimensions come
from the original material pencil. -/
theorem earlierRadicalBadCone_projective_cover
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S : Submodule ℝ (Module.Dual ℝ E)) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J) :
    ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (Z : ∀ i,Set (RealChartSpace (d i)))
      (γ : ∀ i,RealChartSpace (d i) → X),
      (∀ i, IsOpen (Z i) ∧ ContDiffOn ℝ ∞ (γ i) (Z i) ∧ d i ≤ finrank ℝ S + J) ∧
      ∀ u ∈ earlierRadicalBadCone W C S, u ≠ 0 →
        ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z := by
  classical
  let n := finrank ℝ X
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let A := (earlierCoordinatePencil W C S).comp e.symm.toContinuousLinearMap
  let K := Fin n × {k : ℕ // 2 ≤ k}
  choose I hI b hcover using fun p : K => normalized_pencil_kernel_stratum_branches A p.1 p.2.val
  letI (p : K) : Countable (I p) := hI p
  let Idx := (p : K) × {i : I p // (b p i).domain.Nonempty}
  let B := fun i : Idx => b i.1 i.2.val
  let γ := fun (i : Idx) => e.symm ∘ (B i).map
  have hc (i : Idx) (z) (hz : z ∈ (B i).domain) :
      (B i).map z i.1.1 = 1 ∧ finrank ℝ (earlierRight W C S (γ i z)) = i.1.2.val := by
    have hm : (B i).map z ∈ ⋃ j, (b i.1 j).image := mem_iUnion.mpr ⟨i.2.val,mem_image_of_mem _ hz⟩
    rw [← hcover i.1] at hm
    have hker : (A ((B i).map z)).ker = earlierRight W C S (γ i z) :=
      earlierCoordinatePencil_ker W C S (γ i z)
    refine ⟨hm.1,?_⟩
    rw [← hker]
    exact hm.2
  have hana (i : Idx) (z) (hz : z ∈ (B i).domain) : AnalyticAt ℝ (γ i) z :=
    (e.symm.analyticAt _).comp ((B i).analytic z hz)
  refine ⟨Idx,inferInstance,fun i => (B i).dim,fun i => (B i).domain,γ,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := i.2.property
    let ell := (LinearMap.proj (R := ℝ) (i := i.1.1)).comp e.toLinearEquiv.toLinearMap
    have hel (z) (hz : z ∈ (B i).domain) : ell (γ i z) = 1 := by
      change e (e.symm ((B i).map z)) i.1.1 = 1
      rw [e.apply_symm_apply]
      exact (hc i z hz).1
    have hi : Function.Injective (fderiv ℝ (γ i) x) := by
      change Function.Injective (fderiv ℝ (e.symm ∘ (B i).map) x)
      rw [fderiv_comp x e.symm.differentiableAt ((B i).analytic x hx).differentiableAt,e.symm.hasFDerivAt.fderiv]
      exact e.symm.injective.comp ((B i).immersive x hx)
    have hconst : ∀ᶠ y in 𝓝 x, finrank ℝ (earlierRight W C S (γ i y)) =
        finrank ℝ (earlierRight W C S (γ i x)) := by
      filter_upwards [(B i).isOpen_domain.mem_nhds hx] with y hy
      exact (hc i y hy).2.trans (hc i x hx).2.symm
    have hnorm : ∀ᶠ y in 𝓝 x, ell (γ i y) = ell (γ i x) := by
      filter_upwards [(B i).isOpen_domain.mem_nhds hx] with y hy
      exact (hel y hy).trans (hel x hx).symm
    have hbad : 2 ≤ finrank ℝ (earlierRight W C S (γ i x)) := (hc i x hx).2.symm ▸ i.1.2.property
    have hdim := earlier_radical_constant_rank_projective_bound W C hC hW hsymm S (γ i) x
      (hana i x hx).contDiffAt hi hconst hbad ell ((hel x hx).trans_ne one_ne_zero) hnorm J hdouble
    exact ⟨(B i).isOpen_domain,fun z hz => (hana i z hz).contDiffAt.contDiffWithinAt,by simpa using hdim⟩
  · intro u hbad hu
    have hn : e u ≠ 0 := fun hz => hu (e.injective (hz.trans e.map_zero.symm))
    obtain ⟨j,hj⟩ : ∃ j, e u j ≠ 0 := by by_contra! h; exact hn (funext h)
    let t := (e u j)⁻¹
    have ht : t ≠ 0 := inv_ne_zero hj
    let x := e (t • u)
    let p : K := ⟨j,finrank ℝ (earlierRight W C S u),hbad⟩
    have hx : x ∈ {y | y p.1 = 1 ∧ finrank ℝ (A y).ker = p.2.val} := by
      constructor
      · change e (t • u) j = 1
        simp [t,map_smul,Pi.smul_apply,smul_eq_mul,hj]
      · change finrank ℝ (earlierCoordinatePencil W C S (e.symm (e (t • u)))).ker = _
        rw [e.symm_apply_apply,earlierCoordinatePencil_ker,earlierRight_smul_ne_zero W C S ht]
    rw [hcover p] at hx
    obtain ⟨i,z,hz,he⟩ := mem_iUnion.mp hx
    let ii : Idx := ⟨p,i,z,hz⟩
    refine ⟨ii,z,hz,t,ht,?_⟩
    exact (e.symm_apply_apply (t • u)).symm.trans (congrArg e.symm he.symm)


/-- The selected small frame avoids the true earlier-radical cone. Only
the dimension bound on the double stress and the dimension inequality
enter here; no smooth atlas of bad directions is an input. -/
theorem exists_nested_frames_avoiding_earlier_radical
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S : Submodule ℝ (Module.Dual ℝ E)) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    {t k : ℕ} (htk : t ≤ k) (hcost : finrank ℝ S + J + t < finrank ℝ X)
    (A : X →L[ℝ] (V →L[ℝ] H)) (Q : QuadraticForm ℝ X) (s : ℝ)
    (hk : k ≤ signedInertiaIndex Q s) :
    ∃ (L : RealChartSpace k →L[ℝ] X) (inc : RealChartSpace t →L[ℝ] RealChartSpace k),
      Function.Injective inc ∧ SignedFrameAvoids Q s ∅ L ∧
      SignedFrameAvoids Q s (earlierRadicalBadCone W C S) (L.comp inc) ∧
      FramePencilTransverse A L ∧ FramePencilTransverse A (L.comp inc) := by
  obtain ⟨I,hI,d,Z,γ,hcharts,hcover⟩ :=
    earlierRadicalBadCone_projective_cover W C hC hW hsymm S J hdouble
  letI : Countable I := hI
  obtain ⟨L,inc,hi,hs,ha,ht,ht',_⟩ := exists_nested_definite_transverse_frames htk A Q s hk
    (earlierRadicalBadCone W C S) (earlierRadicalBadCone_closed W C S)
    (fun c hc x hx => (earlierRadicalBadCone_smul W C S c hc x).mpr hx)
    d Z (fun i => (hcharts i).1) γ (fun i => (hcharts i).2.1)
    (fun i => (Nat.add_le_add_right (hcharts i).2.2 t).trans_lt hcost) hcover
    (fun _ : Empty => ℝ) (fun _ => univ) (fun i => i.elim) (fun _ _ => (0 : ℝ))
    (fun i => i.elim) (fun _ => 0) (fun i => i.elim) (fun i => i.elim)
  exact ⟨L,inc,hi,hs,ha,ht,ht'⟩

end CriticalEmbedding.SignedPencils.P03
