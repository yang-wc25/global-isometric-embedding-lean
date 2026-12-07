import GlobalEmbedding.Paper.RegularLevelLocalGraph
import CriticalEmbedding.SignedPencils.P03.DefinitePolynomialElection
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Bases

/-! # Analytic parametrizations at singular real zeros

A nonzero analytic germ has a nonzero diagonal Taylor coefficient in a
direction from a fixed countable dense sequence. The preceding derivative
in this direction gives a regular hypersurface through the zero. The
analytic inverse function theorem keeps the original equations analytic
when they are restricted to the hypersurface.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Module Topology
open scoped ContDiff

abbrev RealChartSpace (n : ℕ) := Fin n → ℝ

def diagonalJetReading {n : ℕ} (f : RealChartSpace n → ℝ) (k j : ℕ)
    (x : RealChartSpace n) : ℝ :=
  iteratedFDeriv ℝ k f x (fun _ => TopologicalSpace.denseSeq (RealChartSpace n) j)

theorem diagonalJetReading_analytic {n : ℕ} {U : Set (RealChartSpace n)}
    {f : RealChartSpace n → ℝ} (hf : AnalyticOnNhd ℝ f U) (k j : ℕ) :
    AnalyticOnNhd ℝ (diagonalJetReading f k j) U := by
  intro x hx
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => RealChartSpace n) ℝ
    (fun _ => TopologicalSpace.denseSeq (RealChartSpace n) j)
  exact (L.analyticAt _).comp ((hf.iteratedFDeriv k) x hx)

/-- Taylor convergence detects a finite-order diagonal derivative at every
zero whose germ is nonzero, including points with vanishing gradient. -/
theorem analytic_zero_has_regular_jet {n : ℕ} {U : Set (RealChartSpace n)}
    {f : RealChartSpace n → ℝ} (hf : AnalyticOnNhd ℝ f U)
    {x : RealChartSpace n} (hx : x ∈ U) (hz : f x = 0)
    (hn : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ k j : ℕ, diagonalJetReading f k j x = 0 ∧
      Function.Surjective (fderiv ℝ (diagonalJetReading f k j) x) := by
  classical
  let P := fun k => ∃ j, diagonalJetReading f k j x ≠ 0
  have hex : ∃ k, P k := by
    by_contra hh
    have h (k : ℕ) : ¬ P k := fun hk => hh ⟨k,hk⟩
    have hzero (k : ℕ) (v : RealChartSpace n) :
        iteratedFDeriv ℝ k f x (fun _ => v) = 0 := by
      by_contra hv
      let O : Set (RealChartSpace n) := {w | iteratedFDeriv ℝ k f x (fun _ => w) ≠ 0}
      have ho : IsOpen O := isOpen_ne_fun
        ((iteratedFDeriv ℝ k f x).cont.comp (continuous_pi fun _ => continuous_id))
        continuous_const
      obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq (RealChartSpace n)).exists_mem_open ho ⟨v,hv⟩
      exact h k ⟨j,hj⟩
    obtain ⟨p,r,hp⟩ := hf x hx
    apply hn
    filter_upwards [hp.eventually_hasSum_sub] with y hy
    have hc (k : ℕ) : p k (fun _ => y-x) = 0 := by
      have hfac := (hp.factorial_smul (y-x) k).trans (hzero k (y-x))
      rw [nsmul_eq_mul] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    apply hy.unique
    simpa only [hc] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have h0 : ¬ P 0 := by
    rintro ⟨j,hj⟩
    exact hj (by simp only [diagonalJetReading,iteratedFDeriv_zero_apply,hz])
  let m := Nat.find hex
  have hm : P m := Nat.find_spec hex
  obtain ⟨k,hk⟩ : ∃ k, m = k+1 := Nat.exists_eq_succ_of_ne_zero (fun h => h0 (h ▸ hm))
  obtain ⟨j,hj⟩ := hm
  have hlow : ¬ P k := Nat.find_min hex (show k < m by omega)
  let v := TopologicalSpace.denseSeq (RealChartSpace n) j
  let q := diagonalJetReading f k j
  have hd : fderiv ℝ q x v ≠ 0 := by
    have he := ((hf.iteratedFDeriv k x hx).differentiableAt).iteratedFDeriv_succ_apply_left'
      (m := fun _ : Fin (k+1) => v)
    intro h
    apply hj
    change iteratedFDeriv ℝ m f x (fun _ => v) = 0
    rw [hk]
    exact he.trans h
  refine ⟨k,j,Classical.byContradiction fun h => hlow ⟨j,h⟩,fun a => ⟨(a / fderiv ℝ q x v) • v,?_⟩⟩
  change fderiv ℝ q x ((a / fderiv ℝ q x v) • v) = a
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hd]

/-- A real-analytic immersed Euclidean chart. -/
structure RealAnalyticBranch (n : ℕ) where
  dim : ℕ
  domain : Set (RealChartSpace dim)
  isOpen_domain : IsOpen domain
  map : RealChartSpace dim → RealChartSpace n
  analytic : AnalyticOnNhd ℝ map domain
  immersive : ∀ z ∈ domain, Function.Injective (fderiv ℝ map z)

def RealAnalyticBranch.image {n : ℕ} (b : RealAnalyticBranch n) : Set (RealChartSpace n) :=
  b.map '' b.domain

/-- Analytic regular-level charts admit injective derivatives everywhere
on their open parameter domain, including dimension zero. -/
theorem analytic_hypersurface_branch {n : ℕ} {U : Set (RealChartSpace n)}
    (hU : IsOpen U) {q : RealChartSpace n → ℝ} (hq : AnalyticOnNhd ℝ q U)
    {x : RealChartSpace n} (hx : x ∈ U) (hz : q x = 0)
    (hs : Function.Surjective (fderiv ℝ q x)) :
    ∃ (V : Set (RealChartSpace n)) (b : RealAnalyticBranch n),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ b.dim + 1 = n ∧ b.image = V ∩ q ⁻¹' {0} := by
  classical
  let E := RealChartSpace n
  let D := fderiv ℝ q x
  have hr : D.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hd := D.toLinearMap.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_self,Module.finrank_fin_fun] at hd
  have hxq : ContDiffAt ℝ ∞ q x := (hq x hx).contDiffAt
  have hstrict : HasStrictFDerivAt q D x := hxq.hasStrictFDerivAt (by simp)
  let hk := D.ker_closedComplemented_of_finiteDimensional_range
  let φ := hstrict.implicitFunctionDataOfComplemented q D hr hk
  let T := φ.prodFun
  let e := φ.toOpenPartialHomeomorph
  have hT : AnalyticOnNhd ℝ T U := by
    intro y hy
    change AnalyticAt ℝ (fun a => (q a,(Classical.choose hk) (a-x))) y
    exact (hq y hy).prod (((Classical.choose hk).analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hxin : x ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hTx : ContDiffAt ℝ ∞ T x := (hT x hx).contDiffAt
  have hopen := (hTx.continuousAt_fderiv (by simp)).eventually
    φ.isInvertible_fderiv_prodFun.eventually_nhds
  obtain ⟨S,hS,hSo,hxS⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hopen)
  let er := e.restrOpen S hSo
  let c := (Module.finBasis ℝ D.ker).equivFun.toContinuousLinearEquiv.symm
  let L := (ContinuousLinearMap.inr ℝ ℝ D.ker).comp c.toContinuousLinearMap
  let W := L ⁻¹' er.target
  let g := er.symm ∘ L
  have hW : IsOpen W := er.open_target.preimage L.continuous
  have hi (z) (hzW : z ∈ W) :
      AnalyticAt ℝ g z ∧ Function.Injective (fderiv ℝ g z) := by
    have hy := hS (er.map_target hzW).2
    obtain ⟨I,hI⟩ := hy.2
    have hTy : AnalyticAt ℝ er (er.symm (L z)) := hT _ hy.1
    have hTI : fderiv ℝ er (er.symm (L z)) = I := hI.symm
    have hD : HasFDerivAt er I.toContinuousLinearMap (er.symm (L z)) :=
      by rw [← hTI]; exact hTy.differentiableAt.hasFDerivAt
    have hInv := er.hasFDerivAt_symm hzW hD
    refine ⟨(er.analyticAt_symm hzW hTy hTI).comp (L.analyticAt z),?_⟩
    rw [(hInv.comp z L.hasFDerivAt).fderiv]
    exact I.symm.injective.comp (fun a b hab => c.injective (congrArg Prod.snd hab))
  let b : RealAnalyticBranch n :=
    ⟨finrank ℝ D.ker,W,hW,g,fun z hzW => (hi z hzW).1,fun z hzW => (hi z hzW).2⟩
  refine ⟨er.source,b,er.open_source,⟨hxin,hxS⟩,fun y hy => (hS hy.2).1,by dsimp [b]; omega,?_⟩
  ext y
  constructor
  · rintro ⟨z,hzW,rfl⟩
    exact ⟨er.map_target hzW,congrArg Prod.fst (er.right_inv hzW)⟩
  · rintro ⟨hy,hzero⟩
    let z := c.symm (er y).2
    have hcoord : L z = er y := by
      apply Prod.ext
      · exact hzero.symm
      · exact c.apply_symm_apply _
    refine ⟨z,show L z ∈ er.target from hcoord.symm ▸ er.map_source hy,?_⟩
    change er.symm (L z) = y
    rw [hcoord,er.left_inv hy]


/-- Every regular zero of the same auxiliary jet belongs to one of a
countable family of analytic hypersurface branches. -/
private theorem countable_regular_jet_branches {n : ℕ} {U : Set (RealChartSpace n)}
    (hU : IsOpen U) {q : RealChartSpace n → ℝ} (hq : AnalyticOnNhd ℝ q U) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      (∀ i, (b i).dim+1=n ∧ (b i).image ⊆ U) ∧
      ∀ x ∈ U, q x = 0 → Function.Surjective (fderiv ℝ q x) → ∃ i, x ∈ (b i).image := by
  classical
  let R := {x : RealChartSpace n | x ∈ U ∧ q x = 0 ∧ Function.Surjective (fderiv ℝ q x)}
  choose V B hopen hcenter hsub hdim him using fun x : R =>
    analytic_hypersurface_branch hU hq x.property.1 x.property.2.1 x.property.2.2
  obtain ⟨S,hS,hu⟩ := TopologicalSpace.isOpen_iUnion_countable V hopen
  refine ⟨S,hS.to_subtype,fun i => B i.val,fun i => ⟨hdim i.val,?_⟩,?_⟩
  · rw [him i.val]
    exact fun y hy => hsub i.val hy.1
  · intro x hx hz hs
    have hmem : x ∈ ⋃ i ∈ S,V i := by
      rw [hu]
      exact mem_iUnion.mpr ⟨⟨x,hx,hz,hs⟩,hcenter ⟨x,hx,hz,hs⟩⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    obtain ⟨his,hxi⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,his⟩,(him i).symm ▸ (show x ∈ V i ∩ q ⁻¹' {0} from ⟨hxi,hz⟩)⟩

def RealAnalyticBranch.compose {n : ℕ} (a : RealAnalyticBranch n)
    (b : RealAnalyticBranch a.dim) (h : b.image ⊆ a.domain) : RealAnalyticBranch n where
  dim := b.dim
  domain := b.domain
  isOpen_domain := b.isOpen_domain
  map := a.map ∘ b.map
  analytic z hz := (a.analytic _ (h (mem_image_of_mem _ hz))).comp (b.analytic z hz)
  immersive z hz := by
    have ha := h (mem_image_of_mem b.map hz)
    rw [fderiv_comp z (a.analytic _ ha).differentiableAt (b.analytic z hz).differentiableAt]
    exact (a.immersive _ ha).comp (b.immersive z hz)

/-- The exact zero set of an analytic scalar equation on a real open set
is a countable union of analytic immersed branches, with no Jacobian or
dimension assumption on its singular part. -/
theorem realAnalytic_zero_set_countable_branches (n : ℕ) (U : Set (RealChartSpace n))
    (hU : IsOpen U) (f : RealChartSpace n → ℝ) (hf : AnalyticOnNhd ℝ f U) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      U ∩ f ⁻¹' {0} = ⋃ i, (b i).image := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let Z := U ∩ f ⁻¹' {0}
    let interiorBranch : RealAnalyticBranch n :=
      ⟨n,interior Z,isOpen_interior,id,fun _ _ => analyticAt_id,
        fun x _ => by rw [fderiv_id]; exact Function.injective_id⟩
    choose I hI B hb hcover using fun p : ℕ × ℕ =>
      countable_regular_jet_branches hU (diagonalJetReading_analytic hf p.1 p.2)
    letI (p : ℕ × ℕ) : Countable (I p) := hI p
    let K := (p : ℕ × ℕ) × I p
    let a := fun i : K => B i.1 i.2
    have hless (i : K) : (a i).dim < n := by
      have hi : (a i).dim + 1 = n := (hb i.1 i.2).1
      omega
    have hmaps (i : K) : (a i).image ⊆ U := (hb i.1 i.2).2
    have hana (i : K) : AnalyticOnNhd ℝ (f ∘ (a i).map) (a i).domain := fun z hz =>
      (hf _ (hmaps i (mem_image_of_mem _ hz))).comp ((a i).analytic z hz)
    choose J hJ c hc using fun i : K => ih _ (hless i) (a i).domain (a i).isOpen_domain
      (f ∘ (a i).map) (hana i)
    letI (i : K) : Countable (J i) := hJ i
    have hsub (i : K) (j : J i) : (c i j).image ⊆ (a i).domain := by
      intro y hy
      have hym : y ∈ ⋃ j, (c i j).image := mem_iUnion.mpr ⟨j,hy⟩
      rw [← hc i] at hym
      exact hym.1
    let branches : Unit ⊕ ((i : K) × J i) → RealAnalyticBranch n :=
      Sum.elim (fun _ => interiorBranch) (fun z => (a z.1).compose (c z.1 z.2) (hsub z.1 z.2))
    refine ⟨_,inferInstance,branches,?_⟩
    ext x
    constructor
    · rintro ⟨hx,hzero⟩
      by_cases hloc : ∀ᶠ y in 𝓝 x, f y = 0
      · exact mem_iUnion.mpr ⟨Sum.inl (),x,mem_interior_iff_mem_nhds.mpr
          (inter_mem (hU.mem_nhds hx) hloc),rfl⟩
      · obtain ⟨k,j,hjet,hs⟩ := analytic_zero_has_regular_jet hf hx hzero hloc
        obtain ⟨i,hi⟩ := hcover (k,j) x hx hjet hs
        let t : K := ⟨(k,j),i⟩
        obtain ⟨z,hz,he⟩ : x ∈ (a t).image := hi
        have hz' : z ∈ (a t).domain ∩ (f ∘ (a t).map) ⁻¹' {0} :=
          ⟨hz,show f ((a t).map z) = 0 from (congrArg f he).trans hzero⟩
        rw [hc t] at hz'
        obtain ⟨i',w,hw,he'⟩ := mem_iUnion.mp hz'
        exact mem_iUnion.mpr ⟨Sum.inr ⟨t,i'⟩,w,hw,(congrArg (a t).map he').trans he⟩
    · intro hx
      obtain ⟨i,z,hz,he⟩ := mem_iUnion.mp hx
      subst x
      cases i with
      | inl i => exact interior_subset hz
      | inr i =>
        let t := i.1
        let j := i.2
        have hz' : (c t j).map z ∈ ⋃ j, (c t j).image :=
          mem_iUnion.mpr ⟨j,mem_image_of_mem _ hz⟩
        rw [← hc t] at hz'
        exact ⟨hmaps t (mem_image_of_mem _ hz'.1),hz'.2⟩


/-- Finitely many real analytic equations have the same real zero set as
their sum of squares. -/
theorem realAnalytic_system_countable_branches {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Set (RealChartSpace n)) (hU : IsOpen U) (f : ι → RealChartSpace n → ℝ)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) U) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      (U ∩ {x | ∀ i, f i x = 0}) = ⋃ i, (b i).image := by
  classical
  let g := fun x => ∑ i, f i x ^ 2
  have hg : AnalyticOnNhd ℝ g U := fun x hx =>
    Finset.univ.analyticAt_fun_sum (fun i _ => (hf i x hx).pow 2)
  obtain ⟨I,hI,b,hb⟩ := realAnalytic_zero_set_countable_branches n U hU g hg
  refine ⟨I,hI,b,?_⟩
  rw [← hb]
  ext x
  constructor
  · rintro ⟨hx,hz⟩
    change ∀ i, f i x = 0 at hz
    exact ⟨hx,show g x = 0 by simp [g,hz]⟩
  · rintro ⟨hx,hz⟩
    have he : ∑ i, f i x ^ 2 = 0 := hz
    have hal := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (f i x))).mp he
    exact ⟨hx,fun i => by have hi := hal i (Finset.mem_univ i); nlinarith [sq_nonneg (f i x)]⟩

theorem polynomial_evaluation_real_analytic {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : RealChartSpace n) : AnalyticAt ℝ (fun y => MvPolynomial.eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (analyticAt_const (𝕜 := ℝ) (x := x) (v := a))
  | add p q hp hq =>
    simpa only [map_add,Pi.add_def] using (hp.add hq)
  | mul_X p i hp =>
    have hi : AnalyticAt ℝ (fun y : RealChartSpace n => y i) x :=
      (ContinuousLinearMap.proj i : RealChartSpace n →L[ℝ] ℝ).analyticAt x
    simpa only [map_mul,MvPolynomial.eval_X,Pi.mul_def] using (hp.mul hi)

/-- All real points of a finite polynomial system, including its
singular locus, are parametrized by actual real analytic immersions. -/
theorem realPolynomial_system_countable_branches {n : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin n) ℝ) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      {x | ∀ i, MvPolynomial.eval x (p i) = 0} = ⋃ i, (b i).image := by
  simpa only [univ_inter] using realAnalytic_system_countable_branches univ isOpen_univ
    (fun i x => MvPolynomial.eval x (p i)) (fun i x _ => polynomial_evaluation_real_analytic (p i) x)

end CriticalEmbedding.SignedPencils.P03
