import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.PartitionOfUnity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Angular polynomial approximation with unchanged slow coefficients

A finite family of scalar trigonometric polynomials approximates an
operator field by taking finitely many values of that same field at fixed
angles. No slow-variable eigenbasis, independently chosen field or
integration in different fibers enters the construction. In particular,
smoothness in the slow variables is inherited from those fixed samples.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.AngularPolynomial

open Set Function Algebra Submodule Filter
open scoped Classical BigOperators Topology ContDiff ComplexConjugate

local instance : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*Real.pi)))

abbrev Torus (p : ℕ) := Fin p → Real.Angle
abbrev Frequency (p : ℕ) := Fin p → ℤ

variable {p : ℕ}

private theorem angleFourier_neg (k : ℤ) (θ : Real.Angle) :
    fourier (T := 2*Real.pi) (-k) θ = conj (fourier (T := 2*Real.pi) k θ) :=
  fourier_neg (T := 2*Real.pi) (n := k) (x := θ)

private theorem angleFourier_add (k l : ℤ) (θ : Real.Angle) :
    fourier (T := 2*Real.pi) (k+l) θ =
      fourier (T := 2*Real.pi) k θ * fourier (T := 2*Real.pi) l θ :=
  fourier_add (T := 2*Real.pi) (m := k) (n := l) (x := θ)

private theorem angleFourier_zero (θ : Real.Angle) :
    fourier (T := 2*Real.pi) 0 θ=1 := fourier_zero (T := 2*Real.pi) (x := θ)

private theorem angleFourier_one (θ : Real.Angle) :
    fourier (T := 2*Real.pi) 1 θ=(AddCircle.toCircle (T := 2*Real.pi) θ : ℂ) :=
  fourier_one (T := 2*Real.pi) (x := θ)

private theorem angleFourier_coe (k : ℤ) (s : ℝ) :
    fourier (T := 2*Real.pi) k (s : Real.Angle)=
      Complex.exp (2*Real.pi*Complex.I*k*s/((2*Real.pi : ℝ) : ℂ)) :=
  fourier_coe_apply (T := 2*Real.pi) (n := k) (x := s)

/-- Integral characters on the original angle torus. -/
def character (k : Frequency p) : C(Torus p,ℂ) where
  toFun θ := ∏ i, fourier (T := 2*Real.pi) (k i) (θ i)
  continuous_toFun := by fun_prop

theorem character_neg (k : Frequency p) (θ : Torus p) :
    character (-k) θ = conj (character k θ) := by
  simp only [character,Pi.neg_apply,ContinuousMap.coe_mk,angleFourier_neg,map_prod]

theorem character_add (k l : Frequency p) (θ : Torus p) :
    character (k+l) θ = character k θ * character l θ := by
  simp only [character,Pi.add_apply,ContinuousMap.coe_mk,angleFourier_add,← Finset.prod_mul_distrib]

theorem character_zero : character (0 : Frequency p) = 1 := by
  ext θ
  simp [character,angleFourier_zero]

theorem character_single (θ : Torus p) (i : Fin p) :
    character (Pi.single i 1) θ = fourier (T := 2*Real.pi) 1 (θ i) := by
  simp only [character,ContinuousMap.coe_mk]
  have h := Finset.prod_mul_prod_compl {i}
    (fun j => fourier (T := 2*Real.pi) ((Pi.single i (1:ℤ) : Frequency p) j) (θ j))
  rw [Finset.prod_singleton,Finset.prod_congr rfl (fun j hj => ?_)] at h
  · rw [← h,Finset.prod_const_one,mul_one,Pi.single_eq_same]
  · rw [Finset.mem_compl,Finset.mem_singleton] at hj
    simp only [Pi.single_eq_of_ne hj,angleFourier_zero]

/-- The finite Fourier algebra on the original torus. -/
def algebra (p : ℕ) : StarSubalgebra ℂ C(Torus p,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range character)
  star_mem' := by
    change Algebra.adjoin ℂ (range character) ≤ star (Algebra.adjoin ℂ (range character))
    apply adjoin_le
    rintro _ ⟨k,rfl⟩
    refine subset_adjoin ⟨-k,?_⟩
    ext θ
    simp only [character_neg,starRingEnd_apply,ContinuousMap.star_apply]

theorem algebra_eq_span :
    (algebra p).toSubalgebra.toSubmodule = Submodule.span ℂ (range character) := by
  apply adjoin_eq_span_of_subset
  refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0,character_zero⟩ ?_) subset_span
  rintro _ _ _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
  refine ⟨k+l,?_⟩
  ext θ
  exact character_add k l θ

theorem algebra_separates : (algebra p).SeparatesPoints := by
  intro x y hxy
  rw [Ne,funext_iff,not_forall] at hxy
  obtain ⟨i,hi⟩ := hxy
  refine ⟨_,⟨character (Pi.single i 1),subset_adjoin ⟨Pi.single i 1,rfl⟩,rfl⟩,?_⟩
  dsimp only
  rw [character_single,character_single,angleFourier_one,angleFourier_one]
  intro equal
  have circles : AddCircle.toCircle (T := 2*Real.pi) (x i)=AddCircle.toCircle (T := 2*Real.pi) (y i) :=
    Subtype.ext equal
  exact hi (AddCircle.injective_toCircle (ne_of_gt (mul_pos (by norm_num) Real.pi_pos)) circles)

theorem character_span_dense :
    (Submodule.span ℂ (range (character (p := p)))).topologicalClosure = ⊤ := by
  rw [← algebra_eq_span]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (algebra p) algebra_separates)

/-- Finite coefficients, with their actual integral frequency labels. -/
def complexPolynomial (c : Frequency p →₀ ℂ) : C(Torus p,ℂ) :=
  Finsupp.linearCombination ℂ character c

def realPolynomial (c : Frequency p →₀ ℂ) : C(Torus p,ℝ) where
  toFun θ := (complexPolynomial c θ).re
  continuous_toFun := Complex.continuous_re.comp (complexPolynomial c).continuous

theorem complexPolynomial_apply (c : Frequency p →₀ ℂ) (θ : Torus p) :
    complexPolynomial c θ = ∑ k∈c.support, c k * character k θ := by
  simp [complexPolynomial,Finsupp.linearCombination_apply,Finsupp.sum]

theorem realPolynomial_apply (c : Frequency p →₀ ℂ) (θ : Torus p) :
    realPolynomial c θ = ∑ k∈c.support,
      ((c k).re*(character k θ).re - (c k).im*(character k θ).im) := by
  change (complexPolynomial c θ).re = _
  rw [complexPolynomial_apply]
  simp only [Complex.re_sum,Complex.mul_re]

/-- One finite frequency menu works for every sampled coefficient. -/
def commonFrequencies {J : Type*} [Fintype J] (c : J → Frequency p →₀ ℂ) : Finset (Frequency p) :=
  Finset.univ.biUnion fun i => (c i).support

theorem support_subset_commonFrequencies {J : Type*} [Fintype J]
    (c : J → Frequency p →₀ ℂ) (i : J) : (c i).support⊆commonFrequencies c := by
  intro k hk
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hk⟩

theorem realPolynomial_on_superset (c : Frequency p →₀ ℂ) (S : Finset (Frequency p))
    (hS : c.support⊆S) (θ : Torus p) :
    realPolynomial c θ = ∑ k∈S,
      ((c k).re*(character k θ).re - (c k).im*(character k θ).im) := by
  rw [realPolynomial_apply]
  apply Finset.sum_subset hS
  intro k _ hk
  have hz : c k=0 := Finsupp.notMem_support_iff.mp hk
  simp [hz]

/-- Explicit finite real Fourier coefficients in the original vector
space. Their slow dependence consists only of finite linear sums of
the original fixed-angle samples. -/
theorem sampled_fourier_expansion {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℝ V]
    (c : J → Frequency p →₀ ℂ) (value : J → V) (θ : Torus p) :
    (∑ i,realPolynomial (c i) θ • value i) =
      ∑ k∈commonFrequencies c,
        ((character k θ).re • (∑ i,(c i k).re • value i) -
          (character k θ).im • (∑ i,(c i k).im • value i)) := by
  calc
    _ = ∑ i,∑ k∈commonFrequencies c,
        ((character k θ).re • ((c i k).re • value i) -
          (character k θ).im • ((c i k).im • value i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [realPolynomial_on_superset (c i) _ (support_subset_commonFrequencies c i),Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k _
      rw [sub_smul,smul_smul,smul_smul,mul_comm (c i k).re,mul_comm (c i k).im]
    _ = ∑ k∈commonFrequencies c,∑ i,
        ((character k θ).re • ((c i k).re • value i) -
          (character k θ).im • ((c i k).im • value i)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.sum_sub_distrib,Finset.smul_sum]

/-- Scalar uniform approximation, retaining the original angle torus. -/
theorem scalar_uniform_approximation (f : C(Torus p,ℝ)) (η : ℝ) (hη : 0<η) :
    ∃ c : Frequency p →₀ ℂ, ∀ θ, |realPolynomial c θ-f θ|<η := by
  let g : C(Torus p,ℂ) := ⟨fun θ => (f θ : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have hg : g∈closure (Submodule.span ℂ (range (character (p := p))) : Set C(Torus p,ℂ)) := by
    change g∈(Submodule.span ℂ (range (character (p := p)))).topologicalClosure
    rw [character_span_dense]
    trivial
  have near := mem_closure_iff_frequently.mp hg
  rw [Metric.nhds_basis_ball.frequently_iff] at near
  obtain ⟨v,hd,hv⟩ := near η hη
  rw [Metric.mem_ball,dist_eq_norm] at hd
  rw [← Finsupp.range_linearCombination] at hv
  obtain ⟨c,rfl⟩ := hv
  refine ⟨c,fun θ => ?_⟩
  have point : ‖complexPolynomial c θ-g θ‖<η :=
    ((complexPolynomial c-g).norm_coe_le_norm θ).trans_lt (by
      simpa only [complexPolynomial] using hd)
  have real : |(complexPolynomial c θ-g θ).re|≤‖complexPolynomial c θ-g θ‖ :=
    Complex.abs_re_le_norm _
  simpa [realPolynomial,g] using real.trans_lt point

/-- Every coefficient is a smooth real trigonometric polynomial on
all real angle lifts, without selecting discontinuous representatives. -/
theorem character_lift_smooth (k : Frequency p) :
    ContDiff ℝ ∞ (fun v : Fin p → ℝ => character k (fun j => (v j : Real.Angle))) := by
  simp only [character,ContinuousMap.coe_mk,angleFourier_coe]
  apply ContDiff.prod
  intro i _
  have coordinate : ContDiff ℝ ∞ (fun v : Fin p → ℝ => (v i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ _ i)
  exact ((contDiff_const.mul coordinate).div_const _).cexp

theorem realPolynomial_lift_smooth (c : Frequency p →₀ ℂ) :
    ContDiff ℝ ∞ (fun v : Fin p → ℝ => realPolynomial c (fun j => (v j : Real.Angle))) := by
  have h : ContDiff ℝ ∞ (fun v : Fin p → ℝ => complexPolynomial c (fun j => (v j : Real.Angle))) := by
    simp only [complexPolynomial_apply]
    exact ContDiff.sum fun k _ => contDiff_const.mul (character_lift_smooth k)
  exact Complex.reCLM.contDiff.comp h

section Sampling

variable {X T V : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform angular neighborhoods are obtained using compactness only
in the slow variables. -/
theorem uniform_sample_neighborhoods (F : X×T → V) (hF : Continuous F)
    (η : ℝ) (hη : 0<η) :
    ∃ U : T → Set T, (∀ θ,IsOpen (U θ) ∧ θ∈U θ) ∧
      ∀ θ τ, τ∈U θ → ∀ x, ‖F (x,θ)-F (x,τ)‖<η := by
  let good (θ : T) : Set (T×X) := {q | ‖F (q.2,θ)-F (q.2,q.1)‖<η}
  have hopen (θ : T) : IsOpen (good θ) := isOpen_lt
    ((hF.comp (continuous_snd.prodMk continuous_const)).sub
      (hF.comp (continuous_snd.prodMk continuous_fst))).norm continuous_const
  let U (θ : T) : Set T := (Prod.fst '' (good θ)ᶜ)ᶜ
  have hU (θ : T) : IsOpen (U θ) :=
    (isClosedMap_fst_of_compactSpace _ (hopen θ).isClosed_compl).isOpen_compl
  have hmem (θ : T) : θ∈U θ := by
    rintro ⟨⟨τ,x⟩,bad,eq⟩
    change τ=θ at eq
    subst τ
    apply bad
    simpa [good] using hη
  refine ⟨U,fun θ => ⟨hU θ,hmem θ⟩,?_⟩
  intro θ τ hτ x
  by_contra bad
  exact hτ ⟨(τ,x),bad,rfl⟩

/-- Finite nonnegative sampling weights with one common angular cover.
The weights depend only on the angle, never on the slow point. -/
theorem finite_sampling_partition (F : X×T → V) (hF : Continuous F)
    (η : ℝ) (hη : 0<η) :
    ∃ (t : Finset T) (weight : t → C(T,ℝ)),
      (∀ i θ,0≤weight i θ) ∧ (∀ θ,∑ i,weight i θ=1) ∧
      ∀ i θ,weight i θ≠0 → ∀ x,‖F (x,i.val)-F (x,θ)‖<η := by
  obtain ⟨U,hU,small⟩ := uniform_sample_neighborhoods F hF η hη
  have cover : (univ : Set T) ⊆ ⋃ θ,U θ := fun θ _ => mem_iUnion.mpr ⟨θ,(hU θ).2⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun θ => (hU θ).1) cover
  have covered : (univ : Set T) ⊆ ⋃ i : t,U i.val := by
    intro θ hθ
    obtain ⟨i,hi,hmem⟩ := mem_iUnion₂.mp (ht hθ)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hmem⟩
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t => U i.val)
    (fun i => (hU i.val).1) covered
  refine ⟨t,(fun i => w i),w.nonneg,fun θ => ?_,?_⟩
  · simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ θ)
  · intro i θ hθ x
    exact small i.val θ (hw i (subset_tsupport _ hθ)) x

/-- A partition error estimate in the original real normed vector
space, with no dimension-dependent coordinate conversion. -/
theorem sampling_partition_error {J : Type*} [Fintype J]
    (F : X×T → V) (sample : J → T) (weight : J → T → ℝ)
    (nonneg : ∀ i θ,0≤weight i θ) (sum : ∀ θ,∑ i,weight i θ=1)
    (η : ℝ) (small : ∀ i θ,weight i θ≠0 → ∀ x,‖F (x,sample i)-F (x,θ)‖≤η) :
    ∀ x θ, ‖(∑ i,weight i θ • F (x,sample i))-F (x,θ)‖≤η := by
  intro x θ
  have eq : (∑ i,weight i θ • (F (x,sample i)-F (x,θ))) =
      (∑ i,weight i θ • F (x,sample i))-F (x,θ) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum,one_smul]
  rw [← eq]
  calc
    _ ≤ ∑ i,‖weight i θ • (F (x,sample i)-F (x,θ))‖ := norm_sum_le _ _
    _ ≤ ∑ i,weight i θ*η := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonneg i θ)]
      by_cases hz : weight i θ=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (small i θ hz x) (nonneg i θ)
    _ = η := by rw [← Finset.sum_mul,sum,one_mul]

end Sampling

/-- Uniform finite Fourier approximation of a whole compact slow
family. All slow coefficients are finite real linear combinations of
fixed angular values of the original field. -/
theorem compact_family_uniform_approximation {X V : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X×Torus p → V) (hF : Continuous F) (ε : ℝ) (hε : 0<ε) :
    ∃ (t : Finset (Torus p)) (c : t → Frequency p →₀ ℂ),
      ∀ x θ, ‖(∑ i,realPolynomial (c i) θ • F (x,i.val))-F (x,θ)‖<ε := by
  obtain ⟨B₀,hB₀⟩ := (isCompact_univ : IsCompact (univ : Set (X×Torus p))).bddAbove_image hF.norm.continuousOn
  let B := max 1 B₀
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  have bound (z : X×Torus p) : ‖F z‖≤B := (hB₀ ⟨z,mem_univ z,rfl⟩).trans (le_max_right _ _)
  obtain ⟨t,w,hw,hs,small⟩ := finite_sampling_partition F hF (ε/2) (by positivity)
  let N : ℝ := Fintype.card t
  have hN : 0≤N := by positivity
  let δ := ε/(4*(B+1)*(N+1))
  have hden : 0<4*(B+1)*(N+1) := by positivity
  have hδ : 0<δ := div_pos hε hden
  have hδeq : δ*(4*(B+1)*(N+1))=ε := div_mul_cancel₀ _ hden.ne'
  have cost : N*δ*B≤ε/4 := by
    have h := mul_le_mul_of_nonneg_left (show N*B≤(B+1)*(N+1) by nlinarith) hδ.le
    nlinarith [hδeq]
  choose c hc using fun i : t => scalar_uniform_approximation (w i) δ hδ
  refine ⟨t,c,?_⟩
  intro x θ
  let P : V := ∑ i : t,w i θ • F (x,i.val)
  have old : ‖P-F (x,θ)‖≤ε/2 :=
    sampling_partition_error F (fun i : t => i.val) (fun i => w i) hw hs _ (fun i θ h x => (small i θ h x).le) x θ
  have changed : ‖(∑ i : t,realPolynomial (c i) θ • F (x,i.val))-P‖≤ε/4 := by
    have eq : (∑ i : t,(realPolynomial (c i) θ-w i θ) • F (x,i.val)) =
        (∑ i : t,realPolynomial (c i) θ • F (x,i.val))-P := by
      simp only [sub_smul,Finset.sum_sub_distrib,P]
    rw [← eq]
    calc
      _ ≤ ∑ i : t,‖(realPolynomial (c i) θ-w i θ) • F (x,i.val)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : t,δ*B := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hc i θ).le (bound (x,i.val)) (norm_nonneg _) hδ.le
      _ = N*δ*B := by simp [N,mul_assoc]
      _ ≤ ε/4 := cost
  have triangle : ‖(∑ i : t,realPolynomial (c i) θ • F (x,i.val))-F (x,θ)‖ ≤
      ‖(∑ i : t,realPolynomial (c i) θ • F (x,i.val))-P‖+‖P-F (x,θ)‖ := by
    calc
      _ = ‖((∑ i : t,realPolynomial (c i) θ • F (x,i.val))-P)+(P-F (x,θ))‖ := by
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The approximation preserves every linear fiber constraint shared
by the actual samples, including a material-dependent normal subspace. -/
theorem samples_mem_fiber {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : X → Submodule ℝ V) (F : X×Torus p → V) (hF : ∀ x θ,F (x,θ)∈S x)
    (t : Finset (Torus p)) (c : t → Frequency p →₀ ℂ) (x : X) (θ : Torus p) :
    (∑ i : t,realPolynomial (c i) θ • F (x,i.val))∈S x :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hF x i.val)

/-- Every derivative order of the slow field is inherited from the
same finitely many samples. Angular approximation introduced no slow
selection function. -/
theorem sampled_slow_smooth {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X×Torus p → V) (U : Set X) (hF : ∀ θ,ContDiffOn ℝ ∞ (fun x => F (x,θ)) U)
    (t : Finset (Torus p)) (c : t → Frequency p →₀ ℂ) (θ : Torus p) :
    ContDiffOn ℝ ∞ (fun x => ∑ i : t,realPolynomial (c i) θ • F (x,i.val)) U :=
  ContDiffOn.sum fun i _ => contDiffOn_const.smul (hF i.val)

/-- Joint smoothness on the actual slow chart and every real angle
lift. The same fixed angular samples are used for all derivatives. -/
theorem sampled_joint_smooth {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X×Torus p → V) (U : Set X) (hF : ∀ θ,ContDiffOn ℝ ∞ (fun x => F (x,θ)) U)
    (t : Finset (Torus p)) (c : t → Frequency p →₀ ℂ) :
    ContDiffOn ℝ ∞ (fun z : X×(Fin p → ℝ) =>
      ∑ i : t,realPolynomial (c i) (fun j => (z.2 j : Real.Angle)) • F (z.1,i.val)) (U×ˢ univ) := by
  apply ContDiffOn.sum
  intro i _
  exact ((realPolynomial_lift_smooth (c i)).comp contDiff_snd).contDiffOn.smul
    ((hF i.val).comp contDiff_fst.contDiffOn (fun _ hz => hz.1))

theorem sampled_joint_smoothAt {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X×Torus p → V) (x : X) (v : Fin p → ℝ)
    (hF : ∀ θ,ContDiffAt ℝ ∞ (fun x => F (x,θ)) x)
    (t : Finset (Torus p)) (c : t → Frequency p →₀ ℂ) :
    ContDiffAt ℝ ∞ (fun z : X×(Fin p → ℝ) =>
      ∑ i : t,realPolynomial (c i) (fun j => (z.2 j : Real.Angle)) • F (z.1,i.val)) (x,v) := by
  apply ContDiffAt.sum
  intro i _
  have sample : ContDiffAt ℝ ∞ (fun q : X×(Fin p → ℝ) => F (q.1,i.val)) (x,v) :=
    ContDiffAt.comp (f := fun q : X×(Fin p → ℝ) => q.1)
      (g := fun y : X => F (y,i.val)) (x,v) (hF i.val) contDiffAt_fst
  exact ((realPolynomial_lift_smooth (c i)).comp contDiff_snd).contDiffAt.smul
    sample

#print axioms scalar_uniform_approximation
#print axioms sampled_fourier_expansion
#print axioms compact_family_uniform_approximation
#print axioms samples_mem_fiber
#print axioms sampled_slow_smooth
#print axioms sampled_joint_smooth

end CriticalEmbedding.Coefficients.AngularPolynomial

