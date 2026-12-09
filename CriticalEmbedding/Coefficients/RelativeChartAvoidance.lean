import CriticalEmbedding.Coefficients.RelativeRootTranslations
import CriticalEmbedding.Coefficients.NativeSmoothSmallEndpoint

/-! Relative general position in finite dimensional target charts.
Continuous compact tests may have arbitrary prescribed continuous traces.
The deformation fixes a neighborhood of their whole prescribed set. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter MeasureTheory Module Manifold
open scoped Classical Topology ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem smooth_low_image {k : ℕ} (U : Set X) (op : IsOpen U) (f : X → Fin k → ℝ)
    (smooth : ContDiffOn ℝ ∞ f U) (dim : Module.finrank ℝ X<k) : volume (f '' U)=0 := by
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume U f
  intro x hx
  let F : X → ℝ := fun _ => 0
  have eq : ContDiffOn ℝ ∞ F U := contDiffOn_const
  have d : Module.finrank ℝ X<k+Module.finrank ℝ (fderiv ℝ F x).toLinearMap.range := by omega
  obtain ⟨V,hV,mem,_,null⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    op eq smooth hx (show F x=0 from rfl) d
  have sub : U ∩ V ⊆ V ∩ F ⁻¹' {0} := fun _ ht => ⟨ht.2,rfl⟩
  exact ⟨V,hV,mem,measure_mono_null (Set.image_mono sub) null⟩

/-- A single translation avoids all covered images on the entire smooth
test. The relevant map is the difference of the covering chart and test. -/
theorem smoothImagesIn.ae_translate_on {S T : Set Y} {b k : ℕ}
    (cover : smoothImagesIn S T (fun d => d+b≤Module.finrank ℝ Y))
    (coord : (Fin k → ℝ) ≃L[ℝ] Y) (U : Set X) (op : IsOpen U) (test : X → Y) (smooth : ContDiffOn ℝ ∞ test U)
    (dim : Module.finrank ℝ X<b) : ∀ᵐ v : Fin k → ℝ,∀ x∈U,coord v+test x∉S := by
  obtain ⟨A,countable,charts,hits⟩ := cover
  letI : Countable A := countable.to_subtype
  let bad (e : A) : Set (Fin k → ℝ) :=
    (fun q : (Fin e.val.1 → ℝ)×X => coord.symm (e.val.2.2 q.1-test q.2)) ''
      ((e.val.2.1)×ˢU)
  have kdim : k=Module.finrank ℝ Y := by simpa only [Module.finrank_fin_fun] using coord.toLinearEquiv.finrank_eq
  have null (e : A) : volume (bad e)=0 := by
    obtain ⟨price,openU,sm,_⟩ := charts e.val e.property
    let D : Set ((Fin e.val.1 → ℝ) × X) := e.val.2.1 ×ˢ U
    have left : ContDiffOn ℝ ∞ (fun q : (Fin e.val.1 → ℝ) × X => e.val.2.2 q.1) D :=
      sm.comp contDiff_fst.contDiffOn (fun _ h => h.1)
    have right : ContDiffOn ℝ ∞ (fun q : (Fin e.val.1 → ℝ) × X => test q.2) D :=
      smooth.comp contDiff_snd.contDiffOn (fun _ h => h.2)
    refine smooth_low_image D (openU.prod op)
      (fun q => coord.symm (e.val.2.2 q.1 - test q.2))
      (coord.symm.contDiff.comp_contDiffOn (left.sub right)) ?_
    rw [Module.finrank_prod,Module.finrank_fin_fun]
    omega
  have union_null : volume (⋃ e : A, bad e) = 0 := measure_iUnion_null null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp union_null] with v hv
  intro x hx hit
  obtain ⟨e,he,t,ht,eq⟩ := mem_iUnion₂.mp (hits hit)
  apply hv
  apply mem_iUnion.mpr
  refine ⟨⟨e,he⟩,(t,x),⟨ht,hx⟩,?_⟩
  change coord.symm (e.2.2 t - test x) = v
  rw [eq,add_sub_cancel_right,coord.symm_apply_apply]

/-- Each source chart has its own dimension. Shared faces and points
have one common translation in the target chart. -/
theorem smoothImagesIn.ae_translate_covered {S T : Set Y} {K : Set X} {b k : ℕ}
    (cover : smoothImagesIn S T (fun d => d+b≤Module.finrank ℝ Y))
    (sources : smoothImagesIn K univ (fun d => d<b))
    (coord : (Fin k → ℝ) ≃L[ℝ] Y) (test : X → Y) (smooth : ContDiff ℝ ∞ test) :
    ∀ᵐ v : Fin k → ℝ,∀ x∈K,coord v+test x∉S := by
  obtain ⟨A,countable,chart,hits⟩ := sources
  letI : Countable A := countable.to_subtype
  have piece (e : A) : ∀ᵐ v : Fin k → ℝ,∀ t∈e.val.2.1,coord v+test (e.val.2.2 t)∉S := by
    obtain ⟨cost,op,sm,_⟩ := chart e.val e.property
    exact cover.ae_translate_on coord e.val.2.1 op (test ∘ e.val.2.2)
      (smooth.comp_contDiffOn sm) (by simpa only [Module.finrank_fin_fun] using cost)
  filter_upwards [ae_all_iff.mpr piece] with v hv
  intro x hx
  obtain ⟨e,he,t,ht,rfl⟩ := mem_iUnion₂.mp (hits hx)
  exact hv ⟨e,he⟩ t ht

theorem smoothImagesIn.of_domain_dimension (K : Set X) {b : ℕ} (dim : Module.finrank ℝ X<b) :
    smoothImagesIn K univ (fun d => d<b) := by
  let d := Module.finrank ℝ X
  let coord : (Fin d → ℝ) ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  let e : Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → X) := ⟨d,univ,coord⟩
  refine ⟨{e},countable_singleton _,?_,?_⟩
  · intro q hq
    obtain rfl : q=e := hq
    exact ⟨dim,isOpen_univ,coord.contDiff.contDiffOn,subset_univ _⟩
  · intro x _
    exact mem_iUnion₂.mpr ⟨e,mem_singleton _,coord.symm x,mem_univ _,coord.apply_symm_apply _⟩

/-- Approximate a continuous test defined only on the compact subset.
The ambient chart is used for the approximating function, so a singular
simplex needs no ambient smooth or continuous extension. -/
theorem approximate_compact_chart_test (K : Set X) (hK : IsCompact K) (f : K → Y) (cont : Continuous f)
    (r : ℝ) (hr : 0<r) : ∃ g : X → Y,ContDiff ℝ ∞ g ∧ ∀ x : K,‖g x.val-f x‖<r := by
  classical
  have near (x : K) : ∃ s>0,Metric.ball x s⊆f ⁻¹' Metric.ball (f x) (r/2) := by
    have pre : f ⁻¹' Metric.ball (f x) (r / 2) ∈ 𝓝 x :=
      cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr)))
    exact Metric.mem_nhds_iff.mp pre
  choose size positive bound using near
  let U (x : K) := Metric.ball x.val (size x)
  have covers : K⊆⋃ x : K,U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (positive _)⟩
  obtain ⟨s,sub⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) covers
  have small : K⊆⋃ i : s,U i.val := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (sub hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hm⟩
  obtain ⟨χ,subord⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,X) hK.isClosed
    (fun i : s => U i.val) (fun _ => Metric.isOpen_ball) small
  let g (x : X) := ∑ i : s,χ i x • f i.val
  have term_smooth (i : s) :
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (fun x : X => χ i x • f i.val) :=
    (χ i).contMDiff.smul
      (contMDiff_const : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (fun _ : X => f i.val))
  have sm : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ g :=
    ContMDiff.sum (t := (Finset.univ : Finset s)) (fun i _ => term_smooth i)
  refine ⟨g,contMDiff_iff_contDiff.mp sm,?_⟩
  intro x
  have total : ∑ i : s,χ i x.val=1 := by simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one x.property
  have diff : g x.val-f x=∑ i : s,χ i x.val • (f i.val-f x) := by
    simp only [g,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total,one_smul]
  have each (i : s) : ‖χ i x.val • (f i.val-f x)‖≤χ i x.val*(r/2) := by
    by_cases zero : χ i x.val=0
    · simp [zero]
    have inU : x.val∈U i.val := subord i (subset_tsupport (χ i) zero)
    have ball_mem : x ∈ Metric.ball i.val (size i.val) := inU
    have close : dist (f x) (f i.val)<r/2 := bound i.val ball_mem
    rw [dist_comm,dist_eq_norm] at close
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (χ.nonneg i x.val)]
    exact mul_le_mul_of_nonneg_left close.le (χ.nonneg i x.val)
  calc
    ‖g x.val-f x‖ = ‖∑ i : s,χ i x.val • (f i.val-f x)‖ := congrArg norm diff
    _ ≤ ∑ i : s,‖χ i x.val • (f i.val-f x)‖ := norm_sum_le _ _
    _ ≤ ∑ i : s,χ i x.val*(r/2) := Finset.sum_le_sum fun i _ => each i
    _ = r/2 := by rw [← Finset.sum_mul,total,one_mul]
    _ < r := half_lt_self hr

private theorem compact_chart_tube {K : Set X} (B : Set K) (hB : IsCompact B) (f : K → Y) (cont : Continuous f)
    (V : Set Y) (openV : IsOpen V) (inside : MapsTo f B V) :
    ∃ r>0,∃ W : Set K,IsOpen W ∧ B⊆W ∧ ∀ x∈W,∀ v : Y,‖v‖<r → f x+v∈V := by
  let h : Continuous (fun q : Y×K => f q.2+q.1) := (cont.comp continuous_snd).add continuous_fst
  obtain ⟨U,W,openU,openW,zero,loc,works⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:Y))) hB
    (openV.preimage h) (show ({0}:Set Y)×ˢB⊆(fun q : Y×K => f q.2+q.1) ⁻¹' V by
      rintro ⟨v,x⟩ ⟨hv,hx⟩
      have hz : v=0 := hv
      simpa only [mem_preimage,hz,add_zero] using inside hx)
  obtain ⟨r,hr,all⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds (zero (mem_singleton _)))
  exact ⟨r,hr,W,openW,loc,fun x hx v hv => works ⟨all (by simpa only [Metric.mem_ball,dist_zero_right] using hv),hx⟩⟩

/-- A continuous test on an arbitrary compact subset of a Euclidean
domain deforms off the actual bad set, preserving every point in a
neighborhood of the specified compact boundary throughout the homotopy.
The homotopy stays inside the target chart and is uniformly small. -/
theorem smoothImagesIn.relative_compact_test {S T V : Set Y} {b : ℕ}
    (cover : smoothImagesIn S T (fun d => d+b≤Module.finrank ℝ Y))
    (openV : IsOpen V) (openGood : IsOpen (V \ S))
    (K : Set X) (hK : IsCompact K) (source : smoothImagesIn K univ (fun d => d<b)) (B : Set K) (hB : IsCompact B)
    (f : K → Y) (cont : Continuous f) (inV : ∀ x,f x∈V) (inG : MapsTo f B (V \ S))
    (tol : ℝ) (htol : 0<tol) :
    ∃ (H : unitInterval×K → Y) (W : Set K),Continuous H ∧ IsOpen W ∧ B⊆W ∧
      (∀ x,H (0,x)=f x) ∧ (∀ t,∀ x∈W,H (t,x)=f x) ∧
      (∀ t x,H (t,x)∈V ∧ ‖H (t,x)-f x‖<tol) ∧ (∀ x,H (1,x)∉S) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨r₀,hr₀,valid,_,all,keep⟩ := compact_chart_tube (univ : Set K) isCompact_univ f cont V openV (fun x _ => inV x)
  obtain ⟨r₁,hr₁,near,openNear,atB,safe⟩ := compact_chart_tube B hB f cont (V \ S) openGood inG
  let r := min tol (min r₀ r₁)
  have pos : 0<r := lt_min htol (lt_min hr₀ hr₁)
  have toTol : r≤tol := min_le_left _ _
  have toV : r≤r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have toG : r≤r₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,smooth,approx⟩ := approximate_compact_chart_test K hK f cont (r/2) (half_pos pos)
  let k := Module.finrank ℝ Y
  let coord : (Fin k → ℝ) ≃L[ℝ] Y := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  have good := cover.ae_translate_covered source coord g smooth
  let ball : Set (Fin k → ℝ) := coord ⁻¹' Metric.ball (0 : Y) (r / 2)
  have zero : (0:Fin k → ℝ)∈ball := by
    change coord 0∈_
    rw [map_zero]
    exact Metric.mem_ball_self (half_pos pos)
  have posMeasure : 0<volume ball := (Metric.isOpen_ball.preimage coord.continuous).measure_pos volume ⟨0,zero⟩
  obtain ⟨v,small,avoid⟩ := ((frequently_ae_mem_iff.mpr posMeasure.ne').and_eventually good).exists
  have sv : ‖coord v‖<r/2 := by simpa only [ball,mem_preimage,Metric.mem_ball,dist_zero_right] using small
  let delta (x : K) := coord v+g x.val-f x
  have cdelta : Continuous delta :=
    ((continuous_const : Continuous (fun _ : K => coord v)).add
      (smooth.continuous.comp continuous_subtype_val)).sub cont
  have sd (x : K) : ‖delta x‖ < r := by
    change ‖coord v + g x.val - f x‖ < r
    calc
      ‖coord v + g x.val - f x‖ = ‖coord v + (g x.val - f x)‖ := by rw [add_sub_assoc]
      _ ≤ ‖coord v‖ + ‖g x.val - f x‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := add_lt_add sv (approx x)
      _ = r := by ring
  obtain ⟨area,openArea,same⟩ := isOpen_induced_iff.mp openNear
  have in_area (x : K) : x.val ∈ area ↔ x ∈ near := by
    change x ∈ Subtype.val ⁻¹' area ↔ x ∈ near
    rw [same]
  let bdy := Subtype.val '' B
  have compactB : IsCompact bdy := hB.image continuous_subtype_val
  have bArea : bdy⊆area := by
    rintro _ ⟨p,hp,rfl⟩
    exact (in_area p).mpr (atB hp)
  obtain ⟨menu,_,spec,elect⟩ := Continuation.existsCountableSmoothCutoffLibrary (M := X) 𝓘(ℝ,X)
  obtain ⟨β,inMenu,one,support⟩ := elect bdy area compactB openArea bArea
  let χ (x : K) := 1-β x.val
  have hχ (x : K) : χ x∈Icc (0:ℝ) 1 := by
    obtain ⟨l,h⟩ := (spec β inMenu).2.1 (mem_range_self x.val)
    exact ⟨sub_nonneg.mpr h,sub_le_self _ l⟩
  have cχ : Continuous χ := continuous_const.sub ((spec β inMenu).1.continuous.comp continuous_subtype_val)
  let W : Set K := Subtype.val ⁻¹' interior {x | β x=1}
  let move (t : unitInterval) (x : K) := (t.val*χ x) • delta x
  let H (q : unitInterval×K) := f q.2+move q.1 q.2
  have ctime : Continuous (fun q : unitInterval × K => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have cmove : Continuous (fun q : unitInterval×K => move q.1 q.2) :=
    (ctime.mul (cχ.comp continuous_snd)).smul (cdelta.comp continuous_snd)
  have sz (t : unitInterval) (x : K) : ‖move t x‖<r := by
    rw [move,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg t.property.1 (hχ x).1)]
    have le : t.val*χ x≤1 := (mul_le_of_le_one_right t.property.1 (hχ x).2).trans t.property.2
    exact (mul_le_of_le_one_left (norm_nonneg _) le).trans_lt (sd x)
  refine ⟨H,W,(cont.comp continuous_snd).add cmove,isOpen_interior.preimage continuous_subtype_val,
    fun x hx => one ⟨x,hx,rfl⟩,?_,?_,?_,?_⟩
  · intro x
    simp [H,move]
  · intro t x hx
    have eq : β x.val=1 := interior_subset (s := {y : X | β y = 1}) hx
    simp [H,move,χ,eq]
  · intro t x
    refine ⟨keep x (all (mem_univ _)) _ ((sz t x).trans_le toV),?_⟩
    simpa only [H,add_sub_cancel_left] using (sz t x).trans_le toTol
  · intro x
    by_cases live : β x.val=0
    · have eq : H (1,x)=coord v+g x.val := by
        change f x+((1:ℝ)*(1-β x.val)) • (coord v+g x.val-f x)=coord v+g x.val
        simp only [live,sub_zero,one_mul,one_smul]
        abel
      rw [eq]
      exact avoid x.val x.property
    · have hx : x.val∈area := support (subset_tsupport β live)
      have mem : x∈near := (in_area x).mp hx
      exact (safe x mem _ ((sz 1 x).trans_le toG)).2

#print axioms smoothImagesIn.ae_translate_covered
#print axioms approximate_compact_chart_test
#print axioms smoothImagesIn.relative_compact_test

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
