import CriticalEmbedding.Feedback.FreshCenterFlight
import CriticalEmbedding.Feedback.FreshAngularShell
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature

noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {n m : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "X₀" => CriticalEmbedding.E n
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)
local notation "Pos₀" => {v : ℝ // 0 < v}



local notation "T₀" => (((ℝ × (X₀ × Z)) × X₀) × X₀)
local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)

abbrev freshGridObservation (h : ℝ) : X₀ →L[ℝ] T₀ :=
  freshOffsetTangent (P:=X₀ × Z) h

def freshGridMotion (h : ℝ) : X₀ →L[ℝ] T₀ :=
  (((0 : X₀ →L[ℝ] ℝ).prod (((-h) • ContinuousLinearMap.id ℝ X₀).prod
    (0 : X₀ →L[ℝ] Z))).prod (0 : X₀ →L[ℝ] X₀)).prod
    (ContinuousLinearMap.id ℝ X₀)

theorem fresh_grid_axes {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    ‖freshGridObservation (n:=n) (Z:=Z) h‖ ≤ 1 ∧
    ‖freshGridMotion (n:=n) (Z:=Z) h‖ ≤ 1 := by
  have cost (u : X₀) : h * ‖u‖ ≤ ‖u‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hh.2
  constructor
  · exact fresh_offset_tangent_norm h hh.1 hh.2
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖((((0:ℝ),((-h) • u,(0:Z))),(0:X₀)),u)‖ ≤ 1*‖u‖
    simp only [Prod.norm_def,norm_zero,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg hh.1,one_mul,max_le_iff]
    exact ⟨⟨⟨norm_nonneg _,cost u,norm_nonneg _⟩,norm_nonneg _⟩,le_rfl⟩

/-- Exact observing jet at a fixed lattice address, expressed in the
normalized material chart. The observation derivative is not the
derivative along the moving centre. -/
theorem fresh_grid_fiber (E : T₀ → ℝ) (w : Pos₀) (h : ℝ) (x : X₀) (z : Z)
    (E' : X₀ × X₀ → ℝ) (f : X₀ → ℝ)
    (matchE : ∀ y : X₀, let c := x-((w:ℝ)*h) • y
      (fun v => E' (c,v)) =ᶠ[𝓝 y]
        (fun v => f c * E (((h,(c,z)),c+((w:ℝ)*h) • v),v)))
    (smooth : ∀ c Y,ContDiffAt ℝ ∞ E (((h,(c,z)),x),Y)) (k : ℕ) :
    shiftedBanachSource (frozenSiteTensor E' k) ((w:ℝ)*h) x =
      fun y : X₀ => f (x-((w:ℝ)*h) • y) •
        freshReceiverAxis (freshCenterZoom E w x (x,z)) (freshGridObservation h)
          (freshGridMotion h) (((h,0),0),0) k y := by
  funext y
  let c := x-((w:ℝ)*h) • y
  let U := freshCenterZoom E w x (x,z)
  let A := freshGridMotion (Z:=Z) (n:=n) h
  let B := freshOffsetTangent (n:=n) (P:=X₀ × Z) h
  let p := ((-h) • y,(0:Z))
  let offset := (-h) • y
  have track : (x,z)+(w:ℝ) • p = (c,z) := by
    apply Prod.ext
    · change x+(w:ℝ) • ((-h) • y) = c
      rw [smul_smul,mul_neg,neg_smul]
      exact (sub_eq_add_neg x _).symm
    · simp [p]
  have zero : offset + h • y = 0 := by simp [offset]
  have reg : ContDiffAt ℝ ∞ U (((h,p),offset+h • y),y) := by
    apply ContDiffAt.comp (g:=E)
      (f:=fun t:T₀ => (((t.1.1.1,(x,z)+(w:ℝ) • t.1.1.2),x+(w:ℝ) • t.1.2),t.2))
    · simpa only [track,zero,smul_zero,add_zero] using smooth c y
    · fun_prop
  let u := fun v : X₀ => U (((h,p),offset+h • v),v)
  have read : (fun v => E' (c,v)) =ᶠ[𝓝 y] (f c • u) := by
    refine (matchE y).trans (Filter.Eventually.of_forall ?_)
    intro v
    have center : x+(w:ℝ) • (offset+h • v) = c+((w:ℝ)*h) • v := by
      simp only [offset,c,smul_add,smul_smul,smul_neg,neg_smul,sub_eq_add_neg,add_assoc]
    simp only [Pi.smul_apply,smul_eq_mul,u,U,freshCenterZoom,track,center]
    rfl
  have su : ContDiffAt ℝ k u y :=
    (reg.comp (f:=fun v:X₀ => (((h,p),offset+h • v),v)) y (by fun_prop)).of_le (by simp)
  have same : (((h,0),0),0) + A y = (((h,p),offset+h • y),y) := by
    simp [A,freshGridMotion,p,offset]
  change iteratedFDeriv ℝ k (fun v => E' (c,v)) y =
    f c • (iteratedFDeriv ℝ k U ((((h,0),0),0)+A y)).compContinuousLinearMap (fun _ => B)
  rw [(read.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_smul_apply su,same]
  exact congrArg (fun g : X₀ [×k]→L[ℝ] ℝ => f c • g) (fresh_track_affine U p offset y h h k reg)


/-- Neither centre-translation nor observation-motion has norm greater
than one in normalized variables. Their product with the actual spatial
amplitude therefore keeps the budget of the same positive-width law. -/
theorem fresh_grid_fiber_price (E : T₀ → ℝ) (w : Pos₀) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (x : X₀) (z : Z) (H : X₀ × X₀ → ℝ) (f : X₀ → ℝ)
    (matchE : ∀ y : X₀, let c := x-((w:ℝ)*h) • y
      (fun v => H (c,v)) =ᶠ[𝓝 y]
        (fun v => f c * E (((h,(c,z)),c+((w:ℝ)*h) • v),v)))
    (smooth : ∀ c Y, ContDiffAt ℝ ∞ E (((h,(c,z)),x),Y))
    (k N : ℕ) {c F C : ℝ} (cn : 0 ≤ C)
    (sf : ContDiff ℝ ∞ f) (price : WeightedJetBound N w univ f F)
    (paid : ∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ N+k,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,z)) (((h,v),0),Y)‖ ≤
        C * Real.exp (-c*‖Y‖^2)) :
    ∀ j ≤ N, ∀ y : X₀, ‖iteratedFDeriv ℝ j
      (shiftedBanachSource (frozenSiteTensor H k) ((w:ℝ)*h) x) y‖ ≤
        ((2:ℝ)^N*F*C) * Real.exp (-c*‖y‖^2) := by
  rw [fresh_grid_fiber E w h x z H f matchE smooth k]
  intro j hj y
  let U := freshCenterZoom E w x (x,z)
  let A := freshGridMotion (Z:=Z) (n:=n) h
  let B := freshGridObservation (Z:=Z) (n:=n) h
  let p : T₀ := (((h,0),0),0)
  let g := freshReceiverAxis U B A p k
  obtain ⟨bd,ad⟩ := fresh_grid_axes (n:=n) (Z:=Z) hh
  have base (v : X₀) : p+A v = (((h,((-h) • v,0)),0),v) := by
    simp [p,A,freshGridMotion]
  have reg (v : X₀) : ContDiffAt ℝ ∞ U (p+A v) := by
    rw [base]
    apply ContDiffAt.comp (g:=E)
      (f:=fun t:T₀ => (((t.1.1.1,(x,z)+(w:ℝ) • t.1.1.2),x+(w:ℝ) • t.1.2),t.2))
    · simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] using
        smooth (x+(w:ℝ) • ((-h) • v)) v
    · fun_prop
  have sg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr (fun v =>
    (fresh_receiver_axis U B A p k v (reg v) 0).1)
  have gj : JetBudget N w₁ univ {y} g (C * Real.exp (-c*‖y‖^2)) := by
    refine ⟨sg.contDiffOn.of_le (by simp),by positivity,?_⟩
    intro i hi r hr
    have same : r=y := hr
    subst r
    simp only [one_pow,one_mul]
    refine (fresh_receiver_axis U B A p k y (reg y) i).2.trans ?_
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) bd)).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ad)).trans ?_
    rw [base]
    exact paid _ _ _ (Nat.add_le_add_right hi k)
  let L := (-((w:ℝ)*h)) • ContinuousLinearMap.id ℝ X₀
  have nl : ‖L‖ ≤ (w:ℝ) := by
    have wp := w.property
    unfold L
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (mul_nonneg wp.le hh.1)]
    exact (mul_le_of_le_one_right (mul_nonneg wp.le hh.1) ContinuousLinearMap.norm_id_le).trans
      (mul_le_of_le_one_right wp.le hh.2)
  have fj : JetBudget N w₁ univ {y} (fun v => f (x-((w:ℝ)*h) • v)) F := by
    have rep : (fun v => f (x-((w:ℝ)*h) • v)) = (fun v => f (x+L v)) := by
      funext v
      simp [L,sub_eq_add_neg]
    rw [rep]
    refine ⟨((sf.comp (by fun_prop : ContDiff ℝ ∞ (fun v => x+L v))).of_le
      (by simp)).contDiffOn,price.1,?_⟩
    intro i hi r hr
    simp only [one_pow,one_mul]
    exact (fresh_slice_jet f L x r sf.contDiffAt i).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nl i)
        (norm_nonneg _)).trans (by rw [mul_comm]; exact price.2 i hi _ (mem_univ _)))
  have full := JetBudget.bilinear isOpen_univ (subset_univ _)
    (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le fj gj
  have out := full.2.2 j hj y (mem_singleton y)
  rw [mul_assoc ((2:ℝ)^N*F) C]
  simpa only [one_pow,one_mul,ContinuousLinearMap.lsmul_apply] using out


section Average
variable {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {U B : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Keep the continuous parameter *before* freezing the center or angle. -/
theorem fresh_grid_on_law (F : Z × U → B) (sf : ContDiff ℝ ∞ F)
    (ν : Measure Θ) [IsFiniteMeasure ν] (key : Θ → Z) (ck : Continuous key) :
    let E := fun u => ∫ θ, F (key θ,u) ∂ν
    ContDiff ℝ ∞ E ∧ ∀ k x,
      iteratedFDeriv ℝ k E x = ∫ θ, iteratedFDeriv ℝ k (fun u => F (key θ,u)) x ∂ν := by
  intro E
  let obs (m : ℕ) : NativeMeanObservation Θ U B m := {
    domain := univ
    openDomain := isOpen_univ
    window := ∅
    compact := isCompact_empty
    inside := empty_subset _
    field := fun θ u => F (key θ,u)
    regular := fun _ => (sf.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    joint := by
      intro k hk
      let L := ContinuousLinearMap.inr ℝ Z U
      let pull : ((Z × U) [×k]→L[ℝ] B) →L[ℝ] (U [×k]→L[ℝ] B) :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
      have c : Continuous (fun t : U × Θ => (key t.2,t.1)) :=
        (ck.comp continuous_snd).prodMk continuous_fst
      apply (pull.continuous.comp ((sf.iteratedFDeriv_right (m:=∞) (i:=k)
        (by simp)).continuous.comp c)).continuousOn.congr
      intro p hp
      have act (u : U) : (key p.2,(0:U)) + L u = (key p.2,u) := by simp [L]
      have sl := material_affine_slice_jet F sf (key p.2,0) L p.1 k
      simp only [act] at sl
      exact sl }
  refine ⟨contDiff_infty.mpr (fun k => contDiffOn_univ.mp ((obs k).mean_regular ν)),?_⟩
  intro k x
  exact (obs k).mean_jet ν k (by omega) (mem_univ x)

variable {ν : Measure Θ} [IsProbabilityMeasure ν] {key : Θ → Z}

/-- The center, shifted offset and *all* observation slots use one
and the same angular law. This is not a selection of a new quadrature
depending on a derivative. -/
theorem fresh_grid_mixed_average (F : Z × (X₀ × X₀) → ℝ) (sf : ContDiff ℝ ∞ F)
    (ck : Continuous key) (d : ℝ) (x : X₀) (k j : ℕ) (y : X₀) :
    let G := fun p => ∫ θ, F (key θ,p) ∂ν
    iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor G k) d x) y =
      ∫ θ, iteratedFDeriv ℝ j
        (shiftedBanachSource (frozenSiteTensor (fun p => F (key θ,p)) k) d x) y ∂ν := by
  intro G
  let L := (ContinuousLinearMap.inr ℝ Z (X₀ × X₀)).comp
    (ContinuousLinearMap.inr ℝ X₀ X₀)
  let pull : ((Z × (X₀ × X₀)) [×k]→L[ℝ] ℝ) →L[ℝ] (X₀ [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  let J := fun p : Z × X₀ =>
    shiftedBanachSource (frozenSiteTensor (fun v => F (p.1,v)) k) d x p.2
  have sj : ContDiff ℝ ∞ J := by
    let h := fun p : Z × X₀ => (p.1,(x-d • p.2,p.2))
    have sh : ContDiff ℝ ∞ h := by unfold h; fun_prop
    have same : J = pull ∘ (iteratedFDeriv ℝ k F ∘ h) := by
      funext p
      let b := (p.1,(x-d • p.2,(0:X₀)))
      have act (u : X₀) : b+L u = (p.1,(x-d • p.2,u)) := by simp [L,b]
      have sl := material_affine_slice_jet F sf b L p.2 k
      simp only [act] at sl
      exact sl
    rw [same]
    exact pull.contDiff.comp ((sf.iteratedFDeriv_right (m:=∞) (i:=k)
      (by simp)).comp sh)
  have axis : shiftedBanachSource (frozenSiteTensor G k) d x = fun v =>
      ∫ θ, J (key θ,v) ∂ν := by
    funext v
    let B := fun p : Z × X₀ => F (p.1,(x-d • v,p.2))
    have sb : ContDiff ℝ ∞ B := sf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    exact (fresh_grid_on_law B sb ν key ck).2 k v
  rw [axis]
  exact (fresh_grid_on_law J sj ν key ck).2 j y

end Average


open CriticalEmbedding.Endpoint.PrimaryGaussianTransport

/-- Extend only on the observation side. There is no compact support
assumption on the uncut offset tail. -/
def freshGridSheet (E : T₀ → ℝ) (f χ : X₀ → ℝ) (h d : ℝ) (p : Z × (X₀ × X₀)) : ℝ :=
  let t := p.2.1+d • p.2.2
  χ t * (f p.2.1 * E (((h,(p.2.1,p.1)),t),p.2.2))

theorem fresh_grid_sheet (E : T₀ → ℝ) (f : X₀ → ℝ) (h d : ℝ) (x : X₀)
    (O : Set X₀) (op : IsOpen O) (hx : x ∈ O) (sf : ContDiff ℝ ∞ f)
    (regular : ∀ t ∈ O, ∀ p : X₀ × Z, ∀ y, ContDiffAt ℝ ∞ E (((h,p),t),y)) :
    ∃ χ : X₀ → ℝ, χ =ᶠ[𝓝 x] (fun _ => 1) ∧ ContDiff ℝ ∞ (freshGridSheet E f χ h d) := by
  obtain ⟨χ,V,sχ,_,body,_,ov,iv,unit⟩ :=
    exists_buffer_cutoff (isCompact_singleton (x:=x)) op (singleton_subset_iff.mpr hx)
  refine ⟨χ,?_,?_⟩
  · filter_upwards [ov.mem_nhds (iv (mem_singleton x))] with v hv; exact unit hv
  let L := fun v : Z × (X₀ × X₀) => v.2.1+d • v.2.2
  let σ := fun v : Z × (X₀ × X₀) => (((h,(v.2.1,v.1)),L v),v.2.2)
  have cl : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have sl : ContDiff ℝ ∞ σ := by unfold σ; fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases yes : L v ∈ tsupport χ
  · exact (sχ.comp cl).contDiffAt.mul
      ((sf.comp (contDiff_fst.comp contDiff_snd)).contDiffAt.mul
        ((regular _ (body yes) (v.2.1,v.1) v.2.2).comp v sl.contDiffAt))
  have same : freshGridSheet E f χ h d =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
    filter_upwards [(cl.continuous.continuousAt (x:=v)).preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds yes)] with y hy
    change χ (L y)*_ = (0:ℝ)
    rw [image_eq_zero_of_notMem_tsupport (show L y ∉ tsupport χ from hy),zero_mul]
  exact contDiffAt_const.congr_of_eventuallyEq same

theorem fresh_grid_sheet_read (E : T₀ → ℝ) (f χ : X₀ → ℝ) (h d : ℝ) (x : X₀)
    (unit : χ =ᶠ[𝓝 x] fun _ => 1) (z : Z) (y : X₀) :
    let t := x-d • y
    (fun v => freshGridSheet E f χ h d (z,(t,v))) =ᶠ[𝓝 y]
      (fun v => f t * E (((h,(t,z)),t+d • v),v)) := by
  intro t
  have seen : ContinuousAt (fun v : X₀ => t+d • v) y := by fun_prop
  have back : t+d • y = x := sub_add_cancel _ _
  have flat := unit.comp_tendsto (show Tendsto (fun v : X₀ => t+d • v) (𝓝 y) (𝓝 x) by
    simpa only [back] using seen.tendsto)
  filter_upwards [flat] with v hv
  change χ (t+d • v) = 1 at hv
  simp only [freshGridSheet,hv,one_mul]


section PositiveAverage
variable {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Native physical spatial estimate for the **same** angular integral.
One clip for every site and angle, removable as a germ at the observer. -/
theorem fresh_grid_spatial (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w r : Pos₀) (h : ℝ), h ∈ Ioc (0:ℝ) 1 →
      let d := (w:ℝ)*h
      (r:ℝ) ≤ d → ∀ (K : Set X₀) (ck : IsCompact K)
      (x : X₀) (f χ : X₀ → ℝ) (F : ℝ), ContDiff ℝ ∞ f →
      (∀ t ∉ K, f t = 0) → WeightedJetBound (N+n+1) w univ f F →
      χ =ᶠ[𝓝 x] (fun _ => 1) → ∀ (E : T₀ → ℝ) (c A : ℝ), 0 < c → 0 ≤ A →
      ∀ (k : ℕ) (ν : Measure Θ) [IsProbabilityMeasure ν] (key : Θ → Z), Continuous key →
      (∀ p Y, ContDiffAt ℝ ∞ E (((h,p),x),Y)) →
      (∀ t : Z, ∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ N+n+1+k,
        ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,t)) (((h,v),0),Y)‖ ≤
          A * Real.exp (-c*‖Y‖^2)) →
      let H := freshGridSheet E f χ h d
      let G := fun p => ∫ θ, H (key θ,p) ∂ν
      ContDiff ℝ ∞ H →
      (w:ℝ)^k * ‖iteratedFDeriv ℝ k
        (physicalLatticeError (physicalLatticeSites K ck r) r d G) x‖ ≤
        ((w:ℝ)/d)^k*(C*((r:ℝ)/d)^N) * (((N+n+1+1:ℕ):ℝ) *
          ∫ y : X₀, ((2:ℝ)^(N+n+1)*F*A)*Real.exp (-c*‖y‖^2)) := by
  obtain ⟨C,cp,lattice⟩ := exists_physicalLattice_fullJet_price.{0} n N
  refine ⟨C,cp,?_⟩
  intro w r h hh d rd K ck x f χ F sf off fj unit E c A pc an k ν _ key
    ks regular paid H G sh
  have hd : 0 < d := mul_pos w.property hh.1
  have sg : ContDiff ℝ ∞ G := (fresh_grid_on_law H sh ν key ks).1
  have dead : ∀ t ∉ K,∀ y,G (t,y)=0 := by
    intro t ht y
    simp only [G,H,freshGridSheet,off t ht,zero_mul,mul_zero,integral_zero]
  have jet := lattice K ck r ℝ G sg dead ⟨d,hd⟩ rd w w.property.le k x
  apply jet.trans
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg (div_nonneg w.property.le hd.le) _)
      (mul_nonneg cp.le (pow_nonneg (div_nonneg r.property.le hd.le) _)))
  let g := fun y : X₀ => ((2:ℝ)^(N+n+1)*F*A)*Real.exp (-c*‖y‖^2)
  have good : Integrable g := (integrable_floor_gaussian n pc).const_mul _
  calc
    _ ≤ ∑ _j ∈ Finset.range (N+n+1+1),∫ y,g y := by
      apply Finset.sum_le_sum
      intro j hj
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) good ?_
      apply ae_of_all
      intro y
      have mean := fresh_grid_mixed_average (ν:=ν) H sh ks d x k j y
      change ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor
        (fun p => ∫ θ, H (key θ,p) ∂ν) k) d x) y‖ ≤ g y
      rw [mean]
      have mass : ν.real univ = 1 := by simp
      conv_rhs => rw [← mul_one (g y),← mass]
      apply norm_integral_le_of_norm_le_const
      apply ae_of_all
      intro θ
      exact fresh_grid_fiber_price E w ⟨hh.1.le,hh.2⟩ x (key θ)
        (fun p => H (key θ,p)) f (fresh_grid_sheet_read E f χ h d x unit (key θ))
        (fun t => regular (t,key θ)) k (N+n+1) an sf fj (paid (key θ))
        j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) y
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,g]

end PositiveAverage

#print axioms fresh_grid_fiber_price
#print axioms fresh_grid_mixed_average
#print axioms fresh_grid_spatial
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
