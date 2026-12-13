import CriticalEmbedding.Coefficients.NativeMarkedStressSections
import CriticalEmbedding.Coefficients.NativeMovingStressMarks
import CriticalEmbedding.Coefficients.NativeRegularSignedGroups

/-! Compactness of the prescribed unit stresses in the original marked
kernel. The chart shell is bounded using the true metric of its
physical tensor. Local lifts cover both closed pulse endpoints. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

/-- A compact base bounds the unit shell of a continuous field of positive
quadratic forms, including a zero-dimensional model fiber. -/
theorem compact_energy_shell {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (E : X×V → ℝ) (co : Continuous E)
    (positive : ∀ x v,v≠0 → 0<E (x,v))
    (scale : ∀ x (v : V) (r : ℝ),E (x,r • v)=r*r*E (x,v)) :
    IsCompact {w | E w=1} := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let S := (univ : Set X) ×ˢ Metric.sphere (0:V) 1
  have compact : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have floor : ∃ c : ℝ,0<c ∧ ∀ w∈S,c≤E w := by
    by_cases live : S.Nonempty
    · obtain ⟨w,hw,low⟩ := compact.exists_isMinOn live co.continuousOn
      have one : ‖w.2‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hw.2
      have nz : w.2≠0 := fun h => by rw [h,norm_zero] at one; norm_num at one
      exact ⟨E w,positive w.1 w.2 nz,fun _ h => low h⟩
    · exact ⟨1,zero_lt_one,fun w hw => (live ⟨w,hw⟩).elim⟩
  obtain ⟨c,hc,lower⟩ := floor
  apply (isCompact_univ.prod (isCompact_closedBall (0:V) (1+c⁻¹))).of_isClosed_subset
    (isClosed_eq co continuous_const)
  rintro ⟨x,v⟩ hv
  change E (x,v)=1 at hv
  refine ⟨mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases small : ‖v‖≤1
  · linarith [inv_pos.mpr hc]
  have hn : 0<‖v‖ := by linarith
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖=1 := by
    rw [show ‖u‖=‖‖v‖⁻¹‖*‖v‖ from norm_smul _ _,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have back : ‖v‖ • u=v := by simp only [u,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have estimate := lower (x,u) ⟨mem_univ _,by simpa only [Metric.mem_sphere,dist_zero_right] using hu⟩
  have h := scale x u ‖v‖
  rw [back,hv] at h
  have sq : c*‖v‖≤1 := by
    have larger := mul_le_mul_of_nonneg_left estimate (mul_nonneg hn.le hn.le)
    have monotone := mul_le_mul_of_nonneg_left (show ‖v‖≤‖v‖*‖v‖ by nlinarith) hc.le
    nlinarith only [h,larger,monotone]
  have single : ‖v‖≤1/c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
  rw [one_div] at single
  linarith

/-- A compact collection of fibers is assembled in the topology of
the original total space using only compact subsets of the unit shell. -/
private theorem compact_of_fiber_windows {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] (foot : Y → X) (K : Set Y)
    (charts : ∀ x,∃ (O : Set X) (S : Set Y),IsOpen O ∧ x∈O ∧ IsCompact S ∧ S⊆K ∧
      ∀ y∈K,foot y∈O → y∈S) : IsCompact K := by
  classical
  choose O S openO here compactS inside covered using charts
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover O openO (fun x _ => mem_iUnion.mpr ⟨x,here x⟩)
  have eq : K=⋃ i : t,S i.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hit,hy'⟩ := mem_iUnion₂.mp (ht (mem_univ (foot y)))
      exact mem_iUnion.mpr ⟨⟨i,hit⟩,covered i y hy hy'⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact inside i.val hi
  rw [eq]
  exact isCompact_iUnion fun i : t => compactS i.val

theorem fixed_unit_window_of_section {T L Y V : Type*}
    [MetricSpace T] [ProperSpace T] [TopologicalSpace L] [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set T} (openU : IsOpen U) (center : T) (hc : center∈U)
    (place : T → L) (foot : Y → L) (hs : LocalMarkSectionAt place center)
    (chart : U × V → Y) (cc : Continuous chart) (F : Y → ℝ) (cf : Continuous F)
    (rows : ∀ t : U,(∀ v,v≠0 → 0<F (chart (t,v))) ∧
      ∀ v (r : ℝ),F (chart (t,r • v))=r*r*F (chart (t,v)))
    (decode : ∀ t : U,∀ y,place t.val=foot y → ∃ v,chart (t,v)=y) :
    ∃ (O : Set L) (S : Set Y),IsOpen O ∧ place center∈O ∧ IsCompact S ∧
      S⊆{y | F y=1} ∧ ∀ y∈{y | F y=1},foot y∈O → y∈S := by
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds hc)
  let J := Metric.closedBall center (r/2)
  have hJ : IsCompact J := isCompact_closedBall center (r/2)
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have adm (t : J) : t.val∈U := inside (Metric.closedBall_subset_ball (half_lt_self hr) t.property)
  let fromJ (t : J) : U := ⟨t.val,adm t⟩
  let «π» (w : J × V) := chart (fromJ w.1,w.2)
  have co : Continuous «π» := cc.comp
    (((continuous_subtype_val.subtype_mk adm).comp continuous_fst).prodMk continuous_snd)
  let E (w : J × V) := F («π» w)
  have compact : IsCompact {w | E w=1} :=
    compact_energy_shell E (cf.comp co) (fun t => (rows (fromJ t)).1) (fun t => (rows (fromJ t)).2)
  have image := hs.image_mem_nhds (Metric.closedBall_mem_nhds center (half_pos hr))
  obtain ⟨O,sub,openO,present⟩ := mem_nhds_iff.mp image
  refine ⟨O,«π» '' {w | E w=1},openO,present,compact.image co,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hw
  · intro y hy hO
    obtain ⟨t,ht,hit⟩ := sub hO
    let t' : J := ⟨t,ht⟩
    obtain ⟨v,eq⟩ := decode (fromJ t') y hit
    refine ⟨(t',v),?_,eq⟩
    change F (chart (fromJ t',v))=1
    rw [eq]
    exact hy

private theorem continuous_in_fixed_chart {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Y Z) (f : X → Y) (inside : ∀ x,f x∈e.source)
    (g : X → Z) (cg : Continuous g) (rep : ∀ x,e (f x)=g x) : Continuous f := by
  have cont : Continuous (e.symm ∘ g) :=
    e.symm.continuousOn.comp_continuous cg (fun x => by
      rw [← rep x]
      exact e.map_source (inside x))
  have eq : e.symm ∘ g = f := by
    funext x
    exact (congrArg e.symm (rep x).symm).trans (e.left_inv (inside x))
  rw [eq] at cont
  exact cont

/-- Pulling a positive pairing back through coordinates of a subspace
preserves strict positivity and its exact quadratic scaling law. -/
theorem stress_energy_reindex {X V : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Submodule ℝ V}
    (L : X ≃ₗ[ℝ] S) (H : V →L[ℝ] V →L[ℝ] ℝ) (pos : ∀ v : V, v ≠ 0 → 0 < H v v) :
    let energy := fun v => H (L v).val (L v).val
    (∀ v, v ≠ 0 → 0 < energy v) ∧ ∀ v (r : ℝ), energy (r • v) = r*r*energy v := by
  intro energy
  constructor
  · intro v hv
    apply pos
    exact fun h => hv (L.injective ((Subtype.ext h).trans (map_zero L).symm))
  · intro v r
    have scaled : (L (r • v)).val = r • (L v).val := congrArg Subtype.val (L.map_smul r v)
    dsimp only [energy]
    rw [scaled]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

/- Keep the actual pack as a parameter. The topology and the coordinate
readout only use its foot and its value in the fixed chart. -/
private theorem compact_anchor_continuous {X M R F H : Type*} {E : M → Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace R]
    [TopologicalSpace H] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    {Q : TotalSpace F E × R → Prop} (pack : X → Subtype Q)
    (place : X → M × R) (cp : Continuous place)
    (hit : ∀ x, ((pack x).val.1.proj,(pack x).val.2) = place x)
    (tr : Bundle.Trivialization F (TotalSpace.proj (F:=F) (E:=E))) (a : F ≃ₜ H)
    (inside : ∀ x, (place x).1 ∈ tr.baseSet)
    (chart : X → H) (cc : Continuous chart)
    (realize : ∀ x, a (tr (pack x).val.1).2 = chart x) :
    Continuous pack := by
  let tensor := fun x => (pack x).val.1
  have foot (x : X) : (tensor x).proj = (place x).1 :=
    congrArg Prod.fst (hit x)
  have src (x : X) : tensor x ∈ tr.source := by
    apply tr.mem_source.mpr
    rw [foot x]
    exact inside x
  have rep (x : X) : tr (tensor x) = ((place x).1,a.symm (chart x)) :=
    Prod.ext ((tr.coe_fst (src x)).trans (foot x))
      (a.injective ((realize x).trans (a.apply_symm_apply _).symm))
  have ct : Continuous tensor := continuous_in_fixed_chart tr.toOpenPartialHomeomorph tensor src
    (fun x => ((place x).1,a.symm (chart x))) (cp.fst.prodMk (a.symm.continuous.comp cc)) rep
  have marks : Continuous (fun x => ((pack x).val.1.proj,(pack x).val.2)) := by
    rw [funext hit]
    exact cp
  exact (ct.prodMk marks.snd).subtype_mk (fun x => (pack x).property)

private theorem compact_chart_eval {X V H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : Set X) (A : X → V →L[ℝ] H) (sm : ContDiffOn ℝ ∞ A U) :
    Continuous (fun w : U × V => A w.1.val w.2) :=
  by
    have cx : Continuous (fun w : U × V => w.1.val) := continuous_subtype_val.comp continuous_fst
    exact (sm.continuousOn.comp_continuous cx (fun w => w.1.property)).clm_apply continuous_snd

private structure CompactChartRead {V K H : Type*} (frame : V ≃ K)
    (coord : K → H) (chart : V → H) : Prop where
  value : ∀ v, coord (frame v) = chart v

/- Read the mark, tensor and fixed chart from one equality of pairs.
The concrete pack is private to NativeMarkedStressSections. -/
private structure CompactDisplay {X V M R F H : Type*} {E : M → Type*}
    {Q : TotalSpace F E × R → Prop} (pack : X × V → Subtype Q)
    (place : X → M × R)
    (anchor : TotalSpace F E → H) (chart : X → V → H) : Prop where
  foot : ∀ w, ((pack w).val.1.proj,(pack w).val.2) = place w.1
  value : ∀ w, anchor (pack w).val.1 = chart w.1 w.2

private theorem compactDisplay_of_frame {X V M R F H : Type*} {E : M → Type*}
    {Q : TotalSpace F E × R → Prop} (pack : X × V → Subtype Q)
    (place : X → M × R) {K : X → Type*} (frame : ∀ x, V ≃ K x)
    (project : ∀ x, K x → E (place x).1)
    (anchor : TotalSpace F E → H) (coord : ∀ x, E (place x).1 → H)
    (chart : X → V → H)
    (same : ∀ x v, (pack (x,v)).val =
      (TotalSpace.mk' F (E:=E) (place x).1 (project x (frame x v)),(place x).2))
    (eval : ∀ x z, anchor (TotalSpace.mk' F (E:=E) (place x).1 z) = coord x z)
    (law : ∀ x, CompactChartRead (frame x) (fun z => coord x (project x z)) (chart x)) :
    CompactDisplay pack place anchor chart := by
  have first (x : X) (v : V) : (pack (x,v)).val.1 =
      TotalSpace.mk' F (E:=E) (place x).1 (project x (frame x v)) :=
    congrArg Prod.fst (same x v)
  constructor
  · rintro ⟨x,v⟩
    exact congrArg (fun y : TotalSpace F E × R => (y.1.proj,y.2)) (same x v)
  · rintro ⟨x,v⟩
    exact (congrArg anchor (first x v)).trans
      ((eval x (project x (frame x v))).trans ((law x).value v))

private theorem compactChartRead_linear {V A B K H : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid K] [Module ℝ K]
    (enc : A ≃ₗ[ℝ] V) (e : A ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] K)
    (coord : K → H) (chart : V → H)
    (law : ∀ v, coord (native (e (enc.symm v))) = chart v) :
    CompactChartRead (enc.toEquiv.symm.trans (e.toEquiv.trans native.toEquiv)) coord chart :=
  ⟨law⟩

/- A fiber is determined by its base and its value in the anchor. The
metric can thus be read on any row with those two coordinates, without
retaining the kernel equivalence or its concrete projection. -/
private structure CompactChartMetric {V M F H : Type*} {E : M → Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : M) (anchor : TotalSpace F E → H) (chart : V → H)
    (diagonal : TotalSpace F E → ℝ) : Prop where
  rows : ∀ row : V → TotalSpace F E, (∀ v, (row v).proj = p) →
    (∀ v, anchor (row v) = chart v) →
    (∀ v, v ≠ 0 → 0 < diagonal (row v)) ∧
      ∀ v (r : ℝ), diagonal (row (r • v)) = r*r*diagonal (row v)

private theorem compact_fiber_repr {M F : Type*} {E : M → Type*}
    (p : M) (t : TotalSpace F E) (hit : t.proj = p) :
    ∃ z : E p, t = TotalSpace.mk' F (E:=E) p z := by
  subst p
  exact ⟨t.snd,rfl⟩

private theorem compactChartMetric_of_anchor {V M F H : Type*} {E : M → Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p : M) [NormedAddCommGroup (E p)] [NormedSpace ℝ (E p)]
    (anchor : TotalSpace F E → H) (ambient : E p ≃L[ℝ] H)
    (eval : ∀ z, anchor (TotalSpace.mk' F (E:=E) p z) = ambient z)
    (chart : V →L[ℝ] H) (mono : Injective chart)
    (diagonal : TotalSpace F E → ℝ) (pair : E p →L[ℝ] E p →L[ℝ] ℝ)
    (read : ∀ z, diagonal (TotalSpace.mk' F (E:=E) p z) = pair z z)
    (pos : ∀ z, z ≠ 0 → 0 < pair z z) :
    CompactChartMetric p anchor chart diagonal := by
  constructor
  intro row foot value
  let L := ambient.symm.toContinuousLinearMap.comp chart
  have evalL (v : V) : ambient (L v) = chart v := ambient.apply_symm_apply (chart v)
  have energy (v : V) : diagonal (row v) = pair (L v) (L v) := by
    obtain ⟨z,hz⟩ := compact_fiber_repr p (row v) (foot v)
    have eq : z = L v := ambient.injective
      ((eval z).symm.trans ((congrArg anchor hz.symm).trans ((value v).trans (evalL v).symm)))
    exact (congrArg diagonal hz).trans ((read z).trans (congrArg (fun u => pair u u) eq))
  constructor
  · intro v hv
    rw [energy]
    apply pos
    intro h
    have eq := evalL v
    rw [h, map_zero] at eq
    exact hv (mono (eq.symm.trans (map_zero chart).symm))
  · intro v r
    rw [energy,energy,map_smul]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

/- Apply the scalar estimate to the rows before specializing to the
original parameter. In particular no pointwise tensor expression occurs
in the premises of the shell argument at a material patch. -/
private theorem CompactDisplay.window {T V M R F H : Type*} {E : M → Type*}
    [MetricSpace T] [ProperSpace T] [TopologicalSpace M] [TopologicalSpace R]
    [TopologicalSpace (TotalSpace F E)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set T} {Q : TotalSpace F E × R → Prop}
    (openU : IsOpen U) (center : T) (hc : center ∈ U)
    (place : T → M × R) (hs : LocalMarkSectionAt place center)
    (pack : U × V → Subtype Q) (cc : Continuous pack)
    {anchor : TotalSpace F E → H} {chart : U → V → H}
    (display : CompactDisplay pack (fun x => place x.val) anchor chart)
    (diagonal : TotalSpace F E → ℝ) (cd : Continuous diagonal)
    (metric : ∀ x : U, CompactChartMetric (place x.val).1 anchor (chart x) diagonal)
    (decode : ∀ x : U, ∀ y : Subtype Q, place x.val = (y.val.1.proj,y.val.2) →
      ∃ v, pack (x,v) = y) :
    let K := {y : Subtype Q | diagonal y.val.1 = 1}
    ∃ (O : Set (M × R)) (S : Set (Subtype Q)), IsOpen O ∧ place center ∈ O ∧ IsCompact S ∧
      S ⊆ K ∧ ∀ y ∈ K, (y.val.1.proj,y.val.2) ∈ O → y ∈ S :=
  fixed_unit_window_of_section openU center hc place (fun y : Subtype Q => (y.val.1.proj,y.val.2))
    hs pack cc (fun y => diagonal y.val.1) (cd.comp (continuous_fst.comp continuous_subtype_val))
    (fun x => (metric x).rows (fun v => (pack (x,v)).val.1)
      (fun v => congrArg Prod.fst (display.foot (x,v))) (fun v => display.value (x,v)))
    decode

/- Evaluate a continuous section of bilinear forms diagonally on the
total space. The evaluation identity uses the inverse of the very
same bundle trivialization in the two argument positions. -/
private theorem continuous_diagonal_bundle {M F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (pair : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ)
    (hp : Continuous (fun x => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E:=fun y => E y →L[ℝ] E y →L[ℝ] ℝ) x (pair x))) :
    Continuous (fun v : TotalSpace F E => pair v.proj v.snd v.snd) := by
  apply continuous_iff_continuousAt.mpr
  intro v₀
  let t := trivializationAt F E v₀.proj
  let a := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x => E x →L[ℝ] E x →L[ℝ] ℝ) v₀.proj
  let H : M → F →L[ℝ] F →L[ℝ] ℝ := fun x =>
    ContinuousLinearMap.inCoordinates F E (F →L[ℝ] ℝ) (fun y => E y →L[ℝ] ℝ)
      v₀.proj x v₀.proj x (pair x)
  have hit : v₀.proj ∈ t.baseSet := mem_baseSet_trivializationAt F E v₀.proj
  have here : v₀ ∈ t.source := t.mem_source.mpr hit
  have coord := (t.continuousOn.continuousAt (t.open_source.mem_nhds here)).snd
  have onBase : ContinuousOn H t.baseSet := by
    apply (a.continuousOn.comp hp.continuousOn ?_).snd
    intro x hx
    exact a.mem_source.mpr ⟨hx,hx,Set.mem_univ x⟩
  have hc := onBase.continuousAt (t.open_baseSet.mem_nhds hit)
  have proj := FiberBundle.continuous_proj F E
  apply (((hc.comp (proj.continuousAt (x:=v₀))).clm_apply coord).clm_apply coord).congr_of_eventuallyEq
  filter_upwards [t.open_source.mem_nhds here] with v hv
  have h := t.mem_source.mp hv
  have eval (u : F) : H v.proj u u = pair v.proj (t.symm v.proj u) (t.symm v.proj u) := by
    simpa only [H, t, Trivialization.symmL_apply _ h, Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq] using
      (inCoordinates_apply_eq₂ (F₃:=ℝ) (E₃:=fun _ : M => ℝ)
        (ϕ:=pair v.proj) (v:=u) (w:=u) h h (Set.mem_univ v.proj))
  have recover : t.symm v.proj (t v).2 = v.snd := t.symm_apply_apply_mk h v.snd
  change pair v.proj v.snd v.snd = H v.proj (t v).2 (t v).2
  rw [eval, recover]

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Marks" => PaidMark n M lo hi

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "SF" => SymmetricSquare Model

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

/-- The unit is measured by the prescribed metric on the original stress fiber. -/
def materialUnitStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (q : Parameter) :
    Set (OriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      (lo := lo) (hi := hi) radius B q) :=
  {y | stressMetricForm g y.val.1.proj y.val.1.snd y.val.1.snd=1}

private def compactDiagonal (v : TotalSpace SF (fun x : M => Old x)) : ℝ :=
  stressMetricForm g v.proj v.snd v.snd

private def compactFiberEnergy (p : M) (v : Old p) : ℝ :=
  stressMetricCLM g p v v

private theorem compactDiagonal_mk (p : M) (v : Old p) :
    compactDiagonal g (TotalSpace.mk' SF (E:=fun x : M => Old x) p v) =
      compactFiberEnergy g p v := rfl

theorem originalStressEnergy_continuous :
    Continuous (fun v : TotalSpace SF (fun x : M => Old x) => stressMetricForm g v.proj v.snd v.snd) := by
  exact continuous_diagonal_bundle (F:=SF) (E:=fun x : M => Old x) (stressMetricCLM g)
    (contMDiff_stressMetricCLM g).continuous

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance compactStressFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Cov" => (Model →L[ℝ] ℝ)

abbrev MaterialKernelPatch.windowRegularFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : ChartSpace × (Label → normalSpace (I := IM) f (μ P.center.2).1.1)) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := materialCubicHeld (P.cubicOperator b s)
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      Nonempty (RegularSignedGroupFamily W C₀ sur τ sign A (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) j)
        (P.cubicBeta s) (P.cubicMask s) n)

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation:max "Admitted" q:arg => {x : ChartSpace // (q,x)∈P.rawSource}
local notation:max "Physical" q:arg => OriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B q
local notation:max "MarkOf" y:arg => ((y).val.1.proj,(y).val.2)
local notation:max "NativeAt" x:arg => sprayMark ord (μ x)
local notation:max "Coords" q:arg a:arg ha:arg imm:arg => CubicKernelCoordinates (AtCompression q a ha imm).ker

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_place_continuous (q : Parameter) :
    Continuous (fun x : Admitted q => NativeAt x.val) := by
  have cx : Continuous (fun x : Admitted q => x.val) := continuous_subtype_val
  have cm : Continuous (fun x : Admitted q => μ x.val) :=
    P.mark_smooth.continuousOn.comp_continuous cx
      (fun x => P.within_support (materialRawDecode (n:=n) q,x.val) x.property)
  have pulse : Continuous (sprayPulse lo hi ord) := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  exact cm.fst.fst.prodMk (cm.snd.prodMk (pulse.comp cm.fst.snd))

set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.compact_frame_read
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    CompactChartRead (P.markTensorEquiv b q a ha q x hx imm)
      (fun Q => P.ambient x (P.within_support (materialRawDecode (n := n) q,x) hx) Q.val)
      (P.originalStressChart b q a ha imm x) :=
  compactChartRead_linear
    (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
    (P.frameBetweenMarks b q a ha x hx imm)
    (P.intrinsicStressAtMark b q x hx imm)
    (fun Q => P.ambient x (P.within_support (materialRawDecode (n := n) q,x) hx) Q.val)
    (P.originalStressChart b q a ha imm x)
    (P.originalStressChart_realizes b q a ha imm x hx)

/- Unpack once, without comparing any topology instances or expanding
the equivalences inside the frame. This projection also supplies the
tensor used to evaluate the metric below. -/
set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_pack_val (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : Admitted q) (v : Coords q a ha imm) :
    (P.originalStressMarkMap b q a ha imm (x,v)).val =
      (TotalSpace.mk' SF (E:=fun u : M => Old u) (NativeAt x.val).1
        (P.markTensorEquiv b q a ha q x.val x.property imm v).val,(NativeAt x.val).2) :=
  rfl

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_display (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    CompactDisplay (X:=Admitted q) (V:=Coords q a ha imm) (F:=SF) (E:=fun u : M => Old u)
      (R:=Torus (n/20) × Icc lo hi) (H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ SF)))
      (P.originalStressMarkMap b q a ha imm) (fun x => NativeAt x.val)
      P.originalStressAnchor (fun x => P.originalStressChart b q a ha imm x.val) :=
  compactDisplay_of_frame (X:=Admitted q) (V:=Coords q a ha imm) (F:=SF) (E:=fun u : M => Old u)
    (R:=Torus (n/20) × Icc lo hi) (H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ SF)))
    (P.originalStressMarkMap b q a ha imm) (fun x => NativeAt x.val)
    (K:=fun x => ↥(chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      radius B (materialRawDecode (n:=n) q) (NativeAt x.val)))
    (fun x => P.markTensorEquiv b q a ha q x.val x.property imm)
    (fun _ z => z.val) P.originalStressAnchor
    (fun x => P.ambient x (P.within_support (materialRawDecode (n:=n) q,x.val) x.property))
    (fun x => P.originalStressChart b q a ha imm x.val)
    (P.compact_pack_val b q a ha imm)
    (fun x => P.originalStressAnchor_apply x.val
      (P.within_support (materialRawDecode (n:=n) q,x.val) x.property))
    (fun x => P.compact_frame_read b q a ha imm x.val x.property)

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_pack_foot (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : Admitted q × Coords q a ha imm) :
    MarkOf (P.originalStressMarkMap b q a ha imm w) = NativeAt w.1.val :=
  (P.compact_display b q a ha imm).foot w

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_pack_anchor (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : Admitted q × Coords q a ha imm) :
    P.originalStressAnchor (P.originalStressMarkMap b q a ha imm w).val.1 =
      P.originalStressChart b q a ha imm w.1.val w.2 :=
  (P.compact_display b q a ha imm).value w

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_chart_continuous (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    : Continuous (fun w : Admitted q × Coords q a ha imm =>
      P.originalStressChart b q a ha imm w.1.val w.2) :=
  compact_chart_eval {x | (q,x)∈P.rawSource} (P.originalStressChart b q a ha imm)
    (P.originalStressChart_smooth b q a ha imm)

set_option maxHeartbeats 1200000 in
/-- Forward continuity is in the topology of the original tensor bundle.
The stress value is read in the fixed trivialization of this patch. -/
theorem MaterialKernelPatch.originalStressMarkMap_continuous (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    Continuous (P.originalStressMarkMap b q a ha imm) :=
  compact_anchor_continuous (X:=Admitted q × Coords q a ha imm)
    (M:=M) (F:=SF) (E:=fun x : M => Old x) (R:=Torus (n/20) × Icc lo hi)
    (H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ SF)))
    (P.originalStressMarkMap b q a ha imm)
    (fun w => NativeAt w.1.val) ((P.compact_place_continuous q).comp continuous_fst)
    (P.compact_pack_foot b q a ha imm)
    (trivializationAt SF (fun x : M => Old x) P.anchor) P.anchor_model.toHomeomorph
    (fun w => P.anchor_mem w.1.val
      (P.within_support (materialRawDecode (n:=n) q,w.1.val) w.1.property))
    (fun w => P.originalStressChart b q a ha imm w.1.val w.2)
    (P.compact_chart_continuous b q a ha imm)
    (P.compact_pack_anchor b q a ha imm)

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_chart_metric
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    CompactChartMetric (V:=Coords q a ha imm) (F:=SF) (E:=fun u : M => Old u)
      (NativeAt x).1 P.originalStressAnchor (P.originalStressChart b q a ha imm x)
      (compactDiagonal g) :=
  compactChartMetric_of_anchor (V:=Coords q a ha imm) (F:=SF) (E:=fun u : M => Old u)
    (NativeAt x).1 P.originalStressAnchor
    (P.ambient x (P.within_support (materialRawDecode (n:=n) q,x) hx))
    (P.originalStressAnchor_apply x (P.within_support (materialRawDecode (n:=n) q,x) hx))
    (P.originalStressChart b q a ha imm x) (P.originalStressChart_injective b q a ha imm x hx)
    (compactDiagonal g) (stressMetricCLM g (NativeAt x).1)
    (compactDiagonal_mk g (NativeAt x).1) (stressMetricForm_pos g (NativeAt x).1)

include b in
set_option maxHeartbeats 900000 in
/-- Choose one compact piece of the original unit shell above a base
neighborhood of this mark. It contains every unit stress over that
neighborhood, including physical kernels of dimension zero. -/
theorem MaterialKernelPatch.compact_unit_stress_window (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    let K := materialUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g
      (lo := lo) (hi := hi) radius B q
    ∃ (O : Set Marks) (S : Set (Physical q)),IsOpen O ∧ NativeAt a∈O ∧ IsCompact S ∧ S⊆K ∧
      ∀ y∈K,MarkOf y∈O → y∈S := by
  intro K
  let U := {x : ChartSpace | (q,x)∈P.rawSource}
  have op : IsOpen U := P.raw_submersion.1.preimage ((continuous_const (y:=q)).prodMk continuous_id)
  have hs := P.original_mark_section a (P.within_support (materialRawDecode (n := n) q,a) ha)
  exact CompactDisplay.window (T:=ChartSpace) (U:=U) (V:=Coords q a ha imm)
    (M:=M) (F:=SF) (E:=fun u : M => Old u) (R:=Torus (n/20) × Icc lo hi)
    (H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ SF)))
    op a ha (fun x => NativeAt x) hs
    (P.originalStressMarkMap b q a ha imm) (P.originalStressMarkMap_continuous b q a ha imm)
    (P.compact_display b q a ha imm) (compactDiagonal g) (originalStressEnergy_continuous g)
    (fun x => P.compact_chart_metric b g q a ha imm x.val x.property)
    (fun t y hit => ⟨_,P.originalStressMarkMap_decode b q a ha imm t y hit⟩)

end MaterialPatchProofs

local notation "Angles" => Torus (n/20)
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Angles)
local notation "MarkModel" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1))
  𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))

/-- The full regular signed family on every admitted chart, with the same
ordered marks and countable cover as in the election theorem. -/
abbrev StressMarkRotation (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      (chart j i).windowRegularFiber b imm q (x,((chart j i).rawRead (q,x)).2) h

/-- The actual prescribed unit stresses, on all material, angular and
closed pulse marks, form a compact subset for the same elected parameter. -/
theorem materialUnitStressMarks_isCompact
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (elected : StressMarkRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    IsCompact (materialUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g
      (lo := lo) (hi := hi) radius B q) := by
  obtain ⟨centers,U,μ,L,count,chart,_,cover,_⟩ := elected
  let foot (y : OriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      (lo := lo) (hi := hi) radius B q) : Marks := (y.val.1.proj,y.val.2)
  apply compact_of_fiber_windows foot
  intro k
  obtain ⟨j,a,_,i,rfl,ha⟩ := cover k
  exact (chart j i).compact_unit_stress_window b g q a ha imm

#print axioms compact_energy_shell
#print axioms originalStressEnergy_continuous
#print axioms MaterialKernelPatch.originalStressMarkMap_continuous
#print axioms MaterialKernelPatch.compact_unit_stress_window
#print axioms materialUnitStressMarks_isCompact

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
