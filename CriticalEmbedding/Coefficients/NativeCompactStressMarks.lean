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

/- Work in the fixed chart.  The frame, the trivialization and the
coefficient map are still abstract when the total space is unpacked. -/
private theorem compact_anchor_continuous {X V M R F H : Type*} {E : M → Type*}
    [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace M] [TopologicalSpace R]
    [TopologicalSpace H] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    (U : ∀ k : M × R, E k.1 → Prop) (place : X → M × R) (cp : Continuous place)
    (frame : ∀ x, V ≃ {u : E (place x).1 // U (place x) u})
    (tr : Bundle.Trivialization F (TotalSpace.proj (F:=F) (E:=E))) (a : F ≃ₜ H)
    (inside : ∀ x, (place x).1 ∈ tr.baseSet)
    (ambient : ∀ x, E (place x).1 → H)
    (read : ∀ x u, a (tr (TotalSpace.mk' F (E:=E) (place x).1 u)).2 = ambient x u)
    (chart : X × V → H) (cc : Continuous chart)
    (realize : ∀ x v, ambient x (frame x v).val = chart (x,v)) :
    Continuous (fun w : X × V =>
      let k := place w.1
      let z := frame w.1 w.2
      (⟨(TotalSpace.mk' F (E:=E) k.1 z.val,k.2),z.property⟩ :
        {y : TotalSpace F E × R // U (y.1.proj,y.2) y.1.snd})) := by
  let tensor (w : X × V) := TotalSpace.mk' F (E:=E) (place w.1).1 (frame w.1 w.2).val
  have src (w : X × V) : tensor w ∈ tr.source := tr.mem_source.mpr (inside w.1)
  have rep (w : X × V) : tr (tensor w) = ((place w.1).1,a.symm (chart w)) := by
    refine Prod.ext (tr.coe_fst (src w)) (a.injective ?_)
    exact (read w.1 (frame w.1 w.2).val).trans
      ((realize w.1 w.2).trans (a.apply_symm_apply (chart w)).symm)
  have ct : Continuous tensor := continuous_in_fixed_chart tr.toOpenPartialHomeomorph tensor src
    (fun w => ((place w.1).1,a.symm (chart w)))
    ((cp.fst.comp continuous_fst).prodMk (a.symm.continuous.comp cc)) rep
  exact (ct.prodMk (cp.snd.comp continuous_fst)).subtype_mk (fun w => (frame w.1 w.2).property)

private theorem compact_chart_eval {X V H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : Set X) (A : X → V →L[ℝ] H) (sm : ContDiffOn ℝ ∞ A U) :
    Continuous (fun w : U × V => A w.1.val w.2) :=
  by
    have cx : Continuous (fun w : U × V => w.1.val) := continuous_subtype_val.comp continuous_fst
    exact (sm.continuousOn.comp_continuous cx (fun w => w.1.property)).clm_apply continuous_snd

private theorem compact_chart_value {V A B K H : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommMonoid K] [Module ℝ K]
    (enc : A ≃ₗ[ℝ] V) (e : A ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] K)
    (read : K → H) (chart : V → H)
    (eq : ∀ v, read (native (e (enc.symm v))) = chart v) :
    ∀ v, read ((enc.toEquiv.symm.trans (e.toEquiv.trans native.toEquiv)) v) = chart v :=
  eq

/- All equivalence reductions are performed on abstract spaces. The
specialized map keeps the actual kernel and its own fiber metric. -/
private structure CompactFrameLaw {V K : Type*} [AddCommGroup V] [Module ℝ V]
    (frame : V ≃ K) (energy : K → ℝ) : Prop where
  positive : ∀ v, v ≠ 0 → 0 < energy (frame v)
  scale : ∀ v (r : ℝ), energy (frame (r • v)) = r*r*energy (frame v)

private theorem compactFrameLaw_linear {V A B H : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Submodule ℝ H} (enc : A ≃ₗ[ℝ] V) (e : A ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] S)
    (pair : H →L[ℝ] H →L[ℝ] ℝ) (pos : ∀ u, u ≠ 0 → 0 < pair u u) :
    CompactFrameLaw (enc.toEquiv.symm.trans (e.toEquiv.trans native.toEquiv))
      (fun z => pair z.val z.val) := by
  obtain ⟨positive,scale⟩ := stress_energy_reindex (enc.symm.trans (e.trans native)) pair pos
  exact ⟨positive,scale⟩

private theorem compactFrameLaw_pack {V M F : Type*} {E : M → Type*}
    [AddCommGroup V] [Module ℝ V] (p : M) (Q : E p → Prop)
    (frame : V ≃ {u // Q u}) (tensor : V → TotalSpace F E)
    (pair : ∀ x, E x → E x → ℝ)
    (law : CompactFrameLaw frame (fun z => pair p z.val z.val))
    (same : ∀ v, tensor v = TotalSpace.mk' F (E:=E) p (frame v).val) :
    let energy := fun v => pair (tensor v).proj (tensor v).snd (tensor v).snd
    (∀ v, v ≠ 0 → 0 < energy v) ∧ ∀ v (r : ℝ), energy (r • v) = r*r*energy v := by
  intro energy
  have value (v : V) : energy v = pair p (frame v).val (frame v).val :=
    congrArg (fun w : TotalSpace F E => pair w.proj w.snd w.snd) (same v)
  constructor
  · intro v h
    rw [value]
    exact law.positive v h
  · intro v r
    rw [value,value]
    exact law.scale v r

/- Use the constructor with the same frame value as in the slice above.
Only the generic proof eliminates the dependent total-space projections. -/
private theorem compactFrameLaw_value {V M F : Type*} {E : M → Type*}
    [AddCommGroup V] [Module ℝ V] (p : M) (Q : E p → Prop)
    (frame : V ≃ {u // Q u}) (pair : ∀ x, E x → E x → ℝ)
    (law : CompactFrameLaw frame (fun z => pair p z.val z.val)) :
    let tensor := fun v => TotalSpace.mk' F (E:=E) p (frame v).val
    let energy := fun v => pair (tensor v).proj (tensor v).snd (tensor v).snd
    (∀ v, v ≠ 0 → 0 < energy v) ∧ ∀ v (r : ℝ), energy (r • v) = r*r*energy v :=
  compactFrameLaw_pack (F:=F) (E:=E) p Q frame
    (fun v => TotalSpace.mk' F (E:=E) p (frame v).val) pair law (fun _ => rfl)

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

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.compact_frame_read (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : Admitted q) :
    let hs := P.within_support (materialRawDecode (n:=n) q,x.val) x.property
    ∀ v, P.ambient x.val hs (P.markTensorEquiv b q a ha q x.val x.property imm v).val =
      P.originalStressChart b q a ha imm x.val v :=
  compact_chart_value
    (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
    (P.frameBetweenMarks b q a ha x.val x.property imm)
    (P.intrinsicStressAtMark b q x.val x.property imm)
    (fun t => P.ambient x.val (P.within_support (materialRawDecode (n:=n) q,x.val) x.property) t.val)
    (fun v => P.originalStressChart b q a ha imm x.val v)
    (P.originalStressChart_realizes b q a ha imm x.val x.property)

set_option maxHeartbeats 1200000 in
/-- Forward continuity is in the topology of the original tensor bundle.
The stress value is read in the fixed trivialization of this patch. -/
theorem MaterialKernelPatch.originalStressMarkMap_continuous (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    Continuous (P.originalStressMarkMap b q a ha imm) :=
  compact_anchor_continuous (X:=Admitted q) (V:=Coords q a ha imm)
    (M:=M) (F:=SF) (E:=fun x : M => Old x) (R:=Torus (n/20) × Icc lo hi)
    (H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ SF)))
    (fun k v => v ∈ chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      radius B (materialRawDecode (n:=n) q) k)
    (fun x => NativeAt x.val) (P.compact_place_continuous q)
    (fun x => P.markTensorEquiv b q a ha q x.val x.property imm)
    (trivializationAt SF (fun x : M => Old x) P.anchor) P.anchor_model.toHomeomorph
    (fun x => P.anchor_mem x.val (P.within_support (materialRawDecode (n:=n) q,x.val) x.property))
    (fun x => P.ambient x.val (P.within_support (materialRawDecode (n:=n) q,x.val) x.property))
    (fun x => P.originalStressAnchor_apply x.val
      (P.within_support (materialRawDecode (n:=n) q,x.val) x.property))
    (fun w => P.originalStressChart b q a ha imm w.1.val w.2)
    (compact_chart_eval {x | (q,x)∈P.rawSource} (P.originalStressChart b q a ha imm)
      (P.originalStressChart_smooth b q a ha imm))
    (P.compact_frame_read b q a ha imm)

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.unit_tensor_coordinates (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : Admitted q) :
    let energy (v : Coords q a ha imm) := (fun y : Physical q =>
      stressMetricForm g y.val.1.proj y.val.1.snd y.val.1.snd) (P.originalStressMarkMap b q a ha imm (x,v))
    (∀ v,v≠0 → 0<energy v) ∧ ∀ v (r : ℝ),energy (r • v)=r*r*energy v :=
  compactFrameLaw_value (V:=Coords q a ha imm) (F:=SF) (E:=fun u : M => Old u)
    (NativeAt x.val).1
    (fun v => v ∈ chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      radius B (materialRawDecode (n:=n) q) (NativeAt x.val))
    (P.markTensorEquiv b q a ha q x.val x.property imm)
    (fun y v w => stressMetricCLM g y v w)
    (compactFrameLaw_linear (H:=Old (NativeAt x.val).1)
      (S:=chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
        radius B (materialRawDecode (n:=n) q) (NativeAt x.val))
      (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
      (P.frameBetweenMarks b q a ha x.val x.property imm)
      (P.intrinsicStressAtMark b q x.val x.property imm)
      (stressMetricCLM g (NativeAt x.val).1) (stressMetricForm_pos g (NativeAt x.val).1))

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
  let energy (y : Physical q) := stressMetricForm g y.val.1.proj y.val.1.snd y.val.1.snd
  have ec : Continuous energy :=
    (originalStressEnergy_continuous g).comp (continuous_fst.comp continuous_subtype_val)
  exact fixed_unit_window_of_section op a ha (fun x : ChartSpace => NativeAt x)
    (fun y : Physical q => MarkOf y) hs
    (P.originalStressMarkMap b q a ha imm) (P.originalStressMarkMap_continuous b q a ha imm)
    energy ec (P.unit_tensor_coordinates b g q a ha imm)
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
