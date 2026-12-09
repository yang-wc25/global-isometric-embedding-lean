import CriticalEmbedding.Coefficients.CompactProjectiveRoots
import CriticalEmbedding.Coefficients.RelativeRootTranslations

/-! Openness of unique simple projective roots on the original fitted parameter ball. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}
local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance openRegularRootsCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

local notation "Compression" => fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse

local notation "Root" => fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
local notation "Dir" => heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
local notation "Mark" => Ang×Nrm x
local notation "Hchart" => nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε

def sameProjectiveMark (u v : Mark) : Prop :=
  (fun j => (u.1 j : Real.Angle))=(fun j => (v.1 j : Real.Angle)) ∧
    Submodule.span ℝ {u.2}=Submodule.span ℝ {v.2}

def regularProjectiveRoots (a : Par) : Prop :=
  ∀ u : Mark,u.2≠0 → Root a u →
    (∀ v : Mark,v.2≠0 → Root a v → sameProjectiveMark x u v) ∧
    (∀ du : Mark,Dir a u du → du.1=0 ∧ du.2∈Submodule.span ℝ {u.2})

private theorem fixed_parameter_augmented_injective {P A Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : P×A → Y) (h : A →L[ℝ] ℝ)
    (p : P) (v : A) (smooth : DifferentiableAt ℝ S (p,v)) :
    let J (t : P×A) := (t.1,h t.2,S t)
    Injective (fderiv ℝ J (p,v)) → Injective (h.prod (fderiv ℝ (fun w => S (p,w)) v)) := by
  intro J hi
  let D := fderiv ℝ S (p,v)
  let d := fderiv ℝ (fun w => S (p,w)) v
  have innerj : d=D.comp (ContinuousLinearMap.inr ℝ P A) :=
    (smooth.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) p v)).fderiv
  have whole : fderiv ℝ J (p,v)=(ContinuousLinearMap.fst ℝ P A).prod
      ((h.comp (ContinuousLinearMap.snd ℝ P A)).prod D) :=
    (hasFDerivAt_fst.prodMk ((h.hasFDerivAt.comp _ hasFDerivAt_snd).prodMk smooth.hasFDerivAt)).fderiv
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  have lh : h w=0 := congrArg Prod.fst hw
  have rh : d w=0 := congrArg Prod.snd hw
  rw [innerj] at rh
  have zero : fderiv ℝ J (p,v) (0,w)=0 := by rw [whole]; exact Prod.ext rfl (Prod.ext lh rh)
  exact congrArg Prod.snd (hi (zero.trans (map_zero _).symm))

/-- A single chart controls nearby moving parameters, roots and directions.
At every root in it the genuine vertical derivative still has only the
radial kernel. Zeros with the same fixed left height agree. -/
theorem simpleRoot_stable_chart (κ : ℝ) (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ)
    (a : Par) (u : Mark) (hu : u.2≠0) (root : Root a u)
    (reg : ∀ du : Mark,Dir a u du → du.1=0 ∧ du.2∈Submodule.span ℝ {u.2}) :
    ∃ V : Set (Par×Mark),IsOpen V ∧ (a,u)∈V ∧
      (∀ q v w,(q,v)∈V → (q,w)∈V → inner ℝ u.2 v.2=inner ℝ u.2 w.2 → Root q v → Root q w → v=w) ∧
      ∀ q v,(q,v)∈V → Root q v → ∀ dv,Dir q v dv → dv.1=0 ∧ dv.2∈Submodule.span ℝ {v.2} := by
  let y (t : Par×Mark) : Host := (extChartAt Iₘ x x,t.2.1,pulse.val)
  let height := (innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ Ang (Nrm x))
  obtain ⟨U,ho,hy,_,fr,hfr,ker,hR,_,_,_,_,_⟩ := frames x x (mem_extChartAt_source (I := Iₘ) x) u.1 pulse
  let S (t : Par×Mark) := markedFrameSection seed D raw z sf ds b lo hi x pulse t.1 fr t.2
  let O := y ⁻¹' U
  have cy : ContDiff ℝ ∞ y := contDiff_const.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  have op : IsOpen O := ho.preimage cy.continuous
  have hS : ContDiffOn ℝ ∞ S O :=
    fixedMarkProfile_smooth seed x contDiff_fst.contDiffOn (contDiff_snd.comp contDiff_snd).contDiffOn
      (fun i => ((integerEnergyValue_lift_smooth z.oldRows i).comp (contDiff_fst.comp contDiff_snd)).contDiffOn)
      (fun i => (hR i).comp cy.contDiffOn (fun _ h => h))
  obtain ⟨V,openV,memV,_,jac,unique⟩ := simpleRoot_local_separation seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    a u hu root reg U ho fr hfr hy ker hR
  let heightSet : Set (Par×Mark) := {t | height t.2≠0}
  have openHeight : IsOpen heightSet := isOpen_ne_fun (height.continuous.comp continuous_snd) continuous_const
  refine ⟨V∩(O∩heightSet),openV.inter (op.inter openHeight),⟨memV,hy,(real_inner_self_pos.mpr hu).ne'⟩,
    fun q v w hv hw => unique q v w hv.1 hw.1,?_⟩
  intro q v hv hit dv hdir
  have diff := (hS.contDiffAt (op.mem_nhds hv.2.1)).differentiableAt (by simp)
  have dz := (heldRootDirection_iff_markedFrameSection_fderiv seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    hit U ho fr hfr hv.2.1 ker hR).mp hdir
  let H := fderiv ℝ (fun w => S (q,w)) v
  have zero : S (q,v)=0 := fixedSlowRoot.frame_zero seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse q v.1 v.2 fr
    (ker _ hv.2.1).2 hit
  have radial : H (0,v.2)=0 := markedFrameSection_radial seed D raw z sf ds b lo hi x pulse fr zero
    (diff.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) q v).differentiableAt)
  have inj := fixed_parameter_augmented_injective S height q v diff (jac _ hv.1)
  have nonzero : inner ℝ u.2 v.2 ≠ 0 := by
    have h := hv.2.2
    change height v ≠ 0 at h
    exact h
  exact simple_of_fixed_height (A := Ang) (V := Nrm x) u.2 v.2 nonzero H radial inj dz

private theorem span_rescale {V : Type*} [AddCommGroup V] [Module ℝ V] (l : V) (c : ℝ) (hc : c≠0) :
    Submodule.span ℝ {c•l}=Submodule.span ℝ {l} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    exact Set.singleton_subset_iff.mpr (Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton _)))
  · apply Submodule.span_le.mpr
    exact Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [smul_smul,inv_mul_cancel₀ hc,one_smul]⟩)

private theorem inner_scale_to_height {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (hu : u≠0) (hv : v≠0) (line : Submodule.span ℝ {u}=Submodule.span ℝ {v}) :
    inner ℝ u v≠0 ∧ (inner ℝ u u / inner ℝ u v) • v=u := by
  have mem : v∈Submodule.span ℝ {u} := by rw [line]; exact Submodule.subset_span (mem_singleton _)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have hn : c≠0 := by rintro rfl; exact hv (by simpa using hc.symm)
  have un := (real_inner_self_pos.mpr hu).ne'
  rw [← hc,real_inner_smul_right,smul_smul]
  refine ⟨mul_ne_zero hn un,?_⟩
  have eq : inner ℝ u u/(c*inner ℝ u u)*c=1 := by field_simp
  rw [eq,one_smul]

private theorem regular_pair_near (κ : ℝ) (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a₀ : Par) (reg : regularProjectiveRoots seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a₀)
    (u₀ v₀ : Mark) (hu : u₀.2≠0) (hv : v₀.2≠0) :
    ∀ᶠ t : Par×(Mark×Mark) in 𝓝 (a₀,u₀,v₀),let a := t.1; let u := t.2.1; let v := t.2.2
      Root a u → Root a v → sameProjectiveMark x u v ∧
        (∀ du,Dir a u du → du.1=0 ∧ du.2∈Submodule.span ℝ {u.2}) := by
  let T := Par×(Mark×Mark)
  let base : T := (a₀,u₀,v₀)
  let left (t : T) := t.2.1
  let right (t : T) := t.2.2
  have cl : Continuous left := continuous_fst.comp continuous_snd
  have cr : Continuous right := continuous_snd.comp continuous_snd
  have closed := isClosed_fixedSlowRoot_graph seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames
  by_cases h₀ : Root a₀ u₀
  case neg =>
    have near := (closed.isOpen_compl.preimage (continuous_fst.prodMk cl)).mem_nhds (x := base) h₀
    filter_upwards [near] with t ht
    exact fun hit => (ht hit).elim
  by_cases h₁ : Root a₀ v₀
  case neg =>
    have near := (closed.isOpen_compl.preimage (continuous_fst.prodMk cr)).mem_nhds (x := base) h₁
    filter_upwards [near] with t ht
    exact fun _ hit => (ht hit).elim
  obtain ⟨same,regular⟩ := reg u₀ hu h₀
  obtain ⟨angle,line⟩ := same v₀ hv h₁
  obtain ⟨V,openV,inV,unique,simple⟩ := simpleRoot_stable_chart seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse
    κ frames a₀ u₀ hu h₀ regular
  let height (u : Mark) := inner ℝ u₀.2 u.2
  let c (t : T) := height (left t)/height (right t)
  let alignAngle (v : Ang) := v+(u₀.1-v₀.1)
  let adjusted (t : T) : Mark := (alignAngle (right t).1,c t • (right t).2)
  have hheight : Continuous height := (innerSL ℝ u₀.2).continuous.comp continuous_snd
  have hL := (hheight.comp cl).continuousAt (x := base)
  have hR := (hheight.comp cr).continuousAt (x := base)
  obtain ⟨hn,hscale⟩ := inner_scale_to_height u₀.2 v₀.2 hu hv line
  have hu' : height (left base)≠0 := (real_inner_self_pos.mpr hu).ne'
  have hv' : height (right base)≠0 := hn
  have hc : ContinuousAt c base := hL.div hR hv'
  have shift : Continuous alignAngle := continuous_id.add continuous_const
  have adj : ContinuousAt adjusted base :=
    ((shift.comp (continuous_fst.comp cr)).continuousAt).prodMk (hc.smul ((continuous_snd.comp cr).continuousAt))
  have center : adjusted base=u₀ := Prod.ext (by change v₀.1+(u₀.1-v₀.1)=u₀.1; abel) hscale
  have near₁ := (continuous_fst.prodMk cl).continuousAt (x := base) (openV.mem_nhds inV)
  have near₂ : ∀ᶠ t in 𝓝 base,(t.1,adjusted t)∈V := (continuous_fst.continuousAt.prodMk adj)
    (openV.mem_nhds (by change (a₀,adjusted base)∈V; rw [center]; exact inV))
  have nearL := hL.eventually_ne hu'
  have nearR := hR.eventually_ne hv'
  have equals (w : Ang) : (fun j => (w j : Real.Angle))=(fun j => (alignAngle w j : Real.Angle)) := by
    funext j
    change (w j : Real.Angle)=((w j+(u₀.1 j-v₀.1 j) : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add,Real.Angle.coe_sub,congrFun angle j,sub_self,add_zero]
  filter_upwards [near₁,near₂,nearL,nearR] with t memL memR hNum hDen
  intro a u v rootL rootR
  have cn : c t≠0 := div_ne_zero hNum hDen
  have adjustedRoot : Root t.1 (adjusted t) :=
    (fixedSlowRoot.rescale_left seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse cn).mpr
      ((fixedSlowRoot_congr_lift seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs
        (alignAngle v.1) (equals v.1)).mp rootR)
  have heights : inner ℝ u₀.2 u.2=inner ℝ u₀.2 (adjusted t).2 := by
    have denom : height v ≠ 0 := hDen
    calc
      height u = c t * height v := (div_mul_cancel₀ (height u) denom).symm
      _ = inner ℝ u₀.2 (c t • v.2) := (real_inner_smul_right u₀.2 v.2 (c t)).symm
  have ident := unique t.1 u (adjusted t) memL memR heights rootL adjustedRoot
  refine ⟨⟨?_,?_⟩,simple t.1 u memL rootL⟩
  · exact (congrArg (fun s : Mark => fun j => (s.1 j : Real.Angle)) ident).trans (equals v.1).symm
  · exact (congrArg (fun s : Mark => Submodule.span ℝ {s.2}) ident).trans (span_rescale v.2 (c t) cn)

theorem isOpen_regularProjectiveRoots (κ : ℝ) (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε)) :
    IsOpen {a : Par | regularProjectiveRoots seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a₀ reg
  let Z := AngleUnitMarks (n/20) (Nrm x)
  let repr : Z → Mark := angleUnitRepresentative
  have crep : Continuous repr := continuous_angleUnitRepresentative
  have nonzero (w : Z) : (repr w).2≠0 := by
    intro h
    have unit := w.2.property
    change dist (repr w).2 0=1 at unit
    rw [h,dist_self] at unit
    exact zero_ne_one unit
  let test (q : Par×(Z×Z)) := let a := q.1; let u := repr q.2.1; let v := repr q.2.2
    Root a u → Root a v → sameProjectiveMark x u v ∧
      (∀ du,Dir a u du → du.1=0 ∧ du.2∈Submodule.span ℝ {u.2})
  have nearby (w : Z×Z) : ∀ᶠ t in 𝓝 (a₀,w),test t := by
    let liftPair (q : Par×(Z×Z)) := (q.1,repr q.2.1,repr q.2.2)
    have cm : Continuous liftPair := continuous_fst.prodMk
      ((crep.comp (continuous_fst.comp continuous_snd)).prodMk (crep.comp (continuous_snd.comp continuous_snd)))
    have hmap : Tendsto liftPair (𝓝 (a₀,w)) (𝓝 (a₀,repr w.1,repr w.2)) :=
      cm.continuousAt (x := (a₀,w))
    have near := regular_pair_near seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse
      κ frames hf hs a₀ reg (repr w.1) (repr w.2) (nonzero _) (nonzero _)
    have pulled := hmap.eventually near
    exact pulled
  filter_upwards [compact_mark_eventually a₀ test nearby] with a all
  have normalized (u : Mark) (hu : u.2≠0) (hroot : Root a u) :
      ∃ s : Z,(fun j => ((repr s).1 j : Real.Angle))=(fun j => (u.1 j : Real.Angle)) ∧
        (repr s).2=‖u.2‖⁻¹•u.2 ∧ Root a (repr s) := by
    obtain ⟨s,hangle,hscale⟩ := exists_angleUnitRepresentative (f := f) x u.1 u.2 hu
    have cn : ‖u.2‖⁻¹≠0 := inv_ne_zero (norm_ne_zero_iff.mpr hu)
    have hit := (fixedSlowRoot_congr_lift seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs
      (repr s).1 hangle.symm).mp hroot
    have nhit := (fixedSlowRoot.rescale_left seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse cn).mpr hit
    exact ⟨s,hangle,hscale,by simpa only [← hscale,Prod.mk.eta] using nhit⟩
  intro u hu hit
  obtain ⟨s,hθs,hns,hs₀⟩ := normalized u hu hit
  have cn := inv_ne_zero (norm_ne_zero_iff.mpr hu)
  have lines : Submodule.span ℝ {(repr s).2}=Submodule.span ℝ {u.2} :=
    (congrArg (fun v : Nrm x => Submodule.span ℝ {v}) hns).trans (span_rescale u.2 _ cn)
  constructor
  · intro v hv vh
    obtain ⟨t,hθt,hnt,ht₀⟩ := normalized v hv vh
    obtain ⟨angles,lin⟩ := (all (s,t) hs₀ ht₀).1
    have lineT : Submodule.span ℝ {(repr t).2}=Submodule.span ℝ {v.2} :=
      (congrArg (fun v : Nrm x => Submodule.span ℝ {v}) hnt).trans (span_rescale v.2 _ (inv_ne_zero (norm_ne_zero_iff.mpr hv)))
    exact ⟨hθs.symm.trans (angles.trans hθt),lines.symm.trans (lin.trans lineT)⟩
  · intro du hd
    have dir := heldRootDirection.change_representative seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
      hf hs u.1 (repr s).1 du.1 u.2 du.2 ‖u.2‖⁻¹ hθs.symm hd
    have hdir : Dir a (repr s) (du.1,‖u.2‖⁻¹•du.2) := by simpa only [← hns,Prod.mk.eta] using dir
    obtain ⟨hw,hline⟩ := (all (s,s) hs₀ hs₀).2 _ hdir
    rw [lines] at hline
    exact ⟨hw,(Submodule.smul_mem_iff _ cn).mp hline⟩

include coord in
/-- Relative exceptional-set avoidance now fixes any compact boundary of
regular parameters, including parameters that already have a simple root.
A whole neighborhood of each prescribed face is fixed. -/
theorem fixed_regular_boundary_translation (hn : 100≤n) (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ)
    (K B : Set X) (hK : IsCompact K) (hB : IsCompact B) (test : X → Par)
    (smooth : ContDiff ℝ ∞ test) (dim : Module.finrank ℝ X≤n+5) (ball : MapsTo test K (Metric.ball 0 r))
    (boundary : ∀ t∈B,regularProjectiveRoots seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse (test t))
    (tol : ℝ) (htol : 0<tol) :
    ∃ (φ : X → Par) (U : Set X),ContDiff ℝ ∞ φ ∧ IsOpen U ∧ B⊆U ∧ EqOn φ test U ∧
      (∀ t,‖φ t-test t‖<tol) ∧ ∀ t∈K,φ t∈Metric.ball 0 r ∧
        regularProjectiveRoots seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse (φ t) := by
  let reg := regularProjectiveRoots seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
  have free : ∀ᵐ p : Fin k → ℝ,∀ t,coord p+test t∈Metric.ball 0 r → reg (coord p+test t) := by
    filter_upwards [finiteTest_regular_projective_roots seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse coord
      hn hiRef r κ rank frames test smooth dim] with p hp
    exact fun t hh => hp t (Metric.ball_subset_closedBall hh)
  exact compact_relative_translation coord K B hK hB test smooth {a | reg a} (Metric.ball 0 r)
    (isOpen_regularProjectiveRoots seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames hf hs)
    Metric.isOpen_ball (fun _ h => boundary _ h) ball reg (fun _ h => h) free tol htol

#print axioms fixed_regular_boundary_translation
#print axioms isOpen_regularProjectiveRoots
end CriticalEmbedding.Coefficients.FlagStarRows
