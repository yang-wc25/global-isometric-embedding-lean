import CriticalEmbedding.Coefficients.ProjectiveDiscriminantChart

/-! Smooth normal coordinates for the original all-angle discriminant,
including the surrounding good parameters and the zero section. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

open Set Function Filter Module Manifold
open scoped ContDiff Topology Classical

section NormalCoordinates

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The tangent coordinate takes values in the actual kernel of the
residual derivative. The other coordinate is the original residual
function itself. -/
structure ResidualCoordinates (F : P → Y) (a : P) (O : Set P) where
  chart : OpenPartialHomeomorph P ((fderiv ℝ F a).toLinearMap.ker × Y)
  source_le : chart.source⊆O
  center : a∈chart.source
  at_center : chart a=(0,0)
  normal_coordinate : ∀ p,(chart p).2=F p
  to_smooth : ContDiffOn ℝ ∞ chart chart.source
  from_smooth : ContDiffOn ℝ ∞ chart.symm chart.target

theorem residualCoordinates (F : P → Y) (a : P) (O : Set P) (ho : IsOpen O) (atO : a∈O)
    (sm : ContDiffOn ℝ ∞ F O) (zero : F a=0) (onto : Surjective (fderiv ℝ F a)) :
    Nonempty (ResidualCoordinates F a O) := by
  letI : CompleteSpace P := FiniteDimensional.complete ℝ P
  let D : P →L[ℝ] Y := fderiv ℝ F a
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let R : Y →L[ℝ] P := l.toContinuousLinearMap
  have right (y : Y) : D (R y)=y := DFunLike.congr_fun hl y
  let difference : P →L[ℝ] P := ContinuousLinearMap.id ℝ P-R.comp D
  have inKer (p : P) : difference p∈D.toLinearMap.ker := by
    change D (p-R (D p))=0
    rw [map_sub,right,sub_self]
  let T : P →L[ℝ] D.toLinearMap.ker := difference.codRestrict D.toLinearMap.ker inKer
  let L : P →L[ℝ] D.toLinearMap.ker × Y := T.prod D
  have bij : Bijective L := by
    constructor
    · intro p q eq
      have ht : T p=T q := congrArg Prod.fst eq
      have hd : D p=D q := congrArg Prod.snd eq
      have hv := congrArg (fun t : D.toLinearMap.ker => (t : P)) ht
      change p-R (D p)=q-R (D q) at hv
      rw [hd] at hv
      exact sub_right_cancel hv
    · rintro ⟨t,y⟩
      refine ⟨t.val+R y,Prod.ext (Subtype.ext ?_) ?_⟩
      · change (t.val+R y)-R (D (t.val+R y))=t.val
        rw [map_add,show D t.val=0 from t.property,right,zero_add,add_sub_cancel_right]
      · change D (t.val+R y)=y
        rw [map_add,show D t.val=0 from t.property,right,zero_add]
  let e : P ≃L[ℝ] D.toLinearMap.ker×Y := (LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv
  let H (p : P) : D.toLinearMap.ker×Y := (T p-T a,F p)
  have on : ContDiffOn ℝ ∞ H O := (T.contDiff.contDiffOn.sub contDiffOn_const).prodMk sm
  have centerSmooth : ContDiffAt ℝ ∞ H a := on.contDiffAt (ho.mem_nhds atO)
  have sm₀ : ContDiffAt ℝ ∞ F a := sm.contDiffAt (ho.mem_nhds atO)
  have derivL : HasFDerivAt H L a :=
    (T.hasFDerivAt.sub_const (T a)).prodMk (sm₀.differentiableAt (by simp)).hasFDerivAt
  have deriv : HasFDerivAt H (e : P →L[ℝ] D.toLinearMap.ker×Y) a := derivL
  let coord := centerSmooth.toOpenPartialHomeomorph H (f' := e) deriv (by simp)
  let U : Set P := {p | Surjective (fderiv ℝ H p)}
  have openSurj : IsOpen {d : P →L[ℝ] D.toLinearMap.ker × Y | Surjective d} :=
    CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have dsmooth : ContDiffOn ℝ ∞ (fderiv ℝ H) O := on.fderiv_of_isOpen ho (by simp)
  have hU : IsOpen (O∩U) := dsmooth.continuousOn.isOpen_inter_preimage ho openSurj
  have center : a∈coord.source := centerSmooth.mem_toOpenPartialHomeomorph_source (f' := e) deriv (by simp)
  have inside : a∈U := by
    change Surjective (fderiv ℝ H a)
    rw [deriv.fderiv]
    exact e.surjective
  let chart := coord.restrOpen (O∩U) hU
  refine ⟨⟨chart,fun _ h => h.2.1,⟨center,atO,inside⟩,Prod.ext (sub_self _) zero,fun _ => rfl,
    on.mono (fun _ h => h.2.1),?_⟩⟩
  intro y hy
  have pre : chart.symm y∈O∩U := (chart.map_target hy).2
  let d : P →L[ℝ] D.toLinearMap.ker × Y := fderiv ℝ H (chart.symm y)
  have dims : Module.finrank ℝ P = Module.finrank ℝ (D.toLinearMap.ker × Y) := e.toLinearEquiv.finrank_eq
  have surj : Surjective d := pre.2
  have inj : Injective d := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := d.toLinearMap) dims).mpr surj
  let eqv : P ≃L[ℝ] D.toLinearMap.ker × Y :=
    (LinearEquiv.ofBijective d.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  have smoothAt : ContDiffAt ℝ ∞ H (chart.symm y) := on.contDiffAt (ho.mem_nhds pre.1)
  have Dinv : HasFDerivAt H (eqv : P →L[ℝ] D.toLinearMap.ker × Y) (chart.symm y) :=
    (smoothAt.differentiableAt (by simp)).hasFDerivAt
  exact (chart.contDiffAt_symm (f₀' := eqv) hy Dinv smoothAt).contDiffWithinAt

/-- In normal product coordinates an open tangent set and a positive
closed normal disk fit in the common smooth chart. The defining residual
on each of these disks is exactly its normal coordinate. -/
theorem ResidualCoordinates.normal_disk {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O) :
    ∃ (U : Set (fderiv ℝ F a).toLinearMap.ker) (r : ℝ),IsOpen U ∧ 0∈U ∧ 0<r ∧
      U×ˢMetric.closedBall (0:Y) r⊆H.chart.target ∧
      ∀ u∈U,∀ v∈Metric.closedBall (0:Y) r,
        H.chart.symm (u,v)∈O ∧ F (H.chart.symm (u,v))=v := by
  have start : ((0 : (fderiv ℝ F a).toLinearMap.ker),(0 : Y))∈H.chart.target := H.at_center ▸ H.chart.map_source H.center
  obtain ⟨U,V,hU,hV,uz,vz,box⟩ := mem_nhds_prod_iff'.mp (H.chart.open_target.mem_nhds start)
  obtain ⟨R,hR,Rt⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds vz)
  let r : ℝ := R/2
  have hr : 0<r := half_pos hR
  have hits : U×ˢMetric.closedBall (0:Y) r⊆H.chart.target := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    exact box ⟨hu,Rt (Metric.closedBall_subset_ball (half_lt_self hR) hv)⟩
  refine ⟨U,r,hU,uz,hr,hits,?_⟩
  intro u hu v hv
  have h : (u,v)∈H.chart.target := hits ⟨hu,hv⟩
  exact ⟨H.source_le (H.chart.map_target h),(H.normal_coordinate _).symm.trans
    (congrArg Prod.snd (H.chart.right_inv h))⟩

end NormalCoordinates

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

private local instance nativeDiscriminantSliceCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi)
local notation "Model" => Equatorial.ProjectorModel n (n-1)

local notation "Marks" => Equatorial.ProjectiveMark (E := Nrm x) z.oldRows
local notation "Roots" => rootSet (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
  (lo := lo) (hi := hi) (code := code) seed D raw z m ρ sf θ d ds b ε δ C x pulse
local notation "Disc" => discriminant (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
  (lo := lo) (hi := hi) (code := code) seed D raw z m ρ sf θ d ds b ε δ C x pulse
local notation "unique" => uniqueMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
  (lo := lo) (hi := hi) (code := code) seed D raw z m ρ sf θ d ds b ε δ C x pulse


include g in
/-- A product chart on the original parameter space along its all-angle
discriminant. Every nearby failed compression is on the zero section,
and every nonzero vector on each displayed normal disk gives a
parameter where all the original compressions are onto. -/
theorem original_discriminant_normal_slice (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Disc) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a.val.val i x).toLinearMap.range) :
    let compression := fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
      (lo := lo) (hi := hi) (code := code) seed x D raw z m ρ sf θ d ds b ε δ C pulse
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (mark : Par → Model) (read : Frm →L[ℝ] Model) (F : Par → read.toLinearMap.ker) (O : Set Par)
        (H : ResidualCoordinates F a.val.val O),
      Module.finrank ℝ read.toLinearMap.ker=n+1-n/20 ∧ IsOpen O ∧ a.val.val∈O ∧
      ContDiffOn ℝ ∞ mark O ∧ ContDiffOn ℝ ∞ F O ∧
      Equatorial.chartMark z.oldRows basis d₀.pivot (mark a.val.val)=unique a ∧
      (∀ p∈H.chart.source,((∃ v : Ang,¬Surjective (compression p v)) ↔ (H.chart p).2=0) ∧
        mark p∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source ∧
        ∀ k : Marks,(p,k)∈Roots → k=Equatorial.chartMark z.oldRows basis d₀.pivot (mark p)) ∧
      ∃ (U : Set (fderiv ℝ F a.val.val).toLinearMap.ker) (r : ℝ),IsOpen U ∧ 0∈U ∧ 0<r ∧
        U×ˢMetric.closedBall (0:read.toLinearMap.ker) r⊆H.chart.target ∧
        ∀ t∈U,∀ v∈Metric.closedBall (0:read.toLinearMap.ker) r,
          let p := H.chart.symm (t,v)
          H.chart p=(t,v) ∧ F p=v ∧
          ((∃ y : Ang,¬Surjective (compression p y)) ↔ v=0) ∧
          ((∀ y : Ang,Surjective (compression p y)) ↔ v≠0) := by
  intro compression
  obtain ⟨basis,d₀,fr,k,G,_,name,dim,_,_,O,op,has,markSmooth,FSmooth,uniform⟩ :=
    original_discriminant_projector_chart_open (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) seed D raw z m ρ sf θ d ds b g ε δ C x pulse
      hn hiRef κ frames hf hs a rank
  have residualOnto : Surjective (fderiv ℝ G.residual a.val.val) := (uniform a.val.val has).1
  obtain ⟨H⟩ := residualCoordinates G.residual a.val.val O op has FSmooth G.residual_at residualOnto
  refine ⟨basis,d₀,G.mark,G.read,G.residual,O,H,dim,op,has,markSmooth,FSmooth,?_,?_,?_⟩
  · simpa only [G.mark_at] using name
  · intro p hp
    obtain ⟨_,hpos,hbad,hroots⟩ := uniform p (H.source_le hp)
    refine ⟨?_,hpos,hroots⟩
    rw [H.normal_coordinate]
    exact hbad
  · obtain ⟨U,r,hU,h0,hr,box,sections⟩ := H.normal_disk
    refine ⟨U,r,hU,h0,hr,box,?_⟩
    intro t ht v hv p
    have hit : (t,v)∈H.chart.target := box ⟨ht,hv⟩
    obtain ⟨mem,Fv⟩ := sections t ht v hv
    have normal : G.residual p=v := Fv
    have failureAt : (∃ y : Ang,¬Surjective (compression p y)) ↔ v=0 :=
      ((uniform p mem).2.2.1).trans (by rw [normal])
    have goodAt : (∀ y : Ang,Surjective (compression p y)) ↔ v≠0 := by
      simpa only [not_exists,not_not] using not_congr failureAt
    exact ⟨H.chart.right_inv hit,normal,failureAt,goodAt⟩

#print axioms ResidualCoordinates
#print axioms residualCoordinates
#print axioms ResidualCoordinates.normal_disk
#print axioms original_discriminant_normal_slice

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

