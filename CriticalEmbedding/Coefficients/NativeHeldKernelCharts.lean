import CriticalEmbedding.Coefficients.NativeGammaKernel
import CriticalEmbedding.Foundations.Phase1.ProjectionInterfaces

/-! The actual held rows in material charts and real lifts of the torus.
The chart contains every differential of the solved scalars and both
public harmonics, including their sum. The coordinate operator is smooth
on a neighborhood in which the pulse is a free real variable. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Matrix Set Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section Operators

variable {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℕ}

/-- Convert the list of components to an operator with Euclidean
target. This changes no scalar value or kernel. -/
def stackEuclidean : (Fin q → (Y →L[ℝ] ℝ)) →L[ℝ] (Y →L[ℝ] EuclideanSpace ℝ (Fin q)) :=
  let e := (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearEquiv
  LinearMap.toContinuousLinearMap {
    toFun := fun r => e.toContinuousLinearMap.comp (ContinuousLinearMap.pi r)
    map_add' := fun f g => by ext v i; rfl
    map_smul' := fun t f => by ext v i; rfl }

theorem stackEuclidean_apply (r : Fin q → Y →L[ℝ] ℝ) (v : Y) (i : Fin q) :
    stackEuclidean r v i = r i v := rfl

theorem stackEuclidean_smooth {s : Set X} (r : Fin q → X → Y →L[ℝ] ℝ)
    (hr : ∀ i, ContDiffOn ℝ ∞ (r i) s) :
    ContDiffOn ℝ ∞ (fun x => stackEuclidean (fun i => r i x)) s :=
  stackEuclidean.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hr)

end Operators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {n p q m : ℕ}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Y" => StressCoordinateModel n
local notation "S" => SymmetricSquare E

private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup S)

private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ S)

private local instance originalFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ S)

variable (b : Module.Basis (Fin n) ℝ E) (c : M)

/-- Model-to-original-coordinate map over the named material chart. -/
def originalStressFrame (x : M) (hx : x ∈ (extChartAt I c).source) : Y ≃L[ℝ] Old x :=
  let e := trivializationAt S (stressBundleCore I M).Fiber c
  have hmem : x ∈ e.baseSet := by
    change x ∈ (chartAt H c).source
    simpa only [extChartAt_source] using hx
  (NativeStress.coordinateEquiv b).symm.trans (e.continuousLinearEquivAt ℝ x hmem).symm

theorem originalStressFrame_apply (x : M) (hx : x ∈ (extChartAt I c).source) (v : Y) :
    originalStressFrame (I := I) b c x hx v =
      (trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x ((NativeStress.coordinateEquiv b).symm v) := by
  let e := trivializationAt S (stressBundleCore I M).Fiber c
  have hmem : x ∈ e.baseSet := by
    change x ∈ (chartAt H c).source
    simpa only [extChartAt_source] using hx
  change (e.continuousLinearEquivAt ℝ x hmem).symm ((NativeStress.coordinateEquiv b).symm v) = _
  exact DFunLike.congr_fun (e.symm_continuousLinearEquivAt_eq' hmem) _

/-- Polynomial expression in the actual chart firsts of the scalar.
Its constant coefficients are the true polar readings of model stresses. -/
def heldChartSquare (f : M → ℝ) (y : E) : Y →L[ℝ] ℝ :=
  let a (i : Fin n) := fderiv ℝ (f ∘ (extChartAt I c).symm) y (b i)
  (1/2 : ℝ) • ∑ i, ∑ j, (a i*a j) •
    (NativeStress.modelPolarRow (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap).comp
      (NativeStress.coordinateEquiv b).symm.toContinuousLinearMap

theorem heldChartSquare_smooth (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (heldChartSquare (I := I) b c f) (extChartAt I c).target := by
  let a (y : E) (i : Fin n) := fderiv ℝ (f ∘ (extChartAt I c).symm) y (b i)
  have hfun : ContDiffOn ℝ ∞ (f ∘ (extChartAt I c).symm) (extChartAt I c).target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have ha (i : Fin n) : ContDiffOn ℝ ∞ (fun y => a y i) (extChartAt I c).target :=
    (hfun.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) c) (by simp)).clm_apply contDiffOn_const
  let row (i j : Fin n) : Y →L[ℝ] ℝ :=
    (NativeStress.modelPolarRow (b.coord i).toContinuousLinearMap
      (b.coord j).toContinuousLinearMap).comp (NativeStress.coordinateEquiv b).symm.toContinuousLinearMap
  have piece (i j : Fin n) :
      ContDiffOn ℝ ∞ (fun y => (a y i * a y j) • row i j) (extChartAt I c).target :=
    ((ha i).mul (ha j)).smul (contDiffOn_const (c := row i j))
  have total : ContDiffOn ℝ ∞ (fun y => ∑ i, ∑ j, (a y i * a y j) • row i j)
      (extChartAt I c).target :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => piece i j
  exact (contDiffOn_const (c := (1/2 : ℝ))).smul total

theorem heldChartSquare_original (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (x : M)
    (hx : x ∈ (extChartAt I c).source) (v : Y) :
    heldChartSquare (I := I) b c f (extChartAt I c x) v =
      NativeStress.originalSquare (I := I) x (mvfderiv I f x) (originalStressFrame (I := I) b c x hx v) := by
  let Q := Stress.referenceNormalSprayStressQuadratic I M x (originalStressFrame (I := I) b c x hx v)
  have h := chart_quadratic_square b c x hx Q f (hf.mdifferentiableAt (by simp))
  have hpol (i j : Fin n) : Q.polarBilin (chartCotangent (I := I) b c x i) (chartCotangent (I := I) b c x j) =
      NativeStress.modelPolarRow (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap
        ((NativeStress.coordinateEquiv b).symm v) := by
    dsimp only [Q]
    rw [originalStressFrame_apply]
    exact NativeStress.polar_in_native_chart c x hx _ _ _
  simp only [hpol] at h
  simp only [heldChartSquare,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]
  change _ = Q (mvfderiv I f x)
  calc
    _ = (1 / 2 : ℝ) * (2 * Q (mvfderiv I f x)) :=
      congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) h.symm
    _ = _ := by ring

/-- A real lift of the original integer torus character in its assigned
bank. Its reduction is the actual public angle. -/
def publicRealAngle {R U : Type*} [Fintype R] (axis : R ⊕ (R ⊕ U) ≃ Fin p)
    (elem : Fin 2 → Bank n × R → ℤ) (a : Fin 2) (l : Fin (count n)) (i : Fin 2)
    (v : Fin p → ℝ) : ℝ :=
  ∑ j, (elem a (.inr (l,i),j) : ℝ) * v (axis (if a = 0 then .inl j else .inr (.inl j)))

theorem publicRealAngle_smooth {R U : Type*} [Fintype R] (axis : R ⊕ (R ⊕ U) ≃ Fin p)
    (elem : Fin 2 → Bank n × R → ℤ) (a : Fin 2) (l : Fin (count n)) (i : Fin 2) :
    ContDiff ℝ ∞ (publicRealAngle axis elem a l i) := by
  unfold publicRealAngle
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin p => ℝ) _)

theorem publicRealAngle_coe {R U : Type*} [Fintype R] [Fintype U] (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    (elem : Fin 2 → Bank n × R → ℤ) (a : Fin 2) (l : Fin (count n)) (i : Fin 2) (v : Fin (n/20) → ℝ) :
    (publicRealAngle axis elem a l i v : Real.Angle) =
      publicAngle axis elem a l i (fun j => (v j : Real.Angle)) := by
  change Real.Angle.coeHom (∑ j, (elem a (.inr (l,i),j) : ℝ) *
    v (axis (if a = 0 then .inl j else .inr (.inl j)))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Real.Angle.intCast_mul_eq_zsmul _ _

abbrev HeldChartMark (E : Type*) (p : ℕ) := E × ((Fin p → ℝ) × ℝ)

variable (F : Fin q → M → ℝ) (pub : Fin 2 → Fin (count n) → Fin 2 → M → ℝ)
  (recv : Fin q → Fin 2) (pulse : Fin q) (amp : Fin q → M → ℝ)
  (δ : ℝ) (C : Matrix (Fin (count n)) (Fin m) ℝ) (code : Fin q → Fin m → ℝ)
  (angle : Fin 2 → Fin (count n) → Fin 2 → (Fin p → ℝ) → ℝ)

private def chartHarmonic (j : Fin q) (l : Fin (count n)) (y : HeldChartMark E p) : Y →L[ℝ] ℝ :=
  let u := angle (recv j) l 0 y.2.1
  let v := angle (recv j) l 1 y.2.1
  (-Real.cos u) • heldChartSquare (I := I) b c (pub (recv j) l 0) y.1 +
    (-Real.cos v) • heldChartSquare (I := I) b c (pub (recv j) l 1) y.1 +
    (-Real.cos (u+v)) • heldChartSquare (I := I) b c (pub (recv j) l 0 + pub (recv j) l 1) y.1

/-- Smooth coordinate operator on unrestricted real angle and pulse
parameters and on the chart target. -/
def physicalHeldChart (y : HeldChartMark E p) : Y →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  stackEuclidean fun j => pulseDiagonal pulse y.2.2 j • heldChartSquare (I := I) b c (F j) y.1 +
    (δ*amp j ((extChartAt I c).symm y.1)) •
      ∑ l, C.mulVec (code j) l • chartHarmonic (I := I) b c pub recv angle j l y

theorem physicalHeldChart_smooth
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F j)) (hp : ∀ a l i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a l i))
    (hm : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (amp j)) (ha : ∀ a l i, ContDiff ℝ ∞ (angle a l i)) :
    ContDiffOn ℝ ∞ (physicalHeldChart (I := I) b c F pub recv pulse amp δ C code angle) ((extChartAt I c).target ×ˢ univ) := by
  let U : Set (HeldChartMark E p) := (extChartAt I c).target ×ˢ univ
  have sq (f : M → ℝ) (h : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
      ContDiffOn ℝ ∞ (fun y : HeldChartMark E p => heldChartSquare (I := I) b c f y.1) U :=
    (heldChartSquare_smooth (I := I) b c f h).comp contDiff_fst.contDiffOn (fun _ hy => hy.1)
  have angles (a l i) : ContDiff ℝ ∞ (fun y : HeldChartMark E p => angle a l i y.2.1) :=
    (ha a l i).comp (contDiff_fst.comp contDiff_snd)
  have harmon (j l) : ContDiffOn ℝ ∞ (chartHarmonic (I := I) b c pub recv angle j l) U :=
    (((angles _ l 0).cos.neg.contDiffOn.smul (sq _ (hp _ l 0))).add
      ((angles _ l 1).cos.neg.contDiffOn.smul (sq _ (hp _ l 1)))).add
      (((angles _ l 0).add (angles _ l 1)).cos.neg.contDiffOn.smul (sq _ ((hp _ l 0).add (hp _ l 1))))
  apply stackEuclidean_smooth
  intro j
  have hdiag : ContDiff ℝ ∞ (fun y : HeldChartMark E p => pulseDiagonal pulse y.2.2 j) := by
    by_cases h : j=pulse
    · simp only [pulseDiagonal,if_pos h]; exact contDiff_snd.comp contDiff_snd
    · simp only [pulseDiagonal,if_neg h]; exact contDiff_const
  have hamp : ContDiffOn ℝ ∞ (fun y : HeldChartMark E p => amp j ((extChartAt I c).symm y.1)) U :=
    (((hm j).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).comp
      contDiff_fst.contDiffOn (fun _ hy => hy.1)
  exact (hdiag.contDiffOn.smul (sq _ (hf j))).add
    (((contDiffOn_const (c := δ)).mul hamp).smul (ContDiffOn.sum fun l _ =>
      (contDiffOn_const (c := C.mulVec (code j) l)).smul (harmon j l)))

section AlgebraicCharts

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The original row equations have one smooth family of exact solves
for arbitrary right-hand sides near a surjective point. The companion
orthogonal projections give the actual moving kernels on that open set. -/
theorem local_smooth_kernel_chart (H : X → V →L[ℝ] W) (U : Set X) (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) (x : X) (hx : x∈U) (hs : Surjective (H x)) :
    ∃ Ω : Set X, IsOpen Ω ∧ x ∈ Ω ∧ Ω ⊆ U ∧
      ∃ R : X → W →L[ℝ] V, ContDiffOn ℝ ∞ R Ω ∧
        (∀ y ∈ Ω, (H y).comp (R y) = ContinuousLinearMap.id ℝ W) ∧
        ContDiffOn ℝ ∞ (fun y => (H y).ker.starProjection) Ω ∧
        (∀ y ∈ Ω, (H y).ker.starProjection.range = (H y).ker) := by
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨J,hJ⟩ := (H x).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let T := J.toContinuousLinearMap
  let K (y : X) := (H y).comp T
  have hK : ContDiffOn ℝ ∞ K U := hH.clm_comp contDiffOn_const
  have hbase : K x = 1 := by
    ext v
    exact LinearMap.congr_fun hJ v
  let Ω := U ∩ K ⁻¹' {D : W →L[ℝ] W | IsUnit D}
  have hopen : IsOpen Ω := hK.continuousOn.isOpen_inter_preimage hU Units.isOpen
  have hxΩ : x∈Ω := ⟨hx,by change IsUnit (K x); rw [hbase]; exact isUnit_one⟩
  have sub : Ω ⊆ U := fun _ hy => hy.1
  let R (y : X) := T.comp (Ring.inverse (K y))
  have hinv : ContDiffOn ℝ ∞ (fun y => Ring.inverse (K y)) Ω := by
    intro y hy
    obtain ⟨u,hu⟩ := (show IsUnit (K y) from hy.2)
    have hd : ContDiffAt ℝ ∞ Ring.inverse (K y) := by
      rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact hd.comp_contDiffWithinAt y (hK.mono sub y hy)
  have right (y : X) (hy : y∈Ω) : (H y).comp (R y) = ContinuousLinearMap.id ℝ W := by
    obtain ⟨u,hu⟩ := (show IsUnit (K y) from hy.2)
    change (K y) * Ring.inverse (K y) = 1
    rw [← hu,Ring.inverse_unit,u.mul_inv]
  have onto (y : X) (hy : y∈Ω) : Surjective (H y) := fun v =>
    ⟨R y v,DFunLike.congr_fun (right y hy) v⟩
  exact ⟨Ω,hopen,hxΩ,sub,R,contDiffOn_const.clm_comp hinv,right,
    contDiffOn_kernel_starProjection H (hH.mono sub) onto,fun y _ => (H y).ker.range_starProjection⟩

/-- Project a basis of the initial kernel. Linear independence persists
on an open neighborhood, and rank-nullity then identifies its span with
each new kernel. Every frame vector is smooth in ambient coordinates. -/
theorem moving_kernel_frame (H : X → V →L[ℝ] W) (U : Set X) (hU : IsOpen U) (x : X) (hx : x∈U)
    (hP : ContDiffOn ℝ ∞ (fun y => (H y).ker.starProjection) U)
    (hs : ∀ y ∈ U, Surjective (H y)) (k : ℕ) (hk : Module.finrank ℝ (H x).ker = k) :
    ∃ A : Set X, IsOpen A ∧ x∈A ∧ A ⊆ U ∧ ∃ frame : Fin k → X → V,
      (∀ i, ContDiffOn ℝ ∞ (frame i) A) ∧ ∀ y ∈ A, LinearIndependent ℝ (fun i => frame i y) ∧
        Submodule.span ℝ (range fun i => frame i y) = (H y).ker := by
  let β := (Module.finBasis ℝ (H x).ker).reindex (finCongr hk)
  let frame (i : Fin k) (y : X) := (H y).ker.starProjection (β i : V)
  have hfr (i) : ContDiffOn ℝ ∞ (frame i) U := hP.clm_apply contDiffOn_const
  have hli : LinearIndependent ℝ (fun i => frame i x) := by
    have hb := β.linearIndependent.map' (H x).ker.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    simpa only [frame,Submodule.starProjection_mem_subspace_eq_self,Function.comp_def,Submodule.subtype_apply] using hb
  let A := U ∩ (fun y i => frame i y) ⁻¹' {f : Fin k → V | LinearIndependent ℝ f}
  have hA : IsOpen A := (contDiffOn_pi.mpr hfr).continuousOn.isOpen_inter_preimage hU isOpen_setOfPred_linearIndependent
  have incl : A ⊆ U := fun _ hy => hy.1
  refine ⟨A,hA,⟨hx,hli⟩,incl,frame,fun i => (hfr i).mono incl,?_⟩
  intro y hy
  have ly : LinearIndependent ℝ (fun i => frame i y) := hy.2
  have dims (t : X) (ht : t∈U) : Module.finrank ℝ W + Module.finrank ℝ (H t).ker = Module.finrank ℝ V := by
    have ht' := (H t).toLinearMap.finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr (hs t ht),finrank_top] at ht'
  refine ⟨ly,Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (H y).ker.starProjection_apply_mem _
  · rw [finrank_span_eq_card ly,Fintype.card_fin]
    have h₁ := dims x hx
    have h₂ := dims y hy.1
    omega

end AlgebraicCharts

section Actual

variable {pos : 0<n} (D : NativeInventory I M n pos)

private local instance nativeHeldKernelChartsCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- At fixed elected coupling the full held stack on the original
stress fiber, at the original torus and pulse mark. -/
def originalIntegerHeld {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    {lo hi : ℝ} (ε : ℝ) (mark : PaidMark n M lo hi) : Old mark.1 →L[ℝ] (Fin (D.beforePulse+1) → ℝ) :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (y : PaidMark n M lo hi) := publicAngle axis z.elementary a l i y.2.1
  NativeStress.originalHeld foot A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C
    (restoredMasterCode z D.name recv (rowCode code))
    (originalPublicHarmonic (I := I) foot angles (publicScalar axis z raw)) (ε,mark)

/-- Genuine chart representative on material coordinates, the complete
integer angle lift and a real interval extending past either pulse endpoint. -/
def nativeIntegerHeldChart {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) : HeldChartMark E (n/20) → Y →L[ℝ] EuclideanSpace ℝ (Fin (D.beforePulse+1)) :=
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  physicalHeldChart (I := I) b c (fun i x => solvedScalarFamily A ds base ε x i) (publicScalar axis z raw)
    recv (Fin.last D.beforePulse) (siteAmplitude upperSiteLabel d) δ C (restoredMasterCode z D.name recv (rowCode code))
    (publicRealAngle axis z.elementary)

variable {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (ε : ℝ)

local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver D.name
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε
local notation "Hchart" => nativeIntegerHeldChart (I := I) b c D raw z m ρ θ d ds δ C code ε
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε

theorem nativeIntegerHeldChart_smooth (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hsol : ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    ContDiffOn ℝ ∞ Hchart ((extChartAt I c).target ×ˢ univ) := by
  apply physicalHeldChart_smooth (I := I)
  · exact fun i => (ContinuousLinearMap.proj i : (Fin (D.beforePulse+1) → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hsol
  · exact fun _ _ _ => linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  · exact siteAmplitude_contMDiff upperSiteLabel d hd
  · exact publicRealAngle_smooth axis z.elementary

theorem nativeIntegerHeldChart_original (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) {lo hi : ℝ}
    (x : M) (hx : x ∈ (extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi)
    (Q : Y) (j : Fin (D.beforePulse+1)) :
    Hchart (extChartAt I c x,v,s.val) Q j =
      Hold (x,(fun i => (v i : Real.Angle)),s) (originalStressFrame (I := I) b c x hx Q) j := by
  let pub := publicScalar axis z raw
  have hF (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => Sols y i) :=
    (ContinuousLinearMap.proj i : (Fin (D.beforePulse+1) → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hsol
  have hpub (a l i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a l i) :=
    linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  have eF (i) := heldChartSquare_original (I := I) b c _ (hF i) x hx Q
  have eP (a l i) := heldChartSquare_original (I := I) b c _ (hpub a l i) x hx Q
  have eS (a l) := heldChartSquare_original (I := I) b c _ ((hpub a l 0).add (hpub a l 1)) x hx Q
  have eA (a l i) : (publicAngle axis z.elementary a l i (fun j => (v j : Real.Angle))).cos =
      Real.cos (publicRealAngle axis z.elementary a l i v) := by rw [← publicRealAngle_coe,Real.Angle.cos_coe]
  have eAS (a l) : (publicAngle axis z.elementary a l 0 (fun j => (v j : Real.Angle)) +
      publicAngle axis z.elementary a l 1 (fun j => (v j : Real.Angle))).cos =
      Real.cos (publicRealAngle axis z.elementary a l 0 v + publicRealAngle axis z.elementary a l 1 v) := by
    rw [← publicRealAngle_coe,← publicRealAngle_coe,← Real.Angle.coe_add,Real.Angle.cos_coe]
  simp only [nativeIntegerHeldChart,physicalHeldChart,chartHarmonic,stackEuclidean_apply,originalIntegerHeld,
    NativeStress.originalHeld,originalPublicHarmonic,paidPulse,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    smul_eq_mul,(extChartAt I c).left_inv hx,eF,eP,eS,eA,eAS,pub,
    (show (layout).target = upperSiteLabel by rfl)]

/-- Each paid mark has a smooth kernel projection in a fixed stress
chart and a smooth right inverse in a full open neighborhood of its
real angle lift and pulse. Its kernel is exactly the original one. -/
theorem nativeIntegerHeld_kernel_chart (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hsol : ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) {lo hi : ℝ}
    (x : M) (hx : x ∈ (extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi)
    (hpaid : NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε (x,(fun i => (v i : Real.Angle)),s)) :
    let y : HeldChartMark E (n/20) := (extChartAt I c x,v,s.val)
    ∃ Ω : Set (HeldChartMark E (n/20)), IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ (extChartAt I c).target ×ˢ univ ∧
      ∃ R : HeldChartMark E (n/20) → EuclideanSpace ℝ (Fin (D.beforePulse+1)) →L[ℝ] Y,
        ContDiffOn ℝ ∞ R Ω ∧ (∀ t ∈ Ω, (Hchart t).comp (R t) = ContinuousLinearMap.id ℝ _) ∧
        ContDiffOn ℝ ∞ (fun t => (Hchart t).ker.starProjection) Ω ∧
        (∀ t ∈ Ω, (Hchart t).ker.starProjection.range = (Hchart t).ker) ∧
        ((Hchart y).ker.map (originalStressFrame (I := I) b c x hx).toLinearEquiv.toLinearMap =
          (Hold (x,(fun i => (v i : Real.Angle)),s)).ker) := by
  intro y
  let mark : PaidMark n M lo hi := (x,(fun i => (v i : Real.Angle)),s)
  let e := originalStressFrame (I := I) b c x hx
  have ident (w : Y) (j : Fin (D.beforePulse+1)) :
      Hchart y w j = Hold mark (e w) j :=
    nativeIntegerHeldChart_original b c D raw z m ρ θ d ds δ C code ε hraw hsol x hx v s w j
  have hsur : Surjective (Hold mark) := hpaid.1.1
  have onto : Surjective (Hchart y) := by
    intro target
    obtain ⟨Q,hQ⟩ := hsur (fun i => target i)
    refine ⟨e.symm Q,?_⟩
    ext j
    change Hchart y (e.symm Q) j = target j
    exact (ident (e.symm Q) j).trans
      ((congrArg (fun u : Old x => Hold mark u j) (e.apply_symm_apply Q)).trans (congrFun hQ j))
  have isKer : (Hchart y).ker.map e.toLinearEquiv.toLinearMap = (Hold mark).ker := by
    ext Q
    constructor
    · rintro ⟨w,hw,rfl⟩
      apply funext
      intro j
      change Hold mark (e w) j = 0
      exact (ident w j).symm.trans
        (congrArg (fun t : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => t j)
          (show Hchart y w = 0 from hw))
    · intro hQ
      refine ⟨e.symm Q,?_,e.apply_symm_apply Q⟩
      change Hchart y (e.symm Q) = 0
      ext j
      change Hchart y (e.symm Q) j = 0
      exact (ident (e.symm Q) j).trans
        ((congrArg (fun u : Old x => Hold mark u j) (e.apply_symm_apply Q)).trans
          (congrFun (show Hold mark Q = 0 from hQ) j))
  obtain ⟨Ω,hΩ,hy,hsub,R,hR,hr,hP,hrange⟩ := local_smooth_kernel_chart Hchart _
    ((isOpen_extChartAt_target (I := I) c).prod isOpen_univ)
    (nativeIntegerHeldChart_smooth b c D raw z m ρ θ d ds δ C code ε hraw hd hsol) y
    ⟨(extChartAt I c).map_source hx,mem_univ _⟩ onto
  exact ⟨Ω,hΩ,hy,hsub,R,hR,hr,hP,hrange,isKer⟩

/-- All the local neighborhoods and their exact original kernel maps
on the same pulse slab, at one selected positive coupling. -/
def NativeHeldChartsOn (lo hi : ℝ) : Prop :=
  ∀ (center x : M) (hx : x ∈ (extChartAt I center).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
    let y : HeldChartMark E (n/20) := (extChartAt I center x,v,s.val)
    let H₀ := nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε
    ∃ Ω : Set (HeldChartMark E (n/20)), IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ (extChartAt I center).target ×ˢ univ ∧
      ∃ R : HeldChartMark E (n/20) → EuclideanSpace ℝ (Fin (D.beforePulse+1)) →L[ℝ] Y,
        ContDiffOn ℝ ∞ R Ω ∧ (∀ t ∈ Ω, (H₀ t).comp (R t) = ContinuousLinearMap.id ℝ _) ∧
        ContDiffOn ℝ ∞ (fun t => (H₀ t).ker.starProjection) Ω ∧
        (∀ t ∈ Ω, (H₀ t).ker.starProjection.range = (H₀ t).ker) ∧
        ((H₀ y).ker.map (originalStressFrame (I := I) b center x hx).toLinearEquiv.toLinearMap =
          (Hold (x,(fun i => (v i : Real.Angle)),s)).ker)

/-- Local frames consisting of exactly the paid number of independent
smooth stresses, on every actual material chart and every lift. -/
def NativeHeldFramesOn (lo hi : ℝ) : Prop :=
  ∀ (center x : M) (hx : x ∈ (extChartAt I center).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
    let y : HeldChartMark E (n/20) := (extChartAt I center x,v,s.val)
    let H₀ := nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε
    ∃ A : Set (HeldChartMark E (n/20)), IsOpen A ∧ y∈A ∧ A ⊆ (extChartAt I center).target ×ˢ univ ∧
      ∃ frame : Fin (2*n-1) → HeldChartMark E (n/20) → Y,
        (∀ i, ContDiffOn ℝ ∞ (frame i) A) ∧ ∀ t ∈ A, LinearIndependent ℝ (fun i => frame i t) ∧
          Submodule.span ℝ (range fun i => frame i t) = (H₀ t).ker

theorem NativeHeldChartsOn.frames (lo hi : ℝ) (charts : NativeHeldChartsOn b D raw z m ρ θ d ds δ C code ε lo hi) :
    NativeHeldFramesOn b D raw z m ρ θ d ds δ C code ε lo hi := by
  intro center x hx v s
  obtain ⟨Ω,hΩ,hxΩ,sub,R,_,hr,hP,_,_⟩ := charts center x hx v s
  let H₀ := nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε
  let y : HeldChartMark E (n/20) := (extChartAt I center x,v,s.val)
  have sur (t) (ht : t∈Ω) : Surjective (H₀ t) := fun w => ⟨R t w,DFunLike.congr_fun (hr t ht) w⟩
  have dim : Module.finrank ℝ (H₀ y).ker = 2*n-1 := by
    have h := (H₀ y).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (sur y hxΩ),finrank_top,finrank_euclideanSpace_fin] at h
    have target : Module.finrank ℝ Y = (n+1).choose 2 := finrank_euclideanSpace_fin
    have hq := D.heldCount
    have hc := stressHeldCount pos
    omega
  obtain ⟨A,hA,hy,hsub,frame,hs,hf⟩ := moving_kernel_frame H₀ Ω hΩ y hxΩ hP sur _ dim
  exact ⟨A,hA,hy,hsub.trans sub,frame,hs,hf⟩

/-- Extract the smooth local charts on one common positive interval
of the original election. The actual solved fields are smooth there by
the coupled equation in the same paid window. -/
theorem NativeExactHeldWindow.kernel_charts (sf : OldLine n → M → ℝ)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi : ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ t, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d t))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε ∈ Ioc 0 a, NativeHeldChartsOn b D raw z m ρ θ d ds δ C code ε lo hi ∧
      NativeHeldFramesOn b D raw z m ρ θ d ds δ C code ε lo hi := by
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,works,paid⟩ := win
  refine ⟨a,ha,?_⟩
  intro ε hε
  have charts : NativeHeldChartsOn b D raw z m ρ θ d ds δ C code ε lo hi := by
    intro center x hx v s
    have hsol := (works ε (by rw [abs_of_pos hε.1]; exact hε.2)).1
    have hp := (paid ε hε).2.2.2 (x,(fun i => (v i : Real.Angle)),s)
    exact nativeIntegerHeld_kernel_chart b center D raw z m ρ θ d ds δ C code ε hraw hd hsol metric x hx v s hp
  exact ⟨charts,NativeHeldChartsOn.frames b D raw z m ρ θ d ds δ C code ε lo hi charts⟩

end Actual

#print axioms nativeIntegerHeldChart_original
#print axioms local_smooth_kernel_chart
#print axioms nativeIntegerHeld_kernel_chart
#print axioms NativeExactHeldWindow.kernel_charts

end CriticalEmbedding.Coefficients.FlagStarRows
