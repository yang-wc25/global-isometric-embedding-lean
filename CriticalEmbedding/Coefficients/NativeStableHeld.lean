import CriticalEmbedding.Coefficients.NativeHeldKernelCharts
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Stable splitting of the original held map. The lift of a named
right-hand side is singled out by orthogonality to the actual kernel for
the prescribed stress metric. It is computed by inverting the coupled
linear system on a stress and a multiplier, so all local expressions
describe the same global fiber map. -/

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

namespace HeldSplitting

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {V F V' F' X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "DV" => V →L[ℝ] ℝ
local notation "DF" => F →L[ℝ] ℝ

/-- The equations on the stress and its multiplier are
`G v + λ ∘ H = 0` and `H v = y`. -/
def system (G : V →L[ℝ] DV) (H : V →L[ℝ] F) : (V × DF) →L[ℝ] (DV × F) :=
  let p := ContinuousLinearMap.fst ℝ V DF
  let l := ContinuousLinearMap.snd ℝ V DF
  ((G.comp p) + (((ContinuousLinearMap.compL ℝ V F ℝ).flip H).comp l)).prod (H.comp p)

theorem system_apply (G : V →L[ℝ] DV) (H : V →L[ℝ] F) (v : V) (l : DF) :
    system G H (v,l) = (G v+l.comp H,H v) := rfl

private theorem prod_maps_smoothAt {A B C Z : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Z → A →L[ℝ] B) (g : Z → A →L[ℝ] C) (z : Z)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun t => (f t).prod (g t)) z := by
  let e := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := A) (F := B) (G := C) ℝ
  change ContDiffAt ℝ ∞ ((e : _ → _) ∘ fun t => (f t, g t)) z
  exact e.contDiff.contDiffAt.comp z (hf.prodMk hg)

private theorem system_smoothAt (G : X → V →L[ℝ] DV) (H : X → V →L[ℝ] F) (x : X)
    (hg : ContDiffAt ℝ ∞ G x) (hh : ContDiffAt ℝ ∞ H x) :
    ContDiffAt ℝ ∞ (fun t => system (G t) (H t)) x := by
  letI : NormedAddCommGroup (DF →L[ℝ] DV) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := DF) (F := DV)
  let p := ContinuousLinearMap.fst ℝ V DF
  let l := ContinuousLinearMap.snd ℝ V DF
  let pre : (V →L[ℝ] F) →L[ℝ] (DF →L[ℝ] DV) := (ContinuousLinearMap.compL ℝ V F ℝ).flip
  have hpre : ContDiffAt ℝ ∞ (fun L : V →L[ℝ] F => pre L) (H x) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] F)
      (F := DF →L[ℝ] DV) (n := ∞) pre).contDiffAt
  have dual := ContDiffAt.fun_comp (g := fun L : V →L[ℝ] F => pre L) (f := H) x hpre hh
  have one : ContDiffAt ℝ ∞ (fun t => (G t).comp p + (pre (H t)).comp l) x :=
    (hg.clm_comp (contDiffAt_const (c := p))).add (dual.clm_comp (contDiffAt_const (c := l)))
  have two : ContDiffAt ℝ ∞ (fun t => (H t).comp p) x :=
    hh.clm_comp (contDiffAt_const (c := p))
  exact prod_maps_smoothAt _ _ x one two

private theorem dual_count (T : Type*) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] :
    Module.finrank ℝ (T →L[ℝ] ℝ) = Module.finrank ℝ T :=
  (LinearMap.toContinuousLinearMap : (T →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (T →L[ℝ] ℝ)).finrank_eq.symm.trans Subspace.dual_finrank_eq

theorem system_invertible (G : V →L[ℝ] DV) (H : V →L[ℝ] F)
    (pos : ∀ v : V, v≠0 → 0<G v v) (onto : Surjective H) : (system G H).IsInvertible := by
  have inj : Injective (system G H) := by
    apply (LinearMap.ker_eq_bot (f := (system G H).toLinearMap)).mp
    refine le_antisymm ?_ bot_le
    rintro ⟨v,l⟩ hz
    change (v,l) = 0
    have h := (show system G H (v,l) = 0 from hz)
    have hv : H v = 0 := congrArg Prod.snd h
    have eq (u : V) : G v u + l (H u) = 0 :=
      DFunLike.congr_fun (congrArg Prod.fst h) u
    have hzero : v=0 := by
      by_contra hne
      have e := eq v
      rw [hv,map_zero,add_zero] at e
      exact (pos v hne).ne' e
    subst v
    have hl : l=0 := by
      ext y
      obtain ⟨u,rfl⟩ := onto y
      simpa using eq u
    simp [hl]
  have dims : Module.finrank ℝ (V × DF) = Module.finrank ℝ (DV × F) := by
    rw [Module.finrank_prod,Module.finrank_prod,dual_count V,dual_count F]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (system G H).toLinearMap) dims).mp inj
  let e := (LinearEquiv.ofBijective (system G H).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- Preferred right inverse in the given metric. Values away from the
surjective locus play no role in the splitting. -/
def lift (G : V →L[ℝ] DV) (H : V →L[ℝ] F) : F →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V DF).comp ((system G H).inverse.comp (ContinuousLinearMap.inr ℝ DV F))

theorem lift_spec (G : V →L[ℝ] DV) (H : V →L[ℝ] F)
    (pos : ∀ v : V, v≠0 → 0<G v v) (onto : Surjective H) (y : F) :
    H (lift G H y) = y ∧ ∀ w, H w = 0 → G (lift G H y) w = 0 := by
  let p := (system G H).inverse (0,y)
  have h : system G H p = (0,y) := (system_invertible G H pos onto).self_apply_inverse _
  refine ⟨congrArg Prod.snd h,?_⟩
  intro w hw
  have h₁ : G p.1 w + p.2 (H w) = 0 := DFunLike.congr_fun (congrArg Prod.fst h) w
  rw [hw,map_zero,add_zero] at h₁
  exact h₁

theorem orthogonal_solution_unique (G : V →L[ℝ] DV) (H : V →L[ℝ] F)
    (pos : ∀ v : V, v≠0 → 0<G v v) {u v : V} (same : H u = H v)
    (hu : ∀ w, H w=0 → G u w=0) (hv : ∀ w, H w=0 → G v w=0) : u=v := by
  have zero : H (u-v) = 0 := by rw [map_sub,same,sub_self]
  by_contra hn
  have h := pos (u-v) (sub_ne_zero.mpr hn)
  rw [map_sub G u v,ContinuousLinearMap.sub_apply,hu _ zero,hv _ zero,sub_zero] at h
  exact (lt_irrefl 0) h

/-- This right inverse is independent of material stress coordinates
and of the norm used to display the named values. -/
theorem lift_natural (G : V →L[ℝ] DV) (H : V →L[ℝ] F)
    (G' : V' →L[ℝ] (V' →L[ℝ] ℝ)) (H' : V' →L[ℝ] F') (e : V' ≃L[ℝ] V) (a : F' ≃L[ℝ] F)
    (hg : ∀ u v, G (e u) (e v) = G' u v) (hh : ∀ v, H (e v) = a (H' v))
    (pos : ∀ v : V, v≠0 → 0<G v v) (onto : Surjective H) (y : F') :
    e (lift G' H' y) = lift G H (a y) := by
  have pos' (v : V') (hv : v≠0) : 0<G' v v := by
    rw [← hg]
    exact pos _ (fun h => hv (e.injective (h.trans (map_zero e).symm)))
  have onto' : Surjective H' := by
    intro y
    obtain ⟨v,hv⟩ := onto (a y)
    refine ⟨e.symm v,a.injective ?_⟩
    rw [← hh,e.apply_symm_apply,hv]
  obtain ⟨ha,horth⟩ := lift_spec G' H' pos' onto' y
  obtain ⟨hb,horth'⟩ := lift_spec G H pos onto (a y)
  apply orthogonal_solution_unique G H pos
  · rw [hh,ha,hb]
  · intro w hw
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [hg]
    apply horth
    exact a.injective (by rw [← hh,hw,map_zero])
  · exact horth'

theorem lift_smoothAt (G : X → V →L[ℝ] DV) (H : X → V →L[ℝ] F) (x : X)
    (hg : ContDiffAt ℝ ∞ G x) (hh : ContDiffAt ℝ ∞ H x)
    (pos : ∀ v : V, v≠0 → 0<G x v v) (onto : Surjective (H x)) :
    ContDiffAt ℝ ∞ (fun y => lift (G y) (H y)) x := by
  letI : NormedAddCommGroup ((DV × F) →L[ℝ] (V × DF)) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := DV × F) (F := V × DF)
  letI : CompleteSpace (V × DF) := FiniteDimensional.complete ℝ _
  have hsys : ContDiffAt ℝ ∞ (fun y => system (G y) (H y)) x :=
    system_smoothAt G H x hg hh
  let invert : ((V × DF) →L[ℝ] (DV × F)) → ((DV × F) →L[ℝ] (V × DF)) :=
    ContinuousLinearMap.inverse
  have hinv : ContDiffAt ℝ ∞ invert (system (G x) (H x)) :=
    ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (𝕜 := ℝ) (E := V × DF) (F := DV × F)
      (n := ∞) (e := system (G x) (H x)) (system_invertible (G x) (H x) pos onto)
  have inv := ContDiffAt.fun_comp (g := invert) (f := fun y : X => system (G y) (H y)) x hinv hsys
  exact contDiffAt_const.clm_comp (inv.clm_comp contDiffAt_const)

/-- The named summand records the actual held readings. The kernel
summand embeds literally into the ambient stress space. -/
def split (G : V →L[ℝ] DV) (H : V →L[ℝ] F) (pos : ∀ v : V, v≠0 → 0<G v v) (onto : Surjective H) :
    (H.ker × F) ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z.1:V)+lift G H z.2
    invFun := fun v => (⟨v - lift G H (H v),by
      change H (v-lift G H (H v))=0
      rw [map_sub,(lift_spec G H pos onto _).1,sub_self]⟩,H v)
    left_inv := by
      rintro ⟨k,y⟩
      have h : H ((k:V)+lift G H y) = y := by
        rw [map_add,show H k=0 from k.property,zero_add,(lift_spec G H pos onto _).1]
      apply Prod.ext
      · apply Subtype.ext
        change (k:V)+lift G H y-lift G H (H ((k:V)+lift G H y))=k
        rw [h,add_sub_cancel_right]
      · exact h
    right_inv := fun v => sub_add_cancel _ _
    map_add' := by
      intro x y
      change (x.1:V) + y.1 + lift G H (x.2+y.2) = ((x.1:V)+lift G H x.2)+((y.1:V)+lift G H y.2)
      rw [map_add]; abel
    map_smul' := by
      intro c x
      change c • (x.1:V) + lift G H (c • x.2) = c • ((x.1:V)+lift G H x.2)
      rw [map_smul,smul_add] }

theorem split_kernel (G : V →L[ℝ] DV) (H : V →L[ℝ] F) (pos : ∀ v : V, v≠0 → 0<G v v) (onto : Surjective H)
    (k : H.ker) : split G H pos onto (k,0) = (k : V) := by
  change (k:V) + lift G H 0 = k
  rw [map_zero,add_zero]

theorem split_readings (G : V →L[ℝ] DV) (H : V →L[ℝ] F) (pos : ∀ v : V, v≠0 → 0<G v v) (onto : Surjective H)
    (t : H.ker × F) : H (split G H pos onto t) = t.2 := by
  change H ((t.1:V)+lift G H t.2) = _
  rw [map_add,show H t.1=0 from t.1.property,zero_add,(lift_spec G H pos onto _).1]

end HeldSplitting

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
  {n : ℕ} {pos : 0<n}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Y" => StressCoordinateModel n
local notation "S" => SymmetricSquare E
local notation "X" => HeldChartMark E (n/20)

private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup S)

private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ S)

private local instance originalFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ S)

variable (b : Module.Basis (Fin n) ℝ E) (c : M)
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

theorem smoothAt_of_basis_evaluation {V F Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : Z → V →L[ℝ] F) (z : Z)
    (he : ∀ v, ContDiffAt ℝ ∞ (fun u => f u v) z) : ContDiffAt ℝ ∞ f z := by
  let β := Module.finBasis ℝ V
  let J := Fin (Module.finrank ℝ V)
  let A : (J → F) →L[ℝ] (V →L[ℝ] F) :=
    ((β.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap
  have eq : (fun u => A (fun i => f u (β i))) = f := by
    funext u
    have same : (A (fun i => f u (β i))).toLinearMap = (f u).toLinearMap :=
      β.ext fun i => β.constrL_basis _ i
    ext v
    exact LinearMap.congr_fun same v
  rw [← eq]
  exact A.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i => he (β i))

/-- The chart metric is the given stress metric in the original
material frame, on both arguments. -/
def stressChartMetric (y : E) : Y →L[ℝ] Y →L[ℝ] ℝ :=
  let x := (extChartAt I c).symm y
  let T := ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x).comp
    (NativeStress.coordinateEquiv b).symm.toContinuousLinearMap
  (stressMetricCLM g x).bilinearComp T T

theorem stressChartMetric_original (x : M) (hx : x ∈ (extChartAt I c).source) (u v : Y) :
    stressChartMetric b c g (extChartAt I c x) u v =
      stressMetricForm g x (originalStressFrame b c x hx u) (originalStressFrame b c x hx v) := by
  simp only [originalStressFrame_apply]
  let val (p : M) := stressMetricCLM g p
    ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ p ((NativeStress.coordinateEquiv b).symm u))
    ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ p ((NativeStress.coordinateEquiv b).symm v))
  change val ((extChartAt I c).symm ((extChartAt I c) x)) = val x
  exact congrArg val ((extChartAt I c).left_inv hx)

private theorem smoothAt_metric_entries (u v : S) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun x => stressMetricCLM g x
      ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x u)
      ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x v)) c := by
  have h := (contMDiffAt_hom_bundle _).mp ((contMDiff_stressMetricCLM g).contMDiffAt (x := c))
  have he := (h.2.clm_apply (contMDiffAt_const (c := u))).clm_apply (contMDiffAt_const (c := v))
  apply he.congr_of_eventuallyEq
  filter_upwards [(trivializationAt S (stressBundleCore I M).Fiber c).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt S (stressBundleCore I M).Fiber c)] with x hx
  have scalar (r : ℝ) : (trivializationAt ℝ (fun _ : M => ℝ) c).linearMapAt ℝ x r = r := by
    rw [Trivialization.linearMapAt_apply, if_pos (show x ∈ (trivializationAt ℝ (fun _ : M => ℝ) c).baseSet from mem_univ x)]
    rfl
  simpa only [Trivialization.symmL_apply _ hx, scalar] using
    (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
      (ϕ := stressMetricCLM g x) (v := u) (w := v) hx hx (mem_univ x)).symm

theorem stressChartMetric_smoothAt :
    ContDiffAt ℝ ∞ (stressChartMetric b c g) (extChartAt I c c) := by
  apply smoothAt_of_basis_evaluation
  intro u
  apply smoothAt_of_basis_evaluation
  intro v
  let e := extChartAt I c
  have hc : c ∈ e.source := mem_extChartAt_source (I := I) c
  have ht : e c ∈ e.target := e.map_source hc
  have h := smoothAt_metric_entries c g ((NativeStress.coordinateEquiv b).symm u) ((NativeStress.coordinateEquiv b).symm v)
  have hs : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e c) :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds ht)
  let f (x : M) := stressMetricCLM g x
    ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x ((NativeStress.coordinateEquiv b).symm u))
    ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x ((NativeStress.coordinateEquiv b).symm v))
  have hbase : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ f (e.symm (e c)) := by
    rw [e.left_inv hc]; exact h
  exact (hbase.comp (e c) hs).contDiffAt

variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
  (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} (ε : ℝ)

local notation "axis" => fundedTorusAxis n
local notation "A" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily A ds base ε
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "Hchart" => nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε
local notation "Values" => Fin (D.beforePulse+1) → ℝ
local notation "DisplayedValues" => EuclideanSpace ℝ (Fin (D.beforePulse+1))

def originalHeldLift (mark : PaidMark n M lo hi) : Values →L[ℝ] Old mark.1 :=
  HeldSplitting.lift (stressMetricCLM g mark.1) (Hold mark)

def originalHeldSplit (mark : PaidMark n M lo hi) (h : Surjective (Hold mark)) :
    ((Hold mark).ker × Values) ≃L[ℝ] Old mark.1 :=
  HeldSplitting.split (stressMetricCLM g mark.1) (Hold mark) (stressMetricForm_pos g mark.1) h

def displayHeldLift (y : X) : DisplayedValues →L[ℝ] Y :=
  HeldSplitting.lift (stressChartMetric b c g y.1) (Hchart y)

/-- The local inverse is exactly the global prescribed-metric lift on
all material and angular overlaps. -/
theorem displayHeldLift_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (x : M) (hx : x∈(extChartAt I c).source)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (y : DisplayedValues)
    (onto : Surjective (Hold (x,(fun j => (v j : Real.Angle)),s))) :
    originalStressFrame b c x hx (displayHeldLift b c g D raw z m ρ θ d ds δ C code ε (extChartAt I c x,v,s.val) y) =
      originalHeldLift g D raw z m ρ θ d ds δ C code ε (x,(fun j => (v j : Real.Angle)),s) (fun j => y j) := by
  let e := originalStressFrame b c x hx
  let a := (WithLp.linearEquiv 2 ℝ Values).toContinuousLinearEquiv
  apply HeldSplitting.lift_natural _ _ _ _ e a
  · exact fun u w => (stressChartMetric_original b c g x hx u w).symm
  · intro w
    funext j
    exact (nativeIntegerHeldChart_original b c D raw z m ρ θ d ds δ C code ε hf hs x hx v s w j).symm
  · exact stressMetricForm_pos g x
  · exact onto

theorem displayHeldLift_smoothAt (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (onto : Surjective (Hold (c,(fun j => (v j : Real.Angle)),s))) :
    ContDiffAt ℝ ∞ (displayHeldLift b c g D raw z m ρ θ d ds δ C code ε) (extChartAt I c c,v,s.val) := by
  let x : X := (extChartAt I c c,v,s.val)
  let hc := mem_extChartAt_source (I := I) c
  let e := originalStressFrame b c c hc
  have hmodel : Surjective (Hchart x) := by
    intro y
    obtain ⟨Q,hQ⟩ := onto (fun i => y i)
    refine ⟨e.symm Q,?_⟩
    ext j
    rw [nativeIntegerHeldChart_original b c D raw z m ρ θ d ds δ C code ε hf hs c hc v s]
    simpa [e] using congrFun hQ j
  have hp (w : Y) (hw : w ≠ 0) : 0 < stressChartMetric b c g x.1 w w := by
    rw [stressChartMetric_original b c g c hc]
    exact stressMetricForm_pos g c _ (fun hz => hw (e.injective (hz.trans (map_zero e).symm)))
  have hdom : x ∈ (extChartAt I c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ) × ℝ)) :=
    ⟨(extChartAt I c).map_source hc,mem_univ _⟩
  exact HeldSplitting.lift_smoothAt _ _ x ((stressChartMetric_smoothAt b c g).comp x contDiffAt_fst)
    ((nativeIntegerHeldChart_smooth b c D raw z m ρ θ d ds δ C code ε hf hd hs).contDiffAt
      (((isOpen_extChartAt_target (I := I) c).prod isOpen_univ).mem_nhds hdom)) hp hmodel

/-- The full and frozen kernels are both split inside the one original
stress fiber at the same material point. The reference angle and pulse
are arbitrary paid marks at that point. -/
def stableOriginalHeld (x : M) (θ₁ θ₀ : Fin (n/20) → Real.Angle) (s₁ s₀ : Icc lo hi)
    (h₁ : Surjective (Hold (x,θ₁,s₁))) (h₀ : Surjective (Hold (x,θ₀,s₀))) :
    ((Hold (x,θ₁,s₁)).ker × Values) ≃L[ℝ] ((Hold (x,θ₀,s₀)).ker × Values) :=
  (originalHeldSplit g D raw z m ρ θ d ds δ C code ε (x,θ₁,s₁) h₁).trans
    (originalHeldSplit g D raw z m ρ θ d ds δ C code ε (x,θ₀,s₀) h₀).symm

theorem stableOriginalHeld_same_stress (x : M) (θ₁ θ₀ : Fin (n/20) → Real.Angle) (s₁ s₀ : Icc lo hi)
    (h₁ : Surjective (Hold (x,θ₁,s₁))) (h₀ : Surjective (Hold (x,θ₀,s₀)))
    (k : (Hold (x,θ₁,s₁)).ker × Values) :
    originalHeldSplit g D raw z m ρ θ d ds δ C code ε (x,θ₀,s₀) h₀
      (stableOriginalHeld g D raw z m ρ θ d ds δ C code ε x θ₁ θ₀ s₁ s₀ h₁ h₀ k) =
    originalHeldSplit g D raw z m ρ θ d ds δ C code ε (x,θ₁,s₁) h₁ k :=
  ContinuousLinearEquiv.apply_symm_apply _ _

section Coordinates

variable {V F Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Ambient extension of the stable map. Restrict the first input to
the moving kernel. Its first output then lies in the frozen kernel. -/
def stableExtension (R₁ R₀ : F →L[ℝ] V) (H₀ : V →L[ℝ] F) : (V × F) →L[ℝ] (V × F) :=
  let insertHeld :=  ContinuousLinearMap.fst ℝ V F + R₁.comp (ContinuousLinearMap.snd ℝ V F)
  let restrictHeld :=  (ContinuousLinearMap.id ℝ V - R₀.comp H₀).prod H₀
  restrictHeld.comp insertHeld

theorem stableExtension_apply (R₁ R₀ : F →L[ℝ] V) (H₀ : V →L[ℝ] F) (w : V) (a : F) :
    stableExtension R₁ R₀ H₀ (w,a) = (w+R₁ a-R₀ (H₀ (w+R₁ a)),H₀ (w+R₁ a)) := rfl

theorem stableExtension_smoothAt (R₁ R₀ : Z → F →L[ℝ] V) (H₀ : Z → V →L[ℝ] F) (z : Z)
    (hr₁ : ContDiffAt ℝ ∞ R₁ z) (hr₀ : ContDiffAt ℝ ∞ R₀ z) (hh : ContDiffAt ℝ ∞ H₀ z) :
    ContDiffAt ℝ ∞ (fun z => stableExtension (R₁ z) (R₀ z) (H₀ z)) z := by
  have hfrom := (contDiffAt_const (c := ContinuousLinearMap.fst ℝ V F)).add
    (hr₁.clm_comp (contDiffAt_const (c := ContinuousLinearMap.snd ℝ V F)))
  have hker := (contDiffAt_const (c := ContinuousLinearMap.id ℝ V)).sub (hr₀.clm_comp hh)
  have hto := (ContinuousLinearMap.prodₗᵢ (E := V) (F := V) (G := F) ℝ).contDiff.contDiffAt.comp z (hker.prodMk hh)
  exact hto.clm_comp hfrom

end Coordinates

/-- Both angle and pulse in the frozen row operator are held fixed
while the material point still varies in its genuine stress chart. -/
def stableHeldChartExtension (v₀ : Fin (n/20) → ℝ) (s₀ : ℝ) (y : X) :
    (Y × DisplayedValues) →L[ℝ] (Y × DisplayedValues) :=
  let frozen : X := (y.1,v₀,s₀)
  let R := displayHeldLift b c g D raw z m ρ θ d ds δ C code ε
  stableExtension (R y) (R frozen) (Hchart frozen)

theorem stableHeldChartExtension_smooth (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (v₁ v₀ : Fin (n/20) → ℝ) (s₁ s₀ : Icc lo hi)
    (h₁ : Surjective (Hold (c,(fun j => (v₁ j : Real.Angle)),s₁)))
    (h₀ : Surjective (Hold (c,(fun j => (v₀ j : Real.Angle)),s₀))) :
    ContDiffAt ℝ ∞ (stableHeldChartExtension b c g D raw z m ρ θ d ds δ C code ε v₀ s₀.val)
      (extChartAt I c c,v₁,s₁.val) := by
  let t₁ : X := (extChartAt I c c,v₁,s₁.val)
  let t₀ : X := (extChartAt I c c,v₀,s₀.val)
  let frozen (y : X) : X := (y.1,v₀,s₀.val)
  have hfr : ContDiff ℝ ∞ frozen := contDiff_fst.prodMk contDiff_const
  have hR₁ := displayHeldLift_smoothAt b c g D raw z m ρ θ d ds δ C code ε hf hd hs v₁ s₁ h₁
  have hR₀ := displayHeldLift_smoothAt b c g D raw z m ρ θ d ds δ C code ε hf hd hs v₀ s₀ h₀
  have ht₀ : t₀ ∈ (extChartAt I c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ) × ℝ)) :=
    ⟨(extChartAt I c).map_source (mem_extChartAt_source (I := I) c),mem_univ _⟩
  have hH₀ := (nativeIntegerHeldChart_smooth b c D raw z m ρ θ d ds δ C code ε hf hd hs).contDiffAt
    (((isOpen_extChartAt_target (I := I) c).prod isOpen_univ).mem_nhds ht₀)
  let R := displayHeldLift b c g D raw z m ρ θ d ds δ C code ε
  have fr : ContDiffAt ℝ ∞ frozen t₁ := hfr.contDiffAt
  have regR : ContDiffAt ℝ ∞ R (frozen t₁) := hR₀
  have regH : ContDiffAt ℝ ∞ Hchart (frozen t₁) := hH₀
  have fixedR : ContDiffAt ℝ ∞ (R ∘ frozen) t₁ := regR.comp t₁ fr
  have fixedH : ContDiffAt ℝ ∞ (Hchart ∘ frozen) t₁ := regH.comp t₁ fr
  exact stableExtension_smoothAt R (R ∘ frozen) (Hchart ∘ frozen) t₁ hR₁ fixedR fixedH

/-- Equality on both components with the stable map of the actual
bundles. A charted input consists of a kernel vector and one tuple of
named readings. -/
theorem stableHeldChartExtension_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (x : M) (hx : x∈(extChartAt I c).source)
    (v₁ v₀ : Fin (n/20) → ℝ) (s₁ s₀ : Icc lo hi)
    (h₁ : Surjective (Hold (x,(fun j => (v₁ j : Real.Angle)),s₁)))
    (h₀ : Surjective (Hold (x,(fun j => (v₀ j : Real.Angle)),s₀)))
    (u : Y) (a : DisplayedValues)
    (hu : Hold (x,(fun j => (v₁ j : Real.Angle)),s₁) (originalStressFrame b c x hx u) = 0) :
    let result := stableOriginalHeld g D raw z m ρ θ d ds δ C code ε x _ _ _ _ h₁ h₀
      (⟨originalStressFrame b c x hx u,hu⟩,fun j => a j)
    let display := stableHeldChartExtension b c g D raw z m ρ θ d ds δ C code ε v₀ s₀.val (extChartAt I c x,v₁,s₁.val) (u,a)
    originalStressFrame b c x hx display.1 = (result.1 : Old x) ∧ (fun j => display.2 j) = result.2 := by
  intro result display
  let e := originalStressFrame b c x hx
  let t₁ : X := (extChartAt I c x,v₁,s₁.val)
  let t₀ : X := (extChartAt I c x,v₀,s₀.val)
  let mark₁ : PaidMark n M lo hi := (x,(fun j => (v₁ j : Real.Angle)),s₁)
  let mark₀ : PaidMark n M lo hi := (x,(fun j => (v₀ j : Real.Angle)),s₀)
  let R := displayHeldLift b c g D raw z m ρ θ d ds δ C code ε
  let oldR := originalHeldLift (lo := lo) (hi := hi) g D raw z m ρ θ d ds δ C code ε
  let w := u + R t₁ a
  have hw : e w = e u + oldR mark₁ (fun j => a j) := by
    rw [show e w = e u + e (R t₁ a) from map_add e _ _]
    exact congrArg (e u + ·) (displayHeldLift_original b c g D raw z m ρ θ d ds δ C code ε hf hs x hx v₁ s₁ a h₁)
  have hread : (fun j => Hchart t₀ w j) = Hold mark₀ (e w) := funext fun j =>
    nativeIntegerHeldChart_original b c D raw z m ρ θ d ds δ C code ε hf hs x hx v₀ s₀ w j
  have hR := displayHeldLift_original b c g D raw z m ρ θ d ds δ C code ε hf hs x hx v₀ s₀ (Hchart t₀ w) h₀
  constructor
  · change e (w-R t₀ (Hchart t₀ w)) = e u+oldR mark₁ (fun j => a j) -
      oldR mark₀ (Hold mark₀ (e u+oldR mark₁ (fun j => a j)))
    rw [map_sub,hR,hread,hw]
  · change (fun j => Hchart t₀ w j) = Hold mark₀ (e u + oldR mark₁ (fun j => a j))
    rw [hread,hw]

/-- Stable identification for the actual integer candidate. Its Euclidean
summand consists of all the original named readings, including the
pulse label. Either paid mark can serve as reference. -/
def NativeStableHeldAt : Prop :=
  (∀ mark : PaidMark n M lo hi, Surjective (Hold mark)) ∧
    (∀ (center : M) (v₁ v₀ : Fin (n/20) → ℝ) (s₁ s₀ : Icc lo hi),
      ContDiffAt ℝ ∞ (stableHeldChartExtension b center g D raw z m ρ θ d ds δ C code ε v₀ s₀.val)
        (extChartAt I center center,v₁,s₁.val)) ∧
    ∀ (x : M) (θ₁ θ₀ : Fin (n/20) → Real.Angle) (s₁ s₀ : Icc lo hi),
      ∃ (full : ((Hold (x,θ₁,s₁)).ker × Values) ≃L[ℝ] Old x)
        (frozen : ((Hold (x,θ₀,s₀)).ker × Values) ≃L[ℝ] Old x)
        (e : ((Hold (x,θ₁,s₁)).ker × Values) ≃L[ℝ] ((Hold (x,θ₀,s₀)).ker × Values)),
        (∀ k : (Hold (x,θ₁,s₁)).ker, full (k,0) = (k : Old x)) ∧
        (∀ k : (Hold (x,θ₀,s₀)).ker, frozen (k,0) = (k : Old x)) ∧
        (∀ w, Hold (x,θ₁,s₁) (full w) = w.2) ∧ (∀ w, Hold (x,θ₀,s₀) (frozen w) = w.2) ∧
        (∀ w, frozen (e w) = full w)

theorem NativeExactHeldWindow.stable (sf : OldLine n → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a, NativeStableHeldAt b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε := by
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,works,paid⟩ := win
  refine ⟨a,ha,?_⟩
  intro ε hε
  have hs := (works ε (by rw [abs_of_pos hε.1]; exact hε.2)).1
  have sur (mark : PaidMark n M lo hi) :
      Surjective (originalIntegerHeld D raw z m ρ θ d ds δ C code ε mark) := ((paid ε hε).2.2.2 mark).1.1
  refine ⟨sur,fun center v₁ v₀ s₁ s₀ => stableHeldChartExtension_smooth b center g D raw z m ρ θ d ds δ C code ε
      hf hd hs v₁ v₀ s₁ s₀ (sur _) (sur _),?_⟩
  intro x θ₁ θ₀ s₁ s₀
  let full := originalHeldSplit g D raw z m ρ θ d ds δ C code ε (x,θ₁,s₁) (sur _)
  let frozen := originalHeldSplit g D raw z m ρ θ d ds δ C code ε (x,θ₀,s₀) (sur _)
  exact ⟨full,frozen,full.trans frozen.symm,HeldSplitting.split_kernel _ _ _ _,HeldSplitting.split_kernel _ _ _ _,
    HeldSplitting.split_readings _ _ _ _,HeldSplitting.split_readings _ _ _ _,fun w => frozen.apply_symm_apply _⟩

#print axioms HeldSplitting.lift_natural
#print axioms displayHeldLift_original
#print axioms stableHeldChartExtension_original
#print axioms NativeExactHeldWindow.stable

end CriticalEmbedding.Coefficients.FlagStarRows
