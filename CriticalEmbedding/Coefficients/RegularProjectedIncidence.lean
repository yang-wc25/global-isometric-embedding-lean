import CriticalEmbedding.Coefficients.OriginalProjectorAtlas
import CriticalEmbedding.Coefficients.NativeIncidenceNormal
import CriticalEmbedding.Coefficients.ClosedProjectiveIncidence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local equations of a projected simple incidence. The implicit mark is
recovered on an open parameter neighborhood, including points off the
discriminant. The residual equation is valued in the complement of the
mark derivative and has surjective derivative on the original parameters. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter Module Manifold
open scoped ContDiff Topology Classical

section ProjectedEquation

variable {P Z Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The residual equations take values in the kernel of a fixed left
inverse of the marked derivative. Their dimension and surjectivity are
part of the output. -/
structure RegularProjectionGerm (S : P×Z → Y) (a : P) (u : Z) where
  read : Y →L[ℝ] Z
  mark : P → Z
  residual : P → read.toLinearMap.ker
  mark_at : mark a=u
  residual_at : residual a=0
  mark_smooth : ContDiffAt ℝ ∞ mark a
  residual_smooth : ContDiffAt ℝ ∞ residual a
  residual_onto : Surjective (fderiv ℝ residual a)
  normal_read : Y →L[ℝ] read.toLinearMap.ker
  normal_read_onto : Surjective normal_read
  normal_read_mark : ∀ v,normal_read (fderiv ℝ (fun z => S (a,z)) u v)=0
  normal_derivative : fderiv ℝ residual a=normal_read.comp (fderiv ℝ (fun p => S (p,u)) a)
  uniform_if : (∀ᶠ q in 𝓝 (a,u),ContDiffAt ℝ ∞ S q) →
    ∃ O : Set P, IsOpen O ∧ a∈O ∧ ContDiffOn ℝ ∞ mark O ∧ ContDiffOn ℝ ∞ residual O ∧
      ∀ p∈O,Surjective (fderiv ℝ residual p)
  normal_dimension : Module.finrank ℝ read.toLinearMap.ker + Module.finrank ℝ Z=Module.finrank ℝ Y
  graph : ∀ᶠ q in 𝓝 (a,u), S q=0 ↔ q.2=mark q.1 ∧ residual q.1=0
  «section» : ∀ᶠ p in 𝓝 a,S (p,mark p)=0 ↔ residual p=0
  read_mark_derivative : ∀ v,read (fderiv ℝ (fun z => S (a,z)) u v)=v
  equation_on_graph : (fun p => (residual p : Y)) =ᶠ[𝓝 a] (fun p => S (p,mark p))
  section_smooth : ContDiffAt ℝ ∞ S (a,u)

/-- A smooth defining submersion in the actual parameter space, obtained
by eliminating the mark through the inverse function theorem. -/
theorem regularProjectionGerm (S : P×Z → Y) (a : P) (u : Z) (zero : S (a,u)=0)
    (sm : ContDiffAt ℝ ∞ S (a,u)) (onto : Surjective (fderiv ℝ (fun p => S (p,u)) a))
    (simple : Injective (fderiv ℝ (fun v => S (a,v)) u)) : Nonempty (RegularProjectionGerm S a u) := by
  letI : CompleteSpace (P×Z) := FiniteDimensional.complete ℝ _
  let A : P →L[ℝ] Y := fderiv ℝ (fun p => S (p,u)) a
  let B : Z →L[ℝ] Y := fderiv ℝ (fun v => S (a,v)) u
  let D : P×Z →L[ℝ] Y := fderiv ℝ S (a,u)
  have dS : HasFDerivAt S D (a,u) := (sm.differentiableAt (by simp)).hasFDerivAt
  have ha : A=D.comp (ContinuousLinearMap.inl ℝ P Z) :=
    (dS.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a u)).fderiv
  have hb : B=D.comp (ContinuousLinearMap.inr ℝ P Z) :=
    (dS.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) a u)).fderiv
  have sum (q : P×Z) : D q=A q.1+B q.2 := by
    rw [ha,hb]
    change D q=D (q.1,0)+D (0,q.2)
    have pair : q=(q.1,0)+(0,q.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    exact (congrArg (fun v : P×Z => D v) pair).trans (D.map_add _ _)
  obtain ⟨l,hl⟩ := B.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr simple)
  let T : Y →L[ℝ] Z := l.toContinuousLinearMap
  have left (v : Z) : T (B v)=v := DFunLike.congr_fun hl v
  let H (q : P×Z) : P×Z := (q.1,T (S q))
  let L : P×Z →L[ℝ] P×Z := (ContinuousLinearMap.fst ℝ P Z).prod (T.comp D)
  have dH : HasFDerivAt H L (a,u) := hasFDerivAt_fst.prodMk (T.hasFDerivAt.comp _ dS)
  have expr (q : P×Z) : L q=(q.1,T (A q.1)+q.2) := by
    change (q.1,T (D q))=_
    rw [sum,map_add,left]
  have bij : Bijective L := by
    constructor
    · rintro ⟨x,v⟩ ⟨y,w⟩ eq
      rw [expr,expr] at eq
      have first : x=y := congrArg Prod.fst eq
      subst y
      exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd eq))
    · rintro ⟨p,t⟩
      refine ⟨(p,t-T (A p)),?_⟩
      rw [expr]
      exact Prod.ext rfl (by dsimp; abel)
  let e : (P×Z) ≃L[ℝ] (P×Z) := (LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv
  have de : HasFDerivAt H (e : P×Z →L[ℝ] P×Z) (a,u) := dH
  have sH : ContDiffAt ℝ ∞ H (a,u) := contDiff_fst.contDiffAt.prodMk (T.contDiff.contDiffAt.comp _ sm)
  let chart : OpenPartialHomeomorph (P×Z) (P×Z) := sH.toOpenPartialHomeomorph H (f' := e) de (by simp)
  let line (p : P) : P×Z := (p,0)
  let inv (p : P) : P×Z := chart.symm (line p)
  let m (p : P) : Z := (inv p).2
  have center : H (a,u)=line a := by
    refine Prod.ext ?_ ?_
    · rfl
    change T (S (a,u))=0
    rw [zero,map_zero]
  have home : (a,u)∈chart.source := sH.mem_toOpenPartialHomeomorph_source (f' := e) de (by simp)
  have hit : line a∈chart.target := by
    rw [← center]
    exact chart.map_source home
  have good : ∀ᶠ p in 𝓝 a,line p∈chart.target :=
    (show Continuous line from continuous_id.prodMk continuous_const).continuousAt.tendsto
      (chart.open_target.mem_nhds hit)
  have m0 : inv a=(a,u) := by change chart.symm (line a)=_; rw [← center]; exact chart.left_inv home
  have invSm : ContDiffAt ℝ ∞ inv a := by
    have inverseSmooth : ContDiffAt ℝ ∞ chart.symm (H (a,u)) :=
      sH.to_localInverse (f' := e) de (by simp)
    rw [center] at inverseSmooth
    have lineSmooth : ContDiff ℝ ∞ line := contDiff_id.prodMk contDiff_const
    exact inverseSmooth.comp a lineSmooth.contDiffAt
  have mSm : ContDiffAt ℝ ∞ m a := contDiff_snd.contDiffAt.comp a invSm
  have point : m a=u := congrArg Prod.snd m0
  have identity : ∀ᶠ p in 𝓝 a,T (S (p,m p))=0 := by
    filter_upwards [good] with p hp
    have eq : H (inv p)=line p := chart.right_inv hp
    have fst : (inv p).1=p := congrArg Prod.fst eq
    have repr : (p,m p)=inv p := Prod.ext fst.symm rfl
    rw [repr]
    exact congrArg Prod.snd eq
  let residualLift : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - B.comp T
  have residualHits (y : Y) : residualLift y∈T.toLinearMap.ker := by
    change T (y-B (T y))=0
    rw [map_sub,left,sub_self]
  let R : Y →L[ℝ] T.toLinearMap.ker := residualLift.codRestrict T.toLinearMap.ker residualHits
  have RB (v : Z) : R (B v)=0 := by
    apply Subtype.ext
    change B v-B (T (B v))=0
    rw [left,sub_self]
  have Rfull : Surjective R := by
    intro y
    refine ⟨y.val,Subtype.ext ?_⟩
    change y.val-B (T y.val)=y.val
    rw [show T y.val=0 from y.property,map_zero,sub_zero]
  let G (p : P) : T.toLinearMap.ker := R (S (p,m p))
  have smoothGraph : ContDiffAt ℝ ∞ (fun p => (p,m p)) a := contDiff_id.contDiffAt.prodMk mSm
  have smAt : ContDiffAt ℝ ∞ S (a,m a) := point.symm ▸ sm
  have sg : ContDiffAt ℝ ∞ G a := R.contDiff.contDiffAt.comp _ (smAt.comp a smoothGraph)
  have controlled : ∀ᶠ p in 𝓝 a,S (p,m p)=0 ↔ G p=0 := by
    filter_upwards [identity] with p hp
    constructor
    · intro h
      exact (congrArg R h).trans (map_zero _)
    · intro h
      have hv := congrArg Subtype.val h
      change S (p,m p)-B (T (S (p,m p)))=0 at hv
      simpa only [hp,map_zero,sub_zero] using hv
  have graph : ∀ᶠ q in 𝓝 (a,u),S q=0 ↔ q.2=m q.1 ∧ G q.1=0 := by
    filter_upwards [chart.open_source.mem_nhds home,continuous_fst.continuousAt controlled] with q hq hG
    constructor
    · intro h
      have lineq : H q=line q.1 := Prod.ext rfl ((congrArg T h).trans (map_zero _))
      have same : inv q.1=q := by change chart.symm (line q.1)=q; rw [← lineq]; exact chart.left_inv hq
      have eq : q.2=m q.1 := (congrArg Prod.snd same).symm
      exact ⟨eq,hG.mp ((congrArg (fun v => S (q.1,v)) eq.symm).trans h)⟩
    · rintro ⟨eq,h⟩
      exact (congrArg (fun v => S (q.1,v)) eq).trans (hG.mpr h)
  have dS' : HasFDerivAt S D (a,m a) := point.symm ▸ dS
  let J : P →L[ℝ] P×Z := (ContinuousLinearMap.id ℝ P).prod (fderiv ℝ m a)
  have dGraph : HasFDerivAt (fun p => (p,m p)) J a := (hasFDerivAt_id a).prodMk
    (mSm.differentiableAt (by simp)).hasFDerivAt
  have dG : HasFDerivAt G (R.comp (D.comp J)) a :=
    R.hasFDerivAt.comp a (dS'.comp a dGraph)
  have formula (p : P) : fderiv ℝ G a p=R (A p) := by
    rw [dG.fderiv]
    change R (D (p,fderiv ℝ m a p))=R (A p)
    rw [sum,map_add,RB,add_zero]
  have epi : Surjective (fderiv ℝ G a) := by
    intro y
    obtain ⟨v,hv⟩ := (Rfull.comp onto) y
    exact ⟨v,(formula v).trans hv⟩
  have uniform (nearS : ∀ᶠ q in 𝓝 (a,u),ContDiffAt ℝ ∞ S q) :
      ∃ O : Set P,IsOpen O ∧ a∈O ∧ ContDiffOn ℝ ∞ m O ∧ ContDiffOn ℝ ∞ G O ∧
        ∀ p∈O,Surjective (fderiv ℝ G p) := by
    have invert : ∀ᶠ q in 𝓝 (a,u), fderiv ℝ H q ∈
        range ((↑) : ((P×Z) ≃L[ℝ] (P×Z)) → (P×Z →L[ℝ] P×Z)) :=
      (sH.continuousAt_fderiv (by simp)).tendsto (de.fderiv.symm ▸ e.nhds)
    have hits : Tendsto inv (𝓝 a) (𝓝 (a,u)) := m0 ▸ invSm.continuousAt.tendsto
    have graphs : Tendsto (fun p => (p,m p)) (𝓝 a) (𝓝 (a,u)) := by
      simpa only [point] using smoothGraph.continuousAt.tendsto
    have epis : ∀ᶠ p in 𝓝 a, Surjective (fderiv ℝ G p) :=
      (sg.continuousAt_fderiv (by simp)).tendsto
        (Stress.isOpen_surjective_finite_target.mem_nhds epi)
    have near : ∀ᶠ p in 𝓝 a,ContDiffAt ℝ ∞ m p ∧ ContDiffAt ℝ ∞ G p ∧ Surjective (fderiv ℝ G p) := by
      filter_upwards [hits nearS,hits invert,good,graphs nearS,epis] with p hSi hi hp hSg hfull
      obtain ⟨eqv,heq⟩ := hi
      have hH : ContDiffAt ℝ ∞ H (inv p) := contDiff_fst.contDiffAt.prodMk (T.contDiff.contDiffAt.comp _ hSi)
      have dHp : HasFDerivAt H (eqv : P×Z →L[ℝ] P×Z) (inv p) :=
        heq.symm ▸ (hH.differentiableAt (by simp)).hasFDerivAt
      have smoothInverse : ContDiffAt ℝ ∞ chart.symm (line p) := chart.contDiffAt_symm (f₀' := eqv) hp dHp hH
      have mp : ContDiffAt ℝ ∞ m p :=
        contDiff_snd.contDiffAt.comp p (smoothInverse.comp p (contDiff_id.prodMk contDiff_const).contDiffAt)
      have atGraph : ContDiffAt ℝ ∞ S (p,m p) := hSg
      have graphSmooth : ContDiffAt ℝ ∞ (fun t => (t,m t)) p := contDiff_id.contDiffAt.prodMk mp
      have along : ContDiffAt ℝ ∞ (fun t => S (t,m t)) p :=
        ContDiffAt.comp (f := fun t => (t,m t)) (g := S) p atGraph graphSmooth
      exact ⟨mp,R.contDiff.contDiffAt.comp p along,hfull⟩
    obtain ⟨O,inside,op,center⟩ := mem_nhds_iff.mp near
    exact ⟨O,op,center,fun p hp => (inside hp).1.contDiffWithinAt,
      fun p hp => (inside hp).2.1.contDiffWithinAt,fun p hp => (inside hp).2.2⟩
  have dim := T.toLinearMap.finrank_range_add_finrank_ker
  have ran : T.toLinearMap.range=⊤ := LinearMap.range_eq_top.mpr fun v => ⟨B v,left v⟩
  rw [ran,finrank_top] at dim
  refine ⟨⟨T,m,G,point,by change R (S (a,m a))=0; rw [point,zero,map_zero],
    mSm,sg,epi,R,Rfull,RB,ContinuousLinearMap.ext formula,uniform,by omega,graph,controlled,left,?_,sm⟩⟩
  filter_upwards [identity] with p fixed
  change S (p,m p)-B (T (S (p,m p)))=S (p,m p)
  rw [fixed,map_zero,sub_zero]

end ProjectedEquation

namespace Equatorial

open Incidence Stress Incidence.OldRows

variable {n h : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (basis : Module.Basis (Fin h) ℝ V) (j : Fin h)

def normalizedMarkLift (k : ProjectorModel n h) : (Fin (n/20) → ℝ) × V := (k.1,chartLeft basis j k.2)

theorem normalizedMarkLift_smooth : ContDiff ℝ ∞ (normalizedMarkLift (n := n) basis j) :=
  contDiff_fst.prodMk ((chartLeft_smooth basis j).comp contDiff_snd)

private def affineSlots (l : V) : Fin (h-1) → ℝ :=
  (projectorSlots j).symm (fun i => basis.equivFun l i.val)

private theorem affineSlots_smooth : ContDiff ℝ ∞ (affineSlots basis j) := by
  apply (projectorSlots j).symm.contDiff.comp
  exact contDiff_pi.mpr fun i => (contDiff_apply ℝ _ i.val).comp basis.equivFun.toContinuousLinearEquiv.contDiff

private theorem affineSlots_chart (u : Fin (h-1) → ℝ) : affineSlots basis j (chartLeft basis j u)=u := by
  apply (projectorSlots j).injective
  change (projectorSlots j) ((projectorSlots j).symm _)=_
  rw [(projectorSlots j).apply_symm_apply]
  funext i
  change basis.equivFun (basis.equivFun.symm (normalizedPencilCoefficients j (projectorSlots j u))) i.val=_
  rw [basis.equivFun.apply_symm_apply]
  exact dif_neg i.property

/-- At each normalized representative the true affine tangent misses the
radial direction. This gives an injective marked derivative directly in
the coordinates used by the projector atlas. -/
theorem normalizedMarkLift_of_ker_le_radial {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ProjectorModel n h) (B : ((Fin (n/20) → ℝ)×V) →L[ℝ] Y)
    (onlyRadial : B.toLinearMap.ker≤Submodule.span ℝ {(0,chartLeft basis j k.2)}) :
    Injective (B.comp (fderiv ℝ (normalizedMarkLift basis j) k)) := by
  let f : ProjectorModel n h → ((Fin (n/20) → ℝ)×V) := normalizedMarkLift (n := n) basis j
  let read (z : (Fin (n/20) → ℝ)×V) : ProjectorModel n h := (z.1,affineSlots basis j z.2)
  let pivot : ((Fin (n/20) → ℝ)×V) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) j).comp
    (basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _))
  have sm := (normalizedMarkLift_smooth (n := n) basis j).differentiable (by simp) k
  have readSm : ContDiff ℝ ∞ read := contDiff_fst.prodMk ((affineSlots_smooth basis j).comp contDiff_snd)
  have exactRead : read ∘ f=id := funext fun v => Prod.ext rfl (affineSlots_chart basis j v.2)
  have exactPivot : pivot ∘ f=fun _ => (1:ℝ) := funext fun v => projectiveLeftChart_coeff basis j _
  have dRead : HasFDerivAt (read ∘ f) ((fderiv ℝ read (f k)).comp (fderiv ℝ f k)) k :=
    (readSm.differentiable (by simp) (f k)).hasFDerivAt.comp k sm.hasFDerivAt
  have dId : HasFDerivAt (read ∘ f) (ContinuousLinearMap.id ℝ (ProjectorModel n h)) k := by
    rw [exactRead]
    exact hasFDerivAt_id k
  have left := dRead.unique dId
  have dPivot : HasFDerivAt (pivot ∘ f) (pivot.comp (fderiv ℝ f k)) k :=
    pivot.hasFDerivAt.comp k sm.hasFDerivAt
  have dConst : HasFDerivAt (pivot ∘ f) (0 : ProjectorModel n h →L[ℝ] ℝ) k := by
    rw [exactPivot]
    exact hasFDerivAt_const (1:ℝ) k
  have kill := dPivot.unique dConst
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro du zero
  have mem := onlyRadial (show fderiv ℝ f k du∈B.toLinearMap.ker from zero)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
  have hrv := DFunLike.congr_fun kill du
  change pivot (fderiv ℝ f k du)=0 at hrv
  rw [← hr,map_smul] at hrv
  have height : pivot (0,chartLeft basis j k.2)=1 := projectiveLeftChart_coeff basis j _
  rw [height,smul_eq_mul,mul_one] at hrv
  have hv : fderiv ℝ f k du=0 := by rw [← hr,hrv,zero_smul]
  have back := DFunLike.congr_fun left du
  change fderiv ℝ read (f k) (fderiv ℝ f k du)=du at back
  exact back.symm.trans (by rw [hv,map_zero])

theorem normalizedMarkLift_radial {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ProjectorModel n h) (B : ((Fin (n/20) → ℝ)×V) →L[ℝ] Y)
    (onlyRadial : B.toLinearMap.ker=Submodule.span ℝ {(0,chartLeft basis j k.2)}) :
    Injective (B.comp (fderiv ℝ (normalizedMarkLift basis j) k)) :=
  normalizedMarkLift_of_ker_le_radial basis j k B onlyRadial.le

end Equatorial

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

private local instance regularProjectedIncidenceCompactAngle : CompactSpace Real.Angle := by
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
local notation "Root" => fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Model" => Equatorial.ProjectorModel n (n-1)

/-- In each normalized chart through a remaining original root, the
physical root condition defines the graph of a smooth mark over a
regular zero set in the same coefficient parameters. The residual
codimension is precisely n+1−p. -/
theorem NativeOptionalFramesOn.regular_projected_root_with_frame (hn : 100≤n) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (j : Fin (n-1)) (a : Par) (k : Model)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (regular : regularProjectiveRoots (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a)
    (root : Root a (Equatorial.normalizedMarkLift basis j k)) :
    ∃ (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
      (G : RegularProjectionGerm (fun p : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed D raw z sf ds b lo hi x pulse
        p.1 fr (Equatorial.normalizedMarkLift basis j p.2)) a k),
      (∃ U : Set Host,IsOpen U ∧ (extChartAt Iₘ x x,k.1,pulse.val)∈U ∧
        (∀ t,ContDiffOn ℝ ∞ (fr t) U) ∧ ∀ y∈U,LinearIndependent ℝ (fun t => fr t y) ∧
          Submodule.span ℝ (range fun t => fr t y)=(nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (code := code) b x D raw z m ρ θ d ds δ C ε y).toLinearMap.ker) ∧
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧
      (∀ᶠ p in 𝓝 (a,k),Root p.1 (Equatorial.normalizedMarkLift basis j p.2) ↔
        p.2=G.mark p.1 ∧ G.residual p.1=0) ∧
      (∀ᶠ p in 𝓝 a,Root p (Equatorial.normalizedMarkLift basis j (G.mark p)) ↔ G.residual p=0) ∧
      ∃ O : Set Par, IsOpen O ∧ a∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
        ∀ p∈O,Surjective (fderiv ℝ G.residual p) := by
  let lift : Model → Ang×Nrm x := Equatorial.normalizedMarkLift (n := n) basis j
  let u : Ang×Nrm x := lift k
  have live : u.2≠0 := Equatorial.chartLeft_ne basis j k.2
  have simple := (regular u live root).2
  obtain ⟨U,ho,hy,_,fr,hs,ker,hr,_,span,_,_,_⟩ :=
    frames x x (mem_extChartAt_source (I := Iₘ) x) u.1 pulse
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  have detect (w : Frm) (hw : ∀ i,frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i
      (extChartAt Iₘ x x,u.1,pulse.val) w=0) : w=0 :=
    detect_of_span (fun i => (frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i
      (extChartAt Iₘ x x,u.1,pulse.val)).toLinearMap) Finset.univ (span _ count) w (fun i => hw i.val)
  let H (p : Par×(Ang×Nrm x)) : Frm := markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed D raw z sf ds b lo hi x pulse p.1 fr p.2
  let foot (p : Par×(Ang×Nrm x)) : Host := (extChartAt Iₘ x x,p.2.1,pulse.val)
  have footSm : ContDiff ℝ ∞ foot :=
    contDiff_const.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  let rows (i : OldLine n) (p : Par×(Ang×Nrm x)) : Frm →L[ℝ] ℝ :=
    frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i (foot p)
  have hsH : ContDiffOn ℝ ∞ H (foot ⁻¹' U) :=
    fixedMarkProfile_smooth (n := n) (M := M) (f := f) seed x (p := fun p : Par×(Ang×Nrm x) => p.1)
      (l := fun p => p.2.2) (r := fun i p => integerEnergyValue z.oldRows (fun j => (p.2.1 j : Real.Angle)) i)
      (row := rows) contDiff_fst.contDiffOn (contDiff_snd.comp contDiff_snd).contDiffOn
      (fun i => ((integerEnergyValue_lift_smooth z.oldRows i).comp (contDiff_fst.comp contDiff_snd)).contDiffOn)
      (fun i => (hr i).comp footSm.contDiffOn (fun _ h => h))
  have hH : ContDiffAt ℝ ∞ H (a,u) := hsH.contDiffAt ((ho.preimage footSm.continuous).mem_nhds hy)
  let insertMark (p : Par×Model) : Par×(Ang×Nrm x) := (p.1,lift p.2)
  let S (p : Par×Model) : Frm := H (insertMark p)
  have liftSm : ContDiff ℝ ∞ lift := Equatorial.normalizedMarkLift_smooth basis j
  have smoothInsert : ContDiff ℝ ∞ insertMark := contDiff_fst.prodMk (liftSm.comp contDiff_snd)
  have hS : ContDiffAt ℝ ∞ S (a,k) := ContDiffAt.comp (f := insertMark) (g := H) (a,k) hH smoothInsert.contDiffAt
  have para : Surjective (fderiv ℝ (fun q => S (q,k)) a) :=
    originalParameterDerivative_onto (n := n) (M := M) (pos := pos) (Nmin := Nmin) seed x D raw z sf ds b lo hi pulse a fr u live rank detect
  let B : Ang×Nrm x →L[ℝ] Frm := fderiv ℝ (fun v => H (a,v)) u
  have dH : DifferentiableAt ℝ (fun v : Ang×Nrm x => H (a,v)) u := (hH.differentiableAt (by simp)).comp u
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) a u).differentiableAt
  have dMark : fderiv ℝ (fun v => S (a,v)) k=B.comp (fderiv ℝ lift k) :=
    (HasFDerivAt.comp (f := lift) (g := fun v => H (a,v)) k dH.hasFDerivAt ((liftSm.differentiable (by simp) k).hasFDerivAt)).fderiv
  have hB : B.toLinearMap.ker=Submodule.span ℝ {(0,u.2)} :=
    originalMarkDerivative_ker (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
      a u root simple U ho fr hs hy ker hr
  have inject : Injective (fderiv ℝ (fun v => S (a,v)) k) := by
    rw [dMark]
    exact Equatorial.normalizedMarkLift_radial basis j k B hB
  have zero : S (a,k)=0 := fixedSlowRoot.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
    a u.1 u.2 fr (ker _ hy).2 root
  obtain ⟨G⟩ := regularProjectionGerm S a k zero hS para inject
  have nearFrame : ∀ᶠ p : Par×Model in 𝓝 (a,k),foot (insertMark p)∈U :=
    (footSm.continuous.comp smoothInsert.continuous).continuousAt.tendsto (ho.mem_nhds hy)
  have localEq : ∀ᶠ p : Par×Model in 𝓝 (a,k),Root p.1 (lift p.2) ↔ S p=0 := by
    filter_upwards [nearFrame] with p hp
    exact fixedSlowRoot_iff_markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
      (ker _ hp).2
  have onGraph : Tendsto (fun p => (p,G.mark p)) (𝓝 a) (𝓝 (a,k)) := by
    have h : ContinuousAt (fun p : Par => (p,G.mark p)) a := continuousAt_id.prodMk G.mark_smooth.continuousAt
    simpa only [G.mark_at] using h.tendsto
  refine ⟨fr,G,⟨U,ho,hy,hs,ker⟩,?_,?_,?_,?_⟩
  · have dim := G.normal_dimension
    rw [Equatorial.projector_model_dimension,Module.finrank_fin_fun] at dim
    omega
  · filter_upwards [G.graph,localEq] with p hp hr
    exact hr.trans hp
  · filter_upwards [G.«section»,onGraph localEq] with p hp hr
    exact hr.trans hp
  · apply G.uniform_if
    filter_upwards [nearFrame] with q hq
    exact (hsH.contDiffAt ((ho.preimage footSm.continuous).mem_nhds hq)).comp q smoothInsert.contDiffAt

theorem NativeOptionalFramesOn.regular_projected_root_open (hn : 100≤n) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (j : Fin (n-1)) (a : Par) (k : Model)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (regular : regularProjectiveRoots (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a)
    (root : Root a (Equatorial.normalizedMarkLift basis j k)) :
    ∃ (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
      (G : RegularProjectionGerm (fun p : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed D raw z sf ds b lo hi x pulse
        p.1 fr (Equatorial.normalizedMarkLift basis j p.2)) a k),
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧
      (∀ᶠ p in 𝓝 (a,k),Root p.1 (Equatorial.normalizedMarkLift basis j p.2) ↔
        p.2=G.mark p.1 ∧ G.residual p.1=0) ∧
      (∀ᶠ p in 𝓝 a,Root p (Equatorial.normalizedMarkLift basis j (G.mark p)) ↔ G.residual p=0) ∧
      ∃ O : Set Par, IsOpen O ∧ a∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
        ∀ p∈O,Surjective (fderiv ℝ G.residual p) := by
  obtain ⟨fr,G,_,data⟩ := NativeOptionalFramesOn.regular_projected_root_with_frame (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (code := code) seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse hn κ frames basis j a k rank regular root
  exact ⟨fr,G,data⟩

theorem NativeOptionalFramesOn.regular_projected_root (hn : 100≤n) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (j : Fin (n-1)) (a : Par) (k : Model)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (regular : regularProjectiveRoots (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a)
    (root : Root a (Equatorial.normalizedMarkLift basis j k)) :
    ∃ (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
      (G : RegularProjectionGerm (fun p : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed D raw z sf ds b lo hi x pulse
        p.1 fr (Equatorial.normalizedMarkLift basis j p.2)) a k),
      Module.finrank ℝ G.read.toLinearMap.ker=n+1-n/20 ∧
      (∀ᶠ p in 𝓝 (a,k),Root p.1 (Equatorial.normalizedMarkLift basis j p.2) ↔
        p.2=G.mark p.1 ∧ G.residual p.1=0) ∧
      (∀ᶠ p in 𝓝 a,Root p (Equatorial.normalizedMarkLift basis j (G.mark p)) ↔ G.residual p=0) := by
  obtain ⟨fr,G,norm,eq,sec,_⟩ := NativeOptionalFramesOn.regular_projected_root_open (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (code := code) seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse hn κ frames basis j a k rank regular root
  exact ⟨fr,G,norm,eq,sec⟩

#print axioms NativeOptionalFramesOn.regular_projected_root_open
#print axioms regularProjectionGerm
#print axioms Equatorial.normalizedMarkLift_radial
#print axioms NativeOptionalFramesOn.regular_projected_root

end CriticalEmbedding.Coefficients.FlagStarRows

