import CriticalEmbedding.SignedPencils.P03.MovingMaterialSchurEquations
import CriticalEmbedding.SignedPencils.P03.RawSchurGraphElection
import CriticalEmbedding.SignedPencils.P03.RawCubicDirectionFibers

/-! # A common atlas for the moving-material Schur failure

At each mark the held rows are modeled by the same linear coordinate
space. An injective ordered frame gives its actual material kernel as
the kernel of a quotient map. The mark and its frame are retained
together when the local Schur equations are projected.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule MeasureTheory SignedPencilScratch
open scoped ContDiff

universe s x z k t

variable {S : Type s} {X : Type x} {Z : Type z} {K : Type k} {Y : Type t}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (M : S → MaterialCubicOperator Z X) (τ : S → Y →L[ℝ] X)

private local instance movingSchurFrameAtlasWAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
private local instance movingSchurFrameAtlasBilinAddCommGroup : AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))
private local instance movingSchurFrameAtlasBilinFinite : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

abbrev MovingSchurTupleSpace (S K Z X : Type*) [AddCommGroup K] [Module ℝ K]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup X] [Module ℝ X] (G : ℕ) :=
  S × (CubicKernelCoordinates (K →ₗ[ℝ] Z) × (Fin G → CubicKernelCoordinates X))

private def markTuple {G : ℕ} (s : S) (T : K →ₗ[ℝ] Z) (v : Fin G → X) :
    MovingSchurTupleSpace S K Z X G :=
  (s,cubicKernelCoordinatesEquiv _ T,fun i => cubicKernelCoordinatesEquiv X (v i))

/-- Eligibility and failure at the true material mark. The rank and
symmetry conditions are asked only at marks represented by this set. -/
def movingSchurFailureTuple {G : ℕ} (r J : ℕ) (s : S) (T : K →ₗ[ℝ] Z) (v : Fin G → X) : Prop :=
  Function.Injective (materialCubicForm (M s)) ∧ Function.Injective (τ s) ∧
  (∀ q : materialCubicHeld (M s), ∀ x y : X,
    (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x) ∧
  (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (schurDoubleStressKernel (materialCubicHeld (M s)) x y) ≤ J) ∧
  orderedSchurFailureTuple (materialCubicHeld (M s)) (τ s).range r ((materialCubicRow (M s)).comp T) v

private def testDomainEquiv (s₀ : S) (ht : Function.Injective (τ s₀)) : Y ≃L[ℝ] (τ s₀).range :=
  (LinearEquiv.ofInjective (τ s₀).toLinearMap ht).toContinuousLinearEquiv

private def chartTest (s₀ : S) (ht : Function.Injective (τ s₀)) (s : S) : (τ s₀).range →L[ℝ] X :=
  (τ s).comp (testDomainEquiv τ s₀ ht).symm.toContinuousLinearMap

private theorem chartTest_self (s₀ : S) (ht : Function.Injective (τ s₀)) :
    chartTest τ s₀ ht s₀ = (τ s₀).range.subtypeL := by
  ext1 x
  let e := testDomainEquiv τ s₀ ht
  obtain ⟨p,rfl⟩ := e.surjective x
  change τ s₀ (e.symm (e p)) = (e p : X)
  rw [e.symm_apply_apply] <;> rfl

private theorem chartTest_range (s₀ : S) (ht : Function.Injective (τ s₀)) (s : S) :
    (chartTest τ s₀ ht s).range = (τ s).range := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(testDomainEquiv τ s₀ ht).symm y,rfl⟩
  · rintro ⟨y,rfl⟩
    refine ⟨testDomainEquiv τ s₀ ht y,?_⟩
    change τ s ((testDomainEquiv τ s₀ ht).symm (testDomainEquiv τ s₀ ht y)) = τ s y
    exact congrArg (τ s) ((testDomainEquiv τ s₀ ht).symm_apply_apply y)

section Charts
set_option maxHeartbeats 1200000

variable {G r J : ℕ} (O : Set S) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O) (hτ : ContDiffOn ℝ ∞ τ O)
  (hZ : finrank ℝ Z = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)

include hO hM hτ hZ hn in
theorem movingSchurFailure_local (s₀ : S) (hs₀ : s₀ ∈ O) (T₀ : K →ₗ[ℝ] Z) (u : Fin G → X)
    (h₀ : movingSchurFailureTuple M τ r J s₀ T₀ u) :
    ∃ (A : Set (MovingSchurTupleSpace S K Z X G)) (I : Type) (_ : Countable I) (m : I → ℕ)
      (U : ∀ i, Set (RealChartSpace (m i))) (g : ∀ i, RealChartSpace (m i) → MovingSchurTupleSpace S K Z X G),
      IsOpen A ∧ markTuple s₀ T₀ u ∈ A ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (g i) (U i) ∧
        m i+G*(finrank ℝ Y-(J+G*r+1)) ≤ finrank ℝ S+finrank ℝ (K →ₗ[ℝ] Z)+G*finrank ℝ X) ∧
      ∀ (s : S) (T : K →ₗ[ℝ] Z) (v : Fin G → X), markTuple s T v ∈ A →
        movingSchurFailureTuple M τ r J s T v → markTuple s T v ∈ ⋃ i, g i '' U i := by
  obtain ⟨hM₀,hτ₀,hsym,hdouble,hbad₀⟩ := h₀
  let W := materialCubicHeld (M s₀)
  let P := (τ s₀).range
  let w := materialCubicRowEquiv (M s₀) hM₀
  let f := (materialCubicRow (M s₀)).comp T₀
  let C := f.range.mkQ
  let e : K ≃ₗ[ℝ] C.ker := (LinearEquiv.ofInjective f hbad₀.1).trans
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ f.range).symm)
  let row : (K →ₗ[ℝ] Z) ≃ₗ[ℝ] (C.ker →ₗ[ℝ] W) := e.arrowCongr w
  have hrow (T : K →ₗ[ℝ] Z) : row T = w.toLinearMap.comp (T.comp e.symm.toLinearMap) := rfl
  have hc : f.comp e.symm.toLinearMap = C.ker.subtype := by
    ext1 a
    obtain ⟨x,rfl⟩ := e.surjective a
    change f (e.symm (e x)) = (e x : W)
    rw [e.symm_apply_apply] <;> rfl
  have hc' : row T₀ = C.ker.subtype := hc
  have htc := orderedSchurFailureTuple_reindex W P f u e hbad₀
  rw [hc] at htc
  obtain ⟨_,L,R,hli,hri,hur,_⟩ := htc
  have hW : finrank ℝ W = 2*finrank ℝ X-1 := w.finrank_eq.symm.trans hZ
  have ht : ContDiffOn ℝ ∞ (chartTest τ s₀ hτ₀) O := hτ.clm_comp contDiffOn_const
  obtain ⟨B,I,hI,m,U,γ,hB,hcB,hγ,hcover⟩ :=
    movingMaterialSchur_projected_charts M s₀ hM₀ P (chartTest τ s₀ hτ₀) C u L R O hO hs₀ hM ht
      (chartTest_self τ s₀ hτ₀) hsym hli hri hW hn hur J hdouble
  let a := ((cubicKernelCoordinatesEquiv (K →ₗ[ℝ] Z)).symm.trans
    (row.trans (cubicKernelCoordinatesEquiv (C.ker →ₗ[ℝ] W)))).toContinuousLinearEquiv
  let E := (ContinuousLinearEquiv.refl ℝ S).prodCongr (a.prodCongr
    (ContinuousLinearEquiv.refl ℝ (Fin G → CubicKernelCoordinates X)))
  have ha (s : S) (T : K →ₗ[ℝ] Z) (v : Fin G → X) :
      E (markTuple s T v) = (s,cubicKernelCoordinatesEquiv _ (row T),fun i => cubicKernelCoordinatesEquiv X (v i)) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change cubicKernelCoordinatesEquiv _ (row ((cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ T))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hframe (s : S) (T : K →ₗ[ℝ] Z) : materialFrameAtMark M s₀ hM₀ C s (row T) =
      ((materialCubicRow (M s)).comp T).comp e.symm.toLinearMap := by
    ext1 x
    change materialCubicRow (M s) (w.symm (w (T (e.symm x)))) = _
    rw [w.symm_apply_apply] <;> rfl
  refine ⟨E ⁻¹' B,I,hI,m,U,fun i => E.symm ∘ γ i,hB.preimage E.continuous,?_,?_,?_⟩
  · change E (markTuple s₀ T₀ u) ∈ B
    rw [ha,hc']
    exact hcB
  · intro i
    have hd := (hγ i).2.2
    rw [← (testDomainEquiv τ s₀ hτ₀).finrank_eq,← row.finrank_eq] at hd
    exact ⟨(hγ i).1,E.symm.contDiff.comp_contDiffOn (hγ i).2.1,hd⟩
  · intro s T v hB' hb
    obtain ⟨_,_,hsy,_,hb'⟩ := hb
    have hnew := orderedSchurFailureTuple_reindex _ _ _ v e hb'
    rw [← hframe,← chartTest_range τ s₀ hτ₀ s] at hnew
    obtain ⟨_,L',R',_,_,_,hf⟩ := hnew
    have hll (i : Fin G) : finrank ℝ (framedSchurForm _ (materialFrameAtMark M s₀ hM₀ C s (row T)) (v i)).ker =
        finrank ℝ (leftAt W C (u i)) :=
      (Module.finrank_eq_card_basis (L' i)).trans (Module.finrank_eq_card_basis (L i)).symm
    have hrr (i : Fin G) : finrank ℝ (framedSchurForm _ (materialFrameAtMark M s₀ hM₀ C s (row T)) (v i)).flip.ker =
        finrank ℝ (rightAt W C (u i)) :=
      (Module.finrank_eq_card_basis (R' i)).trans (Module.finrank_eq_card_basis (R i)).symm
    have hbase : E (markTuple s T v) ∈ B := hB'
    rw [ha s T v] at hbase
    have hcov1 := hcover s (row T) v
    have hcov2 := hcov1 hbase
    have hcov3 := hcov2 hsy
    have hcov4 := hcov3 hll
    have hcov5 := hcov4 hrr
    have hcov6 := hcov5 hf
    obtain ⟨i,hi⟩ := mem_iUnion.mp hcov6
    obtain ⟨t,ht,he⟩ := hi
    exact mem_iUnion.mpr ⟨i,t,ht,(congrArg E.symm (he.trans (ha s T v).symm)).trans (E.symm_apply_apply _)⟩

private def movingFailureSet : Set (MovingSchurTupleSpace S K Z X G) :=
  {x | x.1 ∈ O ∧ movingSchurFailureTuple M τ r J x.1 ((cubicKernelCoordinatesEquiv _).symm x.2.1)
    (fun i => (cubicKernelCoordinatesEquiv X).symm (x.2.2 i))}

include hO hM hτ hZ hn in
/-- One fixed parameter space for all moving materials. Every output
retains its original mark, its full ordered frame, and its complete
tuple of directions. -/
theorem movingSchurFailure_global :
    ∃ (I : Type s) (_ : Countable I) (m : I → ℕ) (U : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → MovingSchurTupleSpace S K Z X G),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (g i) (U i) ∧
        m i+G*(finrank ℝ Y-(J+G*r+1)) ≤ finrank ℝ S+finrank ℝ (K →ₗ[ℝ] Z)+G*finrank ℝ X) ∧
      movingFailureSet (K := K) (G := G) (r := r) (J := J) M τ O ⊆ ⋃ i, g i '' U i := by
  classical
  let B := movingFailureSet (K := K) (G := G) (r := r) (J := J) M τ O
  let frame (b : B) := (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] Z)).symm b.val.2.1
  let axis (b : B) (i : Fin G) := (cubicKernelCoordinatesEquiv X).symm (b.val.2.2 i)
  have hb (b : B) : markTuple b.val.1 (frame b) (axis b) = b.val := by
    dsimp only [markTuple]
    exact Prod.ext rfl (Prod.ext ((cubicKernelCoordinatesEquiv _).apply_symm_apply _)
      (funext fun i => (cubicKernelCoordinatesEquiv X).apply_symm_apply _))
  choose A I hI m U γ hA hc hγ hcover using fun b : B =>
    movingSchurFailure_local M τ O hO hM hτ hZ hn b.val.1 b.property.1 (frame b) (axis b) b.property.2
  obtain ⟨T,hT,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable A hA
  letI : Countable T := hT.to_subtype
  letI (i : T) : Countable (I i.val) := hI i.val
  let idx := (i : T) × I i.val
  refine ⟨idx,inferInstance,fun i => m i.1.val i.2,fun i => U i.1.val i.2,
    fun i => γ i.1.val i.2,fun i => hγ i.1.val i.2,?_⟩
  intro x hx
  let b : B := ⟨x,hx⟩
  have hcov : x ∈ ⋃ i ∈ T, A i := by
    rw [hunion]
    have hbx : markTuple b.val.1 (frame b) (axis b) = x := hb b
    exact mem_iUnion.mpr ⟨b, hbx ▸ hc b⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hcov
  obtain ⟨haT,hxa⟩ := mem_iUnion.mp ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp
    (hcover a x.1 (frame b) (axis b) ((hb b).symm ▸ hxa) b.property.2)
  obtain ⟨z,hz,he⟩ := hi
  exact mem_iUnion.mpr ⟨⟨⟨a,haT⟩,i⟩,z,hz,he.trans (hb b)⟩

include hO hM hτ hZ hn in
/-- Match the actual frame at the mark of each projected chart. A
single almost-everywhere set of original parameters excludes every
immersed direction patch after all marks are allowed. The dimension
of the mark was charged in the joint atlas and is not charged again
when the frame equation is imposed. -/
theorem ae_movingMaterialSchur_same_mark {p d : ℕ}
    (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
    (F : RealChartSpace p × S → CubicKernelCoordinates (K →ₗ[ℝ] Z))
    (hF : ContDiffOn ℝ ∞ F D)
    (hraw : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => F (q,x.2)) x.1))
    (hcost : finrank ℝ S+G*finrank ℝ X < G*d+G*(finrank ℝ Y-(J+G*r+1))) :
    ∀ᵐ q : RealChartSpace p, ∀ (V : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → Fin G → CubicKernelCoordinates X) (z : Fin G → RealChartSpace d),
      IsOpen V → z ∈ V → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ V, ∀ s ∈ O, (q,s) ∈ D → ¬ movingSchurFailureTuple M τ r J s
        ((cubicKernelCoordinatesEquiv _).symm (F (q,s))) (fun i => (cubicKernelCoordinatesEquiv X).symm (φ w i)) := by
  classical
  obtain ⟨I,hI,m,U,g,hg,hcover⟩ :=
    movingSchurFailure_global (K := K) (G := G) (r := r) (J := J) M τ O hO hM hτ hZ hn
  letI : Countable I := hI
  let mark := fun i t => (g i t).1
  let readout := fun i t => (g i t).2.1
  let axes := fun i t => (g i t).2.2
  have hc (i : I) : m i < finrank ℝ (CubicKernelCoordinates (K →ₗ[ℝ] Z))+G*d := by
    rw [← (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] Z)).finrank_eq]
    have h := (hg i).2.2
    omega
  have hall := ae_raw_cubic_fibers_same_mark D hD F hF hraw m U mark readout axes hc
    (fun i => (hg i).1) (fun i => (hg i).2.1.fst) (fun i => (hg i).2.1.snd.fst)
    (fun i => (hg i).2.1.snd.snd)
  filter_upwards [hall] with q hq
  intro V φ z hV hz hφ hi
  obtain ⟨w,hw,hmiss⟩ := hq V φ z hV hz hφ hi
  refine ⟨w,hw,?_⟩
  intro s hs hqD hbad
  have hb : (s,F (q,s),φ w) ∈ movingFailureSet (K := K) (G := G) (r := r) (J := J) M τ O := ⟨hs,hbad⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hb)
  obtain ⟨t,ht,he⟩ := hi
  have hmark : mark i t = s := congrArg Prod.fst he
  have hread : readout i t = F (q,s) := congrArg (fun z : MovingSchurTupleSpace S K Z X G => z.2.1) he
  have hdir : axes i t = φ w := congrArg (fun z : MovingSchurTupleSpace S K Z X G => z.2.2) he
  exact hmiss i t ht (hmark.symm ▸ hqD) (hmark.symm ▸ hread.symm) hdir

end Charts

end CriticalEmbedding.SignedPencils.P03
