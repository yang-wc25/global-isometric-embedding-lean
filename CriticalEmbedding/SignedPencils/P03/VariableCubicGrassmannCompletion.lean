import CriticalEmbedding.SignedPencils.P03.VariableCubicWitnessJacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complete four actual marked frames inside one moving annihilator

Along moving direction and right-plane axes, solve the common reading
equations and the original Grassmann chart coordinates together. Each
free column then costs exactly the nullity of this stacked operator.
Multiplication by the inverse coordinate block reconstructs the actual
normalized section of the material kernel from the marked rows and
these free columns.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology SignedPencilScratch
open scoped ContDiff

section Stack

variable {E F K A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- The graph readout and the independent direction readings are jointly
onto. The same normalized section corrects an arbitrary preimage in
the graph slot while leaving all direction readings unaltered. -/
theorem commonReadingStack_surjective (ρ : E →L[ℝ] K) (T : E →L[ℝ] F)
    (G : K →L[ℝ] E) (hG : ∀ k, ρ (G k) = k) (hker : ∀ k, T (G k) = 0)
    (hT : Function.Surjective T) : Function.Surjective (ρ.prod T) := by
  rintro ⟨k,y⟩
  obtain ⟨v,hv⟩ := hT y
  refine ⟨G (k-ρ v)+v,Prod.ext ?_ ?_⟩
  · change ρ (G (k-ρ v)+v) = k
    rw [map_add,hG,sub_add_cancel]
  · change T (G (k-ρ v)+v) = y
    rw [map_add,hker,zero_add,hv]

/-- Simultaneous completion on a neighborhood of the original axes.
Every choice of the free columns of every nearby qualifying graph
belongs to one of the displayed arrays over that same base point. -/
theorem exists_smooth_common_completion {m : ℕ} (ρ : E →L[ℝ] K)
    (T : A → E →L[ℝ] F) (hT : ContDiff ℝ ∞ T)
    (s₀ : A) (G₀ : K →L[ℝ] E) (hG₀ : ∀ k, ρ (G₀ k) = k)
    (hker₀ : ∀ k, T s₀ (G₀ k) = 0) (honto : Function.Surjective (T s₀))
    (v : Fin m → K) :
    let N := (ρ.prod (T s₀)).ker
    ∃ (U : Set A) (lift : A × (Fin m → N) → (Fin m → E)),
      IsOpen U ∧ s₀ ∈ U ∧ ContDiffOn ℝ ∞ lift (U ×ˢ univ) ∧
      finrank ℝ N + finrank ℝ K + finrank ℝ F = finrank ℝ E ∧
      (∀ s ∈ U, ∀ w j, ρ (lift (s,w) j) = v j ∧ T s (lift (s,w) j) = 0) ∧
      ∀ s ∈ U, ∀ g : Fin m → E, (∀ j, ρ (g j) = v j) → (∀ j, T s (g j) = 0) →
        ∃ w, lift (s,w) = g := by
  classical
  let D := fun s => ρ.prod (T s)
  let N := (D s₀).ker
  let pair : ((E →L[ℝ] K) × (E →L[ℝ] F)) ≃L[ℝ] (E →L[ℝ] (K × F)) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv
  have hD : ContDiff ℝ ∞ D := pair.contDiff.comp (contDiff_const.prodMk hT)
  have hd := commonReadingStack_surjective ρ (T s₀) G₀ hG₀ hker₀ honto
  have hn : finrank ℝ N + finrank ℝ K + finrank ℝ F = finrank ℝ E := by
    have h := (D s₀).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hd,finrank_top,Module.finrank_prod] at h
    change finrank ℝ (D s₀).ker + finrank ℝ K + finrank ℝ F = _
    omega
  choose U f hU h₀ hs hsolve hcover _ using fun j =>
    exists_affine_row_pivot_chart D hD (fun _ : A => (-(v j),(0:F))) contDiff_const s₀ hd
  let O := ⋂ j, U j
  let lift := fun z : A × (Fin m → N) => fun j => f j (z.1,z.2 j)
  have hO : IsOpen O := isOpen_iInter_of_finite hU
  have h₀O : s₀ ∈ O := mem_iInter.mpr h₀
  have hmap (j : Fin m) : MapsTo (fun z : A × (Fin m → N) => (z.1,z.2 j))
      (O ×ˢ univ) (U j ×ˢ univ) := fun z hz => ⟨mem_iInter.mp hz.1 j,mem_univ _⟩
  have hl : ContDiffOn ℝ ∞ lift (O ×ˢ univ) := by
    apply contDiffOn_pi.mpr
    intro j
    exact (hs j).comp (by fun_prop) (hmap j)
  refine ⟨O,lift,hO,h₀O,hl,hn,?_,?_⟩
  · intro s hsO w j
    have h := hsolve j s (mem_iInter.mp hsO j) (w j)
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    change ρ (f j (s,w j)) + -(v j) = 0 at hl
    change T s (f j (s,w j)) + 0 = 0 at hr
    exact ⟨sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hl),by simpa only [add_zero] using hr⟩
  · intro s hsO g hρ hker
    have he (j : Fin m) : D s (g j) + (-(v j),(0:F)) = 0 := by
      apply Prod.ext
      · change ρ (g j) + -(v j) = 0
        rw [hρ,add_neg_cancel]
      · change T s (g j)+0 = 0
        rw [hker,add_zero]
    choose w hw using fun j => hcover j s (mem_iInter.mp hsO j) (g j) (he j)
    exact ⟨w,funext hw⟩

end Stack

section ColumnReadout

variable {J E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A list of marked and completing columns is a bounded map on the
original coordinate space. -/
def commonColumnOperator :
    (J → E) ≃L[ℝ] ((J → ℝ) →L[ℝ] E) :=
  (((Pi.basisFun ℝ J).constr (M' := E) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem commonColumnOperator_basis (v : J → E) (j : J) :
    commonColumnOperator (J := J) v ((Pi.basisFun ℝ J) j) = v j := by
  change (Pi.basisFun ℝ J).constr ℝ v ((Pi.basisFun ℝ J) j) = _
  simp

def sharedGrassmannFrameOpen (ρ : E →L[ℝ] (J → ℝ)) : Set (J → E) :=
  {v | (ρ.comp (commonColumnOperator v)).IsInvertible}

theorem sharedGrassmannFrameOpen_open (ρ : E →L[ℝ] (J → ℝ)) : IsOpen (sharedGrassmannFrameOpen ρ) := by
  have h : ContDiff ℝ ∞ (fun v : J → E => ρ.comp (commonColumnOperator v)) :=
    contDiff_const.clm_comp (commonColumnOperator (J := J) (E := E)).contDiff
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage h.continuous

/-- Divide the actual column array by its readout block. The result
contains the full section of the same kernel in the original chart. -/
def sharedGrassmannSection (ρ : E →L[ℝ] (J → ℝ)) (v : J → E) : (J → ℝ) →L[ℝ] E :=
  (commonColumnOperator v).comp (ρ.comp (commonColumnOperator v)).inverse

private theorem normalizedColumnField_smooth
    {A K : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (ρ : E →L[ℝ] K) (col : A → K →L[ℝ] E) (hc : ContDiff ℝ ∞ col) :
    ContDiffOn ℝ ∞ (fun x => (col x).comp (ρ.comp (col x)).inverse)
      {x | (ρ.comp (col x)).IsInvertible} := by
  let block (x : A) : K →L[ℝ] K := ρ.comp (col x)
  have hb : ContDiff ℝ ∞ block := contDiff_const.clm_comp hc
  intro x hx
  have invertible : (block x).IsInvertible := hx
  have outer : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : (K →L[ℝ] K) → (K →L[ℝ] K)) (block x) :=
    invertible.contDiffAt_map_inverse
  have inner : ContDiffAt ℝ ∞ (fun y => (block y).inverse) x := outer.comp x hb.contDiffAt
  exact (hc.contDiffAt.clm_comp inner).contDiffWithinAt

theorem sharedGrassmannSection_smooth (ρ : E →L[ℝ] (J → ℝ)) :
    ContDiffOn ℝ ∞ (sharedGrassmannSection ρ) (sharedGrassmannFrameOpen ρ) := by
  unfold sharedGrassmannSection sharedGrassmannFrameOpen
  exact normalizedColumnField_smooth ρ (commonColumnOperator (J := J) (E := E))
    (commonColumnOperator (J := J) (E := E)).contDiff

/-- The recovered section equals the original graph section as a map,
even though both the direction axes and all four frames have moved. -/
theorem sharedGrassmannSection_recovers (ρ : E →L[ℝ] (J → ℝ)) (v : J → E)
    (G : (J → ℝ) →L[ℝ] E) (hρ : ∀ k, ρ (G k) = k)
    (hv : ∀ j, v j ∈ G.range) (hp : v ∈ sharedGrassmannFrameOpen ρ) :
    sharedGrassmannSection ρ v = G := by
  let D := commonColumnOperator v
  let M := ρ.comp D
  have he : D = G.comp M := by
    suffices hn : D.toLinearMap = (G.comp M).toLinearMap from
      ContinuousLinearMap.ext fun x => DFunLike.congr_fun hn x
    apply (Pi.basisFun ℝ J).ext
    intro j
    obtain ⟨k,hk⟩ := hv j
    change G k = v j at hk
    change commonColumnOperator v ((Pi.basisFun ℝ J) j) =
      G (ρ (commonColumnOperator v ((Pi.basisFun ℝ J) j)))
    rw [commonColumnOperator_basis,← hk,hρ]
  have hp' : M.IsInvertible := hp
  obtain ⟨e,he'⟩ := hp'
  apply ContinuousLinearMap.ext
  intro k
  obtain ⟨c,hc⟩ := e.surjective k
  have hmc : M c = k := by rw [← he']; exact hc
  change D (M.inverse k) = G k
  rw [← hmc,(show M.IsInvertible from hp).inverse_apply_self]
  exact DFunLike.congr_fun he c

end ColumnReadout

section BasisPivot

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

abbrev FourCompletionSlots (r k : ℕ) := FourCubicIndex r ⊕ Fin k

/-- Completing the readout of the marked columns requires only a finite
choice among the original standard coordinate directions. The choice works
for an arbitrary independent marked array, including a changed left basis. -/
theorem exists_standard_coordinate_completion
    (q : I → ((I ⊕ Fin k) → ℝ)) (hq : LinearIndependent ℝ q) :
    ∃ j : Fin k → I ⊕ Fin k,
      LinearIndependent ℝ (Sum.elim q (fun l => Pi.basisFun ℝ (I ⊕ Fin k) (j l))) := by
  classical
  let E := (I ⊕ Fin k) → ℝ
  let b := Pi.basisFun ℝ (I ⊕ Fin k)
  let L := span ℝ (range q)
  let w := fun i => L.mkQ (b i)
  have hw : span ℝ (range w) = ⊤ := by
    have hr : range w = L.mkQ '' range b := (range_comp L.mkQ b)
    rw [hr,← Submodule.map_span,b.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr L.mkQ_surjective]
  have hL : finrank ℝ L = Fintype.card I := finrank_span_eq_card hq
  have hsum := L.finrank_quotient_add_finrank
  have he : finrank ℝ E = Fintype.card I + k := by simp [E]
  have hd : k = finrank ℝ (span ℝ (range w)) := by
    rw [hw,finrank_top]
    change finrank ℝ (E ⧸ L) + finrank ℝ L = finrank ℝ E at hsum
    change k = finrank ℝ (E ⧸ L)
    omega
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range w)
  choose j hj using hf
  let e := finCongr hd
  let s := j ∘ e
  have hs : LinearIndependent ℝ (fun l => L.mkQ (b (s l))) := by
    change LinearIndependent ℝ (fun l => w (j (e l)))
    with_unfolding_all
      simpa only [Function.comp_def,hj] using hi.comp e e.injective
  let q' : I → L := fun i => ⟨q i,subset_span ⟨i,rfl⟩⟩
  have hq' : LinearIndependent ℝ q' := LinearIndependent.of_comp L.subtype hq
  exact ⟨s,hq'.sumElim_of_quotient (fun l => b (s l)) hs⟩

private theorem commonColumnOperator_isInvertible {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : E →L[ℝ] (I → ℝ)) (q : I → E) (h : LinearIndependent ℝ (ρ ∘ q)) :
    q ∈ sharedGrassmannFrameOpen ρ := by
  let M := ρ.comp (commonColumnOperator q)
  have he : (fun i => M (Pi.basisFun ℝ I i)) = ρ ∘ q := by
    funext i
    exact congrArg ρ (commonColumnOperator_basis q i)
  have hs := h.span_eq_top_of_card_eq_finrank' (by simp)
  have hsur : Function.Surjective M := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.basisFun ℝ I i,congrFun he i⟩
  have hbi : Function.Bijective M :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.toLinearMap) rfl).mpr hsur,hsur⟩
  exact ⟨(LinearEquiv.ofBijective M.toLinearMap hbi).toContinuousLinearEquiv,rfl⟩

/-- A normalized graph section carries the original independent marked
columns to independent readouts. Hence one of finitely many completions
makes the denominator invertible without a further pivot hypothesis. -/
theorem marked_graph_has_readout_pivot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : E →L[ℝ] ((I ⊕ Fin k) → ℝ)) (G : ((I ⊕ Fin k) → ℝ) →L[ℝ] E)
    (hρ : ∀ z, ρ (G z) = z)
    (v : I → E) (hint : ∀ i, v i ∈ G.range) (hi : LinearIndependent ℝ v) :
    ∃ pick : Fin k → I ⊕ Fin k,
      Sum.elim v (fun j => G (Pi.basisFun ℝ _ (pick j))) ∈ sharedGrassmannFrameOpen ρ := by
  have hlin : LinearIndependent ℝ (ρ ∘ v) := by
    apply LinearIndependent.of_comp G.toLinearMap
    have h : (G.toLinearMap ∘ (ρ ∘ v)) = v := by
      funext i
      obtain ⟨z,hz⟩ := hint i
      change G z = v i at hz
      change G (ρ (v i)) = v i
      rw [← hz,hρ]
    rwa [h]
  obtain ⟨p,hp⟩ := exists_standard_coordinate_completion (ρ ∘ v) hlin
  refine ⟨p,commonColumnOperator_isInvertible ρ _ ?_⟩
  have he : (ρ ∘ Sum.elim v (fun j => G (Pi.basisFun ℝ _ (p j)))) =
      Sum.elim (ρ ∘ v) (fun j => Pi.basisFun ℝ _ (p j)) := by
    funext z
    cases z with
    | inl i => rfl
    | inr i => exact hρ _
  rwa [he]

end BasisPivot

section PhysicalCompletion

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    {r k : ℕ} (piv : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (R : (i : Fin 4) → Basis (Fin r) ℝ (D i))

local instance variableCubicCompletionHeldFormsAddCommGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- In the original full Grassmann coordinate system, every compatible
marked graph is recovered by a chart over the same moving axes. The
free parameter consists of k vectors in the common stacked kernel. -/
theorem moving_actual_graph_completion
    (ρ : CubicKernelCoordinates W →L[ℝ] (FourCompletionSlots r k → ℝ))
    (s₀ : FourCubicAxes piv D)
    (G₀ : (FourCompletionSlots r k → ℝ) →L[ℝ] CubicKernelCoordinates W)
    (hbase : ∀ z, ρ (G₀ z) = z)
    (hker : ∀ z, movingCommonCoordinateOperator W piv D R s₀ (G₀ z) = 0)
    (hi : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      (W.subtype.flip (movingCubicDirection piv D s₀ j.1)).flip (movingCubicRight piv D R s₀ j.1 j.2))) :
    let T := movingCommonCoordinateOperator W piv D R
    let N := (ρ.prod (T s₀)).ker
    let K := FourCompletionSlots r k → ℝ
    ∃ (U : Set (FourCubicAxes piv D))
      (complete : (Fin k → FourCompletionSlots r k) →
        FourCubicAxes piv D × (Fin k → N) → Fin k → CubicKernelCoordinates W),
      IsOpen U ∧ s₀ ∈ U ∧
      (∀ p, ContDiffOn ℝ ∞ (complete p) (U ×ˢ univ)) ∧
      finrank ℝ N + (4*r+k) + 4*r = finrank ℝ W ∧
      ∀ s ∈ U, ∀ G : K →L[ℝ] CubicKernelCoordinates W,
        (∀ z, ρ (G z) = z) → (∀ z, T s (G z) = 0) →
        ∀ v : FourCubicIndex r → CubicKernelCoordinates W,
          (∀ i, v i ∈ G.range) → LinearIndependent ℝ v →
          ∃ p w, let cols := Sum.elim v (complete p (s,w))
            cols ∈ sharedGrassmannFrameOpen ρ ∧ sharedGrassmannSection ρ cols = G := by
  classical
  let I := FourCompletionSlots r k
  let T := movingCommonCoordinateOperator W piv D R
  let N := (ρ.prod (T s₀)).ker
  have hT := movingCommonCoordinateOperator_smooth W piv D R
  have honto := movingCommonCoordinateOperator_surjective W piv D R s₀ hi
  choose U f hU hU₀ hs hd _ hcov using fun p : Fin k → I =>
    exists_smooth_common_completion ρ T hT s₀ G₀ hbase hker honto (fun j => Pi.basisFun ℝ I (p j))
  let O := ⋂ p, U p
  have hO : IsOpen O := isOpen_iInter_of_finite hU
  have h₀ : s₀ ∈ O := mem_iInter.mpr hU₀
  have hd' : finrank ℝ N + (4*r+k) + 4*r = finrank ℝ W := by
    have hn := (ρ.prod (T s₀)).toLinearMap.finrank_range_add_finrank_ker
    have hfull := commonReadingStack_surjective ρ (T s₀) G₀ hbase hker honto
    rw [LinearMap.range_eq_top.mpr hfull,finrank_top,Module.finrank_prod] at hn
    have hK : finrank ℝ (I → ℝ) = 4*r+k := by simp [I,FourCompletionSlots,FourCubicIndex]
    have hF : finrank ℝ (EuclideanSpace ℝ (FourCubicIndex r)) = 4*r := by simp [FourCubicIndex]
    have hW := (cubicKernelCoordinatesEquiv W).finrank_eq
    change finrank ℝ (I → ℝ) + finrank ℝ (EuclideanSpace ℝ (FourCubicIndex r)) + finrank ℝ N =
      finrank ℝ (CubicKernelCoordinates W) at hn
    omega
  refine ⟨O,f,hO,h₀,fun p => (hs p).mono (fun z hz => ⟨mem_iInter.mp hz.1 p,mem_univ _⟩),hd',?_⟩
  intro s hsO G hρ hTg v hmem hLI
  obtain ⟨p,hp⟩ := marked_graph_has_readout_pivot ρ G hρ v hmem hLI
  let c := fun j => G (Pi.basisFun ℝ I (p j))
  obtain ⟨w,hw⟩ := hcov p s (mem_iInter.mp hsO p) c
    (fun j => hρ _) (fun j => hTg _)
  refine ⟨p,w,?_⟩
  change Sum.elim v (f p (s,w)) ∈ sharedGrassmannFrameOpen ρ ∧
    sharedGrassmannSection ρ (Sum.elim v (f p (s,w))) = G
  rw [hw]
  refine ⟨hp,sharedGrassmannSection_recovers ρ _ G hρ ?_ hp⟩
  intro j
  cases j with
  | inl i => exact hmem i
  | inr i => exact ⟨_,rfl⟩

end PhysicalCompletion

end CriticalEmbedding.SignedPencils.P03
