import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows
import CriticalEmbedding.Stress.ReferenceNormalSectionApproximation
import CriticalEmbedding.Stress.ReferenceNormalSprayRankNeighborhood
import CriticalEmbedding.Stress.KernelSurjectivityPersistence
import CriticalEmbedding.Foundations.Phase1.StressBundleCore
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section

open Bundle Manifold Set Filter GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Topology ContDiff TensorProduct BigOperators

namespace CriticalEmbedding.Stress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance physicalRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance physicalSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "En" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Pulse" => Set.Icc (0 : ℝ) 1
local notation "Torus" p:arg => (Fin p → Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold (𝓡 n) ∞ M]

local notation "F" => SymmetricSquare (En n)
local notation "V" => VectorBundleCore.Fiber (CriticalEmbedding.Phase1.stressBundleCore (𝓡 n) M)
local notation "Y" => (M × Pulse)
local notation "PulseModel" => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "Z" p:arg => (Y × Torus p)
local notation "Amb" => En (2*n-1)
local notation "Label" => Fin (4*n)
local notation "Held" => (Fin ((n-2)*(n-1)/2) → ℝ)
local notation "Raw" => (Label → En 4 →L[ℝ] Amb)
local notation "HomTo" W:arg => (fun x : M ↦ V x →L[ℝ] (Bundle.Trivial M W) x)

private local instance physicalFiberNormed (x : M) : NormedAddCommGroup (V x) :=
  inferInstanceAs (NormedAddCommGroup F)

private local instance physicalFiberSpace (x : M) : NormedSpace ℝ (V x) :=
  inferInstanceAs (NormedSpace ℝ F)

/-- At the center, a smooth bundle is unnecessary: continuity of the actual Hom
section gives continuity of its representative in that center's stress coordinates. -/
private theorem physicalRow_continuousAt {K W : Type*} [TopologicalSpace K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (x : K → M) (A : (k : K) → V (x k) →L[ℝ] W)
    (h : Continuous (fun k ↦ TotalSpace.mk' (F →L[ℝ] W) (E := HomTo W) (x k) (A k))) (a : K) :
    ContinuousAt (fun k ↦ (A k).comp ((trivializationAt F V (x a)).symmL ℝ (x k))) a := by
  have hh := h.continuousAt (x := a)
  simp only [continuousAt_hom_bundle] at hh
  simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp] using hh.2

set_option maxHeartbeats 1600000 in
/-- One parameter ball on all material, closed-pulse and angular marks preserves
surjectivity onto the true normal space on the kernel of the physical held rows.
The same ball preserves the rank and the surjective two-reading derivative. -/
theorem referenceNormalSprayGlobalFamily_exists_physical_compression_ball
    [CompactSpace M] (p : ℕ) (f : M → Amb)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Amb) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ,Amb) f x))
    (R χ : Label → Y → ℝ) (A : Label → Y → En 4 →L[ℝ] Amb)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (χ i))
    (hA : ∀ i, ContMDiff PulseModel 𝓘(ℝ,En 4 →L[ℝ] Amb) ∞ (A i))
    (hnA : ∀ y i v, A i y v ∈ normalSpace (I := 𝓡 n) f y.1)
    (henergy : ∀ y i, (∑ j : Fin 4, ‖A i y (EuclideanSpace.single j 1)‖ ^ 2) = R i y ^ 2)
    (r : Z p → Label → Fin 2 → En 4) (hr : ∀ i j, Continuous (fun z ↦ r z i j))
    (hlin : ∀ z i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z : Z p, ∀ i, χ i z.1 = 1)
    (hrank : ∀ z : Z p, ∀ i, 3 ≤ Module.finrank ℝ
      (((A i z.1).codRestrict (normalSpace (I := 𝓡 n) f z.1.1) (hnA z.1 i)).toLinearMap.range))
    (held : (z : Z p) → V z.1.1 →L[ℝ] Held) (row : (z : Z p) → Label → V z.1.1 →L[ℝ] ℝ)
    (hh : Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] Held) (E := HomTo Held) z.1.1 (held z)))
    (hrow : ∀ i, Continuous (fun z ↦
      TotalSpace.mk' (F →L[ℝ] ℝ) (E := HomTo ℝ) z.1.1 (row z i)))
    (hheld : ∀ z, Function.Surjective (held z)) :
    let S := fun y : Y ↦ normalSpace (I := 𝓡 n) f y.1
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓡 n) f (Prod.fst : Y → M) R χ A
    let rowK := fun z i ↦ (row z i).comp (held z).ker.subtypeL
    let Cseed := fun z ↦ ∑ i : Label, (rowK z i).smulRight
      (((A i z.1).codRestrict (S z.1) (hnA z.1 i)) (r z i 0))
    (∀ z, Function.Surjective (Cseed z)) →
    ∃ hΩ : ∀ q y i v, Ω q y i v ∈ S y,
      let B := fun q y i ↦ ((Ω q y i).codRestrict (S y) (hΩ q y i)).toLinearMap
      let G := fun z (q : Raw) i j ↦ B q z.1 i (r z i j)
      let C := fun z (q : Raw) ↦ ∑ i : Label, (rowK z i).smulRight (G z q i 0)
      ContMDiff (𝓘(ℝ,Raw).prod PulseModel) 𝓘(ℝ,Raw) ∞ (fun a : Raw × Y ↦ Ω a.1 a.2) ∧
      (∀ y i, Ω 0 y i = A i y) ∧ (∀ q y i, Phase1.energySq (B q) y i = R i y ^ 2) ∧
      ∃ ε > 0, ∀ q ∈ Metric.ball (0 : Raw) ε, ∀ z : Z p,
        (∀ i, Phase1.rankAtLeastThree (B q) z.1 i) ∧ Function.Surjective (C z q) ∧
        HasFDerivAt (G z) (fderiv ℝ (G z) q) q ∧ Function.Surjective (fderiv ℝ (G z) q) := by
  classical
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  intro S Ω rowK Cseed hseed
  obtain ⟨hΩ, hs, hzero, hen, δ, hδ, hgood⟩ :=
    referenceNormalSprayGlobalFamily_exists_admissible_ball (I := 𝓡 n) (IY := PulseModel)
      f (Prod.fst : Y → M) R χ A hf hinj contMDiff_fst hR hRs hχ hA hnA henergy
      (Prod.fst : Z p → Y) r continuous_fst hr hlin hplateau hrank
  refine ⟨hΩ, ?_⟩
  intro B G C
  refine ⟨hs, hzero, hen, ?_⟩
  let μ := fun z : Z p ↦ z.1.1
  let value := fun (a : Raw × Z p) (i : Label) ↦ Ω a.1 a.2.1 i (r a.2 i 0)
  let P := fun z : Z p ↦ (S z.1).starProjection
  have hP : Continuous P :=
    (smooth_immersion_normal_projection (I := 𝓡 n) f hf hinj).continuous.comp
      (continuous_fst.comp continuous_fst)
  have hv (i : Label) : Continuous (fun a : Raw × Z p ↦ value a i) := by
    have hharg : Continuous (fun a : Raw × Z p ↦ (a.1, a.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact ((continuous_apply i).comp (hs.continuous.comp hharg)).clm_apply ((hr i 0).comp continuous_snd)
  let L (a : Raw × Z p) : V (μ a.2) →L[ℝ] S a.2.1 :=
    ∑ i : Label, (row a.2 i).smulRight (G a.2 a.1 i 0)
  have hrestrict (q : Raw) (z : Z p) (w : (held z).ker) :
      C z q w = L (q,z) (w : V (μ z)) := by
    simp only [C, L, rowK, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have hinit (z : Z p) : Function.Surjective
      ((held z).toLinearMap.prod (L (0,z)).toLinearMap) := by
    apply (surjective_prod_iff_held_kernel _ _).2
    refine ⟨hheld z, ?_⟩
    have hz : C z 0 = Cseed z := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun v : S z.1 ↦ (rowK z i).smulRight v)
      apply Subtype.ext
      change Ω 0 z.1 i (r z i 0) = A i z.1 (r z i 0)
      exact congrArg (fun T : En 4 →L[ℝ] Amb ↦ T (r z i 0)) (hzero z.1 i)
    intro v
    obtain ⟨w, hw⟩ := hseed z v
    exact ⟨w, (hrestrict 0 z w).symm.trans ((congrArg (fun c : (held z).ker →L[ℝ] S z.1 ↦ c w) hz).trans hw)⟩
  let frame (a z : Z p) := (trivializationAt F V (μ a)).symmL ℝ (μ z)
  let Hm (a : Z p) (t : Raw × Z p) := (held t.2).comp (frame a t.2)
  let Lm (a : Z p) (t : Raw × Z p) : F →L[ℝ] Amb :=
    ∑ i : Label, ((row t.2 i).comp (frame a t.2)).smulRight (value t i)
  have hval (a : Z p) (t : Raw × Z p) (w : F) :
      Lm a t w = (L t (frame a t.2 w) : Amb) := by
    change _ = (S t.2.1).subtypeL (L t (frame a t.2 w))
    simp only [Lm, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, map_sum, map_smul, Submodule.subtypeL_apply] <;> rfl
  -- Augment the residual by the complementary projection in the fixed ambient space.
  let stack (a : Z p) (t : Raw × Z p) : (F × Amb) →L[ℝ] (Held × Amb) :=
    ((Hm a t).comp (ContinuousLinearMap.fst ℝ F Amb)).prod
      ((Lm a t).coprod (ContinuousLinearMap.id ℝ Amb - P t.2))
  have hstack (a : Z p) : ContinuousAt (stack a) (0,a) := by
    have hH : ContinuousAt (Hm a) (0,a) := by
      let h := fun z : Z p ↦ (held z).comp (frame a z)
      have hc : ContinuousAt h a := physicalRow_continuousAt μ held hh a
      change ContinuousAt (h ∘ (Prod.snd : Raw × Z p → Z p)) (0,a)
      exact hc.comp continuous_snd.continuousAt
    have hL : ContinuousAt (Lm a) (0,a) := by
      apply tendsto_finsetSum Finset.univ
      intro i _
      have hc : ContinuousAt (fun t : Raw × Z p ↦ (row t.2 i).comp (frame a t.2)) (0,a) := by
        let h := fun z : Z p ↦ (row z i).comp (frame a z)
        have hc' : ContinuousAt h a := physicalRow_continuousAt μ (fun z ↦ row z i) (hrow i) a
        change ContinuousAt (h ∘ (Prod.snd : Raw × Z p → Z p)) (0,a)
        exact hc'.comp continuous_snd.continuousAt
      exact (((ContinuousLinearMap.smulRightL ℝ F Amb).continuous.continuousAt.comp hc).clm_apply
        (hv i).continuousAt)
    apply continuousAt_clm_apply.2
    intro w
    exact (hH.clm_apply (continuousAt_const (y := w.1))).prodMk
      ((hL.clm_apply (continuousAt_const (y := w.1))).add
        (continuousAt_const.sub ((hP.comp continuous_snd).continuousAt.clm_apply
          (continuousAt_const (y := w.2)))))
  have hcenter (a : Z p) : Function.Surjective (stack a (0,a)) := by
    intro g
    obtain ⟨w, hw⟩ := hinit a (g.1, ⟨P a g.2, (S a.1).starProjection_apply_mem _⟩)
    let e := trivializationAt F V (μ a)
    have ha : μ a ∈ e.baseSet := mem_baseSet_trivializationAt F V (μ a)
    let v := e.continuousLinearMapAt ℝ (μ a) w
    have hback : frame a a v = w := e.symmL_continuousLinearMapAt ha w
    refine ⟨(v,g.2), Prod.ext ?_ ?_⟩
    · change held a (frame a a v) = g.1
      rw [hback]
      exact congrArg Prod.fst hw
    · change Lm a (0,a) v + (g.2 - P a g.2) = g.2
      rw [hval, hback]
      have hp : (L (0,a) w : Amb) = P a g.2 := congrArg Subtype.val (congrArg Prod.snd hw)
      rw [hp]
      abel
  have hopen : IsOpen {j : (F × Amb) →L[ℝ] (Held × Amb) | Function.Surjective j} :=
    isOpen_surjective_finite_target
  have hall : ∀ᶠ q : Raw in 𝓝 0, ∀ z ∈ (Set.univ : Set (Z p)), Function.Surjective (C z q) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro a _
    filter_upwards [(hstack a) (hopen.mem_nhds (hcenter a))] with t ht
    intro v
    obtain ⟨w, hw⟩ := ht (0, (v : Amb))
    have hk : held t.2 (frame a t.2 w.1) = 0 := congrArg Prod.fst hw
    let d : (held t.2).ker := ⟨frame a t.2 w.1, hk⟩
    refine ⟨d, Subtype.ext ?_⟩
    have hh' : Lm a t w.1 + (w.2 - P t.2 w.2) = (v : Amb) := congrArg Prod.snd hw
    rw [hval] at hh'
    have fix (u : S t.2.1) : P t.2 (u : Amb) = u :=
      (S t.2.1).starProjection_eq_self_iff.mpr u.property
    have idem : P t.2 (P t.2 w.2) = P t.2 w.2 :=
      (S t.2.1).starProjection_eq_self_iff.mpr ((S t.2.1).starProjection_apply_mem _)
    rw [hrestrict]
    simpa only [map_add, map_sub, fix, idem, sub_self, add_zero] using congrArg (P t.2) hh'
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro q hq z
  have hd := hgood q (Metric.ball_subset_ball (min_le_left δ η) hq)
  exact ⟨hd.1 z.1 ⟨z,rfl⟩, hηball q (Metric.ball_subset_ball (min_le_right δ η) hq) z (mem_univ z), hd.2 z⟩

/-- The actual full spray conclusion, kept as a reducible proposition so the
moving-fiber instances are elaborated before the existential seed binder. -/
private abbrev continuousPhysicalSprayConclusion
    (p : ℕ) (f : M → Amb) (R χ : Label → Y → ℝ)
    (r : Z p → Label → Fin 2 → En 4)
    (held : (z : Z p) → V z.1.1 →L[ℝ] Held)
    (row : (z : Z p) → Label → V z.1.1 →L[ℝ] ℝ)
    (A : Label → Y → En 4 →L[ℝ] Amb) : Prop :=
    let S := fun y : Y ↦ normalSpace (I := 𝓡 n) f y.1
    let rowK := fun z i ↦ (row z i).comp (held z).ker.subtypeL
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓡 n) f (Prod.fst : Y → M) R χ A
    ∃ hΩ : ∀ q y i v, Ω q y i v ∈ S y,
      let B := fun q y i ↦ ((Ω q y i).codRestrict (S y) (hΩ q y i)).toLinearMap
      let G := fun z (q : Raw) i j ↦ B q z.1 i (r z i j)
      let C := fun z (q : Raw) ↦ ∑ i : Label, (rowK z i).smulRight (G z q i 0)
      ContMDiff (𝓘(ℝ,Raw).prod PulseModel) 𝓘(ℝ,Raw) ∞ (fun a : Raw × Y ↦ Ω a.1 a.2) ∧
      (∀ y i, Ω 0 y i = A i y) ∧ (∀ q y i, Phase1.energySq (B q) y i = R i y ^ 2) ∧
      ∃ ε > 0, ∀ q ∈ Metric.ball (0 : Raw) ε, ∀ z : Z p,
        (∀ i, Phase1.rankAtLeastThree (B q) z.1 i) ∧ Function.Surjective (C z q) ∧
        HasFDerivAt (G z) (fderiv ℝ (G z) q) q ∧ Function.Surjective (fderiv ℝ (G z) q)

/-- Smooth a continuous table on the material-pulse space and obtain one raw
parameter ball for its actual normal spray at every physical mark. -/
theorem referenceNormalSprayGlobalFamily_exists_physical_compression_ball_of_continuous_section
    [T2Space M] [CompactSpace M] (p : ℕ) (f : M → Amb)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Amb) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ,Amb) f x))
    (R χ : Label → Y → ℝ) (A₀ : Label → Y → En 4 →L[ℝ] Amb)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (χ i))
    (hA : ∀ i, Continuous (A₀ i))
    (hn₀ : ∀ i y v, A₀ i y v ∈ normalSpace (I := 𝓡 n) f y.1)
    (henergy : ∀ i y, seedColumnEnergy (A₀ i y) = R i y ^ 2)
    (hrank : ∀ i y, 3 ≤ Module.finrank ℝ (A₀ i y).toLinearMap.range)
    {S₀ O : Set Y} (hS : IsClosed S₀) (hO : O ∈ 𝓝ˢ S₀)
    (hAO : ∀ i, ContMDiffOn PulseModel 𝓘(ℝ, En 4 →L[ℝ] Amb) ∞ (A₀ i) O)
    (r : Z p → Label → Fin 2 → En 4) (hr : ∀ i j, Continuous (fun z ↦ r z i j))
    (hlin : ∀ z i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z : Z p, ∀ i, χ i z.1 = 1)
    (held : (z : Z p) → V z.1.1 →L[ℝ] Held) (row : (z : Z p) → Label → V z.1.1 →L[ℝ] ℝ)
    (hh : Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] Held) (E := HomTo Held) z.1.1 (held z)))
    (hrow : ∀ i, Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := HomTo ℝ) z.1.1 (row z i)))
    (hheld : ∀ z, Function.Surjective (held z)) (η : ℝ) (hη : 0 < η) :
    let S := fun y : Y ↦ normalSpace (I := 𝓡 n) f y.1
    let rowK := fun z i ↦ (row z i).comp (held z).ker.subtypeL
    let C₀ := fun z ↦ ∑ i : Label, (rowK z i).smulRight
      (((A₀ i z.1).codRestrict (S z.1) (hn₀ i z.1)) (r z i 0))
    (∀ z, Function.Surjective (C₀ z)) →
    ∃ (A' : Label → Y → En 4 →L[ℝ] Amb) (hn' : ∀ i y v, A' i y v ∈ S y),
      ContMDiff PulseModel 𝓘(ℝ,Raw) ∞ (fun y i ↦ A' i y) ∧
      (∀ i y, seedColumnEnergy (A' i y) = R i y ^ 2) ∧
      Set.EqOn (fun y i ↦ A' i y) (fun y i ↦ A₀ i y) S₀ ∧
      (∀ y, dist (fun i ↦ A' i y) (fun i ↦ A₀ i y) < η) ∧
      (∀ i y, 3 ≤ Module.finrank ℝ
        ((A' i y).codRestrict (S y) (hn' i y)).toLinearMap.range) ∧
      continuousPhysicalSprayConclusion p f R χ r held row A' := by
  classical
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  intro S rowK C₀ hseed
  have hApprox := referenceNormalSpray_exists_smooth_admissible_normal_section_approximation
      (n := n) (M := M) (N := 2*n-1) (k := (n-2)*(n-1)/2)
      («Y» := Y) («Z» := Z p) (Lab := Label)
      (IY := PulseModel) f hf hinj (Prod.fst : Y → M) contMDiff_fst
      (Prod.fst : Z p → Y) continuous_fst R hRs hR A₀ hA hn₀ henergy hrank hS hO hAO
      held row hh hrow hheld (fun z i ↦ r z i 0) (fun i ↦ hr i 0) η hη hseed
  obtain ⟨A', hn', hsmooth, hprescribed, hfixed, hclose, hrank', hbare⟩ := hApprox
  have hnormalRank (i : Label) (y : Y) : 3 ≤ Module.finrank ℝ
      ((A' i y).codRestrict (S y) (hn' i y)).toLinearMap.range := by
    let B := ((A' i y).codRestrict (S y) (hn' i y)).toLinearMap
    have heq : Module.finrank ℝ B.range = Module.finrank ℝ (A' i y).toLinearMap.range := by
      change Module.finrank ℝ B.range = Module.finrank ℝ ((S y).subtype.comp B).range
      rw [LinearMap.range_comp, Submodule.finrank_map_subtype_eq]
    exact (hrank' i y).trans_eq heq.symm
  refine ⟨A', hn', hsmooth, hprescribed, hfixed, hclose, hnormalRank, ?_⟩
  exact referenceNormalSprayGlobalFamily_exists_physical_compression_ball
    p f hf hinj R χ A' hR hRs hχ (contMDiff_pi_module_iff.1 hsmooth)
    (fun y i ↦ hn' i y) (fun y i ↦ hprescribed i y) r hr hlin hplateau
    (fun z i ↦ hnormalRank i z.1) held row hh hrow hheld hbare

attribute [local instance] NewBatch05.realAngleChartedSpace

local notation "NaturalMarkModel" p:arg =>
  ModelWithCorners.prod PulseModel 𝓘(ℝ, Fin p → En 1)

private local instance naturalPhysicalTorusChart (p : ℕ) :
    ChartedSpace (Fin p → En 1) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p ↦ En 1) (fun _ : Fin p ↦ Real.Angle)

private theorem naturalPhysicalBase_contMDiff (p : ℕ) :
    ContMDiff (NaturalMarkModel p) (𝓡 n) ∞ (fun z : Z p ↦ z.1.1) := by
  have hslow : ContMDiff (NaturalMarkModel p) PulseModel ∞
      (fun z : Z p ↦ z.1) := contMDiff_fst
  exact hslow.fst

private theorem naturalPhysicalAngles_contMDiff (p : ℕ) :
    ContMDiff (NaturalMarkModel p) 𝓘(ℝ, Fin p → En 1) ∞
      (fun z : Z p ↦ z.2) :=
  contMDiff_snd

local notation "HeldIndex" n:arg => Fin ((n-2)*(n-1)/2)

/-- The natural stress squares of the supplied material potentials determine the
held and masked rows throughout the closed pulse and the physical torus. The
result uses those same rows and the given continuous normal seed. -/
theorem referenceNormalSprayGlobalFamily_exists_natural_stress_physical_ball
    [T2Space M] [CompactSpace M] (p : ℕ) (f : M → Amb)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Amb) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ,Amb) f x))
    (R χ : Label → Y → ℝ) (A₀ : Label → Y → En 4 →L[ℝ] Amb)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (χ i))
    (hA : ∀ i, Continuous (A₀ i))
    (hn₀ : ∀ i y v, A₀ i y v ∈ normalSpace (I := 𝓡 n) f y.1)
    (henergy : ∀ i y, seedColumnEnergy (A₀ i y) = R i y ^ 2)
    (hrank : ∀ i y, 3 ≤ Module.finrank ℝ (A₀ i y).toLinearMap.range)
    {S₀ O : Set Y} (hS : IsClosed S₀) (hO : O ∈ 𝓝ˢ S₀)
    (hAO : ∀ i, ContMDiffOn PulseModel 𝓘(ℝ, En 4 →L[ℝ] Amb) ∞ (A₀ i) O)
    (r : Z p → Label → Fin 2 → En 4) (hr : ∀ i j, Continuous (fun z ↦ r z i j))
    (hlin : ∀ z i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z : Z p, ∀ i, χ i z.1 = 1)
    (held : (z : Z p) → V z.1.1 →L[ℝ] Held) (row : (z : Z p) → Label → V z.1.1 →L[ℝ] ℝ)
    (k m : ℕ) (Ψ : M → Fin p → ℝ) (hΨ : ContMDiff (𝓡 n) 𝓘(ℝ,Fin p → ℝ) ∞ Ψ)
    (φ : HeldIndex n → M → ℝ) (hφ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (φ i))
    (b₁ b₂ : Fin 2 → Fin k → Fin p → ℤ) (b₀ : Label → Fin p → ℤ)
    (recv : HeldIndex n → Fin 2)
    («D» amp : HeldIndex n → Z p → ℝ) (mask : Label → Z p → ℝ)
    (hD : ∀ i, ContMDiff (NaturalMarkModel p) 𝓘(ℝ) ∞ («D» i))
    (hamp : ∀ i, ContMDiff (NaturalMarkModel p) 𝓘(ℝ) ∞ (amp i))
    (hmask : ∀ i, ContMDiff (NaturalMarkModel p) 𝓘(ℝ) ∞ (mask i))
    (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (code : HeldIndex n → Fin m → ℝ)
    (hheld : ∀ z, Function.Surjective (held z)) (η : ℝ) (hη : 0 < η) :
    let slow := fun (b : Fin p → ℤ) (x : M) ↦ dotProduct (fun t ↦ (b t : ℝ)) (Ψ x)
    let sq := fun (x : M) (g : M → ℝ) (Q : V x) ↦
      referenceNormalSprayStressQuadratic (𝓡 n) M x Q
        ((tangentSpaceCastModel 𝓘(ℝ) (g x)).toContinuousLinearMap.comp (mfderiv (𝓡 n) 𝓘(ℝ) g x))
    let mode := fun (z : Z p) (b : Fin p → ℤ) (Q : V z.1.1) ↦
      (Coefficients.Continuation.integerRowCharacter b z.2).cos * sq z.1.1 (slow b) Q
    (∀ (z : Z p) (Q : V z.1.1) i, held z Q i = «D» i z * sq z.1.1 (φ i) Q -
      (δ * amp i z) * ∑ l, C.mulVec (code i) l *
        (mode z (b₁ (recv i) l) Q + mode z (b₂ (recv i) l) Q +
         mode z (b₁ (recv i) l + b₂ (recv i) l) Q)) →
    (∀ (z : Z p) (Q : V z.1.1) j, row z j Q = mask j z * sq z.1.1 (slow (b₀ j)) Q) →
    let S := fun y : Y ↦ normalSpace (I := 𝓡 n) f y.1
    let rowK := fun z i ↦ (row z i).comp (held z).ker.subtypeL
    let C₀ := fun z ↦ ∑ i : Label, (rowK z i).smulRight
      (((A₀ i z.1).codRestrict (S z.1) (hn₀ i z.1)) (r z i 0))
    (∀ z, Function.Surjective (C₀ z)) →
    ∃ (A' : Label → Y → En 4 →L[ℝ] Amb) (hn' : ∀ i y v, A' i y v ∈ S y),
      ContMDiff PulseModel 𝓘(ℝ,Raw) ∞ (fun y i ↦ A' i y) ∧
      (∀ i y, seedColumnEnergy (A' i y) = R i y ^ 2) ∧
      Set.EqOn (fun y i ↦ A' i y) (fun y i ↦ A₀ i y) S₀ ∧
      (∀ y, dist (fun i ↦ A' i y) (fun i ↦ A₀ i y) < η) ∧
      (∀ i y, 3 ≤ Module.finrank ℝ
        ((A' i y).codRestrict (S y) (hn' i y)).toLinearMap.range) ∧
      continuousPhysicalSprayConclusion p f R χ r held row A' := by
  classical
  intro slow sq mode hHeldValues hRowValues
  obtain ⟨B, ρ, hB, hρ, hBval, hρval⟩ :=
    referenceNormalSpray_exists_contMDiff_leading_held_masked_rows
      (I := 𝓡 n) (IX := NaturalMarkModel p) (M := M) («Y» := Z p)
      p ((n-2)*(n-1)/2) k m (4*n) Set.univ
      (fun z : Z p ↦ z.1.1) (naturalPhysicalBase_contMDiff (n := n) (M := M) p).contMDiffOn
      (fun z : Z p ↦ z.2) (naturalPhysicalAngles_contMDiff (n := n) (M := M) p).contMDiffOn
      Ψ hΨ φ hφ b₁ b₂ b₀ recv «D» amp mask
      (fun i ↦ (hD i).contMDiffOn) (fun i ↦ (hamp i).contMDiffOn)
      (fun j ↦ (hmask j).contMDiffOn) δ C code
  have hsquare (x : M) (g : M → ℝ) (Q : V x) :
      sq x g Q =
        supportedRankCovectorSquare (mfderiv (𝓡 n) 𝓘(ℝ) g x).toLinearMap
          (CriticalEmbedding.Phase1.stressFiberEquiv (𝓡 n) M x Q) := by
    let ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
      (tangentSpaceCastModel 𝓘(ℝ) (g x)).toContinuousLinearMap.comp
        (mfderiv (𝓡 n) 𝓘(ℝ) g x)
    have hξ : ξ.toLinearMap = (mfderiv (𝓡 n) 𝓘(ℝ) g x).toLinearMap := by
      apply LinearMap.ext
      intro v
      rfl
    change referenceNormalSprayStressQuadratic (𝓡 n) M x Q ξ = _
    simpa only [hξ] using (referenceNormalSprayStressQuadratic_spec (I := 𝓡 n) x).2 Q ξ

  have hB_eq : B = held := by
    funext z
    apply ContinuousLinearMap.ext
    intro Q
    funext i
    exact (hBval z Q i).trans (by
      simpa only [mode, hsquare, slow] using (hHeldValues z Q i).symm)
  have hρ_eq : ρ = row := by
    funext z j
    apply ContinuousLinearMap.ext
    intro Q
    exact (hρval z Q j).trans (by
      simpa only [hsquare, slow] using (hRowValues z Q j).symm)

  have hh : Continuous (fun z : Z p ↦ TotalSpace.mk' (F →L[ℝ] Held)
      (E := HomTo Held) z.1.1 (held z)) := by
    simpa only [hB_eq] using (continuousOn_univ.mp hB.continuousOn)
  have hrow : ∀ i, Continuous (fun z : Z p ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := HomTo ℝ) z.1.1 (row z i)) := by
    intro i
    simpa only [hρ_eq] using (continuousOn_univ.mp (hρ i).continuousOn)
  exact referenceNormalSprayGlobalFamily_exists_physical_compression_ball_of_continuous_section
    p f hf hinj R χ A₀ hR hRs hχ hA hn₀ henergy hrank hS hO hAO r hr hlin hplateau
    held row hh hrow hheld η hη

end CriticalEmbedding.Stress
