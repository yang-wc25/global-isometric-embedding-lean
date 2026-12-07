module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-! # The ambient derivative of a bundle section at a zero -/

public section

namespace CriticalEmbedding.NewBatch10

open scoped Topology

open Bundle Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle 1 F E I]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- At a zero of a parameterized bundle map, the derivative of its ambient
evaluation is the fiber map applied to the derivative of its fiber coordinates. -/
theorem mvfderiv_bundleMap_apply_at_param_zero
    {EY : Type*} [NormedAddCommGroup EY] [NormedSpace 𝕜 EY]
    {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners 𝕜 EY HY}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e]
    (J : (b : B) → E b →L[𝕜] Z) (σ : Y → TotalSpace F E) {y : Y}
    (he : (σ y).proj ∈ e.baseSet) (h0 : (σ y).2 = 0)
    (hσ : MDifferentiableAt IY (I.prod 𝓘(𝕜, F)) σ y)
    (hJ : MDifferentiableAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, Z)
      (fun z : TotalSpace F E ↦ J z.proj z.2) (TotalSpace.mk' F (σ y).proj (0 : E (σ y).proj))) :
    mvfderiv IY (fun z ↦ J (σ z).proj (σ z).2) y =
      (J (σ y).proj).comp ((e.symmL 𝕜 (σ y).proj).comp
        (mvfderiv IY (fun z ↦ (e (σ z)).2) y)) := by
  let base : Y → B := fun z ↦ (σ z).proj
  let x := base y
  let K : B × F → TotalSpace F E := fun z ↦ TotalSpace.mk' F z.1 (e.symmL 𝕜 z.1 z.2)
  let H : B × F → Z := fun z ↦ J z.1 (e.symmL 𝕜 z.1 z.2)
  let p : Y → F := fun z ↦ (e (σ z)).2
  let q : Y → B × F := fun z ↦ (base z, p z)
  let L : F →L[𝕜] Z := (J x).comp (e.symmL 𝕜 x)
  -- The inverse chart gives the differentiability of the actual evaluation in this chart.
  have ht : e.target ∈ 𝓝 (x, (0 : F)) := e.open_target.mem_nhds (e.mem_target.mpr he)
  have hK : MDifferentiableAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) K (x, 0) := by
    have hi := (e.contMDiffOn_symm (IB := I) (n := 1)).contMDiffAt ht
    apply (hi.mdifferentiableAt one_ne_zero).congr_of_eventuallyEq
    filter_upwards [ht] with z hz
    have hb := e.mem_target.mp hz
    change TotalSpace.mk' F z.1 (e.symmL 𝕜 z.1 z.2) = e.toOpenPartialHomeomorph.symm z
    rw [e.symmL_apply hb]
    exact e.mk_symm hb z.2
  have hK0 : K (x, 0) = TotalSpace.mk' F x (0 : E x) := by
    change TotalSpace.mk' F x (e.symmL 𝕜 x 0) = TotalSpace.mk' F x 0
    rw [map_zero]
  have hH0 : MDifferentiableAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, Z) H (x, 0) :=
    hJ.comp_of_eq (x, (0 : F)) hK hK0
  obtain ⟨hb, hp⟩ : MDifferentiableAt IY I base y ∧ MDifferentiableAt IY 𝓘(𝕜, F) p y :=
    (e.mdifferentiableAt_totalSpace_iff I σ (e.mem_source.mpr he)).mp hσ
  have hp0 : p y = 0 := by
    change (e (TotalSpace.mk' F (σ y).proj (σ y).2)).2 = 0
    rw [h0]
    exact congrArg Prod.snd (e.zeroSection 𝕜 he)
  have hHq : MDifferentiableAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, Z) H (x, p y) := by
    simpa only [hp0] using hH0
  -- The horizontal slice is zero, and the vertical slice is the given fiber map in the chart.
  have hhoriz : (fun b : B ↦ H (b, p y)) = fun _ ↦ (0 : Z) := by
    funext b
    simp only [H, hp0, map_zero]
  have dhoriz (v : TangentSpace I x) :
      mfderiv I 𝓘(𝕜, Z) (fun b : B ↦ H (b, p y)) x v = (0 : Z) := by
    rw [hhoriz, mfderiv_const]
    rfl
  have dvert (v : TangentSpace 𝓘(𝕜, F) (p y)) :
      mfderiv 𝓘(𝕜, F) 𝓘(𝕜, Z) (fun w : F ↦ H (x, w)) (p y) v = L v := by
    change mfderiv 𝓘(𝕜, F) 𝓘(𝕜, Z) (L : F → Z) (p y) v = L v
    rw [L.mfderiv_eq]
    rfl
  have dH (v : TangentSpace (I.prod 𝓘(𝕜, F)) (x, p y)) :
      mfderiv (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, Z) H (x, p y) v = L v.2 := by
    exact (mfderiv_prod_eq_add_apply (v := v) hHq).trans
      ((congrArg₂ (fun a b : Z ↦ a + b) (dhoriz v.1) (dvert v.2)).trans (zero_add _))
  have hq : MDifferentiableAt IY (I.prod 𝓘(𝕜, F)) q y := hb.prodMk hp
  have dq : mfderiv IY (I.prod 𝓘(𝕜, F)) q y =
      (mfderiv IY I base y).prod (mfderiv IY 𝓘(𝕜, F) p y) :=
    mfderiv_prodMk hb hp
  have hnear : (fun z ↦ J (σ z).proj (σ z).2) =ᶠ[𝓝 y] H ∘ q := by
    filter_upwards [hb.continuousAt (e.open_baseSet.mem_nhds he)] with z hz
    change J (σ z).proj (σ z).2 =
      J (σ z).proj (e.symmL 𝕜 (σ z).proj ((e (TotalSpace.mk' F (σ z).proj (σ z).2)).2))
    rw [e.symmL_apply hz, e.symm_apply_apply_mk hz]
  ext w
  calc
    mvfderiv IY (fun z ↦ J (σ z).proj (σ z).2) y w = mvfderiv IY (H ∘ q) y w :=
      DFunLike.congr_fun (hnear.mfderiv_eq (I := IY) (I' := 𝓘(𝕜, Z))) w
    _ = mvfderiv (I.prod 𝓘(𝕜, F)) H (q y) (mfderiv IY (I.prod 𝓘(𝕜, F)) q y w) :=
      mvfderiv_comp_apply y hHq hq w
    _ = L ((mfderiv IY (I.prod 𝓘(𝕜, F)) q y w).2) := dH _
    _ = (J x) (e.symmL 𝕜 x (mvfderiv IY p y w)) := by
      rw [dq]
      rfl

theorem mvfderiv_bundleMap_apply_at_section_zero
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e]
    (J : (b : B) → E b →L[𝕜] Z) (s : (b : B) → E b) {x : B}
    (he : x ∈ e.baseSet) (h0 : s x = 0)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x)
    (hJ : MDifferentiableAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, Z)
      (fun z : TotalSpace F E ↦ J z.proj z.2) (TotalSpace.mk' F x (0 : E x))) :
    mvfderiv I (fun b ↦ J b (s b)) x =
      (J x).comp ((e.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x)) := by
  exact mvfderiv_bundleMap_apply_at_param_zero (I := I) (IY := I) e J
    (fun b ↦ TotalSpace.mk' F b (s b)) (y := x) he h0 hs hJ

#print axioms mvfderiv_bundleMap_apply_at_section_zero

end CriticalEmbedding.NewBatch10
