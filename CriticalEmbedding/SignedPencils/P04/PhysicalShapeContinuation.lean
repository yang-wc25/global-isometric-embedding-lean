import CriticalEmbedding.Foundations.Phase1.MetricProjection
import CriticalEmbedding.SignedPencils.P02.SingularAdjoint
import CriticalEmbedding.SignedPencils.P04.ActualCubicShapeDerivative
import CriticalEmbedding.SignedPencils.P04.SmoothImplicitPatch
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # Continuation of an ordinary mark when the entire shape changes

The moving kernel of the shape is first graphed over the original stress
kernel. The pulled mixed pencil therefore has fixed source and target.
Four genuine angular pivot variables then solve its ordinary Schur block.
Both kernel graphs use the same current physical shape and angular label.
-/

noncomputable section
open Module Filter Topology Set GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

variable {Y V H P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem pivot_pair_smooth {A Y P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (R : A →L[ℝ] P) :
    ContDiff ℝ ∞ (fun z : Y × A => (z.1,R z.2)) :=
  contDiff_fst.prodMk (ContDiff.comp (f := (Prod.snd : Y × A → A)) (g := (R : A → P))
    R.contDiff contDiff_snd)

private abbrev pivotIdentityDerivative {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → A) : Prop := HasFDerivAt f (ContinuousLinearMap.id ℝ A) 0

private theorem pivot_right_derivative {A P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P → A) (D : P →L[ℝ] A) (R : A →ₗ[ℝ] P)
    (deriv : HasFDerivAt g D 0) (right : ∀ a,D (R a)=a) :
    HasFDerivAt (fun a => g (R a)) (ContinuousLinearMap.id ℝ A) 0 := by
  let L : A →L[ℝ] P := R.toContinuousLinearMap
  have dg : HasFDerivAt g D (L 0) := by simpa only [map_zero] using deriv
  have h := HasFDerivAt.comp (f := fun a : A => L a) (g := g) (0:A) dg L.hasFDerivAt
  have idn : D.comp L=ContinuousLinearMap.id ℝ A := ContinuousLinearMap.ext right
  rw [idn] at h
  exact h

/-- Solve the actual normal coordinates while the rest of the data varies.
At an ordinary square pencil the solved space is the four-dimensional
space of maps from its two-dimensional kernel to its two-dimensional
cokernel. The angular right inverse is obtained from the given normal. -/
theorem exists_ordinary_angular_pivot (B : V →L[ℝ] H) (D : P →L[ℝ] (V →L[ℝ] H))
    (F : Y × P → V →L[ℝ] H) (y₀ : Y)
    (hF : ∀ᶠ z in 𝓝 (y₀,0), ContDiffAt ℝ ∞ F z)
    (hbase : ∀ p, F (y₀,p) = B + D p)
    (honto : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ p : Y → P, p y₀ = 0 ∧ ∀ᶠ y in 𝓝 y₀,
      let A := F (y,p y)
      ContDiffAt ℝ ∞ p y ∧ ContDiffAt ℝ ∞ (fun w => F (w,p w)) y ∧
        (rankQBlockA B A).IsInvertible ∧ rankQSchur B A = 0 ∧
        finrank ℝ A.ker = finrank ℝ B.ker := by
  let T := (rankQNormalBlock B).comp D
  obtain ⟨R,hR⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr honto)
  let V₀ := B.ker →L[ℝ] B.rangeᗮ
  let pair := fun z : Y × V₀ => (z.1,R z.2)
  let K := fun z : Y × V₀ => rankQSchur B (F (pair z))
  have hpair : ContDiff ℝ ∞ pair := pivot_pair_smooth (Y := Y) (A := V₀) R
  have hp₀ : pair (y₀,0) = (y₀,0) := by simp [pair]
  have hbase₀ : F (y₀,0) = B := by simp [hbase]
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have ht : Tendsto pair (𝓝 ((y₀,0):Y × V₀)) (𝓝 (y₀,0)) := by
    simpa only [hp₀] using (hpair.continuous.continuousAt (x := (y₀,(0:V₀)))).tendsto
  have hmodel : Tendsto (F ∘ pair) (𝓝 ((y₀,0):Y × V₀)) (𝓝 B) := by
    simpa only [hbase₀] using hF.self_of_nhds.continuousAt.tendsto.comp ht
  have hpivot := (((rankQBlockA_contDiff B).continuous.continuousAt (x := B)).tendsto.comp hmodel).eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have hK : ∀ᶠ z in 𝓝 ((y₀,0):Y × V₀), ContDiffAt ℝ ∞ K z := by
    filter_upwards [hpivot,ht.eventually hF] with z hz hf
    exact (rankQSchur_contDiffAt B _ hz).comp z (hf.comp z hpair.contDiffAt)
  have hK₀ : K (y₀,0) = 0 := by simp [K,hp₀,hbase₀]
  have hvert : pivotIdentityDerivative (A := V₀) (fun v => K (y₀,v)) := by
    have hd : HasFDerivAt (fun p : P => rankQSchur B (B+D p)) T 0 :=
      rankQSchur_hasFDerivAt_add_packet B D
    have right (v : V₀) : T (R v)=v := DFunLike.congr_fun hR v
    have pulled := pivot_right_derivative (A := V₀) (P := P)
      (fun p : P => rankQSchur B (B+D p)) T R.toLinearMap hd right
    simpa only [pivotIdentityDerivative,K,pair,hbase] using! pulled
  have hinr : HasFDerivAt (fun v : V₀ => (y₀,v)) (ContinuousLinearMap.inr ℝ Y V₀) 0 :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) y₀ (0:V₀)
  have hiv : (fderiv ℝ K ((y₀,0):Y × V₀) ∘L ContinuousLinearMap.inr ℝ Y V₀).IsInvertible := by
    have hd := (hK.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp 0 hinr
    rw [hd.unique hvert]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let g := hK.self_of_nhds.implicitFunction (by simp) hiv
  have hg₀ : g y₀ = 0 := hK.self_of_nhds.implicitFunction_apply_self (by simp) hiv
  have hg : ContDiffAt ℝ ∞ g y₀ := hK.self_of_nhds.contDiffAt_implicitFunction (by simp) hiv
  have hroot : ∀ᶠ y in 𝓝 y₀, K (y,g y) = 0 := by
    simpa only [hK₀] using hK.self_of_nhds.eventually_apply_implicitFunction (by simp) hiv
  have hgs : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y :=
    smoothNear_implicit_branch K g y₀ (by simpa only [hg₀] using hK) hg
      (by simpa only [hg₀] using hiv) hroot
  have hgraph : Tendsto (fun y => (y,g y)) (𝓝 y₀) (𝓝 ((y₀,0):Y × V₀)) := by
    simpa only [hg₀,id_eq] using! (continuousAt_id.prodMk hg.continuousAt).tendsto
  refine ⟨R ∘ g,by simp [hg₀],?_⟩
  filter_upwards [hgs,hroot,hgraph.eventually hpivot,(ht.comp hgraph).eventually hF] with y hy hzero hpi hfy
  let A := F (y,R (g y))
  have hcor := (rankQSchurKernelEquiv B A hpi).finrank_eq.symm
  change rankQSchur B A = 0 at hzero
  rw [hzero] at hcor
  have dim : finrank ℝ A.ker=finrank ℝ B.ker := by
    calc
      _ = finrank ℝ ((0 : B.ker →ₗ[ℝ] B.rangeᗮ).ker) := hcor
      _ = _ := by rw [LinearMap.ker_zero,finrank_top]
  have graphSmooth : ContDiffAt ℝ ∞ (fun w : Y => (w,g w)) y := contDiffAt_id.prodMk hy
  have fullPair : ContDiffAt ℝ ∞ (fun w : Y => pair (w,g w)) y :=
    ContDiffAt.comp (f := fun w : Y => (w,g w)) (g := pair) y hpair.contDiffAt graphSmooth
  have selected : ContDiffAt ℝ ∞ (R ∘ g) y := fullPair.snd
  have composed : ContDiffAt ℝ ∞ (fun w : Y => F (w,R (g w))) y :=
    ContDiffAt.comp (f := fun w : Y => pair (w,g w)) (g := F) y hfy fullPair
  exact ⟨selected,composed,hpi,hzero,dim⟩

variable {S N : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

/-- When the original shape is onto, its Schur kernel graph takes the
whole reference kernel bijectively onto the current true kernel. -/
theorem shape_kernel_graph_range (C₀ C : S →L[ℝ] N) (h₀ : Function.Surjective C₀)
    (hp : (rankQBlockA C₀ C).IsInvertible) :
    (rankQKernelGraph C₀ C).range = C.ker := by
  have hn : C₀.rangeᗮ = ⊥ := by simp [show C₀.range = ⊤ from LinearMap.range_eq_top.mpr h₀]
  apply le_antisymm
  · rintro _ ⟨k,rfl⟩
    apply (rankQKernelGraph_mem_ker_iff C₀ C hp k).mpr
    apply Subtype.ext
    let z := rankQSchur C₀ C k
    have mem : (z : N) ∈ (⊥ : Submodule ℝ N) := hn.le z.property
    change (z : N) = 0
    simpa using mem
  · intro x hx
    exact ⟨rankQKernelProjection C₀ x,rankQKernelGraph_projection_of_mem_ker C₀ C hp x hx⟩

/-- The angular mixed contraction on the whole stress fiber before a moving
kernel is inserted. -/
def ambientMixedAngularPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] StrongDual ℝ S) :=
  (ContinuousLinearMap.precomp (StrongDual ℝ S) (contractionKernelCovectorOperator j.toLinearMap)).comp
    (ContinuousLinearMap.compL ℝ S V ℝ)

/-- Extend the actual mixed pencil from the current stress kernel to the fixed ambient dual
by orthogonal projection. -/
def projectedMixedStressPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) : StrongDual ℝ V →L[ℝ] StrongDual ℝ S :=
  ((ContinuousLinearMap.compL ℝ S S ℝ).flip C.ker.starProjection).comp (ambientMixedAngularPencil j ξ)

theorem projectedMixedStressPencil_eq_extend (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (ξ β : StrongDual ℝ V) :
    projectedMixedStressPencil j C ξ β = (mixedStressPencil j C ξ β).comp C.ker.orthogonalProjectionOnto := by
  ext σ
  rfl

theorem projectedMixedStressPencil_read (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (ξ β : StrongDual ℝ V) (q : C.ker) :
    projectedMixedStressPencil j C ξ β (q : S) = mixedStressPencil j C ξ β q := by
  rw [projectedMixedStressPencil_eq_extend, ContinuousLinearMap.comp_apply,
    C.ker.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Extending a residual on the true kernel preserves its operator norm. -/
theorem norm_extend_shapeKernelCovector (C : S →L[ℝ] N) (f : StrongDual ℝ C.ker) :
    ‖f.comp C.ker.orthogonalProjectionOnto‖ = ‖f‖ := by
  apply le_antisymm
  · exact (f.opNorm_comp_le _).trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left C.ker.orthogonalProjectionOnto_norm_le (norm_nonneg f))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro q
    rw [← Submodule.norm_coe q]
    simpa only [ContinuousLinearMap.comp_apply, C.ker.orthogonalProjectionOnto_mem_subspace_eq_self]
      using (f.comp C.ker.orthogonalProjectionOnto).le_opNorm (q : S)

theorem projectedMixedStressPencil_ker (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) : (projectedMixedStressPencil j C ξ).ker = (mixedStressPencil j C ξ).ker := by
  ext β
  change projectedMixedStressPencil j C ξ β = 0 ↔ mixedStressPencil j C ξ β = 0
  constructor
  · intro h
    ext q
    simpa only [projectedMixedStressPencil_read, ContinuousLinearMap.zero_apply] using
      DFunLike.congr_fun h (q : S)
  · intro h
    simp [projectedMixedStressPencil_eq_extend, h]

theorem projectedMixedStressPencil_finrank_range (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) :
    finrank ℝ (projectedMixedStressPencil j C ξ).range = finrank ℝ (mixedStressPencil j C ξ).range := by
  have he : finrank ℝ (projectedMixedStressPencil j C ξ).range +
      finrank ℝ (projectedMixedStressPencil j C ξ).ker = finrank ℝ (StrongDual ℝ V) :=
    (projectedMixedStressPencil j C ξ).toLinearMap.finrank_range_add_finrank_ker
  have hm := (mixedStressPencil j C ξ).finrank_range_add_finrank_ker
  rw [projectedMixedStressPencil_ker] at he
  omega

theorem extend_mem_projectedMixedStressPencil_range_iff (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C : S →L[ℝ] N) (ξ : StrongDual ℝ V) (f : StrongDual ℝ C.ker) :
    f.comp C.ker.orthogonalProjectionOnto ∈ (projectedMixedStressPencil j C ξ).range ↔
      f ∈ (mixedStressPencil j C ξ).range := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, ?_⟩
    change projectedMixedStressPencil j C ξ β = f.comp C.ker.orthogonalProjectionOnto at hβ
    with_unfolding_all change mixedStressPencil j C ξ β = f
    apply ContinuousLinearMap.ext
    intro q
    calc
      mixedStressPencil j C ξ β q = projectedMixedStressPencil j C ξ β (q : S) :=
        (projectedMixedStressPencil_read j C ξ β q).symm
      _ = (f.comp C.ker.orthogonalProjectionOnto) (q : S) := DFunLike.congr_fun hβ (q : S)
      _ = f q := by rw [ContinuousLinearMap.comp_apply, C.ker.orthogonalProjectionOnto_mem_subspace_eq_self]
  · rintro ⟨β, rfl⟩
    exact ⟨β, projectedMixedStressPencil_eq_extend j C ξ β⟩

/-- The fixed ambient representative depends continuously on the actual row and angle
throughout the full-row-rank locus. -/
theorem projectedMixedStressPencil_continuousOn (j : S ≃ₗ[ℝ] SymmetricSquare V) :
    ContinuousOn (fun z : (S →L[ℝ] N) × StrongDual ℝ V => projectedMixedStressPencil j z.1 z.2)
      {z | Function.Surjective z.1} := by
  let Ω : Set ((S →L[ℝ] N) × StrongDual ℝ V) := {z | Function.Surjective z.1}
  let e := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have reg : ContDiffOn ℝ ∞ (fun z => metricKernelProjection e z.1) Ω :=
    contDiffOn_metricKernelProjection (fun _ => e) Prod.fst contDiffOn_const contDiffOn_fst
      (fun _ _ u hu => real_inner_self_pos.mpr hu) (fun _ hz => hz)
  have proj : ContinuousOn (fun z => z.1.ker.starProjection) Ω :=
    reg.continuousOn.congr fun z hz => (metricKernelProjection_eq_starProjection e
      (fun _ _ => rfl) z.1 hz).symm
  have pull := (ContinuousLinearMap.compL ℝ S S ℝ).flip.continuous.comp_continuousOn proj
  exact pull.clm_comp ((ambientMixedAngularPencil j).continuous.comp continuous_snd).continuousOn

section UniformMixedSection

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- For a fixed positive metric, all row derivatives of the weighted kernel projection
through the specified order admit one bound on a compact set of surjective rows. -/
theorem exists_uniform_metricKernelProjection_row_jet_bound
    (met : S ≃L[ℝ] StrongDual ℝ S) (hmet : ∀ u : S, u ≠ 0 → 0 < met u u)
    {K : Set (S →L[ℝ] N)} (hK : IsCompact K) (onto : ∀ C ∈ K, Function.Surjective C)
    (r : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ k ≤ r, ∀ C ∈ K,
      ‖iteratedFDeriv ℝ k (fun B : S →L[ℝ] N => metricKernelProjection met B) C‖ ≤ P := by
  let Ω : Set (S →L[ℝ] N) := {B | Function.Surjective B}
  let proj := fun B : S →L[ℝ] N => metricKernelProjection met B
  have openΩ : IsOpen Ω := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have smooth : ContDiffOn ℝ ∞ proj Ω := contDiffOn_metricKernelProjection
    (fun _ : S →L[ℝ] N => met) id contDiffOn_const contDiffOn_id (fun _ _ => hmet) (fun _ h => h)
  have each (k : ℕ) : ∃ b : ℝ, ∀ C ∈ K, ‖iteratedFDeriv ℝ k proj C‖ ≤ b := by
    apply hK.exists_bound_of_continuousOn
    intro C hC
    exact ((smooth.contDiffAt (openΩ.mem_nhds (onto C hC))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  choose b hb using each
  obtain ⟨p, hp⟩ := (Set.finite_range (fun i : Fin (r+1) => b i.val)).bddAbove
  refine ⟨max 1 p, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro k hk C hC
  have hkp : b k ≤ p := hp ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  exact (hb k C hC).trans (hkp.trans (le_max_right _ _))

/-- Bounds on a row and one of its right inverses suffice to bound every specified
row derivative of the kernel projection for the chosen metric. -/
theorem exists_uniform_metricKernelProjection_jets_of_bounded_rightInverses
    (met : S ≃L[ℝ] StrongDual ℝ S) (hmet : ∀ u : S, u ≠ 0 → 0 < met u u)
    (M R : ℝ) (r : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ (C : S →L[ℝ] N) (U : N →L[ℝ] S),
      ‖C‖ ≤ M → ‖U‖ ≤ R → C.comp U = ContinuousLinearMap.id ℝ N →
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun B : S →L[ℝ] N => metricKernelProjection met B) C‖ ≤ P := by
  obtain ⟨K, hK, onto, mem⟩ :=
    CriticalEmbedding.SignedPencils.P02.exists_compact_surjective_set_of_bounded_rightInverses
      (E := S) (F := N) M R
  obtain ⟨P, hP, bound⟩ := exists_uniform_metricKernelProjection_row_jet_bound met hmet hK onto r
  exact ⟨P, hP, fun C U hC hU hCU k hk => bound k hk C (mem C U hC hU hCU)⟩

/-- A smooth family of positive metrics and a compact set of surjective rows admit
one bound for the joint derivatives of the weighted projection through order `r`. -/
theorem exists_uniform_metricKernelProjection_joint_jet_bound
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (met : Y → S ≃L[ℝ] StrongDual ℝ S) {U H : Set Y} (hU : IsOpen U)
    (regular : ContDiffOn ℝ ∞ (fun y => (met y).toContinuousLinearMap) U)
    (positive : ∀ y ∈ U, ∀ v : S, v ≠ 0 → 0 < met y v v)
    (hH : IsCompact H) (inside : H ⊆ U)
    {K : Set (S →L[ℝ] N)} (hK : IsCompact K) (onto : ∀ C ∈ K, Function.Surjective C)
    (r : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ k ≤ r, ∀ y ∈ H, ∀ C ∈ K,
      ‖iteratedFDeriv ℝ k
        (fun z : Y × (S →L[ℝ] N) => metricKernelProjection (met z.1) z.2) (y,C)‖ ≤ P := by
  let rows : Set (S →L[ℝ] N) := {C | Function.Surjective C}
  let proj := fun z : Y × (S →L[ℝ] N) => metricKernelProjection (met z.1) z.2
  have openRows : IsOpen rows := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have smooth : ContDiffOn ℝ ∞ proj (U ×ˢ rows) :=
    contDiffOn_metricKernelProjection (fun z : Y × (S →L[ℝ] N) => met z.1) Prod.snd
      (regular.comp contDiffOn_fst (fun _ hz => hz.1)) contDiffOn_snd
      (fun z hz => positive z.1 hz.1) (fun _ hz => hz.2)
  have each (k : ℕ) : ∃ b : ℝ, ∀ z ∈ H ×ˢ K, ‖iteratedFDeriv ℝ k proj z‖ ≤ b := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k proj) (H ×ˢ K) := by
      intro z hz
      have hz' : z ∈ U ×ˢ rows := ⟨inside hz.1, onto z.2 hz.2⟩
      exact ((smooth.contDiffAt ((hU.prod openRows).mem_nhds hz')).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    have hnorm : ContinuousOn (fun z => ‖iteratedFDeriv ℝ k proj z‖) (H ×ˢ K) := by
      with_unfolding_all
        exact ContinuousOn.norm (f := iteratedFDeriv ℝ k proj) (s := H ×ˢ K) hc
    obtain ⟨b, hb⟩ := (hH.prod hK).bddAbove_image
      (f := fun z => ‖iteratedFDeriv ℝ k proj z‖) hnorm
    exact ⟨b, fun z hz => hb ⟨z, hz, rfl⟩⟩
  choose b hb using each
  obtain ⟨p, hp⟩ := (Set.finite_range (fun i : Fin (r+1) => b i.val)).bddAbove
  refine ⟨max 1 p, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro k hk y hy C hC
  have hkp : b k ≤ p := hp ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  exact (hb k (y,C) ⟨hy,hC⟩).trans (hkp.trans (le_max_right _ _))

private abbrev rieszDualInnerProduct (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] : InnerProductSpace ℝ (StrongDual ℝ D) := by
  let e : StrongDual ℝ D ≃ₗᵢ[ℝ] D := (InnerProductSpace.toDual ℝ D).symm
  exact { toNormedSpace := inferInstance
          inner x y := inner ℝ (e x) (e y)
          norm_sq_eq_re_inner x := by
            simpa only [e.norm_map] using (norm_sq_eq_re_inner (𝕜 := ℝ) (e x))
          conj_inner_symm x y := inner_conj_symm (e x) (e y)
          add_left x y z := by rw [map_add, inner_add_left]
          smul_left x y r := by rw [map_smul, inner_smul_left] }

private theorem opNorm_comp_norm_preserving_le {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (U : F →L[ℝ] G) (J : D →L[ℝ] F)
    (hJ : ∀ f, ‖J f‖ = ‖f‖) :
    ContinuousLinearMap.opNorm (E := D) (F := G) (σ₁₂ := RingHom.id ℝ) (U.comp J) ≤
      ContinuousLinearMap.opNorm (E := F) (F := G) (σ₁₂ := RingHom.id ℝ) U := by
  change ‖U.comp J‖ ≤ ‖U‖
  exact (U.comp J).opNorm_le_bound (norm_nonneg U) fun f => by
    change ‖U (J f)‖ ≤ ‖U‖ * ‖f‖
    simpa only [hJ f] using U.le_opNorm (J f)

private def shapeKernelCovectorExtension (C : S →L[ℝ] N) :
    StrongDual ℝ C.ker →L[ℝ] StrongDual ℝ S :=
  (ContinuousLinearMap.compL ℝ S C.ker ℝ).flip C.ker.orthogonalProjectionOnto

private theorem section_comp_shapeKernelCovectorExtension_le {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (C : S →L[ℝ] N)
    (U : StrongDual ℝ S →L[ℝ] StrongDual ℝ W) :
    ContinuousLinearMap.opNorm (E := StrongDual ℝ C.ker) (F := StrongDual ℝ W)
      (σ₁₂ := RingHom.id ℝ) (U.comp (shapeKernelCovectorExtension C)) ≤
    ContinuousLinearMap.opNorm (E := StrongDual ℝ S) (F := StrongDual ℝ W)
      (σ₁₂ := RingHom.id ℝ) U := by
  apply opNorm_comp_norm_preserving_le (D := StrongDual ℝ C.ker) (F := StrongDual ℝ S)
    (G := StrongDual ℝ W) U (shapeKernelCovectorExtension C)
  intro f
  change ‖f.comp C.ker.orthogonalProjectionOnto‖ = ‖f‖
  exact norm_extend_shapeKernelCovector C f

private def dualRangeSection {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (A : StrongDual ℝ W →L[ℝ] StrongDual ℝ S) :
    StrongDual ℝ S →L[ℝ] StrongDual ℝ W := by
  letI := rieszDualInnerProduct W
  letI := rieszDualInnerProduct S
  exact CriticalEmbedding.SignedPencils.P02.orthogonalRangeSection A.toLinearMap

private theorem dualRangeSection_smul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (A : StrongDual ℝ W →L[ℝ] StrongDual ℝ S) {a : ℝ} (ha : a ≠ 0) :
    dualRangeSection (a • A) = a⁻¹ • dualRangeSection A := by
  letI := rieszDualInnerProduct W
  letI := rieszDualInnerProduct S
  exact CriticalEmbedding.SignedPencils.P02.orthogonalRangeSection_smul A.toLinearMap ha

private theorem apply_dualRangeSection {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (A : StrongDual ℝ W →L[ℝ] StrongDual ℝ S)
    (f : StrongDual ℝ S) (hf : f ∈ A.range) : A (dualRangeSection A f) = f := by
  letI := rieszDualInnerProduct W
  letI := rieszDualInnerProduct S
  exact (CriticalEmbedding.SignedPencils.P02.apply_orthogonalRangeSection A.toLinearMap f).trans
    (A.toLinearMap.range.starProjection_eq_self_iff.mpr hf)

private theorem uniform_dualRangeSection_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (A : X → StrongDual ℝ W →L[ℝ] StrongDual ℝ S)
    (hA : ContinuousOn A K) {r : ℕ} (hr : ∀ x ∈ K, finrank ℝ (A x).toLinearMap.range = r) :
    ∃ p : ℝ, 0 < p ∧ ∀ x ∈ K, ContinuousLinearMap.opNorm
      (E := StrongDual ℝ S) (F := StrongDual ℝ W) (σ₁₂ := RingHom.id ℝ) (dualRangeSection (A x)) ≤ p := by
  letI := rieszDualInnerProduct W
  letI := rieszDualInnerProduct S
  obtain ⟨p, hp, bound⟩ :=
    CriticalEmbedding.SignedPencils.P02.exists_uniform_orthogonalRangeSection_bound_of_constant_rank hK A hA hr
  refine ⟨p, hp, ?_⟩
  intro x hx
  exact bound x hx

/-- Extend the residual from the stress kernel and take the orthogonal section of the
actual projected pencil. The row and the angle determine this operator. -/
def mixedStressRangeSection {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (j : S ≃ₗ[ℝ] SymmetricSquare W) (C : S →L[ℝ] N)
    (ξ : StrongDual ℝ W) : StrongDual ℝ C.ker →L[ℝ] StrongDual ℝ W :=
  (dualRangeSection (projectedMixedStressPencil j C ξ)).comp (shapeKernelCovectorExtension C)

/-- A nonzero real rescaling of the physical frequency rescales the fixed section
by its reciprocal, on the same stress kernel. -/
theorem mixedStressRangeSection_smul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (j : S ≃ₗ[ℝ] SymmetricSquare W) (C : S →L[ℝ] N)
    (ξ : StrongDual ℝ W) {a : ℝ} (ha : a ≠ 0) :
    mixedStressRangeSection j C (a • ξ) = a⁻¹ • mixedStressRangeSection j C ξ := by
  have pencil : projectedMixedStressPencil j C (a • ξ) = a • projectedMixedStressPencil j C ξ := by
    unfold projectedMixedStressPencil
    rw [(ambientMixedAngularPencil j).map_smul a ξ] <;> exact ContinuousLinearMap.comp_smul _ _ _
  unfold mixedStressRangeSection
  rw [pencil, dualRangeSection_smul (projectedMixedStressPencil j C ξ) ha] <;> rfl

theorem apply_mixedStressRangeSection {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (j : S ≃ₗ[ℝ] SymmetricSquare W) (C : S →L[ℝ] N)
    (ξ : StrongDual ℝ W) (f : StrongDual ℝ C.ker) (hf : f ∈ (mixedStressPencil j C ξ).range) :
    mixedStressPencil j C ξ (mixedStressRangeSection j C ξ f) = f := by
  have mem : shapeKernelCovectorExtension C f ∈ (projectedMixedStressPencil j C ξ).range :=
    (extend_mem_projectedMixedStressPencil_range_iff j C ξ f).mpr hf
  have hb := apply_dualRangeSection (W := W) (S := S) (projectedMixedStressPencil j C ξ) _ mem
  change projectedMixedStressPencil j C ξ (mixedStressRangeSection j C ξ f) =
    f.comp C.ker.orthogonalProjectionOnto at hb
  ext q
  simpa only [projectedMixedStressPencil_read, ContinuousLinearMap.comp_apply,
    C.ker.orthogonalProjectionOnto_mem_subspace_eq_self] using DFunLike.congr_fun hb (q : S)

/-- The fixed sections of the actual pencils have one norm bound on a compact
family of surjective rows and angles of constant corank. -/
theorem exists_uniform_mixedStressRangeSection_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (C : X → S →L[ℝ] N) (ξ : X → StrongDual ℝ W) (hC : ContinuousOn C K)
    (hξ : ContinuousOn ξ K) (onto : ∀ x ∈ K, Function.Surjective (C x)) {k : ℕ}
    (hker : ∀ x ∈ K, finrank ℝ (mixedStressPencil j (C x) (ξ x)).ker = k) :
    ∃ price : ℝ, 0 < price ∧ ∀ x ∈ K, ContinuousLinearMap.opNorm
      (E := StrongDual ℝ (C x).ker) (F := StrongDual ℝ W) (σ₁₂ := RingHom.id ℝ)
        (mixedStressRangeSection j (C x) (ξ x)) ≤ price := by
  let Ω : Set ((S →L[ℝ] N) × StrongDual ℝ W) := {z | Function.Surjective z.1}
  let θ : X → (S →L[ℝ] N) × StrongDual ℝ W := fun x => (C x, ξ x)
  let B : ((S →L[ℝ] N) × StrongDual ℝ W) → StrongDual ℝ W →L[ℝ] StrongDual ℝ S :=
    fun z => projectedMixedStressPencil j z.1 z.2
  let A : X → StrongDual ℝ W →L[ℝ] StrongDual ℝ S := B ∘ θ
  have hθ : ContinuousOn θ K := hC.prodMk hξ
  have maps : MapsTo θ K Ω := fun x hx => onto x hx
  have hB : ContinuousOn B Ω := projectedMixedStressPencil_continuousOn (N := N) j
  have hA : ContinuousOn A K := hB.comp hθ maps
  have hrank (x : X) (hx : x ∈ K) :
      finrank ℝ (A x).toLinearMap.range = finrank ℝ (StrongDual ℝ W) - k := by
    change finrank ℝ (projectedMixedStressPencil j (C x) (ξ x)).range = _
    rw [projectedMixedStressPencil_finrank_range]
    have h := (mixedStressPencil j (C x) (ξ x)).finrank_range_add_finrank_ker
    rw [hker x hx] at h
    omega
  obtain ⟨price, hp, bound⟩ := uniform_dualRangeSection_bound (S := S) (W := W) hK A hA hrank
  refine ⟨price, hp, ?_⟩
  intro x hx
  exact (section_comp_shapeKernelCovectorExtension_le (W := W) (C x) (dualRangeSection (A x))).trans
    (bound x hx)

/-- One norm bound for sections of the actual moving-kernel pencil on a compact
family of surjective rows and angles of constant corank. -/
theorem exists_uniform_mixedStressPencil_section {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (C : X → S →L[ℝ] N) (ξ : X → StrongDual ℝ W) (hC : ContinuousOn C K)
    (hξ : ContinuousOn ξ K) (onto : ∀ x ∈ K, Function.Surjective (C x)) {k : ℕ}
    (hker : ∀ x ∈ K, finrank ℝ (mixedStressPencil j (C x) (ξ x)).ker = k) :
    ∃ price : ℝ, 0 < price ∧ ∃ T : (x : X) → StrongDual ℝ (C x).ker →L[ℝ] StrongDual ℝ W,
      ∀ x ∈ K, (∀ f ∈ (mixedStressPencil j (C x) (ξ x)).range,
        mixedStressPencil j (C x) (ξ x) (T x f) = f) ∧
        ContinuousLinearMap.opNorm (E := StrongDual ℝ (C x).ker) (F := StrongDual ℝ W)
          (σ₁₂ := RingHom.id ℝ) (T x) ≤ price := by
  obtain ⟨price, hp, bound⟩ := exists_uniform_mixedStressRangeSection_bound hK j C ξ hC hξ onto hker
  exact ⟨price, hp, fun x => mixedStressRangeSection j (C x) (ξ x),
    fun x hx => ⟨apply_mixedStressRangeSection j (C x) (ξ x), bound x hx⟩⟩

/-- Postcomposition by a fixed operator costs its norm at each Schwartz seminorm, with
the same weight and the same derivative order on both sides. -/
theorem schwartz_seminorm_postcompCLM_le {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) (f : SchwartzMap D F)
    (k n : ℕ) : SchwartzMap.seminorm ℝ k n (SchwartzMap.postcompCLM T f) ≤
      ‖T‖ * SchwartzMap.seminorm ℝ k n f := by
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (mul_nonneg (norm_nonneg T) (apply_nonneg _ _))
  intro y
  change ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (T ∘ (f : D → F)) y‖ ≤ _
  rw [T.iteratedFDeriv_comp_left (f := (f : D → F)) (x := y) (f.contDiffAt ⊤)
    (by simp : (n : ℕ∞ω) ≤ ∞)]
  calc
    _ ≤ ‖y‖ ^ k * (‖T‖ * ‖iteratedFDeriv ℝ n f y‖) :=
      mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _)
        (pow_nonneg (norm_nonneg y) k)
    _ = ‖T‖ * (‖y‖ ^ k * ‖iteratedFDeriv ℝ n f y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k n f y) (norm_nonneg T)

private theorem harmonic_postcomp_seminorm_bounds {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) {price : ℝ}
    (bound : ContinuousLinearMap.opNorm (E := F) (F := G) (σ₁₂ := RingHom.id ℝ) T ≤ price)
    (m : ℝ) (er ei : SchwartzMap D F) :
    ∀ k n : ℕ,
      SchwartzMap.seminorm ℝ k n (m⁻¹ • SchwartzMap.postcompCLM T ei) ≤
        |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n ei ∧
      SchwartzMap.seminorm ℝ k n ((-m⁻¹) • SchwartzMap.postcompCLM T er) ≤
        |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n er := by
  intro k n
  have estimate (c : ℝ) (f : SchwartzMap D F) :
      SchwartzMap.seminorm ℝ k n (c • SchwartzMap.postcompCLM T f) ≤
        ‖c‖ * price * SchwartzMap.seminorm ℝ k n f := by
    rw [map_smul_eq_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
    exact (schwartz_seminorm_postcompCLM_le T f k n).trans
      (mul_le_mul_of_nonneg_right bound (apply_nonneg _ _))
  have hn : ‖m⁻¹‖ = |m|⁻¹ := by rw [norm_inv, Real.norm_eq_abs]
  have hneg : ‖-m⁻¹‖ = |m|⁻¹ := (norm_neg _).trans hn
  exact ⟨by simpa only [hn] using estimate m⁻¹ ei,
    by simpa only [hneg] using estimate (-m⁻¹) er⟩

private theorem harmonic_section_schwartz_estimates {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (M : G →ₗ[ℝ] F) (T : F →L[ℝ] G)
    {price : ℝ} (bound : ContinuousLinearMap.opNorm (E := F) (F := G) (σ₁₂ := RingHom.id ℝ) T ≤ price)
    {m : ℝ} (hm : m ≠ 0) (er ei : SchwartzMap D F)
    (hr : ∀ y, M (T (er y)) = er y) (hi : ∀ y, M (T (ei y)) = ei y) :
    let post := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := D) T
    let a := m⁻¹ • post ei
    let b := (-m⁻¹) • post er
    (∀ y, (-m) • M (b y) = er y ∧ m • M (a y) = ei y) ∧ ∀ k n : ℕ,
      SchwartzMap.seminorm ℝ k n a ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n ei ∧
      SchwartzMap.seminorm ℝ k n b ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n er := by
  intro post a b
  constructor
  · intro y
    constructor
    · change (-m) • M ((-m⁻¹) • T (er y)) = er y
      rw [map_smul, smul_smul, neg_mul_neg, mul_inv_cancel₀ hm, one_smul, hr y]
    · change m • M (m⁻¹ • T (ei y)) = ei y
      rw [map_smul, smul_smul, mul_inv_cancel₀ hm, one_smul, hi y]
  · exact harmonic_postcomp_seminorm_bounds T bound m er ei

private theorem dual_harmonic_section_estimates {D K W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : StrongDual ℝ W →ₗ[ℝ] StrongDual ℝ K) (T : StrongDual ℝ K →L[ℝ] StrongDual ℝ W)
    {price : ℝ} (bound : ContinuousLinearMap.opNorm (E := StrongDual ℝ K)
      (F := StrongDual ℝ W) (σ₁₂ := RingHom.id ℝ) T ≤ price) {m : ℝ} (hm : m ≠ 0)
    (er ei : SchwartzMap D (StrongDual ℝ K))
    (hr : ∀ y, M (T (er y)) = er y) (hi : ∀ y, M (T (ei y)) = ei y) :
    let post := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := D) (F := StrongDual ℝ K)
      (G := StrongDual ℝ W) (by with_unfolding_all exact T)
    let a := m⁻¹ • post ei
    let b := (-m⁻¹) • post er
    (∀ y, (-m) • M (b y) = er y ∧ m • M (a y) = ei y) ∧ ∀ k n : ℕ,
      SchwartzMap.seminorm ℝ k n a ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n ei ∧
      SchwartzMap.seminorm ℝ k n b ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n er := by
  exact harmonic_section_schwartz_estimates (D := D) (F := StrongDual ℝ K) (G := StrongDual ℝ W)
    (by with_unfolding_all exact M) (by with_unfolding_all exact T) (price := price)
    (by with_unfolding_all exact bound) hm er ei hr hi

/-- The fixed section solves the two original compatible residuals at a nonzero harmonic.
Every Schwartz seminorm of the resulting amplitudes uses the same section bound. -/
theorem mixedStressPencil_schwartz_section_estimates (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C : S →L[ℝ] N) (ξ : StrongDual ℝ V) (T : StrongDual ℝ C.ker →L[ℝ] StrongDual ℝ V)
    (right : ∀ f ∈ (mixedStressPencil j C ξ).range, mixedStressPencil j C ξ (T f) = f)
    {price : ℝ} (bound : ContinuousLinearMap.opNorm (E := StrongDual ℝ C.ker)
      (F := StrongDual ℝ V) (σ₁₂ := RingHom.id ℝ) T ≤ price) {m : ℝ} (hm : m ≠ 0)
    (er ei : SchwartzMap V (StrongDual ℝ C.ker))
    (her : ∀ y, er y ∈ (mixedStressPencil j C ξ).range)
    (hei : ∀ y, ei y ∈ (mixedStressPencil j C ξ).range) :
    let post := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := V) (F := StrongDual ℝ C.ker)
      (G := StrongDual ℝ V) (by with_unfolding_all exact T)
    let a := m⁻¹ • post ei
    let b := (-m⁻¹) • post er
    (∀ y, (-m) • mixedStressPencil j C ξ (b y) = er y ∧
      m • mixedStressPencil j C ξ (a y) = ei y) ∧ ∀ k n : ℕ,
      SchwartzMap.seminorm ℝ k n a ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n ei ∧
      SchwartzMap.seminorm ℝ k n b ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n er := by
  exact dual_harmonic_section_estimates (D := V) (K := C.ker) (W := V)
    (mixedStressPencil j C ξ : StrongDual ℝ V →ₗ[ℝ] StrongDual ℝ C.ker) T bound hm er ei
    (fun y => right _ (her y)) (fun y => right _ (hei y))

end UniformMixedSection

/-- Pull the moving stress kernel back to its reference fiber by the *actual*
shape's kernel graph, and use the Euclidean Riesz map there. -/
def shapeTrivializedPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) : StrongDual ℝ V →L[ℝ] C₀.ker :=
  let pull := (ContinuousLinearMap.compL ℝ C₀.ker S ℝ).flip (rankQKernelGraph C₀ C)
  (InnerProductSpace.toDual ℝ C₀.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (pull.comp (ambientMixedAngularPencil j ξ))

theorem shapeTrivializedPencil_read (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (ξ β : StrongDual ℝ V) (q : C₀.ker) :
    ⟪shapeTrivializedPencil j C₀ C ξ β,q⟫_ℝ =
      mixedStressCovector j ξ β (rankQKernelGraph C₀ C q) := InnerProductSpace.toDual_symm_apply

theorem shapeTrivializedPencil_self (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N) (ξ : StrongDual ℝ V) :
    shapeTrivializedPencil j C C ξ = mixedStressRieszPencil j C ξ := by
  apply ContinuousLinearMap.ext
  intro β
  apply (InnerProductSpace.toDual ℝ C.ker).injective
  ext q
  change ⟪shapeTrivializedPencil j C C ξ β,q⟫_ℝ = ⟪mixedStressRieszPencil j C ξ β,q⟫_ℝ
  rw [shapeTrivializedPencil_read,openedKernelGraph_self]
  exact (show ⟪mixedStressRieszPencil j C ξ β,q⟫_ℝ = mixedStressCovector j ξ β (q : S) from
    InnerProductSpace.toDual_symm_apply).symm

theorem shapeTrivializedPencil_ker (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (h₀ : Function.Surjective C₀) (hp : (rankQBlockA C₀ C).IsInvertible) (ξ : StrongDual ℝ V) :
    (shapeTrivializedPencil j C₀ C ξ).ker = (mixedStressPencil j C ξ).ker := by
  ext β
  change shapeTrivializedPencil j C₀ C ξ β = 0 ↔ mixedStressPencil j C ξ β = 0
  constructor
  · intro h
    ext q
    obtain ⟨z,hz⟩ := show (q : S) ∈ (rankQKernelGraph C₀ C).range by
      rw [shape_kernel_graph_range C₀ C h₀ hp]; exact q.property
    have hr := shapeTrivializedPencil_read j C₀ C ξ β z
    change rankQKernelGraph C₀ C z = (q : S) at hz
    rw [h,inner_zero_left,hz] at hr
    simpa only [mixedStressPencil_apply,mixedStressCovector_apply,ContinuousLinearMap.zero_apply] using hr.symm
  · intro h
    apply (InnerProductSpace.toDual ℝ C₀.ker).injective
    rw [map_zero]
    ext z
    change ⟪shapeTrivializedPencil j C₀ C ξ β,z⟫_ℝ = 0
    rw [shapeTrivializedPencil_read]
    have hmem : rankQKernelGraph C₀ C z ∈ C.ker :=
      shape_kernel_graph_range C₀ C h₀ hp ▸ ⟨z,rfl⟩
    exact DFunLike.congr_fun h ⟨_,hmem⟩

section SmoothPulledPencil

private theorem smooth_linear_read {A B X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : A →ₗ[ℝ] B) (g : X → A) (x : X) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun t => L (g t)) x :=
  L.toContinuousLinearMap.contDiff.contDiffAt.comp x hg

private theorem smooth_dual_pullback {X A B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (g : X → A →L[ℝ] B) (x : X) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ A B ℝ).flip (g y)) x := by
  let L : (A →L[ℝ] B) →ₗ[ℝ] ((B →L[ℝ] ℝ) →L[ℝ] (A →L[ℝ] ℝ)) :=
    { toFun := fun t => (ContinuousLinearMap.compL ℝ A B ℝ).flip t
      map_add' := by intro r s; ext u v; exact map_add u (r v) (s v)
      map_smul' := by intro a r; ext u v; exact map_smul u a (r v) }
  exact smooth_linear_read (A := A →L[ℝ] B) (B := (B →L[ℝ] ℝ) →L[ℝ] (A →L[ℝ] ℝ))
    L g x hg

/-- Smooth dependence of the actual pulled pencil on *both* the full shape
and the angular label. -/
theorem shapeTrivializedPencil_smooth (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (hp : (rankQBlockA C₀ C).IsInvertible) (ξ : StrongDual ℝ V) :
    ContDiffAt ℝ ∞ (fun z : (S →L[ℝ] N) × StrongDual ℝ V => shapeTrivializedPencil j C₀ z.1 z.2) (C,ξ) := by
  let E := (InnerProductSpace.toDual ℝ C₀.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let U := (S →L[ℝ] N) × StrongDual ℝ V
  have hG : ContDiffAt ℝ ∞ (fun z : U => rankQKernelGraph C₀ z.1) (C,ξ) :=
    ContDiffAt.comp (f := (Prod.fst : U → (S →L[ℝ] N))) (g := rankQKernelGraph C₀) (C,ξ)
      (schur_graphs_smooth_at_pivot C₀ C hp).1 contDiffAt_fst
  have hL := smooth_dual_pullback (fun z : U => rankQKernelGraph C₀ z.1) (C,ξ) hG
  have hA : ContDiffAt ℝ ∞ (fun z : U => ambientMixedAngularPencil j z.2) (C,ξ) :=
    smooth_linear_read (A := StrongDual ℝ V) (B := StrongDual ℝ V →L[ℝ] StrongDual ℝ S)
      (ambientMixedAngularPencil j).toLinearMap (Prod.snd : U → StrongDual ℝ V) (C,ξ) contDiffAt_snd
  exact (contDiffAt_const (c:=E)).clm_comp (hL.clm_comp hA)

end SmoothPulledPencil


/-- Continue the actual signed ordinary point and its nominated left and
right rows under changes of the entire shape. The stress vectors now live
in the kernel of the *new* shape; every null equation uses its own pencil. -/
theorem exists_marked_frame_for_nearby_shapes {m : ℕ} {κ : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀) (ξ₀ : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ ξ₀)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (hm : finrank ℝ (mixedStressPencil j C₀ ξ₀).ker = m)
    (b : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).ker)
    (a : κ → (mixedStressRieszPencil j C₀ ξ₀).rangeᗮ) (σ : C₀.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C₀ ξ₀ ξ₀ σ) :
    ∃ p : (S →L[ℝ] N) → P, ∃ r : (S →L[ℝ] N) → Fin 2 → StrongDual ℝ V,
      ∃ Q : (S →L[ℝ] N) → κ → S,
      let ξ := fun C => ξ₀ + D (p C)
      let τ := fun C => rankQKernelGraph C₀ C σ
      p C₀ = 0 ∧ (∀ i, r C₀ i = (b i : StrongDual ℝ V)) ∧
      (∀ i, Q C₀ i = ((a i : C₀.ker) : S)) ∧
      ∀ᶠ (C : S →L[ℝ] N) in 𝓝 C₀, Function.Surjective C ∧ ContDiffAt ℝ ∞ ξ C ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => r C i) C) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => Q C i) C) ∧
        finrank ℝ (mixedStressPencil j C (ξ C)).ker = m ∧
        τ C ∈ C.ker ∧ 0 < s * mixedStressCovector j (ξ C) (ξ C) (τ C) ∧
        (∀ i, mixedStressPencil j C (ξ C) (r C i) = 0) ∧
        ∀ i, Q C i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ C) β (Q C i) = 0 := by
  let B := mixedStressRieszPencil j C₀ ξ₀
  let L := (mixedStressRieszPencil j C₀).comp D
  let angle := fun v : P => ξ₀ + D v
  let F := fun z : (S →L[ℝ] N) × P => shapeTrivializedPencil j C₀ z.1 (angle z.2)
  have hi : (rankQBlockA C₀ C₀).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hshape : ∀ᶠ C in 𝓝 C₀, (rankQBlockA C₀ C).IsInvertible :=
    ((rankQBlockA_contDiff C₀).continuous.continuousAt (x := C₀)).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have hF : ∀ᶠ z in 𝓝 (C₀,(0:P)), ContDiffAt ℝ ∞ F z := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hshape] with z hz
    exact (shapeTrivializedPencil_smooth j C₀ z.1 hz (angle z.2)).comp z
      (contDiffAt_fst.prodMk (contDiffAt_const.add (D.contDiff.contDiffAt.comp z contDiffAt_snd)))
  have hbase (v : P) : F (C₀,v) = B + L v := by
    rw [show F (C₀,v) = mixedStressRieszPencil j C₀ (angle v) from shapeTrivializedPencil_self _ _ _]
    exact map_add _ _ _
  obtain ⟨p,hp₀,hp⟩ := exists_ordinary_angular_pivot B L F C₀ hF hbase hn
  let ξ := fun C => angle (p C)
  let A := fun C => F (C,p C)
  let r := fun C i => rankQKernelGraph B (A C) (b i)
  let q := fun C i => schurCokernelGraph B (A C) (a i)
  let Q := fun C i => rankQKernelGraph C₀ C (q C i)
  let τ := fun C => rankQKernelGraph C₀ C σ
  have hA₀ : A C₀ = B := by simp [A,hp₀,hbase]
  have hξ₀ : ξ C₀ = ξ₀ := by simp [ξ,angle,hp₀]
  have hθ : ContDiffAt ℝ ∞ ξ C₀ := contDiffAt_const.add (D.contDiff.contDiffAt.comp C₀ hp.self_of_nhds.1)
  have hτ : ContDiffAt ℝ ∞ τ C₀ := (schur_graphs_smooth_at_pivot C₀ C₀ hi).1.clm_apply contDiffAt_const
  have hread : ContinuousAt (fun C => s * mixedStressCovector j (ξ C) (ξ C) (τ C)) C₀ :=
    continuousAt_const.mul ((((ambientMixedAngularPencil j).continuous.continuousAt.comp hθ.continuousAt).clm_apply
      hθ.continuousAt).clm_apply hτ.continuousAt)
  have hsg := hread.eventually (isOpen_Ioi.mem_nhds (show 0 < s * mixedStressCovector j
    (ξ C₀) (ξ C₀) (τ C₀) by simpa only [hξ₀,τ,openedKernelGraph_self,mixedStressPencil_apply,mixedStressCovector_apply] using hsign))
  have hsurj : ∀ᶠ (C : S →L[ℝ] N) in 𝓝 C₀, Function.Surjective C :=
    CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds hC
  refine ⟨p,r,Q,hp₀,fun i => by simp [r,hA₀],fun i => by simp [Q,q,hA₀],?_⟩
  filter_upwards [hp,hshape,hsg,hsurj] with C hC' hpi hpos hend
  obtain ⟨hpc,hAc,hBi,hZ,hdim⟩ := hC'
  have hK : (A C).ker = (mixedStressPencil j C (ξ C)).ker :=
    shapeTrivializedPencil_ker j C₀ C hC hpi (ξ C)
  have hBr : finrank ℝ B.ker = m := by
    change finrank ℝ (mixedStressRieszPencil j C₀ ξ₀).ker = m
    rw [mixedStressRieszPencil_ker,hm]
  have hq (i : κ) : ContDiffAt ℝ ∞ (fun C => q C i) C :=
    (schur_lifted_pair_smooth B A (fun _ => a i) (fun _ => (0 : B.ker)) C hAc
      contDiffAt_const contDiffAt_const hBi).2
  have him := shape_kernel_graph_range C₀ C hC hpi
  refine ⟨hend,contDiffAt_const.add (D.contDiff.contDiffAt.comp C hpc),fun i =>
    (schur_lifted_pair_smooth B A (fun _ => (0 : B.rangeᗮ)) (fun _ => b i) C hAc
      contDiffAt_const contDiffAt_const hBi).1,
    fun i => (schur_graphs_smooth_at_pivot C₀ C hpi).1.clm_apply (hq i),
    (congrArg (fun W : Submodule ℝ (StrongDual ℝ V) => finrank ℝ W) hK).symm.trans (hdim.trans hBr),him ▸ ⟨σ,rfl⟩,hpos,?_,?_⟩
  · intro i
    change r C i ∈ (mixedStressPencil j C (ξ C)).ker
    rw [← hK]
    apply (rankQKernelGraph_mem_ker_iff B (A C) hBi (b i)).mpr
    change rankQSchur B (A C) (b i) = 0
    rw [show rankQSchur B (A C) = 0 from hZ] <;> rfl
  · intro i
    refine ⟨him ▸ ⟨q C i,rfl⟩,?_⟩
    intro β
    rw [show Q C i = rankQKernelGraph C₀ C (q C i) by rfl,
      ← shapeTrivializedPencil_read,real_inner_comm]
    change ⟪schurCokernelGraph B (A C) (a i),A C β⟫_ℝ = 0
    rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ hBi,hZ]
    simp

theorem exists_ordinary_mark_for_nearby_shapes (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀) (ξ₀ : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ ξ₀)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (h₂ : finrank ℝ (mixedStressPencil j C₀ ξ₀).ker = 2)
    (b : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).ker)
    (a : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).rangeᗮ) (σ : C₀.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C₀ ξ₀ ξ₀ σ) :
    ∃ p : (S →L[ℝ] N) → P, ∃ r : (S →L[ℝ] N) → Fin 2 → StrongDual ℝ V,
      ∃ Q : (S →L[ℝ] N) → Fin 2 → S,
      let ξ := fun C => ξ₀ + D (p C)
      let τ := fun C => rankQKernelGraph C₀ C σ
      p C₀ = 0 ∧ (∀ i, r C₀ i = (b i : StrongDual ℝ V)) ∧
      (∀ i, Q C₀ i = ((a i : C₀.ker) : S)) ∧
      ∀ᶠ (C : S →L[ℝ] N) in 𝓝 C₀, Function.Surjective C ∧ ContDiffAt ℝ ∞ ξ C ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => r C i) C) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => Q C i) C) ∧
        finrank ℝ (mixedStressPencil j C (ξ C)).ker = 2 ∧
        τ C ∈ C.ker ∧ 0 < s * mixedStressCovector j (ξ C) (ξ C) (τ C) ∧
        (∀ i, mixedStressPencil j C (ξ C) (r C i) = 0) ∧
        ∀ i, Q C i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ C) β (Q C i) = 0 :=
  exists_marked_frame_for_nearby_shapes j C₀ hC ξ₀ D hn h₂ b a σ s hsign

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_ordinary_angular_pivot
#print axioms CriticalEmbedding.SignedPencils.P04.exists_ordinary_mark_for_nearby_shapes
#print axioms CriticalEmbedding.SignedPencils.P04.projectedMixedStressPencil_continuousOn
#print axioms CriticalEmbedding.SignedPencils.P04.exists_uniform_metricKernelProjection_row_jet_bound
#print axioms CriticalEmbedding.SignedPencils.P04.exists_uniform_metricKernelProjection_jets_of_bounded_rightInverses
#print axioms CriticalEmbedding.SignedPencils.P04.exists_uniform_metricKernelProjection_joint_jet_bound
#print axioms CriticalEmbedding.SignedPencils.P04.projectedMixedStressPencil_finrank_range
#print axioms CriticalEmbedding.SignedPencils.P04.extend_mem_projectedMixedStressPencil_range_iff
#print axioms CriticalEmbedding.SignedPencils.P04.norm_extend_shapeKernelCovector
#print axioms CriticalEmbedding.SignedPencils.P04.exists_uniform_mixedStressPencil_section
#print axioms CriticalEmbedding.SignedPencils.P04.apply_mixedStressRangeSection
#print axioms CriticalEmbedding.SignedPencils.P04.mixedStressRangeSection_smul
#print axioms CriticalEmbedding.SignedPencils.P04.exists_uniform_mixedStressRangeSection_bound
#print axioms CriticalEmbedding.SignedPencils.P04.schwartz_seminorm_postcompCLM_le
#print axioms CriticalEmbedding.SignedPencils.P04.mixedStressPencil_schwartz_section_estimates
