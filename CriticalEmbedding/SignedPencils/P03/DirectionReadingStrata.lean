import CriticalEmbedding.SignedPencils.P03.WeakRadicalStratification

/-! # Directions reading into a fixed subspace of the stress dual

The rectangular reading pencil is stratified at every positive nullity,
including one. If a radical vector transverse to the direction occurs
anywhere on the branch, continue it with the actual Schur graph. On all
other branches the direction itself lies in the radical, so differentiate
the quadratic stress directly.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem direction_mem_radical_of_parallel
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (S : Submodule ℝ (Module.Dual ℝ E)) {u : X} (hu : u ≠ 0)
    (hn : 0 < finrank ℝ (earlierRight W C S u))
    (hp : ∀ b : earlierRight W C S u, ¬ LinearIndependent ℝ ![u,(b:X)]) :
    u ∈ earlierRight W C S u := by
  obtain ⟨b,hb,hb0⟩ := exists_mem_ne_zero_of_ne_bot (p := earlierRight W C S u)
    (fun h => by rw [h,finrank_bot] at hn; exact (lt_irrefl _ hn))
  have h := hp ⟨b,hb⟩
  rw [LinearIndependent.pair_iff' hu] at h
  push_neg at h
  obtain ⟨t,ht⟩ := h
  change t • u = b at ht
  have ht0 : t ≠ 0 := fun e => hb0 (by simpa [e] using ht.symm)
  have hm := (earlierRight W C S u).smul_mem t⁻¹ hb
  rw [← ht] at hm
  simpa [smul_smul,ht0] using hm

theorem parallel_quadratic_branch_dimension
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S : Submodule ℝ (Module.Dual ℝ E)) (J : ℕ)
    (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X - 1 + J)
    {d : ℕ} (u : RealChartSpace d → X) (z : RealChartSpace d)
    (hu : DifferentiableAt ℝ u z) (hinj : Function.Injective (fderiv ℝ u z)) (huz : u z ≠ 0)
    (hpar : ∀ᶠ y in 𝓝 z, u y ∈ earlierRight W C S (u y)) :
    d ≤ finrank ℝ S + J := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  let H := earlierHeld W C S
  letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℝ
  let F := (W.subtype.flip (u z)).domRestrict H
  let D := (fderiv ℝ u z).toLinearMap
  have ht : D.range ≤ F.range.dualCoannihilator := by
    rintro _ ⟨v,rfl⟩
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨q,rfl⟩
    let Q := ((LinearMap.toContinuousLinearMap : Module.Dual ℝ X ≃ₗ[ℝ] (X →L[ℝ] ℝ)).toLinearMap.comp
      (q.val : LinearMap.BilinForm ℝ X)).toContinuousLinearMap
    have hzero : (fun y => Q (u y) (u y)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hpar] with y hy
      exact (mem_earlierRight_iff W C S _ _).mp hy q.val q.property
    have h₁ := Q.hasFDerivAt_of_bilinear hu.hasFDerivAt hu.hasFDerivAt
    have h₂ := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).congr_of_eventuallyEq hzero
    have he := DFunLike.congr_fun (h₁.unique h₂) v
    change (q.val : LinearMap.BilinForm ℝ X) (u z) (D v) +
      (q.val : LinearMap.BilinForm ℝ X) (D v) (u z) = 0 at he
    rw [hsym q.val (D v) (u z)] at he
    change (q.val : LinearMap.BilinForm ℝ X) (u z) (D v) = 0
    linarith
  let inc : F.ker →ₗ[ℝ] (W.subtype.flip (u z)).ker :=
    { toFun := fun q => ⟨q.val.val,q.property⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl }
  have hic : Function.Injective inc := fun a b he =>
    Subtype.ext (Subtype.ext (congrArg (fun q : (W.subtype.flip (u z)).ker => (q:W)) he))
  have hk := (LinearMap.finrank_le_finrank_of_injective hic).trans (hsingle _ huz)
  have hdom := earlierHeld_finrank W C hC S
  have hF := F.finrank_range_add_finrank_ker
  have hT := Submodule.finrank_mono ht
  have ha := Subspace.finrank_add_finrank_dualCoannihilator_eq F.range
  have hd : finrank ℝ D.range = d := by
    simpa using (LinearEquiv.ofInjective D hinj).symm.finrank_eq
  let rangeDim : ℕ := finrank ℝ F.range
  change rangeDim + finrank ℝ F.ker = finrank ℝ (earlierHeld W C S) at hF
  change rangeDim + finrank ℝ F.range.dualCoannihilator = finrank ℝ X at ha
  omega

/-- The dimension bound on a normalized branch on which the original
radical has fixed positive dimension. The two cases use the original
double and single stress kernel bounds, respectively. -/
theorem positive_reading_radical_branch_dimension
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S : Submodule ℝ (Module.Dual ℝ E)) (J : ℕ)
    (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    {d k : ℕ} (hk : 0 < k) (V : Set (RealChartSpace d)) (hV : IsOpen V) (hne : V.Nonempty)
    (u : RealChartSpace d → X) (hu : ContDiffOn ℝ ∞ u V) (hi : ∀ z ∈ V,Function.Injective (fderiv ℝ u z))
    (ell : Module.Dual ℝ X) (hn : ∀ z ∈ V, ell (u z) = 1)
    (hr : ∀ z ∈ V, finrank ℝ (earlierRight W C S (u z)) = k) :
    d ≤ finrank ℝ S + J := by
  classical
  have hneU (y) (hy : y ∈ V) : u y ≠ 0 := fun h => one_ne_zero
    ((hn y hy).symm.trans (by rw [h,map_zero]))
  by_cases hx : ∃ z ∈ V, ∃ b : earlierRight W C S (u z), LinearIndependent ℝ ![u z,(b:X)]
  · obtain ⟨z,hz,b,hb⟩ := hx
    have hconst : ∀ᶠ y in 𝓝 z, finrank ℝ (earlierRight W C S (u y)) = finrank ℝ (earlierRight W C S (u z)) := by
      filter_upwards [hV.mem_nhds hz] with y hy
      exact (hr y hy).trans (hr z hz).symm
    have hnorm : ∀ᶠ y in 𝓝 z, ell (u y) = ell (u z) := by
      filter_upwards [hV.mem_nhds hz] with y hy
      exact (hn y hy).trans (hn z hz).symm
    have hs := hu.contDiffAt (hV.mem_nhds hz)
    obtain ⟨b',hbz,hsm,hr'⟩ := exists_smooth_earlier_radical_section W C S u z hs hconst b
    have his : LinearIndependent ℝ ![u z,b' z] := hbz.symm ▸ hb
    have hdim := earlier_radical_projective_chart_finrank_le W C hC hW hsym S u b' z
      _ _ (hs.differentiableAt (by simp)).hasFDerivAt (hsm.differentiableAt (by simp)).hasFDerivAt
      (hi z hz) hr' ell ((hn z hz).trans_ne one_ne_zero) hnorm J (hdouble _ _ his)
    simpa using hdim
  · obtain ⟨z,hz⟩ := hne
    apply parallel_quadratic_branch_dimension W C hC hW hsym S J hsingle u z
      ((hu.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) (hi z hz) (hneU z hz)
    filter_upwards [hV.mem_nhds hz] with y hy
    exact direction_mem_radical_of_parallel W C S (hneU y hy) (by rwa [hr y hy])
      (fun b hb => hx ⟨y,hy,b,hb⟩)


section Readings

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

local instance directionReadingHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- The bilinear reading denoted by [u b] in the fixed pencil. -/
def materialDirectionReading (u b : X) : Module.Dual ℝ W :=
  ((W.subtype.flip u).flip b)

theorem materialDirectionReading_mem_iff
    (L : Submodule ℝ (Module.Dual ℝ W)) (u b : X) :
    materialDirectionReading W u b ∈ L ↔ b ∈ earlierRight W (LinearMap.id : W →ₗ[ℝ] W) L u := by
  rw [mem_earlierRight_iff]
  calc
    materialDirectionReading W u b ∈ L ↔ materialDirectionReading W u b ∈
      L.dualCoannihilator.dualAnnihilator := by rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
    _ ↔ _ := by rw [Submodule.mem_dualAnnihilator]; rfl

/-- Every projective direction with a nonzero original bilinear reading
witness into L has a normalized real analytic chart of dimension at most
dim L + J. The witness may be parallel to the direction. -/
theorem directionReading_projective_cover
    (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (L : Submodule ℝ (Module.Dual ℝ W)) (J : ℕ)
    (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J) :
    ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (Z : ∀ i,Set (RealChartSpace (d i)))
      (γ : ∀ i,RealChartSpace (d i) → X),
      (∀ i, IsOpen (Z i) ∧ ContDiffOn ℝ ∞ (γ i) (Z i) ∧ d i ≤ finrank ℝ L+J) ∧
      ∀ u : X, u ≠ 0 → (∃ b : X, b ≠ 0 ∧ materialDirectionReading W u b ∈ L) →
        ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z := by
  classical
  let C := (LinearMap.id : W →ₗ[ℝ] W)
  let n := finrank ℝ X
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let A := (earlierCoordinatePencil W C L).comp e.symm.toContinuousLinearMap
  let K := Fin n × {k : ℕ // 0 < k}
  choose I hI b heq using fun p : K => normalized_pencil_kernel_stratum_branches A p.1 p.2.val
  letI (p : K) : Countable (I p) := hI p
  let Idx := (p : K) × {i : I p // (b p i).domain.Nonempty}
  let B := fun i : Idx => b i.1 i.2.val
  let γ := fun (i : Idx) => e.symm ∘ (B i).map
  have hc (i : Idx) (z) (hz : z ∈ (B i).domain) :
      (B i).map z i.1.1 = 1 ∧ finrank ℝ (earlierRight W C L (γ i z)) = i.1.2.val := by
    have hm : (B i).map z ∈ ⋃ j, (b i.1 j).image := mem_iUnion.mpr ⟨i.2.val,mem_image_of_mem _ hz⟩
    rw [← heq i.1] at hm
    have hker : (A ((B i).map z)).ker = earlierRight W C L (γ i z) :=
      earlierCoordinatePencil_ker W C L (γ i z)
    refine ⟨hm.1,?_⟩
    rw [← hker]
    exact hm.2
  have hs (i : Idx) : ContDiffOn ℝ ∞ (γ i) (B i).domain := fun z hz =>
    ((e.symm.analyticAt _).comp ((B i).analytic z hz)).contDiffAt.contDiffWithinAt
  refine ⟨Idx,inferInstance,fun i => (B i).dim,fun i => (B i).domain,γ,?_,?_⟩
  · intro i
    let ell := (LinearMap.proj (R := ℝ) (i := i.1.1)).comp e.toLinearEquiv.toLinearMap
    refine ⟨(B i).isOpen_domain,hs i,positive_reading_radical_branch_dimension W C Function.surjective_id hW
      hsym L J hsingle hdouble i.1.2.property (B i).domain (B i).isOpen_domain i.2.property (γ i) (hs i)
      ?_ ell ?_ (fun z hz => (hc i z hz).2)⟩
    · intro x hx
      change Function.Injective (fderiv ℝ (e.symm ∘ (B i).map) x)
      rw [fderiv_comp x e.symm.differentiableAt ((B i).analytic x hx).differentiableAt,e.symm.hasFDerivAt.fderiv]
      exact e.symm.injective.comp ((B i).immersive x hx)
    · intro z hz
      change e (e.symm ((B i).map z)) i.1.1 = 1
      rw [e.apply_symm_apply]
      exact (hc i z hz).1
  · rintro u hu ⟨v,hv,hread⟩
    have hrad := (materialDirectionReading_mem_iff W L u v).mp hread
    have hpos : 0 < finrank ℝ (earlierRight W C L u) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,hrad⟩,fun h => hv (congrArg Subtype.val h)⟩
    have hn : e u ≠ 0 := fun hz => hu (e.injective (hz.trans e.map_zero.symm))
    obtain ⟨j,hj⟩ : ∃ j, e u j ≠ 0 := by by_contra! h; exact hn (funext h)
    let t := (e u j)⁻¹
    have ht : t ≠ 0 := inv_ne_zero hj
    let x := e (t • u)
    let p : K := ⟨j,finrank ℝ (earlierRight W C L u),hpos⟩
    have hx : x ∈ {y | y p.1 = 1 ∧ finrank ℝ (A y).ker = p.2.val} := by
      constructor
      · change e (t • u) j = 1
        simp [t,map_smul,Pi.smul_apply,smul_eq_mul,hj]
      · change finrank ℝ (earlierCoordinatePencil W C L (e.symm (e (t • u)))).ker = _
        rw [e.symm_apply_apply,earlierCoordinatePencil_ker,earlierRight_smul_ne_zero W C L ht]
    rw [heq p] at hx
    obtain ⟨i,z,hz,hz'⟩ := mem_iUnion.mp hx
    let ii : Idx := ⟨p,i,z,hz⟩
    exact ⟨ii,z,hz,t,ht,(e.symm_apply_apply (t • u)).symm.trans (congrArg e.symm hz'.symm)⟩

/-- In particular the original W-evaluation fails to be onto only on
rays covered by charts of dimension at most J. -/
theorem fullStressEvaluation_failure_projective_cover
    (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (J : ℕ) (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J) :
    ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (Z : ∀ i,Set (RealChartSpace (d i)))
      (γ : ∀ i,RealChartSpace (d i) → X),
      (∀ i, IsOpen (Z i) ∧ ContDiffOn ℝ ∞ (γ i) (Z i) ∧ d i ≤ J) ∧
      ∀ u : X, u ≠ 0 → ¬ Function.Surjective (W.subtype.flip u) →
        ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z := by
  classical
  obtain ⟨I,hI,d,Z,γ,hgood,hcover⟩ := directionReading_projective_cover W hW hsym ⊥ J hsingle hdouble
  refine ⟨I,hI,d,Z,γ,fun i => ⟨(hgood i).1,(hgood i).2.1,by simpa using (hgood i).2.2⟩,?_⟩
  intro u hu hfail
  let T := W.subtype.flip u
  have hnon : T.range.dualCoannihilator ≠ ⊥ := by
    intro hz
    have ha := Subspace.finrank_add_finrank_dualCoannihilator_eq T.range
    rw [hz,finrank_bot,add_zero] at ha
    apply hfail
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa only [Subspace.dual_finrank_eq] using ha
  obtain ⟨v,hv,hv0⟩ := exists_mem_ne_zero_of_ne_bot hnon
  apply hcover u hu
  refine ⟨v,hv0,?_⟩
  change materialDirectionReading W u v = 0
  ext q
  exact ((Submodule.mem_dualCoannihilator v).mp hv) (T q) ⟨q,rfl⟩

end Readings
end CriticalEmbedding.SignedPencils.P03

