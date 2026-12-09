import CriticalEmbedding.SignedPencils.P03.WeakRadicalStratification
import CriticalEmbedding.SignedPencils.P03.CubicGoodSheetOpen
import CriticalEmbedding.SignedPencils.P03.TransverseSignedDescent

/-! # Real projective branches of the actual Schur failure cone

Adjoin the two orbit directions to the chosen angular family. At each
center use a Schur pivot for this fixed-space packet and a second pivot
for the original pencil. Their simultaneous residual equations retain
both nullities on every analytic branch, including its singular levels.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff

section TwoPivots

variable {V Y S H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private theorem equal_nullity_iff_schur_zero (B F : V →L[ℝ] Y)
    (hp : (rankQBlockA B F).IsInvertible) :
    finrank ℝ F.ker = finrank ℝ B.ker ↔ rankQSchur B F = 0 := by
  refine ⟨schur_zero_of_same_kernel_finrank B F hp, ?_⟩
  intro hz
  have he := (rankQSchurKernelEquiv B F hp).finrank_eq
  have hk : (0 : B.ker →L[ℝ] B.rangeᗮ).ker = ⊤ := by
    ext v
    exact iff_of_true rfl trivial
  rw [hz, hk, finrank_top] at he
  exact he.symm

/-- A normalized exact-nullity locus for two different analytic families. -/
theorem normalized_simultaneous_nullity_branches {n : ℕ}
    (A : RealChartSpace n →L[ℝ] (V →L[ℝ] Y))
    (F : RealChartSpace n → (S →L[ℝ] H)) (hF : ContDiff ℝ ω F)
    (j : Fin n) (k l : ℕ) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      {x | x j = 1 ∧ finrank ℝ (A x).ker = k ∧ finrank ℝ (F x).ker = l} =
        ⋃ i, (b i).image := by
  classical
  let R := {x : RealChartSpace n | x j = 1 ∧ finrank ℝ (A x).ker = k ∧ finrank ℝ (F x).ker = l}
  let U := fun x : R => pencilSchurDomain A x.val ∩ {z | (rankQBlockA (F x.val) (F z)).IsInvertible}
  have hopen (x : R) : IsOpen (U x) := (pencilSchurDomain_isOpen A x.val).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      ((rankQBlockA_contDiff (F x.val)).continuous.comp hF.continuous))
  have hself (x : R) : x.val ∈ U x := by
    refine ⟨pencilSchurDomain_self A x.val,?_⟩
    change (rankQBlockA (F x.val) (F x.val)).IsInvertible
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  obtain ⟨L,hL,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hopen
  letI : Countable L := hL.to_subtype
  let B := fun i : L => A i.val.val
  let G := fun i : L => F i.val.val
  let eqn := fun (i : L) (z : RealChartSpace n) =>
    (z j - 1,rankQSchur (B i) (A z),rankQSchur (G i) (F z))
  have hana (i : L) : AnalyticOnNhd ℝ (eqn i) (U i.val) := by
    intro z hz
    exact (((ContinuousLinearMap.proj j : RealChartSpace n →L[ℝ] ℝ).analyticAt z).sub analyticAt_const).prod
      (((analyticAt_rankQSchur (B i) (A z) hz.1).comp (A.analyticAt z)).prod
        ((analyticAt_rankQSchur (G i) (F z) hz.2).comp hF.contDiffAt.analyticAt))
  have hmem (i : L) (z : RealChartSpace n) (hz : z ∈ U i.val) :
      eqn i z = 0 ↔ z ∈ R := by
    have h₁ := equal_nullity_iff_schur_zero (B i) (A z) hz.1
    have h₂ := equal_nullity_iff_schur_zero (G i) (F z) hz.2
    constructor
    · intro h
      exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),
        (h₁.mpr (congrArg (fun p => p.2.1) h)).trans i.val.property.2.1,
        (h₂.mpr (congrArg (fun p => p.2.2) h)).trans i.val.property.2.2⟩
    · intro h
      exact Prod.ext (sub_eq_zero.mpr h.1) (Prod.ext
        (h₁.mp (h.2.1.trans i.val.property.2.1.symm))
        (h₂.mp (h.2.2.trans i.val.property.2.2.symm)))
  choose J hJ b hb using fun i : L => analytic_vector_zero_branches (U i.val) (hopen i.val) (eqn i) (hana i)
  letI (i : L) : Countable (J i) := hJ i
  refine ⟨(i : L) × J i,inferInstance,fun t => b t.1 t.2,?_⟩
  ext z
  constructor
  · intro hz
    have hU : z ∈ ⋃ i ∈ L, U i := by
      rw [hcover]
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,hself ⟨z,hz⟩⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hU
    obtain ⟨hiL,hzU⟩ := mem_iUnion.mp hi
    let a : L := ⟨i,hiL⟩
    have hm : z ∈ U i ∩ (eqn a) ⁻¹' {0} := ⟨hzU,(hmem a z hzU).mpr hz⟩
    obtain ⟨s,hs⟩ := mem_iUnion.mp ((hb a) ▸ hm)
    exact mem_iUnion.mpr ⟨⟨a,s⟩,hs⟩
  · intro hz
    obtain ⟨⟨i,s⟩,hs⟩ := mem_iUnion.mp hz
    have hm : z ∈ U i.val ∩ (eqn i) ⁻¹' {0} := (hb i).symm ▸ (mem_iUnion.mpr ⟨s,hs⟩)
    exact (hmem i z hm.1).mp hm.2

end TwoPivots

variable {X V W P : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def schurFailureCone (A : X →L[ℝ] (V →L[ℝ] W)) (D : P →L[ℝ] (V →L[ℝ] W)) : Set X :=
  {x | ¬ Function.Surjective ((rankQNormalBlock (A x)).comp D)}

theorem schurFailureCone_closed (A : X →L[ℝ] (V →L[ℝ] W)) (D : P →L[ℝ] (V →L[ℝ] W)) :
    IsClosed (schurFailureCone A D) :=
  ((isOpen_surjective_angular_normal D).preimage A.continuous).isClosed_compl

private theorem angular_onto_smul (B : V →L[ℝ] W) (D : P →L[ℝ] (V →L[ℝ] W))
    (t : ℝ) (ht : t ≠ 0) (h : Function.Surjective ((rankQNormalBlock B).comp D)) :
    Function.Surjective ((rankQNormalBlock (t • B)).comp D) := by
  apply (angular_normal_surjective_iff_decomposition _ _).mpr
  intro F
  obtain ⟨p,U,L,hp⟩ := (angular_normal_surjective_iff_decomposition B D).mp h F
  refine ⟨p,t⁻¹ • U,t⁻¹ • L,?_⟩
  ext v
  simpa [ContinuousLinearMap.comp_apply,smul_smul,ht] using DFunLike.congr_fun hp v

theorem schurFailureCone_smul_iff (A : X →L[ℝ] (V →L[ℝ] W)) (D : P →L[ℝ] (V →L[ℝ] W))
    {t : ℝ} (ht : t ≠ 0) (x : X) : t • x ∈ schurFailureCone A D ↔ x ∈ schurFailureCone A D := by
  change ¬ Function.Surjective ((rankQNormalBlock (A (t • x))).comp D) ↔ _
  rw [map_smul]
  apply not_congr
  refine ⟨fun h => ?_,angular_onto_smul _ D t ht⟩
  have scaled := angular_onto_smul (t • A x) D t⁻¹ (inv_ne_zero ht) h
  have unscale : t⁻¹ • (t • A x) = A x := by
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [unscale] at scaled
  exact scaled

private theorem nonsurj_iff_nullity_cost {S H : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (F : S →L[ℝ] H) :
    ¬ Function.Surjective F ↔ finrank ℝ S < finrank ℝ H + finrank ℝ F.ker := by
  have hnull := F.toLinearMap.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le F.range
  have he : Function.Surjective F ↔ finrank ℝ F.range = finrank ℝ H := by
    constructor
    · intro h
      rw [show F.range = ⊤ from LinearMap.range_eq_top.mpr h,finrank_top]
    · intro h
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq h)
  rw [he]
  change finrank ℝ F.range + finrank ℝ F.ker = finrank ℝ S at hnull
  omega

private theorem normalized_nonsurjective_family_branches {n : ℕ} {S T : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (A : RealChartSpace n →L[ℝ] (V →L[ℝ] W))
    (G : RealChartSpace n → (S →L[ℝ] T)) (hG : ContDiff ℝ ω G)
    (j : Fin n) (k : ℕ) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      {x | x j = 1 ∧ finrank ℝ (A x).ker = k ∧ ¬ Function.Surjective (G x)} =
        ⋃ i, (b i).image := by
  classical
  let e := (cubicKernelCoordinatesEquiv T).toContinuousLinearEquiv
  let F (x : RealChartSpace n) : S →L[ℝ] CubicKernelCoordinates T :=
    e.toContinuousLinearMap.comp (G x)
  have hF : ContDiff ℝ ω F := contDiff_const.clm_comp hG
  have he (x : RealChartSpace n) :
      ¬ Function.Surjective (G x) ↔
        finrank ℝ S < finrank ℝ (CubicKernelCoordinates T) + finrank ℝ (F x).ker := by
    rw [← nonsurj_iff_nullity_cost (F x)]
    apply not_congr
    exact ⟨fun h => e.surjective.comp h,fun h y => by
      obtain ⟨p,hp⟩ := h (e y)
      exact ⟨p,e.injective hp⟩⟩
  let L := {l : ℕ // finrank ℝ S < finrank ℝ (CubicKernelCoordinates T) + l}
  choose I hI b hb using fun l : L => normalized_simultaneous_nullity_branches A F hF j k l.val
  letI (l : L) : Countable (I l) := hI l
  refine ⟨(l : L) × I l,inferInstance,fun i => b i.1 i.2,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hk,hbad⟩
    let l : L := ⟨finrank ℝ (F x).ker,(he x).mp hbad⟩
    have hm : x ∈ {z | z j = 1 ∧ finrank ℝ (A z).ker = k ∧ finrank ℝ (F z).ker = l.val} :=
      ⟨hx,hk,rfl⟩
    obtain ⟨s,hs⟩ := mem_iUnion.mp ((hb l) ▸ hm)
    exact mem_iUnion.mpr ⟨⟨l,s⟩,hs⟩
  · intro hx
    obtain ⟨⟨l,s⟩,hs⟩ := mem_iUnion.mp hx
    have hm : x ∈ {z | z j = 1 ∧ finrank ℝ (A z).ker = k ∧ finrank ℝ (F z).ker = l.val} :=
      (hb l).symm ▸ (mem_iUnion.mpr ⟨s,hs⟩)
    exact ⟨hm.1,hm.2.1,(he x).mpr (hm.2.2.symm ▸ l.property)⟩

private theorem contDiff_sum_fixed_compositions {E Z T U Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (base : Z →L[ℝ] Y) (left : E →L[ℝ] (T →L[ℝ] Y)) (p : Z →L[ℝ] T)
    (right : E →L[ℝ] (U →L[ℝ] Y)) (q : Z →L[ℝ] U) :
    ContDiff ℝ ω (fun x => base + (left x).comp p + (right x).comp q) := by
  have hbase : ContDiff ℝ ω (fun _ : E => base) := contDiff_const
  have hp : ContDiff ℝ ω (fun _ : E => p) := contDiff_const
  have hq : ContDiff ℝ ω (fun _ : E => q) := contDiff_const
  have hl : ContDiff ℝ ω (fun x : E => (left x).comp p) := left.contDiff.clm_comp hp
  have hr : ContDiff ℝ ω (fun x : E => (right x).comp q) := right.contDiff.clm_comp hq
  exact (hbase.add hl).add hr

/-- Every point of a branch has the original normalized direction, the given
kernel dimension, and a genuinely nonsurjective angular Schur map. -/
theorem schurFailureCone_normalized_branches {n : ℕ}
    (A : RealChartSpace n →L[ℝ] (V →L[ℝ] W)) (D : P →L[ℝ] (V →L[ℝ] W))
    (j : Fin n) (k : ℕ) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      {x | x j = 1 ∧ finrank ℝ (A x).ker = k ∧ x ∈ schurFailureCone A D} =
        ⋃ i, (b i).image := by
  have horb : ContDiff ℝ ω (fun B : V →L[ℝ] W => orbitPacket B D) := by
    let pair := ContinuousLinearMap.snd ℝ P ((W →L[ℝ] W) × (V →L[ℝ] V))
    let p := (ContinuousLinearMap.fst ℝ (W →L[ℝ] W) (V →L[ℝ] V)).comp pair
    let q := (ContinuousLinearMap.snd ℝ (W →L[ℝ] W) (V →L[ℝ] V)).comp pair
    let base := D.comp (ContinuousLinearMap.fst ℝ P ((W →L[ℝ] W) × (V →L[ℝ] V)))
    unfold orbitPacket
    exact contDiff_sum_fixed_compositions base (ContinuousLinearMap.compL ℝ V W W).flip p
      (ContinuousLinearMap.compL ℝ V V W) q
  have hsets :
      {x | x j = 1 ∧ finrank ℝ (A x).ker = k ∧ x ∈ schurFailureCone A D} =
      {x | x j = 1 ∧ finrank ℝ (A x).ker = k ∧ ¬ Function.Surjective (orbitPacket (A x) D)} := by
    ext x
    simp only [schurFailureCone, mem_setOf_eq, normal_surjective_iff_orbitPacket]
  rw [hsets]
  exact normalized_nonsurjective_family_branches A (fun x => orbitPacket (A x) D)
    (horb.comp A.contDiff) j k

/-- A square pencil takes invertible values densely as soon as its actual
angular failure cone has empty interior. The displacement is obtained
by prescribing zero nullity in the same Schur chart. -/
theorem dense_invertible_of_schurFailureCone_interior_empty
    (A : X →L[ℝ] (V →L[ℝ] W)) (L : P →L[ℝ] X) (hsquare : finrank ℝ V = finrank ℝ W)
    (hbad : interior (schurFailureCone A (A.comp L)) = ∅) :
    Dense {x | (A x).IsInvertible} := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x,hx,hreg⟩ :=
    (interior_eq_empty_iff_dense_compl.mp hbad).inter_open_nonempty U hU hne
  have honto : Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp L)) := by
    simpa [schurFailureCone] using hreg
  obtain ⟨γ,hγ₀,hγ,hcor⟩ := exact_corank_arc_of_transverse_square_pencil
    (r := 0) (Nat.zero_le (finrank ℝ (A x).ker)) (A x) hsquare rfl (A.comp L) honto
  let f := fun t : ℝ => x + L (γ t)
  have hf : ContinuousAt f 0 := continuousAt_const.add (L.continuous.continuousAt.comp hγ.continuousAt)
  have hf₀ : f 0 = x := by simp [f,hγ₀]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, f t ∈ U :=
    hf.eventually (hU.mem_nhds (hf₀.symm ▸ hx))
  obtain ⟨t,ht,hk⟩ := (hnear.filter_mono nhdsWithin_le_nhds |>.and hcor).exists
  let B := A (f t)
  have hBt : B = A x + (A.comp L) (γ t) := A.map_add x (L (γ t))
  have hker : finrank ℝ B.ker = 0 := by
    rw [hBt]
    exact hk
  have hnull : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ V :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have hinj : Function.Injective B := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  have hsur : Function.Surjective B := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (show finrank ℝ B.range = finrank ℝ W by omega))
  refine ⟨f t,ht,(LinearEquiv.ofBijective B.toLinearMap ⟨hinj,hsur⟩).toContinuousLinearEquiv,?_⟩
  ext v
  rfl

end CriticalEmbedding.SignedPencils.P03

