import CriticalEmbedding.SignedPencils.P04.OpenedPhysicalKernels
import CriticalEmbedding.NewBatch06.FixedMaterialSpectralInputs

/-! # A genuine ordinary Schur opening for the moving physical crossing

The right plane is fixed at the high node, while the second left vector is
c₀+t c₁. A linear pencil of Schur blocks keeps exactly those prescribed
defects near the central pair. One and the same inverse chart realizes it
as actual angular nodes.
-/

noncomputable section
open Filter Topology Module Set GlobalEmbedding.Upgrade
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.NewBatch01
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

private theorem exists_pair_separator {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (a c : Y) (h : LinearIndependent ℝ ![a,c]) :
    ∃ d : Y, ⟪a,d⟫_ℝ = 0 ∧ ⟪c,d⟫_ℝ = 1 := by
  let A := Fintype.linearCombination ℝ ![a,c]
  have hinj : Function.Injective A := linearIndependent_iff_injective_fintypeLinearCombination.mp h
  obtain ⟨f,hf⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let l := (LinearMap.proj (R := ℝ) (i := (1 : Fin 2))).comp f
  let d := (InnerProductSpace.toDual ℝ Y).symm l.toContinuousLinearMap
  have hcoord (i : Fin 2) : l (![a,c] i) = (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1 := by
    have h' := congrArg (fun F : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => F (Pi.single i 1) 1) hf
    simpa [A,l,Fintype.linearCombination_apply_single] using h'
  have read (v : Y) : ⟪v,d⟫_ℝ = l v := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  refine ⟨d,?_,?_⟩
  · rw [read]
    simpa using hcoord 0
  · rw [read]
    simpa using hcoord 1

variable {V H P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Scalar multiplication of a varying real operator can be read as
composition with scalar multiplication on its domain. -/
theorem contDiff_real_smul_operator {A U T : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : A → ℝ} {g : A → U →L[ℝ] T} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun a => f a • g a) := by
  let L : ℝ →L[ℝ] (U →L[ℝ] U) :=
    (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (ContinuousLinearMap.id ℝ U)).toContinuousLinearMap
  have he : (fun a => f a • g a) = fun a => (g a).comp (L (f a)) := by
    funext a
    apply ContinuousLinearMap.ext
    intro u
    change f a • g a u = g a (f a • u)
    exact (map_smul (g a) (f a) u).symm
  rw [he]
  exact hg.clm_comp (L.contDiff.comp hf)

/-- Keep the true right kernel fixed and move the true left defect along
the elected affine line. No matrix family with these kernels is assumed. -/
theorem exists_moving_schur_opening_blocks (B : V →L[ℝ] H)
    (heq : finrank ℝ B.ker = finrank ℝ B.rangeᗮ) (b : Fin 2 → B.ker)
    (hb : LinearIndependent ℝ b) (a c₀ c₁ : B.rangeᗮ) (hc : LinearIndependent ℝ ![a,c₀]) :
    ∃ Z : ℝ → B.ker →L[ℝ] B.rangeᗮ, ContDiff ℝ ∞ Z ∧
      (∀ t ν, Z t (b ν) = 0) ∧
      (∀ t k, ⟪a,Z t k⟫_ℝ = 0 ∧ ⟪c₀ + t • c₁,Z t k⟫_ℝ = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (Z t).ker = Submodule.span ℝ (Set.range b) := by
  let K := Submodule.span ℝ (Set.range b)
  let L := Submodule.span ℝ (Set.range ![a,c₀])
  have hdim : finrank ℝ K = finrank ℝ L := (finrank_span_eq_card hb).trans (finrank_span_eq_card hc).symm
  obtain ⟨Z,hK,hL⟩ := exists_schur_block_with_planes B heq K L hdim
  obtain ⟨d,had,hcd⟩ := exists_pair_separator a c₀ hc
  let α := ⟪c₁,d⟫_ℝ
  let Z₁ := α • Z - ((innerSL ℝ c₁).comp Z).smulRight d
  let pencil (t : ℝ) := Z + t • Z₁
  have zform (t : ℝ) (k : B.ker) :
      pencil t k = (1+t*α) • Z k - (t * ⟪c₁,Z k⟫_ℝ) • d := by
    change Z k + t • (α • Z k - ⟪c₁,Z k⟫_ℝ • d) = _
    rw [add_smul,one_smul,smul_sub,smul_smul,smul_smul]
    abel
  have hz (k : B.ker) : ⟪a,Z k⟫_ℝ = 0 ∧ ⟪c₀,Z k⟫_ℝ = 0 := by
    have hperp : Z k ∈ Lᗮ := hL ▸ ⟨k,rfl⟩
    exact ⟨(L.mem_orthogonal _).mp hperp a (Submodule.subset_span ⟨0,rfl⟩),
      (L.mem_orthogonal _).mp hperp c₀ (Submodule.subset_span ⟨1,rfl⟩)⟩
  have zker (t : ℝ) (k : B.ker) (hk : Z k = 0) : pencil t k = 0 := by
    simp [zform,hk]
  refine ⟨pencil,contDiff_const.add (contDiff_real_smul_operator contDiff_id contDiff_const),?_,?_,?_⟩
  · intro t ν
    apply zker
    change b ν ∈ Z.ker
    rw [hK]
    exact Submodule.subset_span ⟨ν,rfl⟩
  · intro t k
    obtain ⟨hza,hzc⟩ := hz k
    rw [zform]
    constructor
    · simp only [inner_sub_right,real_inner_smul_right,hza,had,mul_zero,sub_self]
    · simp only [inner_sub_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,hzc,hcd,α]
      ring
  · have hnon : ∀ᶠ t in 𝓝 (0:ℝ), 1+t*α ≠ 0 := by
      have hn : (1+(0:ℝ)*α) ≠ 0 := by simp
      exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_ne hn
    filter_upwards [hnon] with t ht
    change (pencil t).ker = K
    rw [← hK]
    ext k
    change pencil t k = 0 ↔ Z k = 0
    refine ⟨fun hk => ?_, zker t k⟩
    have hread := congrArg (fun v : B.rangeᗮ => ⟪c₀,v⟫_ℝ) hk
    rw [zform] at hread hk
    have hterm : t * ⟪c₁,Z k⟫_ℝ = 0 := by
      simp only [inner_sub_right,real_inner_smul_right,(hz k).2,hcd,inner_zero_right,mul_zero,mul_one,zero_sub] at hread
      linarith
    have hzero : (1+t*α) • Z k = 0 := by simpa only [hterm,zero_smul,sub_zero] using hk
    exact (smul_eq_zero.mp hzero).resolve_left ht

/-- At every small nonzero opening the actual pencil has corank two.
The two lifted right vectors and both moving lifted left stresses are
in its true kernels. All three fields are jointly smooth, and the
central line uses exactly the original crossing rather than a new frame. -/
theorem exists_opened_physical_crossing_frames (B : V →L[ℝ] H)
    (D : P →L[ℝ] (V →L[ℝ] H)) (honto : Function.Surjective ((rankQNormalBlock B).comp D))
    (heq : finrank ℝ B.ker = finrank ℝ B.rangeᗮ)
    (b : Fin 2 → B.ker) (hb : LinearIndependent ℝ b)
    (a c₀ c₁ : B.rangeᗮ) (hc : LinearIndependent ℝ ![a,c₀]) :
    ∃ ψ : ℝ × ℝ → P, ∃ right : ℝ × ℝ → Fin 2 → V, ∃ left : ℝ × ℝ → Fin 2 → H,
      (∀ t, ψ (0,t) = 0 ∧ right (0,t) = fun ν => (b ν : V)) ∧
      (∀ t, left (0,t) = ![(a : H),((c₀ + t • c₁ : B.rangeᗮ) : H)]) ∧
      ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ),
        let C := B + D (ψ z)
        ContDiffAt ℝ ∞ ψ z ∧ (∀ ν, ContDiffAt ℝ ∞ (fun y => right y ν) z) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun y => left y i) z) ∧
        Function.Surjective ((rankQNormalBlock C).comp D) ∧
        (∀ ν, C (right z ν) = 0) ∧ (∀ i x, ⟪left z i,C x⟫_ℝ = 0) ∧
        (z.1 ≠ 0 → finrank ℝ C.ker = 2) := by
  classical
  obtain ⟨Z,hsZ,hrZ,hlZ,hkerZ⟩ := exists_moving_schur_opening_blocks B heq b hb a c₀ c₁ hc
  let S := fun x : P => rankQSchur B (B + D x)
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  obtain ⟨ψ,hψ₀,hψ⟩ := exists_smooth_schur_family_lift S ((rankQNormalBlock B).comp D)
    (by simp [S]) ((analyticAt_rankQSchur B B hi).comp_of_eq (analyticAt_const.add (D.analyticAt 0)) (by simp))
    (rankQSchur_hasFDerivAt_add_packet B D) honto (fun z => z.1 • Z z.2)
    (contDiff_real_smul_operator contDiff_fst (hsZ.comp contDiff_snd)) (fun t => zero_smul ℝ (Z t))
  let C := fun z => B + D (ψ z)
  let leftBase (z : ℝ × ℝ) := ![a,c₀ + z.2 • c₁]
  let right := fun z ν => rankQKernelGraph B (C z) (b ν)
  let left := fun z i => schurCokernelGraph B (C z) (leftBase z i)
  have base (t : ℝ) : C (0,t) = B := by simp [C,hψ₀]
  refine ⟨ψ,right,left,fun t => ⟨hψ₀ t,funext fun ν => by simp [right,base]⟩,?_,?_⟩
  · intro t
    funext i
    fin_cases i <;> simp [left,leftBase,base]
  · have hc₀ : Tendsto C (𝓝 ((0,0):ℝ × ℝ)) (𝓝 B) := by
      have h := (hψ 0).self_of_nhds.1.continuousAt
      have h' : ContinuousAt C ((0,0):ℝ × ℝ) := continuousAt_const.add (D.continuous.continuousAt.comp h)
      simpa only [base] using h'.tendsto
    have hinv := (((rankQBlockA_contDiff B).continuous.continuousAt (x := B)).tendsto.comp hc₀).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
    have hsurj := hc₀.eventually ((isOpen_surjective_angular_normal D).mem_nhds honto)
    have hker := (continuous_snd.continuousAt (x := ((0,0):ℝ × ℝ))).tendsto.eventually hkerZ
    filter_upwards [hψ 0,hinv,hsurj,hker] with z hz hpiv hn hK
    have hSch : rankQSchur B (C z) = z.1 • Z z.2 := hz.2
    have hsm : ContDiffAt ℝ ∞ C z := contDiffAt_const.add (D.contDiff.contDiffAt.comp z hz.1)
    have hbase (i : Fin 2) : ContDiff ℝ ∞ (fun z => leftBase z i) := by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const.add (contDiff_snd.smul contDiff_const)
    refine ⟨hz.1,fun ν => (schur_lifted_pair_smooth B C (fun _ => a) (fun _ => b ν) z hsm
      contDiffAt_const contDiffAt_const hpiv).1,fun i => (schur_lifted_pair_smooth B C
        (fun y => leftBase y i) (fun _ => b 0) z hsm (hbase i).contDiffAt contDiffAt_const hpiv).2,
      hn,?_,?_,?_⟩
    · intro ν
      apply (rankQKernelGraph_mem_ker_iff B (C z) hpiv _).mpr
      simp [hSch,hrZ]
    · intro i x
      change ⟪schurCokernelGraph B (C z) (leftBase z i),C z x⟫_ℝ = 0
      rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ hpiv,hSch]
      change ⟪leftBase z i,z.1 • Z z.2 (rankQKernelProjection B x)⟫_ℝ = 0
      have hleft : ⟪leftBase z i,Z z.2 (rankQKernelProjection B x)⟫_ℝ = 0 := by
        fin_cases i
        · exact (hlZ z.2 (rankQKernelProjection B x)).1
        · exact (hlZ z.2 (rankQKernelProjection B x)).2
      rw [real_inner_smul_right,hleft,mul_zero]
    · intro hs
      have hk : (rankQSchur B (C z)).ker = (Z z.2).ker := by
        rw [hSch]
        ext k
        change z.1 • Z z.2 k = 0 ↔ Z z.2 k = 0
        simp [hs]
      change finrank ℝ (C z).ker = 2
      calc
        _ = finrank ℝ (rankQSchur B (C z)).ker := (rankQSchurKernelEquiv B (C z) hpiv).finrank_eq.symm
        _ = 2 := by rw [hk,hK,finrank_span_eq_card hb,Fintype.card_fin]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_moving_schur_opening_blocks
#print axioms CriticalEmbedding.SignedPencils.P04.exists_opened_physical_crossing_frames
