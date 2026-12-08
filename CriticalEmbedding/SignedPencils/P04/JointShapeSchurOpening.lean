import CriticalEmbedding.SignedPencils.P04.MovingAngularTransversality
import CriticalEmbedding.SignedPencils.P04.OpenedMaterialPhase

/-! # A single Schur section for the physical full-shape and opening parameters

The implicit section takes both the physical shape and the requested
normal block as arguments. Substitution of s Z(t) keeps the *whole*
central line at the original high node and makes every nonzero small
opening an actual ordinary point of the changed shape.
-/

noncomputable section
open Filter Topology Module Set GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

private theorem exists_joint_target_section {Y P A : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Y × P → A) (y₀ : Y) (D : P →L[ℝ] A) (hD : Function.Surjective D)
    (h₀ : K (y₀,0) = 0) (hs : ∀ᶠ z in 𝓝 (y₀,0), ContDiffAt ℝ ∞ K z)
    (hv : HasFDerivAt (fun p => K (y₀,p)) D 0) :
    ∃ φ : Y × A → P, φ (y₀,0) = 0 ∧ ∀ᶠ z in 𝓝 (y₀,0),
      ContDiffAt ℝ ∞ φ z ∧ K (z.1,φ z) = z.2 := by
  obtain ⟨R,hR⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  let center : Y × A := (y₀,0)
  let wr := fun z : (Y × A) × A => (z.1.1,R z.2)
  let F := fun z : (Y × A) × A => K (wr z) - z.1.2
  have hw : ContDiff ℝ ∞ wr := (contDiff_fst.comp contDiff_fst).prodMk (R.contDiff.comp contDiff_snd)
  have hwr : wr (center,0) = (y₀,0) := by simp [wr,center]
  have ht : Tendsto wr (𝓝 (center,0)) (𝓝 (y₀,0)) := by
    simpa only [hwr] using (hw.continuous.continuousAt (x := (center,0))).tendsto
  have hF : ∀ᶠ z in 𝓝 (center,0), ContDiffAt ℝ ∞ F z := by
    filter_upwards [ht.eventually hs] with z hz
    exact (hz.comp z hw.contDiffAt).sub (contDiff_snd.comp contDiff_fst).contDiffAt
  have hvertical : HasFDerivAt (fun x : A => F (center,x)) (ContinuousLinearMap.id ℝ A) 0 := by
    have hvR : HasFDerivAt (fun p => K (y₀,p)) D (R 0) := by simpa only [map_zero] using hv
    have h := hvR.comp 0 (R.hasFDerivAt (x := 0))
    simpa only [F,wr,center,sub_zero,hR,Function.comp_def] using h
  have hi : HasFDerivAt (fun x : A => (center,x)) (ContinuousLinearMap.inr ℝ (Y × A) A) 0 :=
    (hasFDerivAt_const center (0:A)).prodMk (hasFDerivAt_id 0)
  have hinv : (fderiv ℝ F (center,0) ∘L ContinuousLinearMap.inr ℝ (Y × A) A).IsInvertible := by
    have h := (hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp 0 hi
    rw [h.unique hvertical]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let g := hF.self_of_nhds.implicitFunction (by simp) hinv
  have hg₀ : g center = 0 := hF.self_of_nhds.implicitFunction_apply_self (by simp) hinv
  have hg := hF.self_of_nhds.contDiffAt_implicitFunction (by simp) hinv
  have hz₀ : F (center,0) = 0 := by simp [F,hwr,center,h₀]
  have hz : ∀ᶠ z in 𝓝 center, F (z,g z) = 0 := by
    simpa only [hz₀] using hF.self_of_nhds.eventually_apply_implicitFunction (by simp) hinv
  have hgs := smoothNear_implicit_branch F g center (by simpa only [hg₀] using hF) hg
    (by simpa only [hg₀] using hinv) hz
  refine ⟨R ∘ g,by change R (g center) = 0; simp [hg₀],?_⟩
  filter_upwards [hgs,hz] with z hs hz
  exact ⟨R.contDiff.contDiffAt.comp z hs,sub_eq_zero.mp hz⟩

variable {V S N P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private abbrev schurNormHom (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

private theorem self_block_invertible {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) :
    (rankQBlockA A A).IsInvertible := by
  rw [rankQBlockA_self]
  exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩

private theorem near_self_shape_pivot {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace T] (A : E →L[ℝ] F) {H : T → E →L[ℝ] F} {o : T}
    (hH : ContinuousAt H o) (base : H o=A) :
    ∀ᶠ t in 𝓝 o,(rankQBlockA A (H t)).IsInvertible := by
  have c := (rankQBlockA_contDiff A).continuous.continuousAt.comp hH
  apply c.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds ?_)
  change (rankQBlockA A (H o)).IsInvertible
  rw [base]
  exact self_block_invertible A

/-- Solve the very Schur equations of the pulled moving shape for arbitrary
nearby normal targets. The actual angular variable remains in range D. -/
theorem exists_shape_schur_target_section (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D))) :
    let B := mixedStressRieszPencil j C₀ u
    ∃ φ : schurNormHom S N × schurNormHom B.ker B.rangeᗮ → P, φ (C₀,0) = 0 ∧
      ∀ᶠ z in 𝓝 (C₀,0), ContDiffAt ℝ ∞ φ z ∧
        rankQSchur B (shapeTrivializedPencil j C₀ z.1 (u + D (φ z))) = z.2 := by
  let B := mixedStressRieszPencil j C₀ u
  let L := (mixedStressRieszPencil j C₀).comp D
  let F := fun z : (S →L[ℝ] N) × P => shapeTrivializedPencil j C₀ z.1 (u + D z.2)
  let K := fun z => rankQSchur B (F z)
  have h₀ (p : P) : F (C₀,p) = B + L p := by
    rw [show F (C₀,p) = mixedStressRieszPencil j C₀ (u + D p) from shapeTrivializedPencil_self _ _ _]
    exact map_add _ _ _
  have hshape := near_self_shape_pivot C₀ (H:=Prod.fst) (o:=(C₀,(0:P))) continuousAt_fst rfl
  have hF : ∀ᶠ z in 𝓝 (C₀,(0:P)), ContDiffAt ℝ ∞ F z := by
    filter_upwards [hshape] with z hz
    exact (shapeTrivializedPencil_smooth j C₀ z.1 hz _).comp z
      (contDiffAt_fst.prodMk (contDiffAt_const.add (D.contDiff.contDiffAt.comp z contDiffAt_snd)))
  have hFB : F (C₀,0) = B := by simp [h₀]
  have hv := near_self_shape_pivot B (H:=F) (o:=(C₀,(0:P))) hF.self_of_nhds.continuousAt hFB
  have hK : ∀ᶠ z in 𝓝 (C₀,(0:P)), ContDiffAt ℝ ∞ K z := by
    filter_upwards [hF,hv] with z h hz
    exact (rankQSchur_contDiffAt B _ hz).comp z h
  have hd : HasFDerivAt (fun p => K (C₀,p)) ((rankQNormalBlock B).comp L) 0 := by
    simpa only [K,h₀] using rankQSchur_hasFDerivAt_add_packet B L
  exact exists_joint_target_section K C₀ _ hn (by simp [K,hFB]) hK hd

private theorem opening_kernel_dimensions (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S=finrank ℝ N + finrank ℝ V)
    (B : StrongDual ℝ V →L[ℝ] C₀.ker) : finrank ℝ B.ker=finrank ℝ B.rangeᗮ := by
  have hdual : finrank ℝ (StrongDual ℝ V)=finrank ℝ V := by
    let f : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
    exact f.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hN : finrank ℝ C₀.range=finrank ℝ N := by
    rw [show C₀.range=⊤ from LinearMap.range_eq_top.mpr hC,finrank_top]
  have hs := C₀.toLinearMap.finrank_range_add_finrank_ker
  have hb := B.toLinearMap.finrank_range_add_finrank_ker
  have ho := B.range.finrank_add_finrank_orthogonal
  change finrank ℝ C₀.range + finrank ℝ C₀.ker = finrank ℝ S at hs
  change finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ (StrongDual ℝ V) at hb
  omega

private abbrev OpeningDomain (S N : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] := (schurNormHom S N × ℝ) × ℝ

private theorem opening_section_germs
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀)
    (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (Z : ℝ → schurNormHom (mixedStressRieszPencil j C₀ u).ker (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (hsZ : ContDiff ℝ ∞ Z)
    (φ : schurNormHom S N × schurNormHom (mixedStressRieszPencil j C₀ u).ker
      (mixedStressRieszPencil j C₀ u).rangeᗮ → P) (hφ₀ : φ (C₀,0) = 0)
    (hφ : ∀ᶠ w in 𝓝 (C₀,0), ContDiffAt ℝ ∞ φ w ∧
      rankQSchur (mixedStressRieszPencil j C₀ u)
        (shapeTrivializedPencil j C₀ w.1 (u + D (φ w))) = w.2) :
    let B := mixedStressRieszPencil j C₀ u
    let ξ := fun z : OpeningDomain S N => u + D (φ (z.1.1,z.1.2 • Z z.2))
    let A := fun z : OpeningDomain S N => shapeTrivializedPencil j C₀ z.1.1 (ξ z)
    (∀ t,ξ ((C₀,0),t) = u ∧ A ((C₀,0),t) = B) ∧
      ∀ᶠ z : OpeningDomain S N in 𝓝 ((C₀,0),0),
        Function.Surjective z.1.1 ∧ ContDiffAt ℝ ∞ ξ z ∧ ContDiffAt ℝ ∞ A z ∧
        (rankQBlockA C₀ z.1.1).IsInvertible ∧ (rankQBlockA B (A z)).IsInvertible ∧
        rankQSchur B (A z) = z.1.2 • Z z.2 ∧
        0 < sign * mixedStressCovector j (ξ z) (ξ z) (rankQKernelGraph C₀ z.1.1 σ) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1 (ξ z))).comp
          ((mixedStressRieszPencil j z.1.1).comp D)) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1 (ξ z))).comp
          (mixedStressRieszPencil j z.1.1)) := by
  let B := mixedStressRieszPencil j C₀ u
  let o : OpeningDomain S N := ((C₀,0),0)
  let C := fun z : OpeningDomain S N => z.1.1
  let w := fun z : OpeningDomain S N => (C z,z.1.2 • Z z.2)
  let ξ := fun z => u + D (φ (w z))
  let A := fun z => shapeTrivializedPencil j C₀ (C z) (ξ z)
  let τ := fun z => rankQKernelGraph C₀ (C z) σ
  have hCs : ContDiff ℝ ∞ C := contDiff_fst.comp contDiff_fst
  have hw : ContDiff ℝ ∞ w := hCs.prodMk (contDiff_real_smul_operator (contDiff_snd.comp contDiff_fst) (hsZ.comp contDiff_snd))
  have hw₀ (t : ℝ) : w ((C₀,0),t) = (C₀,0) := Prod.ext rfl (zero_smul ℝ (Z t))
  have hξ₀ (t : ℝ) : ξ ((C₀,0),t) = u := by change u + D (φ (w _)) = u; rw [hw₀,hφ₀,map_zero,add_zero]
  have hA₀ (t : ℝ) : A ((C₀,0),t) = B := by
    change shapeTrivializedPencil j C₀ C₀ (ξ _) = B
    rw [hξ₀,shapeTrivializedPencil_self]
  have hwlim : Tendsto w (𝓝 o) (𝓝 (C₀,0)) := by
    simpa only [o,hw₀] using (hw.continuous.continuousAt (x := o)).tendsto
  have hp := hwlim.eventually hφ
  have hshape := near_self_shape_pivot C₀ (H:=C) (o:=o) hCs.continuous.continuousAt rfl
  have hsurj := (hCs.continuous.continuousAt (x := o)).eventually
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds hC)
  have hs : ∀ᶠ z in 𝓝 o, ContDiffAt ℝ ∞ ξ z ∧ ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ τ z := by
    filter_upwards [hp,hshape] with z h hz
    have hξ : ContDiffAt ℝ ∞ ξ z := contDiffAt_const.add (D.contDiff.contDiffAt.comp z (h.1.comp z hw.contDiffAt))
    have hA : ContDiffAt ℝ ∞ A z := ContDiffAt.comp
      (f:=fun t : OpeningDomain S N => (C t,ξ t))
      (g:=fun t : (S→L[ℝ] N) × StrongDual ℝ V => shapeTrivializedPencil j C₀ t.1 t.2) z
      (shapeTrivializedPencil_smooth j C₀ (C z) hz (ξ z)) (hCs.contDiffAt.prodMk hξ)
    exact ⟨hξ,hA,
      ((schur_graphs_smooth_at_pivot C₀ (C z) hz).1.comp z hCs.contDiffAt).clm_apply contDiffAt_const⟩
  have hlim : Tendsto (fun z => (C z,ξ z)) (𝓝 o) (𝓝 (C₀,u)) := by
    simpa only [o,C,hξ₀] using ((hCs.continuous.continuousAt (x:=o)).prodMk hs.self_of_nhds.1.continuousAt).tendsto
  have hang := hlim.eventually (eventually_actual_shape_angular_transverse j C₀ hC u D hn)
  have hpiv := near_self_shape_pivot B (H:=A) (o:=o) hs.self_of_nhds.2.1.continuousAt (hA₀ 0)
  have hpos : ContinuousAt (fun z => sign * mixedStressCovector j (ξ z) (ξ z) (τ z)) o :=
    continuousAt_const.mul ((((ambientMixedAngularPencil j).continuous.continuousAt.comp
      hs.self_of_nhds.1.continuousAt).clm_apply hs.self_of_nhds.1.continuousAt).clm_apply
      hs.self_of_nhds.2.2.continuousAt)
  have hsg := hpos.eventually (isOpen_Ioi.mem_nhds (show 0 < sign * mixedStressCovector j
    (ξ o) (ξ o) (τ o) by simpa only [o,hξ₀,τ,C,openedKernelGraph_self,mixedStressPencil_apply,mixedStressCovector_apply] using hsign))
  refine ⟨fun t => ⟨hξ₀ t,hA₀ t⟩,?_⟩
  filter_upwards [hs,hp,hshape,hpiv,hsg,hsurj,hang] with z hz he hc hb hg ho ha
  exact ⟨ho,hz.1,hz.2.1,hc,hb,he.2,hg,ha⟩

private theorem opening_graph_nulls {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (B A : X →L[ℝ] H) (pivot : (rankQBlockA B A).IsInvertible)
    (b : Fin 2 → B.ker) (hb : LinearIndependent ℝ b) (v : Fin 2 → B.rangeᗮ)
    (Z : B.ker →L[ℝ] B.rangeᗮ) (s : ℝ) (schur : rankQSchur B A = s • Z)
    (right : ∀ i,Z (b i) = 0) (left : ∀ i k,⟪v i,Z k⟫_ℝ = 0)
    (ker : Z.ker = Submodule.span ℝ (Set.range b)) :
    (∀ i,rankQKernelGraph B A (b i) ∈ A.ker) ∧
    (∀ i x,⟪schurCokernelGraph B A (v i),A x⟫_ℝ = 0) ∧
    (s ≠ 0 → finrank ℝ A.ker = 2) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    apply (rankQKernelGraph_mem_ker_iff B A pivot (b i)).mpr
    rw [schur]
    change s • Z (b i) = 0
    rw [right,smul_zero]
  · intro i x
    rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ pivot,schur]
    change ⟪v i,s • Z (rankQKernelProjection B x)⟫_ℝ = 0
    rw [real_inner_smul_right,left,mul_zero]
  · intro hs
    have hk : (rankQSchur B A).ker = Z.ker := by
      rw [schur]
      ext k
      change s • Z k = 0 ↔ Z k = 0
      simp [hs]
    exact (rankQSchurKernelEquiv B A pivot).finrank_eq.symm.trans
      (by rw [hk,ker,finrank_span_eq_card hb,Fintype.card_fin])

private theorem material_stress_coordinate_inverse {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype κ] [DecidableEq κ]
    (L : Submodule ℝ H) (target : Basis κ ℝ L) (a : κ → ℝ) :
    (InnerProductSpace.toDual ℝ H).symm ((target.dualBasis.equivFun.symm a).toContinuousLinearMap.comp
      L.orthogonalProjectionOnto) = (materialStressCoordinates target a : H) := by
  exact (congrArg (InnerProductSpace.toDual ℝ H).symm (materialStressCoordinates_as_row L target a).symm).trans
    ((InnerProductSpace.toDual ℝ H).symm_apply_apply _)

private theorem opening_center_stress_pair {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype κ] [DecidableEq κ]
    (L : Submodule ℝ H) (target : Basis κ ℝ L) (a c₀ c₁ : κ→ℝ) (t : ℝ) (i : Fin 2) :
    let e := materialStressCoordinates target
    let row := fun x : κ→ℝ => (target.dualBasis.equivFun.symm x).toContinuousLinearMap.comp
      L.orthogonalProjectionOnto
    ((![e a,e c₀+t • e c₁] i : L) : H)=
      (InnerProductSpace.toDual ℝ H).symm (![row a,row (c₀+t • c₁)] i) := by
  intro e row
  fin_cases i
  · exact (material_stress_coordinate_inverse L target a).symm
  · change ((e c₀ + t • e c₁ : L) : H)=(InnerProductSpace.toDual ℝ H).symm (row (c₀+t • c₁))
    rw [←map_smul e,←map_add e]
    exact (material_stress_coordinate_inverse L target (c₀+t • c₁)).symm

private theorem opening_physical_nulls (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ C : S→L[ℝ] N) (hC : Function.Surjective C₀) (hp : (rankQBlockA C₀ C).IsInvertible)
    (ξ : StrongDual ℝ V) (r : Fin 2→StrongDual ℝ V) (q : Fin 2→C₀.ker) (s : ℝ)
    (right : ∀ i,r i∈(shapeTrivializedPencil j C₀ C ξ).ker)
    (left : ∀ i β,⟪q i,shapeTrivializedPencil j C₀ C ξ β⟫_ℝ=0)
    (corank : s≠0 → finrank ℝ (shapeTrivializedPencil j C₀ C ξ).ker=2) :
    (∀ i,mixedStressPencil j C ξ (r i)=0) ∧
    (∀ i,rankQKernelGraph C₀ C (q i)∈C.ker ∧
      ∀ β,mixedStressCovector j ξ β (rankQKernelGraph C₀ C (q i))=0) ∧
    (s≠0 → finrank ℝ (mixedStressPencil j C ξ).ker=2) := by
  have kernels := shapeTrivializedPencil_ker j C₀ C hC hp ξ
  have image := shape_kernel_graph_range C₀ C hC hp
  refine ⟨?_,?_,?_⟩
  · intro i
    change r i∈(mixedStressPencil j C ξ).ker
    rw [←kernels]
    exact right i
  · intro i
    refine ⟨image ▸ ⟨q i,rfl⟩,?_⟩
    intro β
    rw [←shapeTrivializedPencil_read,real_inner_comm]
    exact left i β
  · rwa [←kernels]

private theorem opening_coordinate_blocks {X H κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype κ] [DecidableEq κ] (B : X →L[ℝ] H)
    (heq : finrank ℝ B.ker = finrank ℝ B.rangeᗮ)
    (b : Fin 2 → B.ker) (hb : LinearIndependent ℝ b) (target : Basis κ ℝ B.rangeᗮ)
    (a c₀ c₁ : κ→ℝ) (hc : LinearIndependent ℝ ![a,c₀]) :
    let e := materialStressCoordinates target
    ∃ Z : ℝ → B.ker →L[ℝ] B.rangeᗮ, ContDiff ℝ ∞ Z ∧
      (∀ t i, Z t (b i)=0) ∧
      (∀ t k, ⟪e a,Z t k⟫_ℝ=0 ∧ ⟪e c₀+t • e c₁,Z t k⟫_ℝ=0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (Z t).ker=Submodule.span ℝ (Set.range b) := by
  intro e
  have h := hc.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hvec : e ∘ ![a,c₀] = ![e a,e c₀] := by funext i; fin_cases i <;> rfl
  have hlin : LinearIndependent ℝ ![e a,e c₀] := by
    simpa only [LinearEquiv.coe_toLinearMap,hvec] using h
  exact exists_moving_schur_opening_blocks B heq b hb (e a) (e c₀) (e c₁) hlin

private def OpeningGraphReads {T X H : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : T → X →L[ℝ] H) (r : T → Fin 2 → X) (q : T → Fin 2 → H) (s : ℝ) (z : T) : Prop :=
  (∀ i, ContDiffAt ℝ ∞ (fun y => r y i) z) ∧
  (∀ i, ContDiffAt ℝ ∞ (fun y => q y i) z) ∧
  (∀ i, r z i ∈ (A z).ker) ∧ (∀ i x, ⟪q z i,A z x⟫_ℝ = 0) ∧
  (s ≠ 0 → finrank ℝ (A z).ker = 2)

private theorem opening_graph_sections {T X H : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (B : X →L[ℝ] H) (A : T → X →L[ℝ] H) (o : T) (line : ℝ → T)
    (s t : T → ℝ) (ht : ContDiff ℝ ∞ t) (h₀ : t o = 0)
    (central : ∀ h, A (line h) = B) (onLine : ∀ h, t (line h) = h)
    (b : Fin 2 → B.ker) (hb : LinearIndependent ℝ b) (a c₀ c₁ : B.rangeᗮ)
    (Z : ℝ → B.ker →L[ℝ] B.rangeᗮ)
    (right : ∀ h i, Z h (b i) = 0)
    (left : ∀ h k, ⟪a,Z h k⟫_ℝ = 0 ∧ ⟪c₀+h • c₁,Z h k⟫_ℝ = 0)
    (kernel : ∀ᶠ h in 𝓝 (0:ℝ), (Z h).ker = Submodule.span ℝ (Set.range b))
    (germ : ∀ᶠ z in 𝓝 o, ContDiffAt ℝ ∞ A z ∧
      (rankQBlockA B (A z)).IsInvertible ∧ rankQSchur B (A z) = s z • Z (t z)) :
    ∃ r : T → Fin 2 → X, ∃ q : T → Fin 2 → H,
      (∀ h i, r (line h) i = (b i : X)) ∧
      (∀ h i, q (line h) i = ((![a,c₀+h • c₁] i : B.rangeᗮ) : H)) ∧
      ∀ᶠ z in 𝓝 o, OpeningGraphReads A r q (s z) z := by
  let v (z : T) : Fin 2 → B.rangeᗮ := ![a,c₀+t z • c₁]
  let r (z : T) (i : Fin 2) : X := rankQKernelGraph B (A z) (b i)
  let q (z : T) (i : Fin 2) : H := schurCokernelGraph B (A z) (v z i)
  have hv (i : Fin 2) : ContDiff ℝ ∞ (fun z => v z i) := by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.add (ht.smul contDiff_const)
  have tend : Tendsto t (𝓝 o) (𝓝 (0:ℝ)) := h₀ ▸ (ht.continuous.continuousAt (x:=o)).tendsto
  refine ⟨r,q,?_,?_,?_⟩
  · intro h i
    simp only [r,central,openedKernelGraph_self]
  · intro h i
    simp only [q,central,schurCokernelGraph_self,v,onLine]
  · filter_upwards [germ,tend.eventually kernel] with z hz hK
    obtain ⟨smooth,pivot,schur⟩ := hz
    have pair (i : Fin 2) := schur_lifted_pair_smooth B A (fun w => v w i) (fun _ => b i)
      z smooth (hv i).contDiffAt contDiffAt_const pivot
    have annihilate (i : Fin 2) (k : B.ker) : ⟪v z i,Z (t z) k⟫_ℝ = 0 := by
      fin_cases i
      · exact (left (t z) k).1
      · exact (left (t z) k).2
    have nulls := opening_graph_nulls B (A z) pivot b hb (v z) (Z (t z)) (s z)
      schur (right (t z)) annihilate hK
    exact ⟨fun i => (pair i).1,fun i => (pair i).2,nulls⟩

private theorem opening_material_graph_reads (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀)
    (ξ : OpeningDomain S N → StrongDual ℝ V)
    (r : OpeningDomain S N → Fin 2 → StrongDual ℝ V)
    (q : OpeningDomain S N → Fin 2 → C₀.ker)
    (z : OpeningDomain S N) (hp : (rankQBlockA C₀ z.1.1).IsInvertible)
    (graph : OpeningGraphReads (fun w : OpeningDomain S N => shapeTrivializedPencil j C₀ w.1.1 (ξ w))
      r q z.1.2 z) :
    let Q := fun (w : OpeningDomain S N) (i : Fin 2) => rankQKernelGraph C₀ w.1.1 (q w i)
    (∀ i, ContDiffAt ℝ ∞ (fun w => r w i) z) ∧
    (∀ i, ContDiffAt ℝ ∞ (fun w => Q w i) z) ∧
    (∀ i, mixedStressPencil j z.1.1 (ξ z) (r z i) = 0) ∧
    (∀ i, Q z i ∈ z.1.1.ker ∧ ∀ β, mixedStressCovector j (ξ z) β (Q z i) = 0) ∧
    (z.1.2 ≠ 0 → finrank ℝ (mixedStressPencil j z.1.1 (ξ z)).ker = 2) := by
  intro Q
  obtain ⟨hsr,hsq,hr,hl,hk⟩ := graph
  have proj : ContDiffAt ℝ ∞ (fun w : OpeningDomain S N => w.1.1) z :=
    (contDiff_fst.comp contDiff_fst).contDiffAt
  have graphMap : ContDiffAt ℝ ∞ (fun w : OpeningDomain S N => rankQKernelGraph C₀ w.1.1) z :=
    ContDiffAt.comp (f:=fun w : OpeningDomain S N => w.1.1)
      (g:=fun F : S→L[ℝ] N => rankQKernelGraph C₀ F) z
      (schur_graphs_smooth_at_pivot C₀ z.1.1 hp).1 proj
  have smoothQ (i : Fin 2) : ContDiffAt ℝ ∞ (fun w => Q w i) z := by
    change ContDiffAt ℝ ∞ (fun w : OpeningDomain S N => (rankQKernelGraph C₀ w.1.1) (q w i)) z
    exact graphMap.clm_apply (hsq i)
  exact ⟨hsr,smoothQ,opening_physical_nulls j C₀ z.1.1 hC hp (ξ z) (r z) (q z) z.1.2 hr hl hk⟩

private def PhysicalOpeningGeometry (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (r₀ : Fin 2 → StrongDual ℝ V) (Q₀ : ℝ → Fin 2 → S) : Prop :=
  let J := OpeningDomain S N
  ∃ p : J → P, ∃ r : J → Fin 2 → StrongDual ℝ V, ∃ Q : J → Fin 2 → S,
      let ξ := fun z => u + D (p z)
      (∀ t, ξ ((C₀,0),t) = u ∧ r ((C₀,0),t) = r₀) ∧
      (∀ t i, Q ((C₀,0),t) i =
        Q₀ t i) ∧
      ∀ᶠ z : J in 𝓝 ((C₀,0),0),
        Function.Surjective z.1.1 ∧ ContDiffAt ℝ ∞ ξ z ∧
        (∀ i, ContDiffAt ℝ ∞ (fun y => r y i) z) ∧ (∀ i, ContDiffAt ℝ ∞ (fun y => Q y i) z) ∧
        (rankQKernelGraph C₀ z.1.1).range = z.1.1.ker ∧
        rankQKernelGraph C₀ z.1.1 σ ∈ z.1.1.ker ∧
        0 < sign * mixedStressCovector j (ξ z) (ξ z) (rankQKernelGraph C₀ z.1.1 σ) ∧
        (∀ i, mixedStressPencil j z.1.1 (ξ z) (r z i) = 0) ∧
        (∀ i, Q z i ∈ z.1.1.ker ∧ ∀ β, mixedStressCovector j (ξ z) β (Q z i) = 0) ∧
        (z.1.2 ≠ 0 → finrank ℝ (mixedStressPencil j z.1.1 (ξ z)).ker = 2) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1 (ξ z))).comp
          ((mixedStressRieszPencil j z.1.1).comp D)) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1 (ξ z))).comp
          (mixedStressRieszPencil j z.1.1))

private theorem assemble_full_shape_opening_geometry {κ : Type*} [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀)
    (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C₀ u).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (a c₀ c₁ : κ → ℝ)
    (Z : ℝ → schurNormHom (mixedStressRieszPencil j C₀ u).ker (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (hsZ : ContDiff ℝ ∞ Z) (hrZ : ∀ t i, Z t (b i)=0)
    (hlZ : ∀ t k, ⟪materialStressCoordinates target a,Z t k⟫_ℝ=0 ∧
      ⟪materialStressCoordinates target c₀+t • materialStressCoordinates target c₁,Z t k⟫_ℝ=0)
    (hkerZ : ∀ᶠ t in 𝓝 (0:ℝ), (Z t).ker=Submodule.span ℝ (Set.range b))
    (φ : schurNormHom S N × schurNormHom (mixedStressRieszPencil j C₀ u).ker
      (mixedStressRieszPencil j C₀ u).rangeᗮ → P)
    (hφ₀ : φ (C₀,0)=0)
    (hφ : ∀ᶠ w in 𝓝 (C₀,0), ContDiffAt ℝ ∞ φ w ∧
      rankQSchur (mixedStressRieszPencil j C₀ u)
        (shapeTrivializedPencil j C₀ w.1 (u + D (φ w))) = w.2) :
    let B := mixedStressRieszPencil j C₀ u
    let row := fun x : κ → ℝ => (target.dualBasis.equivFun.symm x).toContinuousLinearMap.comp
      B.rangeᗮ.orthogonalProjectionOnto
    PhysicalOpeningGeometry j C₀ u D σ sign (fun i => (b i : StrongDual ℝ V))
      (fun t i => (((InnerProductSpace.toDual ℝ C₀.ker).symm (![row a,row (c₀+t • c₁)] i)) : S)) := by
  classical
  intro B row
  let J := OpeningDomain S N
  let e := materialStressCoordinates target
  let o : J := ((C₀,0),0)
  let line (t : ℝ) : J := ((C₀,0),t)
  let p (z : J) : P := φ (z.1.1,z.1.2 • Z z.2)
  let ξ (z : J) : StrongDual ℝ V := u + D (p z)
  let A (z : J) : StrongDual ℝ V →L[ℝ] C₀.ker := shapeTrivializedPencil j C₀ z.1.1 (ξ z)
  obtain ⟨center,germ⟩ := opening_section_germs j C₀ hC u D σ sign hsign hn Z hsZ φ hφ₀ hφ
  have hA₀ (t : ℝ) : A (line t) = B := (center t).2
  have openGraph : ∀ᶠ z : J in 𝓝 o, ContDiffAt ℝ ∞ A z ∧
      (rankQBlockA B (A z)).IsInvertible ∧ rankQSchur B (A z) = z.1.2 • Z z.2 :=
    germ.mono fun _ g => ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1⟩
  obtain ⟨r,q,rc,qc,graphs⟩ := opening_graph_sections B A o line (fun z : J => z.1.2)
    (fun z : J => z.2) contDiff_snd rfl hA₀ (fun _ => rfl) b hb (e a) (e c₀) (e c₁)
    Z hrZ hlZ hkerZ openGraph
  let Q (z : J) (i : Fin 2) : S := rankQKernelGraph C₀ z.1.1 (q z i)
  refine ⟨p,r,Q,fun t => ⟨(center t).1,funext (rc t)⟩,?_,?_⟩
  · intro t i
    change rankQKernelGraph C₀ C₀ (q (line t) i) = _
    rw [openedKernelGraph_self,qc]
    exact congrArg (fun k : C₀.ker => (k:S)) (opening_center_stress_pair B.rangeᗮ target a c₀ c₁ t i)
  · filter_upwards [germ,graphs] with z localData graph
    obtain ⟨surj,smooth,_,pivot,_,_,pos,angular⟩ := localData
    obtain ⟨rs,qs,right,left,rank⟩ := opening_material_graph_reads j C₀ hC ξ r q z pivot graph
    have image := shape_kernel_graph_range C₀ z.1.1 hC pivot
    exact ⟨surj,smooth,rs,qs,image,image ▸ ⟨σ,rfl⟩,pos,right,left,rank,angular⟩

/-- All shapes and times use one angular section. The ambient stress vectors
land in the actual shape kernel along the entire graph. At zero opening and
the reference shape, the complete central crossing is exactly recovered. -/
theorem exists_full_shape_opening_geometry {κ : Type*} [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C₀ u).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (a c₀ c₁ : κ → ℝ) (hc : LinearIndependent ℝ ![a,c₀]) :
    let J := ((S →L[ℝ] N) × ℝ) × ℝ
    let B := mixedStressRieszPencil j C₀ u
    let row := fun v : κ → ℝ => (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp
      B.rangeᗮ.orthogonalProjectionOnto
    ∃ p : J → P, ∃ r : J → Fin 2 → StrongDual ℝ V, ∃ Q : J → Fin 2 → S,
      let ξ := fun z => u + D (p z)
      (∀ t, ξ ((C₀,0),t) = u ∧ r ((C₀,0),t) = fun ν => (b ν : StrongDual ℝ V)) ∧
      (∀ t i, Q ((C₀,0),t) i =
        (((InnerProductSpace.toDual ℝ C₀.ker).symm (![row a,row (c₀+t • c₁)] i)) : S)) ∧
      ∀ᶠ z : J in 𝓝 ((C₀,0),0),
        Function.Surjective z.1.1 ∧ ContDiffAt ℝ ∞ ξ z ∧
        (∀ i, ContDiffAt ℝ ∞ (fun y => r y i) z) ∧ (∀ i, ContDiffAt ℝ ∞ (fun y => Q y i) z) ∧
        (rankQKernelGraph C₀ z.1.1).range = z.1.1.ker ∧
        rankQKernelGraph C₀ z.1.1 σ ∈ z.1.1.ker ∧
        0 < sign * mixedStressCovector j (ξ z) (ξ z) (rankQKernelGraph C₀ z.1.1 σ) ∧
        (∀ i, mixedStressPencil j z.1.1 (ξ z) (r z i) = 0) ∧
        (∀ i, Q z i ∈ z.1.1.ker ∧ ∀ β, mixedStressCovector j (ξ z) β (Q z i) = 0) ∧
        (z.1.2 ≠ 0 → finrank ℝ (mixedStressPencil j z.1.1 (ξ z)).ker = 2) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1 (ξ z))).comp
          ((mixedStressRieszPencil j z.1.1).comp D)) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1 (ξ z))).comp
          (mixedStressRieszPencil j z.1.1)) := by
  classical
  intro J B row
  have heq := opening_kernel_dimensions C₀ hC hdim B
  obtain ⟨Z,hsZ,hrZ,hlZ,hkerZ⟩ := opening_coordinate_blocks B heq b hb target a c₀ c₁ hc
  obtain ⟨φ,hφ₀,hφ⟩ := exists_shape_schur_target_section j C₀ u D hn
  exact assemble_full_shape_opening_geometry j C₀ hC u D σ sign hsign hn b hb target a c₀ c₁
    Z hsZ hrZ hlZ hkerZ φ hφ₀ hφ

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_shape_schur_target_section
#print axioms CriticalEmbedding.SignedPencils.P04.exists_full_shape_opening_geometry
