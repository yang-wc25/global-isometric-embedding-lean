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
  let J := ((S →L[ℝ] N) × ℝ) × ℝ
  let o : J := ((C₀,0),0)
  let B := mixedStressRieszPencil j C₀ u
  let e := materialStressCoordinates target
  have heq := opening_kernel_dimensions C₀ hC hdim B
  have hlin : LinearIndependent ℝ ![e a,e c₀] := by
    have h := hc.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    have hvec : e ∘ ![a,c₀] = ![e a,e c₀] := by funext i; fin_cases i <;> rfl
    simpa only [LinearEquiv.coe_toLinearMap,hvec] using h
  obtain ⟨Z,hsZ,hrZ,hlZ,hkerZ⟩ := exists_moving_schur_opening_blocks B heq b hb (e a) (e c₀) (e c₁) hlin
  obtain ⟨φ,hφ₀,hφ⟩ := exists_shape_schur_target_section j C₀ u D hn
  let C : J → (S →L[ℝ] N) := fun z => z.1.1
  let w := fun z : J => (C z,z.1.2 • Z z.2)
  let p := φ ∘ w
  let ξ := fun z => u + D (p z)
  let A := fun z => shapeTrivializedPencil j C₀ (C z) (ξ z)
  let v := fun z : J => ![e a,e c₀ + z.2 • e c₁]
  let r := fun z ν => rankQKernelGraph B (A z) (b ν)
  let q := fun z i => schurCokernelGraph B (A z) (v z i)
  let Q := fun z i => rankQKernelGraph C₀ (C z) (q z i)
  let τ := fun z => rankQKernelGraph C₀ (C z) σ
  have hCs : ContDiff ℝ ∞ C := contDiff_fst.comp contDiff_fst
  have hw : ContDiff ℝ ∞ w := hCs.prodMk (contDiff_real_smul_operator (contDiff_snd.comp contDiff_fst) (hsZ.comp contDiff_snd))
  have hw₀ (t : ℝ) : w ((C₀,0),t) = (C₀,0) := Prod.ext rfl (zero_smul ℝ (Z t))
  have hp₀ (t : ℝ) : p ((C₀,0),t) = 0 := by simp [p,hw₀,hφ₀]
  have hξ₀ (t : ℝ) : ξ ((C₀,0),t) = u := by simp [ξ,hp₀]
  have hA₀ (t : ℝ) : A ((C₀,0),t) = B := by simp [A,C,hξ₀,shapeTrivializedPencil_self,B]
  have hwlim : Tendsto w (𝓝 o) (𝓝 (C₀,0)) := by
    simpa only [o,hw₀] using (hw.continuous.continuousAt (x := o)).tendsto
  have hp := hwlim.eventually hφ
  have hshape := near_self_shape_pivot C₀ (H:=C) (o:=o) hCs.continuous.continuousAt rfl
  have hsurj := (hCs.continuous.continuousAt (x := o)).eventually
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds hC)
  have hs : ∀ᶠ z in 𝓝 o, ContDiffAt ℝ ∞ ξ z ∧ ContDiffAt ℝ ∞ A z ∧
      ContDiffAt ℝ ∞ τ z := by
    filter_upwards [hp,hshape] with z h hz
    have hξ : ContDiffAt ℝ ∞ ξ z := contDiffAt_const.add (D.contDiff.contDiffAt.comp z (h.1.comp z hw.contDiffAt))
    exact ⟨hξ,(shapeTrivializedPencil_smooth j C₀ (C z) hz _).comp z (hCs.contDiffAt.prodMk hξ),
      ((schur_graphs_smooth_at_pivot C₀ (C z) hz).1.comp z hCs.contDiffAt).clm_apply contDiffAt_const⟩
  have hanglim : Tendsto (fun z : J => (C z,ξ z)) (𝓝 o) (𝓝 (C₀,u)) := by
    simpa only [o,C,hξ₀] using (hCs.continuous.continuousAt.prodMk hs.self_of_nhds.1.continuousAt).tendsto
  have hang := hanglim.eventually (eventually_actual_shape_angular_transverse j C₀ hC u D hn)
  have hAlim : Tendsto A (𝓝 o) (𝓝 B) := by
    simpa only [o,hA₀] using hs.self_of_nhds.2.1.continuousAt.tendsto
  have hpiv := near_self_shape_pivot B (H:=A) (o:=o) hs.self_of_nhds.2.1.continuousAt (hA₀ 0)
  have htime := (continuous_snd.continuousAt (x := o)).tendsto.eventually hkerZ
  have hpos : ContinuousAt (fun z => sign * mixedStressCovector j (ξ z) (ξ z) (τ z)) o :=
    continuousAt_const.mul ((((ambientMixedAngularPencil j).continuous.continuousAt.comp
      hs.self_of_nhds.1.continuousAt).clm_apply hs.self_of_nhds.1.continuousAt).clm_apply
      hs.self_of_nhds.2.2.continuousAt)
  have hsg := hpos.eventually (isOpen_Ioi.mem_nhds (show 0 < sign * mixedStressCovector j
    (ξ o) (ξ o) (τ o) by simpa only [o,hξ₀,τ,C,openedKernelGraph_self] using hsign))
  refine ⟨p,r,Q,fun t => ⟨hξ₀ t,funext fun i => by simp [r,hA₀]⟩,?_,?_⟩
  · intro t i
    have he (a : κ → ℝ) : ((InnerProductSpace.toDual ℝ C₀.ker).symm
        ((target.dualBasis.equivFun.symm a).toContinuousLinearMap.comp B.rangeᗮ.orthogonalProjectionOnto)) =
        (e a : C₀.ker) := by rw [← materialStressCoordinates_as_row]; simp [e]
    fin_cases i <;> simp [Q,q,C,hA₀,v,he,e,map_add,map_smul]
  · filter_upwards [hs,hp,hshape,hpiv,htime,hsg,hsurj,hang] with z hs hp hshape hpi hK hsg honto hang
    have hSch : rankQSchur B (A z) = z.1.2 • Z z.2 := hp.2
    have hk := shapeTrivializedPencil_ker j C₀ (C z) hC hshape (ξ z)
    have him := shape_kernel_graph_range C₀ (C z) hC hshape
    have hv (i : Fin 2) : ContDiff ℝ ∞ (fun z => v z i) := by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const.add (contDiff_snd.smul contDiff_const)
    have hqr (i : Fin 2) := schur_lifted_pair_smooth B A (fun z => v z i) (fun _ => b i) z
      hs.2.1 (hv i).contDiffAt contDiffAt_const hpi
    refine ⟨honto,hs.1,fun i => (hqr i).1,fun i => ((schur_graphs_smooth_at_pivot C₀ (C z) hshape).1.comp
      z hCs.contDiffAt).clm_apply (hqr i).2,him,him ▸ ⟨σ,rfl⟩,hsg,?_,?_,?_,hang⟩
    · intro i
      change r z i ∈ (mixedStressPencil j (C z) (ξ z)).ker
      rw [← hk]
      exact (rankQKernelGraph_mem_ker_iff B (A z) hpi _).mpr (by simp [hSch,hrZ])
    · intro i
      refine ⟨him ▸ ⟨q z i,rfl⟩,?_⟩
      intro β
      rw [show Q z i = rankQKernelGraph C₀ (C z) (q z i) by rfl,
        ← shapeTrivializedPencil_read,real_inner_comm]
      change ⟪schurCokernelGraph B (A z) (v z i),A z β⟫_ℝ = 0
      rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ hpi,hSch]
      change ⟪v z i,z.1.2 • Z z.2 (rankQKernelProjection B β)⟫_ℝ = 0
      have hleft : ⟪v z i,Z z.2 (rankQKernelProjection B β)⟫_ℝ = 0 := by
        fin_cases i
        · exact (hlZ z.2 (rankQKernelProjection B β)).1
        · exact (hlZ z.2 (rankQKernelProjection B β)).2
      rw [real_inner_smul_right,hleft,mul_zero]
    · intro hz
      have hker : (rankQSchur B (A z)).ker = (Z z.2).ker := by
        rw [hSch]
        ext k
        change z.1.2 • Z z.2 k = 0 ↔ Z z.2 k = 0
        simp [hz]
      rw [← hk]
      exact (rankQSchurKernelEquiv B (A z) hpi).finrank_eq.symm.trans
        (by rw [hker,hK,finrank_span_eq_card hb,Fintype.card_fin])

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_shape_schur_target_section
#print axioms CriticalEmbedding.SignedPencils.P04.exists_full_shape_opening_geometry
